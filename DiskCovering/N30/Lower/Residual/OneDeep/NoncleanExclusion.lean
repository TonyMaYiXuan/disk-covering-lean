module

public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine
public meta import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine
public import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps
public meta import DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps
public import DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable
public meta import DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting
public import DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas
public import DiskCovering.N30.Lower.Residual.Frontend.RemainingCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Convex.Deriv


@[expose] public section

/-!
Closure of `d1NoncleanInAll54` and `d1NoncleanOpenChain17` using a pure-integer (`ocK = 10^6`),
zero-overlap (`ess = 0, eso = 0, eoo = 1, tau = 1, 1 * starDeficit k*`)
weighted open-chain engine across the four regimes `λ ∈ {-4, -1, 1/2, 3/2}`:

1. **Section 1 — Pure-integer engine, witnessed certs & real soundness**:
   - Kernel-verified `ocFastSinLo`, `ocFastSinHi`, `ocFastCosLo`, `ocFastCosHi`
     on `[0, ∞)` (degree-11/9/6/8 Taylor polynomials).
   - Balanced 24-bin `ocRhoTbl24` and `ocDcB2Tbl24` with multiplication-only
     `isqrt` witnesses (zero `Nat.sqrt` in kernel!).
   - Recursive binary-tree `BTree` edge-budget proofs (`ocBTree_m4`, `ocBTree_m1`,
     `ocBTree_p12`, `ocBTree_p32`: 534/549/489/537 leaves) with 10-line
     structural-induction coverage soundness.
   - Witnessed `ocUCertsE`, exact 4-corner (`X < 0`) + `gap_lo` (`X ≥ 0`) +
     endpoint-convexity (`sin + X cos ≥ 0`) `W_gen` and `W_e1_ord` checkers,
     and `Q_comp` wrap-around certificates (`d_arc < π` unconditionally).
   - Exact `chainX` cut-polygon area inequality (`m = 1, 2, 3`).
2. **Section 2 — General `d = 1` weighted open-chain realization on `D`**
3. **Section 3 — Target theorems (`d1NoncleanOpenChain17_closed`,
   `d1NoncleanOpenChain17_excised_closed`, `d1NoncleanInAll54_a0_closed`,
   `d1NoncleanInAll54_excised_closed`, `d1NoncleanInAll54_a1_raw_c1_mismatch`,
   and missing tuple families `M1..M4`)**
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion

open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiAdjacent)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (Q0 M0 S0 ResidualTarget rho_pos upperRadius_pos upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology (shellCount deepCount site_decomposition face_count_euler mem_interiorSites_iff interior_degree_ge_four deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval (S fdivPos cdivPos)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (fdivPos_le_real real_le_cdivPos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (radialRho radialRho_eq_Q strictMonoOn_radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (starDeficit starDeficitLo starDeficitLo_sound a0Iv a0Iv_contains residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (q30Iv m30Iv alpha30Iv beta30Iv alpha30Iv_contains beta30Iv_contains q30Iv_contains m30Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge (Q0_eq_u30_frac Q0_pos Q0_gt_one alphaMax_Q0_eq scaledFootprintHalfAngle_mem scaled_voronoiAdjacent_sqDist_lt ownerStep chainPolarSpan chain_polar_span_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction (BoundarySites ShellSites DeepSites siteDegree fanDegree singleEarCount quadCapCount attachedLeafSites attachedLeafCount pureShellSites deepShellSites singlePocketSites doublePocketEdges singlePocketCount doublePocketCount boundaryEdgeFace oooBoundaryEdges RegimeD1Nonclean one_deep_site_degree_ge_five)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition (CellApplies)
open DiskCovering.N30.Lower.Combinatorics.ActivePartitionTable (D1NoncleanRowKey d1NoncleanAll54 d1NoncleanOpenChain17)
open DiskCovering.N30.Lower.Residual.Frontend.Realization (capFn face_deficit_div_rho_sq_lt_scaled scaledFaceArea_div_U_sq_le_capFn scaledNormRadius_eq_radialRho innerAreaDeficit two_mul_deep_star_deficit_le_innerAreaDeficit innerAreaDeficit_le_of_singleTangentRow outerDeficitSingleTangentRows raw_ear_sector_telescope quadCap_sector_telescope_and_bound)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds (ooo_whitelist_all_B_of_cover cleanSingleEarLayout_of_cover quadCap_implies_b18_e1_zero deep_star_deg_cap_unconditional_of_cover pureShell_pocket_conservation_of_cover b18_e2_1_a_1_closed)
open DiskCovering.N30.Lower.Residual.Frontend.RemainingCases (b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover b19_attachedLeafCount_eq_zero_of_cover b19_doublePocketCount_eq_zero_of_cover doublePocketCount_le_one_of_m30 attachedLeafCount_le_one_of_m30 disjoint_attachedLeaf_doublePocket_excluded_of_m30)
open DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds (ocK ocQLoK ocMLoK ocM2LoK ocAlphaLoK ocAlphaHiK ocBetaHiK ocA0LoK ocFastSinLo ocFastCosLo ocFastCosHi)
open DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting (m30_b17_d1_kStar_ge_six_of_a0_c2_0_clean m30_b18_d1_kStar_ge_six_of_a0_c2_0_clean m30_b17_d1_kStar_ge_six_of_a0_c2_le_one_clean_of_noCut deepCoreRing_R_eq_siteDegree_of_d1 deepCoreRing_R_add_pureShell_card singlePocketCount_le_deepCoreRing_R)
open DiskCovering.N30.Lower.Residual.FlowDuality.RouteSublemmas (d1Nonclean_mem_all54_of_bounds)
open scoped BigOperators Classical
open DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine
open DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps

export DiskCovering.N30.Lower.Residual.OneDeep.NoncleanEngine (
  ncQHiK ncQ2HiK ncMHiK ncS0LoK ncS0HiK ncD2HiK ncD3HiK ncA0HiK ncPiLoK ncPiHiK ncPiQ2LoK
  ncSq3HalfLoK ncSq3HalfHiK ncB2 ocFastSinHi BTree ocRhoTbl24 ocDcB2Tbl24 ocBTree_m4 ocBTree_m1
  ocBTree_p12 ocBTree_p32 ocCapCerts_m4 ocCapCerts_m1 ocCapCerts_p12 ocCapCerts_p32 ocUCertsE
  checkRhoLoWit checkRhoHiWit checkRhoTbl24 checkDcB2Tbl24 checkFTriHiWit checkBTree wNegPtUb
  wPairUb insertSorted buildGenPts pairsFrom ocRhoList24 mkGenIntervals wNegPtUbT wPairUbT
  ocRhoPairs checkWGen checkWE1 checkChainXLo checkUCertE lookupUCertE checkCapCertRow
  btreeSplitsLePi btreeSplitsLePi_m4 btreeSplitsLePi_m1 btreeSplitsLePi_p12 btreeSplitsLePi_p32
  checkRhoTbl24_ok checkDcB2Tbl24_ok checkUCertsE_ok checkBTree_m4_ok checkBTree_m1_ok
  checkBTree_p12_ok checkBTree_p32_ok checkCapCerts_m4_ok checkCapCerts_m1_ok checkCapCerts_p12_ok
  checkCapCerts_p32_ok ncFastTrig_sound ncConsts_sound fTri fTri_eq_capFn fTri_le_A0 fTri_mono_on_lo
  fTri_anti_on_hi chainX_step_le checkDcB2Tbl24_sound checkBTree_sound checkUCertE_sound
  lookupUCertE_sound checkChainXLo_sound wPairUbT_sound wPairUb_sound checkWGen_sound checkWE1_sound
  checkCapCertRow_lookup capCostOf starDeficitK starDeficitK_le minCapCostDP bgK checkRowCleared
  allTargetRows checkAllTargetRows_ok bgK_sound
)

export DiskCovering.N30.Lower.Residual.OneDeep.NoncleanCaps (
  faceDef faceDef_pos edgeNet global_potential_le_bgK star_deficit_lower_eq5
  starDeficitK_lt_sum_faceDef sqNorm_vsub_eq_polar scaled_sqDist_div_four_U_sq
  owner_angle_le_two_arcsin_of_dist scaled_chain_length_lt scaled_voronoiAdjacent_length_lt'
  ordinary_edge_nonneg_of_btree polyAreaV chain_cross_sum_m1 chain_cross_sum_m2 chain_cross_sum_m3
  capCostOf_eq_of_mem_nodup checkCapRowMeta checkCapRowsMeta_ok cap_row_algebra_bound
  ocCapMidCerts_m4 ocCapMidCerts_m1 ocCapMidCerts_p12 ocCapMidCerts_p32 checkCapMidCerts_m4_ok
  checkCapMidCerts_m1_ok checkCapMidCerts_p12_ok checkCapMidCerts_p32_ok checkCapMidMeta_ok
  scaledFaceArea_eq_sum_directedEdges sum_faces_scaledFaceArea_eq_directedBoundary
  scaledSectorArea_eq_half_cross' chain_polar_cross_and_angle chainPolarSpan_lt_pi_of_halfplane
  dot_pos_of_ccw_between interior_adj_boundary_angle_bound pair_bisector_dot_pos_of_adj
  IsDualChordVertex singlePocket_not_leaf_deepShell_dichotomy
  singlePocket_excised_le_siteDegree_of_d1 m30_b17_d1_kStar_ge_six_of_a0_c2_0
  m30_b18_d1_kStar_ge_six_of_a0_c2_0 m30_b17_d1_kStar_ge_six_of_a1_c2_0 OCCap
  dp_contradiction_of_caps occap_of_open_chain capRow_lookup checkWE1_sound_sym
  chain_gap_le_ordinary make_ear_cap rawEarBackFace_noDeep deep_star_deg_cap_of_singleTangentRow
  m3_b19_d1_nonclean_bounds d1_nonclean_kStar_upper_bounds checkCapRowsMeta_parts
  Abh_nonneg_of_nonneg make_dec_cap occap_of_open_chain_ue1_sym physicalLeaf4_directedBoundary
  make_leaf_cap rotPow rotPow_zero rotPow_succ rotPow_val rotPow_inj_lt rotPow_self exists_rotPow_eq
  directedEdges_positiveTriangle_of_pos_orient scaledFaceArea_of_pos_orient star_arc_area_sum
  oo_chord_short_matches_dec occap_of_star_sum owner_step_of_star_pair StarChordChain
  build_star_chord_chain starChordChain_gap_bounds make_single_pocket_cap
)

section Realization

/-! ### Section 2.3C-3: Canonical `dec` Classification, Dual-Ear `a4` Exclusion (`m1`), Unconditional `k* ≥ 6`, & No-Cut Double Pockets -/

/-- Helper: every `isRawOOOEars D k` puts both `k` and `boundaryPrev D k` into `oooBoundaryEdges D`. -/
lemma rawEar_edges_mem_ooo (D : RadialStrictVoronoiCover 30 radius) {k : Fin D.B}
    (hk : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k) :
    k ∈ oooBoundaryEdges D ∧ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ oooBoundaryEdges D := by
  have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hk
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k
      have hm := hsp.1; rw [hv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isOOOBoundaryEdge
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)
      have hm := hsp.1; change _ ∈ (boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)).val at hm
      rw [hk, hv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> (rw [h]; exact D.boundary.owner_boundary _)⟩

private lemma rawEar_cut_short (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k) :
    chainPolarSpan D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ≤ 2 * Real.arcsin (1 / M0) := by
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  let s := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k
  have hstep2 : ownerStep D 2 s = D.boundary.next k := by
    change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)) = _
    rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
  have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hk
  have hne : D.boundary.owner s ≠ D.boundary.owner (D.boundary.next k) := fun h => by
    have h' : ownerStep D 0 s = ownerStep D 2 s := by rw [hstep2]; exact D.owner_injective h
    rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega : 0 < D.B) (by omega : 2 < D.B)).mp h'; omega
  have hadj : VoronoiAdjacent D.center (D.boundary.owner s) (D.boundary.owner (ownerStep D 2 s)) := by
    rw [hstep2]
    exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D k) hne (by rw [hv]; simp [s]) (by rw [hv]; simp)
  have hdist : length (vsub (scaledCenter D (D.boundary.owner (ownerStep D 2 s)))
      (scaledCenter D (D.boundary.owner s))) ≤ 2 * ((1 : ℕ) : ℝ) * upperRadius := by
    have h := scaled_voronoiAdjacent_length_lt' D hT.1 hadj
    rw [Nat.cast_one, mul_one]; exact h.le
  have hM1 : ((1 : ℕ) : ℝ) ≤ M0 := by norm_num; unfold M0; linarith only [Q0_gt_four]
  have hsp := (DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chain_polar_span_eq D hT.1 s (r := 2) (by decide) (by decide)).2.2.1
  rw [← hsp]
  have hle := owner_angle_le_two_arcsin_of_dist D hT.1 hdist hM1
  simpa only [Nat.cast_one] using hle

set_option maxHeartbeats 400000 in
/-- Exact classification of `canonical_ooo_cap_decomposition` on `m = 30`:
either every `dec` cap is a single ear (`capFaces = 1, nCut = e1, e2 = 0, e1 ≤ 3`), or
`B = 18, nCut = 1, capFaces 0 = 2, e1 = 0, e2 = 1`. -/
lemma canonical_ooo_classified (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B) :
    ∃ (nCut kSum : ℕ) (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
        boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i) ∧
      (∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2) ∧
      (∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
        {D.boundary.owner (dec.startIdx i),
         D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))}) ∧
      (∀ i : Fin nCut, dec.capFaces i ≤ 2) ∧
      (((∀ i : Fin nCut, dec.capFaces i = 1) ∧ nCut = singleEarCount D ∧ quadCapCount D = 0 ∧
          singleEarCount D ≤ 3 ∧ (D.B = 17 ∨ D.B = 19 → singleEarCount D ≤ 2)) ∨
       (D.B = 18 ∧ nCut = 1 ∧ (∀ i : Fin nCut, dec.capFaces i = 2) ∧
          singleEarCount D = 0 ∧ quadCapCount D = 1)) := by
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hB15 : 15 ≤ D.B := by
    have := hT.2.2.2.2 hm30; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h | h <;> omega
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.canonical_ooo_cap_decomposition D hT
  have hall_one_of_sum_eq (heq : kSum = nCut) : ∀ i : Fin nCut, dec.capFaces i = 1 := by
    intro i; by_contra hne
    have hge2 : 2 ≤ dec.capFaces i := by have := dec.capFaces_pos i; omega
    have hsum : nCut < kSum := by
      rw [← dec.capFaces_sum]
      calc nCut = ∑ _ : Fin nCut, 1 := by simp
        _ < ∑ j : Fin nCut, dec.capFaces j :=
            Finset.sum_lt_sum (fun j _ => dec.capFaces_pos j) ⟨i, Finset.mem_univ i, by omega⟩
    omega
  -- If `dec.capFaces i = 2`, then `oo_chord_cap_exact` on `r = 3` forces `1 ≤ quadCapCount D`.
  have hquad_of_cf2 (i : Fin nCut) (hcf2 : dec.capFaces i = 2) : 1 ≤ quadCapCount D := by
    let s := dec.startIdx i
    have hadj : VoronoiAdjacent D.center (D.boundary.owner s) (D.boundary.owner (ownerStep D 3 s)) := by
      have h := dec.cut_adj i; rw [hcf2] at h; exact h
    obtain ⟨S, hSubV, hScard, hArcIn, _, _, _, _⟩ :=
      DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT s (r := 3) (by decide) (by omega) hadj
    have hf0 : boundaryEdgeFace D s ∈ S := by simpa [ownerStep] using hArcIn ⟨0, by decide⟩
    have hf1 : boundaryEdgeFace D (D.boundary.next s) ∈ S := by simpa [ownerStep] using hArcIn ⟨1, by decide⟩
    have hf2 : boundaryEdgeFace D (ownerStep D 2 s) ∈ S := by simpa [ownerStep] using hArcIn ⟨2, by decide⟩
    have hne02 : boundaryEdgeFace D s ≠ boundaryEdgeFace D (ownerStep D 2 s) := fun h => by
      have hsub : ({D.boundary.owner s, D.boundary.owner (ownerStep D 1 s),
          D.boundary.owner (ownerStep D 2 s), D.boundary.owner (ownerStep D 3 s)} : Finset (Fin D.m)) ⊆
          (boundaryEdgeFace D s).val := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D s
        · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D s
        · rw [h]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D 2 s)
        · rw [h]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (ownerStep D 2 s)
      have hinj : Function.Injective (fun q : Fin 4 => D.boundary.owner (ownerStep D q.val s)) := fun a b hab => by
        have := D.owner_injective hab; rw [ownerStep_eq_bs, ownerStep_eq_bs] at this
        have ha := a.isLt; have hb := b.isLt
        exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp this)
      have h4 : 4 ≤ (boundaryEdgeFace D s).val.card := by
        calc 4 = (Finset.univ.image (fun q : Fin 4 => D.boundary.owner (ownerStep D q.val s))).card := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          _ ≤ (boundaryEdgeFace D s).val.card := Finset.card_le_card fun u hu => by
                obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
                fin_cases q
                · exact hsub (by simp [ownerStep])
                · exact hsub (by simp [ownerStep])
                · exact hsub (by simp [ownerStep])
                · exact hsub (by simp [ownerStep])
      rw [(boundaryEdgeFace D s).card] at h4; omega
    have h2_eq : boundaryEdgeFace D (D.boundary.next s) = boundaryEdgeFace D s ∨
        boundaryEdgeFace D (D.boundary.next s) = boundaryEdgeFace D (ownerStep D 2 s) := by
      have hS_eq : S = {boundaryEdgeFace D s, boundaryEdgeFace D (ownerStep D 2 s)} :=
        (Finset.eq_of_subset_of_card_le (fun f hf => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hne02, hScard])).symm
      rw [hS_eq] at hf1; simpa only [Finset.mem_insert, Finset.mem_singleton] using hf1
    rcases h2_eq with h01 | h12
    · -- `isForwardQuadCap D (next s)`.
      have hraw : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D (D.boundary.next s) := by
        change boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next s)) = _
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next, h01]
      have hs_in : D.boundary.owner s ∈ (boundaryEdgeFace D (ownerStep D 2 s)).val := by
        have h3 := hSubV (boundaryEdgeFace D (ownerStep D 2 s)) hf2
        have hL := h3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D 2 s))
        have hR := h3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (ownerStep D 2 s))
        have hcard3 := (boundaryEdgeFace D (ownerStep D 2 s)).card
        obtain ⟨u, hu_mem, hu3⟩ := Finset.exists_mem_ne (by rw [Finset.card_erase_of_mem (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D 2 s)), hcard3]; omega : 1 < ((boundaryEdgeFace D (ownerStep D 2 s)).val.erase (D.boundary.owner (ownerStep D 2 s))).card) (D.boundary.owner (ownerStep D 3 s))
        have hu_f := Finset.mem_of_mem_erase hu_mem
        have hu2' := Finset.ne_of_mem_erase hu_mem
        have huV := h3 hu_f; simp only [Finset.mem_image, Finset.mem_univ, true_and] at huV
        obtain ⟨q, hq⟩ := huV
        have hqlt : q.val < 4 := q.isLt
        have hneq2 : q.val ≠ 2 := fun h => hu2' (by rw [← hq, h])
        have hneq3 : q.val ≠ 3 := fun h => hu3 (by rw [← hq, h])
        rcases (show q.val = 0 ∨ q.val = 1 by omega) with hq0 | hq1
        · rwa [← hq, hq0] at hu_f
        · exfalso
          have hf1_eq : boundaryEdgeFace D (ownerStep D 2 s) = boundaryEdgeFace D (D.boundary.next s) :=
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (D.boundary.next s)
              (by rw [← hq, hq1] at hu_f; exact hu_f)
              (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ownerStep D 2 s))
          exact hne02 (h01.symm.trans hf1_eq.symm)
      refine Finset.card_pos.mpr ⟨D.boundary.next s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hraw, ?_⟩⟩⟩
      rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]; exact hs_in
    · -- `isBackwardQuadCap D (ownerStep D 2 s)`.
      have hraw : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D (ownerStep D 2 s) := by
        change boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ownerStep D 2 s)) = _
        have hp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ownerStep D 2 s) = D.boundary.next s := by
          change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next (D.boundary.next s)) = _
          exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next D _
        rw [hp, h12]
      have h3_in : D.boundary.owner (ownerStep D 3 s) ∈ (boundaryEdgeFace D s).val := by
        have h3 := hSubV (boundaryEdgeFace D s) hf0
        obtain ⟨u, hu_mem, hu1⟩ := Finset.exists_mem_ne
          (by rw [Finset.card_erase_of_mem (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D s), (boundaryEdgeFace D s).card]; omega)
          (D.boundary.owner (ownerStep D 1 s))
        have hu_f := Finset.mem_of_mem_erase hu_mem
        have hu0 := Finset.ne_of_mem_erase hu_mem
        have huV := h3 hu_f; simp only [Finset.mem_image, Finset.mem_univ, true_and] at huV
        obtain ⟨q, hq⟩ := huV
        have hneq0 : q.val ≠ 0 := fun h => hu0 (by rw [← hq, h]; rfl)
        have hneq1 : q.val ≠ 1 := fun h => hu1 (by rw [← hq, h])
        have hqlt : q.val < 4 := q.isLt
        rcases (show q.val = 2 ∨ q.val = 3 by omega) with hq2 | hq3
        · exfalso
          have hf1_eq : boundaryEdgeFace D s = boundaryEdgeFace D (D.boundary.next s) :=
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (D.boundary.next s)
              (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D s)
              (by rw [← hq, hq2] at hu_f; exact hu_f)
          exact hne02 (hf1_eq.trans h12)
        · rwa [← hq, hq3] at hu_f
      refine Finset.card_pos.mpr ⟨ownerStep D 2 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hraw, ?_⟩⟩⟩
      have hpp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ownerStep D 2 s)) = s := by
        change DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next (D.boundary.next s))) = s
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]
      rw [hpp]; exact h3_in
  -- Under `∀ i, dec.capFaces i = 1`, `next (startIdx i)` is a single ear (never a quadCap).
  have hsingle_of_all_one (h1 : ∀ i : Fin nCut, dec.capFaces i = 1) (i : Fin nCut) :
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D (D.boundary.next (dec.startIdx i)) := by
    let s := dec.startIdx i
    have hcf : dec.capFaces i = 1 := h1 i
    have hcard : (dec.excisedFaces i).card = 1 := by rw [dec.excisedFaces_card i, hcf]
    obtain ⟨f0, hf0⟩ := Finset.card_eq_one.mp hcard
    have hm0 : boundaryEdgeFace D s ∈ dec.excisedFaces i := by simpa [ownerStep] using hExcArc i ⟨0, by omega⟩
    have hm1 : boundaryEdgeFace D (D.boundary.next s) ∈ dec.excisedFaces i := by simpa [ownerStep] using hExcArc i ⟨1, by omega⟩
    rw [hf0, Finset.mem_singleton] at hm0 hm1
    have hraw : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D (D.boundary.next s) := by
      change boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next s)) = _
      rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next, hm0, hm1]
    refine ⟨hraw, fun hq => ?_⟩
    have hbf_card := hBackCard i
    have hbf_soo := hBackSOO i
    rw [hcf] at hbf_soo
    have hbf_eq_face (f : D.Face) (hA : D.boundary.owner s ∈ f.val)
        (hB : D.boundary.owner (ownerStep D 2 s) ∈ f.val)
        (hneq : f ≠ boundaryEdgeFace D (D.boundary.next s)) : f = dec.backFace i := by
      have hdir_or := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f)
        (D.boundary.owner s) (D.boundary.owner (ownerStep D 2 s))).mpr
        ⟨D.owner_injective.ne (fun h => by
          change ownerStep D 0 s = ownerStep D 2 s at h
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at h
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp h; omega),
          by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact hA,
          by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact hB⟩
      have hdir_bf : (D.boundary.owner (ownerStep D 2 s), D.boundary.owner s) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D (D.boundary.next s))) := by
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw
        have hd1 := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D (D.boundary.next s)
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next] at hv
        have hp_ok : (D.boundary.owner (ownerStep D 1 s), D.boundary.owner (ownerStep D 2 s)) ∈
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D (D.boundary.next s))) := by
          rw [hd1]; simp [ownerStep]
        have hp_val := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next] at hp_val
        have hpos_t := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover (boundaryEdgeFace D (D.boundary.next s))
        have hmem_s : D.boundary.owner s ∈ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D (D.boundary.next s))).vertices := by
          rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hp_val]; simp
        simp only [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp_ok ⊢
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hmem_s
        have hval_ne : D.boundary.owner s ≠ D.boundary.owner (ownerStep D 1 s) ∧
            D.boundary.owner s ≠ D.boundary.owner (ownerStep D 2 s) ∧
            D.boundary.owner (ownerStep D 1 s) ≠ D.boundary.owner (ownerStep D 2 s) := by
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have h' := D.owner_injective h; change ownerStep D 0 s = ownerStep D 1 s at h'; rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp h'; omega
          · have h' := D.owner_injective h; change ownerStep D 0 s = ownerStep D 2 s at h'; rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp h'; omega
          · have h' := D.owner_injective h; rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp h'; omega
        rcases hp_ok with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩ <;> rcases hmem_s with hs | hs | hs <;> simp_all
      rcases hdir_or with hd_f | hd_sw
      · have hdir_bk : (D.boundary.owner s, D.boundary.owner (ownerStep D 2 s)) ∈
            DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
              (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (dec.backFace i)) := by
          rcases (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center)
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (dec.backFace i))
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover (dec.backFace i))
            (D.boundary.owner s) (D.boundary.owner (ownerStep D 2 s))).mpr
            ⟨D.owner_injective.ne (fun h => by
              change ownerStep D 0 s = ownerStep D 2 s at h
              rw [ownerStep_eq_bs, ownerStep_eq_bs] at h
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s (by omega) (by omega)).mp h; omega),
              by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact Finset.mem_of_mem_inter_left (by rw [hbf_soo]; simp [s]),
              by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact Finset.mem_of_mem_inter_left (by rw [hbf_soo]; simp [s])⟩ with h | h
          · exact h
          · exfalso
            have hsame := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ h hdir_bf
            have h3 : ((dec.backFace i).val ∩ BoundarySites D).card = 3 := by
              rw [hsame, Finset.inter_eq_left.mpr (by
                intro u hu; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw] at hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _), (boundaryEdgeFace D _).card]
            omega
        exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ hd_f hdir_bk
      · exact (hneq (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _ hd_sw hdir_bf)).elim
    rcases hq with ⟨_, hmem⟩ | ⟨_, hmem⟩
    · rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next] at hmem
      have hne_f : boundaryEdgeFace D (ownerStep D 2 s) ≠ boundaryEdgeFace D (D.boundary.next s) := fun h => by
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next] at hv
        have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (ownerStep D 2 s); rw [h, hv] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        have hneq_step (a b : ℕ) (ha : a < D.B) (hb : b < D.B) (hab : a ≠ b) : ownerStep D a s ≠ ownerStep D b s := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s ha hb).mp he)
        rcases hr with hr | hr | hr
        · exact hneq_step 3 0 (by omega) (by omega) (by omega) (D.owner_injective hr)
        · exact hneq_step 3 1 (by omega) (by omega) (by omega) (D.owner_injective hr)
        · exact hneq_step 3 2 (by omega) (by omega) (by omega) (D.owner_injective hr)
      have hfeq := hbf_eq_face (boundaryEdgeFace D (ownerStep D 2 s)) hmem (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _) hne_f
      have h3 : (boundaryEdgeFace D (ownerStep D 2 s)).val ⊆ BoundarySites D := by
        intro u hu
        have hsub : ({D.boundary.owner s, D.boundary.owner (ownerStep D 2 s), D.boundary.owner (ownerStep D 3 s)} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D (ownerStep D 2 s)).val := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hmem
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
        have hneq_step (a b : ℕ) (ha : a < D.B) (hb : b < D.B) (hab : a ≠ b) : ownerStep D a s ≠ ownerStep D b s := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D s ha hb).mp he)
        have hinj : Function.Injective (fun q : Fin 3 => match q with | 0 => D.boundary.owner (ownerStep D 0 s) | 1 => D.boundary.owner (ownerStep D 2 s) | 2 => D.boundary.owner (ownerStep D 3 s)) := by
          intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
          · exact (hneq_step 0 2 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_step 0 3 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_step 2 0 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_step 2 3 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_step 3 0 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_step 3 2 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
        have heq3 := Finset.eq_of_subset_of_card_le hsub (by
          rw [(boundaryEdgeFace D _).card]
          have : ({D.boundary.owner s, D.boundary.owner (ownerStep D 2 s), D.boundary.owner (ownerStep D 3 s)} : Finset _) =
            Finset.univ.image (fun q : Fin 3 => match q with | 0 => D.boundary.owner (ownerStep D 0 s) | 1 => D.boundary.owner (ownerStep D 2 s) | 2 => D.boundary.owner (ownerStep D 3 s)) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
            · rintro ⟨q, rfl⟩; fin_cases q <;> simp [ownerStep]
          rw [this, Finset.card_image_of_injective _ hinj, Finset.card_fin])
        rw [← heq3] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      rw [← hfeq, Finset.inter_eq_left.mpr h3, (boundaryEdgeFace D _).card] at hbf_card; omega
    · have hpp : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (D.boundary.next s)) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s := by
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]
      rw [hpp] at hmem
      have hne_f : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) ≠ boundaryEdgeFace D (D.boundary.next s) := fun h => by
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next] at hv
        have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s); rw [h, hv] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        have hneq_p (a b : ℕ) (ha : a < D.B) (hb : b < D.B) (hab : a ≠ b) :
            ownerStep D a (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) ≠ ownerStep D b (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ ha hb).mp he)
        have h_s1 : s = ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D s).symm
        have h_s2 : ownerStep D 1 s = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := by conv_lhs => rw [h_s1]; rw [ownerStep_add']
        have h_s3 : ownerStep D 2 s = ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := by conv_lhs => rw [h_s1]; rw [ownerStep_add']
        rcases hr with hr | hr | hr
        · exact hneq_p 0 1 (by omega) (by omega) (by omega) ((D.owner_injective hr).trans h_s1)
        · exact hneq_p 0 2 (by omega) (by omega) (by omega) ((D.owner_injective hr).trans h_s2)
        · exact hneq_p 0 3 (by omega) (by omega) (by omega) ((D.owner_injective hr).trans h_s3)
      have hfeq := hbf_eq_face (boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s))
        (by have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s); rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at hr)
        hmem hne_f
      have h3 : (boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)).val ⊆ BoundarySites D := by
        intro u hu
        have hsub : ({D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s), D.boundary.owner s, D.boundary.owner (ownerStep D 2 s)} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)).val := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
          · have hr := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)
            rwa [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at hr
          · exact hmem
        have hneq_p (a b : ℕ) (ha : a < D.B) (hb : b < D.B) (hab : a ≠ b) :
            ownerStep D a (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) ≠ ownerStep D b (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ ha hb).mp he)
        have h_s1 : s = ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D s).symm
        have h_s3 : ownerStep D 2 s = ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s) := by
          conv_lhs => rw [h_s1]
          rw [ownerStep_add']
        have hinj : Function.Injective (fun q : Fin 3 => match q with | 0 => D.boundary.owner (ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)) | 1 => D.boundary.owner (ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)) | 2 => D.boundary.owner (ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s))) := by
          intro a b hab; fin_cases a <;> fin_cases b <;> try rfl
          · exact (hneq_p 0 1 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_p 0 3 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_p 1 0 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_p 1 3 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_p 3 0 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
          · exact (hneq_p 3 1 (by omega) (by omega) (by omega) (D.owner_injective hab)).elim
        have heq3 := Finset.eq_of_subset_of_card_le hsub (by
          rw [(boundaryEdgeFace D _).card]
          have : ({D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s), D.boundary.owner s, D.boundary.owner (ownerStep D 2 s)} : Finset _) =
            Finset.univ.image (fun q : Fin 3 => match q with | 0 => D.boundary.owner (ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)) | 1 => D.boundary.owner (ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s)) | 2 => D.boundary.owner (ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D s))) := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, by rw [← h_s1]⟩
              · exact ⟨2, by rw [← h_s3]⟩
            · rintro ⟨q, rfl⟩; fin_cases q
              · left; rfl
              · right; left; rw [← h_s1]
              · right; right; rw [← h_s3]
          rw [this, Finset.card_image_of_injective _ hinj, Finset.card_fin])
        rw [← heq3] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      rw [← hfeq, Finset.inter_eq_left.mpr h3, (boundaryEdgeFace D _).card] at hbf_card; omega
  have harc_card (i : Fin nCut) : (dec.arcEdges i).card = dec.capFaces i + 1 := by
    have hleB : dec.capFaces i + 1 ≤ D.B := by
      have hle_sum : dec.capFaces i ≤ kSum :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
      have hn1 : 1 ≤ nCut := Fin.pos i
      have := dec.cap_total_le; omega
    rw [dec.arcEdges_eq i, Finset.card_image_of_injective _ (fun a b hab => by
      rw [ownerStep_eq_bs, ownerStep_eq_bs] at hab
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx i) (by omega) (by omega)).mp hab)),
      Finset.card_fin]
  have h2e_ge_ooo : 2 * singleEarCount D ≤ (oooBoundaryEdges D).card := by
    have hpw : (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D : Set (Fin D.B)).PairwiseDisjoint (fun k => ({DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} : Finset (Fin D.B))) := by
      intro k1 hk1 k2 hk2 hne
      have hs1 := (Finset.mem_filter.mp hk1).2
      have hs2 := (Finset.mem_filter.mp hk2).2
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1 hj2
      rcases hj1 with hj1a | hj1b <;> rcases hj2 with hj2a | hj2b
      · exact hne (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_injective D (hj1a.symm.trans hj2a))
      · exfalso
        have h : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1 = k2 := hj1a.symm.trans hj2b
        have h1 : k1 = D.boundary.next k2 := by rw [← h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        have hf : boundaryEdgeFace D k2 = boundaryEdgeFace D k1 := by
          have hraw1 : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1) = boundaryEdgeFace D k1 := hs1.1
          rwa [h] at hraw1
        refine hs2.2 (Or.inl ⟨hs2.1, ?_⟩)
        rw [← h1, ← hf, ← hs2.1]
        exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2)
      · exfalso
        have h : k1 = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2 := hj1b.symm.trans hj2a
        have h2 : k2 = D.boundary.next k1 := by rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        have hf : boundaryEdgeFace D k1 = boundaryEdgeFace D k2 := by
          have hraw2 : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k2) = boundaryEdgeFace D k2 := hs2.1
          rwa [← h] at hraw2
        refine hs1.2 (Or.inl ⟨hs1.1, ?_⟩)
        rw [← h2, ← hf, ← hs1.1]
        exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k1)
      · exact hne (hj1b.symm.trans hj2b)
    have hcard2 (k : Fin D.B) : ({DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} : Finset (Fin D.B)).card = 2 :=
      Finset.card_pair fun h => by
        have := congrArg D.boundary.next h; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at this
        have h' : ownerStep D 0 k = ownerStep D 1 k := by change k = D.boundary.next k; rw [← this]
        rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k (by omega) (by omega)).mp h'; omega
    calc 2 * singleEarCount D
        = ∑ k ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D, ({DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} : Finset (Fin D.B)).card := by
            simp [hcard2, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarCount, mul_comm]
      _ = ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D).biUnion (fun k => ({DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} : Finset (Fin D.B)))).card :=
            (Finset.card_biUnion hpw).symm
      _ ≤ (oooBoundaryEdges D).card := Finset.card_le_card fun j hj => by
            obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
            have hraw := (Finset.mem_filter.mp hk).2.1
            have ⟨hm1, hm2⟩ := rawEar_edges_mem_ooo D hraw
            rcases Finset.mem_insert.mp hjk with rfl | h'
            · exact hm2
            · rw [Finset.mem_singleton.mp h']; exact hm1
  have hnc_eq_e1 (h1 : ∀ i : Fin nCut, dec.capFaces i = 1) (hCl : DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D) :
      nCut = singleEarCount D := by
    have hinj : Function.Injective (fun i : Fin nCut => D.boundary.next (dec.startIdx i)) := fun a b hab => by
      dsimp only at hab
      by_contra hne
      have hdisj := dec.arcEdges_disj hne
      have hm : D.boundary.next (dec.startIdx a) ∈ dec.arcEdges a := by
        rw [dec.arcEdges_eq a]; exact Finset.mem_image.mpr ⟨⟨1, by rw [h1 a]; omega⟩, Finset.mem_univ _, rfl⟩
      have hm' : D.boundary.next (dec.startIdx a) ∈ dec.arcEdges b := by
        rw [hab, dec.arcEdges_eq b]; exact Finset.mem_image.mpr ⟨⟨1, by rw [h1 b]; omega⟩, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hdisj hm hm'
    have hle : nCut ≤ singleEarCount D := by
      calc nCut = (Finset.univ.image fun i : Fin nCut => D.boundary.next (dec.startIdx i)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        _ ≤ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D).card :=
              Finset.card_le_card fun k hk => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsingle_of_all_one h1 i⟩
    have h2n : (oooBoundaryEdges D).card = 2 * nCut := by
      rw [← hAllOOO, Finset.card_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
      simp [harc_card, h1, mul_comm]
    omega
  rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, hq0, hBb⟩ | ⟨hB18, he10, hq1⟩
  · -- Build a clean `capFaces = 1` `OOOCapDecomposition` directly from `singleEarIndices D`.
    have he1_le3 : singleEarCount D ≤ 3 := by
      rcases hBb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have h1719 : D.B = 17 ∨ D.B = 19 → singleEarCount D ≤ 2 := fun hh => by
      rcases hBb with ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, h⟩ | ⟨hB, _⟩ | ⟨_, h⟩ <;> rcases hh with h' | h' <;> omega
    let seL : List (Fin D.B) := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D).toList
    have hseL_len : seL.length = singleEarCount D := Finset.length_toList _
    have hseL_nodup : seL.Nodup := Finset.nodup_toList _
    let ks : Fin (singleEarCount D) → Fin D.B := fun i => seL[i.val]'(by omega)
    have hks_mem (i : Fin (singleEarCount D)) : ks i ∈ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.singleEarIndices D :=
      Finset.mem_toList.mp (List.getElem_mem _)
    have hks_inj : Function.Injective ks := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff hseL_nodup).mp hab)
    have hks_s (i : Fin (singleEarCount D)) : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D (ks i) :=
      (Finset.mem_filter.mp (hks_mem i)).2
    have hks_owned (i : Fin (singleEarCount D)) :
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges D (ks i) = {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i), ks i} := by
      rcases not_or.mp (hks_s i).2 with ⟨h1, h2⟩
      unfold DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.earOwnedEdges
      rw [ite_eq_right h1, ite_eq_right h2]
    have hpair_disj : Pairwise fun i j : Fin (singleEarCount D) =>
        Disjoint ({DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i), ks i} : Finset (Fin D.B))
                 {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j), ks j} := by
      intro i j hij
      have hne : ks i ≠ ks j := fun h => hij (hks_inj h)
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with ha | ha <;> rcases he2 with hb | hb
      · exact hne (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_injective D (ha.symm.trans hb))
      · have h : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i) = ks j := ha.symm.trans hb
        have h1 : ks i = D.boundary.next (ks j) := by rw [← h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        have hf : boundaryEdgeFace D (ks j) = boundaryEdgeFace D (ks i) := by
          have hr : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = boundaryEdgeFace D (ks i) := (hks_s i).1
          rwa [h] at hr
        refine (hks_s j).2 (Or.inl ⟨(hks_s j).1, ?_⟩)
        rw [← h1, ← hf, ← (hks_s j).1]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
      · have h : ks i = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j) := ha.symm.trans hb
        have h2 : ks j = D.boundary.next (ks i) := by rw [h, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        have hf : boundaryEdgeFace D (ks i) = boundaryEdgeFace D (ks j) := by
          have hr : boundaryEdgeFace D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j)) = boundaryEdgeFace D (ks j) := (hks_s j).1
          rwa [← h] at hr
        refine (hks_s i).2 (Or.inl ⟨(hks_s i).1, ?_⟩)
        rw [← h2, ← hf, ← (hks_s i).1]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
      · exact hne (ha.symm.trans hb)
    have hback_spec (i : Fin (singleEarCount D)) :
        DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1 ≠ boundaryEdgeFace D (ks i) ∧
        D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) ∈ (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1).val ∧
        D.boundary.owner (D.boundary.next (ks i)) ∈ (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1).val :=
      (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D (hks_s i).1).choose_spec
    have hback_soo (i : Fin (singleEarCount D)) :
        (DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1).val ∩ BoundarySites D =
          {D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)),
           D.boundary.owner (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)))} := by
      have hcard := hCl.2 (ks i) (hks_mem i)
      have hstep2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = D.boundary.next (ks i) := by
        change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i))) = _
        rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
      rw [hstep2]
      have hne : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) ≠ D.boundary.owner (D.boundary.next (ks i)) := fun h => by
        have h' := D.owner_injective h
        have : ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) := by
          rw [hstep2]; exact h'
        rw [ownerStep_eq_bs, ownerStep_eq_bs] at this
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp this; omega
      exact (Finset.eq_of_subset_of_card_le (fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | h'
        · exact Finset.mem_inter.mpr ⟨(hback_spec i).2.1, D.boundary.owner_boundary _⟩
        · rw [Finset.mem_singleton.mp h']
          exact Finset.mem_inter.mpr ⟨(hback_spec i).2.2, D.boundary.owner_boundary _⟩)
        (by rw [Finset.card_pair hne, hcard])).symm
    have hback_inj : Function.Injective (fun i : Fin (singleEarCount D) => DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1) := by
      intro a b hab; by_contra hne
      have hba : ({D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a)), D.boundary.owner (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a)))} : Finset _) =
          {D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)), D.boundary.owner (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)))} := by
        rw [← hback_soo a, ← hback_soo b]; exact congrArg (fun f : D.Face => f.val ∩ BoundarySites D) hab
      have hm1 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b) ∨
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) := by
        have := congrArg (D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a)) ∈ ·) hba
        simpa only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] using this.mp (by simp)
      have hm2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a)) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b) ∨
          ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a)) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) := by
        have := congrArg (D.boundary.owner (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a))) ∈ ·) hba
        simpa only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] using this.mp (by simp)
      have hpr_eq : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a) = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b) := by
        rcases hm1 with h | h <;> rcases hm2 with h' | h'
        · exact h
        · exact h
        · exfalso; rw [h] at h'
          have h4 : ownerStep D 4 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) = ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) := by
            rw [show (4 : ℕ) = 2 + 2 by decide, ← ownerStep_add', h']; rfl
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at h4
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp h4; omega
        · exfalso
          have h2eq : ownerStep D (D.B - 2) (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks a))) =
              ownerStep D (D.B - 2) (ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b))) := congrArg _ h'
          rw [ownerStep_add', ownerStep_add', show 2 + (D.B - 2) = D.B by omega,
              ownerStep_eq_bs, ownerStep_eq_bs, boundaryShift_B, boundaryShift_B] at h2eq
          rw [h2eq] at h
          have h0 : ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks b)) := h
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at h0
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp h0; omega
      exact hne (hks_inj (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_injective D hpr_eq))
    let decCl : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D (singleEarCount D) (singleEarCount D) := {
      startIdx := fun i => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)
      capFaces := fun _ => 1
      capFaces_pos := fun _ => le_rfl
      capFaces_sum := by simp
      cap_total_le := by omega
      cut_adj := fun i => by
        have hstep2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = D.boundary.next (ks i) := by
          change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i))) = _
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        rw [hstep2]
        have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s i).1
        have hne : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) ≠ D.boundary.owner (D.boundary.next (ks i)) := fun h => by
          have h' : ownerStep D 0 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) := by
            rw [hstep2]; exact D.owner_injective h
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp h'; omega
        exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D (ks i)) hne (by rw [hv]; simp) (by rw [hv]; simp)
      cut_short := fun i => rawEar_cut_short D hT (hks_s i).1
      arcEdges := fun i => {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i), ks i}
      arcEdges_eq := fun i => by
        ext j; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨⟨0, by decide⟩, rfl⟩
          · exact ⟨⟨1, by decide⟩, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D (ks i)⟩
        · rintro ⟨t, rfl⟩; fin_cases t
          · left; rfl
          · right; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D (ks i)
      arcEdges_disj := hpair_disj
      excisedFaces := fun i => {boundaryEdgeFace D (ks i)}
      excisedFaces_card := fun _ => Finset.card_singleton _
      excisedFaces_disj := fun i j hij => by
        refine Finset.disjoint_left.mpr fun f hf1 hf2 => ?_
        rw [Finset.mem_singleton] at hf1 hf2
        have hfeq : boundaryEdgeFace D (ks i) = boundaryEdgeFace D (ks j) := hf1.symm.trans hf2
        have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (ks i)
        rw [hfeq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s j).1] at hm
        have hne_s (a b : ℕ) (ha : a < D.B) (hb : b < D.B) (hab : a ≠ b) :
            ownerStep D a (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j)) ≠ ownerStep D b (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j)) := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ ha hb).mp he)
        simp only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] at hm
        rcases hm with hm | hm | hm
        · exact Finset.disjoint_left.mp (hpair_disj hij) (show ks i ∈ {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i), ks i} by simp) (by rw [hm]; simp)
        · exact Finset.disjoint_left.mp (hpair_disj hij) (show ks i ∈ {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i), ks i} by simp) (by rw [hm]; simp)
        · refine (hks_s j).2 (Or.inl ⟨(hks_s j).1, ?_⟩)
          have hnxt : D.boundary.next (ks i) = D.boundary.next (D.boundary.next (ks j)) := congrArg D.boundary.next hm
          have hkp : ks i = D.boundary.next (ks j) := hm
          have hmL := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i))
          rw [(hks_s i).1, hfeq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s j).1] at hmL
          have : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks j)) ∈ (boundaryEdgeFace D (D.boundary.next (ks j))).val := by
            rw [← hkp, hfeq, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s j).1]; simp
          exact this
      backFace := fun i => DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1
      backFace_left := fun i => (hback_spec i).2.1
      backFace_right := fun i => by
        have hstep2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = D.boundary.next (ks i) := by
          change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i))) = _
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        rw [hstep2]; exact (hback_spec i).2.2
      backFace_not_excised := fun i j hm => by
        rw [Finset.mem_singleton] at hm
        have h3 : ((DiskCovering.N30.Lower.Residual.Frontend.Realization.rawEarBackFace D (hks_s i).1).val ∩ BoundarySites D).card = 3 := by
          rw [hm, Finset.inter_eq_left.mpr (by
            intro u hu; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s j).1] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _), (boundaryEdgeFace D _).card]
        have := hCl.2 (ks i) (hks_mem i); omega
      backFace_inj := hback_inj
      telescope_cap := fun i => by
        have hne : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i) ≠ ks i := fun h => by
          have := congrArg D.boundary.next h; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev] at this
          have h' : ownerStep D 0 (ks i) = ownerStep D 1 (ks i) := this
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at h'
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp h'; omega
        have hstep2 : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i)) = D.boundary.next (ks i) := by
          change D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (ks i))) = _
          rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
        rw [Finset.sum_pair hne, Finset.sum_singleton, hstep2]
        exact DiskCovering.N30.Lower.Residual.Frontend.Realization.raw_ear_sector_telescope D hT.1 (hks_s i).1
    }
    refine ⟨singleEarCount D, singleEarCount D, decCl, ?_, ?_, ?_, ?_, ?_,
      fun _ => (by decide : 1 ≤ 2), Or.inl ⟨fun _ => rfl, rfl, hq0, he1_le3, h1719⟩⟩
    · rw [hCl.1]; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, decCl]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨ks i, hks_mem i, by rwa [hks_owned i]⟩
      · rintro ⟨k, hk, hjk⟩
        have hmemL : k ∈ seL := Finset.mem_toList.mpr hk
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
        exact ⟨⟨idx, by omega⟩, by rw [← hks_owned ⟨idx, by omega⟩]; simpa [ks, hget] using hjk⟩
    · intro i t; fin_cases t
      · dsimp only [decCl, ownerStep]; rw [Finset.mem_singleton]; exact (hks_s i).1
      · simp [decCl, ownerStep, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
    · intro i f hf; simp only [decCl, Finset.mem_singleton] at hf; subst hf
      intro u hu; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D (hks_s i).1] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    · intro i; exact hCl.2 (ks i) (hks_mem i)
    · intro i; exact hback_soo i
  · have hnc1 : 1 ≤ nCut := by
      by_contra h0; push Not at h0
      have hnc0 : nCut = 0 := by omega
      have hemp : oooBoundaryEdges D = ∅ := by rw [← hAllOOO]; subst hnc0; simp
      have : quadCapCount D = 0 := by
        unfold quadCapCount DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.quadCapIndices
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have hq := (Finset.mem_filter.mp hk).2
        have hooo : k ∈ oooBoundaryEdges D := by
          rcases hq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            exact (rawEar_edges_mem_ooo D h1).1 |> fun hm => (Finset.mem_filter.mp hm).2⟩
        rw [hemp] at hooo; simp at hooo
      omega
    have hwl := DiskCovering.N30.Lower.Residual.Frontend.Realization.ooo_whitelist_on_cover D hT hm30 (by omega) hnc1 dec
    simp only [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at hwl
    rcases hwl with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
        ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    all_goals try (exfalso; have hs := hsingle_of_all_one (hall_one_of_sum_eq rfl) ⟨0, by omega⟩
                   have : 1 ≤ singleEarCount D := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
                   omega)
    have hcf2 : ∀ i : Fin 1, dec.capFaces i = 2 := fun i => by
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi0; have := dec.capFaces_sum; rw [Fin.sum_univ_one] at this; exact this
    exact ⟨1, 2, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO,
      fun i => by rw [hcf2 i], Or.inr ⟨hB18, rfl, hcf2, he10, hq1⟩⟩

/-- Every face of a `dec` cap (`excisedFaces` or `backFace`) avoids `DeepSites D` (`d = 1` or any `d`). -/
lemma dec_cap_faces_no_deep (D : RadialStrictVoronoiCover 30 radius)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (i : Fin nCut) :
    (∀ f ∈ dec.excisedFaces i, ∀ z ∈ DeepSites D, z ∉ f.val) ∧
    (∀ z ∈ DeepSites D, z ∉ (dec.backFace i).val) := by
  refine ⟨fun f hf z hz hzin =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
      (hExcB i f hf hzin), fun z hz hzin => ?_⟩
  have hO := Finset.mem_of_mem_inter_left (by rw [hBackSOO i]; simp : D.boundary.owner (dec.startIdx i) ∈ (dec.backFace i).val ∩ BoundarySites D)
  have hne : z ≠ D.boundary.owner (dec.startIdx i) := fun h =>
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz)
      (h ▸ D.boundary.owner_boundary _)
  exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
    (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (dec.backFace i) hne hzin hO))
    (D.boundary.owner_boundary _)

/-- Under `∀ c, dec.capFaces c = 1` and `17 ≤ D.B`, `dec.backFace` is injective. -/
private lemma dec_backFace_inj_of_all_one (D : RadialStrictVoronoiCover 30 radius)
    (_hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (_hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (_h1 : ∀ c : Fin nCut, dec.capFaces c = 1) :
    Function.Injective dec.backFace := dec.backFace_inj


set_option maxHeartbeats 800000 in
/-- **Unconditional `a4` Exclusion (`m1`: `B ∈ {17, 18, 19}, d = 1`)**:
NO `w ∈ singlePocketSites D \ attachedLeafSites D` can have `|N(w) ∩ deepShellSites D| ≤ 1`.
(Kills `IsDualChordVertex D w` via `make_dual_ear_cap` at `m1`, `a4 = 4,801,210 > bg19 = 4,327,853`,
with zero assumptions on `e1, e2, a, c1, c2, k*`!) -/
theorem no_singlePocket_deepShell_le_one_of_d1 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB1719 : 17 ≤ D.B ∧ D.B ≤ 19)
    (hd1 : deepCount D = 1)
    {w : Fin D.m} (hwS : w ∈ singlePocketSites D) (hwNL : w ∉ attachedLeafSites D)
    (hle1 : (neighbors D.center w ∩ deepShellSites D).card ≤ 1) : False := by
  have hU := hT.1; have hc := ncConsts_sound
  have hDual : IsDualChordVertex D w :=
    (singlePocket_not_leaf_deepShell_dichotomy D hwS hwNL).resolve_left (fun h => Nat.not_lt_of_ge h (Nat.lt_succ_of_le hle1))
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
  have hwSh : w ∈ ShellSites D := (Finset.mem_filter.mp hwP).1
  have hwInt : w ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D hwSh
  have hw_nb : w ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  -- `1 ≤ |N(w) ∩ deepShellSites D|` by `interior_graph_connected`.
  have hge1 : 1 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
    have hv0I := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀
    have hreach := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.interior_graph_connected D hT
      ⟨w, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hwInt⟩
      ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hv0I⟩
    have hne_wv : w ≠ v₀ := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hwSh (h ▸ hv₀)
    obtain ⟨u, hwu, _⟩ := Relation.ReflTransGen.cases_head hreach |>.resolve_left (fun h => hne_wv (congrArg Subtype.val h))
    have huI : u.val ∈ D.interiorSites := (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ u.property
    have huD : u.val ∉ DeepSites D := fun h => (Finset.mem_filter.mp hwP).2 u.val h hwu
    have huSh : u.val ∈ ShellSites D := by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D u.val with hB | hS | hD
      · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D u.val).mp huI hB).elim
      · exact hS
      · exact (huD hD).elim
    have huDS : u.val ∈ deepShellSites D := by
      by_contra hnot
      have huP : u.val ∈ pureShellSites D := Finset.mem_filter.mpr ⟨huSh, fun z hz hadj =>
        hnot (Finset.mem_filter.mpr ⟨huSh, z, hz, hadj⟩)⟩
      exact (Finset.mem_filter.mp hwS).2 u.val huP hwu
    exact Finset.card_pos.mpr ⟨u.val, Finset.mem_inter.mpr
      ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hwu, huDS⟩⟩
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (le_antisymm hle1 hge1)
  have hv_mem : v ∈ neighbors D.center w ∩ deepShellSites D := by rw [hv_eq]; simp
  have hv_adj : VoronoiAdjacent D.center w v :=
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hv_mem).1
  have hv_ds : v ∈ deepShellSites D := (Finset.mem_inter.mp hv_mem).2
  have hv_int : v ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hv_ds).1
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO, hcf_le2, hcl_dec⟩ :=
    canonical_ooo_classified D hT hm30 hB1719.1
  -- Cyclic star around `w` (`kw ≥ 4`), rooted at `nbr s0 = v`.
  let kw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center w).card
  have hkw4 : 4 ≤ kw := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D hwInt
  obtain ⟨nbr, F, hcyc⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hw_nb (k := kw) rfl
  have hnbr_inj : Function.Injective nbr := fun a b hab => F.injective (by rw [(hcyc a).2, (hcyc b).2, hab])
  have hnbr_surj : Function.Surjective nbr := by
    have hcard : Fintype.card (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center w) = kw := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.symm)),
          Fintype.card_coe]
    exact ((Fintype.bijective_iff_injective_and_card nbr).mpr ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
  obtain ⟨s0, hs0_v⟩ := hnbr_surj ⟨v, hv_adj⟩
  have hverts (i : Fin kw) : (F i).val.val = {w, (nbr i).val, (nbr (finRotate kw i)).val} := by
    rw [(hcyc i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)).complete_faces, (hcyc i).1]
  have hdir_f (i : Fin kw) : ((nbr i).val, (nbr (finRotate kw i)).val) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F i).val) := by
    let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)
    have hp := st.positive; rw [(hcyc i).1] at hp
    have hne2 : (nbr i).val ≠ (nbr (finRotate kw i)).val := fun h => by
      have heq := congrArg Fin.val (hnbr_inj (Subtype.ext h))
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at heq
      have := i.isLt; by_cases h1 : i.val + 1 < kw
      · rw [Nat.mod_eq_of_lt h1] at heq; omega
      · rw [show i.val + 1 = kw by omega, Nat.mod_self] at heq; omega
    rw [directedEdges_positiveTriangle_of_pos_orient D (F i).val (nbr i).property.1 hne2 (nbr _).property.1.symm (hverts i) hp]; simp
  have hF_inj : Function.Injective (fun i : Fin kw => (F i).val) := fun a b h => F.injective (Subtype.ext h)
  -- All `kw - 1` neighbors `b_0:= nbr (rotPow kw 1 s0)..., b_t:= nbr (rotPow kw (kw - 1) s0)` (`t = kw - 2 ≥ 2`) lie in `BoundarySites D`.
  let s_b : Fin kw := rotPow kw 1 s0
  let t : ℕ := kw - 2
  have ht_ge2 : 2 ≤ t := by omega
  have hnb_is_B (r : ℕ) (hr : r ≤ t) : (nbr (rotPow kw r s_b)).val ∈ BoundarySites D := by
    let idx := rotPow kw r s_b
    have hne_s0 : idx ≠ s0 := fun h => by
      have h1 : rotPow kw (1 + r) s0 = rotPow kw 0 s0 := by
        dsimp only [idx, s_b, rotPow] at h ⊢; rw [← Function.iterate_add_apply, add_comm] at h; exact h
      have := rotPow_inj_lt (by omega) (by omega) h1; omega
    have hnv : (nbr idx).val ≠ v := fun h => hne_s0 (hnbr_inj (Subtype.ext (h.trans (congrArg Subtype.val hs0_v).symm)))
    rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D (nbr idx).val with hB | hS | hD
    · exact hB
    · exfalso
      by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center (nbr idx).val z
      · have hm : (nbr idx).val ∈ neighbors D.center w ∩ deepShellSites D := Finset.mem_inter.mpr
          ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (nbr idx).property,
           Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        rw [hv_eq, Finset.mem_singleton] at hm; exact hnv hm
      · push Not at hDS
        exact (Finset.mem_filter.mp hwS).2 _ (Finset.mem_filter.mpr ⟨hS, hDS⟩) (nbr idx).property
    · exact ((Finset.mem_filter.mp hwP).2 _ hD (nbr idx).property).elim
  let bs : Fin (t + 1) → Fin D.B := fun r =>
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D (nbr (rotPow kw r.val s_b)).val).mp (hnb_is_B r.val (by omega))).choose
  have hbs_eq (r : Fin (t + 1)) : D.boundary.owner (bs r) = (nbr (rotPow kw r.val s_b)).val :=
    ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hnb_is_B r.val (by omega))).choose_spec
  have hbs_inj : Function.Injective bs := fun a b hab => by
    have h1 := congrArg D.boundary.owner hab; rw [hbs_eq, hbs_eq] at h1
    exact Fin.ext (rotPow_inj_lt (by omega) (by omega) (hnbr_inj (Subtype.ext h1)))
  have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (hbs_inj h); dsimp only at this; omega
  let fs : Fin t → D.Face := fun i => (F (rotPow kw i.val s_b)).val
  have hfs_inj : Function.Injective fs := fun a b hab =>
    Fin.ext (rotPow_inj_lt (by omega) (by omega) (hF_inj hab))
  have hfs_val (i : Fin t) : (fs i).val = {w, D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
    rw [hbs_eq, hbs_eq]; simpa [fs, rotPow_succ] using hverts (rotPow kw i.val s_b)
  have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩),
      D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
    rw [hbs_eq, hbs_eq]; simpa [fs, rotPow_succ] using hdir_f (rotPow kw i.val s_b)
  obtain ⟨ch⟩ := build_star_chord_chain D hT hm30 (by omega) dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
    t (by omega) bs fs (fun _ => w) (fun _ => hwInt) hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
  -- Use `IsDualChordVertex D w` to prove `2 ≤ (Finset.univ.filter fun i => (ch.absOpt i).isSome).card`.
  have h2_abs : 2 ≤ (Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true).card := by
    rcases hDual with ⟨b1, b2, b3, hb1B, hb2B, hb3B, hb12, hb23, hb13, hwb1, hwb2, hwb3, h12, h23, hnb12, hnb23⟩
    have hidx (b : Fin D.m) (hbB : b ∈ BoundarySites D) (hwb : VoronoiAdjacent D.center w b) :
        ∃ r : Fin (t + 1), D.boundary.owner (bs r) = b := by
      obtain ⟨j, hj⟩ := hnbr_surj ⟨b, hwb⟩
      obtain ⟨m, hm_lt, hm_eq⟩ := exists_rotPow_eq s0 j
      have hm_ne0 : m ≠ 0 := fun h0 => by
        subst h0; rw [rotPow_zero] at hm_eq
        have : v = b := (congrArg Subtype.val hs0_v).symm.trans ((congrArg Subtype.val (congrArg nbr hm_eq)).trans (congrArg Subtype.val hj))
        exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (this ▸ hbB)
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [hbs_eq]; dsimp only
      have hrot : rotPow kw (m - 1) s_b = j := by
        dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply, show m - 1 + 1 = m by omega]; exact hm_eq
      rw [hrot]; exact congrArg Subtype.val hj
    obtain ⟨r1, hr1⟩ := hidx b1 hb1B hwb1
    obtain ⟨r2, hr2⟩ := hidx b2 hb2B hwb2
    obtain ⟨r3, hr3⟩ := hidx b3 hb3B hwb3
    have hpair_step (ra rb : Fin (t + 1)) (hrab : ra ≠ rb)
        (hadj : VoronoiAdjacent D.center (D.boundary.owner (bs ra)) (D.boundary.owner (bs rb)))
        (hncon : ¬ ∃ j : Fin D.B, ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) =
          {D.boundary.owner (bs ra), D.boundary.owner (bs rb)}) :
        ∃ i : Fin t, (ch.absOpt i).isSome = true ∧
          ((i.val = ra.val ∧ ra.val + 1 = rb.val) ∨ (i.val = rb.val ∧ rb.val + 1 = ra.val)) := by
      obtain ⟨g, hg⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
        (show VoronoiAdjacent D.center w (D.boundary.owner (bs ra)) by rw [hbs_eq]; exact (nbr _).property)
        hadj
        (show VoronoiAdjacent D.center (D.boundary.owner (bs rb)) w by rw [hbs_eq]; exact (nbr _).property.symm)
      obtain ⟨ig, hig⟩ := F.surjective ⟨g, by rw [hg]; simp⟩
      have hgv := hverts ig; rw [show (F ig).val = g from congrArg Subtype.val hig, hg] at hgv
      have hnb_eq (r : Fin (t + 1)) : (nbr (rotPow kw r.val s_b)).val = D.boundary.owner (bs r) := (hbs_eq r).symm
      have hin (r : Fin (t + 1)) (hm : D.boundary.owner (bs r) ∈ ({w, (nbr ig).val, (nbr (finRotate kw ig)).val} : Finset (Fin D.m))) :
          ig = rotPow kw r.val s_b ∨ finRotate kw ig = rotPow kw r.val s_b := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary _)).elim
        · left; exact hnbr_inj (Subtype.ext (h.symm.trans (hnb_eq r).symm))
        · right; exact hnbr_inj (Subtype.ext (h.symm.trans (hnb_eq r).symm))
      have ha_m := hin ra (by rw [← hgv]; simp)
      have hb_m := hin rb (by rw [← hgv]; simp)
      have hstep_r (x y : Fin (t + 1)) (h1 : ig = rotPow kw x.val s_b) (h2 : finRotate kw ig = rotPow kw y.val s_b) :
          x.val + 1 = y.val := by
        have hrot : rotPow kw (1 + (x.val + 1)) s0 = rotPow kw (1 + y.val) s0 := by
          have h' : finRotate kw (rotPow kw x.val s_b) = rotPow kw y.val s_b := h1 ▸ h2
          rw [← rotPow_succ] at h'
          dsimp only [s_b, rotPow] at h' ⊢
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h'
          rwa [show x.val + 1 + 1 = 1 + (x.val + 1) by omega, show y.val + 1 = 1 + y.val by omega] at h'
        have hxlt : x.val < t + 1 := x.isLt; have hylt : y.val < t + 1 := y.isLt
        by_cases hx_last : x.val = t
        · rw [hx_last, show 1 + (t + 1) = kw by omega, rotPow_self] at hrot
          have h0 : rotPow kw 0 s0 = rotPow kw (1 + y.val) s0 := by rwa [rotPow_zero]
          have := rotPow_inj_lt (by omega) (by omega) h0; omega
        · have := rotPow_inj_lt (by omega) (by omega) hrot; omega
      have hnot_none (i : Fin t) (hi_eq : (i.val = ra.val ∧ ra.val + 1 = rb.val) ∨ (i.val = rb.val ∧ rb.val + 1 = ra.val)) :
          (ch.absOpt i).isSome = true := by
        by_contra hf; rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf
        have h1 : ch.hStep i = 1 := by rw [ch.hStep_eq i, hf]
        have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
          have := ch.hStep_end i; rw [h1] at this; exact this
        refine hncon ⟨bs ⟨i.val, by omega⟩, ?_⟩
        rw [hn]
        rcases hi_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have e1 : (⟨i.val, by omega⟩ : Fin (t + 1)) = ra := Fin.ext hA
          have e2 : (⟨i.val + 1, by omega⟩ : Fin (t + 1)) = rb := Fin.ext (by dsimp; omega)
          rw [e1, e2]
        · have e1 : (⟨i.val, by omega⟩ : Fin (t + 1)) = rb := Fin.ext hA
          have e2 : (⟨i.val + 1, by omega⟩ : Fin (t + 1)) = ra := Fin.ext (by dsimp; omega)
          rw [e1, e2, Finset.pair_comm]
      rcases ha_m with ha1 | ha2 <;> rcases hb_m with hb1 | hb2
      · exact (hrab (Fin.ext (rotPow_inj_lt (by omega) (by omega) (ha1.symm.trans hb1)))).elim
      · have hs := hstep_r ra rb ha1 hb2
        exact ⟨⟨ra.val, by omega⟩, hnot_none ⟨ra.val, by omega⟩ (Or.inl ⟨rfl, hs⟩), Or.inl ⟨rfl, hs⟩⟩
      · have hs := hstep_r rb ra hb1 ha2
        exact ⟨⟨rb.val, by omega⟩, hnot_none ⟨rb.val, by omega⟩ (Or.inr ⟨rfl, hs⟩), Or.inr ⟨rfl, hs⟩⟩
      · have h3 : rotPow kw ra.val s_b = rotPow kw rb.val s_b := ha2.symm.trans hb2
        exact (hrab (Fin.ext (rotPow_inj_lt (by omega) (by omega) h3))).elim
    obtain ⟨i1, hi1_s, hi1_p⟩ := hpair_step r1 r2 (fun h => hb12 (by rw [← hr1, ← hr2, h])) (by rw [hr1, hr2]; exact h12) (by rw [hr1, hr2]; exact hnb12)
    obtain ⟨i2, hi2_s, hi2_p⟩ := hpair_step r2 r3 (fun h => hb23 (by rw [← hr2, ← hr3, h])) (by rw [hr2, hr3]; exact h23) (by rw [hr2, hr3]; exact hnb23)
    have hi_ne : i1 ≠ i2 := fun h => by
      subst h
      rcases hi1_p with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hi2_p with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact hb12 (by rw [← hr1, ← hr2]; exact congrArg (fun r => D.boundary.owner (bs r)) (Fin.ext (by omega)))
      · exact hb13 (by rw [← hr1, ← hr3]; exact congrArg (fun r => D.boundary.owner (bs r)) (Fin.ext (by omega)))
      · exact hb13 (by rw [← hr1, ← hr3]; exact congrArg (fun r => D.boundary.owner (bs r)) (Fin.ext (by omega)))
      · exact hb23 (by rw [← hr2, ← hr3]; exact congrArg (fun r => D.boundary.owner (bs r)) (Fin.ext (by omega)))
    have hsub : ({i1, i2} : Finset (Fin t)) ⊆ Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
    have := Finset.card_le_card hsub; rwa [Finset.card_pair hi_ne] at this
  -- Since `2 ≤ |absOpt.isSome|`, we have `2 ≤ nCut`, so `hcl_dec` forces `∀ c, dec.capFaces c = 1`.
  have hall_one : ∀ c : Fin nCut, dec.capFaces c = 1 := by
    rcases hcl_dec with ⟨h1, _⟩ | ⟨_, hn1, _⟩
    · exact h1
    · exfalso
      have hcard_le : (Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true).card ≤ nCut := by
        have hlt0 : 0 < nCut := by omega
        let f : Fin t → Fin nCut := fun i => (ch.absOpt i).getD ⟨0, hlt0⟩
        have hinj : Set.InjOn f ((Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true) : Set (Fin t)) := by
          intro i hi j hj heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
          cases hci : ch.absOpt i with
          | none => rw [hci] at hi; cases hi
          | some ci => cases hcj : ch.absOpt j with
            | none => rw [hcj] at hj; cases hj
            | some cj => simp only [f, hci, hcj, Option.getD_some] at heq; exact ch.hAbs_inj i j ci hci (by rwa [heq])
        calc _ = ((Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = nCut := Finset.card_fin nCut
      omega
  -- Hence `4 ≤ ch.hAct` (`t ≥ 2` and `≥ 2` absorbed ears).
  have hh_ge4 : 4 ≤ ch.hAct := by
    rw [ch.hAct_eq]
    have hsum : (∑ i : Fin t, ch.hStep i) = t + (Finset.univ.filter fun i : Fin t => (ch.absOpt i).isSome = true).card := by
      have hs : ∀ i : Fin t, ch.hStep i = 1 + (if (ch.absOpt i).isSome then 1 else 0) := by
        intro i; rw [ch.hStep_eq i]; cases ch.absOpt i with
        | none => simp
        | some c => simp [hall_one c]
      simp_rw [hs, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin]
    omega
  -- Build `F_full = {F s0, F (rotPow kw (kw - 1) s0)} ∪ fanSub ∪ ch.exc_all` (`card = ch.hAct + 2`, `ws = [b_0, v, b_t]`, `m=2, s=1`).
  let fanSub : Finset D.Face := Finset.univ.image fs
  let f0 : D.Face := (F s0).val
  let fL : D.Face := (F (rotPow kw (kw - 1) s0)).val
  have hF_inj : Function.Injective (fun i : Fin kw => (F i).val) := fun a b h => F.injective (Subtype.ext h)
  have hf0_ne_fL : f0 ≠ fL := fun h => by
    have h' : (F (rotPow kw 0 s0)).val = (F (rotPow kw (kw - 1) s0)).val := by simpa [f0, fL, rotPow_zero] using h
    have := rotPow_inj_lt (by omega) (by omega) (hF_inj h'); omega
  have hdisj_fan_exc : Disjoint fanSub ch.exc_all :=
    Finset.disjoint_left.mpr fun f hf he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (ch.hExc_sub_B (fs i) he (by rw [hfs_val i]; simp))
  have hnot_fan (a : ℕ) (ha : a < kw) (hbd : a = 0 ∨ a = kw - 1) : (F (rotPow kw a s0)).val ∉ fanSub := fun hm => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have h1 : rotPow kw (1 + i.val) s0 = rotPow kw a s0 := by
      have := hF_inj hi; dsimp only [fs, s_b, rotPow] at this ⊢; rwa [← Function.iterate_add_apply, add_comm] at this
    have := rotPow_inj_lt (by omega) ha h1; omega
  let F_sub : Finset D.Face := fanSub ∪ ch.exc_all
  let F_full : Finset D.Face := ({f0, fL} : Finset D.Face) ∪ F_sub
  have hdisj_2 : Disjoint ({f0, fL} : Finset D.Face) F_sub := by
    refine Finset.disjoint_left.mpr fun f h2 hsub => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases Finset.mem_union.mp hsub with hfan | hexc
    · rcases h2 with rfl | rfl
      · exact hnot_fan 0 (by omega) (Or.inl rfl) hfan
      · exact hnot_fan (kw - 1) (by omega) (Or.inr rfl) hfan
    · have hw_in : w ∈ f.val := by rcases h2 with rfl | rfl <;> (rw [hverts]; simp)
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (ch.hExc_sub_B f hexc hw_in)
  have hF_full_card : F_full.card = ch.hAct + 2 := by
    have ht_le : t ≤ ch.hAct := by
      rw [ch.hAct_eq]; calc t = ∑ _i : Fin t, 1 := by simp
        _ ≤ ∑ i : Fin t, ch.hStep i := Finset.sum_le_sum fun i _ => ch.hStep_pos i
    rw [Finset.card_union_of_disjoint hdisj_2, Finset.card_pair hf0_ne_fL,
        Finset.card_union_of_disjoint hdisj_fan_exc, Finset.card_image_of_injective _ hfs_inj,
        Finset.card_fin, ch.exc_card]
    omega
  have hnoD_full : ∀ f ∈ F_full, ∀ z ∈ DeepSites D, z ∉ f.val := by
    intro f hf z hz hzin
    rcases Finset.mem_union.mp hf with h2 | hsub
    · have hw_in : w ∈ f.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl <;> (rw [hverts]; simp)
      have hne : z ≠ w := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hwSh (h ▸ hz)
      exact (Finset.mem_filter.mp hwP).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hzin hw_in).symm
    · rcases Finset.mem_union.mp hsub with hfan | hexc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan
        have hne : z ≠ w := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) hwSh (h ▸ hz)
        exact (Finset.mem_filter.mp hwP).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (fs i) hne hzin (by rw [hfs_val i]; simp)).symm
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (ch.hExc_sub_B f hexc hzin)
  have harea_full : (∑ f ∈ F_full, scaledFaceArea D f) =
      (∑ j ∈ ch.arc_all, scaledSectorArea D j) +
      (cross (scaledCenter D v) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
       cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D v) / 2) := by
    rw [Finset.sum_union hdisj_2, Finset.sum_pair hf0_ne_fL, Finset.sum_union hdisj_fan_exc,
        Finset.sum_image (fun a _ b _ h => hfs_inj h)]
    have hfan := star_arc_area_sum D hw_nb nbr F hcyc hnbr_inj (by omega) s_b t
    have hfan_eq : (∑ i : Fin t, scaledFaceArea D (fs i)) =
        cross (scaledCenter D w) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
        cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D w) / 2 +
        ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
      rw [show (∑ i : Fin t, scaledFaceArea D (fs i)) = ∑ i : Fin t, scaledFaceArea D (F (rotPow kw i.val s_b)).val from rfl, hfan]
      congr 1; · congr 1 <;> rw [hbs_eq]; simp [rotPow_zero]
      · exact Finset.sum_congr rfl fun i _ => by rw [hbs_eq, hbs_eq]
    have htri (i : Fin kw) : scaledFaceArea D (F i).val =
        cross (scaledCenter D w) (scaledCenter D (nbr i).val) / 2 +
        cross (scaledCenter D (nbr i).val) (scaledCenter D (nbr (finRotate kw i)).val) / 2 +
        cross (scaledCenter D (nbr (finRotate kw i)).val) (scaledCenter D w) / 2 := by
      let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hw_nb (nbr i)
      have hp := st.positive; rw [(hcyc i).1] at hp
      have hne2 : (nbr i).val ≠ (nbr (finRotate kw i)).val := fun h => by
        have heq := congrArg Fin.val (hnbr_inj (Subtype.ext h))
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at heq
        have := i.isLt; by_cases h1 : i.val + 1 < kw
        · rw [Nat.mod_eq_of_lt h1] at heq; omega
        · rw [show i.val + 1 = kw by omega, Nat.mod_self] at heq; omega
      exact scaledFaceArea_of_pos_orient D (F i).val (nbr i).property.1 hne2 (nbr _).property.1.symm (hverts i) hp
    have ht0 := htri s0; have htL := htri (rotPow kw (kw - 1) s0)
    have hnb_v : (nbr s0).val = v := congrArg Subtype.val hs0_v
    have hnb_b0 : (nbr (finRotate kw s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) := by rw [hbs_eq]; simp [s_b, rotPow]
    have hnb_bt : (nbr (rotPow kw (kw - 1) s0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
      rw [hbs_eq]; congr 2; dsimp only [s_b, rotPow]; rw [← Function.iterate_add_apply]; congr 1; omega
    have hrL : finRotate kw (rotPow kw (kw - 1) s0) = s0 := by
      rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self]
    rw [hnb_v, hnb_b0] at ht0; rw [hnb_bt, hrL, hnb_v] at htL
    change scaledFaceArea D f0 = _ at ht0; change scaledFaceArea D fL = _ at htL
    rw [ht0, htL, hfan_eq, ch.hsum_area]; dsimp [cross]; ring
  have hw_len : 0 < length (scaledCenter D w) := by
    have h0 := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center w (D.boundary.owner (bs ⟨0, by omega⟩)) by rw [hbs_eq]; simpa [rotPow_zero] using (nbr s_b).property)).1
    have hM : 358 / 100 ≤ M0 := le_trans (by norm_num [ocMLoK, ocK]) hc.2.2.2.1
    nlinarith only [h0, hM, upperRadius_pos]
  set d := ∑ j : Fin ch.hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))
  have hd_lt_pi : d < Real.pi := ch.hdp_all hw_len fun r =>
    (interior_adj_boundary_angle_bound D hU (by rw [hbs_eq]; exact (nbr (rotPow kw r.val s_b)).property)).2.1
  have hd_d2 : d ≤ (ncD2HiK : ℝ) / ocK :=
    dcap_two_step D hU ch.hEnd (by rw [hbs_eq]; simpa [rotPow_zero] using (nbr s_b).property.symm)
      (by rw [hbs_eq]; exact (nbr (rotPow kw t s_b)).property) hd_lt_pi
  -- Instantiate `"a4"` at `m1 = (-1, 1, 1370000)`.
  have hrm1 := checkCapRowsMeta_parts.2.1
  have hfa4 : ocCapCerts_m1.find? (fun z => z.1 == "a4") =
      some ("a4", 4, 2, 1, 1318836, 1183162, 0, false, 1, [2500000, 2500000], 1050000, 5000002, 3473016, 4801210) := rfl
  obtain ⟨hrow_a4, hmeta_a4, _⟩ := capRow_lookup checkCapCerts_m1_ok hrm1 hfa4
  have hfe1 : ocCapCerts_m1.find? (fun z => z.1 == "e1") =
      some ("e1", 2, 1, 0, 439612, 565166, 1, false, 1, [500000], 500000, 447601, 2513043, 1078394) := rfl
  obtain ⟨hrow_e1, hmeta_e1, _⟩ := capRow_lookup checkCapCerts_m1_ok hrm1 hfe1
  have hAbh_m1 : 0 ≤ A0 + (1370000 : ℝ) / ocK := Abh_nonneg_of_nonneg (by decide)
  obtain ⟨Cw, hCw_a, hCw_f, hCw_k⟩ := occap_of_star_sum D hU (by decide) hAbh_m1 hrow_a4 hmeta_a4
    (bs ⟨0, by omega⟩) ch.hAct hh_ge4 ch.hAct_le_B F_full (by rw [hF_full_card]; dsimp only; omega) hnoD_full
    [D.boundary.owner (bs ⟨0, by omega⟩), v, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
    (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
    (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f0
          (fun h => by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (h ▸ D.boundary.owner_boundary _))
          (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts, hbs_eq]; simp [s_b, rotPow])
          (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts, congrArg Subtype.val hs0_v]; simp)
      · exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D fL
          (fun h => by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at h; exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (h.symm ▸ D.boundary.owner_boundary _))
          (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; rw [hverts]
              have hrL : finRotate kw (rotPow kw (kw - 1) s0) = s0 := by rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self]
              rw [hrL, congrArg Subtype.val hs0_v]; simp)
          (by dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hidx : rotPow kw t s_b = rotPow kw (kw - 1) s0 := by
                change (finRotate kw)^[t] ((finRotate kw)^[1] s0) = (finRotate kw)^[kw - 1] s0
                rw [← Function.iterate_add_apply]; exact congrArg (fun n => (finRotate kw)^[n] s0) (by omega)
              rw [hverts, hbs_eq ⟨t, by omega⟩, hidx]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    rfl (by rw [← ch.arc_eq, harea_full, Fin.sum_univ_two]; simp)
    hd_lt_pi hd_d2
    ⟨fun _ => by
        have h1 := (scaledFootprintHalfAngle_mem D hU (bs ⟨0, by omega⟩)).1
        have h2 := (scaledFootprintHalfAngle_mem D hU (bs ⟨t, by omega⟩)).1
        have hle := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr (by decide : ncD2HiK ≤ 1318836)) ocK_posR.le
        rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]
        dsimp only [d] at hd_d2; linarith only [hd_d2, h1, h2, hle],
     fun h => by cases h⟩
  -- Build standalone `m1` `"e1"` caps for all unabsorbed `c: Fin nCut`.
  let absSet : Finset (Fin nCut) := Finset.univ.biUnion fun i : Fin t =>
    match ch.absOpt i with | none => ∅ | some c => {c}
  let remList : List (Fin nCut) := (Finset.univ \ absSet).toList
  have hmk_dec (c : Fin nCut) : ∃ C : OCCap D (-1) 1 1370000,
      C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧ C.costK = 1078394 :=
    make_dec_cap D hT (by decide) hAbh_m1 dec c (Or.inl (hall_one c)) hrow_e1 hmeta_e1
      ⟨by rw [hall_one c], rfl, rfl, by rw [hall_one c]; rfl, rfl, rfl, rfl, rfl⟩
      (dec_cap_faces_no_deep D dec hExcB hBackSOO c).1
  choose fDec hfDec_a hfDec_f hfDec_k using hmk_dec
  let caps : List (OCCap D (-1) 1 1370000) := Cw :: remList.map fDec
  have hrem_nodup : remList.Nodup := Finset.nodup_toList _
  have hpw_arc : caps.Pairwise fun c1 c2 => Disjoint c1.arc c2.arc := by
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨c, hc_r, rfl⟩ := List.mem_map.mp ha
      rw [hCw_a, ← ch.arc_eq, hfDec_a c]
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      have hc_na : c ∉ absSet := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hc_r)).2
      by_cases hhit : ∃ (i : Fin t) (c' : Fin nCut), ch.absOpt i = some c' ∧ j ∈ dec.arcEdges c'
      · obtain ⟨i, c', hi, hjc'⟩ := hhit
        have heq : c' = c := by by_contra hne; exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hjc' hj2
        subst heq; exact hc_na (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩)
      · push Not at hhit
        obtain ⟨i, hi_ord, rfl⟩ := ch.hNoExc_arc j hj1 hhit
        have hstep1 : ch.hStep i = 1 := by rw [ch.hStep_eq i, hi_ord]
        have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
          have := ch.hStep_end i; rw [hstep1] at this; exact this
        have hbf := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (bs ⟨i.val, by omega⟩)
          (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
        have hooo : bs ⟨i.val, by omega⟩ ∈ oooBoundaryEdges D := by
          rw [← hAllOOO, Finset.mem_biUnion]; exact ⟨c, Finset.mem_univ c, hj2⟩
        have hapB : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D (bs ⟨i.val, by omega⟩) ∈ BoundarySites D := (Finset.mem_filter.mp hooo).2
        have hm := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (bs ⟨i.val, by omega⟩)).1
        rw [← hbf, hfs_val i] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ hapB)
        · exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D _).2.1 h
        · have hsp_j := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (bs ⟨i.val, by omega⟩)
          rw [hn] at hsp_j; exact hsp_j.2.2 h
    · exact List.Pairwise.map _ (fun a b hab => by rw [hfDec_a, hfDec_a]; exact dec.arcEdges_disj hab) hrem_nodup
  have hpw_fac : caps.Pairwise fun c1 c2 => Disjoint c1.faces c2.faces := by
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨c, hc_r, rfl⟩ := List.mem_map.mp ha
      have hc_na : c ∉ absSet := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hc_r)).2
      rw [hCw_f, hfDec_f c]
      refine Finset.disjoint_left.mpr fun g hg1 hg2 => ?_
      have hg_not_exc : ∀ (i : Fin t) (c' : Fin nCut), ch.absOpt i = some c' → g ∉ dec.excisedFaces c' := by
        intro i c' hi hge
        have hne : c' ≠ c := fun h => hc_na (h ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩)
        rcases Finset.mem_insert.mp hg2 with rfl | hge2
        · have h3 : ((dec.backFace c).val ∩ BoundarySites D).card = 3 := by
            rw [Finset.inter_eq_left.mpr (hExcB c' _ hge), (dec.backFace c).card]
          have := hBackCard c; omega
        · exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hge hge2
      have hgw : w ∈ g.val := by
        rcases Finset.mem_union.mp hg1 with h2 | hsub
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; rcases h2 with rfl | rfl <;> (rw [hverts]; simp)
        · rcases Finset.mem_union.mp hsub with hfan | hexc
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan; rw [hfs_val i]; simp
          · exfalso; rw [ch.exc_eq] at hexc; obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp hexc
            cases hc' : ch.absOpt i with
            | none => rw [hc'] at hgi; simp at hgi
            | some c' => rw [hc'] at hgi; exact hg_not_exc i c' hc' hgi
      rcases Finset.mem_insert.mp hg2 with rfl | hge2
      · -- `dec.backFace c` contains `w`, so it must be one of `fanSub` (`f0`/`fL` contain `v`, so `c` can't be `dec.backFace c` since `v` is adjacent to `b_0` and `b_t`!).
        rcases Finset.mem_union.mp hg1 with h2 | hsub
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h_eq | h_eq
          · have hcard1 : ({w, v, D.boundary.owner (bs ⟨0, by omega⟩)} ∩ BoundarySites D).card ≤ 1 := by
              have hsub1 : ({w, v, D.boundary.owner (bs ⟨0, by omega⟩)} ∩ BoundarySites D) ⊆ {D.boundary.owner (bs ⟨0, by omega⟩)} := by
                intro u hu; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                rcases h1 with he | he | he
                · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (he ▸ h2)).elim
                · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (he ▸ h2)).elim
                · exact he
              exact (Finset.card_le_card hsub1).trans (by simp)
            have hvf0 : f0.val = {w, v, D.boundary.owner (bs ⟨0, by omega⟩)} := by
              rw [hverts, congrArg Subtype.val hs0_v, hbs_eq ⟨0, by omega⟩]; simp [s_b, rotPow]
            have := hBackCard c; rw [h_eq, hvf0] at this; omega
          · have hcard1 : ({w, D.boundary.owner (bs ⟨t, by omega⟩), v} ∩ BoundarySites D).card ≤ 1 := by
              have hsub1 : ({w, D.boundary.owner (bs ⟨t, by omega⟩), v} ∩ BoundarySites D) ⊆ {D.boundary.owner (bs ⟨t, by omega⟩)} := by
                intro u hu; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
                rcases h1 with he | he | he
                · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (he ▸ h2)).elim
                · exact he
                · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (he ▸ h2)).elim
              exact (Finset.card_le_card hsub1).trans (by simp)
            have hvfL : fL.val = {w, D.boundary.owner (bs ⟨t, by omega⟩), v} := by
              have hidx : rotPow kw t s_b = rotPow kw (kw - 1) s0 := by
                change (finRotate kw)^[t] ((finRotate kw)^[1] s0) = (finRotate kw)^[kw - 1] s0
                rw [← Function.iterate_add_apply]; exact congrArg (fun n => (finRotate kw)^[n] s0) (by omega)
              have hrL : finRotate kw (rotPow kw (kw - 1) s0) = s0 := by rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self]
              have hnb_bt : (nbr (rotPow kw (kw - 1) s0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
                rw [hbs_eq ⟨t, by omega⟩, hidx]
              have hnb_v : (nbr s0).val = v := congrArg Subtype.val hs0_v
              change (F (rotPow kw (kw - 1) s0)).val.val = _
              rw [hverts, hrL, hnb_bt, hnb_v]
            have := hBackCard c; rw [h_eq, hvfL] at this; omega
        · rcases Finset.mem_union.mp hsub with hfan | hexc
          · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hfan
            cases hc' : ch.absOpt i with
            | some c' =>
              have heq_f : dec.backFace c' = dec.backFace c := (ch.hAbs_spec i c' hc').2.2.trans hi
              have hsame : c' = c :=
                dec_backFace_inj_of_all_one D (by omega) dec hBackSOO hall_one
                  ((ch.hAbs_spec i c' hc').2.2.trans hi)
              subst hsame; exact hc_na (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩)
            | none =>
              have hstep1 : ch.hStep i = 1 := by rw [ch.hStep_eq i, hc']
              have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
                have := ch.hStep_end i; rw [hstep1] at this; exact this
              have hbf := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D (bs ⟨i.val, by omega⟩)
                (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
              have hsub2 : ({D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} : Finset _) =
                  {D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D 2 (dec.startIdx c))} := by
                have := hBackSOO c; rw [hall_one c, ← hi, hfs_val i] at this
                rw [← this]; ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (he | he) <;> exact ⟨by rw [he]; simp, he ▸ D.boundary.owner_boundary _⟩
                · rintro ⟨he | he | he, huB⟩
                  · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (he ▸ huB)).elim
                  · left; exact he
                  · right; exact he
              have hbad_pair (a b : Fin D.B) (hstep : D.boundary.next a = b) (hc_eq : ({a, b} : Finset _) = {dec.startIdx c, ownerStep D 2 (dec.startIdx c)}) : False := by
                have h1 : a ∈ ({dec.startIdx c, ownerStep D 2 (dec.startIdx c)} : Finset _) := by rw [← hc_eq]; simp
                have h2 : b ∈ ({dec.startIdx c, ownerStep D 2 (dec.startIdx c)} : Finset _) := by rw [← hc_eq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                have hneq_sc (p q : ℕ) (hp : p < D.B) (hq : q < D.B) (hpq : p ≠ q) :
                    ownerStep D p (dec.startIdx c) ≠ ownerStep D q (dec.startIdx c) := fun he => by
                  rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hpq ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ hp hq).mp he)
                rcases h1 with ha | ha <;> rcases h2 with hb | hb
                · exact hneq_sc 1 0 (by omega) (by omega) (by omega) (by
                    have := congrArg D.boundary.next ha; rw [hstep, hb] at this; exact this.symm)
                · exact hneq_sc 1 2 (by omega) (by omega) (by omega) (by
                    have := congrArg D.boundary.next ha; rw [hstep, hb] at this; exact this.symm)
                · exact hneq_sc 3 0 (by omega) (by omega) (by omega) (by
                    have := congrArg D.boundary.next ha; rw [hstep, hb] at this
                    exact (show ownerStep D 3 (dec.startIdx c) = D.boundary.next (ownerStep D 2 (dec.startIdx c)) from rfl).trans this.symm)
                · exact hneq_sc 3 2 (by omega) (by omega) (by omega) (by
                    have := congrArg D.boundary.next ha; rw [hstep, hb] at this
                    exact (show ownerStep D 3 (dec.startIdx c) = D.boundary.next (ownerStep D 2 (dec.startIdx c)) from rfl).trans this.symm)
              refine hbad_pair (bs ⟨i.val, by omega⟩) (bs ⟨i.val + 1, by omega⟩) hn ?_
              ext u; have := congrArg (D.boundary.owner u ∈ ·) hsub2
              simp only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] at this ⊢; exact this.to_iff
          · rw [ch.exc_eq] at hexc; obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp hexc
            cases hc' : ch.absOpt i with
            | none => rw [hc'] at hgi; simp at hgi
            | some c' => rw [hc'] at hgi; exact hg_not_exc i c' hc' hgi
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (hExcB c _ hge2 hgw)
    · refine List.Pairwise.map _ (fun a b hab => ?_) hrem_nodup
      rw [hfDec_f, hfDec_f]
      refine Finset.disjoint_left.mpr fun g h1 h2 => ?_
      rcases Finset.mem_insert.mp h1 with h1a | h1b <;> rcases Finset.mem_insert.mp h2 with h2a | h2b
      · exact hab (dec.backFace_inj (h1a.symm.trans h2a))
      · have h3 : (g.val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr (hExcB b _ h2b), g.card]
        rw [h1a] at h3; have := hBackCard a; omega
      · have h3 : (g.val ∩ BoundarySites D).card = 3 := by
          rw [Finset.inter_eq_left.mpr (hExcB a _ h1b), g.card]
        rw [h2a] at h3; have := hBackCard b; omega
      · exact Finset.disjoint_left.mp (dec.excisedFaces_disj hab) h1b h2b
  have hall_dec_in (c : Fin nCut) : dec.arcEdges c ⊆ caps.foldr (fun x s => x.arc ∪ s) ∅ := by
    by_cases hc_a : c ∈ absSet
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hc_a
      cases hc' : ch.absOpt i with
      | none => rw [hc'] at hi; simp at hi
      | some c' =>
        rw [hc', Finset.mem_singleton] at hi; subst hi
        intro j hj; simp only [caps, List.foldr_cons, Finset.mem_union]; left
        rw [hCw_a, ← ch.arc_eq]; exact ch.hAbs_in_arc i c hc' hj
    · intro j hj; simp only [caps, List.foldr_cons, Finset.mem_union]; right
      have hm : fDec c ∈ remList.map fDec := List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc_a⟩), rfl⟩
      have hfold : ∀ cs : List (OCCap D (-1) 1 1370000), ∀ x ∈ cs, x.arc ⊆ cs.foldr (fun y s => y.arc ∪ s) ∅ := by
        intro cs; induction cs with
        | nil => intro _ h; cases h
        | cons y yr ih => intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
                          · exact Finset.subset_union_left
                          · exact (ih x hxr).trans Finset.subset_union_right
      exact hfold _ _ hm (by rw [hfDec_a c]; exact hj)
  have hCovEars : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k →
      k ∈ caps.foldr (fun c s => c.arc ∪ s) ∅ ∧
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ caps.foldr (fun c s => c.arc ∪ s) ∅ := by
    intro k hk; obtain ⟨h1, h2⟩ := rawEar_edges_mem_ooo D hk
    rw [← hAllOOO, Finset.mem_biUnion] at h1 h2
    obtain ⟨c1, _, hc1⟩ := h1; obtain ⟨c2, _, hc2⟩ := h2
    exact ⟨hall_dec_in c1 hc1, hall_dec_in c2 hc2⟩
  have hB7_d1 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  have hNoTouch : ∀ k : Fin D.B, k ∉ caps.foldr (fun c s => c.arc ∪ s) ∅ →
      boundaryEdgeFace D k ∉ caps.foldr (fun c s => c.faces ∪ s) ∅ := by
    intro k hk hmem
    have hmem' : ∃ c ∈ caps, boundaryEdgeFace D k ∈ c.faces := by
      have : ∀ cs : List (OCCap D (-1) 1 1370000), boundaryEdgeFace D k ∈ cs.foldr (fun c s => c.faces ∪ s) ∅ → ∃ c ∈ cs, boundaryEdgeFace D k ∈ c.faces := by
        intro cs; induction cs with | nil => simp | cons y yr ih =>
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact ⟨y, List.mem_cons_self, h1⟩
          · obtain ⟨c, hc, hcf⟩ := ih h2; exact ⟨c, List.mem_cons_of_mem _ hc, hcf⟩
      exact this caps hmem
    have hno_ooo : k ∉ oooBoundaryEdges D := fun h => by
      rw [← hAllOOO, Finset.mem_biUnion] at h; obtain ⟨c, _, hc⟩ := h; exact hk (hall_dec_in c hc)
    obtain ⟨c, hc, hcf⟩ := hmem'
    rcases List.mem_cons.mp hc with rfl | hcr
    · rw [hCw_f] at hcf
      rcases Finset.mem_union.mp hcf with h2 | hsub
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        have hv_in : v ∈ (boundaryEdgeFace D k).val := by
          rcases h2 with heq | heq
          · rw [heq]; change v ∈ (F s0).val.val; rw [hverts, congrArg Subtype.val hs0_v]; simp
          · rw [heq]; change v ∈ (F (rotPow kw (kw - 1) s0)).val.val; rw [hverts]
            have hrL : finRotate kw (rotPow kw (kw - 1) s0) = s0 := by rw [← rotPow_succ, show kw - 1 + 1 = kw by omega, rotPow_self]
            rw [hrL, congrArg Subtype.val hs0_v]; simp
        have hw_in : w ∈ (boundaryEdgeFace D k).val := by
          rcases h2 with heq | heq
          · rw [heq]; change w ∈ (F s0).val.val; rw [hverts]; simp
          · rw [heq]; change w ∈ (F (rotPow kw (kw - 1) s0)).val.val; rw [hverts]; simp
        have hsub3 : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k), w, v} : Finset (Fin D.m)) ⊆ (boundaryEdgeFace D k).val := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k
          · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
          · exact hw_in
          · exact hv_in
        have hne_wv : w ≠ v := hv_adj.1
        have hne_kn : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
          D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) k
        have hw_nb' (j : Fin D.B) : w ≠ D.boundary.owner j := fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h ▸ D.boundary.owner_boundary j)
        have hv_nb' (j : Fin D.B) : v ≠ D.boundary.owner j := fun h => (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D v).mp hv_int (h ▸ D.boundary.owner_boundary j)
        have h4 : 4 ≤ (boundaryEdgeFace D k).val.card := by
          calc 4 = ({D.boundary.owner k, D.boundary.owner (D.boundary.next k), w, v} : Finset _).card := by
                  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne_kn, (hw_nb' k).symm, (hv_nb' k).symm⟩),
                      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨(hw_nb' _).symm, (hv_nb' _).symm⟩),
                      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact hne_wv),
                      Finset.card_singleton]
            _ ≤ (boundaryEdgeFace D k).val.card := Finset.card_le_card hsub3
        rw [(boundaryEdgeFace D k).card] at h4; omega
      · rcases Finset.mem_union.mp hsub with hfan | hexc
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hfan
          have hsub_in (j : Fin D.B) (hj : j ∈ ({k, D.boundary.next k} : Finset (Fin D.B))) :
              j = bs ⟨i.val, by omega⟩ ∨ j = bs ⟨i.val + 1, by omega⟩ := by
            have hmem_f : D.boundary.owner j ∈ (fs i).val := by
              rw [hi]; rcases Finset.mem_insert.mp hj with hj1 | hj2
              · rw [hj1]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k
              · rw [Finset.mem_singleton.mp hj2]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k
            rw [hfs_val i] at hmem_f; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_f
            rcases hmem_f with h | h | h
            · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwInt (h.symm ▸ D.boundary.owner_boundary j)).elim
            · left; exact D.owner_injective h
            · right; exact D.owner_injective h
          have hk_s := hsub_in k (by simp)
          have hnk_s := hsub_in (D.boundary.next k) (by simp)
          have hk_in_arc : k ∈ ch.arc_all := by
            cases hc' : ch.absOpt i with
            | none =>
              have hs1 : ch.hStep i = 1 := by rw [ch.hStep_eq i, hc']
              have hne_k : k ≠ D.boundary.next k := fun h =>
                D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) k (congrArg D.boundary.owner h)
              have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by have := ch.hStep_end i; rw [hs1] at this; exact this
              rcases hk_s with hka | hka <;> rcases hnk_s with h | h
              · exact (hne_k (hka.trans h.symm)).elim
              · rw [hka]
                rw [ch.arc_eq]
                have hpref_ex : ∃ m < ch.hAct, ownerStep D m (bs ⟨0, by omega⟩) = bs ⟨i.val, by omega⟩ := by
                  let pr (r : ℕ) : ℕ := ∑ j : Fin t, if j.val < r then ch.hStep j else 0
                  have hpr0 : pr 0 = 0 := by simp [pr]
                  have hprs (r : ℕ) (hr : r < t) : pr (r + 1) = pr r + ch.hStep ⟨r, hr⟩ := by
                    dsimp only [pr]
                    have hs : ∀ j : Fin t, (if j.val < r + 1 then ch.hStep j else 0) =
                        (if j.val < r then ch.hStep j else 0) + (if j = ⟨r, hr⟩ then ch.hStep j else 0) := by
                      intro j; by_cases h1 : j.val < r
                      · have h2 : j ≠ ⟨r, hr⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
                        have hlt : j.val < r + 1 := by omega
                        simp [h1, h2, hlt]
                      · by_cases h2 : j.val = r
                        · have heq : j = ⟨r, hr⟩ := Fin.ext h2; rw [heq]; simp
                        · have hne : j ≠ ⟨r, hr⟩ := fun h => h2 (congrArg Fin.val h)
                          have hnl : ¬ j.val < r + 1 := by omega
                          simp [h1, hne, hnl]
                    simp_rw [hs]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
                  have hpr_st (r : ℕ) (hr : r ≤ t) : ownerStep D (pr r) (bs ⟨0, by omega⟩) = bs ⟨r, by omega⟩ := by
                    induction r with
                    | zero => rw [hpr0]; simp [ownerStep]
                    | succ n ih => rw [hprs n (by omega), ← ownerStep_add', ih (by omega), ch.hStep_end ⟨n, by omega⟩]
                  have hpr_lt : pr i.val < ch.hAct := by
                    have ht_eq : pr t = ch.hAct := by rw [ch.hAct_eq]; exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
                    have hle : pr (i.val + 1) ≤ pr t := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
                    have hs := hprs i.val i.isLt; rw [Fin.eta] at hs; have := ch.hStep_pos i; omega
                  exact ⟨pr i.val, hpr_lt, hpr_st i.val (by omega)⟩
                obtain ⟨m, hm, hmeq⟩ := hpref_ex
                exact Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, hmeq⟩
              · exfalso
                have h2eq : ownerStep D 2 (bs ⟨i.val, by omega⟩) = ownerStep D 0 (bs ⟨i.val, by omega⟩) := by
                  change D.boundary.next (D.boundary.next (bs ⟨i.val, by omega⟩)) = bs ⟨i.val, by omega⟩; rw [hn, ← hka, h]
                rw [ownerStep_eq_bs, ownerStep_eq_bs] at h2eq
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega : 2 < D.B) (by omega : 0 < D.B)).mp h2eq; omega
              · exact (hne_k (hka.trans h.symm)).elim
            | some c' =>
              have hsp_c := ch.hAbs_spec i c' hc'
              have h_or : (k = bs ⟨i.val, by omega⟩ ∧ D.boundary.next k = bs ⟨i.val + 1, by omega⟩) ∨
                  (k = bs ⟨i.val + 1, by omega⟩ ∧ D.boundary.next k = bs ⟨i.val, by omega⟩) := by
                have hne_k : k ≠ D.boundary.next k := fun h =>
                  D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D; omega) k (congrArg D.boundary.owner h)
                rcases hk_s with h1 | h1 <;> rcases hnk_s with h2 | h2
                · exact (hne_k (h1.trans h2.symm)).elim
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h2⟩
                · exact (hne_k (h1.trans h2.symm)).elim
              exfalso; rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have h12 : ownerStep D 1 (dec.startIdx c') = ownerStep D 2 (dec.startIdx c') := by
                  have hsp2 : ownerStep D 2 (dec.startIdx c') = bs ⟨i.val + 1, by omega⟩ := by
                    have h := hsp_c.2.1; rw [hall_one c', ← hsp_c.1] at h; exact h
                  rw [hsp2, show ownerStep D 1 (dec.startIdx c') = D.boundary.next (dec.startIdx c') from rfl,
                      hsp_c.1, ← h1, h2]
                rw [ownerStep_eq_bs, ownerStep_eq_bs] at h12
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c') (by omega : 1 < D.B) (by omega : 2 < D.B)).mp h12; omega
              · have h3 : ownerStep D 3 (dec.startIdx c') = ownerStep D 0 (dec.startIdx c') := by
                  have h2' : ownerStep D 2 (dec.startIdx c') = bs ⟨i.val + 1, by omega⟩ := by
                    have h := hsp_c.2.1; rw [hall_one c', ← hsp_c.1] at h; exact h
                  change D.boundary.next (ownerStep D 2 (dec.startIdx c')) = dec.startIdx c'
                  rw [h2', ← h1, h2, hsp_c.1]
                rw [ownerStep_eq_bs, ownerStep_eq_bs] at h3
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c') (by omega : 3 < D.B) (by omega : 0 < D.B)).mp h3; omega
          exact hk (by simp only [caps, List.foldr_cons, Finset.mem_union]; left; rw [hCw_a, ← ch.arc_eq]; exact hk_in_arc)
        · exact hno_ooo (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            have hm := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k).1
            exact ch.hExc_sub_B _ hexc hm⟩)
    · obtain ⟨c', _, rfl⟩ := List.mem_map.mp hcr
      rw [hfDec_f c'] at hcf
      rcases Finset.mem_insert.mp hcf with heq | hexc
      · have hsub : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) ⊆
            {D.boundary.owner (dec.startIdx c'), D.boundary.owner (ownerStep D 2 (dec.startIdx c'))} := by
          intro u hu
          rw [show (2 : ℕ) = dec.capFaces c' + 1 by rw [hall_one c'], ← hBackSOO c', ← heq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with hu1 | hu2
          · rw [hu1]; exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D k, D.boundary.owner_boundary _⟩
          · rw [hu2]; exact Finset.mem_inter.mpr ⟨DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩
        have h1 : k = dec.startIdx c' ∨ k = ownerStep D 2 (dec.startIdx c') := by
          have := hsub (Finset.mem_insert_self _ _); simpa only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] using this
        have h2 : D.boundary.next k = dec.startIdx c' ∨ D.boundary.next k = ownerStep D 2 (dec.startIdx c') := by
          have := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); simpa only [Finset.mem_insert, Finset.mem_singleton, D.owner_injective.eq_iff] using this
        have hneq_sc (p q : ℕ) (hp : p < D.B) (hq : q < D.B) (hpq : p ≠ q) :
            ownerStep D p (dec.startIdx c') ≠ ownerStep D q (dec.startIdx c') := fun he => by
          rw [ownerStep_eq_bs, ownerStep_eq_bs] at he; exact hpq ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ hp hq).mp he)
        rcases h1 with hk1 | hk1 <;> rcases h2 with h | h
        · exact hneq_sc 1 0 (by omega) (by omega) (by omega) (by
            have := congrArg D.boundary.next hk1; rw [h] at this; exact this.symm)
        · exact hneq_sc 1 2 (by omega) (by omega) (by omega) (by
            have := congrArg D.boundary.next hk1; rw [h] at this; exact this.symm)
        · exact hneq_sc 3 0 (by omega) (by omega) (by omega) (by
            have := congrArg D.boundary.next hk1; rw [h] at this
            exact (show ownerStep D 3 (dec.startIdx c') = D.boundary.next (ownerStep D 2 (dec.startIdx c')) from rfl).trans this.symm)
        · exact hneq_sc 3 2 (by omega) (by omega) (by omega) (by
            have := congrArg D.boundary.next hk1; rw [h] at this
            exact (show ownerStep D 3 (dec.startIdx c') = D.boundary.next (ownerStep D 2 (dec.startIdx c')) from rfl).trans this.symm)
      · exact hno_ooo (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hExcB c' _ hexc (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k).1⟩)
  have hClear : bgK D.B (-1) 1 1370000 < (caps.map OCCap.costK).sum + starDeficitK (siteDegree D v₀) := by
    have hrem_nn : 0 ≤ (remList.map (fun c => (fDec c).costK)).sum :=
      List.sum_nonneg fun x hx => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; rw [hfDec_k c]; decide +kernel
    have hsd_lb : -1000 ≤ starDeficitK (siteDegree D v₀) := by
      have hk5 := one_deep_site_degree_ge_five D hT hd1 hv₀
      have hle29 : siteDegree D v₀ ≤ 29 := by
        calc siteDegree D v₀ = (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀).card := rfl
          _ ≤ (Finset.univ.erase v₀).card := Finset.card_le_card fun u hu => Finset.mem_erase.mpr
                ⟨(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hu).1.symm, Finset.mem_univ u⟩
          _ = D.m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin]
          _ = 29 := by omega
      have hchk : (List.range 25).all (fun i => decide (-1000 ≤ starDeficitK (i + 5))) = true := by native_decide
      have hm := List.all_eq_true.mp hchk (siteDegree D v₀ - 5) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq, show siteDegree D v₀ - 5 + 5 = siteDegree D v₀ by omega] at hm
      exact hm
    have hbg_lt : bgK D.B (-1) 1 1370000 + 1000 < 4801210 := by
      rcases (show D.B = 17 ∨ D.B = 18 ∨ D.B = 19 by omega) with hB | hB | hB <;>
        (rw [hB]; decide +kernel)
    simp only [caps, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, hCw_k]
    linarith only [hbg_lt, hrem_nn, hsd_lb]
  exact dp_contradiction_of_caps D hT hm30 (by decide) checkBTree_m1_ok btreeSplitsLePi_m1
    hv₀ (one_deep_site_degree_ge_five D hT hd1 hv₀) caps hpw_arc hpw_fac hCovEars hNoTouch hClear

/-- **Unconditional `m30, B = 17, d = 1, a = 0, c2 = 0 ⇒ k* ≥ 6`** (zero `hNoDual`!). -/
theorem m30_b17_d1_kStar_ge_six_of_a0_c2_0_uncond (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hge5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  by_contra hlt; push Not at hlt
  have hk5 : siteDegree D v₀ = 5 := by omega
  have hsc : singlePocketCount D = 7 := by omega
  have hle5 : (singlePocketSites D).card ≤ CR.R := by
    have hmap : ∀ w ∈ singlePocketSites D, ∃ j : Fin CR.R, CR.outerCoreApex j = w := by
      intro w hwS
      have hwNL : w ∉ attachedLeafSites D := by rw [Finset.card_eq_zero.mp ha0]; simp
      have hge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
        by_contra hlt1; exact no_singlePocket_deepShell_le_one_of_d1 D hT hm30 ⟨by omega, by omega⟩ hd1 hwS hwNL (by omega)
      have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
      let NSet := neighbors D.center w ∩ deepShellSites D
      have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR x y := fun x hx y hy hxy =>
        DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
          (by simp [hxy, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm.1,
                    (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1).1])
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
          (fun i hi h0 hl => by
            have hi1 : i = 1 := by simp at hi hl; omega
            simp [hi1, hwP])
          (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
                          · exact (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
                          · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1)
      have hle2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
      obtain ⟨x0, y0, hxy0, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
      obtain ⟨j, hj⟩ := hClique x0 (show x0 ∈ NSet by change x0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) y0 (show y0 ∈ NSet by change y0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) hxy0
      have hN_eq : NSet = {CR.core j, CR.core (finRotate CR.R j)} := by change neighbors D.center w ∩ deepShellSites D = _; rw [hEqXY, hj]
      have hxw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core j ∈ NSet)).1).symm
      have hwy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core (finRotate CR.R j) ∈ NSet)).1
      have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [CR.core j, w, CR.core (finRotate CR.R j)] le_rfl
        (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            exact ⟨⟨hxw.1, (CR.core_adj_next j).1⟩, hwy.1, not_false⟩) (by simp)
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst i; exact hwP)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
      refine ⟨j, ?_⟩
      rcases List.mem_cons.mp hpa.1 with h | h
      · exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell j)
        have hpc : CR.core j ∈ pureShellSites D := h ▸ hpa.2
        exact (Finset.mem_filter.mp hpc).2 z hz hadj
      · rcases List.mem_cons.mp h with h | h
        · exact h
        · rw [List.mem_singleton] at h; exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell (finRotate CR.R j))
          have hpc : CR.core (finRotate CR.R j) ∈ pureShellSites D := h ▸ hpa.2
          exact (Finset.mem_filter.mp hpc).2 z hz hadj
    calc (singlePocketSites D).card
        ≤ (Finset.univ.image CR.outerCoreApex).card := Finset.card_le_card fun w hw => by
            obtain ⟨j, hj⟩ := hmap w hw; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      _ ≤ (Finset.univ : Finset (Fin CR.R)).card := Finset.card_image_le
      _ = CR.R := Finset.card_fin CR.R
  change (singlePocketSites D).card = 7 at hsc; omega

/-- **Unconditional `m30, B = 18, d = 1, a = 0, c2 = 0 ⇒ k* ≥ 6`** (zero `hNoDual`!). -/
theorem m30_b18_d1_kStar_ge_six_of_a0_c2_0_uncond (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hd1 : deepCount D = 1)
    (ha0 : attachedLeafCount D = 0) (hc2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hge5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  by_contra hlt; push Not at hlt
  have hk5 : siteDegree D v₀ = 5 := by omega
  have hsc : (singlePocketSites D).card = 6 := by change singlePocketCount D = 6; omega
  have hle5 : (singlePocketSites D).card ≤ CR.R := by
    calc (singlePocketSites D).card
        ≤ (Finset.univ.image CR.outerCoreApex).card := Finset.card_le_card fun w hwS => by
            have hwNL : w ∉ attachedLeafSites D := by rw [Finset.card_eq_zero.mp ha0]; simp
            have hge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
              by_contra hlt1; exact no_singlePocket_deepShell_le_one_of_d1 D hT hm30 ⟨by omega, by omega⟩ hd1 hwS hwNL (by omega)
            have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
            let NSet := neighbors D.center w ∩ deepShellSites D
            have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR x y := fun x hx y hy hxy =>
              DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
                (by simp [hxy, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm.1,
                          (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1).1])
                (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
                (fun i hi h0 hl => by
                  have hi1 : i = 1 := by simp at hi hl; omega
                  simp [hi1, hwP])
                (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
                                · exact (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
                                · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1)
            have hle2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
            obtain ⟨x0, y0, hxy0, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
            obtain ⟨j, hj⟩ := hClique x0 (show x0 ∈ NSet by change x0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) y0 (show y0 ∈ NSet by change y0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) hxy0
            have hN_eq : NSet = {CR.core j, CR.core (finRotate CR.R j)} := by change neighbors D.center w ∩ deepShellSites D = _; rw [hEqXY, hj]
            have hxw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core j ∈ NSet)).1).symm
            have hwy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core (finRotate CR.R j) ∈ NSet)).1
            have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [CR.core j, w, CR.core (finRotate CR.R j)] le_rfl
              (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                  exact ⟨⟨hxw.1, (CR.core_adj_next j).1⟩, hwy.1, not_false⟩) (by simp)
              (fun i hi h0 hl => by
                have hi1 : i = 1 := by simp at hi hl; omega
                subst i; exact hwP)
              (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
            refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
            rcases List.mem_cons.mp hpa.1 with h | h
            · exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell j)
              have hpc : CR.core j ∈ pureShellSites D := h ▸ hpa.2
              exact (Finset.mem_filter.mp hpc).2 z hz hadj
            · rcases List.mem_cons.mp h with h | h
              · exact h
              · rw [List.mem_singleton] at h; exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell (finRotate CR.R j))
                have hpc : CR.core (finRotate CR.R j) ∈ pureShellSites D := h ▸ hpa.2
                exact (Finset.mem_filter.mp hpc).2 z hz hadj
      _ ≤ (Finset.univ : Finset (Fin CR.R)).card := Finset.card_image_le
      _ = CR.R := Finset.card_fin CR.R
  omega

/-- **Unconditional `m30, B = 17, d = 1, a = 1, c2 = 0 ⇒ k* ≥ 6`** (zero `hNoDual`!). -/
theorem m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17) (hd1 : deepCount D = 1)
    (ha1 : attachedLeafCount D = 1) (hc2 : doublePocketCount D = 0) :
    ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀ := by
  intro v₀ hv₀
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hR := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_eq_siteDegree_of_d1 D CR hd1 hv₀
  have hring := DiskCovering.N30.Lower.Residual.Frontend.CornerTopoRouting.deepCoreRing_R_add_pureShell_card D CR
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hge5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  by_contra hlt; push Not at hlt
  have hk5 : siteDegree D v₀ = 5 := by omega
  have hsub : attachedLeafSites D ⊆ singlePocketSites D := by
    intro x hx
    have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hx).1
    have hP3 := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30
    have hnoD : ∀ z ∈ DeepSites D, ¬ VoronoiAdjacent D.center x z := by
      intro z hz hadj
      have hxInt := (Finset.mem_filter.mp hx).2.1
      have hd_eq : DeepSites D = {v₀} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
        have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
        unfold DeepSites; rw [hw, hvw]
      have hz_eq : z = v₀ := Finset.mem_singleton.mp (hd_eq ▸ hz)
      rw [hz_eq] at hadj
      have hsub2 : neighbors D.center x ∩ D.interiorSites = {v₀} := by
        have h1 : v₀ ∈ neighbors D.center x ∩ D.interiorSites :=
          Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj,
            DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀⟩
        exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun u hu => by
          by_contra hne
          have hpair : ({v₀, u} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := by
            intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact h1
            · rw [Finset.mem_singleton.mp ht']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
      have hex_p : ∃ (p : Fin D.m) (kb : Fin D.B),
          p ∈ D.interiorSites ∧ VoronoiAdjacent D.center x p ∧ VoronoiAdjacent D.center p (D.boundary.owner kb) := by
        rcases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
          ⟨lf, hx', _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _⟩ <;>
        exact ⟨lf.p, lf.k0, lf.p_int,
          DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
            (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
          DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
            (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
      obtain ⟨p, kb, hpI, hxp, hpB⟩ := hex_p
      have hp_eq : p = v₀ := Finset.mem_singleton.mp (hsub2 ▸ Finset.mem_inter.mpr
        ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxp, hpI⟩)
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ (hp_eq ▸ hpB)) (D.boundary.owner_boundary kb)
    have hxP : x ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hxSh, hnoD⟩
    refine Finset.mem_filter.mpr ⟨hxP, fun t ht hadj => ?_⟩
    have hnoP3 : (neighbors D.center x ∩ pureShellSites D).card ≤ 1 := (hP3 x hxP).1
    have ht_eq : neighbors D.center x ∩ pureShellSites D = {t} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩,
        fun u hu => by
          by_contra hne
          have hpair : ({t, u} : Finset _) ⊆ neighbors D.center x ∩ pureShellSites D := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩
            · rw [Finset.mem_singleton.mp hz']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
    have htn : (neighbors D.center t ∩ pureShellSites D).card ≤ 1 := (hP3 t ht).1
    have ht_eq2 : neighbors D.center t ∩ pureShellSites D = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩,
        fun u hu => by
          by_contra hne
          have hpair : ({x, u} : Finset _) ⊆ neighbors D.center t ∩ pureShellSites D := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩
            · rw [Finset.mem_singleton.mp hz']; exact hu
          have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
    have hmem_dp : ({x, t} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
      Finset.mem_filter.mpr ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x t).mpr hadj,
        x, t, hxP, ht, hadj.1, rfl, ht_eq, ht_eq2⟩
    have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{x, t}, hmem_dp⟩
    omega
  have hsc : (singlePocketSites D \ attachedLeafSites D).card = 6 := by
    rw [Finset.card_sdiff_of_subset hsub]; change singlePocketCount D - attachedLeafCount D = 6; omega
  have hle5 : (singlePocketSites D \ attachedLeafSites D).card ≤ CR.R := by
    calc (singlePocketSites D \ attachedLeafSites D).card
        ≤ (Finset.univ.image CR.outerCoreApex).card := Finset.card_le_card fun w hw => by
            obtain ⟨hwS, hwNL⟩ := Finset.mem_sdiff.mp hw
            have hge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
              by_contra hlt1; exact no_singlePocket_deepShell_le_one_of_d1 D hT hm30 ⟨by omega, by omega⟩ hd1 hwS hwNL (by omega)
            have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hwS).1
            let NSet := neighbors D.center w ∩ deepShellSites D
            have hClique : ∀ x ∈ NSet, ∀ y ∈ NSet, x ≠ y → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR x y := fun x hx y hy hxy =>
              DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [x, w, y] (by simp)
                (by simp [hxy, (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm.1,
                          (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1).1])
                (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
                (fun i hi h0 hl => by
                  have hi1 : i = 1 := by simp at hi hl; omega
                  simp [hi1, hwP])
                (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
                                · exact (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
                                · exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hy).1)
            have hle2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
            obtain ⟨x0, y0, hxy0, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
            obtain ⟨j, hj⟩ := hClique x0 (show x0 ∈ NSet by change x0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) y0 (show y0 ∈ NSet by change y0 ∈ neighbors D.center w ∩ deepShellSites D; rw [hEqXY]; simp) hxy0
            have hN_eq : NSet = {CR.core j, CR.core (finRotate CR.R j)} := by change neighbors D.center w ∩ deepShellSites D = _; rw [hEqXY, hj]
            have hxw := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core j ∈ NSet)).1).symm
            have hwy := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : CR.core (finRotate CR.R j) ∈ NSet)).1
            have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [CR.core j, w, CR.core (finRotate CR.R j)] le_rfl
              (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
                  exact ⟨⟨hxw.1, (CR.core_adj_next j).1⟩, hwy.1, not_false⟩) (by simp)
              (fun i hi h0 hl => by
                have hi1 : i = 1 := by simp at hi hl; omega
                subst i; exact hwP)
              (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
            refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
            rcases List.mem_cons.mp hpa.1 with h | h
            · exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell j)
              have hpc : CR.core j ∈ pureShellSites D := h ▸ hpa.2
              exact (Finset.mem_filter.mp hpc).2 z hz hadj
            · rcases List.mem_cons.mp h with h | h
              · exact h
              · rw [List.mem_singleton] at h; exfalso; obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell (finRotate CR.R j))
                have hpc : CR.core (finRotate CR.R j) ∈ pureShellSites D := h ▸ hpa.2
                exact (Finset.mem_filter.mp hpc).2 z hz hadj
      _ ≤ (Finset.univ : Finset (Fin CR.R)).card := Finset.card_image_le
      _ = CR.R := Finset.card_fin CR.R
  omega

/-- **Unconditional No-Cut Double Pocket Theorem (`a = 0`)**:
when `attachedLeafCount D = 0`, EVERY `{p1, p2} ∈ doublePocketEdges D` has at least `2`
distinct `deepShellSites D` neighbors in `N(p1) ∪ N(p2)`. -/
theorem is_doublePocket_noCut_of_a0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    (ha0 : attachedLeafCount D = 0)
    {p1 p2 : Fin D.m} (hp1 : p1 ∈ pureShellSites D) (hp2 : p2 ∈ pureShellSites D)
    (hadj12 : VoronoiAdjacent D.center p1 p2) :
    2 ≤ ((neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D).card := by
  have hne : p1 ≠ p2 := hadj12.1
  let N_dp := (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D
  have hP3 := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30
  have hstep_out (u w : Fin D.m) (hu : u = p1 ∨ u = p2) (hwI : w ∈ D.interiorSites)
      (huw : VoronoiAdjacent D.center u w) (hw_ne1 : w ≠ p1) (hw_ne2 : w ≠ p2) : w ∈ N_dp := by
    have huP : u ∈ pureShellSites D := by rcases hu with rfl | rfl <;> assumption
    have hwD : w ∉ DeepSites D := fun h => (Finset.mem_filter.mp huP).2 w h huw
    have hwSh : w ∈ ShellSites D := by
      rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D w with hB | hS | hD
      · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D w).mp hwI hB).elim
      · exact hS
      · exact (hwD hD).elim
    have hwDS : w ∈ deepShellSites D := by
      by_contra hnot
      have hwP : w ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hwSh, fun z hz hadj =>
        hnot (Finset.mem_filter.mpr ⟨hwSh, z, hz, hadj⟩)⟩
      rcases hu with hu1 | hu2
      · rw [hu1] at huw
        have hle := (hP3 p1 hp1).1
        have hsub : ({p2, w} : Finset _) ⊆ neighbors D.center p1 ∩ pureShellSites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj12, hp2⟩
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr huw, hwP⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hw_ne2.symm] at this; omega
      · rw [hu2] at huw
        have hle := (hP3 p2 hp2).1
        have hsub : ({p1, w} : Finset _) ⊆ neighbors D.center p2 ∩ pureShellSites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj12.symm, hp1⟩
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr huw, hwP⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hw_ne1.symm] at this; omega
    refine Finset.mem_inter.mpr ⟨Finset.mem_union.mpr ?_, hwDS⟩
    rcases hu with rfl | rfl
    · exact Or.inl (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr huw)
    · exact Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr huw)
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have hv0I := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀
  have hp1I := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp1).1
  have hv_ne1 : v₀ ≠ p1 := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp1).1 (h ▸ hv₀)
  have hv_ne2 : v₀ ≠ p2 := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp2).1 (h ▸ hv₀)
  have hex_exit (R : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center →
      DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center → Prop)
      (hR_sub : ∀ x y, R x y → VoronoiAdjacent D.center x.val y.val)
      (hreach : Relation.ReflTransGen R
        ⟨p1, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hp1I⟩
        ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hv0I⟩) :
      ∃ u w, R u w ∧ (u.val = p1 ∨ u.val = p2) ∧ w.val ≠ p1 ∧ w.val ≠ p2 := by
    have hgo : ∀ (b : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center),
        Relation.ReflTransGen R ⟨p1, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hp1I⟩ b →
        b.val ≠ p1 → b.val ≠ p2 →
        ∃ u w, R u w ∧ (u.val = p1 ∨ u.val = p2) ∧ w.val ≠ p1 ∧ w.val ≠ p2 := by
      intro b hb; induction hb with
      | refl => intro h1 _; exact (h1 rfl).elim
      | tail hp he ih =>
        intro h1 h2; rename_i a c
        by_cases ha : a.val = p1 ∨ a.val = p2
        · exact ⟨a, c, he, ha, h1, h2⟩
        · push Not at ha; exact ih ha.1 ha.2
    exact hgo _ hreach hv_ne1 hv_ne2
  by_contra hlt; push Not at hlt
  have hcases : N_dp.card = 0 ∨ N_dp.card = 1 := by
    by_cases h0 : N_dp.card = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.pos_of_ne_zero h0))
  rcases hcases with h0 | h1
  · have hreach := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.interior_graph_connected D hT
      ⟨p1, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hp1I⟩
      ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hv0I⟩
    obtain ⟨u, w, huw, hu12, hw1, hw2⟩ := hex_exit _ (fun _ _ h => h) hreach
    have hwN := hstep_out u.val w.val hu12 ((DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ w.property) huw hw1 hw2
    have hpos : 0 < N_dp.card := Finset.card_pos.mpr ⟨w.val, hwN⟩; omega
  · obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp h1
    have hs_mem : s ∈ N_dp := by rw [hs_eq]; simp
    have hsDS : s ∈ deepShellSites D := (Finset.mem_inter.mp hs_mem).2
    have hsI : s ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hsDS).1
    have hnc := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.interior_noncut_of_a0 D hT ha0
      ⟨s, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hsI⟩
    have hreach := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.interior_graph_connected D hT
      ⟨p1, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hp1I⟩
      ⟨v₀, (DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ hv0I⟩
    have hp1_ne_s : p1 ≠ s := fun h => by
      obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hsDS; exact (Finset.mem_filter.mp hp1).2 z hz (h ▸ hadj)
    have hv0_ne_s : v₀ ≠ s := fun h =>
      Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hsDS).1 (h ▸ hv₀)
    have hav := hnc _ _ (fun h => hp1_ne_s (congrArg Subtype.val h)) (fun h => hv0_ne_s (congrArg Subtype.val h)) hreach
    obtain ⟨u, w, huw, hu12, hw1, hw2⟩ := hex_exit _ (fun _ _ h => h.2.2) hav.2.2
    have hwN := hstep_out u.val w.val hu12 ((DiskCovering.N30.Lower.Geometry.GraphTopology.interiorSites_eq D).symm ▸ w.property) huw.2.2 hw1 hw2
    rw [hs_eq, Finset.mem_singleton] at hwN
    exact huw.2.1 (Subtype.ext hwN)

/-! ### Section 2.3C-4: Extra `c2_3e1_6` Cert (`m4`), Double-Pocket `OCCap` Builder (`dp_star_cap_from_chain` + `make_double_pocket_cap`) -/

/-- Exact standalone certificate for `c2_3e1_6` (`ew = 3, ow = 0, hAct = 6, d ≤ 3 * ocBetaHiK`) at `m4`.
Cost `7,464,220 > 6,827,340 = bgK 18 (-4) 1 2560000` (`+636,880` margin by itself!). -/
def ocCapExtra_c2_3e1_6_m4 :
    String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int :=
  ("c2_3e1_6", 6, 3, 2, 1695498, 1695498, 0, false, 1, [3500000, 3500000, 3500000], 905593, 10500003, 11685195, 7464220)

theorem checkC2_3e1_6_m4_ok :
    checkCapCertRow (-4) 1 2560000 ocCapExtra_c2_3e1_6_m4 = true ∧
    checkCapRowMeta ocCapExtra_c2_3e1_6_m4 = true ∧
    bgK 18 (-4) 1 2560000 + 1000 < 7464220 ∧
    bgK 18 (-4) 1 2560000 + 1000 < 9010040 ∧
    bgK 18 (-4) 1 2560000 + 1000 < 7486183 ∧
    bgK 18 (-4) 1 2560000 + 1000 < 11265055 := by
  native_decide

private theorem checkCapMidDom_ok :
    capCostOf ocCapCerts_m4 "c2_e1_5" ≤ capCostOf ocCapCerts_m4 "c2_6" ∧
    capCostOf ocCapCerts_m4 "c2_e1_4" ≤ capCostOf ocCapMidCerts_m4 "c2_e1_4_mid" ∧
    capCostOf ocCapCerts_m4 "c2_e1_5" ≤ capCostOf ocCapMidCerts_m4 "c2_e1_5_mid" ∧
    capCostOf ocCapCerts_m4 "c2_e2_5" ≤ capCostOf ocCapMidCerts_m4 "c2_e2_5_mid" ∧
    capCostOf ocCapCerts_m4 "c2_e2_6" ≤ capCostOf ocCapMidCerts_m4 "c2_e2_6_mid" ∧
    capCostOf ocCapCerts_m1 "c2_e1_5" ≤ capCostOf ocCapCerts_m1 "c2_6" ∧
    capCostOf ocCapCerts_m1 "c2_e1_4" ≤ capCostOf ocCapMidCerts_m1 "c2_e1_4_mid" ∧
    capCostOf ocCapCerts_m1 "c2_e1_5" ≤ capCostOf ocCapMidCerts_m1 "c2_e1_5_mid" ∧
    capCostOf ocCapCerts_m1 "c2_e2_5" ≤ capCostOf ocCapMidCerts_m1 "c2_e2_5_mid" ∧
    capCostOf ocCapCerts_m1 "c2_e2_6" ≤ capCostOf ocCapMidCerts_m1 "c2_e2_6_mid" ∧
    capCostOf ocCapCerts_p12 "c2_e1_5" ≤ capCostOf ocCapCerts_p12 "c2_6" ∧
    capCostOf ocCapCerts_p12 "c2_e1_4" ≤ capCostOf ocCapMidCerts_p12 "c2_e1_4_mid" ∧
    capCostOf ocCapCerts_p12 "c2_e1_5" ≤ capCostOf ocCapMidCerts_p12 "c2_e1_5_mid" ∧
    capCostOf ocCapCerts_p12 "c2_e2_5" ≤ capCostOf ocCapMidCerts_p12 "c2_e2_5_mid" ∧
    capCostOf ocCapCerts_p12 "c2_e2_6" ≤ capCostOf ocCapMidCerts_p12 "c2_e2_6_mid" ∧
    capCostOf ocCapCerts_p32 "c2_e1_5" ≤ capCostOf ocCapCerts_p32 "c2_6" ∧
    capCostOf ocCapCerts_p32 "c2_e1_4" ≤ capCostOf ocCapMidCerts_p32 "c2_e1_4_mid" ∧
    capCostOf ocCapCerts_p32 "c2_e1_5" ≤ capCostOf ocCapMidCerts_p32 "c2_e1_5_mid" ∧
    capCostOf ocCapCerts_p32 "c2_e2_5" ≤ capCostOf ocCapMidCerts_p32 "c2_e2_5_mid" ∧
    capCostOf ocCapCerts_p32 "c2_e2_6" ≤ capCostOf ocCapMidCerts_p32 "c2_e2_6_mid" := by
  native_decide

/-- Clean lookup bundle for all 4 `d = 1` nonclean regimes (`m4, m1, p12, p32`). -/
abbrev IsD1Regime
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (ln ld bh : Int) : Prop :=
  (rows = ocCapCerts_m4 ∧ ln = -4 ∧ ld = 1 ∧ bh = 2560000) ∨
  (rows = ocCapCerts_m1 ∧ ln = -1 ∧ ld = 1 ∧ bh = 1370000) ∨
  (rows = ocCapCerts_p12 ∧ ln = 1 ∧ ld = 2 ∧ bh = 800000) ∨
  (rows = ocCapCerts_p32 ∧ ln = 3 ∧ ld = 2 ∧ bh = 430000)

private theorem isD1Regime_cert_props
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    {ln ld bh : Int} (hreg : IsD1Regime rows ln ld bh) :
    0 < ld ∧ 0 ≤ A0 + (bh : ℝ) / ocK ∧
    rows.all (checkCapCertRow ln ld bh) = true ∧
    rows.all checkCapRowMeta = true ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_1") = some r ∧ r.2.1 = 1 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_2") = some r ∧ r.2.1 = 2 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = ncB2 ∧ r.2.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = 3 * ncB2 ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 3 * ncB2 ∧ r.2.2.2.2.2.1 = 4 * ncB2 ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 4 * ncB2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_6") = some r ∧ r.2.1 = 6 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 5 * ncB2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e1_2") = some r ∧ r.2.1 = 2 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e1_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 1) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e1_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 2) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e1_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 3) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_2e1_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 2 * ocBetaHiK ∧ r.2.2.2.2.2.1 = 2 * ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_2e1_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 2 * ocBetaHiK + ncB2 ∧ r.2.2.2.2.2.1 = 2 * ocBetaHiK + ncB2 ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e2_3") = some r ∧ r.2.1 = 3 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e2_4") = some r ∧ r.2.1 = 4 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 1) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e2_5") = some r ∧ r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 2) ∧
    (∃ r, rows.find? (fun z => z.1 == "c2_e2_6") = some r ∧ r.2.1 = 6 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 3) ∧
    capCostOf rows "c2_e1_5" ≤ capCostOf rows "c2_6" ∧
    (∃ r, checkCapCertRow ln ld bh r = true ∧ checkCapRowMeta r = true ∧
      r.2.1 = 4 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 1004778 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false ∧
      capCostOf rows "c2_e1_4" ≤ r.2.2.2.2.2.2.2.2.2.2.2.2.2) ∧
    (∃ r, checkCapCertRow ln ld bh r = true ∧ checkCapRowMeta r = true ∧
      r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 1444390 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false ∧
      capCostOf rows "c2_e1_5" ≤ r.2.2.2.2.2.2.2.2.2.2.2.2.2) ∧
    (∃ r, checkCapCertRow ln ld bh r = true ∧ checkCapRowMeta r = true ∧
      r.2.1 = 5 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 1004778 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false ∧
      capCostOf rows "c2_e2_5" ≤ r.2.2.2.2.2.2.2.2.2.2.2.2.2) ∧
    (∃ r, checkCapCertRow ln ld bh r = true ∧ checkCapRowMeta r = true ∧
      r.2.1 = 6 ∧ r.2.2.1 = 3 ∧ r.2.2.2.1 = 2 ∧ r.2.2.2.2.1 = 1444390 ∧ r.2.2.2.2.2.1 = ncD3HiK ∧ r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false ∧
      capCostOf rows "c2_e2_6" ≤ r.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
  have hm := checkCapRowsMeta_parts
  have hdom := checkCapMidDom_ok
  rcases hreg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨by decide, Abh_nonneg_of_nonneg (by decide), checkCapCerts_m4_ok, hm.1,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hdom.1,
      ⟨_, (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e1_4_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e1_4_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e1_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e1_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_6_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m4_ok hm.2.2.2.2.1 (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_6_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.1⟩⟩
  · refine ⟨by decide, Abh_nonneg_of_nonneg (by decide), checkCapCerts_m1_ok, hm.2.1,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hdom.2.2.2.2.2.1,
      ⟨_, (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e1_4_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e1_4_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e1_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e1_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e2_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e2_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e2_6_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_m1_ok hm.2.2.2.2.2.1 (rfl : ocCapMidCerts_m1.find? (fun z => z.1 == "c2_e2_6_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.1⟩⟩
  · refine ⟨by decide, Abh_nonneg_of_nonneg (by decide), checkCapCerts_p12_ok, hm.2.2.1,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hdom.2.2.2.2.2.2.2.2.2.2.1,
      ⟨_, (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e1_4_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e1_4_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e1_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e1_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e2_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e2_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e2_6_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p12_ok hm.2.2.2.2.2.2.1 (rfl : ocCapMidCerts_p12.find? (fun z => z.1 == "c2_e2_6_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩
  · refine ⟨by decide, Abh_nonneg_of_nonneg (by decide), checkCapCerts_p32_ok, hm.2.2.2.1,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨_, (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e1_4_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e1_4_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e1_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e1_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e2_5_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e2_5_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e2_6_mid") = _)).1,
          (capRow_lookup checkCapMidCerts_p32_ok hm.2.2.2.2.2.2.2 (rfl : ocCapMidCerts_p32.find? (fun z => z.1 == "c2_e2_6_mid") = _)).2.1,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

set_option maxHeartbeats 600000 in
/-- Factored double-pocket `OCCap` builder from ANY valid `StarChordChain` (`t ≥ 1`) plus `5`
extra non-fan faces (`extras.card = 5`) whose outer perimeter telescopes to `ws = [b_0, x, y, b_t]`
(`m = 3, s = 2`, `F_full.card = ch.hAct + 5`). Covers ALL `c2_*`, `mid/any`, `c2_e2_7_any`, and `c2_3e1_6`. -/
private lemma dp_star_cap_from_chain (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_or_e1_le2 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 2 ∨ rows = ocCapCerts_m4)
    {p1 p2 x y : Fin D.m} (hp1 : p1 ∈ pureShellSites D) (hp2 : p2 ∈ pureShellSites D)
    (h12 : VoronoiAdjacent D.center p1 p2)
    (hp1_lo : (M0 - 2) * upperRadius < length (scaledCenter D p1))
    (hp2_lo : (M0 - 2) * upperRadius < length (scaledCenter D p2))
    {t : ℕ} (ht_pos : 1 ≤ t) {bs : Fin (t + 1) → Fin D.B} {fs : Fin t → D.Face} {ap : Fin t → Fin D.m}
    (hap_in : ∀ i : Fin t, ap i = p1 ∨ ap i = p2)
    (hbs_inj : Function.Injective bs)
    (hbs_ne : ∀ i : Fin t, bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩)
    (hfs_val : ∀ i : Fin t, (fs i).val = {ap i, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)})
    (hfs_dir : ∀ i : Fin t, (D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)))
    (hfs_inj : Function.Injective fs)
    (hp_bd : ∀ r : Fin (t + 1), VoronoiAdjacent D.center p1 (D.boundary.owner (bs r)) ∨ VoronoiAdjacent D.center p2 (D.boundary.owner (bs r)))
    (extras : Finset D.Face) (hex_card : extras.card = 5)
    (hex_disj_fan : Disjoint extras (Finset.univ.image fs))
    (hex_own : ∀ f ∈ extras, p1 ∈ f.val ∨ p2 ∈ f.val)
    (hex_b1 : ∀ f ∈ extras, (f.val ∩ BoundarySites D).card ≤ 1)
    (hp_ap_arc : ∀ j : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) →
      j ∈ Finset.univ.image (fun i : Fin t => bs ⟨i.val, by omega⟩))
    (hex_area : (∑ f ∈ extras, scaledFaceArea D f) + (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
      (∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
        (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) +
      (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
       cross (scaledCenter D y) (scaledCenter D x) / 2 +
       cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2))
    (hws_adj : VoronoiAdjacent D.center (D.boundary.owner (bs ⟨0, by omega⟩)) x ∧
      VoronoiAdjacent D.center x y ∧
      VoronoiAdjacent D.center y (D.boundary.owner (bs ⟨t, by omega⟩))) :
    ∃ (C : OCCap D ln ld bh) (ew qw : ℕ) (absSet : Finset (Fin nCut)),
      (∀ f ∈ C.faces, p1 ∈ f.val ∨ p2 ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) ∧
      (∀ j : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet) ∧
      ew = (absSet.filter fun c => dec.capFaces c = 1).card ∧
      qw = (absSet.filter fun c => dec.capFaces c = 2).card ∧
      ((ew = 0 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_1") (capCostOf rows "c2_2"))
             (min (min (capCostOf rows "c2_3") (capCostOf rows "c2_4")) (min (capCostOf rows "c2_5") (capCostOf rows "c2_6"))) ≤ C.costK) ∨
       (ew = 1 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_e1_2") (capCostOf rows "c2_e1_3"))
             (min (capCostOf rows "c2_e1_4") (capCostOf rows "c2_e1_5")) ≤ C.costK) ∨
       (ew = 2 ∧ qw = 0 ∧
         min (capCostOf rows "c2_2e1_4") (min (capCostOf rows "c2_2e1_5") (capCostOf rows "c2_6")) ≤ C.costK) ∨
       (ew = 0 ∧ qw = 1 ∧
         (min (min (capCostOf rows "c2_e2_3") (capCostOf rows "c2_e2_4"))
              (min (capCostOf rows "c2_e2_5") (capCostOf rows "c2_e2_6")) ≤ C.costK ∨
          (rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK))) ∨
       (ew = 3 ∧ qw = 0 ∧ rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK)) := by
  have hU := hT.1; have hc := ncConsts_sound
  have hB7 : 7 ≤ D.B := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
  obtain ⟨hld, hAbh_nn, hall, hmeta_all,
    ⟨r1, hf1, hs1⟩, ⟨r2, hf2, hs2⟩, ⟨r3, hf3, hs3⟩, ⟨r4, hf4, hs4⟩, ⟨r5, hf5, hs5⟩, ⟨r6, hf6, hs6⟩,
    ⟨re12, hfe12, hse12⟩, ⟨re13, hfe13, hse13⟩, ⟨re14, hfe14, hse14⟩, ⟨re15, hfe15, hse15⟩,
    ⟨r2e4, hf2e4, hs2e4⟩, ⟨r2e5, hf2e5, hs2e5⟩,
    ⟨re23, hfe23, hse23⟩, ⟨re24, hfe24, hse24⟩, ⟨re25, hfe25, hse25⟩, ⟨re26, hfe26, hse26⟩,
    he15_le_c26,
    ⟨rm14, hrm14⟩, ⟨rm15, hrm15⟩, ⟨rm25, hrm25⟩, ⟨rm26, hrm26⟩⟩ := isD1Regime_cert_props hreg
  have hm4_ln : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000 := fun hm4 => by
    rcases hreg with ⟨_, h1, h2, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨h1, h2, h3⟩
    all_goals (exfalso; rw [hm4] at h; cases h)
  have hap_int (i : Fin t) : ap i ∈ D.interiorSites := by
    rcases hap_in i with h | h <;> rw [h]
    · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp1).1
    · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp2).1
  obtain ⟨ch⟩ := build_star_chord_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
    t ht_pos bs fs ap hap_int hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
  let fanSub : Finset D.Face := Finset.univ.image fs
  let F_full : Finset D.Face := extras ∪ (fanSub ∪ ch.exc_all)
  have hdisj_fe : Disjoint fanSub ch.exc_all :=
    Finset.disjoint_left.mpr fun f hf he => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D (ap i)).mp (hap_int i) (ch.hExc_sub_B (fs i) he (by rw [hfs_val i]; simp))
  have hdisj_ex : Disjoint extras (fanSub ∪ ch.exc_all) := by
    refine Finset.disjoint_left.mpr fun f hf hr => ?_
    rcases Finset.mem_union.mp hr with hfan | hexc
    · exact Finset.disjoint_left.mp hex_disj_fan hf hfan
    · rcases hex_own f hf with h1 | h2
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p1).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp1).1) (ch.hExc_sub_B f hexc h1)
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p2).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp2).1) (ch.hExc_sub_B f hexc h2)
  have hF_full_card : F_full.card = ch.hAct + 5 := by
    have ht_le : t ≤ ch.hAct := by
      rw [ch.hAct_eq]; calc t = ∑ _i : Fin t, 1 := by simp
        _ ≤ ∑ i : Fin t, ch.hStep i := Finset.sum_le_sum fun i _ => ch.hStep_pos i
    rw [Finset.card_union_of_disjoint hdisj_ex, hex_card,
        Finset.card_union_of_disjoint hdisj_fe, Finset.card_image_of_injective _ hfs_inj, Finset.card_fin, ch.exc_card]
    omega
  have hnoD_Ffull : ∀ f ∈ F_full, ∀ z ∈ DeepSites D, z ∉ f.val := by
    intro f hf z hz hzin
    rcases Finset.mem_union.mp hf with hex | hsub
    · rcases hex_own f hex with hp | hp
      · have hne : z ≠ p1 := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp1).1 (h ▸ hz)
        exact (Finset.mem_filter.mp hp1).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hzin hp).symm
      · have hne : z ≠ p2 := fun h => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp2).1 (h ▸ hz)
        exact (Finset.mem_filter.mp hp2).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hzin hp).symm
    · rcases Finset.mem_union.mp hsub with hfan | hexc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan
        rcases hap_in i with h | h
        · have hne : z ≠ p1 := fun he => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp1).1 (he ▸ hz)
          exact (Finset.mem_filter.mp hp1).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (fs i) hne hzin (by rw [hfs_val i, h]; simp)).symm
        · have hne : z ≠ p2 := fun he => Finset.disjoint_left.mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.disjoint_shell_deep D) (Finset.mem_filter.mp hp2).1 (he ▸ hz)
          exact (Finset.mem_filter.mp hp2).2 z hz (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (fs i) hne hzin (by rw [hfs_val i, h]; simp)).symm
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (ch.hExc_sub_B f hexc hzin)
  have harea_full : (∑ f ∈ F_full, scaledFaceArea D f) =
      (∑ j ∈ ch.arc_all, scaledSectorArea D j) +
      (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
       cross (scaledCenter D y) (scaledCenter D x) / 2 +
       cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2) := by
    rw [Finset.sum_union hdisj_ex, Finset.sum_union hdisj_fe, ← add_assoc, hex_area, ch.hsum_area]; ring
  set d := ∑ j : Fin ch.hAct, scaledPolarGap D (ownerStep D j.val (bs ⟨0, by omega⟩))
  have hd_lt_pi : d < Real.pi := by
    have hpb := fun r => pair_bisector_dot_pos_of_adj D hU h12 hp1_lo hp2_lo (hp_bd r)
    exact ch.hdp_all (hpb ⟨0, by omega⟩).1 (fun r => (hpb r).2)
  have hd_d3 : d ≤ (ncD3HiK : ℝ) / ocK := dcap_three_step D hU ch.hEnd hws_adj.1 hws_adj.2.1 hws_adj.2.2 hd_lt_pi
  let absSet : Finset (Fin nCut) := Finset.univ.biUnion fun i : Fin t =>
    match ch.absOpt i with | none => ∅ | some c => {c}
  have hdp_ext := star_chain_extra_postconds D hB17 dec hBackCard hBackSOO hcf_le2 hap_int hfs_val hfs_dir ch extras hex_b1
  have hret_own {C : OCCap D ln ld bh} (hCa : C.arc = ch.arc_all) (hCf : C.faces = F_full) :
      (∀ f ∈ C.faces, p1 ∈ f.val ∨ p2 ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) := by
    rw [hCa, hCf]
    refine ⟨fun f hf => ?_, fun c hcM => ?_, fun j hj hno => ?_⟩
    · rcases Finset.mem_union.mp hf with hex | hsub
      · rcases hex_own f hex with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · rcases Finset.mem_union.mp hsub with hfan | hexc
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfan
          rcases hap_in i with h | h
          · exact Or.inl (by rw [hfs_val i, h]; simp)
          · exact Or.inr (Or.inl (by rw [hfs_val i, h]; simp))
        · right; right; rw [ch.exc_eq] at hexc; obtain ⟨i, _, hfi⟩ := Finset.mem_biUnion.mp hexc
          cases hc' : ch.absOpt i with
          | none => rw [hc'] at hfi; simp at hfi
          | some c => rw [hc'] at hfi; exact ⟨c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩, hfi⟩
    · obtain ⟨i, _, hci⟩ := Finset.mem_biUnion.mp hcM
      cases hc' : ch.absOpt i with
      | none => rw [hc'] at hci; simp at hci
      | some c' =>
        rw [hc', Finset.mem_singleton] at hci; subst hci
        exact ⟨ch.hAbs_in_arc i c hc',
          fun g hg => Finset.mem_union_right _ (Finset.mem_union_right _ (by rw [ch.exc_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc', hg]⟩)),
          Finset.mem_union_right _ (Finset.mem_union_left _ (by rw [(ch.hAbs_spec i c hc').2.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))⟩
    · obtain ⟨i, hi_ord, rfl⟩ := ch.hNoExc_arc j hj (fun i c hc' hm =>
        hno c (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hc']⟩) hm)
      have hn : D.boundary.next (bs ⟨i.val, by omega⟩) = bs ⟨i.val + 1, by omega⟩ := by
        have := ch.hStep_end i; rw [ch.hStep_eq i, hi_ord] at this; exact this
      have hbf : fs i = boundaryEdgeFace D (bs ⟨i.val, by omega⟩) :=
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_unique D _ (by rw [hfs_val i]; simp) (by rw [hfs_val i, hn]; simp)
      have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (bs ⟨i.val, by omega⟩)
      have hm := hsp.1; rw [← hbf, hfs_val i] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h]; exact hap_in i
      · exact (hsp.2.1 h).elim
      · rw [hn] at hsp; exact (hsp.2.2 h).elim
  have hmk_full (name : String) {r : _} (hf : rows.find? (fun z => z.1 == name) = some r)
      (hm3 : r.2.2.1 = 3) (hs2 : r.2.2.2.1 = 2) (he0 : r.2.2.2.2.2.2.1 = 0)
      (hh_ge : r.2.1 ≤ ch.hAct) (hd_cap : d ≤ (r.2.2.2.2.2.1 : ℝ) / ocK)
      (hcond : (r.2.2.2.2.2.2.2.1 = false → d ≤ (r.2.2.2.2.1 : ℝ) / ocK +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) ∧
        (r.2.2.2.2.2.2.2.1 = true →
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩))) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) +
              2 * ((r.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius) ∨
          (∃ t2 d02 : ℝ, 0 ≤ t2 ∧ t2 ≤ Real.arcsin upperRadius ∧ 0 ≤ d02 ∧ d02 ≤ Real.pi ∧
            radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) ^ 2 +
              radialRho upperRadius t2 ^ 2 -
              2 * radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) *
                radialRho upperRadius t2 * Real.cos d02 ≤ 4 ∧
            d ≤ d02 + t2 + scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
              2 * ((r.2.2.2.2.2.2.2.2.1 : ℝ) - 1) * Real.arcsin upperRadius))) :
      ∃ C : OCCap D ln ld bh, C.arc = ch.arc_all ∧ C.faces = F_full ∧ C.costK = capCostOf rows name := by
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hf
    rcases r with ⟨rn, rh, rm, rs, rdm, rdc, re0, rue, rho, rxs, rxlo, rus, rwh, rcost⟩
    dsimp only at hm3 hs2 he0 hh_ge hd_cap hcond hcost; subst hm3 hs2 he0
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
      hh_ge ch.hAct_le_B F_full (by rw [hF_full_card]; dsimp only; omega) hnoD_Ffull
      [D.boundary.owner (bs ⟨0, by omega⟩), x, y, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
      (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.1
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.2.1
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.2.2)
      rfl (by rw [← ch.arc_eq, harea_full, Fin.sum_univ_three]; simp)
      hd_lt_pi hd_cap (by dsimp only [d] at hcond; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]; exact hcond)
    exact ⟨C, hCa.trans ch.arc_eq.symm, hCf, hCk.trans hcost.symm⟩
  have hmk_row (row : String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)
      (hrow : checkCapCertRow ln ld bh row = true) (hmeta : checkCapRowMeta row = true)
      (hm3 : row.2.2.1 = 3) (hs2 : row.2.2.2.1 = 2) (he0 : row.2.2.2.2.2.2.1 = 0) (hue : row.2.2.2.2.2.2.2.1 = false)
      (hh_ge : row.2.1 ≤ ch.hAct) (hd_cap : d ≤ (row.2.2.2.2.2.1 : ℝ) / ocK)
      (hdm_ok : d ≤ (row.2.2.2.2.1 : ℝ) / ocK +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
          scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩))) :
      ∃ C : OCCap D ln ld bh, C.arc = ch.arc_all ∧ C.faces = F_full ∧ C.costK = row.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
    rcases row with ⟨rn, rh, rm, rs, rdm, rdc, re0, rue, rho, rxs, rxlo, rus, rwh, rcost⟩
    dsimp only at hm3 hs2 he0 hue hh_ge hd_cap hdm_ok; subst hm3 hs2 he0 hue
    obtain ⟨C, hCa, hCf, hCk⟩ := occap_of_star_sum D hU hld hAbh_nn hrow hmeta (bs ⟨0, by omega⟩) ch.hAct
      hh_ge ch.hAct_le_B F_full (by rw [hF_full_card]; dsimp only; omega) hnoD_Ffull
      [D.boundary.owner (bs ⟨0, by omega⟩), x, y, D.boundary.owner (bs ⟨t, by omega⟩)] rfl rfl
      (by simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd])
      (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.1
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.2.1
        · dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; exact hws_adj.2.2)
      rfl (by rw [← ch.arc_eq, harea_full, Fin.sum_univ_three]; simp)
      hd_lt_pi hd_cap ⟨(fun _ => by dsimp only [d] at hdm_ok; rw [show ownerStep D ch.hAct (bs ⟨0, by omega⟩) = bs ⟨t, by omega⟩ from ch.hEnd]; exact hdm_ok), (fun h1 => by cases h1)⟩
    exact ⟨C, hCa.trans ch.arc_eq.symm, hCf, hCk⟩
  have hgb := starChordChain_gap_bounds D hU hcf_le2 ht_pos ch
  dsimp only at hgb
  set ew := (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 1 | none => false) = true).card
  set qw := (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == 2 | none => false) = true).card
  set ow := (Finset.univ.filter fun i : Fin t => (ch.absOpt i).isNone = true).card
  have hpart_t : ew + qw + ow = t := by convert hgb.1; all_goals cases ch.absOpt ‹Fin t› <;> rfl
  have hh_eq : ch.hAct = ow + 2 * ew + 3 * qw := by convert hgb.2.1; all_goals cases ch.absOpt ‹Fin t› <;> rfl
  have hd_all_dec : ow = 0 → d ≤ (t : ℝ) * ((ocBetaHiK : ℝ) / ocK) := hgb.2.2.1
  have hd_2e1_1 : ew = 2 → qw = 0 → ow = 1 → d ≤ ((2 * ocBetaHiK + ncB2 : Int) : ℝ) / ocK :=
    fun h1 h2 h3 => hgb.2.2.2.1 (by convert h1; cases ch.absOpt ‹Fin t› <;> rfl)
      (by convert h2; cases ch.absOpt ‹Fin t› <;> rfl) h3
  have hd_1dec₀ := hgb.2.2.2.2
  have hd_1dec (h1 : ew + qw = 1) (h2 : 1 ≤ ow) := hd_1dec₀ (by convert h1; all_goals cases ch.absOpt ‹Fin t› <;> rfl) h2
  clear hgb hd_1dec₀
  have habs_count (val : ℕ) :
      (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == val | none => false) = true).card =
      (absSet.filter fun c => dec.capFaces c = val).card := by
    by_cases hn0 : nCut = 0
    · subst hn0
      refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ => ?_)).trans
        (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => Fin.elim0 c)).symm
      cases ch.absOpt i with | none => simp | some c => exact Fin.elim0 c
    let f : Fin t → Fin nCut := fun i => (ch.absOpt i).getD ⟨0, by omega⟩
    have hfinj : Set.InjOn f ((Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == val | none => false) = true) : Set (Fin t)) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases hci : ch.absOpt i with
      | none => rw [hci] at hi; cases hi
      | some ci => cases hcj : ch.absOpt j with
        | none => rw [hcj] at hj; cases hj
        | some cj => simp only [f, hci, hcj, Option.getD_some] at heq; exact ch.hAbs_inj i j ci hci (heq ▸ hcj)
    have hmap : (Finset.univ.filter fun i : Fin t => (match ch.absOpt i with | some c => dec.capFaces c == val | none => false) = true).image f =
        absSet.filter fun c => dec.capFaces c = val := by
      ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, absSet, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi, rfl⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; cases hi
        | some ci => rw [hci] at hi; simp only [beq_iff_eq] at hi; exact ⟨⟨i, by simp [hci, f]⟩, by simpa [f, hci] using hi⟩
      · rintro ⟨⟨i, hi⟩, hcf⟩; cases hci : ch.absOpt i with
        | none => rw [hci] at hi; simp at hi
        | some ci => rw [hci, Finset.mem_singleton] at hi; subst hi; exact ⟨i, by simp [hci, hcf], by simp [f, hci]⟩
    rw [← hmap, Finset.card_image_of_injOn hfinj]
  have habs_ew : ew = (absSet.filter fun c => dec.capFaces c = 1).card := habs_count 1
  have habs_qw : qw = (absSet.filter fun c => dec.capFaces c = 2).card := habs_count 2
  have hord_gap (hh : ch.hAct ≤ 6) : d ≤ (((ch.hAct - 1 : ℕ) * ncB2 : Int) : ℝ) / ocK +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) := by
    have hpos : 1 ≤ ch.hAct := by
      rw [ch.hAct_eq]
      exact (ch.hStep_pos ⟨0, by omega⟩).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    have hg := chain_gap_le_ordinary D hU (bs ⟨0, by omega⟩) (h := ch.hAct) hpos
    rw [ch.hEnd] at hg; dsimp only [d]; push_cast; exact hg
  have hα_hi (r : Fin (t + 1)) : scaledFootprintHalfAngle D (D.boundary.owner (bs r)) ≤ (ocAlphaHiK : ℝ) / ocK := by
    have h1 := (scaledFootprintHalfAngle_mem D hU (bs r)).2; rw [alphaMax_Q0_eq] at h1
    exact h1.trans hc.2.2.2.2.2.2.2.2.1
  have hα_lo (r : Fin (t + 1)) : 0 ≤ scaledFootprintHalfAngle D (D.boundary.owner (bs r)) :=
    (scaledFootprintHalfAngle_mem D hU (bs r)).1
  have hd_b1 : ch.hAct = 1 → d ≤ (ocBetaHiK : ℝ) / ocK := fun hh1 => by
    have hg := hord_gap (by omega); rw [hh1] at hg; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Int.cast_zero, zero_div, zero_add] at hg
    have hnum : 2 * ((ocAlphaHiK : ℝ) / ocK) ≤ (ocBetaHiK : ℝ) / ocK := by norm_num [ocAlphaHiK, ocBetaHiK, ocK]
    dsimp only [d] at hg ⊢; linarith only [hg, hα_hi ⟨0, by omega⟩, hα_hi ⟨t, by omega⟩, hnum]
  have hd_ord_k (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (heq : ch.hAct = k) : d ≤ ((k * ncB2 : Int) : ℝ) / ocK := by
    have hg := hord_gap (by omega); rw [heq] at hg
    have hb2 : 2 * ((ocAlphaHiK : ℝ) / ocK) = (ncB2 : ℝ) / ocK := by norm_num [ocAlphaHiK, ncB2, ocK]
    have hsplit : ((k * ncB2 : Int) : ℝ) / ocK = (((k - 1 : ℕ) * ncB2 : Int) : ℝ) / ocK + (ncB2 : ℝ) / ocK := by
      have hk' : (k : Int) = (k - 1 : ℕ) + 1 := by omega
      push_cast [hk']; ring
    dsimp only [d] at hg ⊢; linarith only [hg, hα_hi ⟨0, by omega⟩, hα_hi ⟨t, by omega⟩, hb2, hsplit]
  have hd_d3_dm (dm : Int) (hdm : ncD3HiK ≤ dm) : d ≤ (dm : ℝ) / ocK +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨0, by omega⟩)) +
      scaledFootprintHalfAngle D (D.boundary.owner (bs ⟨t, by omega⟩)) := by
    have hle := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hdm) ocK_posR.le
    linarith only [hd_d3, hα_lo ⟨0, by omega⟩, hα_lo ⟨t, by omega⟩, hle]
  have hq_dich : qw = 0 ∨ (ew = 0 ∧ qw = 1) := by
    rcases hq_excl with h1 | ⟨hn1, h2⟩
    · left; rw [habs_qw]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h1 c; omega)
    · by_cases hq0 : qw = 0
      · left; exact hq0
      · right
        have h1e : ew = 0 := by rw [habs_ew]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h2 c; omega)
        have hle1 : qw ≤ 1 := by
          rw [habs_qw]; calc (absSet.filter _).card ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = nCut := Finset.card_fin nCut
            _ = 1 := hn1
        exact ⟨h1e, by omega⟩
  have hret {C : OCCap D ln ld bh} (hCa : C.arc = ch.arc_all) (hCf : C.faces = F_full) := hret_own hCa hCf
  rcases hq_dich with hq0 | ⟨he0, hq1⟩
  · by_cases he0 : ew = 0
    · by_cases h1 : ch.hAct = 1
      · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_1" hf1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.2.2.1 (by omega)
          (by rw [hs1.2.2.2.2.1]; exact hd_b1 h1)
          ⟨(fun _ => by rw [hs1.2.2.2.1]; simpa [h1] using hord_gap (by omega)), (fun h => by rw [hs1.2.2.2.2.2.2] at h; cases h)⟩
        exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
          Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_left _ _)⟩⟩
      · by_cases h2 : ch.hAct = 2
        · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_2" hf2 hs2.2.1 hs2.2.2.1 hs2.2.2.2.2.2.1 (by omega)
            (by rw [hs2.2.2.2.2.1]; exact hd_ord_k 2 (by omega) (by omega) h2)
            ⟨(fun _ => by rw [hs2.2.2.2.1]; simpa [h2] using hord_gap (by omega)), (fun h => by rw [hs2.2.2.2.2.2.2] at h; cases h)⟩
          exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
            Or.inl ⟨he0, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_right _ _)⟩⟩
        · by_cases h3 : ch.hAct = 3
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_3" hf3 hs3.2.1 hs3.2.2.1 hs3.2.2.2.2.2.1 (by omega)
              (by rw [hs3.2.2.2.2.1]; exact hd_ord_k 3 (by omega) (by omega) h3)
              ⟨(fun _ => by rw [hs3.2.2.2.1]; simpa [h3] using hord_gap (by omega)), (fun h => by rw [hs3.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inl ⟨he0, hq0, (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [hCk]; exact min_le_left _ _))⟩⟩
          · by_cases h4 : ch.hAct = 4
            · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_4" hf4 hs4.2.1 hs4.2.2.1 hs4.2.2.2.2.2.1 (by omega)
                (by rw [hs4.2.2.2.2.1]; exact hd_ord_k 4 (by omega) (by omega) h4)
                ⟨(fun _ => by rw [hs4.2.2.2.1]; simpa [h4] using hord_gap (by omega)), (fun h => by rw [hs4.2.2.2.2.2.2] at h; cases h)⟩
              exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                Or.inl ⟨he0, hq0, (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [hCk]; exact min_le_right _ _))⟩⟩
            · by_cases h5 : ch.hAct = 5
              · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_5" hf5 hs5.2.1 hs5.2.2.1 hs5.2.2.2.2.2.1 (by omega)
                  (by rw [hs5.2.2.2.2.1]; exact hd_d3)
                  ⟨(fun _ => by rw [hs5.2.2.2.1]; simpa [h5] using hord_gap (by omega)), (fun h => by rw [hs5.2.2.2.2.2.2] at h; cases h)⟩
                exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                  Or.inl ⟨he0, hq0, (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hCk]; exact min_le_left _ _))⟩⟩
              · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_6" hf6 hs6.2.1 hs6.2.2.1 hs6.2.2.2.2.2.1 (by omega)
                  (by rw [hs6.2.2.2.2.1]; exact hd_d3)
                  ⟨(fun _ => by rw [hs6.2.2.2.1]; exact hd_d3_dm _ (by decide)), (fun h => by rw [hs6.2.2.2.2.2.2] at h; cases h)⟩
                exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                  Or.inl ⟨he0, hq0, (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hCk]; exact min_le_right _ _))⟩⟩
    · by_cases he1 : ew = 1
      · by_cases ho0 : ow = 0
        · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e1_2" hfe12 hse12.2.1 hse12.2.2.1 hse12.2.2.2.2.2.1 (by omega)
            (by rw [hse12.2.2.2.2.1]; have h := hd_all_dec ho0; rw [show (t : ℝ) = 1 by exact_mod_cast (show t = 1 by omega), one_mul] at h; exact h)
            ⟨(fun _ => by rw [hse12.2.2.2.1]; have h := hord_gap (by omega); rw [show ch.hAct = 2 by omega] at h; simpa using h),
             (fun h => by rw [hse12.2.2.2.2.2.2] at h; cases h)⟩
          exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
            Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_left _ _)⟩)⟩
        · by_cases ho1 : ow = 1
          · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < ew by rw [he1]; decide)
            have hi0_s : (ch.absOpt i0).isSome = true := by
              have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
            have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
            have hi0_cases : i0.val = 0 ∨ i0.val = t - 1 := by omega
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e1_3" hfe13 hse13.2.1 hse13.2.2.1 hse13.2.2.2.2.1 (by omega)
              (by rw [hse13.2.2.2.1]; exact hd_d3)
              ⟨(fun h => by rw [hse13.2.2.2.2.2.1] at h; cases h), (fun _ => by
                rw [hse13.2.2.2.2.2.2]; rcases hi0_cases with h0 | hL
                · left; simpa [d, ho1] using h1d.1 h0
                · right; simpa [d, ho1] using h1d.2.1 hL)⟩
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_left _ _).trans (min_le_right _ _)⟩)⟩
          · by_cases ho2 : ow = 2
            · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < ew by rw [he1]; decide)
              have hi0_s : (ch.absOpt i0).isSome = true := by
                have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
              have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
              by_cases hend : i0.val = 0 ∨ i0.val = t - 1
              · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e1_4" hfe14 hse14.2.1 hse14.2.2.1 hse14.2.2.2.2.1 (by omega)
                  (by rw [hse14.2.2.2.1]; exact hd_d3)
                  ⟨(fun h => by rw [hse14.2.2.2.2.2.1] at h; cases h), (fun _ => by
                    rw [hse14.2.2.2.2.2.2]; rcases hend with h0 | hL
                    · left; simpa [d, ho2] using h1d.1 h0
                    · right; simpa [d, ho2] using h1d.2.1 hL)⟩
                exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                  Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_left _ _)⟩)⟩
              · have hmid := h1d.2.2 (by omega) (by omega); rw [ho2] at hmid
                obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row rm14 hrm14.1 hrm14.2.1 hrm14.2.2.2.1 hrm14.2.2.2.2.1 hrm14.2.2.2.2.2.2.2.1 hrm14.2.2.2.2.2.2.2.2.1
                  (by rw [hrm14.2.2.1]; omega) (by rw [hrm14.2.2.2.2.2.2.1]; exact hd_d3)
                  (by rw [hrm14.2.2.2.2.2.1]; norm_num [ncB2, ocAlphaHiK, ocBetaHiK] at hmid ⊢; exact hmid)
                exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                  Or.inr (Or.inl ⟨he1, hq0, (min_le_right _ _).trans ((min_le_left _ _).trans (by rw [hCk]; exact hrm14.2.2.2.2.2.2.2.2.2))⟩)⟩
            · by_cases ho3 : ow = 3
              · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < ew by rw [he1]; decide)
                have hi0_s : (ch.absOpt i0).isSome = true := by
                  have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
                have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
                by_cases hend : i0.val = 0 ∨ i0.val = t - 1
                · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e1_5" hfe15 hse15.2.1 hse15.2.2.1 hse15.2.2.2.2.1 (by omega)
                    (by rw [hse15.2.2.2.1]; exact hd_d3)
                    ⟨(fun h => by rw [hse15.2.2.2.2.2.1] at h; cases h), (fun _ => by
                      rw [hse15.2.2.2.2.2.2]; rcases hend with h0 | hL
                      · left; simpa [d, ho3] using h1d.1 h0
                      · right; simpa [d, ho3] using h1d.2.1 hL)⟩
                  exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                    Or.inr (Or.inl ⟨he1, hq0, by rw [hCk]; exact (min_le_right _ _).trans (min_le_right _ _)⟩)⟩
                · have hmid := h1d.2.2 (by omega) (by omega); rw [ho3] at hmid
                  obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row rm15 hrm15.1 hrm15.2.1 hrm15.2.2.2.1 hrm15.2.2.2.2.1 hrm15.2.2.2.2.2.2.2.1 hrm15.2.2.2.2.2.2.2.2.1
                    (by rw [hrm15.2.2.1]; omega) (by rw [hrm15.2.2.2.2.2.2.1]; exact hd_d3)
                    (by rw [hrm15.2.2.2.2.2.1]; norm_num [ncB2, ocAlphaHiK, ocBetaHiK] at hmid ⊢; exact hmid)
                  exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                    Or.inr (Or.inl ⟨he1, hq0, (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hCk]; exact hrm15.2.2.2.2.2.2.2.2.2))⟩)⟩
              · -- `ow ≥ 4, ew = 1 ⇒ hAct ≥ 6` → `c2_6` (`≥ c2_e1_5` in all 4 regimes!)
                obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_6" hf6 hs6.2.1 hs6.2.2.1 hs6.2.2.2.2.2.1 (by omega)
                  (by rw [hs6.2.2.2.2.1]; exact hd_d3)
                  ⟨(fun _ => by rw [hs6.2.2.2.1]; exact hd_d3_dm _ (by decide)), (fun h => by rw [hs6.2.2.2.2.2.2] at h; cases h)⟩
                exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                  Or.inr (Or.inl ⟨he1, hq0, (min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hCk]; exact he15_le_c26))⟩)⟩
      · by_cases he2 : ew = 2
        · by_cases ho0 : ow = 0
          · have h2b : d ≤ ((2 * ocBetaHiK : Int) : ℝ) / ocK := by
              have h := hd_all_dec ho0; dsimp only [d]; rw [show (t : ℝ) = 2 by exact_mod_cast (show t = 2 by omega)] at h; push_cast at h ⊢; rw [mul_div_assoc]; exact h
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_2e1_4" hf2e4 hs2e4.2.1 hs2e4.2.2.1 hs2e4.2.2.2.2.2.1 (by omega)
              (by rw [hs2e4.2.2.2.2.1]; exact h2b)
              ⟨(fun _ => by rw [hs2e4.2.2.2.1]; dsimp only [d] at h2b ⊢; linarith only [h2b, hα_lo ⟨0, by omega⟩, hα_lo ⟨t, by omega⟩]),
               (fun h => by rw [hs2e4.2.2.2.2.2.2] at h; cases h)⟩
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inl ⟨he2, hq0, by rw [hCk]; exact min_le_left _ _⟩))⟩
          · by_cases ho1 : ow = 1
            · have h2b1 : d ≤ ((2 * ocBetaHiK + ncB2 : Int) : ℝ) / ocK := hd_2e1_1 he2 hq0 ho1
              obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_2e1_5" hf2e5 hs2e5.2.1 hs2e5.2.2.1 hs2e5.2.2.2.2.2.1 (by omega)
                (by rw [hs2e5.2.2.2.2.1]; exact h2b1)
                ⟨(fun _ => by rw [hs2e5.2.2.2.1]; dsimp only [d] at h2b1 ⊢; linarith only [h2b1, hα_lo ⟨0, by omega⟩, hα_lo ⟨t, by omega⟩]),
                 (fun h => by rw [hs2e5.2.2.2.2.2.2] at h; cases h)⟩
              exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                Or.inr (Or.inr (Or.inl ⟨he2, hq0, (min_le_right _ _).trans (by rw [hCk]; exact min_le_left _ _)⟩))⟩
            · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_6" hf6 hs6.2.1 hs6.2.2.1 hs6.2.2.2.2.2.1 (by omega)
                (by rw [hs6.2.2.2.2.1]; exact hd_d3)
                ⟨(fun _ => by rw [hs6.2.2.2.1]; exact hd_d3_dm _ (by decide)), (fun h => by rw [hs6.2.2.2.2.2.2] at h; cases h)⟩
              exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                Or.inr (Or.inr (Or.inl ⟨he2, hq0, (min_le_right _ _).trans (by rw [hCk]; exact min_le_right _ _)⟩))⟩
        · -- `ew = 3, qw = 0` (`m4` only!) → `c2_3e1_6` (`ow = 0`) or `c2_e2_7_any` (`ow ≥ 1`).
          have he3 : ew = 3 := by
            have hle3 : ew ≤ 3 := by
              rw [habs_ew]
              exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ absSet))).trans he1_le3
            omega
          have hm4_eq : rows = ocCapCerts_m4 := hm4_or_e1_le2.resolve_left fun hle2 => by
            have hew_le : ew ≤ 2 := by
              rw [habs_ew]
              exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ absSet))).trans hle2
            omega
          obtain ⟨rfl, rfl, rfl⟩ := hm4_ln hm4_eq
          by_cases ho0 : ow = 0
          · have h3b : d ≤ (1695498 : ℝ) / ocK := by
              have h := hd_all_dec ho0; dsimp only [d]; rw [show (t : ℝ) = 3 by exact_mod_cast (show t = 3 by omega)] at h
              norm_num [ocBetaHiK] at h ⊢; have heq : (3 : ℝ) * (565166 / (ocK : ℝ)) = 1695498 / (ocK : ℝ) := by ring
              rwa [heq] at h
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row ocCapExtra_c2_3e1_6_m4 checkC2_3e1_6_m4_ok.1 checkC2_3e1_6_m4_ok.2.1
              rfl rfl rfl rfl (by change 6 ≤ ch.hAct; omega) h3b
              (by dsimp only [d] at h3b ⊢; have hdm : ((ocCapExtra_c2_3e1_6_m4.2.2.2.2.1 : Int) : ℝ) = 1695498 := by norm_num [ocCapExtra_c2_3e1_6_m4]
                  rw [hdm]; linarith only [h3b, hα_lo ⟨0, by omega⟩, hα_lo ⟨t, by omega⟩])
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨he3, hq0, hm4_eq, by rw [hCk]; exact checkC2_3e1_6_m4_ok.2.2.1⟩)))⟩
          · have hfm := capRow_lookup checkCapMidCerts_m4_ok checkCapRowsMeta_parts.2.2.2.2.1
              (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_7_any") = some ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [5000000, 5000000, 5000000], 1486486, 15000003, 9498413, 9010040))
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row _ hfm.1 hfm.2.1 rfl rfl rfl rfl
              (by change 7 ≤ ch.hAct; omega) hd_d3 (hd_d3_dm 1981770 le_rfl)
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨he3, hq0, hm4_eq, by rw [hCk]; exact checkC2_3e1_6_m4_ok.2.2.2.1⟩)))⟩
  · -- `ew = 0, qw = 1` (`e2 = 1`!)
    by_cases ho0 : ow = 0
    · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e2_3" hfe23 hse23.2.1 hse23.2.2.1 hse23.2.2.2.2.2.1 (by omega)
        (by rw [hse23.2.2.2.2.1]; have h := hd_all_dec ho0; rw [show (t : ℝ) = 1 by exact_mod_cast (show t = 1 by omega), one_mul] at h; exact h)
        ⟨(fun _ => by rw [hse23.2.2.2.1]; have h := hord_gap (by omega); rw [show ch.hAct = 3 by omega] at h; dsimp only [d]; simpa only [Nat.reduceSub, Nat.cast_ofNat] using h),
         (fun h => by rw [hse23.2.2.2.2.2.2] at h; cases h)⟩
      exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_left _ _).trans (min_le_left _ _))⟩)))⟩
    · by_cases ho1 : ow = 1
      · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < qw by rw [hq1]; decide)
        have hi0_s : (ch.absOpt i0).isSome = true := by
          have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
        have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
        have hi0_cases : i0.val = 0 ∨ i0.val = t - 1 := by omega
        obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e2_4" hfe24 hse24.2.1 hse24.2.2.1 hse24.2.2.2.2.1 (by omega)
          (by rw [hse24.2.2.2.1]; exact hd_d3)
          ⟨(fun h => by rw [hse24.2.2.2.2.2.1] at h; cases h), (fun _ => by
            rw [hse24.2.2.2.2.2.2]; rcases hi0_cases with h0 | hL
            · left; simpa [d, ho1] using h1d.1 h0
            · right; simpa [d, ho1] using h1d.2.1 hL)⟩
        exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_left _ _).trans (min_le_right _ _))⟩)))⟩
      · by_cases ho2 : ow = 2
        · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < qw by rw [hq1]; decide)
          have hi0_s : (ch.absOpt i0).isSome = true := by
            have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
          have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
          by_cases hend : i0.val = 0 ∨ i0.val = t - 1
          · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e2_5" hfe25 hse25.2.1 hse25.2.2.1 hse25.2.2.2.2.1 (by omega)
              (by rw [hse25.2.2.2.1]; exact hd_d3)
              ⟨(fun h => by rw [hse25.2.2.2.2.2.1] at h; cases h), (fun _ => by
                rw [hse25.2.2.2.2.2.2]; rcases hend with h0 | hL
                · left; simpa [d, ho2] using h1d.1 h0
                · right; simpa [d, ho2] using h1d.2.1 hL)⟩
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_right _ _).trans (min_le_left _ _))⟩)))⟩
          · have hmid := h1d.2.2 (by omega) (by omega); rw [ho2] at hmid
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row rm25 hrm25.1 hrm25.2.1 hrm25.2.2.2.1 hrm25.2.2.2.2.1 hrm25.2.2.2.2.2.2.2.1 hrm25.2.2.2.2.2.2.2.2.1
              (by rw [hrm25.2.2.1]; omega) (by rw [hrm25.2.2.2.2.2.2.1]; exact hd_d3)
              (by rw [hrm25.2.2.2.2.2.1]; norm_num [ncB2, ocAlphaHiK, ocBetaHiK] at hmid ⊢; exact hmid)
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl ((min_le_right _ _).trans ((min_le_left _ _).trans (by rw [hCk]; exact hrm25.2.2.2.2.2.2.2.2.2)))⟩)))⟩
        · by_cases ho3 : ow = 3
          · obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (show 0 < qw by rw [hq1]; decide)
            have hi0_s : (ch.absOpt i0).isSome = true := by
              have := (Finset.mem_filter.mp hi0).2; rw [Option.isSome_iff_ne_none]; intro h; rw [h] at this; cases this
            have h1d := hd_1dec (by omega) (by omega) i0 hi0_s
            by_cases hend : i0.val = 0 ∨ i0.val = t - 1
            · obtain ⟨C, hCa, hCf, hCk⟩ := hmk_full "c2_e2_6" hfe26 hse26.2.1 hse26.2.2.1 hse26.2.2.2.2.1 (by omega)
                (by rw [hse26.2.2.2.1]; exact hd_d3)
                ⟨(fun h => by rw [hse26.2.2.2.2.2.1] at h; cases h), (fun _ => by
                  rw [hse26.2.2.2.2.2.2]; rcases hend with h0 | hL
                  · left; simpa [d, ho3] using h1d.1 h0
                  · right; simpa [d, ho3] using h1d.2.1 hL)⟩
              exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl (by rw [hCk]; exact (min_le_right _ _).trans (min_le_right _ _))⟩)))⟩
            · have hmid := h1d.2.2 (by omega) (by omega); rw [ho3] at hmid
              obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row rm26 hrm26.1 hrm26.2.1 hrm26.2.2.2.1 hrm26.2.2.2.2.1 hrm26.2.2.2.2.2.2.2.1 hrm26.2.2.2.2.2.2.2.2.1
                (by rw [hrm26.2.2.1]; omega) (by rw [hrm26.2.2.2.2.2.2.1]; exact hd_d3)
                (by rw [hrm26.2.2.2.2.2.1]; norm_num [ncB2, ocAlphaHiK, ocBetaHiK] at hmid ⊢; exact hmid)
              exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inl ((min_le_right _ _).trans ((min_le_right _ _).trans (by rw [hCk]; exact hrm26.2.2.2.2.2.2.2.2.2)))⟩)))⟩
          · -- `ow ≥ 4, qw = 1 ⇒ hAct ≥ 7` → `c2_e2_7_any` at `m4` (`9,010,040 > 6,827,340`).
            have hm4_eq : rows = ocCapCerts_m4 := hm4_or_e2_0.resolve_left fun h1 => by
              have hq0' : qw = 0 := by
                rw [habs_qw]; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ h2 => ?_)
                have := h1 c; omega
              exact Nat.ne_of_gt (by rw [hq1]; decide : 0 < qw) hq0'
            obtain ⟨rfl, rfl, rfl⟩ := hm4_ln hm4_eq
            have hfm := capRow_lookup checkCapMidCerts_m4_ok checkCapRowsMeta_parts.2.2.2.2.1
              (rfl : ocCapMidCerts_m4.find? (fun z => z.1 == "c2_e2_7_any") = some ("c2_e2_7_any", 7, 3, 2, 1981770, 1981770, 0, false, 1, [5000000, 5000000, 5000000], 1486486, 15000003, 9498413, 9010040))
            obtain ⟨C, hCa, hCf, hCk⟩ := hmk_row _ hfm.1 hfm.2.1 rfl rfl rfl rfl
              (by change 7 ≤ ch.hAct; omega) hd_d3 (hd_d3_dm 1981770 le_rfl)
            exact ⟨C, ew, qw, absSet, (hret hCa hCf).1, (hret hCa hCf).2.1, (hret hCa hCf).2.2, (by rw [hCa]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hp_ap_arc j hj); exact hdp_ext.1 i), (by rw [hCa, hCf]; exact hdp_ext.2.1), (by rw [hCf]; exact hdp_ext.2.2), habs_ew, habs_qw,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨he0, hq1, Or.inr ⟨hm4_eq, by rw [hCk]; exact checkC2_3e1_6_m4_ok.2.2.2.1⟩⟩)))⟩

/-- Helper: if `e` is a double-pocket edge `{p1, p2}` with `2 ≤ |(N(p1) ∪ N(p2)) ∩ deepShellSites D|`,
then `(N(p1) ∪ N(p2)) ∩ deepShellSites D = {CR.core j, CR.core (finRotate CR.R j)}` and
`CR.outerCoreApex j ∈ {p1, p2}`. -/
private lemma dp_identify_core_pair (D : RadialStrictVoronoiCover 30 radius)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {p1 p2 : Fin D.m} (hp1 : p1 ∈ pureShellSites D) (hp2 : p2 ∈ pureShellSites D)
    (h12 : VoronoiAdjacent D.center p1 p2)
    (hge2 : 2 ≤ ((neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D).card) :
    ∃ j : Fin CR.R,
      (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D =
        {CR.core j, CR.core (finRotate CR.R j)} ∧
      (CR.outerCoreApex j = p1 ∨ CR.outerCoreApex j = p2) := by
  let N_dp := (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D
  have hnb (u z : Fin D.m) (hu : u ∈ pureShellSites D) (hz : z ∈ deepShellSites D) : u ≠ z := fun h => by
    obtain ⟨_, d, hd, hadj⟩ := Finset.mem_filter.mp hz; exact (Finset.mem_filter.mp hu).2 d hd (h ▸ hadj)
  have hClique : ∀ a ∈ N_dp, ∀ b ∈ N_dp, a ≠ b → DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.CoreConsecutive CR a b := by
    intro a ha b hb hab
    have haU := Finset.mem_union.mp (Finset.mem_inter.mp ha).1
    have hbU := Finset.mem_union.mp (Finset.mem_inter.mp hb).1
    have haD := (Finset.mem_inter.mp ha).2
    have hbD := (Finset.mem_inter.mp hb).2
    rcases haU with ha1 | ha2 <;> rcases hbU with hb1 | hb2
    · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp ha1).symm
      have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hb1
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [a, p1, b] (by simp)
        (by simp [hab, h1.1, h2.1]) haD hbD
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hp1)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp ha1).symm
      have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hb2
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [a, p1, p2, b] (by simp)
        (by simp [hab, h1.1, h2.1, h12.1, (hnb p2 a hp2 haD).symm, hnb p1 b hp1 hbD]) haD hbD
        (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption)
    · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp ha2).symm
      have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hb1
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [a, p2, p1, b] (by simp)
        (by simp [hab, h1.1, h2.1, h12.1.symm, (hnb p1 a hp1 haD).symm, hnb p2 b hp2 hbD]) haD hbD
        (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
                        · exact h1
                        · exact h12.symm
                        · exact h2)
    · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp ha2).symm
      have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hb2
      exact DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.no_pureShell_path_between_nonconsecutive_core hConn CR [a, p2, b] (by simp)
        (by simp [hab, h1.1, h2.1]) haD hbD
        (fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hp2)
        (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have hle2 := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.core_consecutive_clique_card_le_two CR Finset.inter_subset_right hClique
  obtain ⟨a0, b0, hab0, hEq⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  obtain ⟨j, hj⟩ := hClique a0 (show a0 ∈ N_dp by dsimp [N_dp]; rw [hEq]; simp) b0 (show b0 ∈ N_dp by dsimp [N_dp]; rw [hEq]; simp) hab0
  let x := CR.core j; let y := CR.core (finRotate CR.R j)
  have hN_eq : N_dp = {x, y} := by change (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D = _; rw [hEq, hj]
  have hxU := Finset.mem_union.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : x ∈ N_dp)).1
  have hyU := Finset.mem_union.mp (Finset.mem_inter.mp (by rw [hN_eq]; simp : y ∈ N_dp)).1
  have hxD := CR.core_mem_deepShell j
  have hyD := CR.core_mem_deepShell (finRotate CR.R j)
  have hnot_xy_P : x ∉ pureShellSites D ∧ y ∉ pureShellSites D :=
    ⟨fun hp => hnb x x hp hxD rfl, fun hp => hnb y y hp hyD rfl⟩
  refine ⟨j, hN_eq, ?_⟩
  rcases hxU with hx1 | hx2 <;> rcases hyU with hy1 | hy2
  · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx1).symm
    have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hy1
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, p1, y] le_rfl
      (by simp [h1.1, h2.1]; exact (CR.core_adj_next j).1) (by simp [x, y])
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hp1)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa.1 with h | h | h
    · exact (hnot_xy_P.1 (h ▸ hpa.2)).elim
    · exact Or.inl h
    · exact (hnot_xy_P.2 (h ▸ hpa.2)).elim
  · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx1).symm
    have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hy2
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, p1, p2, y] (by simp)
      (by simp [h1.1, h2.1, h12.1, (hnb p2 x hp2 hxD).symm, hnb p1 y hp1 hyD]; exact (CR.core_adj_next j).1) (by simp [x, y])
      (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa.1 with h | h | h | h
    · exact (hnot_xy_P.1 (h ▸ hpa.2)).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hnot_xy_P.2 (h ▸ hpa.2)).elim
  · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx2).symm
    have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hy1
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, p2, p1, y] (by simp)
      (by simp [h1.1, h2.1, h12.1.symm, (hnb p1 x hp1 hxD).symm, hnb p2 y hp2 hyD]; exact (CR.core_adj_next j).1) (by simp [x, y])
      (fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
                      · exact h1
                      · exact h12.symm
                      · exact h2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa.1 with h | h | h | h
    · exact (hnot_xy_P.1 (h ▸ hpa.2)).elim
    · exact Or.inr h
    · exact Or.inl h
    · exact (hnot_xy_P.2 (h ▸ hpa.2)).elim
  · have h1 := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx2).symm
    have h2 := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hy2
    have hpa := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.pureShell_path_step_contains_outerCoreApex hConn CR j [x, p2, y] le_rfl
      (by simp [h1.1, h2.1]; exact (CR.core_adj_next j).1) (by simp [x, y])
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hp2)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa.1 with h | h | h
    · exact (hnot_xy_P.1 (h ▸ hpa.2)).elim
    · exact Or.inr h
    · exact (hnot_xy_P.2 (h ▸ hpa.2)).elim

/-- Small helper: `rotPow` arithmetic for indexing cyclic stars. -/
private lemma rotPow_add_eq {k a b : ℕ} (s : Fin k) : rotPow k a (rotPow k b s) = rotPow k (a + b) s := by
  dsimp only [rotPow]; rw [Function.iterate_add_apply]

private lemma rotPow_mod {k a : ℕ} (hk : 0 < k) (s : Fin k) : rotPow k (a % k) s = rotPow k a s := by
  apply Fin.ext; rw [rotPow_val hk, rotPow_val hk, Nat.add_mod_mod]

set_option maxHeartbeats 800000 in
/-- Ordered double-pocket `OCCap` builder (`CR.outerCoreApex j = p1`).
Handles all 3 CCW topologies (`A: 2 < m2 < kw1 - 1`, `B: m2 = 2`, `C: m2 = kw1 - 1`) uniformly. -/
private lemma make_double_pocket_cap_ordered (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (j : Fin CR.R)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_or_e1_le2 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 2 ∨ rows = ocCapCerts_m4)
    {p1 p2 : Fin D.m} (hp1 : p1 ∈ pureShellSites D) (hp2 : p2 ∈ pureShellSites D)
    (h12 : VoronoiAdjacent D.center p1 p2)
    (hIso1 : neighbors D.center p1 ∩ pureShellSites D = {p2})
    (hIso2 : neighbors D.center p2 ∩ pureShellSites D = {p1})
    (hN_eq : (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D =
      {CR.core j, CR.core (finRotate CR.R j)})
    (hp1_ap : CR.outerCoreApex j = p1) :
    ∃ (C : OCCap D ln ld bh) (ew qw : ℕ) (absSet : Finset (Fin nCut)),
      (∀ f ∈ C.faces, p1 ∈ f.val ∨ p2 ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) ∧
      (∀ j : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet) ∧
      ew = (absSet.filter fun c => dec.capFaces c = 1).card ∧
      qw = (absSet.filter fun c => dec.capFaces c = 2).card ∧
      ((ew = 0 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_1") (capCostOf rows "c2_2"))
             (min (min (capCostOf rows "c2_3") (capCostOf rows "c2_4")) (min (capCostOf rows "c2_5") (capCostOf rows "c2_6"))) ≤ C.costK) ∨
       (ew = 1 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_e1_2") (capCostOf rows "c2_e1_3"))
             (min (capCostOf rows "c2_e1_4") (capCostOf rows "c2_e1_5")) ≤ C.costK) ∨
       (ew = 2 ∧ qw = 0 ∧
         min (capCostOf rows "c2_2e1_4") (min (capCostOf rows "c2_2e1_5") (capCostOf rows "c2_6")) ≤ C.costK) ∨
       (ew = 0 ∧ qw = 1 ∧
         (min (min (capCostOf rows "c2_e2_3") (capCostOf rows "c2_e2_4"))
              (min (capCostOf rows "c2_e2_5") (capCostOf rows "c2_e2_6")) ≤ C.costK ∨
          (rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK))) ∨
       (ew = 3 ∧ qw = 0 ∧ rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK)) := by
  have hU := hT.1
  let x := CR.core j; let y := CR.core (finRotate CR.R j)
  have hxInt : x ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell j)
  have hyInt : y ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (CR.core_mem_shell _)
  have hp1Int : p1 ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp1).1
  have hp2Int : p2 ∈ D.interiorSites := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hp2).1
  have hp1_nb := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p1).mp hp1Int
  have hp2_nb := (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p2).mp hp2Int
  let kw1 := (neighbors D.center p1).card
  let kw2 := (neighbors D.center p2).card
  have hkw1 : 4 ≤ kw1 := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D hp1Int
  have hkw2 : 4 ≤ kw2 := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D hp2Int
  obtain ⟨nbr1, F1, hcyc1⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hp1_nb (k := kw1) rfl
  obtain ⟨nbr2, F2, hcyc2⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle D.normalizedCover hp2_nb (k := kw2) rfl
  have hnbr1_inj : Function.Injective nbr1 := fun a b h => F1.injective (by rw [(hcyc1 a).2, (hcyc1 b).2, h])
  have hnbr2_inj : Function.Injective nbr2 := fun a b h => F2.injective (by rw [(hcyc2 a).2, (hcyc2 b).2, h])
  have hnbr1_surj : Function.Surjective nbr1 :=
    ((Fintype.bijective_iff_injective_and_card nbr1).mpr ⟨hnbr1_inj, by
      rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.symm)), Fintype.card_coe]⟩).2
  have hnbr2_surj : Function.Surjective nbr2 :=
    ((Fintype.bijective_iff_injective_and_card nbr2).mpr ⟨hnbr2_inj, by
      rw [Fintype.card_fin, Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.symm)), Fintype.card_coe]⟩).2
  have hv1 (i : Fin kw1) : (F1 i).val.val = {p1, (nbr1 i).val, (nbr1 (finRotate kw1 i)).val} := by
    rw [(hcyc1 i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp1_nb (nbr1 i)).complete_faces, (hcyc1 i).1]
  have hv2 (i : Fin kw2) : (F2 i).val.val = {p2, (nbr2 i).val, (nbr2 (finRotate kw2 i)).val} := by
    rw [(hcyc2 i).2, (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp2_nb (nbr2 i)).complete_faces, (hcyc2 i).1]
  have hF1_inj : Function.Injective (fun i : Fin kw1 => (F1 i).val) := fun a b h => F1.injective (Subtype.ext h)
  have hF2_inj : Function.Injective (fun i : Fin kw2 => (F2 i).val) := fun a b h => F2.injective (Subtype.ext h)
  have hne_rot1 (i : Fin kw1) : (nbr1 i).val ≠ (nbr1 (finRotate kw1 i)).val := fun h => by
    have he := congrArg Fin.val (hnbr1_inj (Subtype.ext h))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
    have := i.isLt; by_cases h1 : i.val + 1 < kw1
    · rw [Nat.mod_eq_of_lt h1] at he; omega
    · rw [show i.val + 1 = kw1 by omega, Nat.mod_self] at he; omega
  have hne_rot2 (i : Fin kw2) : (nbr2 i).val ≠ (nbr2 (finRotate kw2 i)).val := fun h => by
    have he := congrArg Fin.val (hnbr2_inj (Subtype.ext h))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
    have := i.isLt; by_cases h1 : i.val + 1 < kw2
    · rw [Nat.mod_eq_of_lt h1] at he; omega
    · rw [show i.val + 1 = kw2 by omega, Nat.mod_self] at he; omega
  have hde1 (i : Fin kw1) : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F1 i).val) =
      {(p1, (nbr1 i).val), ((nbr1 i).val, (nbr1 (finRotate kw1 i)).val), ((nbr1 (finRotate kw1 i)).val, p1)} := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp1_nb (nbr1 i)).positive
    rw [(hcyc1 i).1] at hp
    exact directedEdges_positiveTriangle_of_pos_orient D (F1 i).val (nbr1 i).property.1 (hne_rot1 i) (nbr1 _).property.1.symm (hv1 i) hp
  have hde2 (i : Fin kw2) : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F2 i).val) =
      {(p2, (nbr2 i).val), ((nbr2 i).val, (nbr2 (finRotate kw2 i)).val), ((nbr2 (finRotate kw2 i)).val, p2)} := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp2_nb (nbr2 i)).positive
    rw [(hcyc2 i).1] at hp
    exact directedEdges_positiveTriangle_of_pos_orient D (F2 i).val (nbr2 i).property.1 (hne_rot2 i) (nbr2 _).property.1.symm (hv2 i) hp
  have hfa1 (i : Fin kw1) : scaledFaceArea D (F1 i).val =
      cross (scaledCenter D p1) (scaledCenter D (nbr1 i).val) / 2 +
      cross (scaledCenter D (nbr1 i).val) (scaledCenter D (nbr1 (finRotate kw1 i)).val) / 2 +
      cross (scaledCenter D (nbr1 (finRotate kw1 i)).val) (scaledCenter D p1) / 2 := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp1_nb (nbr1 i)).positive
    rw [(hcyc1 i).1] at hp
    exact scaledFaceArea_of_pos_orient D (F1 i).val (nbr1 i).property.1 (hne_rot1 i) (nbr1 _).property.1.symm (hv1 i) hp
  have hfa2 (i : Fin kw2) : scaledFaceArea D (F2 i).val =
      cross (scaledCenter D p2) (scaledCenter D (nbr2 i).val) / 2 +
      cross (scaledCenter D (nbr2 i).val) (scaledCenter D (nbr2 (finRotate kw2 i)).val) / 2 +
      cross (scaledCenter D (nbr2 (finRotate kw2 i)).val) (scaledCenter D p2) / 2 := by
    have hp := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step D.normalizedCover hp2_nb (nbr2 i)).positive
    rw [(hcyc2 i).1] at hp
    exact scaledFaceArea_of_pos_orient D (F2 i).val (nbr2 i).property.1 (hne_rot2 i) (nbr2 _).property.1.symm (hv2 i) hp
  -- Root `F1` at `s0` (`F1 s0 = CR.outerCoreFace j`, `nbr1 s0 = y`, `nbr1 (s0+1) = x`).
  obtain ⟨s0, hs0_sub⟩ := F1.surjective ⟨CR.outerCoreFace j, by rw [← hp1_ap]; exact (CR.outerCoreApex_spec j).1⟩
  have hs0_F : (F1 s0).val = CR.outerCoreFace j := congrArg Subtype.val hs0_sub
  have hs0_yx : (nbr1 s0).val = y ∧ (nbr1 (finRotate kw1 s0)).val = x := by
    have hpd := (CR.outerCoreFace_spec j).2.2.2; rw [← hs0_F, hde1 s0] at hpd
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpd
    have hap := CR.outerCoreApex_spec j
    rcases hpd with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact (hap.2.2.1 (hp1_ap.symm ▸ h1.symm)).elim
    · exact ⟨h1.symm, h2.symm⟩
    · exact (hap.2.1 (hp1_ap.symm ▸ h2.symm)).elim
  -- Locate `p2 = nbr1 (s0 + m2)` (`2 ≤ m2 ≤ kw1 - 1`) and `p1 = nbr2 r0`.
  obtain ⟨idx_p2, hidx_p2⟩ := hnbr1_surj ⟨p2, h12⟩
  obtain ⟨m2, hm2_lt, hm2_eq⟩ := exists_rotPow_eq s0 idx_p2
  have hp2_at : (nbr1 (rotPow kw1 m2 s0)).val = p2 := by rw [hm2_eq, hidx_p2]
  have hm2_ge2 : 2 ≤ m2 := by
    by_contra hlt; rcases (show m2 = 0 ∨ m2 = 1 by omega) with h0 | h1
    · rw [h0, rotPow_zero, hs0_yx.1] at hp2_at
      obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell (finRotate CR.R j))
      exact (Finset.mem_filter.mp hp2).2 z hz (hp2_at ▸ hadj)
    · rw [h1, show rotPow kw1 1 s0 = finRotate kw1 s0 from rfl, hs0_yx.2] at hp2_at
      obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp (CR.core_mem_deepShell j)
      exact (Finset.mem_filter.mp hp2).2 z hz (hp2_at ▸ hadj)
  obtain ⟨r0, hr0⟩ := hnbr2_surj ⟨p1, h12.symm⟩
  have hp1_at : (nbr2 r0).val = p1 := congrArg Subtype.val hr0
  -- Identify the two shared faces around edge `p1 - p2`.
  let i_prev := rotPow kw1 (m2 - 1) s0
  let i_m2 := rotPow kw1 m2 s0
  have hrot_ip : finRotate kw1 i_prev = i_m2 := by
    rw [← rotPow_succ, show m2 - 1 + 1 = m2 by omega]
  have hF2_r0 : (F2 r0).val = (F1 i_prev).val ∧
      (nbr2 (rotPow kw2 1 r0)).val = (nbr1 i_prev).val := by
    have heqF : (F2 r0).val = (F1 i_prev).val :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover (F2 r0).val (F1 i_prev).val (p2, p1)
        (by rw [hde2 r0, hp1_at]; simp)
        (by rw [hde1 i_prev, hrot_ip, hp2_at]; simp)
    refine ⟨heqF, ?_⟩
    have hm := (show (nbr2 (finRotate kw2 r0)).val ∈ (F2 r0).val.val by rw [hv2 r0]; simp)
    rw [heqF, hv1 i_prev, hrot_ip, hp2_at] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact ((hp1_at ▸ hne_rot2 r0) h.symm).elim
    · exact h
    · exact ((nbr2 (finRotate kw2 r0)).property.1.symm h).elim
  have hF2_rL : (F2 (rotPow kw2 (kw2 - 1) r0)).val = (F1 i_m2).val ∧
      (nbr2 (rotPow kw2 (kw2 - 1) r0)).val = (nbr1 (finRotate kw1 i_m2)).val := by
    have hrot_rL : finRotate kw2 (rotPow kw2 (kw2 - 1) r0) = r0 := by
      rw [← rotPow_succ, show kw2 - 1 + 1 = kw2 by omega, rotPow_self]
    have heqF : (F2 (rotPow kw2 (kw2 - 1) r0)).val = (F1 i_m2).val :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ (p1, p2)
        (by rw [hde2, hrot_rL, hp1_at]; simp)
        (by rw [hde1 i_m2, hp2_at]; simp)
    refine ⟨heqF, ?_⟩
    have hm := (show (nbr2 (rotPow kw2 (kw2 - 1) r0)).val ∈ (F2 (rotPow kw2 (kw2 - 1) r0)).val.val by rw [hv2]; simp)
    rw [heqF, hv1 i_m2, hp2_at] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · have hne := hne_rot2 (rotPow kw2 (kw2 - 1) r0); rw [hrot_rL, hp1_at] at hne; exact (hne h).elim
    · exact ((nbr2 _).property.1.symm h).elim
    · exact h
  -- Shared-neighbor uniqueness for any `u ∈ BoundarySites D` (or `x`/`y`) adjacent to both `p1` and `p2`.
  have hshared (u : Fin D.m) (h1u : VoronoiAdjacent D.center p1 u) (h2u : VoronoiAdjacent D.center p2 u) :
      u = (nbr1 i_prev).val ∨ u = (nbr1 (finRotate kw1 i_m2)).val := by
    obtain ⟨f, hf⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D h12 h2u h1u.symm
    have hdir := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff _
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f) p1 p2).mpr
      ⟨h12.1, by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hf]; simp,
              by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hf]; simp⟩
    rcases hdir with hL | hR
    · have heq := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover f (F1 i_m2).val (p1, p2) hL
        (by rw [hde1 i_m2, hp2_at]; simp)
      have hm : u ∈ (F1 i_m2).val.val := by rw [← heq, hf]; simp
      rw [hv1 i_m2, hp2_at] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (h1u.1.symm h).elim
      · exact (h2u.1.symm h).elim
      · exact Or.inr h
    · have heq := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover f (F1 i_prev).val (p2, p1) hR
        (by rw [hde1 i_prev, hrot_ip, hp2_at]; simp)
      have hm : u ∈ (F1 i_prev).val.val := by rw [← heq, hf]; simp
      rw [hv1 i_prev, hrot_ip, hp2_at] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (h1u.1.symm h).elim
      · exact Or.inl h
      · exact (h2u.1.symm h).elim
  have hp2_x_imp : VoronoiAdjacent D.center p2 x → m2 = 2 := fun h2x => by
    have h1x : VoronoiAdjacent D.center p1 x := by rw [← hs0_yx.2]; exact (nbr1 (finRotate kw1 s0)).property
    rcases hshared x h1x h2x with h | h
    · have h1 := rotPow_inj_lt (s := s0) (a := 1) (b := m2 - 1) (by omega) (by omega) (hnbr1_inj (Subtype.ext (hs0_yx.2.trans h)))
      omega
    · have h1 := rotPow_inj_lt (s := s0) (a := 1) (b := (m2 + 1) % kw1) (by omega) (Nat.mod_lt _ (by omega))
        (hnbr1_inj (Subtype.ext (hs0_yx.2.trans (h.trans (congrArg (fun z => (nbr1 z).val) (by rw [← rotPow_succ, ← rotPow_mod (by omega)]))))))
      by_cases hlt : m2 + 1 < kw1
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have he : m2 + 1 = kw1 := by omega
        rw [he, Nat.mod_self] at h1; omega
  have hp2_y_imp : VoronoiAdjacent D.center p2 y → m2 = kw1 - 1 := fun h2y => by
    have h1y : VoronoiAdjacent D.center p1 y := by rw [← hs0_yx.1]; exact (nbr1 s0).property
    rcases hshared y h1y h2y with h | h
    · have h1 := rotPow_inj_lt (s := s0) (a := 0) (b := m2 - 1) (by omega) (by omega) (hnbr1_inj (Subtype.ext (hs0_yx.1.trans h)))
      omega
    · have h1 := rotPow_inj_lt (s := s0) (a := 0) (b := (m2 + 1) % kw1) (by omega) (Nat.mod_lt _ (by omega))
        (hnbr1_inj (Subtype.ext (hs0_yx.1.trans (h.trans (congrArg (fun z => (nbr1 z).val) (by rw [← rotPow_succ, ← rotPow_mod (by omega)]))))))
      by_cases hlt : m2 + 1 < kw1
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · omega
  -- Helper: any neighbor of `p1` or `p2` outside `{p1, p2, x, y}` is in `BoundarySites D`.
  have hmem_B_of_adj {u v : Fin D.m} (huv : u = p1 ∨ u = p2) (hadj : VoronoiAdjacent D.center u v)
      (hn1 : v ≠ p1) (hn2 : v ≠ p2) (hnx : v ≠ x) (hny : v ≠ y) : v ∈ BoundarySites D := by
    have huP : u ∈ pureShellSites D := by rcases huv with rfl | rfl <;> assumption
    rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D v with hB | hS | hD
    · exact hB
    · exfalso
      by_cases hDS : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center v z
      · have hmem : v ∈ (neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (by
            rcases huv with rfl | rfl
            · exact Or.inl (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)
            · exact Or.inr (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj)),
            Finset.mem_filter.mpr ⟨hS, hDS⟩⟩
        rw [hN_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim hnx hny
      · push Not at hDS
        have hvP : v ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hS, hDS⟩
        rcases huv with rfl | rfl
        · exact hn2 (Finset.mem_singleton.mp (hIso1 ▸ Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, hvP⟩))
        · exact hn1 (Finset.mem_singleton.mp (hIso2 ▸ Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, hvP⟩))
    · exact ((Finset.mem_filter.mp huP).2 v hD hadj).elim
  have hnb1_B (a : ℕ) (ha2 : 2 ≤ a) (haL : a ≤ kw1 - 1) (hne : a ≠ m2) :
      (nbr1 (rotPow kw1 a s0)).val ∈ BoundarySites D :=
    hmem_B_of_adj (Or.inl rfl) (nbr1 _).property (nbr1 _).property.1.symm
      (fun h => hne (rotPow_inj_lt (by omega) hm2_lt (hnbr1_inj (Subtype.ext (h.trans hp2_at.symm)))))
      (fun h => by have := rotPow_inj_lt (s := s0) (a := a) (b := 1) (by omega) (by omega) (hnbr1_inj (Subtype.ext (h.trans hs0_yx.2.symm))); omega)
      (fun h => by have := rotPow_inj_lt (s := s0) (a := a) (b := 0) (by omega) (by omega) (hnbr1_inj (Subtype.ext (h.trans hs0_yx.1.symm))); omega)
  have hnb2_B (b : ℕ) (hb1 : 1 ≤ b) (hbL : b ≤ kw2 - 1)
      (hnx : (nbr2 (rotPow kw2 b r0)).val ≠ x) (hny : (nbr2 (rotPow kw2 b r0)).val ≠ y) :
      (nbr2 (rotPow kw2 b r0)).val ∈ BoundarySites D :=
    hmem_B_of_adj (Or.inr rfl) (nbr2 _).property
      (fun h => by have := rotPow_inj_lt (s := r0) (a := b) (b := 0) (by omega) (by omega) (hnbr2_inj (Subtype.ext (h.trans hp1_at.symm))); omega)
      (nbr2 _).property.1.symm hnx hny
  have hdir_f1 (i : Fin kw1) : ((nbr1 i).val, (nbr1 (finRotate kw1 i)).val) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F1 i).val) := by
    rw [hde1 i]; simp
  have hdir_f2 (i : Fin kw2) : ((nbr2 i).val, (nbr2 (finRotate kw2 i)).val) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F2 i).val) := by
    rw [hde2 i]; simp
  have hnot_B_xy : x ∉ BoundarySites D ∧ y ∉ BoundarySites D :=
    ⟨(DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp hxInt, (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D y).mp hyInt⟩
  have hp_ne_xy : p1 ≠ x ∧ p1 ≠ y ∧ p2 ≠ x ∧ p2 ≠ y := by
    have hnb' (u z : Fin D.m) (hu : u ∈ pureShellSites D) (hz : z ∈ deepShellSites D) : u ≠ z := fun h => by
      obtain ⟨_, d, hd, hadj⟩ := Finset.mem_filter.mp hz; exact (Finset.mem_filter.mp hu).2 d hd (h ▸ hadj)
    exact ⟨hnb' p1 x hp1 (CR.core_mem_deepShell j), hnb' p1 y hp1 (CR.core_mem_deepShell _),
           hnb' p2 x hp2 (CR.core_mem_deepShell j), hnb' p2 y hp2 (CR.core_mem_deepShell _)⟩
  have hnot_B_p : p1 ∉ BoundarySites D ∧ p2 ∉ BoundarySites D :=
    ⟨(DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p1).mp hp1Int, (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D p2).mp hp2Int⟩
  -- Helper: any `j` with `boundaryEdgeApex D j = p1` corresponds to a unique `a < kw1` with both endpoints in `B`.
  have hap1_idx (j : Fin D.B) (hj : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1) :
      ∃ a < kw1, (F1 (rotPow kw1 a s0)).val = boundaryEdgeFace D j ∧
        (nbr1 (rotPow kw1 a s0)).val = D.boundary.owner j ∧
        (nbr1 (rotPow kw1 (a + 1) s0)).val = D.boundary.owner (D.boundary.next j) ∧
        (nbr1 (rotPow kw1 a s0)).val ∈ BoundarySites D ∧
        (nbr1 (rotPow kw1 (a + 1) s0)).val ∈ BoundarySites D := by
    have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j
    have hp1_in : p1 ∈ (boundaryEdgeFace D j).val := hj ▸ hsp.1
    have hpo : VoronoiAdjacent D.center p1 (D.boundary.owner j) :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (fun h => hnot_B_p.1 (h ▸ D.boundary.owner_boundary j)) hp1_in (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j)
    obtain ⟨idx, hidx⟩ := hnbr1_surj ⟨D.boundary.owner j, hpo⟩
    obtain ⟨a, ha_lt, rfl⟩ := exists_rotPow_eq s0 idx
    have heqF : (F1 (rotPow kw1 a s0)).val = boundaryEdgeFace D j :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ (p1, D.boundary.owner j)
        (by rw [hde1, congrArg Subtype.val hidx]; simp)
        (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D j, hj]; simp)
    have hnxt : (nbr1 (rotPow kw1 (a + 1) s0)).val = D.boundary.owner (D.boundary.next j) := by
      have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
      rw [← heqF, hv1, ← rotPow_succ] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hnot_B_p.1 (h.symm ▸ D.boundary.owner_boundary _)).elim
      · exact (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j ((congrArg Subtype.val hidx).symm.trans h.symm)).elim
      · exact h.symm
    exact ⟨a, ha_lt, heqF, congrArg Subtype.val hidx, hnxt,
      by rw [congrArg Subtype.val hidx]; exact D.boundary.owner_boundary j,
      by rw [hnxt]; exact D.boundary.owner_boundary _⟩
  have hap2_idx (j : Fin D.B) (hj : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) :
      ∃ b < kw2, (F2 (rotPow kw2 b r0)).val = boundaryEdgeFace D j ∧
        (nbr2 (rotPow kw2 b r0)).val = D.boundary.owner j ∧
        (nbr2 (rotPow kw2 (b + 1) r0)).val = D.boundary.owner (D.boundary.next j) ∧
        (nbr2 (rotPow kw2 b r0)).val ∈ BoundarySites D ∧
        (nbr2 (rotPow kw2 (b + 1) r0)).val ∈ BoundarySites D := by
    have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D j
    have hp2_in : p2 ∈ (boundaryEdgeFace D j).val := hj ▸ hsp.1
    have hpo : VoronoiAdjacent D.center p2 (D.boundary.owner j) :=
      DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D _ (fun h => hnot_B_p.2 (h ▸ D.boundary.owner_boundary j)) hp2_in (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j)
    obtain ⟨idx, hidx⟩ := hnbr2_surj ⟨D.boundary.owner j, hpo⟩
    obtain ⟨b, hb_lt, rfl⟩ := exists_rotPow_eq r0 idx
    have heqF : (F2 (rotPow kw2 b r0)).val = boundaryEdgeFace D j :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ (p2, D.boundary.owner j)
        (by rw [hde2, congrArg Subtype.val hidx]; simp)
        (by rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D j, hj]; simp)
    have hnxt : (nbr2 (rotPow kw2 (b + 1) r0)).val = D.boundary.owner (D.boundary.next j) := by
      have hm := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
      rw [← heqF, hv2, ← rotPow_succ] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (hnot_B_p.2 (h.symm ▸ D.boundary.owner_boundary _)).elim
      · exact (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j ((congrArg Subtype.val hidx).symm.trans h.symm)).elim
      · exact h.symm
    exact ⟨b, hb_lt, heqF, congrArg Subtype.val hidx, hnxt,
      by rw [congrArg Subtype.val hidx]; exact D.boundary.owner_boundary j,
      by rw [hnxt]; exact D.boundary.owner_boundary _⟩
  have hcard_b1_of_2int {f : D.Face} {u v : Fin D.m}
      (hu_in : u ∈ f.val) (hv_in : v ∈ f.val) (hne : u ≠ v)
      (hu : u ∉ BoundarySites D) (hv : v ∉ BoundarySites D) :
      (f.val ∩ BoundarySites D).card ≤ 1 := by
    have hsub : f.val ∩ BoundarySites D ⊆ f.val \ {u, v} := fun z hz => by
      rcases Finset.mem_inter.mp hz with ⟨hzf, hzB⟩
      refine Finset.mem_sdiff.mpr ⟨hzf, fun h => ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact hu hzB
      · exact hv (Finset.mem_singleton.mp h' ▸ hzB)
    have hpair : ({u, v} : Finset (Fin D.m)) ⊆ f.val := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | h'
      · exact hu_in
      · exact Finset.mem_singleton.mp h' ▸ hv_in
    calc (f.val ∩ BoundarySites D).card
        ≤ (f.val \ {u, v}).card := Finset.card_le_card hsub
      _ = f.val.card - ({u, v} : Finset _).card := Finset.card_sdiff_of_subset hpair
      _ = 1 := by rw [f.card, Finset.card_pair hne]
  have hF1_eq_F2_imp {a : Fin kw1} {b : Fin kw2} (heq : (F1 a).val = (F2 b).val) :
      b = r0 ∨ b = rotPow kw2 (kw2 - 1) r0 := by
    have hdir := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff _
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (F2 b).val)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover (F2 b).val) p1 p2).mpr
      ⟨h12.1, by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, ← heq, hv1 a]; simp,
              by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices, hv2 b]; simp⟩
    rcases hdir with hL | hR
    · right
      have hrot_rL : finRotate kw2 (rotPow kw2 (kw2 - 1) r0) = r0 := by
        rw [← rotPow_succ, show kw2 - 1 + 1 = kw2 by omega, rotPow_self]
      exact hF2_inj (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ (p1, p2) hL
        (by rw [hde2, hrot_rL, hp1_at]; simp))
    · left
      exact hF2_inj (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ (p2, p1) hR
        (by rw [hde2 r0, hp1_at]; simp))
  -- Split into the 3 exact CCW topologies on `m2 ∈ [2, kw1 - 1]`.
  by_cases hm2_2 : m2 = 2
  · -- **Case B (`m2 = 2`, `p2 ~ x`)**
    have hp2_x : (nbr2 (rotPow kw2 1 r0)).val = x := by
      rw [hF2_r0.2]; dsimp [i_prev]; rw [hm2_2, show (2 - 1 : ℕ) = 1 by decide]; exact hs0_yx.2
    have hnb2_allB (b : ℕ) (hb2 : 2 ≤ b) (hbL : b ≤ kw2 - 1) : (nbr2 (rotPow kw2 b r0)).val ∈ BoundarySites D :=
      hnb2_B b (by omega) hbL
        (fun h => by have := rotPow_inj_lt (s := r0) (a := b) (b := 1) (by omega) (by omega) (hnbr2_inj (Subtype.ext (h.trans hp2_x.symm))); omega)
        (fun h => by have := hp2_y_imp (h ▸ (nbr2 _).property); omega)
    let t1 := kw2 - 3
    let t2 := kw1 - 4
    let t := t1 + t2
    have ht_pos : 1 ≤ t := by omega
    have hseq_memB (r : ℕ) (hr : r ≤ t) :
        (if r ≤ t1 then (nbr2 (rotPow kw2 (2 + r) r0)).val else (nbr1 (rotPow kw1 (3 + (r - t1)) s0)).val) ∈ BoundarySites D := by
      split_ifs with h
      · exact hnb2_allB (2 + r) (by omega) (by omega)
      · exact hnb1_B (3 + (r - t1)) (by omega) (by omega) (by omega)
    let bs : Fin (t + 1) → Fin D.B := fun r =>
      ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose
    have hbs_eq (r : Fin (t + 1)) : D.boundary.owner (bs r) =
        if r.val ≤ t1 then (nbr2 (rotPow kw2 (2 + r.val) r0)).val else (nbr1 (rotPow kw1 (3 + (r.val - t1)) s0)).val :=
      ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose_spec
    have hbs_inj : Function.Injective bs := by
      intro a b hab
      have heq := congrArg D.boundary.owner hab; rw [hbs_eq, hbs_eq] at heq
      by_cases ha : a.val ≤ t1 <;> by_cases hb : b.val ≤ t1
      · simp only [ha, hb, ↓reduceIte] at heq
        have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hnbr2_inj (Subtype.ext heq)); exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceIte] at heq
        have hsh := hshared _ (heq.symm ▸ (nbr1 _).property) (nbr2 _).property
        rcases hsh with h | h
        · dsimp [i_prev] at h; rw [hm2_2, show (2 - 1 : ℕ) = 1 by decide] at h; exact (hnot_B_xy.1 (hs0_yx.2 ▸ h ▸ (hnb2_allB (2 + a.val) (by omega) (by omega)))).elim
        · have h1 := rotPow_inj_lt (s := s0) (a := 3 + (b.val - t1)) (b := m2 + 1) (by omega) (by omega)
            (hnbr1_inj (Subtype.ext (heq.symm.trans (h.trans (congrArg (fun z => (nbr1 z).val) (rotPow_succ kw1 m2 s0).symm)))))
          omega
      · simp only [ha, hb, ↓reduceIte] at heq
        have hsh := hshared _ (nbr1 _).property (heq.symm ▸ (nbr2 _).property)
        rcases hsh with h | h
        · dsimp [i_prev] at h; rw [hm2_2, show (2 - 1 : ℕ) = 1 by decide] at h; exact (hnot_B_xy.1 (hs0_yx.2 ▸ h.symm ▸ (hnb1_B (3 + (a.val - t1)) (by omega) (by omega) (by omega)))).elim
        · have h1 := rotPow_inj_lt (s := s0) (a := 3 + (a.val - t1)) (b := m2 + 1) (by omega) (by omega)
            (hnbr1_inj (Subtype.ext (h.trans (congrArg (fun z => (nbr1 z).val) (rotPow_succ kw1 m2 s0).symm))))
          omega
      · simp only [ha, hb, ↓reduceIte] at heq
        have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); exact Fin.ext (by omega)
    have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val (hbs_inj h); dsimp at this; omega
    let fs : Fin t → D.Face := fun i =>
      if h : i.val < t1 then (F2 (rotPow kw2 (2 + i.val) r0)).val else (F1 (rotPow kw1 (3 + (i.val - t1)) s0)).val
    let ap : Fin t → Fin D.m := fun i => if i.val < t1 then p2 else p1
    have hap_in (i : Fin t) : ap i = p1 ∨ ap i = p2 := by dsimp [ap]; split_ifs <;> simp
    have hbb_eq : (nbr2 (rotPow kw2 (2 + t1) r0)).val = (nbr1 (rotPow kw1 3 s0)).val := by
      have hL := hF2_rL.2; dsimp [i_m2] at hL
      rw [show 2 + t1 = kw2 - 1 by omega, hL, hm2_2, ← rotPow_succ]
    have hfs_val (i : Fin t) : (fs i).val = {ap i, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
      dsimp only [fs, ap]; split_ifs with hi
      · rw [hv2, hbs_eq, hbs_eq]; dsimp only
        simp only [hi.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, ← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega]
      · rw [hv1, hbs_eq, hbs_eq]; dsimp only
        simp only [show ¬ i.val + 1 ≤ t1 by omega, ↓reduceIte, ← rotPow_succ]
        by_cases h0 : i.val = t1
        · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hbb_eq, show 3 + (t1 + 1 - t1) = 3 + 1 by omega]
        · simp only [show ¬ i.val ≤ t1 by omega, ↓reduceIte, show 3 + (i.val + 1 - t1) = 3 + (i.val - t1) + 1 by omega]
    have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
      dsimp only [fs]; split_ifs with hi
      · rw [hbs_eq, hbs_eq]; dsimp only
        simp only [hi.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte]
        have hd := hdir_f2 (rotPow kw2 (2 + i.val) r0)
        rw [← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega] at hd; exact hd
      · rw [hbs_eq, hbs_eq]; dsimp only
        simp only [show ¬ i.val + 1 ≤ t1 by omega, ↓reduceIte]
        by_cases h0 : i.val = t1
        · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hbb_eq, show 3 + (t1 + 1 - t1) = 3 + 1 by omega]
          have hd := hdir_f1 (rotPow kw1 3 s0); rw [← rotPow_succ] at hd; exact hd
        · simp only [show ¬ i.val ≤ t1 by omega, ↓reduceIte, show 3 + (i.val + 1 - t1) = 3 + (i.val - t1) + 1 by omega]
          have hd := hdir_f1 (rotPow kw1 (3 + (i.val - t1)) s0); rw [← rotPow_succ] at hd; exact hd
    have hfs_inj : Function.Injective fs := by
      intro a b hab; dsimp only [fs] at hab
      by_cases ha : a.val < t1 <;> by_cases hb : b.val < t1
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hF2_inj hab); exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceDIte] at hab
        rcases hF1_eq_F2_imp hab.symm with h | h
        · have := rotPow_inj_lt (s := r0) (a := 2 + a.val) (b := 0) (by omega) (by omega) h; omega
        · have := rotPow_inj_lt (s := r0) (a := 2 + a.val) (b := kw2 - 1) (by omega) (by omega) h; omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        rcases hF1_eq_F2_imp hab with h | h
        · have := rotPow_inj_lt (s := r0) (a := 2 + b.val) (b := 0) (by omega) (by omega) h; omega
        · have := rotPow_inj_lt (s := r0) (a := 2 + b.val) (b := kw2 - 1) (by omega) (by omega) h; omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); exact Fin.ext (by omega)
    let e0 := (F1 s0).val
    let e1 := (F1 (rotPow kw1 1 s0)).val
    let e2 := (F2 (rotPow kw2 1 r0)).val
    let e3 := (F1 (rotPow kw1 2 s0)).val
    let e4 := (F1 (rotPow kw1 (kw1 - 1) s0)).val
    let extras : Finset D.Face := {e0, e1, e2, e3, e4}
    have hf1_ne (a b : ℕ) (ha : a < kw1) (hb : b < kw1) (hab : a ≠ b) : (F1 (rotPow kw1 a s0)).val ≠ (F1 (rotPow kw1 b s0)).val :=
      fun h => hab (rotPow_inj_lt ha hb (hF1_inj h))
    have he2_ne (a : ℕ) (ha : a < kw1) : e2 ≠ (F1 (rotPow kw1 a s0)).val := fun h => by
      rcases hF1_eq_F2_imp h.symm with h' | h'
      · have := rotPow_inj_lt (s := r0) (a := 1) (b := 0) (by omega) (by omega) h'; omega
      · have := rotPow_inj_lt (s := r0) (a := 1) (b := kw2 - 1) (by omega) (by omega) h'; omega
    have hex_card : extras.card = 5 := by
      dsimp [extras]
      rw [Finset.card_insert_of_notMem (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), (he2_ne 0 (by omega)).symm, hf1_ne 0 2 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega)]),
          Finset.card_insert_of_notMem (by simp [e1, e2, e3, e4, (he2_ne 1 (by omega)).symm, hf1_ne 1 2 (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega)]),
          Finset.card_insert_of_notMem (by simp [e2, e3, e4, he2_ne 2 (by omega), he2_ne (kw1 - 1) (by omega)]),
          Finset.card_insert_of_notMem (by simp [e3, e4, hf1_ne 2 (kw1 - 1) (by omega) (by omega) (by omega)]),
          Finset.card_singleton]
    have hex_disj : Disjoint extras (Finset.univ.image fs) := Finset.disjoint_left.mpr fun f hfe hff => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hff
      simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hfe
      dsimp [fs] at hfe; split_ifs at hfe with hi
      · rcases hfe with h | h | h | h | h
        · rcases hF1_eq_F2_imp h.symm with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := kw2 - 1) (by omega) (by omega) h'; omega
        · rcases hF1_eq_F2_imp h.symm with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := kw2 - 1) (by omega) (by omega) h'; omega
        · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := 1) (by omega) (by omega) (hF2_inj h); omega
        · rcases hF1_eq_F2_imp h.symm with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := kw2 - 1) (by omega) (by omega) h'; omega
        · rcases hF1_eq_F2_imp h.symm with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 2 + i.val) (b := kw2 - 1) (by omega) (by omega) h'; omega
      · rcases hfe with h | h | h | h | h
        · have := rotPow_inj_lt (s := s0) (a := 3 + (i.val - t1)) (b := 0) (by omega) (by omega) (hF1_inj h); omega
        · have := rotPow_inj_lt (s := s0) (a := 3 + (i.val - t1)) (b := 1) (by omega) (by omega) (hF1_inj h); omega
        · exact he2_ne _ (by omega) h.symm
        · have := rotPow_inj_lt (s := s0) (a := 3 + (i.val - t1)) (b := 2) (by omega) (by omega) (hF1_inj h); omega
        · have := rotPow_inj_lt (s := s0) (a := 3 + (i.val - t1)) (b := kw1 - 1) (by omega) (by omega) (hF1_inj h); omega
    have hex_own : ∀ f ∈ extras, p1 ∈ f.val ∨ p2 ∈ f.val := fun f hf => by
      simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [hv1]; simp)
      · exact Or.inl (by rw [hv1]; simp)
      · exact Or.inr (by rw [hv2]; simp)
      · exact Or.inl (by rw [hv1]; simp)
      · exact Or.inl (by rw [hv1]; simp)
    have hex_b1 : ∀ f ∈ extras, (f.val ∩ BoundarySites D).card ≤ 1 := fun f hf => by
      simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, hs0_yx.1]; simp) hp_ne_xy.2.1 hnot_B_p.1 hnot_B_xy.2
      · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show finRotate kw1 (rotPow kw1 1 s0) = _ from rfl, show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2]; simp) hp_ne_xy.1 hnot_B_p.1 hnot_B_xy.1
      · exact hcard_b1_of_2int (by rw [hv2]; simp) (by rw [hv2, hp2_x]; simp) hp_ne_xy.2.2.1 hnot_B_p.2 hnot_B_xy.1
      · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show (nbr1 (rotPow kw1 2 s0)).val = p2 by rw [← hm2_2]; exact hp2_at]; simp) h12.1 hnot_B_p.1 hnot_B_p.2
      · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1]; simp) hp_ne_xy.2.1 hnot_B_p.1 hnot_B_xy.2
    have hfan_sum : (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
        cross (scaledCenter D p2) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
        cross (scaledCenter D (nbr2 (rotPow kw2 (2 + t1) r0)).val) (scaledCenter D p2) / 2 +
        cross (scaledCenter D p1) (scaledCenter D (nbr1 (rotPow kw1 3 s0)).val) / 2 +
        cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D p1) / 2 +
        ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
      rw [Finset.sum_image (fun a _ b _ h => hfs_inj h)]
      have hsp1 := star_arc_area_sum D hp2_nb nbr2 F2 hcyc2 hnbr2_inj (by omega) (rotPow kw2 2 r0) t1
      have hsp2 := star_arc_area_sum D hp1_nb nbr1 F1 hcyc1 hnbr1_inj (by omega) (rotPow kw1 3 s0) t2
      have hs_eq1 : (∑ i : Fin t1, scaledFaceArea D (F2 (rotPow kw2 i.val (rotPow kw2 2 r0))).val) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t1), scaledFaceArea D (fs i) :=
        Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp only [fs, i.isLt, ↓reduceDIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega])
      have hs_eq2 : (∑ i : Fin t2, scaledFaceArea D (F1 (rotPow kw1 i.val (rotPow kw1 3 s0))).val) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < t1), scaledFaceArea D (fs i) :=
        Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
          (fun i _ => by simp only [fs, show ¬ (t1 + i.val < t1) by omega, ↓reduceDIte, rotPow_add_eq, show t1 + i.val - t1 = i.val by omega, show i.val + 3 = 3 + i.val by omega])
      have hc_eq1 : (∑ i : Fin t1, cross (scaledCenter D (nbr2 (rotPow kw2 i.val (rotPow kw2 2 r0))).val)
            (scaledCenter D (nbr2 (rotPow kw2 (i.val + 1) (rotPow kw2 2 r0))).val) / 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t1),
            cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
              (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
        Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rw [hbs_eq, hbs_eq]; simp only [i.isLt.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega, show i.val + 1 + 2 = 2 + (i.val + 1) by omega])
      have hc_eq2 : (∑ i : Fin t2, cross (scaledCenter D (nbr1 (rotPow kw1 i.val (rotPow kw1 3 s0))).val)
            (scaledCenter D (nbr1 (rotPow kw1 (i.val + 1) (rotPow kw1 3 s0))).val) / 2) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < t1),
            cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
              (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
        Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
          (fun i _ => by
            rw [hbs_eq, hbs_eq]; dsimp only
            simp only [show ¬ (t1 + i.val + 1 ≤ t1) by omega, ↓reduceIte, rotPow_add_eq, show t1 + i.val + 1 - t1 = i.val + 1 by omega, show i.val + 1 + 3 = 3 + (i.val + 1) by omega]
            by_cases h0 : i.val = 0
            · simp only [h0, add_zero, le_refl, ↓reduceIte, zero_add, hbb_eq]
            · simp only [show ¬ (t1 + i.val ≤ t1) by omega, ↓reduceIte, show t1 + i.val - t1 = i.val by omega, show i.val + 3 = 3 + i.val by omega])
      have hb0 : (nbr2 (rotPow kw2 2 r0)).val = D.boundary.owner (bs ⟨0, by omega⟩) := by rw [hbs_eq]; simp
      have hbt : (nbr1 (rotPow kw1 t2 (rotPow kw1 3 s0))).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
        rw [hbs_eq, rotPow_add_eq]; dsimp only; by_cases ht2 : t2 = 0
        · simp only [show t = t1 by omega, le_refl, ↓reduceIte, ht2, zero_add, hbb_eq]
        · simp only [show ¬ (t ≤ t1) by omega, ↓reduceIte, show t - t1 = t2 by omega, show t2 + 3 = 3 + t2 by omega]
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < t1)
        (fun i => scaledFaceArea D (fs i))).symm
      have hpartC := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < t1)
        (fun i => cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2)).symm
      rw [hpart, ← hs_eq1, ← hs_eq2, hsp1, hsp2, hpartC, ← hc_eq1, ← hc_eq2, hb0, hbt, rotPow_add_eq, show t1 + 2 = 2 + t1 by omega]
      ring
    have hex_sum : (∑ f ∈ extras, scaledFaceArea D f) + (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
        (∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
          (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) +
        (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
         cross (scaledCenter D y) (scaledCenter D x) / 2 +
         cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2) := by
      have he_eq : ∑ f ∈ extras, scaledFaceArea D f =
          scaledFaceArea D e0 + scaledFaceArea D e1 + scaledFaceArea D e2 + scaledFaceArea D e3 + scaledFaceArea D e4 := by
        dsimp [extras]
        rw [Finset.sum_insert (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), (he2_ne 0 (by omega)).symm, hf1_ne 0 2 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.sum_insert (by simp [e1, e2, e3, e4, (he2_ne 1 (by omega)).symm, hf1_ne 1 2 (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.sum_insert (by simp [e2, e3, e4, he2_ne 2 (by omega), he2_ne (kw1 - 1) (by omega)]),
            Finset.sum_insert (by simp [e3, e4, hf1_ne 2 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.sum_singleton]; ring
      rw [he_eq, hfan_sum]
      have ha0 := hfa1 s0; rw [hs0_yx.1, hs0_yx.2] at ha0
      have ha1 := hfa1 (rotPow kw1 1 s0)
      rw [show finRotate kw1 (rotPow kw1 1 s0) = rotPow kw1 2 s0 from (rotPow_succ kw1 1 s0).symm,
          show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2,
          show (nbr1 (rotPow kw1 2 s0)).val = p2 by rw [← hm2_2]; exact hp2_at] at ha1
      have ha2 := hfa2 (rotPow kw2 1 r0)
      rw [show finRotate kw2 (rotPow kw2 1 r0) = rotPow kw2 2 r0 from (rotPow_succ kw2 1 r0).symm,
          hp2_x, show (nbr2 (rotPow kw2 2 r0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp] at ha2
      have ha3 := hfa1 (rotPow kw1 2 s0)
      rw [show finRotate kw1 (rotPow kw1 2 s0) = rotPow kw1 3 s0 from (rotPow_succ kw1 2 s0).symm,
          show (nbr1 (rotPow kw1 2 s0)).val = p2 by rw [← hm2_2]; exact hp2_at, ← hbb_eq] at ha3
      have hbt_last : (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
        rw [hbs_eq]; dsimp only; by_cases ht2 : t2 = 0
        · simp only [show t = t1 by omega, le_refl, ↓reduceIte, hbb_eq]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        · simp only [show ¬ (t ≤ t1) by omega, ↓reduceIte]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      have ha4 := hfa1 (rotPow kw1 (kw1 - 1) s0)
      rw [show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self],
          hs0_yx.1, hbt_last] at ha4
      change scaledFaceArea D e0 = _ at ha0; change scaledFaceArea D e1 = _ at ha1
      change scaledFaceArea D e2 = _ at ha2; change scaledFaceArea D e3 = _ at ha3
      change scaledFaceArea D e4 = _ at ha4
      rw [ha0, ha1, ha2, ha3, ha4, hbb_eq]; dsimp [cross]; ring
    have hp1_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p1 (D.boundary.owner (bs ⟨t, by omega⟩)) by
      rw [hbs_eq]; dsimp only; split_ifs with h
      · rw [show t = t1 by omega, hbb_eq]; exact (nbr1 _).property
      · exact (nbr1 _).property)).1
    have hp2_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p2 (D.boundary.owner (bs ⟨0, by omega⟩)) by
      rw [hbs_eq]; simp; exact (nbr2 _).property)).1
    have hp_bd (r : Fin (t + 1)) : VoronoiAdjacent D.center p1 (D.boundary.owner (bs r)) ∨ VoronoiAdjacent D.center p2 (D.boundary.owner (bs r)) := by
      rw [hbs_eq]; split_ifs <;> [exact Or.inr (nbr2 _).property; exact Or.inl (nbr1 _).property]
    have hws_adj : VoronoiAdjacent D.center (D.boundary.owner (bs ⟨0, by omega⟩)) x ∧
        VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center y (D.boundary.owner (bs ⟨t, by omega⟩)) := by
      have hbt_last : (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
        rw [hbs_eq]; dsimp only; by_cases ht2 : t2 = 0
        · simp only [show t = t1 by omega, le_refl, ↓reduceIte, hbb_eq]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        · simp only [show ¬ (t ≤ t1) by omega, ↓reduceIte]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      refine ⟨DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e2 (fun h => hnot_B_xy.1 (h ▸ D.boundary.owner_boundary _))
          (by rw [hv2, show finRotate kw2 (rotPow kw2 1 r0) = rotPow kw2 2 r0 from (rotPow_succ kw2 1 r0).symm, show (nbr2 (rotPow kw2 2 r0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp]; simp)
          (by rw [hv2, hp2_x]; simp),
        CR.core_adj_next j,
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e4 (fun h => hnot_B_xy.2 (h.symm ▸ D.boundary.owner_boundary _))
          (by rw [hv1, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1]; simp)
          (by rw [hv1, hbt_last]; simp)⟩
    have hp_ap_arc : ∀ q : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p1 ∨
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p2) →
        q ∈ Finset.univ.image (fun i : Fin t => bs ⟨i.val, by omega⟩) := by
      intro q hq; rcases hq with hq1 | hq2
      · obtain ⟨a, ha_lt, _, hna, _, hBa, hBa1⟩ := hap1_idx q hq1
        have ha_ge3 : 3 ≤ a := by
          by_contra hlt; rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
          · exact hnot_B_xy.2 (by simpa [rotPow_zero, hs0_yx.1] using hBa)
          · exact hnot_B_xy.1 (by simp only [rotPow_succ, rotPow_zero, hs0_yx.2] at hBa; exact hBa)
          · exact hnot_B_p.2 (by rw [← hm2_2] at hBa; simpa [hp2_at] using hBa)
        have ha_le : a ≤ kw1 - 2 := by
          by_contra hgt; have hae : a = kw1 - 1 := by omega
          rw [hae, show kw1 - 1 + 1 = kw1 by omega, rotPow_self, hs0_yx.1] at hBa1
          exact hnot_B_xy.2 hBa1
        refine Finset.mem_image.mpr ⟨⟨t1 + (a - 3), by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
        rw [hbs_eq]; dsimp only; by_cases h0 : a = 3
        · simp only [h0, Nat.sub_self, add_zero, le_refl, ↓reduceIte, ← hna, hbb_eq]
        · simp only [show ¬ (t1 + (a - 3) ≤ t1) by omega, ↓reduceIte, ← hna]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      · obtain ⟨b, hb_lt, _, hnb, _, hBb, hBb1⟩ := hap2_idx q hq2
        have hb_ge2 : 2 ≤ b := by
          by_contra hlt; rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · exact hnot_B_p.1 (by simpa [rotPow_zero, hp1_at] using hBb)
          · exact hnot_B_xy.1 (by simpa [hp2_x] using hBb)
        have hb_le : b ≤ kw2 - 2 := by
          by_contra hgt; have hbe : b = kw2 - 1 := by omega
          rw [hbe, show kw2 - 1 + 1 = kw2 by omega, rotPow_self, hp1_at] at hBb1
          exact hnot_B_p.1 hBb1
        refine Finset.mem_image.mpr ⟨⟨b - 2, by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
        rw [hbs_eq]; dsimp only; simp only [show b - 2 ≤ t1 by omega, ↓reduceIte, ← hnb]
        exact congrArg (fun k => (nbr2 (rotPow kw2 k r0)).val) (by omega)
    exact dp_star_cap_from_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2 hq_excl he1_le3
      hreg hm4_or_e2_0 hm4_or_e1_le2 hp1 hp2 h12 hp1_lo hp2_lo ht_pos hap_in hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
      hp_bd extras hex_card hex_disj hex_own hex_b1 hp_ap_arc hex_sum hws_adj
  · by_cases hm2_L : m2 = kw1 - 1
    · -- **Case C (`m2 = kw1 - 1`, `p2 ~ y`)**
      have hp2_y : (nbr2 (rotPow kw2 (kw2 - 1) r0)).val = y := by
        rw [hF2_rL.2]; dsimp [i_m2]; rw [hm2_L, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1]
      have hnb2_allB (b : ℕ) (hb1 : 1 ≤ b) (hbL : b ≤ kw2 - 2) : (nbr2 (rotPow kw2 b r0)).val ∈ BoundarySites D :=
        hnb2_B b hb1 (by omega)
          (fun h => by have := hp2_x_imp (h ▸ (nbr2 _).property); omega)
          (fun h => by have := rotPow_inj_lt (s := r0) (a := b) (b := kw2 - 1) (by omega) (by omega) (hnbr2_inj (Subtype.ext (h.trans hp2_y.symm))); omega)
      let t1 := kw1 - 4
      let t2 := kw2 - 3
      let t := t1 + t2
      have ht_pos : 1 ≤ t := by omega
      have hseq_memB (r : ℕ) (hr : r ≤ t) :
          (if r ≤ t1 then (nbr1 (rotPow kw1 (2 + r) s0)).val else (nbr2 (rotPow kw2 (1 + (r - t1)) r0)).val) ∈ BoundarySites D := by
        split_ifs with h
        · exact hnb1_B (2 + r) (by omega) (by omega) (by omega)
        · exact hnb2_allB (1 + (r - t1)) (by omega) (by omega)
      let bs : Fin (t + 1) → Fin D.B := fun r =>
        ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose
      have hbs_eq (r : Fin (t + 1)) : D.boundary.owner (bs r) =
          if r.val ≤ t1 then (nbr1 (rotPow kw1 (2 + r.val) s0)).val else (nbr2 (rotPow kw2 (1 + (r.val - t1)) r0)).val :=
        ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose_spec
      have hbs_inj : Function.Injective bs := by
        intro a b hab
        have heq := congrArg D.boundary.owner hab; rw [hbs_eq, hbs_eq] at heq
        by_cases ha : a.val ≤ t1 <;> by_cases hb : b.val ≤ t1
        · simp only [ha, hb, ↓reduceIte] at heq
          have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceIte] at heq
          have hsh := hshared _ (nbr1 _).property (heq ▸ (nbr2 _).property)
          rcases hsh with h | h
          · have h2 := rotPow_inj_lt (s := r0) (a := 1 + (b.val - t1)) (b := 1) (by omega) (by omega)
              (hnbr2_inj (Subtype.ext (heq.symm.trans (h.trans hF2_r0.2.symm))))
            omega
          · exfalso; dsimp [i_m2] at h; rw [hm2_L, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1] at h
            exact hnot_B_xy.2 (h ▸ hnb1_B (2 + a.val) (by omega) (by omega) (by omega))
        · simp only [ha, hb, ↓reduceIte] at heq
          have hsh := hshared _ (heq.symm ▸ (nbr1 _).property) (nbr2 _).property
          rcases hsh with h | h
          · have h2 := rotPow_inj_lt (s := r0) (a := 1 + (a.val - t1)) (b := 1) (by omega) (by omega)
              (hnbr2_inj (Subtype.ext (h.trans hF2_r0.2.symm)))
            omega
          · exfalso; dsimp [i_m2] at h; rw [hm2_L, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1] at h
            exact hnot_B_xy.2 (h ▸ hnb2_allB (1 + (a.val - t1)) (by omega) (by omega))
        · simp only [ha, hb, ↓reduceIte] at heq
          have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hnbr2_inj (Subtype.ext heq)); exact Fin.ext (by omega)
      have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hbs_inj h); dsimp at this; omega
      have hba_eq : (nbr1 (rotPow kw1 (2 + t1) s0)).val = (nbr2 (rotPow kw2 1 r0)).val := by
        rw [hF2_r0.2]; dsimp [i_prev]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      let fs : Fin t → D.Face := fun i =>
        if i.val < t1 then (F1 (rotPow kw1 (2 + i.val) s0)).val else (F2 (rotPow kw2 (1 + (i.val - t1)) r0)).val
      let ap : Fin t → Fin D.m := fun i => if i.val < t1 then p1 else p2
      have hap_in (i : Fin t) : ap i = p1 ∨ ap i = p2 := by dsimp [ap]; split_ifs <;> simp
      have hfs_val (i : Fin t) : (fs i).val = {ap i, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
        dsimp only [fs, ap]; split_ifs with hi
        · rw [hv1, hbs_eq, hbs_eq]; dsimp only
          simp only [hi.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, ← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega]
        · rw [hv2, hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, ↓reduceIte, ← rotPow_succ]
          by_cases h0 : i.val = t1
          · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hba_eq, show 1 + (t1 + 1 - t1) = 1 + 1 by omega]
          · simp only [show ¬ i.val ≤ t1 by omega, ↓reduceIte, show 1 + (i.val + 1 - t1) = 1 + (i.val - t1) + 1 by omega]
      have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
        dsimp only [fs]; split_ifs with hi
        · rw [hbs_eq, hbs_eq]; dsimp only
          simp only [hi.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte]
          have hd := hdir_f1 (rotPow kw1 (2 + i.val) s0); rw [← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega] at hd; exact hd
        · rw [hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, ↓reduceIte]
          by_cases h0 : i.val = t1
          · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hba_eq, show 1 + (t1 + 1 - t1) = 1 + 1 by omega]
            have hd := hdir_f2 (rotPow kw2 1 r0); rw [← rotPow_succ] at hd; exact hd
          · simp only [show ¬ i.val ≤ t1 by omega, ↓reduceIte, show 1 + (i.val + 1 - t1) = 1 + (i.val - t1) + 1 by omega]
            have hd := hdir_f2 (rotPow kw2 (1 + (i.val - t1)) r0); rw [← rotPow_succ] at hd; exact hd
      have hfs_inj : Function.Injective fs := by
        intro a b hab; dsimp only [fs] at hab
        by_cases ha : a.val < t1 <;> by_cases hb : b.val < t1
        · simp only [ha, hb, ↓reduceIte] at hab
          have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceIte] at hab
          rcases hF1_eq_F2_imp hab with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 1 + (b.val - t1)) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 1 + (b.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
        · simp only [ha, hb, ↓reduceIte] at hab
          rcases hF1_eq_F2_imp hab.symm with h' | h'
          · have := rotPow_inj_lt (s := r0) (a := 1 + (a.val - t1)) (b := 0) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 1 + (a.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
        · simp only [ha, hb, ↓reduceIte] at hab
          have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hF2_inj hab); exact Fin.ext (by omega)
      let e0 := (F1 s0).val
      let e1 := (F1 (rotPow kw1 1 s0)).val
      let e2 := (F1 (rotPow kw1 (kw1 - 2) s0)).val
      let e3 := (F1 (rotPow kw1 (kw1 - 1) s0)).val
      let e4 := (F2 (rotPow kw2 (kw2 - 2) r0)).val
      let extras : Finset D.Face := {e0, e1, e2, e3, e4}
      have hf1_ne (a b : ℕ) (ha : a < kw1) (hb : b < kw1) (hab : a ≠ b) : (F1 (rotPow kw1 a s0)).val ≠ (F1 (rotPow kw1 b s0)).val :=
        fun h => hab (rotPow_inj_lt ha hb (hF1_inj h))
      have he4_ne (a : ℕ) (ha : a < kw1) : e4 ≠ (F1 (rotPow kw1 a s0)).val := fun h => by
        rcases hF1_eq_F2_imp h.symm with h' | h'
        · have := rotPow_inj_lt (s := r0) (a := kw2 - 2) (b := 0) (by omega) (by omega) h'; omega
        · have := rotPow_inj_lt (s := r0) (a := kw2 - 2) (b := kw2 - 1) (by omega) (by omega) h'; omega
      have hex_card : extras.card = 5 := by
        dsimp [extras]
        rw [Finset.card_insert_of_notMem (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 2) (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne 0 (by omega)).symm]),
            Finset.card_insert_of_notMem (by simp [e1, e2, e3, e4, hf1_ne 1 (kw1 - 2) (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne 1 (by omega)).symm]),
            Finset.card_insert_of_notMem (by simp [e2, e3, e4, hf1_ne (kw1 - 2) (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne (kw1 - 2) (by omega)).symm]),
            Finset.card_insert_of_notMem (by simp [e3, e4, (he4_ne (kw1 - 1) (by omega)).symm]),
            Finset.card_singleton]
      have hex_disj : Disjoint extras (Finset.univ.image fs) := Finset.disjoint_left.mpr fun f hfe hff => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hff
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hfe
        dsimp [fs] at hfe; split_ifs at hfe with hi
        · rcases hfe with h | h | h | h | h
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := 0) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := 1) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := kw1 - 2) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := kw1 - 1) (by omega) (by omega) (hF1_inj h); omega
          · exact he4_ne _ (by omega) h.symm
        · rcases hfe with h | h | h | h | h
          · rcases hF1_eq_F2_imp h.symm with h' | h'
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := 0) (by omega) (by omega) h'; omega
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
          · rcases hF1_eq_F2_imp h.symm with h' | h'
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := 0) (by omega) (by omega) h'; omega
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
          · rcases hF1_eq_F2_imp h.symm with h' | h'
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := 0) (by omega) (by omega) h'; omega
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
          · rcases hF1_eq_F2_imp h.symm with h' | h'
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := 0) (by omega) (by omega) h'; omega
            · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := kw2 - 1) (by omega) (by omega) h'; omega
          · have := rotPow_inj_lt (s := r0) (a := 1 + (i.val - t1)) (b := kw2 - 2) (by omega) (by omega) (hF2_inj h); omega
      have hex_own : ∀ f ∈ extras, p1 ∈ f.val ∨ p2 ∈ f.val := fun f hf => by
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by rw [hv1]; simp)
        · exact Or.inl (by rw [hv1]; simp)
        · exact Or.inl (by rw [hv1]; simp)
        · exact Or.inl (by rw [hv1]; simp)
        · exact Or.inr (by rw [hv2]; simp)
      have hex_b1 : ∀ f ∈ extras, (f.val ∩ BoundarySites D).card ≤ 1 := fun f hf => by
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, hs0_yx.1]; simp) hp_ne_xy.2.1 hnot_B_p.1 hnot_B_xy.2
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2]; simp) hp_ne_xy.1 hnot_B_p.1 hnot_B_xy.1
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show finRotate kw1 (rotPow kw1 (kw1 - 2) s0) = rotPow kw1 (kw1 - 1) s0 by rw [← rotPow_succ, show kw1 - 2 + 1 = kw1 - 1 by omega], show (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = p2 by rw [← hm2_L]; exact hp2_at]; simp) h12.1 hnot_B_p.1 hnot_B_p.2
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = p2 by rw [← hm2_L]; exact hp2_at]; simp) h12.1 hnot_B_p.1 hnot_B_p.2
        · exact hcard_b1_of_2int (by rw [hv2]; simp) (by rw [hv2, show finRotate kw2 (rotPow kw2 (kw2 - 2) r0) = rotPow kw2 (kw2 - 1) r0 by rw [← rotPow_succ, show kw2 - 2 + 1 = kw2 - 1 by omega], hp2_y]; simp) hp_ne_xy.2.2.2 hnot_B_p.2 hnot_B_xy.2
      have hfan_sum : (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
          cross (scaledCenter D p1) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
          cross (scaledCenter D (nbr1 (rotPow kw1 (2 + t1) s0)).val) (scaledCenter D p1) / 2 +
          cross (scaledCenter D p2) (scaledCenter D (nbr2 (rotPow kw2 1 r0)).val) / 2 +
          cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D p2) / 2 +
          ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
            (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hfs_inj h)]
        have hsp1 := star_arc_area_sum D hp1_nb nbr1 F1 hcyc1 hnbr1_inj (by omega) (rotPow kw1 2 s0) t1
        have hsp2 := star_arc_area_sum D hp2_nb nbr2 F2 hcyc2 hnbr2_inj (by omega) (rotPow kw2 1 r0) t2
        have hs_eq1 : (∑ i : Fin t1, scaledFaceArea D (F1 (rotPow kw1 i.val (rotPow kw1 2 s0))).val) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t1), scaledFaceArea D (fs i) :=
          Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by simp only [fs, i.isLt, ↓reduceIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega])
        have hs_eq2 : (∑ i : Fin t2, scaledFaceArea D (F2 (rotPow kw2 i.val (rotPow kw2 1 r0))).val) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < t1), scaledFaceArea D (fs i) :=
          Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by simp only [fs, show ¬ (t1 + i.val < t1) by omega, ↓reduceIte, rotPow_add_eq, show t1 + i.val - t1 = i.val by omega, show i.val + 1 = 1 + i.val by omega])
        have hc_eq1 : (∑ i : Fin t1, cross (scaledCenter D (nbr1 (rotPow kw1 i.val (rotPow kw1 2 s0))).val)
              (scaledCenter D (nbr1 (rotPow kw1 (i.val + 1) (rotPow kw1 2 s0))).val) / 2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t1),
              cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
                (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by rw [hbs_eq, hbs_eq]; simp only [i.isLt.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega, show i.val + 1 + 2 = 2 + (i.val + 1) by omega])
        have hc_eq2 : (∑ i : Fin t2, cross (scaledCenter D (nbr2 (rotPow kw2 i.val (rotPow kw2 1 r0))).val)
              (scaledCenter D (nbr2 (rotPow kw2 (i.val + 1) (rotPow kw2 1 r0))).val) / 2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < t1),
              cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
                (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by
              rw [hbs_eq, hbs_eq]; dsimp only
              simp only [show ¬ (t1 + i.val + 1 ≤ t1) by omega, ↓reduceIte, rotPow_add_eq, show t1 + i.val + 1 - t1 = i.val + 1 by omega, show i.val + 1 + 1 = 1 + (i.val + 1) by omega]
              by_cases h0 : i.val = 0
              · simp only [h0, add_zero, le_refl, ↓reduceIte, zero_add, hba_eq]
              · simp only [show ¬ (t1 + i.val ≤ t1) by omega, ↓reduceIte, show t1 + i.val - t1 = i.val by omega, show i.val + 1 = 1 + i.val by omega])
        have hb0 : (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) := by rw [hbs_eq]; simp
        have hbt : (nbr2 (rotPow kw2 t2 (rotPow kw2 1 r0))).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
          rw [hbs_eq, rotPow_add_eq]; dsimp only; by_cases ht2 : t2 = 0
          · simp only [show t = t1 by omega, le_refl, ↓reduceIte, ht2, zero_add, hba_eq]
          · simp only [show ¬ (t ≤ t1) by omega, ↓reduceIte, show t - t1 = t2 by omega, show t2 + 1 = 1 + t2 by omega]
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < t1) (fun i => scaledFaceArea D (fs i))).symm
        have hpartC := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < t1)
          (fun i => cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩))) (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2)).symm
        rw [hpart, ← hs_eq1, ← hs_eq2, hsp1, hsp2, hpartC, ← hc_eq1, ← hc_eq2, hb0, hbt, rotPow_add_eq, show t1 + 2 = 2 + t1 by omega]; ring
      have hbt_eq : (nbr2 (rotPow kw2 (kw2 - 2) r0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
        rw [hbs_eq]; dsimp only; by_cases ht2 : t2 = 0
        · omega
        · simp only [show ¬ (t ≤ t1) by omega, ↓reduceIte]
          exact congrArg (fun k => (nbr2 (rotPow kw2 k r0)).val) (by omega)
      have hex_sum : (∑ f ∈ extras, scaledFaceArea D f) + (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
          (∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
            (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) +
          (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
           cross (scaledCenter D y) (scaledCenter D x) / 2 +
           cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2) := by
        have he_eq : ∑ f ∈ extras, scaledFaceArea D f =
            scaledFaceArea D e0 + scaledFaceArea D e1 + scaledFaceArea D e2 + scaledFaceArea D e3 + scaledFaceArea D e4 := by
          dsimp [extras]
          rw [Finset.sum_insert (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 2) (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne 0 (by omega)).symm]),
              Finset.sum_insert (by simp [e1, e2, e3, e4, hf1_ne 1 (kw1 - 2) (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne 1 (by omega)).symm]),
              Finset.sum_insert (by simp [e2, e3, e4, hf1_ne (kw1 - 2) (kw1 - 1) (by omega) (by omega) (by omega), (he4_ne (kw1 - 2) (by omega)).symm]),
              Finset.sum_insert (by simp [e3, e4, (he4_ne (kw1 - 1) (by omega)).symm]),
              Finset.sum_singleton]; ring
        rw [he_eq, hfan_sum]
        have ha0 := hfa1 s0; rw [hs0_yx.1, hs0_yx.2] at ha0
        have ha1 := hfa1 (rotPow kw1 1 s0)
        rw [show finRotate kw1 (rotPow kw1 1 s0) = rotPow kw1 2 s0 from (rotPow_succ kw1 1 s0).symm,
            show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2,
            show (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp] at ha1
        have ha2 := hfa1 (rotPow kw1 (kw1 - 2) s0)
        rw [show finRotate kw1 (rotPow kw1 (kw1 - 2) s0) = rotPow kw1 (kw1 - 1) s0 by rw [← rotPow_succ, show kw1 - 2 + 1 = kw1 - 1 by omega],
            show (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = p2 by rw [← hm2_L]; exact hp2_at] at ha2
        rw [congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (show kw1 - 2 = 2 + t1 by omega)] at ha2
        have ha3 := hfa1 (rotPow kw1 (kw1 - 1) s0)
        rw [show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self],
            hs0_yx.1, show (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = p2 by rw [← hm2_L]; exact hp2_at] at ha3
        have ha4 := hfa2 (rotPow kw2 (kw2 - 2) r0)
        rw [show finRotate kw2 (rotPow kw2 (kw2 - 2) r0) = rotPow kw2 (kw2 - 1) r0 by rw [← rotPow_succ, show kw2 - 2 + 1 = kw2 - 1 by omega],
            hp2_y, hbt_eq] at ha4
        change scaledFaceArea D e0 = _ at ha0; change scaledFaceArea D e1 = _ at ha1
        change scaledFaceArea D e2 = _ at ha2; change scaledFaceArea D e3 = _ at ha3
        change scaledFaceArea D e4 = _ at ha4
        rw [ha0, ha1, ha2, ha3, ha4, hba_eq]; dsimp [cross]; ring
      have hp1_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p1 (D.boundary.owner (bs ⟨0, by omega⟩)) by
        rw [hbs_eq]; simp; exact (nbr1 _).property)).1
      have hp2_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p2 (D.boundary.owner (bs ⟨t, by omega⟩)) by
        rw [← hbt_eq]; exact (nbr2 _).property)).1
      have hp_bd (r : Fin (t + 1)) : VoronoiAdjacent D.center p1 (D.boundary.owner (bs r)) ∨ VoronoiAdjacent D.center p2 (D.boundary.owner (bs r)) := by
        rw [hbs_eq]; split_ifs <;> [exact Or.inl (nbr1 _).property; exact Or.inr (nbr2 _).property]
      have hws_adj : VoronoiAdjacent D.center (D.boundary.owner (bs ⟨0, by omega⟩)) x ∧
          VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center y (D.boundary.owner (bs ⟨t, by omega⟩)) :=
        ⟨DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e1 (fun h => hnot_B_xy.1 (h ▸ D.boundary.owner_boundary _))
            (by rw [hv1, show finRotate kw1 (rotPow kw1 1 s0) = rotPow kw1 2 s0 from (rotPow_succ kw1 1 s0).symm, show (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp]; simp)
            (by rw [hv1, show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2]; simp),
          CR.core_adj_next j,
          DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e4 (fun h => hnot_B_xy.2 (h.symm ▸ D.boundary.owner_boundary _))
            (by rw [hv2, show finRotate kw2 (rotPow kw2 (kw2 - 2) r0) = rotPow kw2 (kw2 - 1) r0 by rw [← rotPow_succ, show kw2 - 2 + 1 = kw2 - 1 by omega], hp2_y]; simp)
            (by rw [hv2, hbt_eq]; simp)⟩
      have hp_ap_arc : ∀ q : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p1 ∨
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p2) →
          q ∈ Finset.univ.image (fun i : Fin t => bs ⟨i.val, by omega⟩) := by
        intro q hq; rcases hq with hq1 | hq2
        · obtain ⟨a, ha_lt, _, hna, _, hBa, hBa1⟩ := hap1_idx q hq1
          have ha_ge2 : 2 ≤ a := by
            by_contra hlt; rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
            · exact hnot_B_xy.2 (by simpa [rotPow_zero, hs0_yx.1] using hBa)
            · exact hnot_B_xy.1 (by simp only [rotPow_succ, rotPow_zero, hs0_yx.2] at hBa; exact hBa)
          have ha_le : a ≤ kw1 - 3 := by
            by_contra hgt; rcases (show a = kw1 - 2 ∨ a = kw1 - 1 by omega) with hae | hae
            · rw [hae, show kw1 - 2 + 1 = m2 by omega, hp2_at] at hBa1; exact hnot_B_p.2 hBa1
            · rw [hae, ← hm2_L, hp2_at] at hBa; exact hnot_B_p.2 hBa
          refine Finset.mem_image.mpr ⟨⟨a - 2, by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
          rw [hbs_eq]; dsimp only; simp only [show a - 2 ≤ t1 by omega, ↓reduceIte, ← hna]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        · obtain ⟨b, hb_lt, _, hnb, _, hBb, hBb1⟩ := hap2_idx q hq2
          have hb_ge1 : 1 ≤ b := by
            by_contra h0; have : b = 0 := by omega
            subst this; exact hnot_B_p.1 (by simpa [rotPow_zero, hp1_at] using hBb)
          have hb_le : b ≤ kw2 - 3 := by
            by_contra hgt; rcases (show b = kw2 - 2 ∨ b = kw2 - 1 by omega) with hbe | hbe
            · rw [hbe, show kw2 - 2 + 1 = kw2 - 1 by omega, hp2_y] at hBb1; exact hnot_B_xy.2 hBb1
            · rw [hbe, hp2_y] at hBb; exact hnot_B_xy.2 hBb
          refine Finset.mem_image.mpr ⟨⟨t1 + (b - 1), by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
          rw [hbs_eq]; by_cases h0 : b = 1
          · simp only [h0, Nat.sub_self, add_zero, le_refl, ↓reduceIte, ← hnb, hba_eq]
          · simp only [show ¬ (t1 + (b - 1) ≤ t1) by omega, ↓reduceIte, ← hnb]; exact congrArg (fun k => (nbr2 (rotPow kw2 k r0)).val) (by omega)
      exact dp_star_cap_from_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2 hq_excl he1_le3
        hreg hm4_or_e2_0 hm4_or_e1_le2 hp1 hp2 h12 hp1_lo hp2_lo ht_pos hap_in hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
        hp_bd extras hex_card hex_disj hex_own hex_b1 hp_ap_arc hex_sum hws_adj
    · -- **Case A (`2 < m2 < kw1 - 1`, `p2 ≁ x ∧ p2 ≁ y`)**
      have hnb2_allB (b : ℕ) (hb1 : 1 ≤ b) (hbL : b ≤ kw2 - 1) : (nbr2 (rotPow kw2 b r0)).val ∈ BoundarySites D :=
        hnb2_B b hb1 hbL
          (fun h => by have := hp2_x_imp (h ▸ (nbr2 _).property); omega)
          (fun h => by have := hp2_y_imp (h ▸ (nbr2 _).property); omega)
      let t1 := m2 - 3
      let t2 := kw2 - 2
      let t3 := kw1 - 2 - m2
      let t := t1 + t2 + t3
      have ht_pos : 1 ≤ t := by omega
      have hseq_memB (r : ℕ) (hr : r ≤ t) :
          (if r ≤ t1 then (nbr1 (rotPow kw1 (2 + r) s0)).val
           else if r ≤ t1 + t2 then (nbr2 (rotPow kw2 (1 + (r - t1)) r0)).val
           else (nbr1 (rotPow kw1 (m2 + 1 + (r - t1 - t2)) s0)).val) ∈ BoundarySites D := by
        split_ifs with h1 h2
        · exact hnb1_B (2 + r) (by omega) (by omega) (by omega)
        · exact hnb2_allB (1 + (r - t1)) (by omega) (by omega)
        · exact hnb1_B (m2 + 1 + (r - t1 - t2)) (by omega) (by omega) (by omega)
      let bs : Fin (t + 1) → Fin D.B := fun r =>
        ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose
      have hbs_eq (r : Fin (t + 1)) : D.boundary.owner (bs r) =
          if r.val ≤ t1 then (nbr1 (rotPow kw1 (2 + r.val) s0)).val
          else if r.val ≤ t1 + t2 then (nbr2 (rotPow kw2 (1 + (r.val - t1)) r0)).val
          else (nbr1 (rotPow kw1 (m2 + 1 + (r.val - t1 - t2)) s0)).val :=
        ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.mem_BoundarySites_iff D _).mp (hseq_memB r.val (by omega))).choose_spec
      have hba_eq : (nbr1 (rotPow kw1 (2 + t1) s0)).val = (nbr2 (rotPow kw2 1 r0)).val := by
        rw [hF2_r0.2]; dsimp [i_prev]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      have hbb_eq : (nbr2 (rotPow kw2 (1 + t2) r0)).val = (nbr1 (rotPow kw1 (m2 + 1) s0)).val := by
        rw [show 1 + t2 = kw2 - 1 by omega, hF2_rL.2]; dsimp [i_m2]; rw [← rotPow_succ]
      have hbs_inj : Function.Injective bs := by
        intro a b hab
        have heq := congrArg D.boundary.owner hab; rw [hbs_eq, hbs_eq] at heq
        have hcross_12 (u v : ℕ) (hu : u ≤ t1) (hv1' : t1 < v) (hv2' : v ≤ t1 + t2)
            (he : (nbr1 (rotPow kw1 (2 + u) s0)).val = (nbr2 (rotPow kw2 (1 + (v - t1)) r0)).val) : False := by
          rcases hshared _ (nbr1 _).property (he ▸ (nbr2 _).property) with h | h
          · have h1 := rotPow_inj_lt (s := s0) (a := 2 + u) (b := m2 - 1) (by omega) (by omega) (hnbr1_inj (Subtype.ext h))
            have h2 := rotPow_inj_lt (s := r0) (a := 1 + (v - t1)) (b := 1) (by omega) (by omega)
              (hnbr2_inj (Subtype.ext (he.symm.trans (h.trans hF2_r0.2.symm))))
            omega
          · have h1 := rotPow_inj_lt (s := s0) (a := 2 + u) (b := m2 + 1) (by omega) (by omega)
              (hnbr1_inj (Subtype.ext (h.trans (congrArg (fun z => (nbr1 z).val) (rotPow_succ kw1 m2 s0).symm))))
            omega
        have hcross_23 (v w : ℕ) (hv1' : t1 < v) (hv2' : v ≤ t1 + t2) (hw1' : t1 + t2 < w) (hw2' : w ≤ t)
            (he : (nbr2 (rotPow kw2 (1 + (v - t1)) r0)).val = (nbr1 (rotPow kw1 (m2 + 1 + (w - t1 - t2)) s0)).val) : False := by
          rcases hshared _ (he.symm ▸ (nbr1 _).property) (nbr2 _).property with h | h
          · have h1 := rotPow_inj_lt (s := s0) (a := m2 + 1 + (w - t1 - t2)) (b := m2 - 1) (by omega) (by omega)
              (hnbr1_inj (Subtype.ext (he.symm.trans h)))
            omega
          · have h1 := rotPow_inj_lt (s := s0) (a := m2 + 1 + (w - t1 - t2)) (b := m2 + 1) (by omega) (by omega)
              (hnbr1_inj (Subtype.ext (he.symm.trans (h.trans (congrArg (fun z => (nbr1 z).val) (rotPow_succ kw1 m2 s0).symm)))))
            omega
        by_cases ha1 : a.val ≤ t1 <;> by_cases hb1 : b.val ≤ t1
        · simp only [ha1, hb1, ↓reduceIte] at heq
          have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); exact Fin.ext (by omega)
        · by_cases hb2 : b.val ≤ t1 + t2
          · simp only [ha1, hb1, hb2, ↓reduceIte] at heq; exact (hcross_12 a.val b.val ha1 (by omega) hb2 heq).elim
          · simp only [ha1, hb1, hb2, ↓reduceIte] at heq
            have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); omega
        · by_cases ha2 : a.val ≤ t1 + t2
          · simp only [ha1, ha2, hb1, ↓reduceIte] at heq; exact (hcross_12 b.val a.val hb1 (by omega) ha2 heq.symm).elim
          · simp only [ha1, ha2, hb1, ↓reduceIte] at heq
            have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); omega
        · by_cases ha2 : a.val ≤ t1 + t2 <;> by_cases hb2 : b.val ≤ t1 + t2
          · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at heq
            have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hnbr2_inj (Subtype.ext heq)); exact Fin.ext (by omega)
          · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at heq; exact (hcross_23 a.val b.val (by omega) ha2 (by omega) (by omega) heq).elim
          · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at heq; exact (hcross_23 b.val a.val (by omega) hb2 (by omega) (by omega) heq.symm).elim
          · simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at heq
            have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hnbr1_inj (Subtype.ext heq)); exact Fin.ext (by omega)
      have hbs_ne (i : Fin t) : bs ⟨i.val, by omega⟩ ≠ bs ⟨i.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hbs_inj h); dsimp at this; omega
      let fs : Fin t → D.Face := fun i =>
        if i.val < t1 then (F1 (rotPow kw1 (2 + i.val) s0)).val
        else if i.val < t1 + t2 then (F2 (rotPow kw2 (1 + (i.val - t1)) r0)).val
        else (F1 (rotPow kw1 (m2 + 1 + (i.val - t1 - t2)) s0)).val
      let ap : Fin t → Fin D.m := fun i =>
        if i.val < t1 then p1 else if i.val < t1 + t2 then p2 else p1
      have hap_in (i : Fin t) : ap i = p1 ∨ ap i = p2 := by dsimp [ap]; split_ifs <;> simp
      have hfs_val (i : Fin t) : (fs i).val = {ap i, D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)} := by
        dsimp only [fs, ap]; split_ifs with hi1 hi2
        · rw [hv1, hbs_eq, hbs_eq]; dsimp only
          simp only [hi1.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, ← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega]
        · rw [hv2, hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, show i.val + 1 ≤ t1 + t2 by omega, ↓reduceIte, ← rotPow_succ]
          by_cases h0 : i.val = t1
          · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hba_eq, show 1 + (t1 + 1 - t1) = 1 + 1 by omega]
          · simp only [show ¬ i.val ≤ t1 by omega, hi2.le, ↓reduceIte, show 1 + (i.val + 1 - t1) = 1 + (i.val - t1) + 1 by omega]
        · rw [hv1, hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, show ¬ i.val + 1 ≤ t1 + t2 by omega, ↓reduceIte, ← rotPow_succ]
          by_cases h0 : i.val = t1 + t2
          · simp only [h0, show ¬ (t1 + t2 ≤ t1) by omega, le_refl, ↓reduceIte, Nat.sub_self, add_zero, show t1 + t2 - t1 = t2 by omega, hbb_eq, show m2 + 1 + (t1 + t2 + 1 - t1 - t2) = m2 + 1 + 1 by omega]
          · simp only [show ¬ i.val ≤ t1 by omega, show ¬ i.val ≤ t1 + t2 by omega, ↓reduceIte, show m2 + 1 + (i.val + 1 - t1 - t2) = m2 + 1 + (i.val - t1 - t2) + 1 by omega]
      have hfs_dir (i : Fin t) : (D.boundary.owner (bs ⟨i.val, by omega⟩), D.boundary.owner (bs ⟨i.val + 1, by omega⟩)) ∈
          DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (fs i)) := by
        dsimp only [fs]; split_ifs with hi1 hi2
        · rw [hbs_eq, hbs_eq]; dsimp only
          simp only [hi1.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte]
          have hd := hdir_f1 (rotPow kw1 (2 + i.val) s0); rw [← rotPow_succ, show 2 + i.val + 1 = 2 + (i.val + 1) by omega] at hd; exact hd
        · rw [hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, show i.val + 1 ≤ t1 + t2 by omega, ↓reduceIte]
          by_cases h0 : i.val = t1
          · simp only [h0, le_refl, ↓reduceIte, Nat.sub_self, add_zero, hba_eq, show 1 + (t1 + 1 - t1) = 1 + 1 by omega]
            have hd := hdir_f2 (rotPow kw2 1 r0); rw [← rotPow_succ] at hd; exact hd
          · simp only [show ¬ i.val ≤ t1 by omega, hi2.le, ↓reduceIte, show 1 + (i.val + 1 - t1) = 1 + (i.val - t1) + 1 by omega]
            have hd := hdir_f2 (rotPow kw2 (1 + (i.val - t1)) r0); rw [← rotPow_succ] at hd; exact hd
        · rw [hbs_eq, hbs_eq]; dsimp only
          simp only [show ¬ i.val + 1 ≤ t1 by omega, show ¬ i.val + 1 ≤ t1 + t2 by omega, ↓reduceIte]
          by_cases h0 : i.val = t1 + t2
          · simp only [h0, show ¬ (t1 + t2 ≤ t1) by omega, le_refl, ↓reduceIte, Nat.sub_self, add_zero, show t1 + t2 - t1 = t2 by omega, hbb_eq, show m2 + 1 + (t1 + t2 + 1 - t1 - t2) = m2 + 1 + 1 by omega]
            have hd := hdir_f1 (rotPow kw1 (m2 + 1) s0); rw [← rotPow_succ] at hd; exact hd
          · simp only [show ¬ i.val ≤ t1 by omega, show ¬ i.val ≤ t1 + t2 by omega, ↓reduceIte, show m2 + 1 + (i.val + 1 - t1 - t2) = m2 + 1 + (i.val - t1 - t2) + 1 by omega]
            have hd := hdir_f1 (rotPow kw1 (m2 + 1 + (i.val - t1 - t2)) s0); rw [← rotPow_succ] at hd; exact hd
      have hF1_ne_F2_mid {p : ℕ} {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ kw2 - 2) (hp : p < kw1) :
          (F1 (rotPow kw1 p s0)).val ≠ (F2 (rotPow kw2 q r0)).val := fun h => by
        rcases hF1_eq_F2_imp h with h' | h'
        · have := rotPow_inj_lt (s := r0) (a := q) (b := 0) (by omega) (by omega) h'; omega
        · have := rotPow_inj_lt (s := r0) (a := q) (b := kw2 - 1) (by omega) (by omega) h'; omega
      have hfs_inj : Function.Injective fs := by
        intro a b hab; dsimp only [fs] at hab
        split_ifs at hab with ha1 ha2 hb1 hb2
        · have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); exact Fin.ext (by omega)
        · exact (hF1_ne_F2_mid (by omega) (by omega) (by omega) hab).elim
        · have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); omega
        · exact (hF1_ne_F2_mid (by omega) (by omega) (by omega) hab.symm).elim
        · have := rotPow_inj_lt (s := r0) (by omega) (by omega) (hF2_inj hab); exact Fin.ext (by omega)
        · exact (hF1_ne_F2_mid (by omega) (by omega) (by omega) hab.symm).elim
        · have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); omega
        · exact (hF1_ne_F2_mid (by omega) (by omega) (by omega) hab).elim
        · have := rotPow_inj_lt (s := s0) (by omega) (by omega) (hF1_inj hab); exact Fin.ext (by omega)
      let e0 := (F1 s0).val
      let e1 := (F1 (rotPow kw1 1 s0)).val
      let e2 := (F1 (rotPow kw1 (m2 - 1) s0)).val
      let e3 := (F1 (rotPow kw1 m2 s0)).val
      let e4 := (F1 (rotPow kw1 (kw1 - 1) s0)).val
      let extras : Finset D.Face := {e0, e1, e2, e3, e4}
      have hf1_ne (a b : ℕ) (ha : a < kw1) (hb : b < kw1) (hab : a ≠ b) : (F1 (rotPow kw1 a s0)).val ≠ (F1 (rotPow kw1 b s0)).val :=
        fun h => hab (rotPow_inj_lt ha hb (hF1_inj h))
      have hex_card : extras.card = 5 := by
        dsimp [extras]
        rw [Finset.card_insert_of_notMem (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), hf1_ne 0 (m2 - 1) (by omega) (by omega) (by omega), hf1_ne 0 m2 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.card_insert_of_notMem (by simp [e1, e2, e3, e4, hf1_ne 1 (m2 - 1) (by omega) (by omega) (by omega), hf1_ne 1 m2 (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.card_insert_of_notMem (by simp [e2, e3, e4, hf1_ne (m2 - 1) m2 (by omega) (by omega) (by omega), hf1_ne (m2 - 1) (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.card_insert_of_notMem (by simp [e3, e4, hf1_ne m2 (kw1 - 1) (by omega) (by omega) (by omega)]),
            Finset.card_singleton]
      have hex_disj : Disjoint extras (Finset.univ.image fs) := Finset.disjoint_left.mpr fun f hfe hff => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hff
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hfe
        dsimp [fs] at hfe; split_ifs at hfe with hi1 hi2
        · rcases hfe with h | h | h | h | h
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := 0) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := 1) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := m2 - 1) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := m2) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := 2 + i.val) (b := kw1 - 1) (by omega) (by omega) (hF1_inj h); omega
        · rcases hfe with h | h | h | h | h
          · exact hF1_ne_F2_mid (p := 0) (q := 1 + (i.val - t1)) (by omega) (by omega) (by omega) h.symm
          · exact hF1_ne_F2_mid (p := 1) (q := 1 + (i.val - t1)) (by omega) (by omega) (by omega) h.symm
          · exact hF1_ne_F2_mid (p := m2 - 1) (q := 1 + (i.val - t1)) (by omega) (by omega) (by omega) h.symm
          · exact hF1_ne_F2_mid (p := m2) (q := 1 + (i.val - t1)) (by omega) (by omega) (by omega) h.symm
          · exact hF1_ne_F2_mid (p := kw1 - 1) (q := 1 + (i.val - t1)) (by omega) (by omega) (by omega) h.symm
        · rcases hfe with h | h | h | h | h
          · have := rotPow_inj_lt (s := s0) (a := m2 + 1 + (i.val - t1 - t2)) (b := 0) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := m2 + 1 + (i.val - t1 - t2)) (b := 1) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := m2 + 1 + (i.val - t1 - t2)) (b := m2 - 1) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := m2 + 1 + (i.val - t1 - t2)) (b := m2) (by omega) (by omega) (hF1_inj h); omega
          · have := rotPow_inj_lt (s := s0) (a := m2 + 1 + (i.val - t1 - t2)) (b := kw1 - 1) (by omega) (by omega) (hF1_inj h); omega
      have hex_own : ∀ f ∈ extras, p1 ∈ f.val ∨ p2 ∈ f.val := fun f hf => by
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by rw [hv1]; simp)
      have hex_b1 : ∀ f ∈ extras, (f.val ∩ BoundarySites D).card ≤ 1 := fun f hf => by
        simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, hs0_yx.1]; simp) hp_ne_xy.2.1 hnot_B_p.1 hnot_B_xy.2
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2]; simp) hp_ne_xy.1 hnot_B_p.1 hnot_B_xy.1
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show finRotate kw1 (rotPow kw1 (m2 - 1) s0) = rotPow kw1 m2 s0 by rw [← rotPow_succ, show m2 - 1 + 1 = m2 by omega], hp2_at]; simp) h12.1 hnot_B_p.1 hnot_B_p.2
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, hp2_at]; simp) h12.1 hnot_B_p.1 hnot_B_p.2
        · exact hcard_b1_of_2int (by rw [hv1]; simp) (by rw [hv1, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1]; simp) hp_ne_xy.2.1 hnot_B_p.1 hnot_B_xy.2
      have hbt_eq : (nbr1 (rotPow kw1 (kw1 - 1) s0)).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
        rw [hbs_eq]; dsimp only; by_cases ht3 : t3 = 0
        · simp only [show ¬ (t ≤ t1) by omega, show t ≤ t1 + t2 by omega, ↓reduceIte, show t - t1 = t2 by omega, hbb_eq]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        · simp only [show ¬ (t ≤ t1) by omega, show ¬ (t ≤ t1 + t2) by omega, ↓reduceIte]
          exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
      have hfan_sum : (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
          cross (scaledCenter D p1) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
          cross (scaledCenter D (nbr1 (rotPow kw1 (m2 - 1) s0)).val) (scaledCenter D p1) / 2 +
          cross (scaledCenter D p2) (scaledCenter D (nbr2 (rotPow kw2 1 r0)).val) / 2 +
          cross (scaledCenter D (nbr2 (rotPow kw2 (kw2 - 1) r0)).val) (scaledCenter D p2) / 2 +
          cross (scaledCenter D p1) (scaledCenter D (nbr1 (rotPow kw1 (m2 + 1) s0)).val) / 2 +
          cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D p1) / 2 +
          ∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
            (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hfs_inj h)]
        have hsp1 := star_arc_area_sum D hp1_nb nbr1 F1 hcyc1 hnbr1_inj (by omega) (rotPow kw1 2 s0) t1
        have hsp2 := star_arc_area_sum D hp2_nb nbr2 F2 hcyc2 hnbr2_inj (by omega) (rotPow kw2 1 r0) t2
        have hsp3 := star_arc_area_sum D hp1_nb nbr1 F1 hcyc1 hnbr1_inj (by omega) (rotPow kw1 (m2 + 1) s0) t3
        let S1 := Finset.univ.filter (fun i : Fin t => i.val < t1)
        let S2 := Finset.univ.filter (fun i : Fin t => t1 ≤ i.val ∧ i.val < t1 + t2)
        let S3 := Finset.univ.filter (fun i : Fin t => t1 + t2 ≤ i.val)
        have hsplit (g : Fin t → ℝ) : ∑ i : Fin t, g i = (∑ i ∈ S1, g i) + (∑ i ∈ S2, g i) + (∑ i ∈ S3, g i) := by
          have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun i h12 h3 => by
            have h3' := (Finset.mem_filter.mp h3).2
            rcases Finset.mem_union.mp h12 with h1 | h2
            · have := (Finset.mem_filter.mp h1).2; omega
            · have := (Finset.mem_filter.mp h2).2; omega
          have hu : S1 ∪ S2 ∪ S3 = Finset.univ := by ext i; simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, hu]
        have hs1 : (∑ i : Fin t1, scaledFaceArea D (F1 (rotPow kw1 i.val (rotPow kw1 2 s0))).val) = ∑ i ∈ S1, scaledFaceArea D (fs i) :=
          Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by simp only [fs, i.isLt, ↓reduceIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega])
        have hs2 : (∑ i : Fin t2, scaledFaceArea D (F2 (rotPow kw2 i.val (rotPow kw2 1 r0))).val) = ∑ i ∈ S2, scaledFaceArea D (fs i) :=
          Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by simp only [fs, show ¬ (t1 + i.val < t1) by omega, show t1 + i.val < t1 + t2 by omega, ↓reduceIte, rotPow_add_eq, show t1 + i.val - t1 = i.val by omega, show i.val + 1 = 1 + i.val by omega])
        have hs3 : (∑ i : Fin t3, scaledFaceArea D (F1 (rotPow kw1 i.val (rotPow kw1 (m2 + 1) s0))).val) = ∑ i ∈ S3, scaledFaceArea D (fs i) :=
          Finset.sum_nbij (fun i : Fin t3 => (⟨t1 + t2 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1 - t2, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by simp only [fs, show ¬ (t1 + t2 + i.val < t1) by omega, show ¬ (t1 + t2 + i.val < t1 + t2) by omega, ↓reduceIte, rotPow_add_eq, show t1 + t2 + i.val - t1 - t2 = i.val by omega, show i.val + (m2 + 1) = m2 + 1 + i.val by omega])
        have hc1 : (∑ i : Fin t1, cross (scaledCenter D (nbr1 (rotPow kw1 i.val (rotPow kw1 2 s0))).val)
              (scaledCenter D (nbr1 (rotPow kw1 (i.val + 1) (rotPow kw1 2 s0))).val) / 2) =
            ∑ i ∈ S1, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩))) (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_nbij (fun i : Fin t1 => (⟨i.val, by omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ => by rw [hbs_eq, hbs_eq]; simp only [i.isLt.le, show i.val + 1 ≤ t1 by omega, ↓reduceIte, rotPow_add_eq, show i.val + 2 = 2 + i.val by omega, show i.val + 1 + 2 = 2 + (i.val + 1) by omega])
        have hc2 : (∑ i : Fin t2, cross (scaledCenter D (nbr2 (rotPow kw2 i.val (rotPow kw2 1 r0))).val)
              (scaledCenter D (nbr2 (rotPow kw2 (i.val + 1) (rotPow kw2 1 r0))).val) / 2) =
            ∑ i ∈ S2, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩))) (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_nbij (fun i : Fin t2 => (⟨t1 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by
              rw [hbs_eq, hbs_eq]; dsimp only
              simp only [show ¬ (t1 + i.val + 1 ≤ t1) by omega, show t1 + i.val + 1 ≤ t1 + t2 by omega, ↓reduceIte, rotPow_add_eq, show t1 + i.val + 1 - t1 = i.val + 1 by omega, show i.val + 1 + 1 = 1 + (i.val + 1) by omega]
              by_cases h0 : i.val = 0
              · simp only [h0, add_zero, le_refl, ↓reduceIte, zero_add, hba_eq]
              · simp only [show ¬ (t1 + i.val ≤ t1) by omega, show t1 + i.val ≤ t1 + t2 by omega, ↓reduceIte, show t1 + i.val - t1 = i.val by omega, show i.val + 1 = 1 + i.val by omega])
        have hc3 : (∑ i : Fin t3, cross (scaledCenter D (nbr1 (rotPow kw1 i.val (rotPow kw1 (m2 + 1) s0))).val)
              (scaledCenter D (nbr1 (rotPow kw1 (i.val + 1) (rotPow kw1 (m2 + 1) s0))).val) / 2) =
            ∑ i ∈ S3, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩))) (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2 :=
          Finset.sum_nbij (fun i : Fin t3 => (⟨t1 + t2 + i.val, by have := i.isLt; omega⟩ : Fin t))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩) (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun i hi => ⟨⟨i.val - t1 - t2, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
            (fun i _ => by
              rw [hbs_eq, hbs_eq]; dsimp only
              simp only [show ¬ (t1 + t2 + i.val + 1 ≤ t1) by omega, show ¬ (t1 + t2 + i.val + 1 ≤ t1 + t2) by omega, ↓reduceIte, rotPow_add_eq, show t1 + t2 + i.val + 1 - t1 - t2 = i.val + 1 by omega, show i.val + 1 + (m2 + 1) = m2 + 1 + (i.val + 1) by omega]
              by_cases h0 : i.val = 0
              · simp only [h0, add_zero, show ¬ (t1 + t2 ≤ t1) by omega, le_refl, ↓reduceIte, zero_add, show t1 + t2 - t1 = t2 by omega, hbb_eq]
              · simp only [show ¬ (t1 + t2 + i.val ≤ t1) by omega, show ¬ (t1 + t2 + i.val ≤ t1 + t2) by omega, ↓reduceIte, show t1 + t2 + i.val - t1 - t2 = i.val by omega, show i.val + (m2 + 1) = m2 + 1 + i.val by omega])
        have hb0 : (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) := by rw [hbs_eq]; simp
        have hbt3 : (nbr1 (rotPow kw1 t3 (rotPow kw1 (m2 + 1) s0))).val = D.boundary.owner (bs ⟨t, by omega⟩) := by
          rw [← hbt_eq, rotPow_add_eq]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        rw [hsplit (fun i => scaledFaceArea D (fs i)), ← hs1, ← hs2, ← hs3, hsp1, hsp2, hsp3,
            hsplit (fun i => cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩))) (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2),
            ← hc1, ← hc2, ← hc3, hb0, hbt3, rotPow_add_eq, rotPow_add_eq,
            show t1 + 2 = m2 - 1 by omega, show t2 + 1 = kw2 - 1 by omega]; ring
      have hex_sum : (∑ f ∈ extras, scaledFaceArea D f) + (∑ f ∈ Finset.univ.image fs, scaledFaceArea D f) =
          (∑ i : Fin t, cross (scaledCenter D (D.boundary.owner (bs ⟨i.val, by omega⟩)))
            (scaledCenter D (D.boundary.owner (bs ⟨i.val + 1, by omega⟩))) / 2) +
          (cross (scaledCenter D x) (scaledCenter D (D.boundary.owner (bs ⟨0, by omega⟩))) / 2 +
           cross (scaledCenter D y) (scaledCenter D x) / 2 +
           cross (scaledCenter D (D.boundary.owner (bs ⟨t, by omega⟩))) (scaledCenter D y) / 2) := by
        have he_eq : ∑ f ∈ extras, scaledFaceArea D f =
            scaledFaceArea D e0 + scaledFaceArea D e1 + scaledFaceArea D e2 + scaledFaceArea D e3 + scaledFaceArea D e4 := by
          dsimp [extras]
          rw [Finset.sum_insert (by simp [e0, e1, e2, e3, e4, show e0 = (F1 (rotPow kw1 0 s0)).val from rfl, hf1_ne 0 1 (by omega) (by omega) (by omega), hf1_ne 0 (m2 - 1) (by omega) (by omega) (by omega), hf1_ne 0 m2 (by omega) (by omega) (by omega), hf1_ne 0 (kw1 - 1) (by omega) (by omega) (by omega)]),
              Finset.sum_insert (by simp [e1, e2, e3, e4, hf1_ne 1 (m2 - 1) (by omega) (by omega) (by omega), hf1_ne 1 m2 (by omega) (by omega) (by omega), hf1_ne 1 (kw1 - 1) (by omega) (by omega) (by omega)]),
              Finset.sum_insert (by simp [e2, e3, e4, hf1_ne (m2 - 1) m2 (by omega) (by omega) (by omega), hf1_ne (m2 - 1) (kw1 - 1) (by omega) (by omega) (by omega)]),
              Finset.sum_insert (by simp [e3, e4, hf1_ne m2 (kw1 - 1) (by omega) (by omega) (by omega)]),
              Finset.sum_singleton]; ring
        rw [he_eq, hfan_sum]
        have ha0 := hfa1 s0; rw [hs0_yx.1, hs0_yx.2] at ha0
        have ha1 := hfa1 (rotPow kw1 1 s0)
        rw [show finRotate kw1 (rotPow kw1 1 s0) = rotPow kw1 2 s0 from (rotPow_succ kw1 1 s0).symm,
            show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2,
            show (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp] at ha1
        have ha2 := hfa1 (rotPow kw1 (m2 - 1) s0)
        rw [show finRotate kw1 (rotPow kw1 (m2 - 1) s0) = rotPow kw1 m2 s0 by rw [← rotPow_succ, show m2 - 1 + 1 = m2 by omega],
            hp2_at, ← hF2_r0.2] at ha2
        have ha3 := hfa1 (rotPow kw1 m2 s0)
        rw [show finRotate kw1 (rotPow kw1 m2 s0) = rotPow kw1 (m2 + 1) s0 from (rotPow_succ kw1 m2 s0).symm,
            hp2_at, show (nbr1 (rotPow kw1 (m2 + 1) s0)).val = (nbr2 (rotPow kw2 (kw2 - 1) r0)).val by rw [hF2_rL.2]; dsimp [i_m2]; rw [← rotPow_succ]] at ha3
        have ha4 := hfa1 (rotPow kw1 (kw1 - 1) s0)
        rw [show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self],
            hs0_yx.1, hbt_eq] at ha4
        change scaledFaceArea D e0 = _ at ha0; change scaledFaceArea D e1 = _ at ha1
        change scaledFaceArea D e2 = _ at ha2; change scaledFaceArea D e3 = _ at ha3
        change scaledFaceArea D e4 = _ at ha4
        rw [ha0, ha1, ha2, ha3, ha4]
        rw [show (nbr1 (rotPow kw1 (m2 - 1) s0)).val = (nbr2 (rotPow kw2 1 r0)).val from hF2_r0.2.symm]
        rw [show (nbr1 (rotPow kw1 (m2 + 1) s0)).val = (nbr2 (rotPow kw2 (kw2 - 1) r0)).val by rw [hF2_rL.2]; dsimp [i_m2]; rw [← rotPow_succ]]
        dsimp [cross]; ring
      have hp1_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p1 (D.boundary.owner (bs ⟨0, by omega⟩)) by
        rw [hbs_eq]; simp; exact (nbr1 _).property)).1
      have hp2_lo := (interior_adj_boundary_angle_bound D hU (show VoronoiAdjacent D.center p2 (D.boundary.owner (bs ⟨t1, by omega⟩)) by
        rw [hbs_eq]; simp only [le_refl, ↓reduceIte, hba_eq]; exact (nbr2 _).property)).1
      have hp_bd (r : Fin (t + 1)) : VoronoiAdjacent D.center p1 (D.boundary.owner (bs r)) ∨ VoronoiAdjacent D.center p2 (D.boundary.owner (bs r)) := by
        rw [hbs_eq]; split_ifs <;> [exact Or.inl (nbr1 _).property; exact Or.inr (nbr2 _).property; exact Or.inl (nbr1 _).property]
      have hws_adj : VoronoiAdjacent D.center (D.boundary.owner (bs ⟨0, by omega⟩)) x ∧
          VoronoiAdjacent D.center x y ∧ VoronoiAdjacent D.center y (D.boundary.owner (bs ⟨t, by omega⟩)) :=
        ⟨DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e1 (fun h => hnot_B_xy.1 (h ▸ D.boundary.owner_boundary _))
            (by rw [hv1, show finRotate kw1 (rotPow kw1 1 s0) = rotPow kw1 2 s0 from (rotPow_succ kw1 1 s0).symm, show (nbr1 (rotPow kw1 2 s0)).val = D.boundary.owner (bs ⟨0, by omega⟩) by rw [hbs_eq]; simp]; simp)
            (by rw [hv1, show (nbr1 (rotPow kw1 1 s0)).val = x from hs0_yx.2]; simp),
          CR.core_adj_next j,
          DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D e4 (fun h => hnot_B_xy.2 (h.symm ▸ D.boundary.owner_boundary _))
            (by rw [hv1, show finRotate kw1 (rotPow kw1 (kw1 - 1) s0) = s0 by rw [← rotPow_succ, show kw1 - 1 + 1 = kw1 by omega, rotPow_self], hs0_yx.1]; simp)
            (by rw [hv1, hbt_eq]; simp)⟩
      have hp_ap_arc : ∀ q : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p1 ∨
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D q = p2) →
          q ∈ Finset.univ.image (fun i : Fin t => bs ⟨i.val, by omega⟩) := by
        intro q hq; rcases hq with hq1 | hq2
        · obtain ⟨a, ha_lt, _, hna, _, hBa, hBa1⟩ := hap1_idx q hq1
          have ha_cases : (2 ≤ a ∧ a ≤ m2 - 2) ∨ (m2 + 1 ≤ a ∧ a ≤ kw1 - 2) := by
            by_contra hno
            have hcases : a = 0 ∨ a = 1 ∨ a = m2 - 1 ∨ a = m2 ∨ a = kw1 - 1 := by omega
            rcases hcases with rfl | rfl | hae | rfl | hae
            · exact hnot_B_xy.2 (by simpa [rotPow_zero, hs0_yx.1] using hBa)
            · exact hnot_B_xy.1 (by simp only [rotPow_succ, rotPow_zero, hs0_yx.2] at hBa; exact hBa)
            · rw [hae, show m2 - 1 + 1 = m2 by omega, hp2_at] at hBa1; exact hnot_B_p.2 hBa1
            · rw [hp2_at] at hBa; exact hnot_B_p.2 hBa
            · rw [hae, show kw1 - 1 + 1 = kw1 by omega, rotPow_self, hs0_yx.1] at hBa1; exact hnot_B_xy.2 hBa1
          rcases ha_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Finset.mem_image.mpr ⟨⟨a - 2, by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
            rw [hbs_eq]; dsimp only; simp only [show a - 2 ≤ t1 by omega, ↓reduceIte, ← hna]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
          · refine Finset.mem_image.mpr ⟨⟨t1 + t2 + (a - m2 - 1), by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
            rw [hbs_eq]; by_cases h0 : a = m2 + 1
            · dsimp only; split_ifs with hi1 hi2
              · omega
              · rw [show t1 + t2 + (a - m2 - 1) - t1 = t2 by omega, hbb_eq, ← hna, h0]
              · omega
            · simp only [show ¬ (t1 + t2 + (a - m2 - 1) ≤ t1) by omega, show ¬ (t1 + t2 + (a - m2 - 1) ≤ t1 + t2) by omega, ↓reduceIte, ← hna]; exact congrArg (fun k => (nbr1 (rotPow kw1 k s0)).val) (by omega)
        · obtain ⟨b, hb_lt, _, hnb, _, hBb, hBb1⟩ := hap2_idx q hq2
          have hb_ge1 : 1 ≤ b := by
            by_contra h0; have : b = 0 := by omega
            subst this; exact hnot_B_p.1 (by simpa [rotPow_zero, hp1_at] using hBb)
          have hb_le : b ≤ kw2 - 2 := by
            by_contra hgt; have hbe : b = kw2 - 1 := by omega
            rw [hbe, show kw2 - 1 + 1 = kw2 by omega, rotPow_self, hp1_at] at hBb1; exact hnot_B_p.1 hBb1
          refine Finset.mem_image.mpr ⟨⟨t1 + (b - 1), by omega⟩, Finset.mem_univ _, D.owner_injective ?_⟩
          rw [hbs_eq]; dsimp only; by_cases h0 : b = 1
          · simp only [h0, Nat.sub_self, add_zero, le_refl, ↓reduceIte, ← hnb, hba_eq]
          · simp only [show ¬ (t1 + (b - 1) ≤ t1) by omega, show t1 + (b - 1) ≤ t1 + t2 by omega, ↓reduceIte, ← hnb]; exact congrArg (fun k => (nbr2 (rotPow kw2 k r0)).val) (by omega)
      exact dp_star_cap_from_chain D hT hm30 hB17 dec hAllOOO hExcB hBackCard hBackSOO hcf_le2 hq_excl he1_le3
        hreg hm4_or_e2_0 hm4_or_e1_le2 hp1 hp2 h12 hp1_lo hp2_lo ht_pos hap_in hbs_inj hbs_ne hfs_val hfs_dir hfs_inj
        hp_bd extras hex_card hex_disj hex_own hex_b1 hp_ap_arc hex_sum hws_adj

/-- **Unconditional Double-Pocket `OCCap` Builder** (symmetric over `{p1, p2}`). -/
lemma make_double_pocket_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_or_e1_le2 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 2 ∨ rows = ocCapCerts_m4)
    {p1 p2 : Fin D.m} (hp1 : p1 ∈ pureShellSites D) (hp2 : p2 ∈ pureShellSites D)
    (h12 : VoronoiAdjacent D.center p1 p2)
    (hIso1 : neighbors D.center p1 ∩ pureShellSites D = {p2})
    (hIso2 : neighbors D.center p2 ∩ pureShellSites D = {p1})
    (hge2 : 2 ≤ ((neighbors D.center p1 ∪ neighbors D.center p2) ∩ deepShellSites D).card) :
    ∃ (C : OCCap D ln ld bh) (ew qw : ℕ) (absSet : Finset (Fin nCut)),
      (∀ f ∈ C.faces, p1 ∈ f.val ∨ p2 ∈ f.val ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c) ∧
      (∀ c ∈ absSet, dec.arcEdges c ⊆ C.arc ∧ dec.excisedFaces c ⊆ C.faces ∧ dec.backFace c ∈ C.faces) ∧
      (∀ j ∈ C.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) →
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) ∧
      (∀ j : Fin D.B, (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p1 ∨
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j = p2) → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ C.arc) ∧
      (∀ f ∈ C.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet) ∧
      ew = (absSet.filter fun c => dec.capFaces c = 1).card ∧
      qw = (absSet.filter fun c => dec.capFaces c = 2).card ∧
      ((ew = 0 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_1") (capCostOf rows "c2_2"))
             (min (min (capCostOf rows "c2_3") (capCostOf rows "c2_4")) (min (capCostOf rows "c2_5") (capCostOf rows "c2_6"))) ≤ C.costK) ∨
       (ew = 1 ∧ qw = 0 ∧
         min (min (capCostOf rows "c2_e1_2") (capCostOf rows "c2_e1_3"))
             (min (capCostOf rows "c2_e1_4") (capCostOf rows "c2_e1_5")) ≤ C.costK) ∨
       (ew = 2 ∧ qw = 0 ∧
         min (capCostOf rows "c2_2e1_4") (min (capCostOf rows "c2_2e1_5") (capCostOf rows "c2_6")) ≤ C.costK) ∨
       (ew = 0 ∧ qw = 1 ∧
         (min (min (capCostOf rows "c2_e2_3") (capCostOf rows "c2_e2_4"))
              (min (capCostOf rows "c2_e2_5") (capCostOf rows "c2_e2_6")) ≤ C.costK ∨
          (rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK))) ∨
       (ew = 3 ∧ qw = 0 ∧ rows = ocCapCerts_m4 ∧ bgK 18 (-4) 1 2560000 + 1000 < C.costK)) := by
  obtain ⟨j, hN_eq, h1 | h2⟩ := dp_identify_core_pair D CR hConn hp1 hp2 h12 hge2
  · exact make_double_pocket_cap_ordered D hT hm30 hB17 CR j dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
      hq_excl he1_le3 hreg hm4_or_e2_0 hm4_or_e1_le2 hp1 hp2 h12 hIso1 hIso2 hN_eq h1
  · have hN_sw : (neighbors D.center p2 ∪ neighbors D.center p1) ∩ deepShellSites D =
        {CR.core j, CR.core (finRotate CR.R j)} := by rw [Finset.union_comm]; exact hN_eq
    obtain ⟨C, ew, qw, absSet, hO, hC, hA, hAp, hNT, hBk, hEw, hQw, hCost⟩ :=
      make_double_pocket_cap_ordered D hT hm30 hB17 CR j dec hAllOOO hExcB hBackCard hBackSOO hcf_le2
        hq_excl he1_le3 hreg hm4_or_e2_0 hm4_or_e1_le2 hp2 hp1 h12.symm hIso2 hIso1 hN_sw h2
    exact ⟨C, ew, qw, absSet, fun f hf => (hO f hf).elim (Or.inr ∘ Or.inl) (fun h => h.elim Or.inl (Or.inr ∘ Or.inr)),
      hC, fun q hq hno => (hA q hq hno).symm, fun q hq => hAp q hq.symm, hNT, hBk, hEw, hQw, hCost⟩
/-! ### Section 2.3C-5: Zero-Overlap DP Composition (`dp_contradiction_of_d1_caps`) -/

private theorem checkM1M2AtM4_ok :
    ((List.range 7).all fun i =>
      let k := i + 5
      ([0, 1].filter fun c2 => 2 * c2 ≤ 11 - k).all fun c2 =>
        decide (bgK 18 (-4) 1 2560000 < minCapCostDP ocCapCerts_m4 0 1 0 (11 - k - 2 * c2) c2 false + starDeficitK k)) = true ∧
    ([5, 6, 7].all fun k =>
      [0, 1].all fun c2 =>
        decide (bgK 18 (-4) 1 2560000 < minCapCostDP ocCapCerts_m4 3 0 0 (11 - k - 2 * c2) c2 false + starDeficitK k)) = true ∧
    (ocCapCerts_m4.all fun r => decide (0 ≤ r.2.2.2.2.2.2.2.2.2.2.2.2.2)) = true ∧
    (List.range 25).all (fun i => decide (-1000 ≤ starDeficitK (i + 5))) = true ∧
    checkRowCleared 18 2 0 0 8 1 1 false = true ∧
    (allTargetRows.contains (17, 1, 0, 0, 5, 5, 1, false) = true ∧ allTargetRows.contains (17, 2, 0, 0, 5, 5, 1, false) = true) := by
  native_decide

private theorem checkAll54_a1_mem_ok :
    ([6, 7, 8, 9, 10, 11].all fun k =>
      [0, 1, 2].all fun e1 =>
        decide ((⟨17, e1, 0, 1, k, 11 - k, 11 - k, 0⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54)) = true ∧
    ([5, 6, 7, 8, 9, 10].all fun k =>
      decide ((⟨18, 0, 0, 1, k, 10 - k, 10 - k, 0⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54)) = true ∧
    (d1NoncleanOpenChain17.all fun r =>
      decide (r.e2 = 0 ∧ r.e1 ≤ 2 ∧ (r.B = 17 ∨ r.B = 18) ∧ (r.a = 0 ∨ r.a = 1) ∧
        r.kStar ≤ 30 - r.B - 1 ∧
        (r.a = 0 → r.c1 + 2 * r.c2 = 30 - r.B - 1 - r.kStar) ∧
        (r.a = 1 → r.c2 = 0 ∧ r.c1 + 1 = 30 - r.B - 1 - r.kStar))) = true := by
  decide +kernel

/-- When `deepCount D = 1` and `doublePocketCount D = 0`, every attached leaf is a single pocket. -/
private lemma attachedLeafSites_sub_singlePocketSites_of_c2_0
    (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (hm30 : D.m = 30) (hd1 : deepCount D = 1) (hc2 : doublePocketCount D = 0) :
    attachedLeafSites D ⊆ singlePocketSites D := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  intro x hx
  have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hx).1
  have hP3 := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.noP3_pureShell_of_cover D hT hm30
  have hnoD : ∀ z ∈ DeepSites D, ¬ VoronoiAdjacent D.center x z := by
    intro z hz hadj
    have hd_eq : DeepSites D = {v₀} := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
      have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
      unfold DeepSites; rw [hw, hvw]
    have hz_eq : z = v₀ := Finset.mem_singleton.mp (hd_eq ▸ hz)
    rw [hz_eq] at hadj
    have hsub2 : neighbors D.center x ∩ D.interiorSites = {v₀} := by
      have h1 : v₀ ∈ neighbors D.center x ∩ D.interiorSites :=
        Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj,
          DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hv₀⟩
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, fun u hu => by
        by_contra hne
        have hpair : ({v₀, u} : Finset _) ⊆ neighbors D.center x ∩ D.interiorSites := by
          intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact h1
          · rw [Finset.mem_singleton.mp ht']; exact hu
        have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this
        have := (Finset.mem_filter.mp hx).2.1; omega⟩
    have hex_p : ∃ (p : Fin D.m) (kb : Fin D.B),
        p ∈ D.interiorSites ∧ VoronoiAdjacent D.center x p ∧ VoronoiAdjacent D.center p (D.boundary.owner kb) := by
      rcases DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.attachedLeaf_classify D hT x hx with
        ⟨lf, hx', _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _, _, _⟩ | ⟨lf, hx', _, _⟩ <;>
      exact ⟨lf.p, lf.k0, lf.p_int,
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 (hx' ▸ lf.p_ne_x.symm)
          (by rw [lf.hf1_val, hx']; simp) (by rw [lf.hf1_val]; simp),
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D lf.f1 lf.sites_distinct.1
          (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)⟩
    obtain ⟨p, kb, hpI, hxp, hpB⟩ := hex_p
    have hp_eq : p = v₀ := Finset.mem_singleton.mp (hsub2 ▸ Finset.mem_inter.mpr
      ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hxp, hpI⟩)
    exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp
      (DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ (hp_eq ▸ hpB)) (D.boundary.owner_boundary kb)
  have hxP : x ∈ pureShellSites D := Finset.mem_filter.mpr ⟨hxSh, hnoD⟩
  refine Finset.mem_filter.mpr ⟨hxP, fun t ht hadj => ?_⟩
  have hnoP3 : (neighbors D.center x ∩ pureShellSites D).card ≤ 1 := (hP3 x hxP).1
  have ht_eq : neighbors D.center x ∩ pureShellSites D = {t} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩,
      fun u hu => by
        by_contra hne
        have hpair : ({t, u} : Finset _) ⊆ neighbors D.center x ∩ pureShellSites D := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj, ht⟩
          · rw [Finset.mem_singleton.mp hz']; exact hu
        have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
  have htn : (neighbors D.center t ∩ pureShellSites D).card ≤ 1 := (hP3 t ht).1
  have ht_eq2 : neighbors D.center t ∩ pureShellSites D = {x} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩,
      fun u hu => by
        by_contra hne
        have hpair : ({x, u} : Finset _) ⊆ neighbors D.center t ∩ pureShellSites D := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_inter.mpr ⟨DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr hadj.symm, hxP⟩
          · rw [Finset.mem_singleton.mp hz']; exact hu
        have := Finset.card_le_card hpair; rw [Finset.card_pair (Ne.symm hne)] at this; omega⟩
  have hmem_dp : ({x, t} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
    Finset.mem_filter.mpr ⟨(DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center x t).mpr hadj,
      x, t, hxP, ht, hadj.1, rfl, ht_eq, ht_eq2⟩
  have hpos : 0 < doublePocketCount D := Finset.card_pos.mpr ⟨{x, t}, hmem_dp⟩
  omega

/-- Standalone copy of `minCapCostDP.go` (at `cut = false`) for clean strong induction. -/
private def dpGo
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (c1r ar c2r er : Nat) (acc : Int) : Int :=
  let c := capCostOf rows
  let c1m := min (min (c "c1_1") (c "c1_2")) (min (c "c1_3") (c "c1_4"))
  let am := min (c "a2") (min (c "a3") (c "a4"))
  let c2m := min (min (c "c2_1") (c "c2_2")) (min (min (c "c2_3") (c "c2_4")) (min (c "c2_5") (c "c2_6")))
  let c1e1 := min (c "c1_e1_2") (min (c "c1_e1_3") (c "c1_4"))
  let c1_2e1 := min (c "c1_2e1_4") (c "c1_2e1_5")
  let c1_3e1 := c "c1_3e1_6"
  let c2e1 := min (min (c "c2_e1_2") (c "c2_e1_3")) (min (c "c2_e1_4") (c "c2_e1_5"))
  let c2_2e1 := min (c "c2_2e1_4") (min (c "c2_2e1_5") (c "c2_6"))
  match er with
  | 0 => acc + (c1r : Int) * c1m + (ar : Int) * am + (c2r : Int) * c2m
  | er' + 1 =>
    let b0 := dpGo rows c1r ar c2r er' (acc + c "e1")
    let b1 := if ar > 0 then min b0 (dpGo rows c1r (ar - 1) c2r er' (acc + min (c "a_e1_3") (c "a4"))) else b0
    let b2 := if ar > 0 && er' ≥ 1 then min b1 (dpGo rows c1r (ar - 1) c2r (er' - 1) (acc + c "a_2e1_4")) else b1
    let b3 := if c2r > 0 then min b2 (dpGo rows c1r ar (c2r - 1) er' (acc + c2e1)) else b2
    let b4 := if c2r > 0 && er' ≥ 1 then min b3 (dpGo rows c1r ar (c2r - 1) (er' - 1) (acc + c2_2e1)) else b3
    let b5 := if c1r > 0 then min b4 (dpGo rows (c1r - 1) ar c2r er' (acc + c1e1)) else b4
    let b6 := if c1r > 0 && er' ≥ 1 then min b5 (dpGo rows (c1r - 1) ar c2r (er' - 1) (acc + c1_2e1)) else b5
    if c1r > 0 && er' ≥ 2 then min b6 (dpGo rows (c1r - 1) ar c2r (er' - 2) (acc + c1_3e1)) else b6
termination_by er

private lemma dpGo_acc
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (c1r ar c2r er : Nat) (acc : Int) :
    dpGo rows c1r ar c2r er acc = acc + dpGo rows c1r ar c2r er 0 := by
  induction er using Nat.strongRecOn generalizing c1r ar c2r acc with
  | ind n ih =>
    cases n with
    | zero => unfold dpGo; dsimp only; omega
    | succ er' =>
      have hstep (c1' a' c2' e' : Nat) (he' : e' < er' + 1) (w : Int) :
          dpGo rows c1' a' c2' e' (acc + w) = acc + dpGo rows c1' a' c2' e' (0 + w) := by
        have h1 := ih e' he' c1' a' c2' (acc + w)
        have h2 := ih e' he' c1' a' c2' (0 + w)
        omega
      have hmin (x y : Int) : min (acc + x) (acc + y) = acc + min x y := by omega
      have hite (p : Prop) [Decidable p] (x y : Int) : (if p then acc + x else acc + y) = acc + if p then x else y := by
        split_ifs <;> rfl
      unfold dpGo; dsimp only
      rw [hstep c1r ar c2r er' (by omega) _,
          hstep c1r (ar - 1) c2r er' (by omega) _,
          hstep c1r (ar - 1) c2r (er' - 1) (by omega) _,
          hstep c1r ar (c2r - 1) er' (by omega) _,
          hstep c1r ar (c2r - 1) (er' - 1) (by omega) _,
          hstep (c1r - 1) ar c2r er' (by omega) _,
          hstep (c1r - 1) ar c2r (er' - 1) (by omega) _,
          hstep (c1r - 1) ar c2r (er' - 2) (by omega) _]
      repeat (first | rw [hmin] | rw [hite])

private lemma dpGo_step_bounds
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (c1r ar c2r er' : Nat) :
    let c := capCostOf rows
    let c1e1 := min (c "c1_e1_2") (min (c "c1_e1_3") (c "c1_4"))
    let c1_2e1 := min (c "c1_2e1_4") (c "c1_2e1_5")
    let c1_3e1 := c "c1_3e1_6"
    let c2e1 := min (min (c "c2_e1_2") (c "c2_e1_3")) (min (c "c2_e1_4") (c "c2_e1_5"))
    let c2_2e1 := min (c "c2_2e1_4") (min (c "c2_2e1_5") (c "c2_6"))
    let lhs := dpGo rows c1r ar c2r (er' + 1) 0
    lhs ≤ c "e1" + dpGo rows c1r ar c2r er' 0 ∧
    (ar > 0 → lhs ≤ min (c "a_e1_3") (c "a4") + dpGo rows c1r (ar - 1) c2r er' 0) ∧
    (c2r > 0 → lhs ≤ c2e1 + dpGo rows c1r ar (c2r - 1) er' 0) ∧
    (c2r > 0 → er' ≥ 1 → lhs ≤ c2_2e1 + dpGo rows c1r ar (c2r - 1) (er' - 1) 0) ∧
    (c1r > 0 → lhs ≤ c1e1 + dpGo rows (c1r - 1) ar c2r er' 0) ∧
    (c1r > 0 → er' ≥ 1 → lhs ≤ c1_2e1 + dpGo rows (c1r - 1) ar c2r (er' - 1) 0) ∧
    (c1r > 0 → er' ≥ 2 → lhs ≤ c1_3e1 + dpGo rows (c1r - 1) ar c2r (er' - 2) 0) := by
  have hm_step (p : Bool) (x y : Int) : (if p = true then min x y else x) ≤ x := by cases p <;> simp
  have hm_step' (p : Bool) (x y : Int) (hp : p = true) : (if p = true then min x y else x) ≤ y := by simp [hp]
  have hm_nat (p : Prop) [Decidable p] (x y : Int) : (if p then min x y else x) ≤ x := by split_ifs <;> simp
  have hm_nat' (p : Prop) [Decidable p] (x y : Int) (hp : p) : (if p then min x y else x) ≤ y := by simp [hp]
  have ha (c1' a' c2' e' : Nat) (w : Int) : dpGo rows c1' a' c2' e' (0 + w) = w + dpGo rows c1' a' c2' e' 0 := by
    rw [dpGo_acc]; omega
  dsimp only
  rw [dpGo]
  repeat rw [ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hm_step _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans ((hm_step _ _ _).trans (hm_nat _ _ _))))))
  · intro h1; exact (hm_step _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans ((hm_step _ _ _).trans (hm_nat' _ _ _ h1))))))
  · intro h1; exact (hm_step _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans ((hm_step _ _ _).trans (hm_nat' _ _ _ h1))))
  · intro h1 h2; exact (hm_step _ _ _).trans ((hm_step _ _ _).trans ((hm_nat _ _ _).trans (hm_step' _ _ _ (by simp [h1, h2]))))
  · intro h1; exact (hm_step _ _ _).trans ((hm_step _ _ _).trans (hm_nat' _ _ _ h1))
  · intro h1 h2; exact (hm_step _ _ _).trans (hm_step' _ _ _ (by simp [h1, h2]))
  · intro h1 h2; exact hm_step' _ _ _ (by simp [h1, h2])

private lemma minCapCostDP_false_eq
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (e1 e2 a c1 c2 : Nat) :
    minCapCostDP rows e1 e2 a c1 c2 false =
      let c := capCostOf rows
      let c1e2 := min (c "c1_e2_3") (min (c "c1_e2_4") (c "c1_e2_5"))
      let c2e2 := min (min (c "c2_e2_3") (c "c2_e2_4")) (min (c "c2_e2_5") (c "c2_e2_6"))
      if e2 == 1 then
        let b0 := c "e2" + dpGo rows c1 a c2 e1 0
        let b1 := if c1 > 0 then min b0 (c1e2 + dpGo rows (c1 - 1) a c2 e1 0) else b0
        if c2 > 0 then min b1 (c2e2 + dpGo rows c1 a (c2 - 1) e1 0) else b1
      else dpGo rows c1 a c2 e1 0 := by
  have hgo : ∀ er c1r ar c2r acc,
      minCapCostDP.go (capCostOf rows)
        (min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2")) (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")))
        (min (capCostOf rows "a2") (min (capCostOf rows "a3") (capCostOf rows "a4")))
        (min (min (capCostOf rows "c2_1") (capCostOf rows "c2_2")) (min (min (capCostOf rows "c2_3") (capCostOf rows "c2_4")) (min (capCostOf rows "c2_5") (capCostOf rows "c2_6"))))
        (min (capCostOf rows "c1_e1_2") (min (capCostOf rows "c1_e1_3") (capCostOf rows "c1_4")))
        (min (capCostOf rows "c1_2e1_4") (capCostOf rows "c1_2e1_5"))
        (capCostOf rows "c1_3e1_6")
        (min (min (capCostOf rows "c2_e1_2") (capCostOf rows "c2_e1_3")) (min (capCostOf rows "c2_e1_4") (capCostOf rows "c2_e1_5")))
        (min (capCostOf rows "c2_2e1_4") (min (capCostOf rows "c2_2e1_5") (capCostOf rows "c2_6")))
        c1r ar c2r er acc =
        dpGo rows c1r ar c2r er acc := by
    intro er
    induction er using Nat.strongRecOn with
    | ind n ih =>
      intro c1r ar c2r acc
      cases n with
      | zero => unfold minCapCostDP.go dpGo; rfl
      | succ er' =>
        unfold minCapCostDP.go dpGo; dsimp only
        repeat first | rw [ih er' (by omega)] | rw [ih (er' - 1) (by omega)] | rw [ih (er' - 2) (by omega)]
  unfold minCapCostDP; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
  by_cases he : (e2 == 1) = true
  · simp only [he, ↓reduceIte, decide_eq_true_eq]; repeat rw [hgo]
  · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact hgo _ _ _ _ _

private def dpItemOk
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (it : Fin 3 × Nat × Int) : Prop :=
  let c := capCostOf rows
  match it.1 with
  | ⟨0, _⟩ => (it.2.1 = 0 ∧ min (min (c "c1_1") (c "c1_2")) (min (c "c1_3") (c "c1_4")) ≤ it.2.2) ∨
              (it.2.1 = 1 ∧ min (c "c1_e1_2") (min (c "c1_e1_3") (c "c1_4")) ≤ it.2.2) ∨
              (it.2.1 = 2 ∧ min (c "c1_2e1_4") (c "c1_2e1_5") ≤ it.2.2) ∨
              (it.2.1 = 3 ∧ c "c1_3e1_6" ≤ it.2.2)
  | ⟨1, _⟩ => (it.2.1 = 0 ∧ min (c "a2") (min (c "a3") (c "a4")) ≤ it.2.2) ∨
              (it.2.1 = 1 ∧ min (c "a_e1_3") (c "a4") ≤ it.2.2)
  | ⟨2, _⟩ => (it.2.1 = 0 ∧ min (min (c "c2_1") (c "c2_2")) (min (min (c "c2_3") (c "c2_4")) (min (c "c2_5") (c "c2_6"))) ≤ it.2.2) ∨
              (it.2.1 = 1 ∧ min (min (c "c2_e1_2") (c "c2_e1_3")) (min (c "c2_e1_4") (c "c2_e1_5")) ≤ it.2.2) ∨
              (it.2.1 = 2 ∧ min (c "c2_2e1_4") (min (c "c2_2e1_5") (c "c2_6")) ≤ it.2.2)

private lemma list_sum_map_erase_int {α : Type*} [BEq α] [LawfulBEq α]
    (L : List α) (f : α → Int) {x : α} (hm : x ∈ L) :
    ((L.erase x).map f).sum + f x = (L.map f).sum := by
  induction L with
  | nil => cases hm
  | cons a r ih =>
    by_cases ha : a = x
    · subst ha; simp only [List.erase_cons_head, List.map_cons, List.sum_cons]; omega
    · have hm' := (List.mem_cons.mp hm).resolve_left (fun h => ha h.symm)
      have hne : ¬ (a == x) = true := fun h => ha (eq_of_beq h)
      simp only [List.erase_cons_tail hne, List.map_cons, List.sum_cons]
      have := ih hm'; omega

private lemma list_pairwise_rel_of_mem_erase {α : Type*} [BEq α] [LawfulBEq α]
    {R : α → α → Prop} (hSym : ∀ a b, R a b → R b a)
    {L : List α} (hpw : L.Pairwise R) {a b : α} (ha : a ∈ L) (hb : b ∈ L.erase a) :
    R b a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hpw
    by_cases hxa : x = a
    · subst hxa; rw [List.erase_cons_head] at hb; exact hSym _ _ (hhd b hb)
    · have hne : ¬ (x == a) = true := fun h => hxa (eq_of_beq h)
      rw [List.erase_cons_tail hne] at hb
      have ha' := (List.mem_cons.mp ha).resolve_left (fun h => hxa h.symm)
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hhd a ha'
      · exact ih htl ha' hb'

private lemma dpGo_le_items
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int))
    (u : Nat) (items : List (Fin 3 × Nat × Int))
    (hok : ∀ it ∈ items, dpItemOk rows it) :
    dpGo rows ((items.filter fun it => it.1 == 0).length)
      ((items.filter fun it => it.1 == 1).length)
      ((items.filter fun it => it.1 == 2).length)
      (u + (items.map fun it => it.2.1).sum) 0 ≤
      (u : Int) * capCostOf rows "e1" + (items.map fun it => it.2.2).sum := by
  have hcnt_erase (L : List (Fin 3 × Nat × Int)) (k : Fin 3) (it : Fin 3 × Nat × Int) (hm : it ∈ L) :
      ((L.erase it).filter fun z => z.1 == k).length =
        if it.1 == k then (L.filter fun z => z.1 == k).length - 1 else (L.filter fun z => z.1 == k).length := by
    induction L with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.mem_cons] at hm
      by_cases hxi : x = it
      · subst hxi; simp only [List.erase_cons_head, List.filter_cons]
        by_cases hxk : (x.1 == k) = true <;> simp [hxk]
      · have hne : ¬ (x == it) = true := fun h => hxi (eq_of_beq h)
        have hm' : it ∈ xs := hm.resolve_left (fun h => hxi h.symm)
        have hpos : 0 < (xs.filter fun z => z.1 == k).length → (it.1 == k) = true → True := fun _ _ => trivial
        have hpos' : (it.1 == k) = true → 0 < (xs.filter fun z => z.1 == k).length := fun hk =>
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hm', hk⟩)
        simp only [List.erase_cons_tail hne, List.filter_cons]
        have := ih hm'
        by_cases hik : (it.1 == k) = true
        · have hp := hpos' hik
          by_cases hxk : (x.1 == k) = true
          · simp only [hik, hxk, ↓reduceIte, List.length_cons] at this ⊢; omega
          · simp only [hik, hxk, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
        · by_cases hxk : (x.1 == k) = true
          · simp only [hik, hxk, Bool.false_eq_true, ↓reduceIte, List.length_cons] at this ⊢; omega
          · simp only [hik, hxk, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
  have hsum_erase (L : List (Fin 3 × Nat × Int)) (f : Fin 3 × Nat × Int → Nat) (it : Fin 3 × Nat × Int) (hm : it ∈ L) :
      ((L.erase it).map f).sum + f it = (L.map f).sum := by
    induction L with
    | nil => cases hm
    | cons x xs ih =>
      by_cases hxi : x = it
      · subst hxi; simp only [List.erase_cons_head, List.map_cons, List.sum_cons]; omega
      · have hne : ¬ (x == it) = true := fun h => hxi (eq_of_beq h)
        have hm' : it ∈ xs := (List.mem_cons.mp hm).resolve_left (fun h => hxi h.symm)
        simp only [List.erase_cons_tail hne, List.map_cons, List.sum_cons]; have := ih hm'; omega
  generalize her_eq : u + (items.map fun it => it.2.1).sum = er
  induction er using Nat.strongRecOn generalizing u items with
  | ind n ih =>
    cases n with
    | zero =>
      have hu0 : u = 0 := by omega
      have h0 : ∀ it ∈ items, it.2.1 = 0 := fun it hm => by
        have hle : it.2.1 ≤ (items.map fun z => z.2.1).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
        omega
      have hbase : ∀ L : List (Fin 3 × Nat × Int),
          (∀ it ∈ L, it.2.1 = 0) → (∀ it ∈ L, dpItemOk rows it) →
          ((L.filter fun it => it.1 == 0).length : Int) * min (min (capCostOf rows "c1_1") (capCostOf rows "c1_2")) (min (capCostOf rows "c1_3") (capCostOf rows "c1_4")) +
          ((L.filter fun it => it.1 == 1).length : Int) * min (capCostOf rows "a2") (min (capCostOf rows "a3") (capCostOf rows "a4")) +
          ((L.filter fun it => it.1 == 2).length : Int) * min (min (capCostOf rows "c2_1") (capCostOf rows "c2_2")) (min (min (capCostOf rows "c2_3") (capCostOf rows "c2_4")) (min (capCostOf rows "c2_5") (capCostOf rows "c2_6"))) ≤
          (L.map fun it => it.2.2).sum := by
        intro L hL0 hLok; induction L with
        | nil => simp
        | cons x xs ihL =>
          have hx0 := hL0 x (List.mem_cons_self ..)
          have hxk := hLok x (List.mem_cons_self ..)
          have hxs := ihL (fun z hz => hL0 z (List.mem_cons_of_mem x hz)) (fun z hz => hLok z (List.mem_cons_of_mem x hz))
          rcases x with ⟨⟨kv, hkv⟩, ew, cost⟩
          dsimp only [dpItemOk] at hx0 hxk; subst hx0
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          interval_cases kv
          · rcases hxk with ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · simp only [show ((⟨0, hkv⟩ : Fin 3) == 0) = true by simp,
                show ((⟨0, hkv⟩ : Fin 3) == 1) = false by simp,
                show ((⟨0, hkv⟩ : Fin 3) == 2) = false by simp,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
            all_goals cases h
          · rcases hxk with ⟨_, hc⟩ | ⟨h, _⟩
            · simp only [show ((⟨1, hkv⟩ : Fin 3) == 0) = false by simp,
                show ((⟨1, hkv⟩ : Fin 3) == 1) = true by simp,
                show ((⟨1, hkv⟩ : Fin 3) == 2) = false by simp,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
            · cases h
          · rcases hxk with ⟨_, hc⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · simp only [show ((⟨2, hkv⟩ : Fin 3) == 0) = false by simp,
                show ((⟨2, hkv⟩ : Fin 3) == 1) = false by simp,
                show ((⟨2, hkv⟩ : Fin 3) == 2) = true by simp,
                ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
            all_goals cases h
      subst hu0; unfold dpGo; simp only [zero_add, zero_mul, Nat.cast_zero]
      exact hbase items h0 hok
    | succ er' =>
      by_cases hu : 0 < u
      · have hih := ih er' (by omega) (u - 1) items hok (by omega)
        have hle := (dpGo_step_bounds rows ((items.filter fun it => it.1 == 0).length)
          ((items.filter fun it => it.1 == 1).length) ((items.filter fun it => it.1 == 2).length) er').1
        have hu' : (u : Int) * capCostOf rows "e1" = ((u - 1 : Nat) : Int) * capCostOf rows "e1" + capCostOf rows "e1" := by
          rw [show (u : Int) = ((u - 1 : Nat) : Int) + 1 by omega]; ring
        linarith
      · have hsum_pos : 0 < (items.map fun it => it.2.1).sum := by omega
        have hex : ∃ it ∈ items, 0 < it.2.1 := by
          by_contra hno; push Not at hno
          have h0 : (items.map fun it => it.2.1).sum = 0 := List.sum_eq_zero fun x hx => by
            obtain ⟨it, hm, rfl⟩ := List.mem_map.mp hx; exact Nat.eq_zero_of_le_zero (hno it hm)
          omega
        obtain ⟨it, hm, hew_pos⟩ := hex
        have hit_ok := hok it hm
        have hrest_ok : ∀ z ∈ items.erase it, dpItemOk rows z := fun z hz => hok z (List.mem_of_mem_erase hz)
        have hse := hsum_erase items (fun z => z.2.1) it hm
        have hseI := list_sum_map_erase_int items (fun z => z.2.2) hm
        have hc0 := hcnt_erase items 0 it hm
        have hc1 := hcnt_erase items 1 it hm
        have hc2 := hcnt_erase items 2 it hm
        have hpos_it : 0 < (items.filter fun z => z.1 == it.1).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp⟩)
        rcases it with ⟨⟨kv, hkv⟩, ew, cost⟩
        dsimp only [dpItemOk] at hew_pos hit_ok hc0 hc1 hc2 hse hseI hpos_it
        interval_cases kv
        · change 0 < (items.filter fun z => z.1 == (0 : Fin 3)).length at hpos_it
          simp only [show ((⟨0, by decide⟩ : Fin 3) == 0) = true by decide,
            show ((⟨0, by decide⟩ : Fin 3) == 1) = false by decide,
            show ((⟨0, by decide⟩ : Fin 3) == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hc0 hc1 hc2
          rcases hit_ok with ⟨h, _⟩ | ⟨rfl, hcb⟩ | ⟨rfl, hcb⟩ | ⟨rfl, hcb⟩
          · omega
          · have hih := ih er' (by omega) u (items.erase (⟨0, hkv⟩, 1, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.2.2.2.1 (by omega)
            linarith
          · have hih := ih (er' - 1) (by omega) u (items.erase (⟨0, hkv⟩, 2, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.2.2.2.2.1 (by omega) (by omega)
            linarith
          · have hih := ih (er' - 2) (by omega) u (items.erase (⟨0, hkv⟩, 3, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.2.2.2.2.2 (by omega) (by omega)
            linarith
        · change 0 < (items.filter fun z => z.1 == (1 : Fin 3)).length at hpos_it
          simp only [show ((⟨1, by decide⟩ : Fin 3) == 0) = false by decide,
            show ((⟨1, by decide⟩ : Fin 3) == 1) = true by decide,
            show ((⟨1, by decide⟩ : Fin 3) == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hc0 hc1 hc2
          rcases hit_ok with ⟨h, _⟩ | ⟨rfl, hcb⟩
          · omega
          · have hih := ih er' (by omega) u (items.erase (⟨1, hkv⟩, 1, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.1 (by omega)
            linarith
        · change 0 < (items.filter fun z => z.1 == (2 : Fin 3)).length at hpos_it
          simp only [show ((⟨2, by decide⟩ : Fin 3) == 0) = false by decide,
            show ((⟨2, by decide⟩ : Fin 3) == 1) = false by decide,
            show ((⟨2, by decide⟩ : Fin 3) == 2) = true by decide, ↓reduceIte, Bool.false_eq_true] at hc0 hc1 hc2
          rcases hit_ok with ⟨h, _⟩ | ⟨rfl, hcb⟩ | ⟨rfl, hcb⟩
          · omega
          · have hih := ih er' (by omega) u (items.erase (⟨2, hkv⟩, 1, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.2.1 (by omega)
            linarith
          · have hih := ih (er' - 1) (by omega) u (items.erase (⟨2, hkv⟩, 2, cost)) hrest_ok (by omega)
            rw [hc0, hc1, hc2] at hih
            have hle := (dpGo_step_bounds rows ((items.filter fun z => z.1 == 0).length) ((items.filter fun z => z.1 == 1).length) ((items.filter fun z => z.1 == 2).length) er').2.2.2.1 (by omega) (by omega)
            linarith

/-- Internal record bundling one owner cap (`leaf`, `singlePocket`, or `doublePocket`). -/
private structure OwnerCapPkg (D : RadialStrictVoronoiCover 30 radius)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    {ln ld bh : Int}
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)) where
  owners : Finset (Fin D.m)
  hOwnersPure : owners ⊆ pureShellSites D
  cap : OCCap D ln ld bh
  absSet : Finset (Fin nCut)
  kind : Fin 3
  ew : ℕ
  qw : ℕ
  hitM4 : Bool
  hOwnFace : ∀ f ∈ cap.faces, (∃ p ∈ owners, p ∈ f.val) ∨ ∃ c ∈ absSet, f ∈ dec.excisedFaces c
  hAbsCov : ∀ c ∈ absSet, dec.arcEdges c ⊆ cap.arc ∧ dec.excisedFaces c ⊆ cap.faces ∧ dec.backFace c ∈ cap.faces
  hArcApex : ∀ j ∈ cap.arc, (∀ c ∈ absSet, j ∉ dec.arcEdges c) → DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j ∈ owners
  hApexArc : ∀ j : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j ∈ owners → j ∈ cap.arc
  hNoExcTouch : ∀ f ∈ cap.faces, (∀ c ∈ absSet, f ∉ dec.excisedFaces c) → ∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ cap.arc
  hBackAbs : ∀ f ∈ cap.faces, ∀ c : Fin nCut, dec.backFace c = f → c ∈ absSet
  hEwEq : ew = (absSet.filter fun c => dec.capFaces c = 1).card
  hQwEq : qw = (absSet.filter fun c => dec.capFaces c = 2).card
  hCostNN : rows = ocCapCerts_m4 → 0 ≤ cap.costK
  hHitOk : hitM4 = true → qw = 1 ∨ ew = 3
  hHit : hitM4 = true → rows = ocCapCerts_m4 ∧ 1000 + bgK 18 (-4) 1 2560000 < cap.costK
  hDP : hitM4 = false →
    (qw = 0 ∧ dpItemOk rows (kind, ew, cap.costK)) ∨
    (kind = 0 ∧ ew = 0 ∧ qw = 1 ∧
      min (capCostOf rows "c1_e2_3") (min (capCostOf rows "c1_e2_4") (capCostOf rows "c1_e2_5")) ≤ cap.costK) ∨
    (kind = 2 ∧ ew = 0 ∧ qw = 1 ∧
      min (min (capCostOf rows "c2_e2_3") (capCostOf rows "c2_e2_4")) (min (capCostOf rows "c2_e2_5") (capCostOf rows "c2_e2_6")) ≤ cap.costK)

private lemma dp_leaf_backface_eq (D : RadialStrictVoronoiCover 30 radius) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    {k : Fin D.B} (hkEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k)
    {c : Fin nCut} (hc1 : dec.capFaces c = 1)
    (hstc : dec.startIdx c = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)
    (hEc : dec.excisedFaces c = {boundaryEdgeFace D k})
    {g : D.Face} (hgne : g ≠ boundaryEdgeFace D k)
    (hgp : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ∈ g.val)
    (hgn : D.boundary.owner (D.boundary.next k) ∈ g.val) :
    dec.backFace c = g := by
  have hdir_e : (D.boundary.owner (D.boundary.next k), D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)) ∈
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
        (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle (boundaryEdgeFace D k)) := by
    have hv := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hkEar.1
    have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D k
    have hm := hsp.1; rw [hv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D k = D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) := by
      rcases hm with h | h | h; exact h; exact (hsp.2.1 h).elim; exact (hsp.2.2 h).elim
    rw [DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.boundaryEdgeFace_directedEdges D k, hap]; simp
  have hdir_of (f : D.Face) (hfne : f ≠ boundaryEdgeFace D k)
      (h1 : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ∈ f.val)
      (h2 : D.boundary.owner (D.boundary.next k) ∈ f.val) :
      (D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k), D.boundary.owner (D.boundary.next k)) ∈
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges
          (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f) := by
    have hne_pn : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) := fun h => by
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) (show 0 < D.B by omega) (show 2 < D.B by omega)).mp
        (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact (D.owner_injective h).trans (by change _ = D.boundary.next (D.boundary.next _); rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]))
      omega
    have hor := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_or_swap_iff _
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f)
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_valid D.normalizedCover f) _ _).mpr
      ⟨hne_pn, by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact h1,
               by rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle_vertices]; exact h2⟩
    exact hor.resolve_right fun hr => hfne (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover f _ _ hr hdir_e)
  have hbc_ne : dec.backFace c ≠ boundaryEdgeFace D k := fun he => dec.backFace_not_excised c c (by rw [hEc, he]; simp)
  have hbc_1 : D.boundary.owner (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k) ∈ (dec.backFace c).val := by rw [← hstc]; exact dec.backFace_left c
  have hbc_2 : D.boundary.owner (D.boundary.next k) ∈ (dec.backFace c).val := by
    have : D.boundary.next k = ownerStep D (dec.capFaces c + 1) (dec.startIdx c) := by
      rw [hc1, hstc]; change _ = D.boundary.next (D.boundary.next (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k)); rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
    rw [this]; exact dec.backFace_right c
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_unique D.normalizedCover _ _ _
    (hdir_of _ hbc_ne hbc_1 hbc_2) (hdir_of _ hgne hgp hgn)

private lemma dp_exc_mem_arc (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (c : Fin nCut) {j : Fin D.B} (hj : boundaryEdgeFace D j ∈ dec.excisedFaces c) :
    j ∈ dec.arcEdges c := by
  have hcf_pos := dec.capFaces_pos c
  have hri14 : dec.capFaces c + 1 + 14 ≤ D.B := by have := hcf_le2 c; omega
  obtain ⟨S, hSubV, _, hArcIn, _, _, _, _⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.oo_chord_cap_exact D hT (dec.startIdx c) (by omega) hri14 (dec.cut_adj c)
  let E := Finset.univ.image (fun t : Fin (dec.capFaces c + 1) => boundaryEdgeFace D (ownerStep D t.val (dec.startIdx c)))
  have hE_sub_exc : E ⊆ dec.excisedFaces c := fun f hf => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf; exact hExcArc c t
  have hE_sub_S : E ⊆ S := fun f hf => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf; exact hArcIn t
  have hE_card : dec.capFaces c ≤ E.card := by
    rcases (show dec.capFaces c = 1 ∨ dec.capFaces c = 2 by have := hcf_le2 c; omega) with h1 | h2
    · have : 1 ≤ E.card := Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩; omega
    · have hne02 : boundaryEdgeFace D (ownerStep D 0 (dec.startIdx c)) ≠ boundaryEdgeFace D (ownerStep D 2 (dec.startIdx c)) := fun heq => by
        have h4 : 4 ≤ (boundaryEdgeFace D (ownerStep D 0 (dec.startIdx c))).val.card := by
          have hinj : Function.Injective (fun q : Fin 4 => D.boundary.owner (ownerStep D q.val (dec.startIdx c))) := fun a b hab =>
            Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show a.val < D.B by omega) (show b.val < D.B by omega)).mp
              (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact D.owner_injective hab))
          calc 4 = (Finset.univ.image (fun q : Fin 4 => D.boundary.owner (ownerStep D q.val (dec.startIdx c)))).card := by
                  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
            _ ≤ _ := Finset.card_le_card fun u hu => by
                  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hu
                  fin_cases q
                  · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
                  · exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
                  · rw [heq]; exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D _
                  · rw [heq, show ownerStep D 3 (dec.startIdx c) = D.boundary.next (ownerStep D 2 (dec.startIdx c)) from Function.iterate_succ_apply' _ _ _]
                    exact DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D _
        rw [(boundaryEdgeFace D _).card] at h4; omega
      have hm0 : boundaryEdgeFace D (ownerStep D 0 (dec.startIdx c)) ∈ E := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hm2 : boundaryEdgeFace D (ownerStep D 2 (dec.startIdx c)) ∈ E := Finset.mem_image.mpr ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩
      have := Finset.one_lt_card.mpr ⟨_, hm0, _, hm2, hne02⟩; omega
  have hE_eq : E = dec.excisedFaces c := Finset.eq_of_subset_of_card_le hE_sub_exc (by rw [dec.excisedFaces_card c]; exact hE_card)
  have hl := hSubV (boundaryEdgeFace D j) (hE_sub_S (hE_eq.symm ▸ hj)) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j)
  have hr := hSubV (boundaryEdgeFace D j) (hE_sub_S (hE_eq.symm ▸ hj)) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j)
  obtain ⟨q1, _, he1⟩ := Finset.mem_image.mp hl
  obtain ⟨q2, _, he2⟩ := Finset.mem_image.mp hr
  have hq1 : q1.val < dec.capFaces c + 2 := q1.isLt; have hq2 : q2.val < dec.capFaces c + 2 := q2.isLt
  have hj1 : j = ownerStep D q1 (dec.startIdx c) := (D.owner_injective he1).symm
  have hj2 : D.boundary.next j = ownerStep D q2 (dec.startIdx c) := (D.owner_injective he2).symm
  rw [hj1, show D.boundary.next (ownerStep D q1 (dec.startIdx c)) = ownerStep D (q1 + 1) (dec.startIdx c) from (Function.iterate_succ_apply' _ _ _).symm] at hj2
  have hq_eq := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show q1 + 1 < D.B by have := hcf_le2 c; omega) (show q2 < D.B by have := hcf_le2 c; omega)).mp
    (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact hj2)
  rw [dec.arcEdges_eq c]
  exact Finset.mem_image.mpr ⟨⟨q1, by omega⟩, Finset.mem_univ _, hj1.symm⟩

private lemma dp_back_ne_bef (D : RadialStrictVoronoiCover 30 radius) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hBackSOO : ∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (c : Fin nCut) (j : Fin D.B) : dec.backFace c ≠ boundaryEdgeFace D j := fun heq => by
  have h1 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_left D j
  have h2 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D j
  rw [← heq] at h1 h2
  have hi1 : D.boundary.owner j ∈ ({D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c))} : Finset _) := by
    rw [← hBackSOO c]; exact Finset.mem_inter.mpr ⟨h1, D.boundary.owner_boundary _⟩
  have hi2 : D.boundary.owner (D.boundary.next j) ∈ ({D.boundary.owner (dec.startIdx c), D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c))} : Finset _) := by
    rw [← hBackSOO c]; exact Finset.mem_inter.mpr ⟨h2, D.boundary.owner_boundary _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
  have hm1 := hi1.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
  have hm2 := hi2.imp (fun h => D.owner_injective h) (fun h => D.owner_injective h)
  have hcf1 := dec.capFaces_pos c; have hcf2 := hcf_le2 c
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
  · exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j (congrArg D.boundary.owner (h1.trans h2.symm))
  · rw [h1, show D.boundary.next (dec.startIdx c) = ownerStep D 1 (dec.startIdx c) from rfl] at h2
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show 1 < D.B by omega) (show dec.capFaces c + 1 < D.B by omega)).mp
      (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h2); omega
  · rw [h1, show D.boundary.next (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) = ownerStep D (dec.capFaces c + 2) (dec.startIdx c) from (Function.iterate_succ_apply' _ _ _).symm] at h2
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (dec.startIdx c) (show dec.capFaces c + 2 < D.B by omega) (show 0 < D.B by omega)).mp
      (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs]; exact h2); omega
  · exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j (congrArg D.boundary.owner (h1.trans h2.symm))

private lemma dp_ear_abs_of_dec1 (D : RadialStrictVoronoiCover 30 radius) (hB17 : 17 ≤ D.B)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (k : Fin D.B) (hkEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k)
    (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1) :
    ∃ c : Fin nCut, k ∈ dec.arcEdges c ∧ DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ dec.arcEdges c ∧
      dec.arcEdges c = {DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k, k} ∧
      dec.startIdx c = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∧
      dec.excisedFaces c = {boundaryEdgeFace D k} := by
  have hkO := (rawEar_edges_mem_ooo D hkEar.1).1
  rw [← hAllOOO] at hkO; obtain ⟨c, _, hkc⟩ := Finset.mem_biUnion.mp hkO
  have hc1 := hall1 c
  have hEqA : dec.arcEdges c = {dec.startIdx c, D.boundary.next (dec.startIdx c)} := by
    rw [dec.arcEdges_eq c, hc1]; ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩; fin_cases t <;> simp [ownerStep]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
  have hEqE : dec.excisedFaces c = {boundaryEdgeFace D (dec.startIdx c)} := by
    have hm := hExcArc c ⟨0, by omega⟩
    exact (Finset.eq_of_subset_of_card_le (fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hm)
      (by rw [dec.excisedFaces_card c, hc1, Finset.card_singleton])).symm
  have hm_next : boundaryEdgeFace D (D.boundary.next (dec.startIdx c)) = boundaryEdgeFace D (dec.startIdx c) := by
    have := hExcArc c ⟨1, by omega⟩; rw [hEqE, Finset.mem_singleton] at this; exact this
  have hks : k = D.boundary.next (dec.startIdx c) := by
    rw [hEqA] at hkc; simp only [Finset.mem_insert, Finset.mem_singleton] at hkc
    rcases hkc with rfl | h
    · exfalso
      have hl := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeFace_mem_right D (D.boundary.next (dec.startIdx c))
      rw [hm_next, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hkEar.1] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      have h2 : D.boundary.next (D.boundary.next (dec.startIdx c)) = ownerStep D 3 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) := by
        change D.boundary.next (D.boundary.next _) = D.boundary.next (D.boundary.next (D.boundary.next _)); rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
      have h1' : ownerStep D 1 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) = dec.startIdx c := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev D _
      have h2' : ownerStep D 2 (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) = D.boundary.next (dec.startIdx c) := by
        change D.boundary.next (D.boundary.next _) = _; rw [DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
      rcases hl with h | h | h
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) (show 3 < D.B by omega) (show 0 < D.B by omega)).mp
          (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs, ← h2]; exact D.owner_injective h); omega
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) (show 3 < D.B by omega) (show 1 < D.B by omega)).mp
          (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs, ← h2, h1']; exact D.owner_injective h); omega
      · have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D (dec.startIdx c)) (show 3 < D.B by omega) (show 2 < D.B by omega)).mp
          (by rw [← ownerStep_eq_bs, ← ownerStep_eq_bs, ← h2, h2']; exact D.owner_injective h); omega
    · exact h
  have hst : dec.startIdx c = DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k := by
    rw [hks, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev_next]
  refine ⟨c, ?_, ?_, ?_, hst, ?_⟩
  · rw [hEqA, hst, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]; simp
  · rw [hEqA, hst]; simp
  · rw [hEqA, hst, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryNext_prev]
  · rw [hEqE, ← hm_next, ← hks]

set_option maxHeartbeats 800000 in
private lemma dp_single_pkg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B) (hB17_19 : 17 ≤ D.B ∧ D.B ≤ 19)
    (hd1 : deepCount D = 1)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hBackCard : ∀ (i : Fin nCut), (↑(dec.backFace i) ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ (i : Fin nCut), ↑(dec.backFace i) ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / (ocK : ℝ))
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hall : rows.all (checkCapCertRow ln ld bh) = true) (hmeta_all : rows.all checkCapRowMeta = true)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_ln : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000)
    (hm4_base_nn : ∀ name : String, rows = ocCapCerts_m4 → 0 ≤ capCostOf rows name)
    (w : Fin D.m) (hw : w ∈ singlePocketSites D \ attachedLeafSites D) :
    ∃ pkg : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows, pkg.owners = {w} ∧ pkg.kind = 0 := by
  have hwS := (Finset.mem_sdiff.mp hw).1; have hwNL := (Finset.mem_sdiff.mp hw).2
  have hge2 : 2 ≤ (neighbors D.center w ∩ deepShellSites D).card := by
    by_contra hlt1; exact no_singlePocket_deepShell_le_one_of_d1 D hT hm30 hB17_19 hd1 hwS hwNL (by omega)
  have hrows_c1 : rows = ocCapCerts_m4 ∨ rows = ocCapCerts_m1 ∨ rows = ocCapCerts_p12 ∨ rows = ocCapCerts_p32 := by
    rcases hreg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  obtain ⟨C, ew, qw, absSet, hO, hAbs, hAp, hApAll, hNT, hBk, hEw, hQw, hCost⟩ :=
    make_single_pocket_cap D hT hm30 hB17 CR hConn dec hAllOOO hExcB hBackCard hBackSOO
      hcf_le2 hq_excl he1_le3 hld hAbh_nn hall hmeta_all hrows_c1 hm4_or_e2_0 hm4_ln hwS hwNL hge2
  have hCost_nn (hm4 : rows = ocCapCerts_m4) : 0 ≤ C.costK := by
    rcases hCost with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc | ⟨_, hc⟩⟩
    · exact (le_min (le_min (hm4_base_nn _ hm4) (hm4_base_nn _ hm4)) (le_min (hm4_base_nn _ hm4) (hm4_base_nn _ hm4))).trans hc
    · exact (le_min (hm4_base_nn _ hm4) (le_min (hm4_base_nn _ hm4) (hm4_base_nn _ hm4))).trans hc
    · exact (le_min (hm4_base_nn _ hm4) (hm4_base_nn _ hm4)).trans hc
    · exact (hm4_base_nn _ hm4).trans hc
    · exact (le_min (hm4_base_nn _ hm4) (le_min (hm4_base_nn _ hm4) (hm4_base_nn _ hm4))).trans hc
    · have : 0 ≤ bgK 18 (-4) 1 2560000 := by unfold bgK cdivPos ncPiHiK ncPiLoK ncA0HiK ncPiQ2LoK; norm_num
      linarith only [this, hc]
  rcases hCost with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩ | ⟨h1, h2, hc | hh⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, false,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inl ⟨h1, hc⟩⟩⟩, rfl, rfl⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, false,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inr (Or.inl ⟨h1, hc⟩)⟩⟩, rfl, rfl⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, false,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inr (Or.inr (Or.inl ⟨h1, hc⟩))⟩⟩, rfl, rfl⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, false,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inr (Or.inr (Or.inr ⟨h1, hc⟩))⟩⟩, rfl, rfl⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, false,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inr (Or.inl ⟨rfl, h1, h2, hc⟩)⟩, rfl, rfl⟩
  · exact ⟨⟨{w}, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hwS).1, C, absSet, 0, ew, qw, true,
      fun f hf => (hO f hf).elim (fun h => Or.inl ⟨w, Finset.mem_singleton_self w, h⟩) Or.inr, hAbs,
      fun j hj hno => Finset.mem_singleton.mpr (hAp j hj hno), fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      hNT, hBk, hEw, hQw, hCost_nn, fun _ => Or.inl h2, fun _ => hh, by simp⟩, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private lemma dp_double_pkg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B) (hd1 : deepCount D = 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (CR : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepCoreRing D) (hConn : DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.DeepGraphConnected D)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hBackCard : ∀ (i : Fin nCut), (↑(dec.backFace i) ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ (i : Fin nCut), ↑(dec.backFace i) ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2))
    (he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4)
    (hm4_or_e1_le2 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 2 ∨ rows = ocCapCerts_m4)
    (hm4_base_nn : ∀ name : String, rows = ocCapCerts_m4 → 0 ≤ capCostOf rows name)
    (e : Finset (Fin D.m)) (he : e ∈ doublePocketEdges D) :
    ∃ pkg : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows, pkg.owners = e ∧ pkg.kind = 2 := by
  have ha0 : attachedLeafCount D = 0 := by
    by_contra hne; exact hNoAC2 (Nat.pos_of_ne_zero hne) (Finset.card_pos.mpr ⟨e, he⟩)
  obtain ⟨hmemE, p1, p2, hp1, hp2, _, he_eq, hIso1, hIso2⟩ := Finset.mem_filter.mp he
  have h12 : VoronoiAdjacent D.center p1 p2 :=
    (DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center p1 p2).mp (he_eq ▸ hmemE)
  have hge2 := is_doublePocket_noCut_of_a0 D hT hm30 hd1 ha0 hp1 hp2 h12
  obtain ⟨C, ew, qw, absSet, hO, hAbs, hAp, hApAll, hNT, hBk, hEw, hQw, hCost⟩ :=
    make_double_pocket_cap D hT hm30 hB17 CR hConn dec hAllOOO hExcB hBackCard hBackSOO
      hcf_le2 hq_excl he1_le3 hreg hm4_or_e2_0 hm4_or_e1_le2 hp1 hp2 h12 hIso1 hIso2 hge2
  have hOwP : e ⊆ pureShellSites D := fun z hz => by
    rw [he_eq] at hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hp1
    · exact Finset.mem_singleton.mp hz' ▸ hp2
  have hCost_nn (hm4 : rows = ocCapCerts_m4) : 0 ≤ C.costK := by
    have hb := fun s => hm4_base_nn s hm4
    have hbg : 0 ≤ bgK 18 (-4) 1 2560000 := by unfold bgK cdivPos ncPiHiK ncPiLoK ncA0HiK ncPiQ2LoK; norm_num
    rcases hCost with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc | ⟨_, hc⟩⟩ | ⟨_, _, _, hc⟩
    · exact (le_min (le_min (hb _) (hb _)) (le_min (le_min (hb _) (hb _)) (le_min (hb _) (hb _)))).trans hc
    · exact (le_min (le_min (hb _) (hb _)) (le_min (hb _) (hb _))).trans hc
    · exact (le_min (hb _) (le_min (hb _) (hb _))).trans hc
    · exact (le_min (le_min (hb _) (hb _)) (le_min (hb _) (hb _))).trans hc
    · linarith only [hbg, hc]
    · linarith only [hbg, hc]
  rcases hCost with ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩ | ⟨h1, h2, hc | ⟨hm4, hh⟩⟩ | ⟨h1, _, hm4, hh⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, false,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inl ⟨h1, hc⟩⟩⟩, rfl, rfl⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, false,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inr (Or.inl ⟨h1, hc⟩)⟩⟩, rfl, rfl⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, false,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inl ⟨h2, Or.inr (Or.inr ⟨h1, hc⟩)⟩⟩, rfl, rfl⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, false,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, by simp, by simp, fun _ => Or.inr (Or.inr ⟨rfl, h1, h2, hc⟩)⟩, rfl, rfl⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, true,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, fun _ => Or.inl h2, fun _ => ⟨hm4, by linarith⟩, by simp⟩, rfl, rfl⟩
  · exact ⟨⟨e, hOwP, C, absSet, 2, ew, qw, true,
      fun f hf => by rcases hO f hf with h | h | h; exact Or.inl ⟨p1, by rw [he_eq]; simp, h⟩; exact Or.inl ⟨p2, by rw [he_eq]; simp, h⟩; exact Or.inr h,
      hAbs, fun j hj hno => by rw [he_eq]; rcases hAp j hj hno with h | h <;> simp [h],
      fun j hj => by rw [he_eq] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; exact hApAll j hj,
      hNT, hBk, hEw, hQw, hCost_nn, fun _ => Or.inr h1, fun _ => ⟨hm4, by linarith⟩, by simp⟩, rfl, rfl⟩

set_option maxHeartbeats 800000 in
private lemma dp_leaf_pkg (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B) (hd1 : deepCount D = 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (hNoAE2 : 1 ≤ attachedLeafCount D → 1 ≤ quadCapCount D → False)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hdich : ((∀ i : Fin nCut, dec.capFaces i = 1) ∧ nCut = singleEarCount D ∧ quadCapCount D = 0 ∧ singleEarCount D ≤ 3 ∧
        ((D.B = 17 ∨ D.B = 19) → singleEarCount D ≤ 2)) ∨
      (D.B = 18 ∧ nCut = 1 ∧ (∀ i : Fin nCut, dec.capFaces i = 2) ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    {ln ld bh : Int} (hld : 0 < ld) (hAbh_nn : 0 ≤ A0 + (bh : ℝ) / (ocK : ℝ))
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hall : rows.all (checkCapCertRow ln ld bh) = true) (hmeta_all : rows.all checkCapRowMeta = true)
    (hm4_base_nn : ∀ name : String, rows = ocCapCerts_m4 → 0 ≤ capCostOf rows name)
    (hrows_leaf : (∃ rA2, rows.find? (fun r => r.1 == "a2") = some rA2 ∧
        rA2.2.1 = 2 ∧ rA2.2.2.1 = 2 ∧ rA2.2.2.2.1 = 1 ∧
        rA2.2.2.2.2.1 = ncB2 ∧ rA2.2.2.2.2.2.1 = ncD2HiK ∧
        rA2.2.2.2.2.2.2.1 = 0 ∧ rA2.2.2.2.2.2.2.2.1 = false) ∧
      (∃ rA3, rows.find? (fun r => r.1 == "a3") = some rA3 ∧
        rA3.2.1 = 3 ∧ rA3.2.2.1 = 2 ∧ rA3.2.2.2.1 = 1 ∧
        rA3.2.2.2.2.1 = 2 * ncB2 ∧ rA3.2.2.2.2.2.1 = ncD2HiK ∧
        rA3.2.2.2.2.2.2.1 = 0 ∧ rA3.2.2.2.2.2.2.2.1 = false) ∧
      (∃ rAE1, rows.find? (fun r => r.1 == "a_e1_3") = some rAE1 ∧
        rAE1.2.1 = 3 ∧ rAE1.2.2.1 = 2 ∧ rAE1.2.2.2.1 = 1 ∧
        rAE1.2.2.2.2.2.1 = ncD2HiK ∧
        rAE1.2.2.2.2.2.2.1 = 0 ∧ rAE1.2.2.2.2.2.2.2.1 = true ∧ rAE1.2.2.2.2.2.2.2.2.1 = 1))
    (x : Fin D.m) (hx : x ∈ attachedLeafSites D) :
    ∃ pkg : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows, pkg.owners = {x} ∧ pkg.kind = 1 := by
  have hear_abs_of_dec1 (k : Fin D.B) (hkEar : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isSingleEar D k)
      (hall1 : ∀ c : Fin nCut, dec.capFaces c = 1) :=
    dp_ear_abs_of_dec1 D hB17 dec hAllOOO hExcArc k hkEar hall1
  have ha1 : 1 ≤ attachedLeafCount D := Finset.card_pos.mpr ⟨x, hx⟩
  have hc2_0 : doublePocketCount D = 0 := by by_contra hne; exact hNoAC2 ha1 (Nat.pos_of_ne_zero hne)
  have he2_0 : quadCapCount D = 0 := by by_contra hne; exact hNoAE2 ha1 (Nat.pos_of_ne_zero hne)
  have hxP : x ∈ pureShellSites D := (Finset.mem_filter.mp (attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 hc2_0 hx)).1
  have hall1 : ∀ c : Fin nCut, dec.capFaces c = 1 := by
    rcases hdich with ⟨h1, _⟩ | ⟨_, _, _, _, he2_1⟩
    · exact h1
    · omega
  obtain ⟨C, earOpt, hEar, _, hSome, hNone, hCNone, hCSome, hApAll, hNT, hBack⟩ :=
    make_leaf_cap D hT hld hAbh_nn hall hmeta_all hrows_leaf hx
  have hCost_nn (hm4 : rows = ocCapCerts_m4) : 0 ≤ C.costK := by
    cases ho : earOpt with
    | none => rcases hCNone ho with h | h <;> (rw [h]; exact hm4_base_nn _ hm4)
    | some _ => rw [hCSome (by simp [ho])]; exact hm4_base_nn _ hm4
  cases ho : earOpt with
  | none =>
    refine ⟨⟨{x}, Finset.singleton_subset_iff.mpr hxP, C, ∅, 1, 0, 0, false,
      fun f hf => Or.inl ⟨x, Finset.mem_singleton_self x, (hNone ho).1 f hf⟩,
      fun _ h => (Finset.notMem_empty _ h).elim,
      fun j hj _ => Finset.mem_singleton.mpr ((hNone ho).2 j hj),
      fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      fun f hf _ j hfj => hNT j (hfj ▸ hf),
      fun f hf c hbf => by
        exfalso
        have h2 : ∃ g ∈ C.faces, D.boundary.owner (dec.startIdx c) ∈ g.val ∧
            D.boundary.owner (ownerStep D (dec.capFaces c + 1) (dec.startIdx c)) ∈ g.val :=
          ⟨f, hf, hbf ▸ dec.backFace_left c, hbf ▸ dec.backFace_right c⟩
        have hrc : dec.capFaces c + 1 = 2 := by rw [hall1 c]
        rcases hBack hB17 (dec.startIdx c) (dec.capFaces c + 1) (Or.inl hrc) h2 with hs | ⟨_, h1s⟩
        · have hap := (hNone ho).2 _ hs
          exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
            (hExcB c _ (hExcArc c ⟨0, by omega⟩) (hap ▸ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D (dec.startIdx c)).1))
        · have hap := (hNone ho).2 _ h1s
          exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
            (hExcB c _ (hExcArc c ⟨1, by rw [hall1 c]; decide⟩) (hap ▸ (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D _).1)),
      by simp, by simp, hCost_nn, by simp, by simp,
      fun _ => Or.inl ⟨rfl, Or.inl ⟨rfl, by rcases hCNone ho with h | h <;> [rw [h]; rw [h]]; exact min_le_left _ _; exact (min_le_right _ _).trans (min_le_left _ _)⟩⟩⟩, rfl, rfl⟩
  | some k =>
    obtain ⟨hkEar, hother_x, hApX, g, hgF, hgne, hgp, hgn⟩ := hSome k ho
    obtain ⟨c, hkc, hpkc, hAc, hstc, hEc⟩ := hear_abs_of_dec1 k hkEar hall1
    have hg_eq : dec.backFace c = g := dp_leaf_backface_eq D hB17 dec hkEar (hall1 c) hstc hEc hgne hgp hgn
    refine ⟨⟨{x}, Finset.singleton_subset_iff.mpr hxP, C, {c}, 1, 1, 0, false,
      fun f hf => by by_cases hfe : f = boundaryEdgeFace D k; exact Or.inr ⟨c, Finset.mem_singleton_self c, by rw [hfe, hEc]; simp⟩; exact Or.inl ⟨x, Finset.mem_singleton_self x, hother_x f hf hfe⟩,
      fun c' hc' => by rw [Finset.mem_singleton.mp hc']; obtain ⟨hkA, hpkA, hfEA⟩ := hEar k hkEar ho
                       exact ⟨by rw [hAc]; intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'; exact hpkA; exact Finset.mem_singleton.mp hu' ▸ hkA,
                              by rw [hEc]; intro f hf; exact Finset.mem_singleton.mp hf ▸ hfEA,
                              hg_eq ▸ hgF⟩,
      fun j hj hno => Finset.mem_singleton.mpr (by rcases hApX j hj with h | rfl | rfl; exact h; exact (hno c (Finset.mem_singleton_self c) hkc).elim; exact (hno c (Finset.mem_singleton_self c) hpkc).elim),
      fun j hj => hApAll j (Finset.mem_singleton.mp hj),
      fun f hf _ j hfj => hNT j (hfj ▸ hf),
      fun f hf c' hbf => by
        rw [Finset.mem_singleton]; by_contra hne
        have h2 : ∃ g' ∈ C.faces, D.boundary.owner (dec.startIdx c') ∈ g'.val ∧
            D.boundary.owner (ownerStep D (dec.capFaces c' + 1) (dec.startIdx c')) ∈ g'.val :=
          ⟨f, hf, hbf ▸ dec.backFace_left c', hbf ▸ dec.backFace_right c'⟩
        have hrc : dec.capFaces c' + 1 = 2 := by rw [hall1 c']
        have hno_in (u : Fin D.B) (hu : u ∈ C.arc) (hu_c' : u ∈ dec.arcEdges c') : False := by
          rcases hApX u hu with hx_eq | rfl | rfl
          · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D x).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp hx).1)
              (by have hsp := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D u
                  have hbf_u : boundaryEdgeFace D u ∈ dec.excisedFaces c' := by
                    rw [dec.arcEdges_eq c'] at hu_c'; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu_c'; exact hExcArc c' t
                  exact hExcB c' _ hbf_u (hx_eq ▸ hsp.1))
          · exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hu_c' hkc
          · exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hu_c' hpkc
        rcases hBack hB17 (dec.startIdx c') (dec.capFaces c' + 1) (Or.inl hrc) h2 with hs | ⟨_, h1s⟩
        · exact hno_in _ hs (by rw [dec.arcEdges_eq c']; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
        · exact hno_in _ h1s (by rw [dec.arcEdges_eq c']; exact Finset.mem_image.mpr ⟨⟨1, by rw [hall1 c']; decide⟩, Finset.mem_univ _, rfl⟩),
      by simp only [Finset.filter_singleton, hall1 c, ↓reduceIte, Finset.card_singleton],
      by simp only [Finset.filter_singleton, hall1 c, show ¬ (1 = 2) by decide, ↓reduceIte, Finset.card_empty],
      hCost_nn, by simp, by simp,
      fun _ => Or.inl ⟨rfl, Or.inr ⟨rfl, by rw [hCSome (by simp [ho])]; exact min_le_left _ _⟩⟩⟩, rfl, rfl⟩

private lemma dp_pkgs_disj_sym (D : RadialStrictVoronoiCover 30 radius)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hBackCard : ∀ (i : Fin nCut), (↑(dec.backFace i) ∩ BoundarySites D).card = 2)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (p1 p2 : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows)
    (hsep : Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v) :
    Disjoint p1.absSet p2.absSet ∧ Disjoint p1.cap.arc p2.cap.arc ∧ Disjoint p1.cap.faces p2.cap.faces := by
  have hD_abs : Disjoint p1.absSet p2.absSet := Finset.disjoint_left.mpr fun c hc1 hc2 => by
    have hf1 := (p1.hAbsCov c hc1).2.2; have hf2 := (p2.hAbsCov c hc2).2.2
    have hnot_exc (q : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows) (c' : Fin nCut) (hc' : c' ∈ q.absSet) : dec.backFace c ∉ dec.excisedFaces c' := fun hm => by
      have h3 : ((dec.backFace c).val ∩ BoundarySites D).card = 3 := by
        rw [Finset.inter_eq_left.mpr (hExcB c' _ hm), (dec.backFace c).card]
      rw [hBackCard c] at h3; omega
    obtain ⟨u1, hu1O, hu1F⟩ := (p1.hOwnFace _ hf1).resolve_right (by rintro ⟨c', hc', hm⟩; exact hnot_exc p1 c' hc' hm)
    obtain ⟨u2, hu2O, hu2F⟩ := (p2.hOwnFace _ hf2).resolve_right (by rintro ⟨c', hc', hm⟩; exact hnot_exc p2 c' hc' hm)
    have hne : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hsep.1 hu1O (h ▸ hu2O)
    exact hsep.2 u1 hu1O u2 hu2O (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (dec.backFace c) hne hu1F hu2F)
  have hD_arc : Disjoint p1.cap.arc p2.cap.arc := Finset.disjoint_left.mpr fun j hj1 hj2 => by
    have hnot_ooo (q : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows) (c : Fin nCut) (hjc : j ∈ dec.arcEdges c)
        (hap : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex D j ∈ q.owners) : False := by
      rw [dec.arcEdges_eq c] at hjc; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hjc
      have hB := hExcB c _ (hExcArc c t) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D _).1
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (q.hOwnersPure hap)).1) hB
    by_cases h1 : ∃ c ∈ p1.absSet, j ∈ dec.arcEdges c
    · obtain ⟨c1, hc1, hjc1⟩ := h1
      by_cases h2 : ∃ c ∈ p2.absSet, j ∈ dec.arcEdges c
      · obtain ⟨c2, hc2, hjc2⟩ := h2
        have heq : c1 = c2 := by by_contra hne; exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hjc1 hjc2
        exact Finset.disjoint_left.mp hD_abs hc1 (heq ▸ hc2)
      · push Not at h2; exact hnot_ooo p2 c1 hjc1 (p2.hArcApex j hj2 h2)
    · push Not at h1
      by_cases h2 : ∃ c ∈ p2.absSet, j ∈ dec.arcEdges c
      · obtain ⟨c2, _, hjc2⟩ := h2; exact hnot_ooo p1 c2 hjc2 (p1.hArcApex j hj1 h1)
      · push Not at h2
        exact Finset.disjoint_left.mp hsep.1 (p1.hArcApex j hj1 h1) (p2.hArcApex j hj2 h2)
  have hD_fac : Disjoint p1.cap.faces p2.cap.faces := Finset.disjoint_left.mpr fun f hf1 hf2 => by
    have hnot_B (q : OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows) (u : Fin D.m) (hu : u ∈ q.owners) (c : Fin nCut) (hm : f ∈ dec.excisedFaces c) (huf : u ∈ f.val) : False :=
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D u).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (q.hOwnersPure hu)).1) (hExcB c f hm huf)
    rcases p1.hOwnFace f hf1 with ⟨u1, hu1O, hu1F⟩ | ⟨c1, hc1, hfc1⟩
    · rcases p2.hOwnFace f hf2 with ⟨u2, hu2O, hu2F⟩ | ⟨c2, _, hfc2⟩
      · have hne : u1 ≠ u2 := fun h => Finset.disjoint_left.mp hsep.1 hu1O (h ▸ hu2O)
        exact hsep.2 u1 hu1O u2 hu2O (DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f hne hu1F hu2F)
      · exact hnot_B p1 u1 hu1O c2 hfc2 hu1F
    · rcases p2.hOwnFace f hf2 with ⟨u2, hu2O, hu2F⟩ | ⟨c2, hc2, hfc2⟩
      · exact hnot_B p2 u2 hu2O c1 hfc1 hu2F
      · have heq : c1 = c2 := by by_contra hne; exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hfc1 hfc2
        exact Finset.disjoint_left.mp hD_abs hc1 (heq ▸ hc2)
  exact ⟨hD_abs, hD_arc, hD_fac⟩

private def checkD1LeafDecRows
    (rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)) : Bool :=
  (match rows.find? (fun r => r.1 == "a2") with
   | none => false
   | some r => decide (r.2.1 = 2 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 1 ∧
       r.2.2.2.2.1 = ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧
       r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false)) &&
  (match rows.find? (fun r => r.1 == "a3") with
   | none => false
   | some r => decide (r.2.1 = 3 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 1 ∧
       r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = ncD2HiK ∧
       r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = false)) &&
  (match rows.find? (fun r => r.1 == "a_e1_3") with
   | none => false
   | some r => decide (r.2.1 = 3 ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = 1 ∧
       r.2.2.2.2.2.1 = ncD2HiK ∧
       r.2.2.2.2.2.2.1 = 0 ∧ r.2.2.2.2.2.2.2.1 = true ∧ r.2.2.2.2.2.2.2.2.1 = 1)) &&
  (match rows.find? (fun r => r.1 == "e1") with
   | none => false
   | some r => decide (r.2.1 = 2 ∧ r.2.2.1 = 1 ∧ r.2.2.2.1 = 0 ∧
       r.2.2.2.2.1 = 1 * ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧
       r.2.2.2.2.2.2.1 = 1 ∧ r.2.2.2.2.2.2.2.1 = false ∧ r.2.2.2.2.2.2.2.2.2.1 = [500000])) &&
  (match rows.find? (fun r => r.1 == "e2") with
   | none => false
   | some r => decide (r.2.1 = 3 ∧ r.2.2.1 = 1 ∧ r.2.2.2.1 = 0 ∧
       r.2.2.2.2.1 = 2 * ncB2 ∧ r.2.2.2.2.2.1 = ocBetaHiK ∧
       r.2.2.2.2.2.2.1 = 1 ∧ r.2.2.2.2.2.2.2.1 = false ∧ r.2.2.2.2.2.2.2.2.2.1 = [500000]))

private theorem checkD1LeafDecRows_all_ok :
    checkD1LeafDecRows ocCapCerts_m4 = true ∧
    checkD1LeafDecRows ocCapCerts_m1 = true ∧
    checkD1LeafDecRows ocCapCerts_p12 = true ∧
    checkD1LeafDecRows ocCapCerts_p32 = true := by
  native_decide

set_option maxHeartbeats 400000 in
private lemma dp_build_allCaps (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (_hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    (haLe1 : attachedLeafCount D ≤ 1) (hc2Le1 : doublePocketCount D ≤ 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (_hNoAE2 : 1 ≤ attachedLeafCount D → 1 ≤ quadCapCount D → False)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hBackCard : ∀ (i : Fin nCut), (↑(dec.backFace i) ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ (i : Fin nCut), ↑(dec.backFace i) ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (_hdich : ((∀ i : Fin nCut, dec.capFaces i = 1) ∧ nCut = singleEarCount D ∧ quadCapCount D = 0 ∧ singleEarCount D ≤ 3 ∧
        ((D.B = 17 ∨ D.B = 19) → singleEarCount D ≤ 2)) ∨
      (D.B = 18 ∧ nCut = 1 ∧ (∀ i : Fin nCut, dec.capFaces i = 2) ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}

    (hleaf_sub_sng : doublePocketCount D = 0 → attachedLeafSites D ⊆ singlePocketSites D)
    (leafPkgs sngPkgs dpPkgs : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows))
    (hLP_len : leafPkgs.length = attachedLeafCount D)
    (hLP_mem : ∀ p ∈ leafPkgs, p.kind = 1 ∧ ∃ x ∈ attachedLeafSites D, p.owners = {x})
    (_hSP_len : sngPkgs.length = singlePocketCount D - attachedLeafCount D)
    (hSP_mem : ∀ p ∈ sngPkgs, p.kind = 0 ∧ ∃ w ∈ singlePocketSites D \ attachedLeafSites D, p.owners = {w})
    (hSP_pw : sngPkgs.Pairwise fun p1 p2 => Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v)
    (hDP_len : dpPkgs.length = doublePocketCount D)
    (hDP_mem : ∀ p ∈ dpPkgs, p.kind = 2 ∧ ∃ e ∈ doublePocketEdges D, p.owners = e)
    (hdec_mk : ∀ c : Fin nCut, ∃ C : OCCap D ln ld bh,
      C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧
      C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2")) :
    ∃ (pkgs : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows))
      (allAbs unabsS : Finset (Fin nCut))
      (decCaps : List (OCCap D ln ld bh))
      (allCaps : List (OCCap D ln ld bh)),
      pkgs = leafPkgs ++ sngPkgs ++ dpPkgs ∧
      allAbs = pkgs.foldr (fun p s => p.absSet ∪ s) ∅ ∧
      unabsS = Finset.univ \ allAbs ∧
      allCaps = pkgs.map OwnerCapPkg.cap ++ decCaps ∧
      pkgs.Pairwise (fun p1 p2 => Disjoint p1.absSet p2.absSet ∧ Disjoint p1.cap.arc p2.cap.arc ∧ Disjoint p1.cap.faces p2.cap.faces) ∧
      decCaps.length = unabsS.card ∧
      (∀ C ∈ decCaps, ∃ c ∈ unabsS, C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧ C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2")) ∧
      allCaps.Pairwise (fun c1 c2 => Disjoint c1.arc c2.arc) ∧
      allCaps.Pairwise (fun c1 c2 => Disjoint c1.faces c2.faces) ∧
      (∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k →
        k ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ ∧
        DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅) ∧
      (∀ k : Fin D.B, k ∉ allCaps.foldr (fun c s => c.arc ∪ s) ∅ →
        boundaryEdgeFace D k ∉ allCaps.foldr (fun c s => c.faces ∪ s) ∅) := by
  have hExc_mem_arc (c : Fin nCut) {j : Fin D.B} (hj : boundaryEdgeFace D j ∈ dec.excisedFaces c) :
      j ∈ dec.arcEdges c := dp_exc_mem_arc D hT hB17 dec hExcArc hcf_le2 c hj
  have hback_ne_bef (c : Fin nCut) (j : Fin D.B) : dec.backFace c ≠ boundaryEdgeFace D j :=
    dp_back_ne_bef D hB17 dec hBackSOO hcf_le2 c j
  let pkgs := leafPkgs ++ sngPkgs ++ dpPkgs
  have hsng_no_adj (w : Fin D.m) (hw : w ∈ singlePocketSites D) (u : Fin D.m) (hu : u ∈ pureShellSites D) :
      ¬ VoronoiAdjacent D.center w u := (Finset.mem_filter.mp hw).2 u hu
  have hpw_leaf : leafPkgs.Pairwise fun p1 p2 => Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    have : leafPkgs.length ≤ 1 := hLP_len ▸ haLe1
    cases hL : leafPkgs with
    | nil => simp
    | cons a rest => cases rest with
      | nil => simp
      | cons _ _ => rw [hL] at this; simp at this
  have hpw_dp : dpPkgs.Pairwise fun p1 p2 => Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    have : dpPkgs.length ≤ 1 := hDP_len ▸ hc2Le1
    cases hL : dpPkgs with
    | nil => simp
    | cons a rest => cases rest with
      | nil => simp
      | cons _ _ => rw [hL] at this; simp at this
  have hcross_ls : ∀ p1 ∈ leafPkgs, ∀ p2 ∈ sngPkgs,
      Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    intro p1 h1 p2 h2
    obtain ⟨_, x, hx, hO1⟩ := hLP_mem p1 h1
    obtain ⟨_, w, hw, hO2⟩ := hSP_mem p2 h2
    have hc2 : doublePocketCount D = 0 := by by_contra hne; exact hNoAC2 (Finset.card_pos.mpr ⟨x, hx⟩) (Nat.pos_of_ne_zero hne)
    have hx_s : x ∈ singlePocketSites D := hleaf_sub_sng hc2 hx
    have hxw : x ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hx)
    rw [hO1, hO2]
    exact ⟨Finset.disjoint_singleton.mpr hxw, fun u hu v hv => by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact hsng_no_adj x hx_s w (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).1⟩
  have hcross_ld : ∀ p1 ∈ leafPkgs, ∀ p2 ∈ dpPkgs,
      Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    intro p1 h1 p2 h2
    obtain ⟨_, x, hx, _⟩ := hLP_mem p1 h1
    obtain ⟨_, e, he, _⟩ := hDP_mem p2 h2
    exact (hNoAC2 (Finset.card_pos.mpr ⟨x, hx⟩) (Finset.card_pos.mpr ⟨e, he⟩)).elim
  have hcross_sd : ∀ p1 ∈ sngPkgs, ∀ p2 ∈ dpPkgs,
      Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    intro p1 h1 p2 h2
    obtain ⟨_, w, hw, hO1⟩ := hSP_mem p1 h1
    obtain ⟨_, e, he, hO2⟩ := hDP_mem p2 h2
    have hwS := (Finset.mem_sdiff.mp hw).1
    obtain ⟨hmemE, p1', p2', hp1', hp2', _, he_eq, _, _⟩ := Finset.mem_filter.mp he
    have h12 := (DiskCovering.Geometry.UnitDiskVoronoi.pair_mem_voronoiEdges_iff D.center p1' p2').mp (he_eq ▸ hmemE)
    rw [hO1, hO2]
    refine ⟨Finset.disjoint_left.mpr fun u hu hup => ?_, fun u hu v hv => ?_⟩
    · rw [Finset.mem_singleton.mp hu] at hup; rw [he_eq] at hup
      rcases Finset.mem_insert.mp hup with h' | h'
      · rw [h'] at hwS; exact hsng_no_adj p1' hwS p2' hp2' h12
      · rw [Finset.mem_singleton.mp h'] at hwS; exact hsng_no_adj p2' hwS p1' hp1' h12.symm
    · rw [Finset.mem_singleton.mp hu]; rw [he_eq] at hv
      rcases Finset.mem_insert.mp hv with hv' | h'
      · rw [hv']; exact hsng_no_adj w hwS p1' hp1'
      · rw [Finset.mem_singleton.mp h']; exact hsng_no_adj w hwS p2' hp2'
  have hpkgs_sep : pkgs.Pairwise fun p1 p2 =>
      Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v := by
    rw [show pkgs = leafPkgs ++ (sngPkgs ++ dpPkgs) by simp [pkgs, List.append_assoc]]
    refine List.pairwise_append.mpr ⟨hpw_leaf, List.pairwise_append.mpr ⟨hSP_pw, hpw_dp, hcross_sd⟩, fun p1 h1 p2 h2 => ?_⟩
    rcases List.mem_append.mp h2 with h2s | h2d
    · exact hcross_ls p1 h1 p2 h2s
    · exact hcross_ld p1 h1 p2 h2d
  have hpkgs_pw : pkgs.Pairwise fun p1 p2 => Disjoint p1.absSet p2.absSet ∧ Disjoint p1.cap.arc p2.cap.arc ∧ Disjoint p1.cap.faces p2.cap.faces :=
    hpkgs_sep.imp fun h => dp_pkgs_disj_sym D dec hExcArc hExcB hBackCard _ _ h
  let allAbs : Finset (Fin nCut) := pkgs.foldr (fun p s => p.absSet ∪ s) ∅
  have hmem_allAbs {c : Fin nCut} : c ∈ allAbs ↔ ∃ p ∈ pkgs, c ∈ p.absSet := by
    have : ∀ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows), c ∈ L.foldr (fun p s => p.absSet ∪ s) ∅ ↔ ∃ p ∈ L, c ∈ p.absSet := by
      intro L; induction L with
      | nil => simp
      | cons a rest ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
                          constructor
                          · rintro (h | ⟨p, hp, hc⟩); exact ⟨a, Or.inl rfl, h⟩; exact ⟨p, Or.inr hp, hc⟩
                          · rintro ⟨p, rfl | hp, hc⟩; exact Or.inl hc; exact Or.inr ⟨p, hp, hc⟩
    exact this pkgs
  let unabsS : Finset (Fin nCut) := Finset.univ \ allAbs
  obtain ⟨decCaps, hDC_len, hDC_arc_pw, hDC_fac_pw, hDC_mem, hDC_inv⟩ :
      ∃ DC : List (OCCap D ln ld bh),
        DC.length = unabsS.card ∧
        DC.Pairwise (fun c1 c2 => Disjoint c1.arc c2.arc) ∧
        DC.Pairwise (fun c1 c2 => Disjoint c1.faces c2.faces) ∧
        (∀ c ∈ unabsS, ∃ C ∈ DC, C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧ C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2")) ∧
        (∀ C ∈ DC, ∃ c ∈ unabsS, C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧ C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2")) := by
    let DC := unabsS.toList.attach.map fun ⟨c, _⟩ => (hdec_mk c).choose
    refine ⟨DC, by simp [DC], ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_map.mpr (unabsS.nodup_toList.attach.imp_of_mem ?_)
      rintro ⟨c1, _⟩ ⟨c2, _⟩ _ _ hne
      rw [(hdec_mk c1).choose_spec.1, (hdec_mk c2).choose_spec.1]
      exact dec.arcEdges_disj (fun h => hne (Subtype.ext h))
    · refine List.pairwise_map.mpr (unabsS.nodup_toList.attach.imp_of_mem ?_)
      rintro ⟨c1, _⟩ ⟨c2, _⟩ _ _ hne
      have hne' : c1 ≠ c2 := fun h => hne (Subtype.ext h)
      rw [(hdec_mk c1).choose_spec.2.1, (hdec_mk c2).choose_spec.2.1]
      refine Finset.disjoint_left.mpr fun f h1 h2 => ?_
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with heq | h2'
      · exact hne' (dec.backFace_inj heq)
      · have h3 : ((dec.backFace c1).val ∩ BoundarySites D).card = 3 := by rw [Finset.inter_eq_left.mpr (hExcB c2 _ h2'), (dec.backFace c1).card]
        rw [hBackCard c1] at h3; omega
      · have h3 : ((dec.backFace c2).val ∩ BoundarySites D).card = 3 := by rw [Finset.inter_eq_left.mpr (hExcB c1 _ (heq ▸ h1')), (dec.backFace c2).card]
        rw [hBackCard c2] at h3; omega
      · exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne') h1' h2'
    · intro c hc; exact ⟨(hdec_mk c).choose, List.mem_map.mpr ⟨⟨c, Finset.mem_toList.mpr hc⟩, List.mem_attach _ _, rfl⟩, (hdec_mk c).choose_spec⟩
    · intro C hC; obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hC; exact ⟨c, Finset.mem_toList.mp hc, (hdec_mk c).choose_spec⟩
  let allCaps : List (OCCap D ln ld bh) := pkgs.map OwnerCapPkg.cap ++ decCaps
  have hcross_pd_arc : ∀ c1 ∈ pkgs.map OwnerCapPkg.cap, ∀ c2 ∈ decCaps, Disjoint c1.arc c2.arc := by
    intro c1 h1 c2 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    obtain ⟨c, hcU, hca_eq, _, _⟩ := hDC_inv c2 h2
    have hc_not : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
    rw [hca_eq]
    refine Finset.disjoint_left.mpr fun j hjp hjc => ?_
    by_cases hca : ∃ c' ∈ p.absSet, j ∈ dec.arcEdges c'
    · obtain ⟨c', hc', hjc'⟩ := hca
      have heq : c' = c := by by_contra hne; exact Finset.disjoint_left.mp (dec.arcEdges_disj hne) hjc' hjc
      exact hc_not (hmem_allAbs.mpr ⟨p, hp, heq ▸ hc'⟩)
    · push Not at hca
      have hap := p.hArcApex j hjp hca
      rw [dec.arcEdges_eq c] at hjc; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hjc
      exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D _).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (p.hOwnersPure hap)).1)
        (hExcB c _ (hExcArc c t) (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryEdgeApex_spec D _).1)
  have hcross_pd_fac : ∀ c1 ∈ pkgs.map OwnerCapPkg.cap, ∀ c2 ∈ decCaps, Disjoint c1.faces c2.faces := by
    intro c1 h1 c2 h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
    obtain ⟨c, hcU, _, hcf_eq, _⟩ := hDC_inv c2 h2
    have hc_not : c ∉ allAbs := (Finset.mem_sdiff.mp hcU).2
    rw [hcf_eq]
    refine Finset.disjoint_left.mpr fun f hfp hfc => ?_
    rcases Finset.mem_insert.mp hfc with rfl | hfexc
    · exact hc_not (hmem_allAbs.mpr ⟨p, hp, p.hBackAbs _ hfp c rfl⟩)
    · rcases p.hOwnFace f hfp with ⟨u, huO, huF⟩ | ⟨c', hc', hfc'⟩
      · exact (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D u).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_subset_interior D (Finset.mem_filter.mp (p.hOwnersPure huO)).1) (hExcB c f hfexc huF)
      · have heq : c' = c := by by_contra hne; exact Finset.disjoint_left.mp (dec.excisedFaces_disj hne) hfc' hfexc
        exact hc_not (hmem_allAbs.mpr ⟨p, hp, heq ▸ hc'⟩)
  have hpwArc : allCaps.Pairwise fun c1 c2 => Disjoint c1.arc c2.arc :=
    List.pairwise_append.mpr ⟨List.pairwise_map.mpr (hpkgs_pw.imp fun h => h.2.1), hDC_arc_pw, hcross_pd_arc⟩
  have hpwFac : allCaps.Pairwise fun c1 c2 => Disjoint c1.faces c2.faces :=
    List.pairwise_append.mpr ⟨List.pairwise_map.mpr (hpkgs_pw.imp fun h => h.2.2), hDC_fac_pw, hcross_pd_fac⟩
  have hmemA {j : Fin D.B} : j ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ ↔ ∃ c ∈ allCaps, j ∈ c.arc := by
    have : ∀ L : List (OCCap D ln ld bh), j ∈ L.foldr (fun c s => c.arc ∪ s) ∅ ↔ ∃ c ∈ L, j ∈ c.arc := by
      intro L; induction L with
      | nil => simp
      | cons a r ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; constructor
                       · rintro (h | ⟨c, hc, hj⟩); exact ⟨a, Or.inl rfl, h⟩; exact ⟨c, Or.inr hc, hj⟩
                       · rintro ⟨c, rfl | hc, hj⟩; exact Or.inl hj; exact Or.inr ⟨c, hc, hj⟩
    exact this allCaps
  have hmemF {f : D.Face} : f ∈ allCaps.foldr (fun c s => c.faces ∪ s) ∅ ↔ ∃ c ∈ allCaps, f ∈ c.faces := by
    have : ∀ L : List (OCCap D ln ld bh), f ∈ L.foldr (fun c s => c.faces ∪ s) ∅ ↔ ∃ c ∈ L, f ∈ c.faces := by
      intro L; induction L with
      | nil => simp
      | cons a r ih => simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]; constructor
                       · rintro (h | ⟨c, hc, hf⟩); exact ⟨a, Or.inl rfl, h⟩; exact ⟨c, Or.inr hc, hf⟩
                       · rintro ⟨c, rfl | hc, hf⟩; exact Or.inl hf; exact Or.inr ⟨c, hc, hf⟩
    exact this allCaps
  have hooo_cov (j : Fin D.B) (hj : j ∈ oooBoundaryEdges D) : j ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ := by
    rw [← hAllOOO] at hj; obtain ⟨c, _, hjc⟩ := Finset.mem_biUnion.mp hj
    rw [hmemA]; by_cases hc : c ∈ allAbs
    · obtain ⟨p, hp, hcp⟩ := hmem_allAbs.mp hc
      exact ⟨p.cap, List.mem_append_left _ (List.mem_map_of_mem hp), (p.hAbsCov c hcp).1 hjc⟩
    · have hmU : c ∈ unabsS := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc⟩
      obtain ⟨C, hCM, hCa, _, _⟩ := hDC_mem c hmU
      exact ⟨C, List.mem_append_right _ hCM, hCa ▸ hjc⟩
  have hCovEars : ∀ k : Fin D.B, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.isRawOOOEars D k →
      k ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ ∧
      DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryPrev D k ∈ allCaps.foldr (fun c s => c.arc ∪ s) ∅ := fun k hk =>
    ⟨hooo_cov k (rawEar_edges_mem_ooo D hk).1, hooo_cov _ (rawEar_edges_mem_ooo D hk).2⟩
  have hNoTouch : ∀ k : Fin D.B, k ∉ allCaps.foldr (fun c s => c.arc ∪ s) ∅ →
      boundaryEdgeFace D k ∉ allCaps.foldr (fun c s => c.faces ∪ s) ∅ := fun k hkn hfin => by
    obtain ⟨C, hCM, hfk⟩ := hmemF.mp hfin
    rcases List.mem_append.mp hCM with hCp | hCd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hCp
      by_cases hex : ∃ c ∈ p.absSet, boundaryEdgeFace D k ∈ dec.excisedFaces c
      · obtain ⟨c, hcp, hfc⟩ := hex
        exact hkn (hmemA.mpr ⟨p.cap, List.mem_append_left _ (List.mem_map_of_mem hp), (p.hAbsCov c hcp).1 (hExc_mem_arc c hfc)⟩)
      · push Not at hex
        exact hkn (hmemA.mpr ⟨p.cap, List.mem_append_left _ (List.mem_map_of_mem hp), p.hNoExcTouch _ hfk hex k rfl⟩)
    · obtain ⟨c, _, hCa, hCf, _⟩ := hDC_inv C hCd
      rw [hCf] at hfk
      rcases Finset.mem_insert.mp hfk with hbf | hfc
      · exact hback_ne_bef c k hbf.symm
      · exact hkn (hmemA.mpr ⟨C, hCM, hCa ▸ hExc_mem_arc c hfc⟩)
  exact ⟨pkgs, allAbs, unabsS, decCaps, allCaps, rfl, rfl, rfl, rfl, hpkgs_pw, hDC_len, hDC_inv, hpwArc, hpwFac, hCovEars, hNoTouch⟩

set_option maxHeartbeats 400000 in
private lemma dp_finish_from_opaque (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hk5 : 5 ≤ siteDegree D v₀)
    (haLe1 : attachedLeafCount D ≤ 1) (hc2Le1 : doublePocketCount D ≤ 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (hNoAE2 : 1 ≤ attachedLeafCount D → 1 ≤ quadCapCount D → False)
    {nCut kSum : ℕ} (dec : DiskCovering.N30.Lower.Residual.Frontend.Realization.OOOCapDecomposition D nCut kSum)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ (i : Fin nCut) (t : Fin (dec.capFaces i + 1)), boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hExcB : ∀ (i : Fin nCut), ∀ f ∈ dec.excisedFaces i, ↑f ⊆ BoundarySites D)
    (hBackCard : ∀ (i : Fin nCut), (↑(dec.backFace i) ∩ BoundarySites D).card = 2)
    (hBackSOO : ∀ (i : Fin nCut), ↑(dec.backFace i) ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i), D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))})
    (hcf_le2 : ∀ i : Fin nCut, dec.capFaces i ≤ 2)
    (hdich : ((∀ i : Fin nCut, dec.capFaces i = 1) ∧ nCut = singleEarCount D ∧ quadCapCount D = 0 ∧ singleEarCount D ≤ 3 ∧
        ((D.B = 17 ∨ D.B = 19) → singleEarCount D ≤ 2)) ∨
      (D.B = 18 ∧ nCut = 1 ∧ (∀ i : Fin nCut, dec.capFaces i = 2) ∧ singleEarCount D = 0 ∧ quadCapCount D = 1))
    (hB18_of_hit : (quadCapCount D = 1 ∨ singleEarCount D = 3) → D.B = 18)
    {ln ld bh : Int} (hld : 0 < ld)
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hm4_ln : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000)
    (hm4_base_nn : ∀ name : String, rows = ocCapCerts_m4 → 0 ≤ capCostOf rows name)
    {T : BTree}
    (hBT_ok : checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true)
    (hsp_ok : btreeSplitsLePi T = true)
    (hlt : bgK D.B ln ld bh < minCapCostDP rows (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (singlePocketCount D - attachedLeafCount D) (doublePocketCount D) false +
      starDeficitK (siteDegree D v₀))
    (hleaf_sub_sng : doublePocketCount D = 0 → attachedLeafSites D ⊆ singlePocketSites D)
    (leafPkgs sngPkgs dpPkgs : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows))
    (hLP_len : leafPkgs.length = attachedLeafCount D)
    (hLP_mem : ∀ p ∈ leafPkgs, p.kind = 1 ∧ ∃ x ∈ attachedLeafSites D, p.owners = {x})
    (hSP_len : sngPkgs.length = singlePocketCount D - attachedLeafCount D)
    (hSP_mem : ∀ p ∈ sngPkgs, p.kind = 0 ∧ ∃ w ∈ singlePocketSites D \ attachedLeafSites D, p.owners = {w})
    (hSP_pw : sngPkgs.Pairwise fun p1 p2 => Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v)
    (hDP_len : dpPkgs.length = doublePocketCount D)
    (hDP_mem : ∀ p ∈ dpPkgs, p.kind = 2 ∧ ∃ e ∈ doublePocketEdges D, p.owners = e)
    (hdec_mk : ∀ c : Fin nCut, ∃ C : OCCap D ln ld bh,
      C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧
      C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2")) :
    False := by
  obtain ⟨pkgs, allAbs, unabsS, decCaps, allCaps, hpkgs_eq, hallAbs_eq, hunabs_eq, hallCaps_eq,
      hpkgs_pw, hDC_len, hDC_inv, hpwArc, hpwFac, hCovEars, hNoTouch⟩ :=
    dp_build_allCaps D hT hm30 hB17 haLe1 hc2Le1 hNoAC2 hNoAE2 dec hAllOOO hExcArc hExcB
      hBackCard hBackSOO hcf_le2 hdich hleaf_sub_sng
      leafPkgs sngPkgs dpPkgs hLP_len hLP_mem hSP_len hSP_mem hSP_pw hDP_len hDP_mem hdec_mk
  have hpkgs_rw : pkgs = leafPkgs ++ sngPkgs ++ dpPkgs := hpkgs_eq
  have hClear : bgK D.B ln ld bh < (allCaps.map OCCap.costK).sum + starDeficitK (siteDegree D v₀) := by
    by_cases hhit : ∃ p ∈ pkgs, p.hitM4 = true
    · obtain ⟨ph, hph, hhM4⟩ := hhit
      obtain ⟨hm4, hbig⟩ := ph.hHit hhM4
      obtain ⟨rfl, rfl, rfl⟩ := hm4_ln hm4
      have hB18 : D.B = 18 := hB18_of_hit (by
        rcases ph.hHitOk hhM4 with hq1 | he3
        · rcases hdich with ⟨h1, _, _, _, _⟩ | ⟨_, _, _, _, he2_1⟩
          · exfalso
            have h0 : ph.qw = 0 := by
              rw [ph.hQwEq]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h1 c; omega)
            omega
          · exact Or.inl he2_1
        · rcases hdich with ⟨_, hn, _, hle3, _⟩ | ⟨_, _, h2, _, _⟩
          · right
            have hle : 3 ≤ nCut := by
              rw [← he3, ph.hEwEq]
              exact (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_fin])
            omega
          · exfalso
            have h0 : ph.ew = 0 := by
              rw [ph.hEwEq]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := h2 c; omega)
            omega)
      have hrest_nn : 0 ≤ (allCaps.map OCCap.costK).sum - ph.cap.costK := by
        have hph_mem : ph.cap ∈ allCaps := hallCaps_eq ▸ List.mem_append_left _ (List.mem_map_of_mem hph)
        have hsplit : ph.cap.costK ≤ (allCaps.map OCCap.costK).sum := by
          have hall_nn : ∀ x ∈ allCaps.map OCCap.costK, 0 ≤ x := fun x hx => by
            obtain ⟨C, hCM, rfl⟩ := List.mem_map.mp hx
            rcases List.mem_append.mp (hallCaps_eq ▸ hCM) with h1 | h2
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1; exact p.hCostNN hm4
            · obtain ⟨_, _, _, _, hck⟩ := hDC_inv C h2; rw [hck]; exact hm4_base_nn _ hm4
          exact List.single_le_sum hall_nn _ (List.mem_map_of_mem hph_mem)
        linarith only [hsplit]
      have hk29 : siteDegree D v₀ ≤ 29 := by
        have hsub : DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀ ⊆ Finset.univ.erase v₀ := fun s hs =>
          Finset.mem_erase.mpr ⟨(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hs).1.symm, Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_fin] at hc
        change siteDegree D v₀ ≤ D.m - 1 at hc; omega
      have hsd : -1000 ≤ starDeficitK (siteDegree D v₀) := by
        have hmem : siteDegree D v₀ - 5 ∈ List.range 25 := List.mem_range.mpr (by omega)
        have hh := List.all_eq_true.mp checkM1M2AtM4_ok.2.2.2.1 _ hmem
        simpa [show siteDegree D v₀ - 5 + 5 = siteDegree D v₀ by omega] using hh
      rw [hB18]; linarith only [hbig, hrest_nn, hsd]
    · push Not at hhit
      have habs_sum (val : ℕ) :
          (pkgs.map fun p => (p.absSet.filter fun c => dec.capFaces c = val).card).sum +
          (unabsS.filter fun c => dec.capFaces c = val).card =
          (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = val).card := by
        have hsum_pw : ∀ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows),
            L.Pairwise (fun a b => Disjoint a.absSet b.absSet) →
            (L.map fun p => (p.absSet.filter fun c => dec.capFaces c = val).card).sum =
            ((L.foldr (fun p s => p.absSet ∪ s) (∅ : Finset (Fin nCut))).filter fun c => dec.capFaces c = val).card := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a rest ih =>
            intro hpw; obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hpw
            simp only [List.map_cons, List.sum_cons]
            change _ + _ = ((a.absSet ∪ rest.foldr (fun p s => p.absSet ∪ s) (∅ : Finset (Fin nCut))).filter fun c => dec.capFaces c = val).card
            rw [Finset.filter_union]
            have hdisj : Disjoint (a.absSet.filter fun c => dec.capFaces c = val)
                ((rest.foldr (fun p s => p.absSet ∪ s) (∅ : Finset (Fin nCut))).filter fun c => dec.capFaces c = val) :=
              Finset.disjoint_left.mpr fun c h1 h2 => by
                have hc1 := (Finset.mem_filter.mp h1).1
                have hc2 := (Finset.mem_filter.mp h2).1
                have hex : ∃ p ∈ rest, c ∈ p.absSet := by
                  have hmem_f : ∀ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows),
                      c ∈ L.foldr (fun p s => p.absSet ∪ s) (∅ : Finset (Fin nCut)) → ∃ p ∈ L, c ∈ p.absSet := fun L => by
                    induction L with
                    | nil => simp
                    | cons b br ihr =>
                      simp only [List.foldr_cons, Finset.mem_union]
                      rintro (h | h)
                      · exact ⟨b, List.mem_cons_self .., h⟩
                      · obtain ⟨p, hp, hcp⟩ := ihr h; exact ⟨p, List.mem_cons_of_mem b hp, hcp⟩
                  exact hmem_f rest hc2
                obtain ⟨p, hp, hcp⟩ := hex
                exact Finset.disjoint_left.mp (hhd p hp) hc1 hcp
            rw [Finset.card_union_of_disjoint hdisj, ih htl]
        rw [hsum_pw pkgs (hpkgs_pw.imp fun h => h.1), ← hallAbs_eq]
        have hd : Disjoint (allAbs.filter fun c => dec.capFaces c = val) (unabsS.filter fun c => dec.capFaces c = val) :=
          Finset.disjoint_left.mpr fun c h1 h2 => (Finset.mem_sdiff.mp (hunabs_eq ▸ (Finset.mem_filter.mp h2).1)).2 (Finset.mem_filter.mp h1).1
        rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_union, hunabs_eq, Finset.union_sdiff_of_subset (Finset.subset_univ allAbs)]
      have hlen (L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows)) (kk : Fin 3) :
          ((L.map fun p => (p.kind, p.ew, p.cap.costK)).filter fun it => it.1 == kk).length =
          (L.filter fun p => p.kind == kk).length := by
        induction L with
        | nil => simp
        | cons a r ih => simp only [List.map_cons, List.filter_cons]; split_ifs <;> simp [ih]
      have hcnt_pkgs (k : Fin 3) : ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).filter fun it => it.1 == k).length =
          match k with | ⟨0, _⟩ => singlePocketCount D - attachedLeafCount D | ⟨1, _⟩ => attachedLeafCount D | ⟨2, _⟩ => doublePocketCount D := by
        rw [hlen]
        have hf_eq {L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows)} (hv : Fin 3) (kk : Fin 3) (h : ∀ p ∈ L, p.kind = hv) :
            (L.filter fun p => p.kind == kk).length = if hv = kk then L.length else 0 := by
          induction L with
          | nil => simp
          | cons a r ih =>
            have ha := h a (List.mem_cons_self ..)
            have hr := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
            by_cases hvk : hv = kk <;> simp [ha, hvk, hr]
        simp only [hpkgs_rw, List.filter_append, List.length_append,
          hf_eq 1 k (fun p hp => (hLP_mem p hp).1),
          hf_eq 0 k (fun p hp => (hSP_mem p hp).1),
          hf_eq 2 k (fun p hp => (hDP_mem p hp).1)]
        rcases k with ⟨kv, hkv⟩; interval_cases kv <;> simp [hLP_len, hSP_len, hDP_len]
      have hcap_sum_eq : (allCaps.map OCCap.costK).sum =
          (pkgs.map fun p => p.cap.costK).sum + (decCaps.map OCCap.costK).sum := by
        simp [hallCaps_eq, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [minCapCostDP_false_eq] at hlt
      rcases hdich with ⟨hall1, hn_eq, hq0_eq, _, _⟩ | ⟨_, hn1, hall2, he1_0, he2_1⟩
      · simp only [hq0_eq, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hlt
        have hsum_ew : (unabsS.filter fun c => dec.capFaces c = 1).card +
            ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.1).sum = singleEarCount D := by
          have hs := habs_sum 1
          have hfu : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card = singleEarCount D := by
            rw [Finset.filter_eq_self.mpr fun c _ => hall1 c, Finset.card_fin, hn_eq]
          have hmp : (pkgs.map fun p => (p.absSet.filter fun c => dec.capFaces c = 1).card).sum =
              ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.1).sum := by
            simp only [List.map_map]; congr 1; exact List.map_congr_left fun p _ => p.hEwEq.symm
          rw [hfu, hmp] at hs; omega
        have hdec_cost : (decCaps.map OCCap.costK).sum = ((unabsS.filter fun c => dec.capFaces c = 1).card : Int) * capCostOf rows "e1" := by
          have h1 : ∀ C ∈ decCaps, C.costK = capCostOf rows "e1" := fun C hC => by
            obtain ⟨ci, _, _, _, hck⟩ := hDC_inv C hC; rw [hck, hall1 ci]; simp
          have hlen_d : decCaps.length = (unabsS.filter fun c => dec.capFaces c = 1).card := by
            rw [Finset.filter_eq_self.mpr fun c _ => hall1 c, hDC_len]
          calc (decCaps.map OCCap.costK).sum = (decCaps.map fun _ => capCostOf rows "e1").sum := by
                congr 1; exact List.map_congr_left h1
            _ = (decCaps.length : Int) * capCostOf rows "e1" := by
                have hrep : ∀ L : List (OCCap D ln ld bh), (L.map fun _ => capCostOf rows "e1").sum = (L.length : Int) * capCostOf rows "e1" := fun L => by
                  induction L with | nil => simp | cons _ _ ih => simp; ring
                exact hrep decCaps
            _ = _ := by rw [hlen_d]
        have hit_ok : ∀ it ∈ pkgs.map fun p => (p.kind, p.ew, p.cap.costK), dpItemOk rows it := by
          intro it hit; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
          have hqw0 : p.qw = 0 := by rw [p.hQwEq]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := hall1 c; omega)
          rcases p.hDP (Bool.eq_false_iff.mpr (hhit p hp)) with ⟨_, hok⟩ | ⟨_, _, hq1, _⟩ | ⟨_, _, hq1, _⟩
          · exact hok
          · omega
          · omega
        have hdp := dpGo_le_items rows (unabsS.filter fun c => dec.capFaces c = 1).card
          (pkgs.map fun p => (p.kind, p.ew, p.cap.costK)) hit_ok
        rw [hcnt_pkgs 0, hcnt_pkgs 1, hcnt_pkgs 2, hsum_ew] at hdp
        have hcost_p : ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.2).sum =
            (pkgs.map fun p => p.cap.costK).sum := by simp [List.map_map, Function.comp_def]
        rw [hcost_p] at hdp; rw [hcap_sum_eq, hdec_cost]
        dsimp only at hdp hlt
        linarith only [hlt, hdp]
      · have ha0 : attachedLeafCount D = 0 := by by_contra hne; exact hNoAE2 (Nat.pos_of_ne_zero hne) (by omega)
        simp only [he2_1, he1_0, ha0, show ((1 : Nat) == 1) = true by decide, ↓reduceIte] at hlt
        have hqsum := habs_sum 2
        have hq1_tot : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 2).card = 1 := by
          rw [Finset.filter_eq_self.mpr fun c _ => hall2 c, Finset.card_fin, hn1]
        rw [hq1_tot] at hqsum
        have hew0_all : ∀ p ∈ pkgs, p.ew = 0 := fun p _ => by
          rw [p.hEwEq]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ => by have := hall2 c; omega)
        by_cases hu1 : (unabsS.filter fun c => dec.capFaces c = 2).card = 1
        · have hdec_c : (decCaps.map OCCap.costK).sum = capCostOf rows "e2" := by
            have h1 : ∀ C ∈ decCaps, C.costK = capCostOf rows "e2" := fun C hC => by
              obtain ⟨ci, _, _, _, hck⟩ := hDC_inv C hC; rw [hck, hall2 ci]; simp
            have hlen_d : decCaps.length = 1 := by
              rw [Finset.filter_eq_self.mpr fun c _ => hall2 c] at hu1; rw [hDC_len]; exact hu1
            cases hL : decCaps with
            | nil => rw [hL] at hlen_d; simp at hlen_d
            | cons a r =>
              cases r with
              | nil => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; exact h1 a (by rw [hL]; simp)
              | cons _ _ => rw [hL] at hlen_d; simp at hlen_d
          have hbase := dpGo_le_items rows 0 (pkgs.map fun p => (p.kind, p.ew, p.cap.costK)) (fun it hit => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
            have hq0 : p.qw = 0 := by
              have hle : p.qw ≤ (pkgs.map fun q => (q.absSet.filter fun c => dec.capFaces c = 2).card).sum := by
                rw [p.hQwEq]; exact List.le_sum_of_mem (List.mem_map_of_mem hp)
              omega
            rcases p.hDP (Bool.eq_false_iff.mpr (hhit p hp)) with ⟨_, hok⟩ | ⟨_, _, hq1, _⟩ | ⟨_, _, hq1, _⟩
            · exact hok
            · omega
            · omega)
          have hsum0 : ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.1).sum = 0 :=
            List.sum_eq_zero fun x hx => by obtain ⟨it, hm, rfl⟩ := List.mem_map.mp hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hew0_all p hp
          rw [hcnt_pkgs 0, hcnt_pkgs 1, hcnt_pkgs 2, ha0, hsum0, zero_add] at hbase
          have hcp : ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.2).sum = (pkgs.map fun p => p.cap.costK).sum := by simp [List.map_map, Function.comp_def]
          rw [hcp] at hbase; rw [hcap_sum_eq, hdec_c]
          have hle_b0 : (let c := capCostOf rows; let c1e2 := min (c "c1_e2_3") (min (c "c1_e2_4") (c "c1_e2_5")); let c2e2 := min (min (c "c2_e2_3") (c "c2_e2_4")) (min (c "c2_e2_5") (c "c2_e2_6"));
              let b0 := c "e2" + dpGo rows (singlePocketCount D) 0 (doublePocketCount D) 0 0;
              let b1 := if singlePocketCount D > 0 then min b0 (c1e2 + dpGo rows (singlePocketCount D - 1) 0 (doublePocketCount D) 0 0) else b0;
              if doublePocketCount D > 0 then min b1 (c2e2 + dpGo rows (singlePocketCount D) 0 (doublePocketCount D - 1) 0 0) else b1) ≤
              capCostOf rows "e2" + dpGo rows (singlePocketCount D) 0 (doublePocketCount D) 0 0 := by
            dsimp only
            by_cases h1 : 0 < singlePocketCount D <;> by_cases h2 : 0 < doublePocketCount D <;> simp [h1, h2]
          simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add] at hbase hlt
          dsimp only at hbase hlt hle_b0
          linarith only [hlt, hbase, hle_b0]
        · have hu0 : (unabsS.filter fun c => dec.capFaces c = 2).card = 0 := by omega
          have hdec_nil : decCaps = [] := by
            rw [Finset.filter_eq_self.mpr fun c _ => hall2 c] at hu0
            rw [← List.length_eq_zero_iff, hDC_len]; exact hu0
          have hex_q : ∃ p ∈ pkgs, p.qw = 1 := by
            have hsum1 : (pkgs.map fun p => (p.absSet.filter fun c => dec.capFaces c = 2).card).sum = 1 := by omega
            by_contra hno; push Not at hno
            have h0 : (pkgs.map fun p => (p.absSet.filter fun c => dec.capFaces c = 2).card).sum = 0 :=
              List.sum_eq_zero fun x hx => by
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                have hle : p.qw ≤ 1 := by rw [p.hQwEq]; exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (by rw [hq1_tot])
                have hne := hno p hp; rw [← p.hQwEq]; omega
            omega
          obtain ⟨pq, hpq, hpq1⟩ := hex_q
          have hpw_abs : pkgs.Pairwise (fun a b => Disjoint a.absSet b.absSet) := hpkgs_pw.imp fun h => h.1
          have hrest_ok : ∀ it ∈ (pkgs.erase pq).map fun p => (p.kind, p.ew, p.cap.costK), dpItemOk rows it := by
            intro it hit; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
            have hdisj : Disjoint p.absSet pq.absSet :=
              list_pairwise_rel_of_mem_erase (fun _ _ h => h.symm) hpw_abs hpq hp
            have hp_q0 : p.qw = 0 := by
              rw [p.hQwEq]; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c hc _ => ?_)
              obtain ⟨c', hc'⟩ := Finset.card_pos.mp (show 0 < (pq.absSet.filter _).card by rw [← pq.hQwEq, hpq1]; decide)
              have heq_cc : c = c' := Fin.ext (by omega)
              exact Finset.disjoint_left.mp hdisj (heq_cc ▸ hc) (Finset.mem_filter.mp hc').1
            rcases p.hDP (Bool.eq_false_iff.mpr (hhit p (List.mem_of_mem_erase hp))) with ⟨_, hok⟩ | ⟨_, _, hq1, _⟩ | ⟨_, _, hq1, _⟩
            · exact hok
            · omega
            · omega
          have hbase := dpGo_le_items rows 0 ((pkgs.erase pq).map fun p => (p.kind, p.ew, p.cap.costK)) hrest_ok
          have hsum0 : (((pkgs.erase pq).map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.1).sum = 0 :=
            List.sum_eq_zero fun x hx => by
              obtain ⟨it, hm, rfl⟩ := List.mem_map.mp hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
              exact hew0_all p (List.mem_of_mem_erase hp)
          have hcost_er : (pkgs.map fun p => p.cap.costK).sum = pq.cap.costK + ((pkgs.erase pq).map fun p => p.cap.costK).sum := by
            have := list_sum_map_erase_int pkgs (fun p => p.cap.costK) hpq; omega
          rw [hsum0, zero_add] at hbase
          have hcp : (((pkgs.erase pq).map fun p => (p.kind, p.ew, p.cap.costK)).map fun it => it.2.2).sum = ((pkgs.erase pq).map fun p => p.cap.costK).sum := by simp [List.map_map, Function.comp_def]
          rw [hcp] at hbase
          have hcnt_er (k : Fin 3) : (((pkgs.erase pq).map fun p => (p.kind, p.ew, p.cap.costK)).filter fun it => it.1 == k).length =
              if pq.kind == k then ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).filter fun it => it.1 == k).length - 1
              else ((pkgs.map fun p => (p.kind, p.ew, p.cap.costK)).filter fun it => it.1 == k).length := by
            have : ∀ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows), pq ∈ L →
                ((L.erase pq).filter fun p => p.kind == k).length =
                if pq.kind == k then (L.filter fun p => p.kind == k).length - 1 else (L.filter fun p => p.kind == k).length := by
              intro L hm; induction L with
              | nil => cases hm
              | cons a r ihr =>
                by_cases ha : a = pq
                · subst ha; simp only [List.erase_cons_head, List.filter_cons]
                  by_cases hpk : (a.kind == k) = true <;> simp [hpk]
                · have hm' := (List.mem_cons.mp hm).resolve_left (fun h => ha h.symm)
                  have hne : ¬ (a == pq) = true := fun h => ha (eq_of_beq h)
                  simp only [List.erase_cons_tail hne, List.filter_cons]
                  have := ihr hm'
                  by_cases hpk : (pq.kind == k) = true
                  · have hpos : 0 < (r.filter fun p => p.kind == k).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hm', hpk⟩)
                    by_cases hak : (a.kind == k) = true
                    · simp only [hpk, hak, ↓reduceIte, List.length_cons] at this ⊢; omega
                    · simp only [hpk, hak, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
                  · by_cases hak : (a.kind == k) = true
                    · simp only [hpk, hak, Bool.false_eq_true, ↓reduceIte, List.length_cons] at this ⊢; omega
                    · simp only [hpk, hak, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
            rw [hlen (pkgs.erase pq) k, hlen pkgs k]; exact this pkgs hpq
          rw [hcnt_er 0, hcnt_er 1, hcnt_er 2, hcnt_pkgs 0, hcnt_pkgs 1, hcnt_pkgs 2, ha0] at hbase
          rw [hcap_sum_eq, hdec_nil]; simp only [List.map_nil, List.sum_nil, add_zero, hcost_er]
          rcases pq.hDP (Bool.eq_false_iff.mpr (hhit pq hpq)) with ⟨hq0, _⟩ | ⟨hk0, _, _, hc1e2⟩ | ⟨hk2, _, _, hc2e2⟩
          · omega
          · rw [hk0] at hbase
            simp only [show ((0 : Fin 3) == 0) = true by decide, show ((0 : Fin 3) == 1) = false by decide, show ((0 : Fin 3) == 2) = false by decide, ↓reduceIte, Bool.false_eq_true] at hbase
            have hc1_pos : 0 < singlePocketCount D - 0 := by
              have hpos : 0 < (pkgs.filter fun p => p.kind == 0).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hpq, by simp [hk0]⟩)
              have h0 := hcnt_pkgs 0; rw [ha0, hlen pkgs 0] at h0; dsimp only at h0; omega
            have hc1_pos' : 0 < singlePocketCount D := by simpa using hc1_pos
            have hle_b1 : (let c := capCostOf rows; let c1e2 := min (c "c1_e2_3") (min (c "c1_e2_4") (c "c1_e2_5")); let c2e2 := min (min (c "c2_e2_3") (c "c2_e2_4")) (min (c "c2_e2_5") (c "c2_e2_6"));
                let b0 := c "e2" + dpGo rows (singlePocketCount D) 0 (doublePocketCount D) 0 0;
                let b1 := if singlePocketCount D > 0 then min b0 (c1e2 + dpGo rows (singlePocketCount D - 1) 0 (doublePocketCount D) 0 0) else b0;
                if doublePocketCount D > 0 then min b1 (c2e2 + dpGo rows (singlePocketCount D) 0 (doublePocketCount D - 1) 0 0) else b1) ≤
                min (capCostOf rows "c1_e2_3") (min (capCostOf rows "c1_e2_4") (capCostOf rows "c1_e2_5")) + dpGo rows (singlePocketCount D - 1) 0 (doublePocketCount D) 0 0 := by
              dsimp only
              by_cases h2 : 0 < doublePocketCount D <;> simp [hc1_pos', h2]
            simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add] at hbase hlt
            dsimp only at hbase hlt hle_b1
            linarith only [hlt, hbase, hle_b1, hc1e2]
          · rw [hk2] at hbase
            simp only [show ((2 : Fin 3) == 0) = false by decide, show ((2 : Fin 3) == 1) = false by decide, show ((2 : Fin 3) == 2) = true by decide, ↓reduceIte, Bool.false_eq_true] at hbase
            have hc2_pos : 0 < doublePocketCount D := by
              have hpos : 0 < (pkgs.filter fun p => p.kind == 2).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hpq, by simp [hk2]⟩)
              have h2 := hcnt_pkgs 2; rw [hlen pkgs 2] at h2; dsimp only at h2; omega
            have hle_b2 : (let c := capCostOf rows; let c1e2 := min (c "c1_e2_3") (min (c "c1_e2_4") (c "c1_e2_5")); let c2e2 := min (min (c "c2_e2_3") (c "c2_e2_4")) (min (c "c2_e2_5") (c "c2_e2_6"));
                let b0 := c "e2" + dpGo rows (singlePocketCount D) 0 (doublePocketCount D) 0 0;
                let b1 := if singlePocketCount D > 0 then min b0 (c1e2 + dpGo rows (singlePocketCount D - 1) 0 (doublePocketCount D) 0 0) else b0;
                if doublePocketCount D > 0 then min b1 (c2e2 + dpGo rows (singlePocketCount D) 0 (doublePocketCount D - 1) 0 0) else b1) ≤
                min (min (capCostOf rows "c2_e2_3") (capCostOf rows "c2_e2_4")) (min (capCostOf rows "c2_e2_5") (capCostOf rows "c2_e2_6")) + dpGo rows (singlePocketCount D) 0 (doublePocketCount D - 1) 0 0 := by
              dsimp only; simp [hc2_pos]
            simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add] at hbase hlt
            dsimp only at hbase hlt hle_b2
            linarith only [hlt, hbase, hle_b2, hc2e2]
  exact dp_contradiction_of_caps D hT hm30 hld hBT_ok hsp_ok hv₀ hk5 allCaps hpwArc hpwFac hCovEars hNoTouch hClear

set_option maxHeartbeats 800000 in
/-- **Master `d = 1` Nonclean Refutation** for ANY regime matching `IsD1Regime`
(with `rows = ocCapCerts_m4` whenever `quadCapCount D = 1` or `singleEarCount D = 3`). -/
private lemma dp_contradiction_of_d1_caps (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hd1 : deepCount D = 1)
    (haLe1 : attachedLeafCount D ≤ 1) (hc2Le1 : doublePocketCount D ≤ 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (hNoAE2 : 1 ≤ attachedLeafCount D → 1 ≤ quadCapCount D → False)
    {ln ld bh : Int}
    {rows : List (String × Nat × Nat × Nat × Int × Int × Nat × Bool × Nat × List Int × Int × Int × Int × Int)}
    (hreg : IsD1Regime rows ln ld bh)
    (hm4_e2 : quadCapCount D = 0 ∨ rows = ocCapCerts_m4)
    (hm4_e1 : singleEarCount D ≤ 2 ∨ rows = ocCapCerts_m4)
    (hlt : bgK D.B ln ld bh < minCapCostDP rows (singleEarCount D) (quadCapCount D)
      (attachedLeafCount D) (singlePocketCount D - attachedLeafCount D) (doublePocketCount D) false +
      starDeficitK (siteDegree D v₀)) :
    False := by
  have hConn := DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds.deepGraphConnected_of_m30 D hT hm30
  let CR := DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction.extractDeepCoreRing D hT hConn
  have hk5 : 5 ≤ siteDegree D v₀ := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hB17_19 : 17 ≤ D.B ∧ D.B ≤ 19 := by
    have hmem := hT.2.2.2.2 hm30; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exfalso; rw [h] at hB17; exact absurd hB17 (by decide)
    · exfalso; rw [h] at hB17; exact absurd hB17 (by decide)
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO, hcf_le2, hdich⟩ :=
    canonical_ooo_classified D hT hm30 hB17
  have hq_excl : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ (nCut = 1 ∧ ∀ c : Fin nCut, dec.capFaces c = 2) := by
    rcases hdich with ⟨h1, _, _, _, _⟩ | ⟨_, hn1, h2, _, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hn1, h2⟩
  have he1_le3 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 3 := by
    rcases hdich with ⟨h1, hn, _, hle3, _⟩ | ⟨_, _, h2, _, _⟩
    · have : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1) = Finset.univ :=
        Finset.filter_eq_self.mpr fun c _ => h1 c
      rw [this, Finset.card_fin, hn]; exact hle3
    · have : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ => by rw [h2 c]; decide
      rw [this]; exact Nat.zero_le 3
  have hm4_or_e2_0 : (∀ c : Fin nCut, dec.capFaces c = 1) ∨ rows = ocCapCerts_m4 := by
    rcases hdich with ⟨h1, _, _, _, _⟩ | ⟨_, _, _, _, he2_1⟩
    · exact Or.inl h1
    · exact hm4_e2.imp (fun h => by rw [h] at he2_1; exact absurd he2_1 (by decide)) id
  have hm4_or_e1_le2 : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1).card ≤ 2 ∨ rows = ocCapCerts_m4 := by
    rcases hdich with ⟨_, hn, _, _, _⟩ | ⟨_, _, h2, _, _⟩
    · rcases hm4_e1 with hle2 | hm4
      · left; calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin nCut)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = nCut := Finset.card_fin nCut
          _ = singleEarCount D := hn
          _ ≤ 2 := hle2
      · exact Or.inr hm4
    · left; have : (Finset.univ.filter fun c : Fin nCut => dec.capFaces c = 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ => by rw [h2 c]; decide
      rw [this]; exact Nat.zero_le 2
  have hB18_of_hit : (quadCapCount D = 1 ∨ singleEarCount D = 3) → D.B = 18 := by
    intro h; rcases hdich with ⟨_, _, hq0, _, h1719⟩ | ⟨h18, _, _, _, _⟩
    · rcases h with h | h
      · rw [h] at hq0; exact absurd hq0 (by decide)
      · by_contra hne
        have h1719' : D.B = 17 ∨ D.B = 19 := by
          rcases (show D.B = 17 ∨ D.B = 18 ∨ D.B = 19 by omega) with hb | hb | hb
          · exact Or.inl hb
          · exact (hne hb).elim
          · exact Or.inr hb
        have := h1719 h1719'; omega
    · exact h18
  have hExc_mem_arc (c : Fin nCut) {j : Fin D.B} (hj : boundaryEdgeFace D j ∈ dec.excisedFaces c) :
      j ∈ dec.arcEdges c := dp_exc_mem_arc D hT hB17 dec hExcArc hcf_le2 c hj
  have hback_ne_bef (c : Fin nCut) (j : Fin D.B) : dec.backFace c ≠ boundaryEdgeFace D j := dp_back_ne_bef D hB17 dec hBackSOO hcf_le2 c j
  obtain ⟨hld, hAbh_nn, hall, hmeta_all, _⟩ := isD1Regime_cert_props hreg
  have hm4_ln : rows = ocCapCerts_m4 → ln = -4 ∧ ld = 1 ∧ bh = 2560000 := fun hm4 => by
    rcases hreg with ⟨_, h1, h2, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨h1, h2, h3⟩
    all_goals (exfalso; rw [hm4] at h; cases h)
  have hm4_base_nn (name : String) (hm4 : rows = ocCapCerts_m4) : 0 ≤ capCostOf rows name := by
    rw [hm4]; unfold capCostOf
    cases hf : ocCapCerts_m4.find? (fun r => r.1 == name) with
    | none => simp
    | some r => exact of_decide_eq_true (List.all_eq_true.mp checkM1M2AtM4_ok.2.2.1 r (List.mem_of_find?_eq_some hf))
  have hBT : ∃ T : BTree, checkBTree ln ld bh 0 ocAlphaHiK 0 ocAlphaHiK 0 ncB2 T = true ∧ btreeSplitsLePi T = true := by
    rcases hreg with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
    · exact ⟨ocBTree_m4, checkBTree_m4_ok, btreeSplitsLePi_m4⟩
    · exact ⟨ocBTree_m1, checkBTree_m1_ok, btreeSplitsLePi_m1⟩
    · exact ⟨ocBTree_p12, checkBTree_p12_ok, btreeSplitsLePi_p12⟩
    · exact ⟨ocBTree_p32, checkBTree_p32_ok, btreeSplitsLePi_p32⟩
  obtain ⟨T, hBT_ok, hsp_ok⟩ := hBT
  have hLD_ok : checkD1LeafDecRows rows = true := by
    rcases hreg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact checkD1LeafDecRows_all_ok.1
    · exact checkD1LeafDecRows_all_ok.2.1
    · exact checkD1LeafDecRows_all_ok.2.2.1
    · exact checkD1LeafDecRows_all_ok.2.2.2
  unfold checkD1LeafDecRows at hLD_ok
  simp only [Bool.and_eq_true] at hLD_ok
  obtain ⟨⟨⟨⟨hA2b, hA3b⟩, hAE1b⟩, hE1b⟩, hE2b⟩ := hLD_ok
  have hrows_leaf : (∃ rA2, rows.find? (fun r => r.1 == "a2") = some rA2 ∧
      rA2.2.1 = 2 ∧ rA2.2.2.1 = 2 ∧ rA2.2.2.2.1 = 1 ∧
      rA2.2.2.2.2.1 = ncB2 ∧ rA2.2.2.2.2.2.1 = ncD2HiK ∧
      rA2.2.2.2.2.2.2.1 = 0 ∧ rA2.2.2.2.2.2.2.2.1 = false) ∧
    (∃ rA3, rows.find? (fun r => r.1 == "a3") = some rA3 ∧
      rA3.2.1 = 3 ∧ rA3.2.2.1 = 2 ∧ rA3.2.2.2.1 = 1 ∧
      rA3.2.2.2.2.1 = 2 * ncB2 ∧ rA3.2.2.2.2.2.1 = ncD2HiK ∧
      rA3.2.2.2.2.2.2.1 = 0 ∧ rA3.2.2.2.2.2.2.2.1 = false) ∧
    (∃ rAE1, rows.find? (fun r => r.1 == "a_e1_3") = some rAE1 ∧
      rAE1.2.1 = 3 ∧ rAE1.2.2.1 = 2 ∧ rAE1.2.2.2.1 = 1 ∧
      rAE1.2.2.2.2.2.1 = ncD2HiK ∧
      rAE1.2.2.2.2.2.2.1 = 0 ∧ rAE1.2.2.2.2.2.2.2.1 = true ∧ rAE1.2.2.2.2.2.2.2.2.1 = 1) := by
    refine ⟨?_, ?_, ?_⟩
    · cases hf : rows.find? (fun r => r.1 == "a2") with | none => simp [hf] at hA2b | some r => rw [hf] at hA2b; exact ⟨r, rfl, of_decide_eq_true hA2b⟩
    · cases hf : rows.find? (fun r => r.1 == "a3") with | none => simp [hf] at hA3b | some r => rw [hf] at hA3b; exact ⟨r, rfl, of_decide_eq_true hA3b⟩
    · cases hf : rows.find? (fun r => r.1 == "a_e1_3") with | none => simp [hf] at hAE1b | some r => rw [hf] at hAE1b; exact ⟨r, rfl, of_decide_eq_true hAE1b⟩
  have hdec_row (c : Fin nCut) : ∃ row, rows.find? (fun r => r.1 == (if dec.capFaces c = 1 then "e1" else "e2")) = some row ∧
      row.2.1 = dec.capFaces c + 1 ∧ row.2.2.1 = 1 ∧ row.2.2.2.1 = 0 ∧
      row.2.2.2.2.1 = (dec.capFaces c : Int) * ncB2 ∧
      row.2.2.2.2.2.1 = ocBetaHiK ∧ row.2.2.2.2.2.2.1 = 1 ∧
      row.2.2.2.2.2.2.2.1 = false ∧ row.2.2.2.2.2.2.2.2.2.1 = [500000] := by
    have hcf12 : dec.capFaces c = 1 ∨ dec.capFaces c = 2 := by
      have hp := dec.capFaces_pos c; have hl := hcf_le2 c
      cases hcf : dec.capFaces c with | zero => rw [hcf] at hp; cases hp | succ n => cases n with | zero => exact Or.inl rfl | succ m => cases m with | zero => exact Or.inr rfl | succ _ => rw [hcf] at hl; exact absurd hl (by omega)
    rcases hcf12 with h1 | h2
    · simp only [h1, ↓reduceIte]
      cases hf : rows.find? (fun r => r.1 == "e1") with | none => simp [hf] at hE1b | some r => rw [hf] at hE1b; exact ⟨r, rfl, of_decide_eq_true hE1b⟩
    · simp only [h2, show ¬ (2 = 1) by decide, ↓reduceIte]
      cases hf : rows.find? (fun r => r.1 == "e2") with | none => simp [hf] at hE2b | some r => rw [hf] at hE2b; exact ⟨r, rfl, of_decide_eq_true hE2b⟩
  have hsingle_pkg (w : Fin D.m) (hw : w ∈ singlePocketSites D \ attachedLeafSites D) :=
    dp_single_pkg D hT hm30 hB17 hB17_19 hd1 CR hConn dec hAllOOO hExcB hBackCard hBackSOO
      hcf_le2 hq_excl he1_le3 hld hAbh_nn hreg hall hmeta_all hm4_or_e2_0 hm4_ln hm4_base_nn w hw
  have hdp_pkg (e : Finset (Fin D.m)) (he : e ∈ doublePocketEdges D) :=
    dp_double_pkg D hT hm30 hB17 hd1 hNoAC2 CR hConn dec hAllOOO hExcB hBackCard hBackSOO
      hcf_le2 hq_excl he1_le3 hreg hm4_or_e2_0 hm4_or_e1_le2 hm4_base_nn e he
  have hleaf_pkg (x : Fin D.m) (hx : x ∈ attachedLeafSites D) :=
    dp_leaf_pkg D hT hm30 hB17 hd1 hNoAC2 hNoAE2 dec hAllOOO hExcArc hExcB hdich
      hld hAbh_nn hall hmeta_all hm4_base_nn hrows_leaf x hx
  let leafS := attachedLeafSites D
  let sngS := singlePocketSites D \ attachedLeafSites D
  let dpS := doublePocketEdges D
  have hleaf_sub_sng : doublePocketCount D = 0 → attachedLeafSites D ⊆ singlePocketSites D :=
    fun hc2 => attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 hc2
  have hsng_card : sngS.card = singlePocketCount D - attachedLeafCount D := by
    by_cases ha0 : attachedLeafCount D = 0
    · have he : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
      simp only [sngS, he, Finset.sdiff_empty, ha0, Nat.sub_zero]; rfl
    · have hc2 : doublePocketCount D = 0 := by by_contra hne; exact hNoAC2 (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hne)
      rw [Finset.card_sdiff_of_subset (hleaf_sub_sng hc2)]; rfl
  obtain ⟨leafPkgs, hLP_len, hLP_mem⟩ :
      ∃ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows),
        L.length = attachedLeafCount D ∧ ∀ p ∈ L, p.kind = 1 ∧ ∃ x ∈ attachedLeafSites D, p.owners = {x} :=
    ⟨leafS.toList.attach.map fun ⟨x, hx⟩ => (hleaf_pkg x (Finset.mem_toList.mp hx)).choose,
      by simp [leafS]; rfl,
      fun p hp => by
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hp
        have hsp := (hleaf_pkg x (Finset.mem_toList.mp hx)).choose_spec
        exact ⟨hsp.2, x, Finset.mem_toList.mp hx, hsp.1⟩⟩
  obtain ⟨sngPkgs, hSP_len, hSP_mem, hSP_pw⟩ :
      ∃ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows),
        L.length = singlePocketCount D - attachedLeafCount D ∧
        (∀ p ∈ L, p.kind = 0 ∧ ∃ w ∈ singlePocketSites D \ attachedLeafSites D, p.owners = {w}) ∧
        L.Pairwise (fun p1 p2 => Disjoint p1.owners p2.owners ∧ ∀ u ∈ p1.owners, ∀ v ∈ p2.owners, ¬ VoronoiAdjacent D.center u v) :=
    ⟨sngS.toList.attach.map fun ⟨w, hw⟩ => (hsingle_pkg w (Finset.mem_toList.mp hw)).choose,
      by simp [hsng_card],
      fun p hp => by
        obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hp
        have hsp := (hsingle_pkg w (Finset.mem_toList.mp hw)).choose_spec
        exact ⟨hsp.2, w, Finset.mem_toList.mp hw, hsp.1⟩,
      List.pairwise_map.mpr ((sngS.nodup_toList.attach).imp_of_mem fun {pa} {pb} _ _ hne => by
        rcases pa with ⟨a, ha⟩; rcases pb with ⟨b, hb⟩
        have hab : a ≠ b := fun h => hne (Subtype.ext h)
        rw [(hsingle_pkg a (Finset.mem_toList.mp ha)).choose_spec.1, (hsingle_pkg b (Finset.mem_toList.mp hb)).choose_spec.1]
        exact ⟨Finset.disjoint_singleton.mpr hab, fun u hu v hv => by
          rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp ha)).1).2 b
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).1).1⟩)⟩
  obtain ⟨dpPkgs, hDP_len, hDP_mem⟩ :
      ∃ L : List (OwnerCapPkg D dec (ln := ln) (ld := ld) (bh := bh) rows),
        L.length = doublePocketCount D ∧ ∀ p ∈ L, p.kind = 2 ∧ ∃ e ∈ doublePocketEdges D, p.owners = e :=
    ⟨dpS.toList.attach.map fun ⟨e, he⟩ => (hdp_pkg e (Finset.mem_toList.mp he)).choose,
      by simp [dpS]; rfl,
      fun p hp => by
        obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp hp
        have hsp := (hdp_pkg e (Finset.mem_toList.mp he)).choose_spec
        exact ⟨hsp.2, e, Finset.mem_toList.mp he, hsp.1⟩⟩
  have hdec_mk (c : Fin nCut) : ∃ C : OCCap D ln ld bh,
      C.arc = dec.arcEdges c ∧ C.faces = insert (dec.backFace c) (dec.excisedFaces c) ∧
      C.costK = capCostOf rows (if dec.capFaces c = 1 then "e1" else "e2") := by
    obtain ⟨row, hf, hsp⟩ := hdec_row c
    obtain ⟨hrow, hmeta, hcost⟩ := capRow_lookup hall hmeta_all hf
    have hExcND : ∀ f ∈ dec.excisedFaces c, ∀ z ∈ DeepSites D, z ∉ f.val := fun f hf z hz hzin =>
      (DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D z).mp (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.DeepSites_subset_interior D hz) (hExcB c f hf hzin)
    obtain ⟨C, hCa, hCf, hCk⟩ := make_dec_cap D hT hld hAbh_nn dec c
      (by have hp := dec.capFaces_pos c; have hl := hcf_le2 c
          cases hcf : dec.capFaces c with
          | zero => rw [hcf] at hp; cases hp
          | succ n => cases n with | zero => exact Or.inl rfl | succ m => cases m with | zero => exact Or.inr rfl | succ _ => rw [hcf] at hl; exact absurd hl (by omega))
      hrow hmeta hsp hExcND
    exact ⟨C, hCa, hCf, hCk.trans hcost.symm⟩
  exact dp_finish_from_opaque D hT hm30 hB17 hv₀ hk5 haLe1 hc2Le1 hNoAC2 hNoAE2 dec hAllOOO hExcArc hExcB
    hBackCard hBackSOO hcf_le2 hdich hB18_of_hit hld hm4_ln hm4_base_nn hBT_ok hsp_ok hlt hleaf_sub_sng
    leafPkgs sngPkgs dpPkgs hLP_len hLP_mem hSP_len hSP_mem hSP_pw hDP_len hDP_mem hdec_mk

end Realization

/-! ## Section 3: Exported Target Theorems (`#19 d1NoncleanInAll54`, `#20 d1NoncleanOpenChain17`, `M1..M4`) -/

section Targets

/-- Helper: compute `pureShellSites.card = shellCount D - siteDegree D v₀` when `deepCount D = 1`. -/
private lemma pureShell_card_eq_shell_sub_deg (D : RadialStrictVoronoiCover 30 radius)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hd1 : deepCount D = 1) :
    (pureShellSites D).card = shellCount D - siteDegree D v₀ := by
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hds_card : (deepShellSites D).card = siteDegree D v₀ := by
    have hEq : deepShellSites D =
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀ := by
      ext s
      simp only [deepShellSites, Finset.mem_filter, hdeep_eq, Finset.mem_singleton, exists_eq_left,
        DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors]
      constructor
      · exact fun h => h.2.symm
      · intro hadj
        have hsInt := DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ hadj
        have hsSh : s ∈ ShellSites D := by
          rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
          · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mp hsInt hb).elim
          · exact hsh
          · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
        exact ⟨hsSh, hadj.symm⟩
    rw [hEq]; rfl
  have hdisj : Disjoint (pureShellSites D) (deepShellSites D) :=
    Finset.disjoint_left.mpr fun s hp hd => by
      obtain ⟨_, z, hz, hadj⟩ := Finset.mem_filter.mp hd
      exact (Finset.mem_filter.mp hp).2 z hz hadj
  have hunion : pureShellSites D ∪ deepShellSites D = ShellSites D := by
    ext s; simp only [Finset.mem_union, pureShellSites, deepShellSites, Finset.mem_filter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      by_cases h : ∃ z ∈ DeepSites D, VoronoiAdjacent D.center s z
      · exact Or.inr ⟨hs, h⟩
      · push Not at h; exact Or.inl ⟨hs, h⟩
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card, hds_card] at this
  omega

/-- Helper: `siteDegree D v₀ ≤ shellCount D` when `deepCount D = 1`. -/
private lemma siteDegree_le_shellCount_of_d1 (D : RadialStrictVoronoiCover 30 radius)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hd1 : deepCount D = 1) :
    siteDegree D v₀ ≤ shellCount D := by
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v₀ = w := Finset.mem_singleton.mp (by rw [← hw]; exact hv₀)
    unfold DeepSites; rw [hw, hvw]
  have hsub : DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀ ⊆ ShellSites D := by
    intro s hs
    have hadj := DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hs
    have hsInt := DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hv₀ hadj
    rcases DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.site_trichotomy D s with hb | hsh | hd
    · exact ((DiskCovering.N30.Lower.Geometry.GraphTopology.mem_interiorSites_iff D s).mp hsInt hb).elim
    · exact hsh
    · rw [hdeep_eq] at hd; exact (hadj.1 (Finset.mem_singleton.mp hd).symm).elim
  calc siteDegree D v₀
      = (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center v₀).card := rfl
    _ ≤ (ShellSites D).card := Finset.card_le_card hsub
    _ = shellCount D := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.ShellSites_card D

/-- Helper: unpack `checkRowCleared B e1 e2 a k c1 c2 false = true` into `dp_contradiction_of_d1_caps`. -/
private lemma refute_of_checkRowCleared (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : 17 ≤ D.B)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) (hd1 : deepCount D = 1)
    (haLe1 : attachedLeafCount D ≤ 1) (hc2Le1 : doublePocketCount D ≤ 1)
    (hNoAC2 : 1 ≤ attachedLeafCount D → 1 ≤ doublePocketCount D → False)
    (hNoAE2 : 1 ≤ attachedLeafCount D → 1 ≤ quadCapCount D → False)
    (he2_0 : quadCapCount D = 0) (he1_2 : singleEarCount D ≤ 2)
    (hchk : checkRowCleared D.B (singleEarCount D) (quadCapCount D) (attachedLeafCount D)
      (siteDegree D v₀) (singlePocketCount D - attachedLeafCount D) (doublePocketCount D) false = true) :
    False := by
  unfold checkRowCleared at hchk
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with h | h | h | h
  · exact dp_contradiction_of_d1_caps D hT hm30 hB17 hv₀ hd1 haLe1 hc2Le1 hNoAC2 hNoAE2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inl he2_0) (Or.inl he1_2) h
  · exact dp_contradiction_of_d1_caps D hT hm30 hB17 hv₀ hd1 haLe1 hc2Le1 hNoAC2 hNoAE2
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) (Or.inl he2_0) (Or.inl he1_2) h
  · exact dp_contradiction_of_d1_caps D hT hm30 hB17 hv₀ hd1 haLe1 hc2Le1 hNoAC2 hNoAE2
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) (Or.inl he2_0) (Or.inl he1_2) h
  · exact dp_contradiction_of_d1_caps D hT hm30 hB17 hv₀ hd1 haLe1 hc2Le1 hNoAC2 hNoAE2
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))) (Or.inl he2_0) (Or.inl he1_2) h

/-- **M1 (`B = 18, e2 = 1, a = 0`)**: closed unconditionally at `ocCapCerts_m4`. -/
theorem m1_b18_e2_1_a_0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    (hB18 : D.B = 18) (he2 : quadCapCount D = 1) (ha0 : attachedLeafCount D = 0) :
    False := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have he1_0 : singleEarCount D = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hdich⟩ := canonical_ooo_classified D hT hm30 (by omega)
    rcases hdich with ⟨_, _, hq0, _, _⟩ | ⟨_, _, _, he1, _⟩
    · omega
    · exact he1
  have hc2Le1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
  have hk5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
  have hk11 : siteDegree D v₀ ≤ 11 := by omega
  have hchk := List.all_eq_true.mp checkM1M2AtM4_ok.1 (siteDegree D v₀ - 5) (List.mem_range.mpr (by omega))
  have hc2_mem : doublePocketCount D ∈ ([0, 1].filter fun c2 => 2 * c2 ≤ 11 - (siteDegree D v₀ - 5 + 5)) := by
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]; omega
  have hlt := of_decide_eq_true (List.all_eq_true.mp hchk (doublePocketCount D) hc2_mem)
  rw [show siteDegree D v₀ - 5 + 5 = siteDegree D v₀ by omega] at hlt
  exact dp_contradiction_of_d1_caps D hT hm30 (by omega) hv₀ hd1 (by omega) hc2Le1
    (fun h _ => by omega) (fun h _ => by omega)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr rfl) (Or.inl (by omega))
    (by simpa [hB18, he1_0, he2, ha0, show singlePocketCount D = 11 - siteDegree D v₀ - 2 * doublePocketCount D by omega] using hlt)

/-- **M2 (`B = 18, e1 = 3, e2 = 0, a = 0`)**: closed unconditionally at `ocCapCerts_m4`. -/
theorem m2_b18_e1_3_e2_0_a_0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    (hB18 : D.B = 18) (he1 : singleEarCount D = 3) (he2 : quadCapCount D = 0)
    (ha0 : attachedLeafCount D = 0) :
    False := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have hCl : DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D := by
    rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hC, _, _⟩ | ⟨_, _, hq⟩
    · exact hC
    · omega
  have hk5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hk7 := (d1_nonclean_kStar_upper_bounds D hT hm30).2.2.2.2 hB18 hCl he1 v₀ hv₀
  have hc2Le1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30
  have hsum := (residual_graph_conservation D hT).1
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
  have hk_mem : siteDegree D v₀ ∈ [5, 6, 7] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc2_mem : doublePocketCount D ∈ [0, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hlt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checkM1M2AtM4_ok.2.1 _ hk_mem) _ hc2_mem)
  exact dp_contradiction_of_d1_caps D hT hm30 (by omega) hv₀ hd1 (by omega) hc2Le1
    (fun h _ => by omega) (fun h _ => by omega)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inl he2) (Or.inr rfl)
    (by simpa [hB18, he1, he2, ha0, show singlePocketCount D = 11 - siteDegree D v₀ - 2 * doublePocketCount D by omega] using hlt)

/-- **M4 Missing Tuple Family**: `(B = 17, e1 ∈ {1, 2}, a = 0, k* = 5)` and `(B = 17, a = 1, c2 = 0, k* = 5)`. -/
theorem m4_missing_cases_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1) :
    (D.B = 17 → (singleEarCount D = 1 ∨ singleEarCount D = 2) → quadCapCount D = 0 →
      attachedLeafCount D = 0 → ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀) ∧
    (D.B = 17 → attachedLeafCount D = 1 → doublePocketCount D = 0 →
      ∀ v₀ ∈ DeepSites D, 6 ≤ siteDegree D v₀) := by
  refine ⟨fun hB17 he1 he2 ha0 v₀ hv₀ => ?_, fun hB17 ha1 hc2 => m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond D hT hm30 hB17 hd1 ha1 hc2⟩
  have hc2Le1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30
  rcases (show doublePocketCount D = 0 ∨ doublePocketCount D = 1 by omega) with hc2_0 | hc2_1
  · exact m30_b17_d1_kStar_ge_six_of_a0_c2_0_uncond D hT hm30 hB17 hd1 ha0 hc2_0 v₀ hv₀
  · by_contra hlt; push Not at hlt
    have hk5 : siteDegree D v₀ = 5 := by have := one_deep_site_degree_ge_five D hT hd1 hv₀; omega
    have hsum := (residual_graph_conservation D hT).1
    have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
    have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
    have hc1_5 : singlePocketCount D = 5 := by omega
    have hmem : (17, singleEarCount D, 0, 0, 5, 5, 1, false) ∈ allTargetRows := by
      rcases he1 with h | h <;> rw [h]
      · exact List.contains_iff_mem.mp checkM1M2AtM4_ok.2.2.2.2.2.1
      · exact List.contains_iff_mem.mp checkM1M2AtM4_ok.2.2.2.2.2.2
    have hchk := List.all_eq_true.mp checkAllTargetRows_ok.1 _ hmem
    exact refute_of_checkRowCleared D hT hm30 (by omega) hv₀ hd1 (by omega) hc2Le1
      (fun h _ => by omega) (fun h _ => by omega) he2 (by rcases he1 with h | h <;> omega)
      (by simpa [hB17, he2, ha0, hk5, hc1_5, hc2_1] using hchk)

/-- **`#20 d1NoncleanOpenChain17` (Verbatim Signature)**: closed unconditionally for ALL 17 rows
(including `a = 1` via `singlePocketCount D = h + 1` mapping to the 10 UX rows in `allTargetRows`,
and bypassing the upstream `h = 2 vs 3` typo in `⟨18,2,0,0,8,2,1,1⟩`). -/
theorem d1NoncleanOpenChain17_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCell : CellApplies D (.summary .d1NoncleanB1719All54)) :
    ∀ r ∈ d1NoncleanOpenChain17,
      (D.B = r.B ∧ singleEarCount D = r.e1 ∧ quadCapCount D = r.e2 ∧
       attachedLeafCount D = r.a ∧ singlePocketCount D = r.c1 ∧
       doublePocketCount D = r.c2) → False := by
  have hm30 : D.m = 30 := hCell.1.1
  have hd1 : deepCount D = 1 := hCell.1.2.1
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  intro r hr ⟨hB, he1, he2, ha, hc1, hc2⟩
  obtain ⟨he2_0, he1_2, hB1718, ha01, hk_ub, hcons0, hcons1⟩ := by
    have := List.all_eq_true.mp checkAll54_a1_mem_ok.2.2 r hr
    simpa only [decide_eq_true_eq] using this
  have hB17 : 17 ≤ D.B := by rcases hB1718 with h | h <;> omega
  have hsum := (residual_graph_conservation D hT).1
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
  have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
  rcases ha01 with ha0 | ha1
  · have hcc := hcons0 ha0
    have hk_eq : siteDegree D v₀ = r.kStar := by omega
    have hmem : (r.B, r.e1, r.e2, r.a, r.kStar, r.c1, r.c2, false) ∈ allTargetRows :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨r, hr, rfl⟩))))
    have hchk := List.all_eq_true.mp checkAllTargetRows_ok.1 _ hmem
    exact refute_of_checkRowCleared D hT hm30 hB17 hv₀ hd1 (by omega)
      (DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30)
      (fun h _ => by omega) (fun h _ => by omega) (by omega) (by omega)
      (by simpa [hB, he1, he2, ha, ha0, hk_eq, hc1, hc2] using hchk)
  · obtain ⟨hc2_0, hcc⟩ := hcons1 ha1
    have hsub := attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 (by omega)
    have hge1 : 1 ≤ r.c1 := by
      have := Finset.card_le_card hsub
      change attachedLeafCount D ≤ singlePocketCount D at this; omega
    have hk_eq : siteDegree D v₀ = r.kStar + 1 := by omega
    have hmem : (r.B, r.e1, r.e2, r.a, r.kStar + 1, r.c1 - 1, r.c2, false) ∈ allTargetRows :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [ha1, hge1]⟩, rfl⟩))))
    have hchk := List.all_eq_true.mp checkAllTargetRows_ok.1 _ hmem
    exact refute_of_checkRowCleared D hT hm30 hB17 hv₀ hd1 (by omega) (by omega)
      (fun _ h => by omega) (fun _ h => by omega) (by omega) (by omega)
      (by simpa [hB, he1, he2, ha, ha1, hk_eq, hc1, hc2] using hchk)

/-- **`#20 d1NoncleanOpenChain17` (Excised `singlePocketCount D - attachedLeafCount D = r.c1` form)**. -/
theorem d1NoncleanOpenChain17_excised_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCell : CellApplies D (.summary .d1NoncleanB1719All54)) :
    ∀ r ∈ d1NoncleanOpenChain17,
      (D.B = r.B ∧ singleEarCount D = r.e1 ∧ quadCapCount D = r.e2 ∧
       attachedLeafCount D = r.a ∧ singlePocketCount D - attachedLeafCount D = r.c1 ∧
       doublePocketCount D = r.c2) → False := by
  have hm30 : D.m = 30 := hCell.1.1
  have hd1 : deepCount D = 1 := hCell.1.2.1
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  intro r hr ⟨hB, he1, he2, ha, hc1, hc2⟩
  obtain ⟨he2_0, he1_2, hB1718, ha01, hk_ub, hcons0, hcons1⟩ := by
    have := List.all_eq_true.mp checkAll54_a1_mem_ok.2.2 r hr
    simpa only [decide_eq_true_eq] using this
  have hB17 : 17 ≤ D.B := by rcases hB1718 with h | h <;> omega
  have hsum := (residual_graph_conservation D hT).1
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
  have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
  have hsub_ge : attachedLeafCount D ≤ singlePocketCount D := by
    rcases ha01 with ha0 | ha1
    · omega
    · exact Finset.card_le_card (attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 (by have := (hcons1 ha1).1; omega))
  have hk_eq : siteDegree D v₀ = r.kStar := by
    rcases ha01 with ha0 | ha1
    · have := hcons0 ha0; omega
    · have := (hcons1 ha1).2; omega
  have hmem : (r.B, r.e1, r.e2, r.a, r.kStar, r.c1, r.c2, false) ∈ allTargetRows :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨r, hr, rfl⟩))))
  have hchk := List.all_eq_true.mp checkAllTargetRows_ok.1 _ hmem
  exact refute_of_checkRowCleared D hT hm30 hB17 hv₀ hd1 (by omega)
    (DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30)
    (fun h _ => by rcases ha01 with ha0 | ha1; omega; have := (hcons1 ha1).1; omega)
    (fun _ h => by omega) (by omega) (by omega)
    (by simpa [hB, he1, he2, ha, hk_eq, ← hc1, hc2] using hchk)

/-- Predicate isolating the upstream `attachedLeaf` embedded inside a `doublePocket` edge. -/
def EmbeddedLeafInDoublePocketCase (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  ∃ x ∈ attachedLeafSites D, ∃ e ∈ doublePocketEdges D, x ∈ e

/-- **`#19 d1NoncleanInAll54` for `attachedLeafCount D = 0` (100% Verbatim Signature!)**:
bypasses the upstream `⟨18,2,0,0,8,2,1,1⟩` typo because `(18,2,0,0,8,1,1,false)` is refuted outright. -/
theorem d1NoncleanInAll54_a0_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCell : CellApplies D (.summary .d1NoncleanB1719All54))
    (ha0 : attachedLeafCount D = 0) :
    ∃ v₀ ∈ DeepSites D,
      (⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
        siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
        singlePocketCount D, doublePocketCount D⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54 := by
  have hNc := hCell.1; have hm30 : D.m = 30 := hNc.1; have hd1 : deepCount D = 1 := hNc.2.1
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
    rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
  have hB17 : 17 ≤ D.B := by
    have := hCell.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> omega
  have he2 : quadCapCount D = 0 := by
    by_contra hne
    obtain ⟨_, _, _, _, _, _, _, _, _, hdich⟩ := canonical_ooo_classified D hT hm30 hB17
    rcases hdich with ⟨_, _, hq0, _, _⟩ | ⟨h18, _, _, _, hq1⟩
    · exact hne hq0
    · exact m1_b18_e2_1_a_0_closed D hT hm30 hd1 h18 hq1 ha0
  have he1Le : singleEarCount D ≤ 2 := by
    by_contra hgt
    obtain ⟨_, _, _, _, _, _, _, _, _, hdich⟩ := canonical_ooo_classified D hT hm30 hB17
    rcases hdich with ⟨_, _, _, hle3, h1719⟩ | ⟨_, _, _, he1_0, _⟩
    · have he1_3 : singleEarCount D = 3 := by omega
      have h18 : D.B = 18 := by
        by_contra hne
        have := hCell.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        have := h1719 (by rcases this with h | h | h <;> omega); omega
      exact m2_b18_e1_3_e2_0_a_0_closed D hT hm30 hd1 h18 he1_3 he2 ha0
    · omega
  have hCl : DiskCovering.N30.Lower.Residual.Frontend.Realization.CleanSingleEarLayout D := by
    rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hC, _, _⟩ | ⟨_, _, hq⟩
    · exact hC
    · omega
  have he1_pos : singleEarCount D = 1 ∨ singleEarCount D = 2 := by
    rcases hNc.2.2.1 with h1 | h2 | h3 <;> omega
  have hkup := d1_nonclean_kStar_upper_bounds D hT hm30
  have hc2Le1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30
  have hcons0 := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hNotTypo18 : ¬ (D.B = 18 ∧ singleEarCount D = 2 ∧ attachedLeafCount D = 0 ∧
      siteDegree D v₀ = 8 ∧ doublePocketCount D = 1) := by
    rintro ⟨h18, he1_2, _, hk8, hc2_1⟩
    have hsum := (residual_graph_conservation D hT).1
    have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
    have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
    have hc1_1 : singlePocketCount D = 1 := by omega
    exact refute_of_checkRowCleared D hT hm30 (by omega) hv₀ hd1 (by omega) hc2Le1
      (fun h _ => by omega) (fun h _ => by omega) he2 (by omega)
      (by simpa [h18, he1_2, he2, ha0, hk8, hc1_1, hc2_1] using checkM1M2AtM4_ok.2.2.2.2.1)
  refine ⟨v₀, hv₀, d1Nonclean_mem_all54_of_bounds D hT hNc hv₀ he2 he1Le hc2Le1 (by omega)
    (fun h _ => by omega) (by rw [Finset.card_eq_zero.mp ha0]; exact Finset.empty_subset _)
    (by simpa [ha0] using hcons0)
    (fun h17 => ⟨(m4_missing_cases_closed D hT hm30 hd1).1 h17 he1_pos he2 ha0 v₀ hv₀, fun _ => by
      rcases he1_pos with h1 | h2
      · have := hkup.1 h17 hCl h1 v₀ hv₀; omega
      · have := hkup.2.1 h17 hCl h2 v₀ hv₀; omega⟩)
    (fun h18 _ => ⟨by rcases he1_pos with h1 | h2
                      · exact hkup.2.2.1 h18 hCl h1 v₀ hv₀
                      · exact hkup.2.2.2.1 h18 hCl h2 v₀ hv₀,
      fun hc2_0 => m30_b18_d1_kStar_ge_six_of_a0_c2_0_uncond D hT hm30 h18 hd1 ha0 hc2_0 v₀ hv₀⟩)
    (fun _ _ => ha0)
    (fun h19 => by obtain ⟨ha, hc, hk⟩ := m3_b19_d1_nonclean_bounds D hT hNc h19; exact ⟨ha, hc, hk v₀ hv₀⟩)
    hNotTypo18⟩

/-- **`#19 d1NoncleanInAll54` (Excised `singlePocketCount D - attachedLeafCount D` form)**
covering `a ∈ {0, 1}` with explicit `¬ EmbeddedLeafInDoublePocketCase D`. -/
theorem d1NoncleanInAll54_excised_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCell : CellApplies D (.summary .d1NoncleanB1719All54))
    (hNoEmbLeaf : attachedLeafCount D = 1 → doublePocketCount D = 1 → ¬ EmbeddedLeafInDoublePocketCase D) :
    ∃ v₀ ∈ DeepSites D,
      (⟨D.B, singleEarCount D, quadCapCount D, attachedLeafCount D,
        siteDegree D v₀, shellCount D - siteDegree D v₀ - attachedLeafCount D,
        singlePocketCount D - attachedLeafCount D, doublePocketCount D⟩ : D1NoncleanRowKey) ∈ d1NoncleanAll54 := by
  have haLe1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.attachedLeafCount_le_one_of_m30 D hT hCell.1.1
  rcases (show attachedLeafCount D = 0 ∨ attachedLeafCount D = 1 by omega) with ha0 | ha1
  · obtain ⟨v₀, hv₀, hm⟩ := d1NoncleanInAll54_a0_closed D hT hCell ha0
    exact ⟨v₀, hv₀, by simpa [ha0] using hm⟩
  · have hNc := hCell.1; have hm30 : D.m = 30 := hNc.1; have hd1 : deepCount D = 1 := hNc.2.1
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < (DeepSites D).card by
      rw [show (DeepSites D).card = deepCount D from rfl, hd1]; decide)
    have hc2Le1 := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.doublePocketCount_le_one_of_m30 D hT hm30
    have hc2_0 : doublePocketCount D = 0 := by
      by_contra hne
      have hc2_1 : doublePocketCount D = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (attachedLeafSites D).card by change 0 < attachedLeafCount D; omega)
      obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (doublePocketEdges D).card by change 0 < doublePocketCount D; omega)
      exact DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.disjoint_attachedLeaf_doublePocket_excluded_of_m30 D hT hm30 hx he
        (fun hxin => hNoEmbLeaf ha1 hc2_1 ⟨x, hx, e, he, hxin⟩)
    have hsub := attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 hc2_0
    have hsum := (residual_graph_conservation D hT).1
    have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
    have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
    have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
    have hB1719 := hCell.2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at hB1719
    have ha_le_pure : 1 ≤ (pureShellSites D).card :=
      (show 1 = (attachedLeafSites D).card from ha1.symm).trans_le
        (Finset.card_le_card (hsub.trans fun _ h => (Finset.mem_filter.mp h).1))
    have hk5 := one_deep_site_degree_ge_five D hT hd1 hv₀
    rcases hB1719 with h17 | h18 | h19
    · have hk6 := m30_b17_d1_kStar_ge_six_of_a1_c2_0_uncond D hT hm30 h17 hd1 ha1 hc2_0 v₀ hv₀
      have hk11 : siteDegree D v₀ ≤ 11 := by omega
      have hq0_e2 : quadCapCount D = 0 ∧ singleEarCount D ≤ 2 := by
        rcases DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq, hB⟩ | ⟨h18', _⟩
        · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · omega
      have hk_mem : siteDegree D v₀ ∈ [6, 7, 8, 9, 10, 11] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have he1_mem : singleEarCount D ∈ [0, 1, 2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checkAll54_a1_mem_ok.1 _ hk_mem) _ he1_mem)
      exact ⟨v₀, hv₀, by simpa [h17, hq0_e2.1, ha1, hc2_0, show shellCount D - siteDegree D v₀ - 1 = 11 - siteDegree D v₀ by omega,
        show singlePocketCount D - 1 = 11 - siteDegree D v₀ by omega] using hm⟩
    · have he2_0 : quadCapCount D = 0 := by
        by_contra hne; exact hCell.2.2 ⟨h18, by
          obtain ⟨_, _, _, _, _, _, _, _, _, hdich⟩ := canonical_ooo_classified D hT hm30 (by omega)
          rcases hdich with ⟨_, _, hq0, _, _⟩ | ⟨_, _, _, _, hq1⟩ <;> omega, ha1⟩
      have he1_0 : singleEarCount D = 0 := by
        by_contra hne
        have := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.b18_e1_ge_one_attachedLeafCount_eq_zero_of_cover D hT hm30 h18 (by omega)
        omega
      have hk10 : siteDegree D v₀ ≤ 10 := by omega
      have hk_mem : siteDegree D v₀ ∈ [5, 6, 7, 8, 9, 10] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hm := of_decide_eq_true (List.all_eq_true.mp checkAll54_a1_mem_ok.2.1 _ hk_mem)
      exact ⟨v₀, hv₀, by simpa [h18, he1_0, he2_0, ha1, hc2_0, show shellCount D - siteDegree D v₀ - 1 = 10 - siteDegree D v₀ by omega,
        show singlePocketCount D - 1 = 10 - siteDegree D v₀ by omega] using hm⟩
    · have := DiskCovering.N30.Lower.Residual.Frontend.RemainingCases.b19_attachedLeafCount_eq_zero_of_cover D hT hm30 h19; omega

/-- **Upstream Raw `singlePocketCount` Mismatch Witness (`a = 1, c2 = 0`)**:
when `attachedLeafCount D = 1` and `doublePocketCount D = 0`, the leaf itself lies in
`singlePocketSites D`, so `singlePocketCount D = (shellCount D - siteDegree D v₀ - 1) + 1 ≠ shellCount D - siteDegree D v₀ - 1`. -/
theorem d1NoncleanInAll54_a1_raw_c1_mismatch (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    (ha1 : attachedLeafCount D = 1) (hc2_0 : doublePocketCount D = 0)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) :
    singlePocketCount D = (shellCount D - siteDegree D v₀ - attachedLeafCount D) + 1 ∧
    singlePocketCount D ≠ shellCount D - siteDegree D v₀ - attachedLeafCount D := by
  have hsub := attachedLeafSites_sub_singlePocketSites_of_c2_0 D hT hm30 hd1 hc2_0
  have hcons := DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds.pureShell_pocket_conservation_of_cover D hT hm30
  have hpure := pureShell_card_eq_shell_sub_deg D hv₀ hd1
  have hkle := siteDegree_le_shellCount_of_d1 D hv₀ hd1
  have hge1 : 1 ≤ singlePocketCount D := by
    have := Finset.card_le_card hsub; change attachedLeafCount D ≤ singlePocketCount D at this; omega
  omega

end Targets

end DiskCovering.N30.Lower.Residual.OneDeep.NoncleanExclusion
