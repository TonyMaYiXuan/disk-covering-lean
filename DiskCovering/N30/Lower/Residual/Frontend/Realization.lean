module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Geometry.DeepGraphClassification
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar
import Mathlib.Tactic

@[expose] public section

/-!
Forward geometric realization of all residual frontend exclusions directly on
any prepared strict competitor `D: RadialStrictVoronoiCover 30 radius`
satisfying `ResidualTarget D`:

1. **Fixed-Scale Area Transport, `1 / ρ¹⁰` Radial Variance, and `cap_p` Concavity**:
   Direct scaling monotonicity `scaleFactor D.rho ^ 2 * D.rho ^ 2 < upperRadius ^ 2`,
   exact identity `scaledNormRadius D (O_k) = radialRho upperRadius β'_k`,
   strict concavity of `t ↦ (radialRho upperRadius t)⁻¹ ^ 10` yielding the
   radial-variance product bound `ρ(δ/2)² + (9/5)(s_i - s_j)² ≤ s_i s_j`, and
   strict concavity of `capAngleFn p z` on `(0, 4)` for all `p ∈ [0, 1)`.
2. **Unconditional Area-Deficit & Deep-Star Degree Caps on `D`**:
   Direct 1D/2D `decide +kernel` outer-ring area bounds on `D` discharging
   `totalAreaDeficit` (`B = 15, e = 0`) and `nonBoundaryFaceDeficit` across all
   `(B, e)` rows (`B ∈ {15..19}`), unconditionally proving `deg_D ≤ cap`,
   no adjacent `deg_D = 4` deep pair, `≤ 1` `deg_D = 4` deep site, and
   `B = 16, e = 0` `(4, 9)` exclusions.
3. **Unconditional `m = 29` Corollaries (`201..203`) on `D`**:
   Direct `-2 A_0` shift and coupled `e = 1` impossibility proving all three
   `m = 29` corollaries directly on `D`.
4. **Unconditional Frontend Exclusions (`ooo`, `angle_dlen4`, `short_sep`,
   `three_edge_cap`, `open_chain`, `three_span16`, `gap2`) & Link 1B Closure**:
   Direct realization of outer-cap angle/area exclusions, `maxFanDegree D ≤ gReqByB D.B`,
   exact planar `dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D)`,
   mixed & Cauchy `OB3` core-winding exclusions, pocket conservation, and
   exclusion of multi-deep covers outside the `175`-cell partition.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.Realization

open DiskCovering.N30.Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_lt_upperRadius rho_ge_lower rho_pos
   upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four
   boundary_add_eleven_le)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem site_decomposition face_count_euler
   edge_count_euler deep_neighbor_mem_interior deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_sq scaleFactor_pos_lt_one scaledCenter scaledWitness
   scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   length_smul_of_pos sqDist_smul cross_smul scaled_owner_length_pos
   lemma_B1_radial_band lemma_B1_face_circumradius lemma_B3_scaled lemma_B4_ccw_order
   scaledFaceArea scaledSectorArea scaledSectorArea_normalized
   lemma_B5_area_telescoping lemma_B5_subfamily_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 C1 A0_bounds A0_pos face_area_le_A0 face_deficit_nonneg
   capCharge lemma_2A_ge_two_excess lemma_2A_margin_transfer
   lemma_2B_numeric_constant lemma_2B_adjacent_deg4_deep_deficit
   lemma_2B_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT
  (Box1 Box2 autoCheck1 autoCheck1_sound autoCheck2 autoCheck2_sound)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (betaOfS alphaMax xMax sOfX betaOfX chordSq chordSq_eq_cos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv radialRho_eq_cos_sub_sqrt radialRho_eq_Q
   radialRho_ge_five_halves radialRho_pos hasDerivAt_radialRho
   strictMonoOn_radialRho open_chain_radial_product_ge threeEdgeH
   evalRadialRhoIv evalRadialRhoIv_sound evalThreeEdgeHIv evalThreeEdgeHIv_sound)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (K1GraphParams ValidK1Params residual_graph_conservation
   ob3CoreWindingRHS ob3_winding_exclusion ob3_cauchy_footprint_bound ob3_cauchy_exclusion
   starDeficit starDeficitLo starDeficitLo_sound starDeficit_seven_gt_fifth
   interior_star_deficit_lower interior_star_deficit_le_global
   interior_deg_lt_of_deficit_cap disjoint_stars_excluded_of_deficit_cap
   single_deg4_deficit_gt a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains
   delta44 delta44Plus delta444 delta444Plus delta45
   twentyNine_deficit_shift twentyNine_b17_e1_deg_cap_and_no_deg4
   twentyNine_b16_e0_beats_quad_thresholds twentyNine_b17_d1_e1_open_chain_exclusion
   schurChainStep schur_quadratic_min ooo_angle_cap_impossible)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (fastSqrt fastSqrt_contains u30Num u30Den q30Num q30Den u30Iv q30Iv m30Iv c1Iv
   alpha30Iv beta30Iv ob3AIv ob3BIv ob3CIv asin2MIv
   u30Iv_contains q30Iv_contains m30Iv_contains c1Iv_contains
   alpha30Iv_contains beta30Iv_contains ob3AIv_contains ob3BIv_contains ob3CIv_contains
   checkOB1U30 checkOB1U30_ok ownerFnIv capValDerIv
   deepStarRowsU30 checkDeepStarBudgetU30 checkDeepStarBudgetU30_ok
   oooAngleFrontierRows checkOOOAngleFrontier_ok ooo_angle_frontier_excluded
   oooP0AreaRows checkOOOP0AreaRows_ok checkOOOFrontierComplete_ok
   checkThreeEdgeDomainU30_ok checkThreeEdgeCapAll35_ok
   checkShortSepSingleCaps_ok checkB16TwoLeavesAndB17_ok checkThreeSpan16_ok
   checkGap2Branch3_ok checkOpenChainLemma2A_ok openChainLemma2A_sound
   ob3ExcludedTuples ob3_winding_u30_lt_pi)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (Q0_pos Q0_gt_one inv_Q0_eq_upperRadius alphaMax_Q0_eq alphaMax_Q0_nonneg
   betaOfS_scaledNormRadius scaledFootprintHalfAngle_mem
   sqDist_div_U_sq_eq_chordSq length_vsub_div_two_U_eq_halfChord
   deltaLen chordSq_le_iff_le_deltaLen
   voronoiAdjacent_sqDist_le scaled_voronoiAdjacent_sqDist_lt scaled_voronoiAdjacent_length_lt
   scaled_two_step_sqDist_lt scaled_consecutive_owner_sqDist_lt
   ownerStep chainPolarSpan chainPolarSpan_upper chain_polar_span_eq)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy site_partition_card
   boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one boundaryShift_add
   boundaryNext_prev boundaryPrev_next boundaryPrev_injective boundaryShift_eq_iff
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell isOOOBoundaryEdge oooBoundaryEdges
   shellBoundaryEdges fanDegree zeroFanSites zeroFanCount maxFanDegree
   fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount
   rawOOOEars_face_val forwardQuadCap_face_val backwardQuadCap_face_val
   rawOOOEars_not_next earOwnedEdges earOwnedEdges_card earOwnedEdges_subset_ooo
   earOwnedEdges_pairwiseDisjoint ear_cap_edges_le_ooo ear_cap_leaf_le_B
   pocket_counts_le_shell extractK1GraphParams extractK1GraphParams_valid
   totalFaceArea totalAreaDeficit totalFaceArea_eq_boundary_cross
   scaledFaceArea_eq_sq_mul_area totalFaceArea_eq_scaled_sectors totalAreaDeficit_eq
   deepStarBudgetRow_sound twentyNine_star_deficit_direct
   ss_edge_signedAngle_le oo_chord_signedAngle_le
   deepFaces nonDeepFaces deepCoreBoundary deepCoreBoundary_edges_are_SS
   deepCoreBoundary_winding_two_pi ob3_deepCoreBoundary_card_ge_five
   one_deep_site_degree_ge_five ob3_core_excluded_on_cover)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (gReqByB fMaxPlanarNonOuterplanar C1Bucket MultiDeepCellSpec multiDeepFamilyTable
   multiDeepCellSpecs dddFaces dddFaceCount maxCoreFanDegree maxTipFanDegree
   extractFanRegime extractDomainPoint OutsideMultiDeepCells
   dddFaceCount_eq_zero_of_deepCount_le_two dddFaceCount_le_one_of_deepCount_eq_three
   maxTipFanDegree_eq_zero_of_c1_zero)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic
  (cross dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap
   sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc gram)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
open DiskCovering.Energy.SupportCapacity.UnitCircleFootprint (cosine halfAngle)
open scoped BigOperators Classical

/-! ### Section 1: Fixed-Scale Area Transport, `1 / ρ¹⁰` Radial Variance, and `cap_p` Concavity -/

noncomputable section

/-- Fundamental fixed-scale monotonicity: for any `0 < ρ < upperRadius < 1`,
`scaleFactor ρ ^ 2 * ρ ^ 2 < upperRadius ^ 2`. -/
theorem scaleFactor_sq_mul_rho_sq_lt {ρ : ℝ} (hρ0 : 0 < ρ) (hU : ρ < upperRadius) :
    scaleFactor ρ ^ 2 * ρ ^ 2 < upperRadius ^ 2 := by
  have hu1 : upperRadius < 1 := upperRadius_lt_one
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [scaleFactor_sq hρ0.le hU, div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hid : (1 - upperRadius ^ 2) * ρ ^ 2 - upperRadius ^ 2 * (1 - ρ ^ 2) =
      ρ ^ 2 - upperRadius ^ 2 := by ring
  nlinarith [sq_nonneg ρ, upperRadius_pos]

/-- Every scaled face area divided by `upperRadius²` is strictly less than its
unscaled area divided by `D.rho²`. -/
theorem scaledFaceArea_div_U_sq_lt (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (f : D.Face) :
    scaledFaceArea D f / upperRadius ^ 2 < VoronoiStarArea.area f / D.rho ^ 2 := by
  have hρ : 0 < D.rho := rho_pos D
  have hu : 0 < upperRadius := upperRadius_pos
  have hpos : 0 < VoronoiStarArea.area f := by
    have htri := positiveTriangle_positive D.normalizedCover f
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
    have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
    have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
    have heq : VoronoiStarArea.area f = orient (D.center t.a) (D.center t.b) (D.center t.c) / 2 := by
      change (∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2)) / 2 = _
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    rw [heq]; linarith
  rw [scaledFaceArea_eq_sq_mul_area D f, div_lt_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hρ)]
  have hlt := scaleFactor_sq_mul_rho_sq_lt hρ hU
  nlinarith

/-- Scaled face deficit strictly upper-bounds unscaled normalized face deficit. -/
theorem face_deficit_div_rho_sq_lt_scaled (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (f : D.Face) :
    (A0 * D.rho ^ 2 - VoronoiStarArea.area f) / D.rho ^ 2 <
      A0 - scaledFaceArea D f / upperRadius ^ 2 := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have h := scaledFaceArea_div_U_sq_lt D hU f
  rw [sub_div, mul_div_cancel_right₀ _ hρ2.ne']
  linarith

/-- Every scaled face area divided by `upperRadius²` is strictly less than `A0`. -/
theorem scaledFaceArea_div_U_sq_lt_A0 (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (f : D.Face) :
    scaledFaceArea D f / upperRadius ^ 2 < A0 := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have hle : VoronoiStarArea.area f / D.rho ^ 2 ≤ A0 := by
    rw [div_le_iff₀ hρ2]
    exact face_area_le_A0 D.normalizedCover f
  exact (scaledFaceArea_div_U_sq_lt D hU f).trans_le hle

/-- Sum of scaled boundary sector areas (normalized by `U²`) strictly lower-bounds
`totalFaceArea D / D.rho²`. -/
theorem scaled_sector_sum_lt_normalized_totalFaceArea
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) :
    (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) <
      totalFaceArea D / D.rho ^ 2 := by
  rw [← Finset.sum_div, ← lemma_B5_area_telescoping D, Finset.sum_div]
  unfold totalFaceArea
  rw [Finset.sum_div]
  have hne : (Finset.univ : Finset D.Face).Nonempty := by
    have hf : D.faces.card + D.B + 2 = 2 * D.m := face_count_euler D
    have h7 : 7 ≤ D.B := seven_le_boundary D
    have hB_le : D.B ≤ D.m := by
      rw [← BoundarySites_card D]
      simpa using Finset.card_le_univ (BoundarySites D)
    have hpos : 0 < (Finset.univ : Finset D.Face).card := by
      rw [Finset.card_univ, Fintype.card_coe]
      change 0 < D.faces.card
      omega
    exact Finset.card_pos.mp hpos
  exact Finset.sum_lt_sum_of_nonempty hne fun f _ => scaledFaceArea_div_U_sq_lt D hU f

/-- Direct global area-deficit upper bound from any lower bound on the sum of
scaled boundary sectors. -/
theorem totalAreaDeficit_le_of_scaled_lower (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {L_out : ℝ}
    (hL : L_out ≤ ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) :
    totalAreaDeficit D ≤ ((D.faces.card : ℝ) * A0 - L_out) * D.rho ^ 2 := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have hlt := scaled_sector_sum_lt_normalized_totalFaceArea D hU
  have harea : L_out * D.rho ^ 2 ≤ totalFaceArea D := by
    have h1 : L_out ≤ totalFaceArea D / D.rho ^ 2 := hL.trans hlt.le
    exact (le_div_iff₀ hρ2).mp h1
  rw [totalAreaDeficit_eq D]
  linarith

/-- Exact identity expressing every scaled boundary owner's normalized radius in
terms of `FaceAndRadialOracle.radialRho upperRadius` and its scaled footprint
half-angle `β'_k`. -/
theorem scaledNormRadius_eq_radialRho {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    scaledNormRadius D (D.boundary.owner k) =
      radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k)) := by
  set s := scaledNormRadius D (D.boundary.owner k)
  set β := scaledFootprintHalfAngle D (D.boundary.owner k)
  have hu : 0 < upperRadius := upperRadius_pos
  have hu1 : upperRadius < 1 := upperRadius_lt_one
  have hband := lemma_B1_radial_band D hU k
  have hlen_pos := scaled_owner_length_pos D hU k
  have hβ_mem := scaledFootprintHalfAngle_mem D hU k
  rw [alphaMax_Q0_eq] at hβ_mem
  have hcos_eq : Real.cos β = (s ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * s) := by
    have hb := betaOfS_scaledNormRadius D hU k
    have hβ_eq : β = betaOfS Q0 s := hb.symm
    rw [hβ_eq]
    unfold betaOfS
    have hlo : -1 ≤ (s ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * s) := by
      have hspos : 0 < s := by
        have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
        exact hM.trans hband.1
      have hden : 0 < 2 * Q0 * s := mul_pos (mul_pos two_pos Q0_pos) hspos
      rw [le_div_iff₀ hden]
      nlinarith [sq_nonneg (s + Q0), Q0_gt_one]
    have hhi : (s ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * s) ≤ 1 := by
      have hspos : 0 < s := by
        have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
        exact hM.trans hband.1
      have hden : 0 < 2 * Q0 * s := mul_pos (mul_pos two_pos Q0_pos) hspos
      rw [div_le_one hden]
      have hM : Q0 - 1 < s := hband.1
      have hS : s < Real.sqrt (Q0 ^ 2 - 1) := hband.2
      have hS2 : s ^ 2 < Q0 ^ 2 - 1 := by
        have hnn : 0 ≤ Q0 ^ 2 - 1 := by nlinarith [Q0_gt_one]
        nlinarith [Real.sq_sqrt hnn, hspos]
      nlinarith [sq_nonneg (Q0 - s), Q0_gt_one]
    exact Real.cos_arccos hlo hhi
  have hs_pos : 0 < s := by
    have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    exact hM.trans hband.1
  have hquad : (Q0 * Real.cos β - s) ^ 2 = 1 - Q0 ^ 2 * Real.sin β ^ 2 := by
    have h2 : 2 * Q0 * s * Real.cos β = s ^ 2 + Q0 ^ 2 - 1 := by
      rw [hcos_eq]; field_simp [Q0_pos.ne', hs_pos.ne']
    have hsc := Real.sin_sq_add_cos_sq β
    linear_combination -h2 + Q0 ^ 2 * hsc
  have hdiff_nn : 0 ≤ Q0 * Real.cos β - s := by
    have h2 : 2 * Q0 * s * Real.cos β = s ^ 2 + Q0 ^ 2 - 1 := by
      rw [hcos_eq]; field_simp [Q0_pos.ne', hs_pos.ne']
    have hS2 : s ^ 2 < Q0 ^ 2 - 1 := by
      have hnn : 0 ≤ Q0 ^ 2 - 1 := by nlinarith [Q0_gt_one]
      have hS : s < Real.sqrt (Q0 ^ 2 - 1) := hband.2
      nlinarith [Real.sq_sqrt hnn, hs_pos]
    have hmul : 2 * s * (Q0 * Real.cos β - s) = (Q0 ^ 2 - 1) - s ^ 2 := by linarith
    nlinarith
  have hsqrt : Real.sqrt (1 - Q0 ^ 2 * Real.sin β ^ 2) = Q0 * Real.cos β - s := by
    rw [← hquad, Real.sqrt_sq hdiff_nn]
  rw [radialRho_eq_Q hu]
  change s = Q0 * Real.cos β - Real.sqrt (1 - Q0 ^ 2 * Real.sin β ^ 2)
  rw [hsqrt]
  ring

/-- Every ordinary scaled boundary sector area (normalized by `U²`) is bounded
below by `threeEdgeH upperRadius (scaledPolarGap D k)`. -/
theorem threeEdgeH_le_scaledSectorArea {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    threeEdgeH upperRadius (scaledPolarGap D k) ≤ scaledSectorArea D k / upperRadius ^ 2 := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  have hB3 := lemma_B3_scaled D hU k
  have hB4 := lemma_B4_ccw_order D hU
  have hgap_pos := hB4.2.2.1 k
  have hgap_lt_pi : scaledPolarGap D k < Real.pi := by
    have hcr := hB4.2.1 k
    have hval : scaledPolarGap D k =
        angle (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value; simp [hcr.le]
    rw [hval]
    exact (Geometry.Basic.VectorAngle.angle_pos_lt_pi_of_cross_pos hcr).2
  have hβ1 := scaledFootprintHalfAngle_mem D hU k
  have hβ2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
  rw [alphaMax_Q0_eq] at hβ1 hβ2
  have hprod := open_chain_radial_product_ge hu hu27 hβ1.1 hβ1.2 hβ2.1 hβ2.2 hgap_pos.le hB3.2
  rw [← scaledNormRadius_eq_radialRho D hU k,
      ← scaledNormRadius_eq_radialRho D hU (D.boundary.next k)] at hprod
  have hsin_nn : 0 ≤ Real.sin (scaledPolarGap D k) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hgap_pos.le hgap_lt_pi.le
  rw [scaledSectorArea_normalized D k]
  unfold threeEdgeH
  nlinarith

/-! #### Strict Concavity of `t ↦ (radialRho upperRadius t)⁻¹ ^ 10` & Radial-Variance Bound -/

/-- Exact derivative of `radialLogDeriv r` on `(0, arcsin r)`:
`(b_r)'(t) = r² cos t / (r² - sin² t)^(3/2)`. -/
private theorem hasDerivAt_radialLogDeriv_exact {r t : ℝ} (_hr : 0 < r)
    (hrad : Real.sin t ^ 2 < r ^ 2) :
    HasDerivAt (radialLogDeriv r)
      (r ^ 2 * Real.cos t / ((r ^ 2 - Real.sin t ^ 2) * Real.sqrt (r ^ 2 - Real.sin t ^ 2))) t := by
  have hrad_pos : 0 < r ^ 2 - Real.sin t ^ 2 := sub_pos.mpr hrad
  have hq_pos : 0 < Real.sqrt (r ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hsin_d : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hrad_d : HasDerivAt (fun x => r ^ 2 - Real.sin x ^ 2) (-(2 * Real.sin t * Real.cos t)) t := by
    have h := (hasDerivAt_const t (r ^ 2)).sub (hsin_d.pow 2)
    exact h.congr_deriv (by ring)
  have hq_d : HasDerivAt (fun x => Real.sqrt (r ^ 2 - Real.sin x ^ 2))
      (-(Real.sin t * Real.cos t) / Real.sqrt (r ^ 2 - Real.sin t ^ 2)) t := by
    have h := hrad_d.sqrt hrad_pos.ne'
    exact h.congr_deriv (by field_simp [hq_pos.ne'])
  have hdiv := hsin_d.div hq_d hq_pos.ne'
  refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  have hsq : Real.sqrt (r ^ 2 - Real.sin t ^ 2) ^ 2 = r ^ 2 - Real.sin t ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  field_simp [hq_pos.ne', hrad_pos.ne']
  rw [hsq]
  ring

/-- For `r = upperRadius`, `t ↦ (radialRho upperRadius t)⁻¹ ^ 10` is concave on
`[0, arcsin upperRadius]`. -/
theorem radialRho_inv_pow_ten_concave :
    ConcaveOn ℝ (Set.Icc 0 (Real.arcsin upperRadius))
      (fun t => (radialRho upperRadius t)⁻¹ ^ 10) := by
  set U := upperRadius
  have hu : 0 < U := upperRadius_pos
  have huq : U < 1 / 4 := upperRadius_lt_quarter
  have hu27 : U ≤ 2 / 7 := (huq.trans (by norm_num)).le
  let g : ℝ → ℝ := fun t => (radialRho U t)⁻¹ ^ 10
  let gp : ℝ → ℝ := fun t => -10 * g t * radialLogDeriv U t
  have hcont : ContinuousOn g (Set.Icc 0 (Real.arcsin U)) := by
    have hrC : ContinuousOn (radialRho U) (Set.Icc 0 (Real.arcsin U)) :=
      ((DiskCovering.Energy.SupportCapacity.continuous_radialT U).comp
        (continuous_id.div_const Real.pi)).continuousOn
    exact (hrC.inv₀ fun t ht => (radialRho_pos hu hu27 ht.1 ht.2).ne').pow 10
  have hderiv_g : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.arcsin U), HasDerivAt g (gp t) t := by
    intro t ht
    have hsin_lt : Real.sin t < U := by
      have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, ht.1] : -(Real.pi / 2) ≤ t) (Real.arcsin_le_pi_div_two U) ht.2
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.le.trans ((Real.arcsin_le_pi_div_two U).trans (by linarith [Real.pi_pos])))
    have hrad : Real.sin t ^ 2 < U ^ 2 := by nlinarith
    have hrho_pos := radialRho_pos hu hu27 ht.1.le ht.2.le
    have hd := ((hasDerivAt_radialRho hu.ne' hrad).inv hrho_pos.ne').pow 10
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    dsimp only [gp, g, Pi.inv_apply, Pi.pow_apply]
    field_simp [hrho_pos.ne']
    have h1 : radialRho U t ^ 9 * (radialRho U t)⁻¹ ^ 9 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hrho_pos.ne', one_pow]
    linear_combination -10 * radialLogDeriv U t * h1
  have hderiv_gp_neg : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.arcsin U),
      ∃ d2 < 0, HasDerivAt gp d2 t := by
    intro t ht
    have hsin_lt : Real.sin t < U := by
      have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos, ht.1] : -(Real.pi / 2) ≤ t) (Real.arcsin_le_pi_div_two U) ht.2
      rwa [Real.sin_arcsin (by linarith) (by linarith)] at hs
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (ht.2.trans ((Real.arcsin_le_pi_div_two U).trans_lt (by linarith [Real.pi_pos])))
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans (Real.arcsin_lt_pi_div_two.mpr (by linarith))⟩
    have hrad : Real.sin t ^ 2 < U ^ 2 := by nlinarith
    have hrad_pos : 0 < U ^ 2 - Real.sin t ^ 2 := sub_pos.mpr hrad
    have hq_pos : 0 < Real.sqrt (U ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have hrho_pos := radialRho_pos hu hu27 ht.1.le ht.2.le
    have hg_pos : 0 < g t := pow_pos (inv_pos.mpr hrho_pos) 10
    have hdg := hderiv_g t ht
    have hdb := hasDerivAt_radialLogDeriv_exact hu hrad
    have hprod := (hdg.const_mul (-10)).mul hdb
    refine ⟨_, ?_, hprod⟩
    -- Derivative of gp is `10 * g t * (10 * b^2 - b')`, negative iff `10 * b^2 < b'`.
    have hten_lt : 10 * radialLogDeriv U t ^ 2 <
        U ^ 2 * Real.cos t / ((U ^ 2 - Real.sin t ^ 2) * Real.sqrt (U ^ 2 - Real.sin t ^ 2)) := by
      unfold radialLogDeriv
      rw [div_pow, Real.sq_sqrt hrad_pos.le]
      have hden1 : 0 < U ^ 2 - Real.sin t ^ 2 := hrad_pos
      have hden2 : 0 < (U ^ 2 - Real.sin t ^ 2) * Real.sqrt (U ^ 2 - Real.sin t ^ 2) :=
        mul_pos hrad_pos hq_pos
      rw [← mul_div_assoc, div_lt_div_iff₀ hden1 hden2]
      have hgoal : 10 * Real.sin t ^ 2 * Real.sqrt (U ^ 2 - Real.sin t ^ 2) < U ^ 2 * Real.cos t := by
        have hsq_lt : (10 * Real.sin t ^ 2 * Real.sqrt (U ^ 2 - Real.sin t ^ 2)) ^ 2 <
            (U ^ 2 * Real.cos t) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le, mul_pow]
          have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
          rw [hcos2]
          set x : ℝ := Real.sin t ^ 2 / U ^ 2
          have hx0 : 0 ≤ x := by positivity
          have hx_eq : Real.sin t ^ 2 = x * U ^ 2 := by dsimp [x]; field_simp [hu.ne']
          have hcubic : 27 * x ^ 2 * (1 - x) ≤ 4 := by
            have hid : 4 - 27 * x ^ 2 * (1 - x) = (3 * x - 2) ^ 2 * (3 * x + 1) := by ring
            have hnn : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) := by positivity
            linarith
          have hU4 : 0 < U ^ 4 := pow_pos hu 4
          have hU2 : U ^ 2 < 1 / 16 := by nlinarith
          have hU2_U2 : 400 / 27 * U ^ 2 < 1 - U ^ 2 := by nlinarith
          have h1 : 10 ^ 2 * (Real.sin t ^ 2) ^ 2 * (U ^ 2 - Real.sin t ^ 2) =
              100 * U ^ 6 * (x ^ 2 * (1 - x)) := by rw [hx_eq]; ring
          rw [h1]
          have h2 : 100 * U ^ 6 * (x ^ 2 * (1 - x)) ≤ (400 / 27) * U ^ 6 := by
            have h6 : 0 < U ^ 6 := pow_pos hu 6
            nlinarith
          have h3 : (400 / 27) * U ^ 6 < U ^ 4 * (1 - U ^ 2) := by nlinarith
          have h4 : U ^ 4 * (1 - U ^ 2) < U ^ 4 * (1 - Real.sin t ^ 2) := by nlinarith
          linarith
        nlinarith [mul_pos (sq_pos_of_pos hu) hcos_pos,
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sq_nonneg (Real.sin t))) hq_pos.le]
      nlinarith
    dsimp only [gp]
    have hre : -10 * (-10 * g t * radialLogDeriv U t) * radialLogDeriv U t +
        -10 * g t * (U ^ 2 * Real.cos t /
          ((U ^ 2 - Real.sin t ^ 2) * Real.sqrt (U ^ 2 - Real.sin t ^ 2))) =
        10 * g t * (10 * radialLogDeriv U t ^ 2 -
          U ^ 2 * Real.cos t /
            ((U ^ 2 - Real.sin t ^ 2) * Real.sqrt (U ^ 2 - Real.sin t ^ 2))) := by ring
    rw [hre]
    nlinarith
  have hanti : AntitoneOn (deriv g) (interior (Set.Icc (0 : ℝ) (Real.arcsin U))) := by
    rw [interior_Icc]
    have hcont_gp : ContinuousOn gp (Set.Ioo (0 : ℝ) (Real.arcsin U)) := by
      intro t ht
      obtain ⟨_, _, hd⟩ := hderiv_gp_neg t ht
      exact hd.continuousAt.continuousWithinAt
    have hgp_anti : AntitoneOn gp (Set.Ioo (0 : ℝ) (Real.arcsin U)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hcont_gp
      · intro t ht
        rw [interior_Ioo] at ht
        exact (hderiv_gp_neg t ht).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioo] at ht
        obtain ⟨d2, hd2, hd⟩ := hderiv_gp_neg t ht
        rw [hd.deriv]; exact hd2.le
    intro x hx y hy hxy
    rw [(hderiv_g x hx).deriv, (hderiv_g y hy).deriv]
    exact hgp_anti hx hy hxy
  exact hanti.concaveOn_of_deriv (convex_Icc _ _) hcont
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hderiv_g t ht).differentiableAt.differentiableWithinAt)

private theorem poly10_variance_ge {u : ℝ} (hu_nn : 0 ≤ u) (hu_le : u ≤ 1 / 20) :
    2 ≤ (1 - (9 / 5 : ℝ) * u) ^ 5 *
      (2 + 25 * u + 50 * u ^ 2 + 35 * u ^ 3 + 10 * u ^ 4 + u ^ 5) := by
  have h1m_pos : 0 < 1 - (9 / 5 : ℝ) * u := by linarith
  have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
  have hu3_nn : 0 ≤ u ^ 3 := by positivity
  have hu4_nn : 0 ≤ u ^ 4 := by positivity
  have hu5_nn : 0 ≤ u ^ 5 := by positivity
  have hu2_le : u ^ 2 ≤ 1 / 400 := by
    have := mul_le_mul hu_le hu_le hu_nn (by norm_num)
    linarith [sq u]
  have hu3_le : u ^ 3 ≤ 1 / 8000 := by
    have := mul_le_mul hu2_le hu_le hu_nn (by norm_num)
    rw [show u ^ 3 = u ^ 2 * u by ring]; linarith
  have h1 : 1 - 9 * u + 29 * u ^ 2 ≤ (1 - (9 / 5 : ℝ) * u) ^ 5 := by
    have hid : (1 - (9 / 5 : ℝ) * u) ^ 5 - (1 - 9 * u + 29 * u ^ 2) =
        u ^ 2 * ((17 / 5 : ℝ) - (1458 / 25 : ℝ) * u + (6561 / 125 : ℝ) * u ^ 2 -
          (59049 / 3125 : ℝ) * u ^ 3) := by ring
    have hbr : 0 ≤ (17 / 5 : ℝ) - (1458 / 25 : ℝ) * u + (6561 / 125 : ℝ) * u ^ 2 -
        (59049 / 3125 : ℝ) * u ^ 3 := by linarith
    have := mul_nonneg hu2_nn hbr; linarith
  have h2 : 2 + 25 * u + 50 * u ^ 2 ≤
      2 + 25 * u + 50 * u ^ 2 + 35 * u ^ 3 + 10 * u ^ 4 + u ^ 5 := by linarith
  have h3 : 2 ≤ (1 - 9 * u + 29 * u ^ 2) * (2 + 25 * u + 50 * u ^ 2) := by
    have hid : (1 - 9 * u + 29 * u ^ 2) * (2 + 25 * u + 50 * u ^ 2) - 2 =
        u * (7 - 117 * u + 275 * u ^ 2 + 1450 * u ^ 3) := by ring
    have hbr : 0 ≤ 7 - 117 * u + 275 * u ^ 2 + 1450 * u ^ 3 := by linarith
    have := mul_nonneg hu_nn hbr; linarith
  have h4 := mul_le_mul h1 h2 (by linarith : (0 : ℝ) ≤ 2 + 25 * u + 50 * u ^ 2)
    (pow_nonneg h1m_pos.le 5)
  linarith

/-- **Radial-Variance Product Inequality on `U_30`**:
for any `tA, tD ∈ [0, arcsin U_30]` and `0 ≤ d ≤ tA + tD`,
`ρ(d / 2)² + (9 / 5) * (ρ(tA) - ρ(tD))² ≤ ρ(tA) * ρ(tD)`. -/
theorem radial_variance_product_ge {tA tD d : ℝ}
    (htA : tA ∈ Set.Icc (0 : ℝ) (Real.arcsin upperRadius))
    (htD : tD ∈ Set.Icc (0 : ℝ) (Real.arcsin upperRadius))
    (hd0 : 0 ≤ d) (hd : d ≤ tA + tD) :
    radialRho upperRadius (d / 2) ^ 2 +
      (9 / 5 : ℝ) * (radialRho upperRadius tA - radialRho upperRadius tD) ^ 2 ≤
      radialRho upperRadius tA * radialRho upperRadius tD := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  let a := radialRho upperRadius tA
  let b := radialRho upperRadius tD
  let mid := (tA + tD) / 2
  let m := radialRho upperRadius mid
  have hmid_mem : mid ∈ Set.Icc (0 : ℝ) (Real.arcsin upperRadius) :=
    ⟨by dsimp only [mid]; linarith [htA.1, htD.1], by dsimp only [mid]; linarith [htA.2, htD.2]⟩
  have hd2_mem : d / 2 ∈ Set.Icc (0 : ℝ) (Real.arcsin upperRadius) := ⟨by linarith, by linarith [htA.2, htD.2]⟩
  have hmono := (strictMonoOn_radialRho hu hu27).monotoneOn
  have hd_le_m : radialRho upperRadius (d / 2) ≤ m := hmono hd2_mem hmid_mem (by dsimp [mid]; linarith)
  have h0_le_a : radialRho upperRadius 0 ≤ a := hmono ⟨le_rfl, (Real.arcsin_nonneg.mpr hu.le)⟩ htA htA.1
  have h0_le_b : radialRho upperRadius 0 ≤ b := hmono ⟨le_rfl, (Real.arcsin_nonneg.mpr hu.le)⟩ htD htD.1
  have ha_le_S : a ≤ radialRho upperRadius (Real.arcsin upperRadius) :=
    hmono htA ⟨Real.arcsin_nonneg.mpr hu.le, le_rfl⟩ htA.2
  have hb_le_S : b ≤ radialRho upperRadius (Real.arcsin upperRadius) :=
    hmono htD ⟨Real.arcsin_nonneg.mpr hu.le, le_rfl⟩ htD.2
  have hrho0 : radialRho upperRadius 0 = M0 := by
    rw [radialRho_eq_Q hu, Real.cos_zero, Real.sin_zero]; unfold M0 Q0; norm_num
  have hrhoA : radialRho upperRadius (Real.arcsin upperRadius) = S0 := by
    rw [radialRho_eq_Q hu, Real.sin_arcsin (by linarith) (by linarith [upperRadius_lt_one]),
      Real.cos_arcsin]
    have h1 : (1 / upperRadius) ^ 2 * upperRadius ^ 2 = 1 := by field_simp [hu.ne']
    rw [h1, sub_self, Real.sqrt_zero, sub_zero]
    unfold S0 Q0
    have hid : (1 / upperRadius) ^ 2 - 1 = (1 - upperRadius ^ 2) / upperRadius ^ 2 := by
      field_simp [hu.ne']
    rw [hid, Real.sqrt_div (by nlinarith [upperRadius_lt_one, hu]), Real.sqrt_sq hu.le]
    ring
  rw [hrho0] at h0_le_a h0_le_b
  rw [hrhoA] at ha_le_S hb_le_S
  have ha_pos : 0 < a := radialRho_pos hu hu27 htA.1 htA.2
  have hb_pos : 0 < b := radialRho_pos hu hu27 htD.1 htD.2
  have hm_pos : 0 < m := radialRho_pos hu hu27 hmid_mem.1 hmid_mem.2
  have hd_pos : 0 < radialRho upperRadius (d / 2) := radialRho_pos hu hu27 hd2_mem.1 hd2_mem.2
  have hjensen := radialRho_inv_pow_ten_concave.2 htA htD
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hjensen
  have harg : (1 / 2 : ℝ) * tA + (1 / 2 : ℝ) * tD = mid := by dsimp [mid]; ring
  rw [harg] at hjensen
  have hm10_ineq : m ^ 10 * (a ^ 10 + b ^ 10) ≤ 2 * (a * b) ^ 10 := by
    have hpos_den : 0 < (a * b * m) ^ 10 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hjensen hpos_den.le
    have hlhs : (1 / 2 * a⁻¹ ^ 10 + 1 / 2 * b⁻¹ ^ 10) * (a * b * m) ^ 10 =
        (1 / 2) * m ^ 10 * (a ^ 10 + b ^ 10) := by
      field_simp [ha_pos.ne', hb_pos.ne', hm_pos.ne']; ring
    have hrhs : m⁻¹ ^ 10 * (a * b * m) ^ 10 = (a * b) ^ 10 := by
      field_simp [hm_pos.ne']
    rw [hlhs, hrhs] at hmul
    linarith
  have hM0_lo : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hS0_hi : S0 < (4477 / 1000 : ℝ) := by
    unfold S0 Q0 upperRadius upperRadiusQ; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hM0_pos : 0 < M0 := by linarith
  have hS0_pos : 0 < S0 := by linarith [h0_le_a, ha_le_S]
  let u : ℝ := (a - b) ^ 2 / (a * b)
  have hu_nn : 0 ≤ u := div_nonneg (sq_nonneg _) (mul_pos ha_pos hb_pos).le
  have hu_le : u ≤ 1 / 20 := by
    dsimp [u]
    rw [div_le_iff₀ (mul_pos ha_pos hb_pos)]
    have hfac : 0 ≤ (S0 * a - M0 * b) * (S0 * b - M0 * a) := by
      apply mul_nonneg <;> nlinarith
    have hid : a * b * (S0 - M0) ^ 2 - S0 * M0 * (a - b) ^ 2 =
        (S0 * a - M0 * b) * (S0 * b - M0 * a) := by ring
    have hstep : S0 * M0 * (a - b) ^ 2 ≤ a * b * (S0 - M0) ^ 2 := by linarith
    have hnum : (S0 - M0) ^ 2 ≤ (1 / 20 : ℝ) * (S0 * M0) := by nlinarith
    have hSM_pos : 0 < S0 * M0 := mul_pos hS0_pos hM0_pos
    nlinarith [mul_pos ha_pos hb_pos]
  have h1m_pos : 0 < 1 - (9 / 5 : ℝ) * u := by linarith
  have hpoly_id : (a ^ 10 + b ^ 10) =
      (a * b) ^ 5 * (2 + 25 * u + 50 * u ^ 2 + 35 * u ^ 3 + 10 * u ^ 4 + u ^ 5) := by
    dsimp [u]; field_simp [(mul_pos ha_pos hb_pos).ne']; ring
  have hpoly_ge := poly10_variance_ge hu_nn hu_le
  have hRHS_eq : a * b - (9 / 5 : ℝ) * (a - b) ^ 2 = a * b * (1 - (9 / 5 : ℝ) * u) := by
    dsimp [u]; field_simp [(mul_pos ha_pos hb_pos).ne']
  have hRHS_pos : 0 < a * b - (9 / 5 : ℝ) * (a - b) ^ 2 := by rw [hRHS_eq]; positivity
  have h5_le : m ^ 10 ≤ (a * b - (9 / 5 : ℝ) * (a - b) ^ 2) ^ 5 := by
    have hpos_sum : 0 < a ^ 10 + b ^ 10 := by positivity
    have hcmp : 2 * (a * b) ^ 10 ≤ (a * b - (9 / 5 : ℝ) * (a - b) ^ 2) ^ 5 * (a ^ 10 + b ^ 10) := by
      have hLHS_fac : (a * b - (9 / 5 : ℝ) * (a - b) ^ 2) ^ 5 * (a ^ 10 + b ^ 10) =
          (a * b) ^ 10 * ((1 - (9 / 5 : ℝ) * u) ^ 5 *
            (2 + 25 * u + 50 * u ^ 2 + 35 * u ^ 3 + 10 * u ^ 4 + u ^ 5)) := by
        rw [hRHS_eq, hpoly_id]; ring
      rw [hLHS_fac]
      have hmul := mul_le_mul_of_nonneg_left hpoly_ge (by positivity : (0 : ℝ) ≤ (a * b) ^ 10)
      linarith
    exact le_of_mul_le_mul_right (hm10_ineq.trans hcmp) hpos_sum
  have hm2_le : m ^ 2 ≤ a * b - (9 / 5 : ℝ) * (a - b) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hpow : (a * b - (9 / 5 : ℝ) * (a - b) ^ 2) ^ 5 < (m ^ 2) ^ 5 :=
      pow_lt_pow_left₀ hlt hRHS_pos.le (by decide)
    rw [show (m ^ 2) ^ 5 = m ^ 10 by ring] at hpow
    linarith
  have hd2_le : radialRho upperRadius (d / 2) ^ 2 ≤ m ^ 2 :=
    pow_le_pow_left₀ hd_pos.le hd_le_m 2
  change radialRho upperRadius (d / 2) ^ 2 + (9 / 5 : ℝ) * (a - b) ^ 2 ≤ a * b
  linarith

/-! #### Strict Concavity of `capAngleFn p z` and Single-Edge Face Capacity on `D` -/

/-- Unified single-edge capacity + angle charge function:
`capAngleFn p z = √z / 2 + √(4z - z²) / 4 + p * arcsin(√z / 2)` for `z ∈ [0, 4]`. -/
def capAngleFn (p z : ℝ) : ℝ :=
  Real.sqrt z / 2 + Real.sqrt (4 * z - z ^ 2) / 4 + p * Real.arcsin (Real.sqrt z / 2)

/-- Exact first derivative of `capAngleFn p z` on `(0, 4)`. -/
def capAngleDeriv (p z : ℝ) : ℝ :=
  1 / (4 * Real.sqrt z) + (2 - z + 2 * p) / (4 * Real.sqrt (4 * z - z ^ 2))

/-- Bare single-edge face area capacity `capFn z = √z / 2 + √(4z - z²) / 4`. -/
def capFn (z : ℝ) : ℝ := capAngleFn 0 z

/-- Exact first derivative of `capFn` on `(0, 4)`. -/
def capDeriv (z : ℝ) : ℝ := capAngleDeriv 0 z

theorem capFn_eq (z : ℝ) : capFn z = Real.sqrt z / 2 + Real.sqrt (4 * z - z ^ 2) / 4 := by
  unfold capFn capAngleFn; ring

theorem capDeriv_eq (z : ℝ) :
    capDeriv z = 1 / (4 * Real.sqrt z) + (2 - z) / (4 * Real.sqrt (4 * z - z ^ 2)) := by
  unfold capDeriv capAngleDeriv; ring

theorem hasDerivAt_capAngleFn {p z : ℝ} (hz0 : 0 < z) (hz4 : z < 4) :
    HasDerivAt (capAngleFn p) (capAngleDeriv p z) z := by
  have h4z : 0 < 4 * z - z ^ 2 := by nlinarith
  have hsz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hsr_pos : 0 < Real.sqrt (4 * z - z ^ 2) := Real.sqrt_pos.mpr h4z
  have hd_sz : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
    simpa [one_div] using (hasDerivAt_id z).sqrt hz0.ne'
  have hd_poly : HasDerivAt (fun t => 4 * t - t ^ 2) (4 - 2 * z) z := by
    have h := ((hasDerivAt_id z).const_mul 4).sub ((hasDerivAt_id z).pow 2)
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hd_sr : HasDerivAt (fun t => Real.sqrt (4 * t - t ^ 2))
      ((4 - 2 * z) / (2 * Real.sqrt (4 * z - z ^ 2))) z := by
    have h := hd_poly.sqrt h4z.ne'
    exact h.congr_deriv (by field_simp [hsr_pos.ne'])
  have harg_lt : Real.sqrt z / 2 < 1 := by
    rw [div_lt_one (by norm_num : (0 : ℝ) < 2), Real.sqrt_lt' (by norm_num)]
    linarith
  have hd_half : HasDerivAt (fun t => Real.sqrt t / 2) (1 / (4 * Real.sqrt z)) z := by
    have h := hd_sz.div_const 2
    exact h.congr_deriv (by field_simp [hsz_pos.ne']; ring)
  have hd_asin : HasDerivAt (fun t => Real.arcsin (Real.sqrt t / 2))
      (1 / (2 * Real.sqrt (4 * z - z ^ 2))) z := by
    have h1 := (Real.hasDerivAt_arcsin (by linarith [hsz_pos] : Real.sqrt z / 2 ≠ -1) harg_lt.ne).comp
      z hd_half
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    have hsq_rad : Real.sqrt (1 - (Real.sqrt z / 2) ^ 2) = Real.sqrt (4 - z) / 2 := by
      rw [div_pow, Real.sq_sqrt hz0.le, show 1 - z / 2 ^ 2 = (4 - z) / 4 by ring,
        Real.sqrt_div (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hmul_rt : Real.sqrt z * Real.sqrt (4 - z) = Real.sqrt (4 * z - z ^ 2) := by
      rw [← Real.sqrt_mul hz0.le, show z * (4 - z) = 4 * z - z ^ 2 by ring]
    rw [hsq_rad]
    have h4mz_pos : 0 < Real.sqrt (4 - z) := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsz_pos.ne', h4mz_pos.ne', hsr_pos.ne']
    rw [show 4 * z - z ^ 2 = z * (4 - z) by ring] at hmul_rt
    nlinarith [hmul_rt]
  have htot := ((hd_sz.div_const 2).add (hd_sr.div_const 4)).add (hd_asin.const_mul p)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold capAngleDeriv
  field_simp [hsz_pos.ne', hsr_pos.ne']
  ring

private theorem capAngleDeriv_antitoneOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    AntitoneOn (capAngleDeriv p) (Set.Ioo (0 : ℝ) 4) := by
  have hder2 : ∀ z ∈ Set.Ioo (0 : ℝ) 4, ∃ d2 < 0, HasDerivAt (capAngleDeriv p) d2 z := by
    intro z hz
    have h4z : 0 < 4 * z - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have hsr : 0 < Real.sqrt (4 * z - z ^ 2) := Real.sqrt_pos.mpr h4z
    have hd_sz : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z := by
      simpa [one_div] using (hasDerivAt_id z).sqrt hz.1.ne'
    have hd_t1 : HasDerivAt (fun t => 1 / (4 * Real.sqrt t))
        (-(1 / (8 * z * Real.sqrt z))) z := by
      have h := (hd_sz.const_mul 4).inv (by positivity : 4 * Real.sqrt z ≠ 0)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        dsimp only [Pi.inv_apply]; rw [one_div])).congr_deriv ?_
      have hsq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.1.le
      field_simp [hsz.ne', hz.1.ne']
      rw [hsq]; ring
    have hd_num : HasDerivAt (fun t => 2 - t + 2 * p) (-1) z := by
      have h := ((hasDerivAt_const z (2 : ℝ)).sub (hasDerivAt_id z)).add_const (2 * p)
      exact h.congr_deriv (by ring)
    have hd_poly : HasDerivAt (fun t => 4 * t - t ^ 2) (4 - 2 * z) z := by
      have h := ((hasDerivAt_id z).const_mul 4).sub ((hasDerivAt_id z).pow 2)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hd_sr : HasDerivAt (fun t => Real.sqrt (4 * t - t ^ 2))
        ((4 - 2 * z) / (2 * Real.sqrt (4 * z - z ^ 2))) z := by
      have h := hd_poly.sqrt h4z.ne'
      exact h.congr_deriv (by field_simp [hsr.ne'])
    have hd_t2 := hd_num.div (hd_sr.const_mul 4) (by positivity : 4 * Real.sqrt (4 * z - z ^ 2) ≠ 0)
    have hsum := hd_t1.add hd_t2
    refine ⟨_, ?_, hsum⟩
    have hnum_simp :
        (-1 * (4 * Real.sqrt (4 * z - z ^ 2)) -
          (2 - z + 2 * p) * (4 * ((4 - 2 * z) / (2 * Real.sqrt (4 * z - z ^ 2))))) /
          (4 * Real.sqrt (4 * z - z ^ 2)) ^ 2 =
        -((4 + 2 * p * (2 - z)) / (4 * (4 * z - z ^ 2) * Real.sqrt (4 * z - z ^ 2))) := by
      set s := Real.sqrt (4 * z - z ^ 2)
      have hs_ne : s ≠ 0 := hsr.ne'
      have hs2 : s ^ 2 = 4 * z - z ^ 2 := Real.sq_sqrt h4z.le
      have hden1 : (4 * s) ^ 2 = 16 * (4 * z - z ^ 2) := by rw [mul_pow, hs2]; ring
      have hnum1 : -1 * (4 * s) - (2 - z + 2 * p) * (4 * ((4 - 2 * z) / (2 * s))) =
          -(4 * (4 + 2 * p * (2 - z))) / s := by
        rw [eq_div_iff hs_ne]
        have h1 : (4 * ((4 - 2 * z) / (2 * s))) * s = 2 * (4 - 2 * z) := by
          field_simp [hs_ne]; ring
        have h2 : (-1 * (4 * s) - (2 - z + 2 * p) * (4 * ((4 - 2 * z) / (2 * s)))) * s =
            -(4 * s ^ 2) - (2 - z + 2 * p) * ((4 * ((4 - 2 * z) / (2 * s))) * s) := by ring
        rw [h2, h1, hs2]; ring
      rw [hnum1, hden1]
      field_simp [hs_ne, h4z.ne']
      ring
    rw [hnum_simp]
    have hbr : 0 < 4 + 2 * p * (2 - z) := by nlinarith [hz.1, hz.2]
    have h1 : 0 < 1 / (8 * z * Real.sqrt z) := div_pos one_pos (mul_pos (mul_pos (by norm_num) hz.1) hsz)
    have h2 : 0 < (4 + 2 * p * (2 - z)) / (4 * (4 * z - z ^ 2) * Real.sqrt (4 * z - z ^ 2)) :=
      div_pos hbr (mul_pos (mul_pos (by norm_num) h4z) hsr)
    linarith
  have hcont_d : ContinuousOn (capAngleDeriv p) (Set.Ioo (0 : ℝ) 4) := by
    intro z hz
    exact (hder2 z hz).choose_spec.2.continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hcont_d
  · intro z hz
    rw [interior_Ioo] at hz
    exact (hder2 z hz).choose_spec.2.differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Ioo] at hz
    obtain ⟨d2, hd2, hd⟩ := hder2 z hz
    rw [hd.deriv]; exact hd2.le

/-- **Strict Concavity of `capAngleFn p`** on `[0, 4]` for EVERY `0 ≤ p < 1`. -/
theorem capAngleFn_concaveOn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 4) (capAngleFn p) := by
  have hcont : ContinuousOn (capAngleFn p) (Set.Icc (0 : ℝ) 4) := by
    unfold capAngleFn; fun_prop
  have hanti : AntitoneOn (deriv (capAngleFn p)) (interior (Set.Icc (0 : ℝ) 4)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_capAngleFn hx.1 hx.2).deriv, (hasDerivAt_capAngleFn hy.1 hy.2).deriv]
    exact capAngleDeriv_antitoneOn hp0 hp1 hx hy hxy
  exact hanti.concaveOn_of_deriv (convex_Icc _ _) hcont
    (fun z hz => by
      rw [interior_Icc] at hz
      exact (hasDerivAt_capAngleFn hz.1 hz.2).differentiableAt.differentiableWithinAt)

/-- Universal tangent upper bound for `capAngleFn p`:
for any `0 ≤ p < 1`, `zr ∈ (0, 4)`, and `z ∈ [0, 4]`,
`capAngleFn p z ≤ capAngleFn p zr + capAngleDeriv p zr * (z - zr)`. -/
theorem capAngleFn_le_tangent {p zr z : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hzr0 : 0 < zr) (hzr4 : zr < 4) (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    capAngleFn p z ≤ capAngleFn p zr + capAngleDeriv p zr * (z - zr) := by
  have hanti := capAngleDeriv_antitoneOn hp0 hp1
  have hcont : ContinuousOn (capAngleFn p) (Set.Icc (0 : ℝ) 4) := by
    unfold capAngleFn; fun_prop
  rcases lt_trichotomy z zr with hlt | rfl | hgt
  · have hsub : Set.Icc z zr ⊆ Set.Icc (0 : ℝ) 4 := fun t ht => ⟨hz0.trans ht.1, ht.2.trans hzr4.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (capAngleFn p) (capAngleDeriv p) hlt
      (hcont.mono hsub) (fun t ht => hasDerivAt_capAngleFn (hz0.trans_lt ht.1) (ht.2.trans hzr4))
    have hc_le : capAngleDeriv p zr ≤ capAngleDeriv p c :=
      hanti ⟨hz0.trans_lt hc.1, hc.2.trans hzr4⟩ ⟨hzr0, hzr4⟩ hc.2.le
    have hdiff : 0 < zr - z := sub_pos.mpr hlt
    have hmul : capAngleDeriv p zr * (zr - z) ≤ capAngleFn p zr - capAngleFn p z := by
      rw [← le_div_iff₀ hdiff, ← hslope]; exact hc_le
    linarith
  · simp
  · have hsub : Set.Icc zr z ⊆ Set.Icc (0 : ℝ) 4 := fun t ht => ⟨hzr0.le.trans ht.1, ht.2.trans hz4⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (capAngleFn p) (capAngleDeriv p) hgt
      (hcont.mono hsub) (fun t ht => hasDerivAt_capAngleFn (hzr0.trans ht.1) (ht.2.trans_le hz4))
    have hc_le : capAngleDeriv p c ≤ capAngleDeriv p zr :=
      hanti ⟨hzr0, hzr4⟩ ⟨hzr0.trans hc.1, hc.2.trans_le hz4⟩ hc.1.le
    have hdiff : 0 < z - zr := sub_pos.mpr hgt
    have hmul : capAngleFn p z - capAngleFn p zr ≤ capAngleDeriv p zr * (z - zr) := by
      rw [← div_le_iff₀ hdiff, ← hslope]; exact hc_le
    linarith

/-- Bare face-capacity tangent upper bound (`p = 0`). -/
theorem capFn_le_tangent {zr z : ℝ} (hzr0 : 0 < zr) (hzr4 : zr < 4)
    (hz0 : 0 ≤ z) (hz4 : z ≤ 4) :
    capFn z ≤ capFn zr + capDeriv zr * (z - zr) :=
  capAngleFn_le_tangent le_rfl (by norm_num) hzr0 hzr4 hz0 hz4

/-- Monotonicity of `capFn`: strictly increasing on `[0, 3]` and strictly
decreasing on `[3, 4]`. -/
theorem capFn_monotoneOn_Icc_zero_three : MonotoneOn capFn (Set.Icc (0 : ℝ) 3) := by
  have hcont : ContinuousOn capFn (Set.Icc (0 : ℝ) 3) := by
    unfold capFn capAngleFn; fun_prop
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
  · intro z hz
    rw [interior_Icc] at hz
    exact (hasDerivAt_capAngleFn (p := 0) hz.1 (by linarith [hz.2])).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hd : deriv capFn z = capAngleDeriv 0 z :=
      (hasDerivAt_capAngleFn (p := 0) hz.1 (by linarith [hz.2])).deriv
    rw [hd]
    unfold capAngleDeriv
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
    have h4z : 0 < 4 * z - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsr : 0 < Real.sqrt (4 * z - z ^ 2) := Real.sqrt_pos.mpr h4z
    rw [mul_zero, add_zero]
    by_cases h2 : z ≤ 2
    · positivity
    · have h2z : 0 ≤ z - 2 := by linarith
      have hcmp : (z - 2) * Real.sqrt z ≤ Real.sqrt (4 * z - z ^ 2) := by
        have hsq : ((z - 2) * Real.sqrt z) ^ 2 ≤ (Real.sqrt (4 * z - z ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hz.1.le, Real.sq_sqrt h4z.le]
          nlinarith [hz.1, hz.2]
        nlinarith [mul_nonneg h2z hsz.le, hsr]
      rw [div_add_div _ _ (by positivity) (by positivity)]
      apply div_nonneg _ (by positivity)
      nlinarith

theorem capFn_antitoneOn_Icc_three_four : AntitoneOn capFn (Set.Icc (3 : ℝ) 4) := by
  have hcont : ContinuousOn capFn (Set.Icc (3 : ℝ) 4) := by
    unfold capFn capAngleFn; fun_prop
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
  · intro z hz
    rw [interior_Icc] at hz
    exact (hasDerivAt_capAngleFn (p := 0) (by linarith [hz.1]) hz.2).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hd : deriv capFn z = capAngleDeriv 0 z :=
      (hasDerivAt_capAngleFn (p := 0) (by linarith [hz.1]) hz.2).deriv
    rw [hd]
    unfold capAngleDeriv
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith [hz.1])
    have h4z : 0 < 4 * z - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsr : 0 < Real.sqrt (4 * z - z ^ 2) := Real.sqrt_pos.mpr h4z
    rw [mul_zero, add_zero]
    have hcmp : Real.sqrt (4 * z - z ^ 2) ≤ (z - 2) * Real.sqrt z := by
      have hsq : (Real.sqrt (4 * z - z ^ 2)) ^ 2 ≤ ((z - 2) * Real.sqrt z) ^ 2 := by
        rw [Real.sq_sqrt h4z.le, mul_pow, Real.sq_sqrt (by linarith [hz.1])]
        nlinarith [hz.1, hz.2]
      nlinarith [mul_nonneg (by linarith [hz.1] : 0 ≤ z - 2) hsz.le, hsr]
    rw [div_add_div _ _ (by positivity) (by positivity)]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith

private theorem scaledFaceArea_eq_half_abs_orient {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (f : D.Face) {a b c : Fin D.m} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val) :
    scaledFaceArea D f = |orient (scaledCenter D a) (scaledCenter D b) (scaledCenter D c)| / 2 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hraw : scaledFaceArea D f =
      orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) / 2 := by
    change (∑ e ∈ directedEdges t, cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
    simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
    dsimp [orient, cross, vsub]; ring
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hpos : 0 < orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) := by
    have hsc : orient (scaledCenter D t.a) (scaledCenter D t.b) (scaledCenter D t.c) =
        scaleFactor D.rho ^ 2 * orient (D.center t.a) (D.center t.b) (D.center t.c) := by
      dsimp [orient, cross, vsub, scaledCenter, Prod.smul_mk]; ring
    rw [hsc]
    exact mul_pos (sq_pos_of_pos hlam) (positiveTriangle_positive D.normalizedCover f)
  have hverts : t.vertices = {a, b, c} :=
    (positiveTriangle_vertices f).trans
      (face_vertices_of_three D.normalizedCover f hab hca.symm hcb.symm ha hb hc)
  have hmem (x : Fin D.m) (hx : x ∈ t.vertices) : x = a ∨ x = b ∨ x = c := by
    rw [hverts] at hx; simpa using hx
  have hta := hmem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htb := hmem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have htc := hmem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
  have hne1 : t.a ≠ t.b := ht.1.1
  have hne2 : t.b ≠ t.c := ht.2.1.1
  have hne3 : t.c ≠ t.a := ht.2.2.1
  have hperm (x y z : Point) (hp : 0 < orient x y z)
      (he : orient x y z = orient (scaledCenter D a) (scaledCenter D b) (scaledCenter D c) ∨
        orient x y z = -orient (scaledCenter D a) (scaledCenter D b) (scaledCenter D c)) :
      orient x y z = |orient (scaledCenter D a) (scaledCenter D b) (scaledCenter D c)| := by
    rcases he with h | h
    · rw [h, abs_of_pos (h ▸ hp)]
    · rw [h, abs_of_neg (by linarith)]
  rw [hraw]; congr 1
  rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;>
    rcases htc with htc | htc | htc
  all_goals simp only [hta, htb, htc] at hne1 hne2 hne3 hpos ⊢
  all_goals try exact (hne1 rfl).elim
  all_goals try exact (hne2 rfl).elim
  all_goals try exact (hne3 rfl).elim
  all_goals exact hperm _ _ _ hpos (by dsimp [orient, cross, vsub]; first | (left; ring1) | (right; ring1))

/-- **Direct Single-Edge Face Area Bound on `D` (`capFn`)**:
for any actual face `f: D.Face` containing distinct vertices `a, b`,
`scaledFaceArea D f / U² ≤ capFn (sqDist (c' a) (c' b) / U²)`. -/
theorem scaledFaceArea_div_U_sq_le_capFn {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (f : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ f.val) (hb : b ∈ f.val) :
    scaledFaceArea D f / upperRadius ^ 2 ≤
      capFn (sqDist (scaledCenter D a) (scaledCenter D b) / upperRadius ^ 2) := by
  have hu : 0 < upperRadius := upperRadius_pos
  obtain ⟨c, hc, hca, hcb⟩ := face_exists_third_label f a b
  have harea_eq := scaledFaceArea_eq_half_abs_orient D hU f hab hca hcb ha hb hc
  set pa := scaledCenter D a
  set pb := scaledCenter D b
  set pc := scaledCenter D c
  set o := scaledWitness D f
  have hwa := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_face_equidistance D f ha
  have hwb := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_face_equidistance D f hb
  have hwc := DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.scaled_face_equidistance D f hc
  have hrod := lemma_B1_face_circumradius D hU f (f.labels_mem 0)
  set r := length (vsub o (scaledCenter D (f.labels 0)))
  have hr_lt : r < upperRadius := (div_lt_one hu).mp hrod
  have hr_nn : 0 ≤ r := length_nonneg _
  have hoa : sqDist o pa = r ^ 2 := by rw [sqDist_swap]; exact hwa
  have hob : sqDist o pb = r ^ 2 := by rw [sqDist_swap]; exact hwb
  have hoc : sqDist o pc = r ^ 2 := by rw [sqDist_swap]; exact hwc
  let m : Point := ((pa.1 + pb.1) / 2, (pa.2 + pb.2) / 2)
  let u : Point := vsub pb pa
  let uperp : Point := (-u.2, u.1)
  have hsq_u : sqNorm u = sqDist pa pb := by dsimp [u, sqNorm, vsub, sqDist]; ring
  have hsq_up : sqNorm uperp = sqDist pa pb := by dsimp [uperp, u, sqNorm, vsub, sqDist]; ring
  have hlen_up : length uperp = length u := by unfold length; rw [hsq_up, hsq_u]
  have hpyth : sqNorm (vsub o m) + sqDist pa pb / 4 = r ^ 2 := by
    have hid : 2 * (sqNorm (vsub o m) + sqDist pa pb / 4) = sqDist o pa + sqDist o pb := by
      dsimp [m, sqNorm, vsub, sqDist]; ring
    rw [hoa, hob] at hid; linarith
  have hlen_u_le : length u ≤ 2 * upperRadius := by
    have h1 : sqDist pa pb ≤ 4 * upperRadius ^ 2 := by
      nlinarith [sqNorm_nonneg (vsub o m), hr_lt, hr_nn]
    have h2 : length u ^ 2 ≤ (2 * upperRadius) ^ 2 := by rw [length_sq, hsq_u]; linarith
    nlinarith [length_nonneg u]
  have hom_le : length (vsub o m) ≤ Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4) := by
    unfold length
    exact Real.sqrt_le_sqrt (by nlinarith [hr_lt, hr_nn])
  have hco_le : length (vsub pc o) ≤ upperRadius := by
    have hsq : length (vsub pc o) ^ 2 = r ^ 2 := by
      rw [length_sq, show sqNorm (vsub pc o) = sqDist o pc by dsimp [sqNorm, vsub, sqDist]; ring, hoc]
    nlinarith [length_nonneg (vsub pc o), hr_lt, hr_nn]
  have horient_eq : orient pa pb pc = dot uperp (vsub pc o) + dot uperp (vsub o m) := by
    dsimp [orient, cross, uperp, u, m, dot, vsub]; ring
  have habs1 : |dot uperp (vsub pc o)| ≤ length u * upperRadius := by
    have h1 := dot_le_length_mul uperp (vsub pc o)
    have h2 := dot_le_length_mul uperp (vsub o pc)
    have hneg : dot uperp (vsub o pc) = -dot uperp (vsub pc o) := by dsimp [dot, vsub]; ring
    rw [hlen_up] at h1 h2
    rw [hneg, length_vsub_swap o pc] at h2
    have h3 : length u * length (vsub pc o) ≤ length u * upperRadius :=
      mul_le_mul_of_nonneg_left hco_le (length_nonneg u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |dot uperp (vsub o m)| ≤ length u * Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4) := by
    have h1 := dot_le_length_mul uperp (vsub o m)
    have h2 := dot_le_length_mul uperp (vsub m o)
    have hneg : dot uperp (vsub m o) = -dot uperp (vsub o m) := by dsimp [dot, vsub]; ring
    rw [hlen_up] at h1 h2
    rw [hneg, length_vsub_swap m o] at h2
    have h3 : length u * length (vsub o m) ≤
        length u * Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4) :=
      mul_le_mul_of_nonneg_left hom_le (length_nonneg u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have horient_le : |orient pa pb pc| / 2 ≤
      (length u * upperRadius + length u * Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4)) / 2 := by
    rw [horient_eq]
    have htri := (abs_add_le (dot uperp (vsub pc o)) (dot uperp (vsub o m))).trans (add_le_add habs1 habs2)
    linarith
  set z := sqDist pa pb / upperRadius ^ 2
  have hz0 : 0 ≤ z := div_nonneg (by dsimp [sqDist]; positivity) (sq_nonneg _)
  have hlu_eq : length u = upperRadius * Real.sqrt z := by
    have hsq : length u ^ 2 = (upperRadius * Real.sqrt z) ^ 2 := by
      rw [length_sq, hsq_u, mul_pow, Real.sq_sqrt hz0]
      dsimp [z]; field_simp [hu.ne']
    nlinarith [length_nonneg u, mul_nonneg hu.le (Real.sqrt_nonneg z)]
  have hz4 : z ≤ 4 := by
    dsimp [z]; rw [div_le_iff₀ (sq_pos_of_pos hu)]
    have h1 : sqDist pa pb = length u ^ 2 := by rw [length_sq, hsq_u]
    nlinarith [length_nonneg u, hlen_u_le]
  have h4mz : 0 ≤ 4 - z := by linarith
  have hrt_eq : length u * Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4) =
      upperRadius ^ 2 * Real.sqrt (4 * z - z ^ 2) / 2 := by
    have h1 : upperRadius ^ 2 - sqDist pa pb / 4 = upperRadius ^ 2 * (4 - z) / 4 := by
      dsimp [z]; field_simp [hu.ne']
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hlu_eq, h1, Real.sqrt_div (mul_nonneg (sq_nonneg upperRadius) h4mz),
      Real.sqrt_mul (sq_nonneg upperRadius), Real.sqrt_sq hu.le, hsq4]
    have hmul : Real.sqrt z * Real.sqrt (4 - z) = Real.sqrt (4 * z - z ^ 2) := by
      rw [← Real.sqrt_mul hz0, show z * (4 - z) = 4 * z - z ^ 2 by ring]
    have hrew : upperRadius * Real.sqrt z * (upperRadius * Real.sqrt (4 - z) / 2) =
        upperRadius ^ 2 * (Real.sqrt z * Real.sqrt (4 - z)) / 2 := by ring
    rw [hrew, hmul]
  rw [harea_eq, capFn_eq, div_le_iff₀ (sq_pos_of_pos hu)]
  have hrhs : (Real.sqrt z / 2 + Real.sqrt (4 * z - z ^ 2) / 4) * upperRadius ^ 2 =
      (length u * upperRadius + length u * Real.sqrt (upperRadius ^ 2 - sqDist pa pb / 4)) / 2 := by
    rw [hrt_eq, hlu_eq]; ring
  linarith

end

/-! ### Section 2: Reusable Pure-Kernel 1D/2D Evaluators for Frontend Area Budgets -/

/-- Outward `FixedIv` enclosure of `capFn z` for `z ∈ (0, 4)`. -/
def evalCapIv (zIv : FixedIv) : Option FixedIv :=
  let rad := FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)
  if zIv.lo < 0 || rad.lo < 0 then none
  else
    match fastSqrt zIv, fastSqrt rad with
    | some rt, some r => some (FixedIv.add (FixedIv.divPosInt rt 2) (FixedIv.divPosInt r 4))
    | _, _ => none

/-- Outward `FixedIv` enclosure of `capDeriv z` for `z ∈ (0, 4)`. -/
def evalCapDerivIv (zIv : FixedIv) : Option FixedIv :=
  let rad := FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)
  if zIv.lo ≤ 0 || rad.lo ≤ 0 then none
  else
    match fastSqrt zIv, fastSqrt rad with
    | some rt, some r =>
      match FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt),
            FixedIv.div (FixedIv.sub (FixedIv.ofInt 2) zIv) (FixedIv.scaleInt 4 r) with
      | some t1, some t2 => some (FixedIv.add t1 t2)
      | _, _ => none
    | _, _ => none

theorem evalCapIv_sound {zIv res : FixedIv} {z : ℝ}
    (he : evalCapIv zIv = some res) (hz : zIv.Contains z) :
    res.Contains (capFn z) := by
  unfold evalCapIv at he
  by_cases hbad : (zIv.lo < 0 || (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo < 0) = true
  · simp [hbad] at he
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he
  cases h1 : fastSqrt zIv with
  | none => simp [h1] at he
  | some rt =>
    cases h2 : fastSqrt (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)) with
    | none => simp [h1, h2] at he
    | some r =>
      simp only [h1, h2, Option.some.injEq] at he
      subst he
      have hrad : (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).Contains (4 * z - z ^ 2) := by
        have h4 : (FixedIv.scaleInt 4 zIv).Contains (4 * z) := by
          simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hz
        exact FixedIv.sub_contains h4 (FixedIv.sq_contains hz)
      have hrt := (fastSqrt_contains h1 hz).1
      have hr := (fastSqrt_contains h2 hrad).1
      rw [capFn_eq]
      exact FixedIv.add_contains
        (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hrt)
        (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr)

theorem evalCapDerivIv_sound {zIv res : FixedIv} {z : ℝ}
    (he : evalCapDerivIv zIv = some res) (hz : zIv.Contains z) :
    res.Contains (capDeriv z) := by
  unfold evalCapDerivIv at he
  by_cases hbad : (zIv.lo ≤ 0 || (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo ≤ 0) = true
  · simp [hbad] at he
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he
  cases h1 : fastSqrt zIv with
  | none => simp [h1] at he
  | some rt =>
    cases h2 : fastSqrt (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)) with
    | none => simp [h1, h2] at he
    | some r =>
      cases h3 : FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt) with
      | none => simp [h1, h2, h3] at he
      | some t1 =>
        cases h4 : FixedIv.div (FixedIv.sub (FixedIv.ofInt 2) zIv) (FixedIv.scaleInt 4 r) with
        | none => simp [h1, h2, h3, h4] at he
        | some t2 =>
          simp only [h1, h2, h3, h4, Option.some.injEq] at he
          subst he
          have hrad : (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).Contains (4 * z - z ^ 2) := by
            have h4z : (FixedIv.scaleInt 4 zIv).Contains (4 * z) := by
              simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hz
            exact FixedIv.sub_contains h4z (FixedIv.sq_contains hz)
          have hrt := (fastSqrt_contains h1 hz).1
          have hr := (fastSqrt_contains h2 hrad).1
          have h4rt : (FixedIv.scaleInt 4 rt).Contains (4 * Real.sqrt z) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hrt
          have h4r : (FixedIv.scaleInt 4 r).Contains (4 * Real.sqrt (4 * z - z ^ 2)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hr
          have h2z : (FixedIv.sub (FixedIv.ofInt 2) zIv).Contains (2 - z) := by
            simpa only [Int.cast_ofNat] using FixedIv.sub_contains (FixedIv.ofInt_contains 2) hz
          have ht1 := (FixedIv.div_contains h3 FixedIv.one_contains h4rt).1
          have ht2 := (FixedIv.div_contains h4 h2z h4r).1
          rw [capDeriv_eq]
          exact FixedIv.add_contains ht1 ht2

/-- Kernel-fast outward enclosure of `radialRho upperRadius t` using `fastSqrt`
and `clampNonneg` so the right endpoint `t = arcsin upperRadius` never fails. -/
def evalFastRhoIv (tIv : FixedIv) : Option FixedIv :=
  let rad := FixedIv.clampNonneg (FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv)))
  match fastSqrt rad with
  | none => none
  | some qIv => FixedIv.div (FixedIv.sub (FixedIv.cos tIv) qIv) u30Iv

/-- Kernel-fast outward enclosure of `radialLogDeriv upperRadius t` on the strict
interior where `upperRadius² - sin² t > 0`. -/
def evalFastLogDerivIv (tIv : FixedIv) : Option FixedIv :=
  let rad := FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv))
  if rad.lo ≤ 0 then none
  else
    match fastSqrt rad with
    | none => none
    | some qIv => FixedIv.div (FixedIv.sin tIv) qIv

theorem evalFastRhoIv_sound {tIv res : FixedIv} {t : ℝ}
    (he : evalFastRhoIv tIv = some res) (ht : tIv.Contains t)
    (hrad_nn : 0 ≤ upperRadius ^ 2 - Real.sin t ^ 2) :
    res.Contains (radialRho upperRadius t) := by
  unfold evalFastRhoIv at he
  dsimp only at he
  cases hsq : fastSqrt (FixedIv.clampNonneg (FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv)))) with
  | none => rw [hsq] at he; cases he
  | some qIv =>
    rw [hsq] at he
    have hrad0 := FixedIv.sub_contains (FixedIv.sq_contains u30Iv_contains)
      (FixedIv.sq_contains (FixedIv.sin_contains ht))
    have hrad := FixedIv.clampNonneg_contains hrad0 hrad_nn
    have hqC := (fastSqrt_contains hsq hrad).1
    have hdivC := (FixedIv.div_contains he (FixedIv.sub_contains (FixedIv.cos_contains ht) hqC)
      u30Iv_contains).1
    rwa [← radialRho_eq_cos_sub_sqrt] at hdivC

theorem evalFastLogDerivIv_sound {tIv res : FixedIv} {t : ℝ}
    (he : evalFastLogDerivIv tIv = some res) (ht : tIv.Contains t) :
    res.Contains (radialLogDeriv upperRadius t) ∧ Real.sin t ^ 2 < upperRadius ^ 2 := by
  unfold evalFastLogDerivIv at he
  dsimp only at he
  by_cases hle : (FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv))).lo ≤ 0
  · simp only [hle, ↓reduceIte] at he; cases he
  simp only [hle, ↓reduceIte] at he
  have hrad_pos : 0 < upperRadius ^ 2 - Real.sin t ^ 2 := by
    have hrad0 := FixedIv.sub_contains (FixedIv.sq_contains u30Iv_contains)
      (FixedIv.sq_contains (FixedIv.sin_contains ht))
    have hpos_lo : (0 : ℝ) < ((FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv))).lo : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast (lt_of_not_ge hle)) S_pos_real
    exact hpos_lo.trans_le hrad0.1
  cases hsq : fastSqrt (FixedIv.sub (FixedIv.sq u30Iv) (FixedIv.sq (FixedIv.sin tIv))) with
  | none => rw [hsq] at he; cases he
  | some qIv =>
    rw [hsq] at he
    have hrad0 := FixedIv.sub_contains (FixedIv.sq_contains u30Iv_contains)
      (FixedIv.sq_contains (FixedIv.sin_contains ht))
    have hqC := (fastSqrt_contains hsq hrad0).1
    have hdivC := (FixedIv.div_contains he (FixedIv.sin_contains ht) hqC).1
    exact ⟨hdivC, by linarith⟩


/-- Soundness of `Frontend.IntervalChecks.capValDerIv`: encloses `(capFn z, capDeriv z)`. -/
theorem capValDerIv_sound {zIv vIv dIv : FixedIv} {z : ℝ}
    (he : capValDerIv zIv = some (vIv, dIv)) (hz : zIv.Contains z) :
    vIv.Contains (capFn z) ∧ dIv.Contains (capDeriv z) ∧ 0 < z ∧ z < 4 := by
  unfold capValDerIv at he
  dsimp only at he
  by_cases hbad : (zIv.lo ≤ 0 || (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo ≤ 0) = true
  · simp [hbad] at he
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he
  have hnot : ¬ (zIv.lo ≤ 0 ∨ (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).lo ≤ 0) := by
    simpa [Bool.or_eq_true] using hbad
  have hz0 : 0 < z := lt_of_lt_of_le
    (div_pos (by exact_mod_cast (lt_of_not_ge fun h => hnot (Or.inl h))) S_pos_real) hz.1
  have hradC : (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)).Contains (4 * z - z ^ 2) :=
    FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hz)
      (FixedIv.sq_contains hz)
  have h4z : 0 < 4 * z - z ^ 2 := lt_of_lt_of_le
    (div_pos (by exact_mod_cast (lt_of_not_ge fun h => hnot (Or.inr h))) S_pos_real) hradC.1
  have hz4 : z < 4 := by nlinarith
  cases h1 : fastSqrt zIv with
  | none => simp [h1] at he
  | some rt =>
    cases h2 : fastSqrt (FixedIv.sub (FixedIv.scaleInt 4 zIv) (FixedIv.sq zIv)) with
    | none => simp [h1, h2] at he
    | some r =>
      cases h3 : FixedIv.div FixedIv.one (FixedIv.scaleInt 4 rt) with
      | none => simp [h1, h2, h3] at he
      | some t1 =>
        cases h4 : FixedIv.div (FixedIv.sub (FixedIv.ofInt 2) zIv) (FixedIv.scaleInt 4 r) with
        | none => simp [h1, h2, h3, h4] at he
        | some t2 =>
          simp only [h1, h2, h3, h4, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          have hrt := (fastSqrt_contains h1 hz).1
          have hr := (fastSqrt_contains h2 hradC).1
          have h4rt : (FixedIv.scaleInt 4 rt).Contains (4 * Real.sqrt z) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hrt
          have h4r : (FixedIv.scaleInt 4 r).Contains (4 * Real.sqrt (4 * z - z ^ 2)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hr
          have h2z : (FixedIv.sub (FixedIv.ofInt 2) zIv).Contains (2 - z) := by
            simpa only [Int.cast_ofNat] using FixedIv.sub_contains (FixedIv.ofInt_contains 2) hz
          have ht1 := (FixedIv.div_contains h3 FixedIv.one_contains h4rt).1
          have ht2 := (FixedIv.div_contains h4 h2z h4r).1
          refine ⟨?_, ?_, hz0, hz4⟩
          · rw [capFn_eq]
            exact FixedIv.add_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hrt)
              (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hr)
          · rw [capDeriv_eq]
            exact FixedIv.add_contains ht1 ht2

/-- Soundness of `Frontend.IntervalChecks.ownerFnIv` at scale `q30Iv` (`Q0 = 1 / upperRadius`):
simultaneously encloses `(ρ(d/2), b_Q(d/2), threeEdgeH U d, (threeEdgeH U)' d)`. -/
theorem ownerFnIv_sound {dIv fIv lpIv hIv hpIv : FixedIv} {d : ℝ}
    (he : ownerFnIv q30Iv dIv = some (fIv, lpIv, hIv, hpIv)) (hd : dIv.Contains d) :
    fIv.Contains (radialRho upperRadius (d / 2)) ∧
    lpIv.Contains (radialLogDeriv upperRadius (d / 2)) ∧
    hIv.Contains (threeEdgeH upperRadius d) ∧
    hpIv.Contains ((1 / 2 : ℝ) * radialRho upperRadius (d / 2) ^ 2 *
      (radialLogDeriv upperRadius (d / 2) * Real.sin d + Real.cos d)) ∧
    Real.sin (d / 2) ^ 2 < upperRadius ^ 2 := by
  unfold ownerFnIv at he
  dsimp only at he
  set half := FixedIv.divPosInt dIv 2
  have hhalf : half.Contains (d / 2) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
  set qsh := FixedIv.mul q30Iv (FixedIv.sin half)
  have hqsh : qsh.Contains (Q0 * Real.sin (d / 2)) :=
    FixedIv.mul_contains q30Iv_contains (FixedIv.sin_contains hhalf)
  set rad := FixedIv.sub FixedIv.one (FixedIv.sq qsh)
  have hradC : rad.Contains (1 - (Q0 * Real.sin (d / 2)) ^ 2) :=
    FixedIv.sub_contains FixedIv.one_contains (FixedIv.sq_contains hqsh)
  by_cases hle : rad.lo ≤ 0
  · simp only [hle, ↓reduceIte] at he; cases he
  simp only [hle, ↓reduceIte] at he
  have hrad_pos : 0 < 1 - (Q0 * Real.sin (d / 2)) ^ 2 := lt_of_lt_of_le
    (div_pos (by exact_mod_cast (lt_of_not_ge hle)) S_pos_real) hradC.1
  have hu : 0 < upperRadius := upperRadius_pos
  have hsin_lt : Real.sin (d / 2) ^ 2 < upperRadius ^ 2 := by
    unfold Q0 at hrad_pos
    rw [mul_pow, one_div_pow] at hrad_pos
    have hmul := mul_pos hrad_pos (sq_pos_of_pos hu)
    have heq : (1 - 1 / upperRadius ^ 2 * Real.sin (d / 2) ^ 2) * upperRadius ^ 2 =
        upperRadius ^ 2 - Real.sin (d / 2) ^ 2 := by field_simp [hu.ne']
    linarith
  cases hsq : fastSqrt rad with
  | none => rw [hsq] at he; cases he
  | some den =>
    rw [hsq] at he
    dsimp only at he
    cases hdiv : FixedIv.div qsh den with
    | none => rw [hdiv] at he; cases he
    | some lp =>
      rw [hdiv] at he
      dsimp only at he
      injection he with hres
      rcases Prod.mk.inj hres with ⟨rfl, hres2⟩
      rcases Prod.mk.inj hres2 with ⟨rfl, hres3⟩
      rcases Prod.mk.inj hres3 with ⟨rfl, rfl⟩
      have hdenC := (fastSqrt_contains hsq hradC).1
      have hlpC0 := (FixedIv.div_contains hdiv hqsh hdenC).1
      have hrt_eq : Real.sqrt (1 - (Q0 * Real.sin (d / 2)) ^ 2) =
          Q0 * Real.sqrt (upperRadius ^ 2 - Real.sin (d / 2) ^ 2) := by
        have h1 : 1 - (Q0 * Real.sin (d / 2)) ^ 2 = Q0 ^ 2 * (upperRadius ^ 2 - Real.sin (d / 2) ^ 2) := by
          unfold Q0; field_simp [hu.ne']
        have hQpos : 0 < Q0 := by unfold Q0; positivity
        rw [h1, Real.sqrt_mul (sq_nonneg Q0), Real.sqrt_sq hQpos.le]
      have hlp_eq : Q0 * Real.sin (d / 2) / Real.sqrt (1 - (Q0 * Real.sin (d / 2)) ^ 2) =
          radialLogDeriv upperRadius (d / 2) := by
        have hQpos : 0 < Q0 := by unfold Q0; positivity
        unfold radialLogDeriv
        rw [hrt_eq, mul_div_mul_left _ _ hQpos.ne']
      rw [hlp_eq] at hlpC0
      have hfC0 := FixedIv.sub_contains (FixedIv.mul_contains q30Iv_contains (FixedIv.cos_contains hhalf)) hdenC
      have hf_eq : Q0 * Real.cos (d / 2) - Real.sqrt (1 - (Q0 * Real.sin (d / 2)) ^ 2) =
          radialRho upperRadius (d / 2) := by
        rw [radialRho_eq_Q hu, mul_pow]
        unfold Q0; ring_nf
      rw [hf_eq] at hfC0
      have hs2 := FixedIv.sin_contains hd
      have hc2 := FixedIv.cos_contains hd
      have hf2 := FixedIv.sq_contains hfC0
      have hhC := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2 hs2)
      have hhpC := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
        (FixedIv.mul_contains hf2 (FixedIv.add_contains (FixedIv.mul_contains hlpC0 hs2) hc2))
      refine ⟨hfC0, hlpC0, ?_, ?_, hsin_lt⟩
      · unfold threeEdgeH; convert hhC using 1; norm_num; ring
      · convert hhpC using 1; norm_num; ring

noncomputable section

/-! ### Section 2B: Pure-Convexity Engine for Single-Tangent Outer Area Bounds -/

/-- Supporting-tangent inequality for any continuous convex function on `[a, b]`
that is differentiable at an interior point `x₀ ∈ (a, b)`:
`f x₀ + f' * (x - x₀) ≤ f x` for all `x ∈ [a, b]`. -/
theorem convex_tangent_le {f : ℝ → ℝ} {a b x₀ f' x : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc a b) f)
    (hx₀ : x₀ ∈ Set.Ioo a b) (hd : HasDerivAt f f' x₀)
    (hx : x ∈ Set.Icc a b) :
    f x₀ + f' * (x - x₀) ≤ f x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have htend : Filter.Tendsto (slope f x₀) (nhdsWithin x₀ (Set.Iio x₀)) (nhds f') :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono x₀ fun y (hy : y < x₀) => ne_of_lt hy)
    have hconst : ∀ᶠ y in nhdsWithin x₀ (Set.Iio x₀),
        (f x - f x₀) / (x - x₀) ≤ slope f x₀ y := by
      have hopen : Set.Ioo x x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) :=
        Ioo_mem_nhdsLT hlt
      filter_upwards [hopen] with y hy
      rw [slope_def_field]
      exact hconv.secant_mono ⟨hx₀.1.le, hx₀.2.le⟩ hx
        ⟨hx.1.trans hy.1.le, hy.2.le.trans hx₀.2.le⟩ (ne_of_lt hlt) (ne_of_lt hy.2) hy.1.le
    have hle : (f x - f x₀) / (x - x₀) ≤ f' :=
      ge_of_tendsto htend hconst
    have hneg : x - x₀ < 0 := sub_neg.mpr hlt
    have := mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at this
    linarith
  · linarith
  · have htend : Filter.Tendsto (slope f x₀) (nhdsWithin x₀ (Set.Ioi x₀)) (nhds f') :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono x₀ fun y (hy : x₀ < y) => ne_of_gt hy)
    have hconst : ∀ᶠ y in nhdsWithin x₀ (Set.Ioi x₀),
        slope f x₀ y ≤ (f x - f x₀) / (x - x₀) := by
      have hopen : Set.Ioo x₀ x ∈ nhdsWithin x₀ (Set.Ioi x₀) :=
        Ioo_mem_nhdsGT hgt
      filter_upwards [hopen] with y hy
      rw [slope_def_field]
      exact hconv.secant_mono ⟨hx₀.1.le, hx₀.2.le⟩
        ⟨hx₀.1.le.trans hy.1.le, hy.2.le.trans hx.2⟩ hx (ne_of_gt hy.1) (ne_of_gt hgt) hy.2.le
    have hle : f' ≤ (f x - f x₀) / (x - x₀) :=
      le_of_tendsto htend hconst
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have := mul_le_mul_of_nonneg_right hle hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at this
    linarith

/-- Taxed ordinary-edge radial function `g_b(d) = (1/2) ρ(d/2)² (sin d - 4 b (1 - cos d))`. -/
def taxedOrdFn (b d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (d / 2) ^ 2 * (Real.sin d - 4 * b * (1 - Real.cos d))

/-- Exact derivative of `taxedOrdFn b` on `[0, 2 arcsin U_30)`. -/
def taxedOrdDeriv (b d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (d / 2) ^ 2 *
    (radialLogDeriv upperRadius (d / 2) * (Real.sin d - 4 * b * (1 - Real.cos d)) +
      (Real.cos d - 4 * b * Real.sin d))

theorem taxedOrdFn_zero_eq_threeEdgeH (d : ℝ) :
    taxedOrdFn 0 d = threeEdgeH upperRadius d := by
  unfold taxedOrdFn threeEdgeH; ring

private theorem radialLogDeriv_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.arcsin upperRadius) :
    Real.sin t ^ 2 < upperRadius ^ 2 ∧
    Q0 * Real.sin t ≤ radialLogDeriv upperRadius t ∧
    HasDerivAt (radialLogDeriv upperRadius)
      (upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))) t ∧
    Q0 * Real.cos t ≤
      upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have ha_le : Real.arcsin upperRadius < Real.pi / 2 := by
    have := Real.arcsin_lt_arcsin (by linarith [upperRadius_pos]) upperRadius_lt_one le_rfl
    rwa [Real.arcsin_one] at this
  have hst_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht1.le.trans (by linarith [Real.pi_pos]))
  have hct_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht1.trans ha_le⟩
  have hst_lt : Real.sin t < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) ha_le.le ht1
    rwa [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at h
  have hrad : Real.sin t ^ 2 < upperRadius ^ 2 := by nlinarith
  have hrad_pos : 0 < upperRadius ^ 2 - Real.sin t ^ 2 := by linarith
  have hrt_pos : 0 < Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hrt_le : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤ upperRadius := by
    calc Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)
        ≤ Real.sqrt (upperRadius ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = upperRadius := Real.sqrt_sq hu.le
  have hbq_ge : Q0 * Real.sin t ≤ radialLogDeriv upperRadius t := by
    unfold Q0 radialLogDeriv
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left hst_nn hrt_pos hrt_le
  have hd_rad : HasDerivAt (fun y => upperRadius ^ 2 - Real.sin y ^ 2)
      (-2 * Real.sin t * Real.cos t) t := by
    have h := (hasDerivAt_const t (upperRadius ^ 2)).sub ((Real.hasDerivAt_sin t).pow 2)
    exact h.congr_deriv (by ring)
  have hd_rt : HasDerivAt (fun y => Real.sqrt (upperRadius ^ 2 - Real.sin y ^ 2))
      (-(Real.sin t * Real.cos t) / Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) t := by
    have h := hd_rad.sqrt hrad_pos.ne'
    exact h.congr_deriv (by field_simp [hrt_pos.ne'])
  have hd_bq : HasDerivAt (radialLogDeriv upperRadius)
      (upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))) t := by
    have h := (Real.hasDerivAt_sin t).div hd_rt hrt_pos.ne'
    refine h.congr_deriv ?_
    have hsq : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ^ 2 = upperRadius ^ 2 - Real.sin t ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    rw [hsq]
    field_simp [hrad_pos.ne', hrt_pos.ne']
    linarith [hsq]
  have hbqp_ge : Q0 * Real.cos t ≤
      upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) := by
    unfold Q0
    rw [one_div_mul_eq_div, div_le_div_iff₀ hu (mul_pos hrad_pos hrt_pos)]
    have hden_le : (upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤
        upperRadius ^ 3 := by
      have h1 : upperRadius ^ 2 - Real.sin t ^ 2 ≤ upperRadius ^ 2 := by nlinarith
      have h2 := mul_le_mul h1 hrt_le hrt_pos.le (sq_nonneg upperRadius)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hden_le hct_pos.le
    nlinarith
  exact ⟨hrad, hbq_ge, hd_bq, hbqp_ge⟩

theorem hasDerivAt_taxedOrdFn {b d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 2 * Real.arcsin upperRadius) :
    HasDerivAt (taxedOrdFn b) (taxedOrdDeriv b d) d := by
  obtain ⟨hrad, _, _, _⟩ := radialLogDeriv_bounds (t := d / 2) (by linarith) (by linarith)
  have hhalf : HasDerivAt (fun y => y / 2) (1 / 2) d := by
    simpa using (hasDerivAt_id d).div_const 2
  have hdr := ((hasDerivAt_radialRho upperRadius_pos.ne' hrad).comp d hhalf).pow 2
  have hdw : HasDerivAt (fun y => Real.sin y - 4 * b * (1 - Real.cos y))
      (Real.cos d - 4 * b * Real.sin d) d := by
    have h := (Real.hasDerivAt_sin d).sub
      (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * b))
    exact h.congr_deriv (by ring)
  have htot := (hdr.const_mul (1 / 2)).mul hdw
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold taxedOrdDeriv; dsimp only [Pi.pow_apply, Function.comp_def]; ring

private theorem continuousOn_radialRho_Icc :
    ContinuousOn (radialRho upperRadius) (Set.Icc (0 : ℝ) (Real.arcsin upperRadius)) := by
  have hsub : ContinuousOn (fun t => (Real.cos t - Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) / upperRadius)
      (Set.Icc (0 : ℝ) (Real.arcsin upperRadius)) :=
    ((Real.continuous_cos.sub
      ((continuous_const.sub (Real.continuous_sin.pow 2)).sqrt)).div_const upperRadius).continuousOn
  exact hsub.congr fun t _ => radialRho_eq_cos_sub_sqrt upperRadius t

private theorem sin_37_400_ge : (92 / 1000 : ℝ) ≤ Real.sin (37 / 400) := by
  have hchk : (FixedIv.ofFrac 92 1000).hi ≤ (FixedIv.sin (FixedIv.ofFrac 37 400)).lo := by
    decide +kernel
  have h92 := (FixedIv.ofFrac_contains (num := 92) (den := 1000) (by decide)).2
  have hs := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 37) (den := 400) (by decide))).1
  have hdiv : ((FixedIv.ofFrac 92 1000).hi : ℝ) / (S : ℝ) ≤
      ((FixedIv.sin (FixedIv.ofFrac 37 400)).lo : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
  norm_num at h92 hs
  linarith

private theorem taxedOrd_bracket_nonneg_zero {Q s c bq bqp : ℝ}
    (hQ : (9 / 2 : ℝ) < Q) (hs0 : 0 ≤ s) (hs1 : s ≤ 219 / 1000)
    (hc0 : 975 / 1000 ≤ c) (hc1 : c ≤ 1)
    (hbq : Q * s ≤ bq) (hbqp : Q * c ≤ bqp) :
    0 ≤ (bq ^ 2 + (1 / 2) * bqp) * (2 * s * c) + 2 * bq * (1 - 2 * s ^ 2) + (-2 * s * c) := by
  have hw_nn : 0 ≤ 2 * s * c := by nlinarith
  have hwp_nn : 0 ≤ 1 - 2 * s ^ 2 := by nlinarith
  have h1 : (1 / 2) * ((9 / 2) * c) * (2 * s * c) ≤ (bq ^ 2 + (1 / 2) * bqp) * (2 * s * c) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg bq]) hw_nn
  have h2 : 2 * ((9 / 2) * s) * (1 - 2 * s ^ 2) ≤ 2 * bq * (1 - 2 * s ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hwp_nn
  have h3 : 0 ≤ (9 / 2 : ℝ) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c := by nlinarith
  have h4 : 0 ≤ ((9 / 2 : ℝ) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c) * s := mul_nonneg h3 hs0
  have hid : (1 / 2) * ((9 / 2 : ℝ) * c) * (2 * s * c) +
      2 * ((9 / 2 : ℝ) * s) * (1 - 2 * s ^ 2) + (-2 * s * c) =
      ((9 / 2 : ℝ) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c) * s := by ring
  linarith

private theorem taxedOrd_bracket_nonneg_pos {Q s c b bq bqp : ℝ}
    (hQ : (9 / 2 : ℝ) < Q) (hs0 : 92 / 1000 ≤ s) (hs1 : s ≤ 219 / 1000)
    (hc0 : 975 / 1000 ≤ c) (hc1 : c ≤ 1)
    (hb0 : 0 ≤ b) (hb16 : b ≤ 16 / 100)
    (hbq : Q * s ≤ bq) (hbqp : Q * c ≤ bqp) :
    0 ≤ (bq ^ 2 + (1 / 2) * bqp) * (2 * s * (c - 4 * b * s)) +
        2 * bq * (1 - 2 * s ^ 2 - 8 * b * s * c) + (-2 * s * c - 4 * b * (1 - 2 * s ^ 2)) := by
  have hbs : b * s ≤ (16 / 100 : ℝ) * (219 / 1000) :=
    mul_le_mul hb16 hs1 (by linarith) (by norm_num)
  have hbsc : b * s * c ≤ (16 / 100 : ℝ) * (219 / 1000) * 1 :=
    mul_le_mul hbs hc1 (by linarith) (by norm_num)
  have hw_nn : 0 ≤ 2 * s * (c - 4 * b * s) := mul_nonneg (by linarith) (by linarith)
  have hwp_nn : 0 ≤ 1 - 2 * s ^ 2 - 8 * b * s * c := by nlinarith
  have h1 : (1 / 2) * ((9 / 2) * c) * (2 * s * (c - 4 * b * s)) ≤
      (bq ^ 2 + (1 / 2) * bqp) * (2 * s * (c - 4 * b * s)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg bq]) hw_nn
  have h2 : 2 * ((9 / 2) * s) * (1 - 2 * s ^ 2 - 8 * b * s * c) ≤
      2 * bq * (1 - 2 * s ^ 2 - 8 * b * s * c) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hwp_nn
  have h10 : (104 / 10 : ℝ) ≤ (9 / 2) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c := by nlinarith
  have h10s : (104 / 10 : ℝ) * s ≤ ((9 / 2) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c) * s :=
    mul_le_mul_of_nonneg_right h10 (by linarith)
  have hsc : s ^ 2 * c ≤ s * (219 / 1000) := by nlinarith
  have hneg_b : b * (90 * s ^ 2 * c + 4) ≤ (16 / 100 : ℝ) * (90 * (s * (219 / 1000)) + 4) := by
    have hbr : 90 * s ^ 2 * c + 4 ≤ 90 * (s * (219 / 1000)) + 4 := by linarith
    have hb_nn : 0 ≤ 90 * s ^ 2 * c + 4 := by nlinarith
    exact mul_le_mul hb16 hbr hb_nn (by norm_num)
  have hid : (1 / 2) * ((9 / 2 : ℝ) * c) * (2 * s * (c - 4 * b * s)) +
      2 * ((9 / 2 : ℝ) * s) * (1 - 2 * s ^ 2 - 8 * b * s * c) +
      (-2 * s * c - 4 * b * (1 - 2 * s ^ 2)) =
      ((9 / 2 : ℝ) * c ^ 2 + 9 - 18 * s ^ 2 - 2 * c) * s - b * (90 * s ^ 2 * c + 4) +
        8 * b * s ^ 2 := by ring
  have hbs2 : 0 ≤ 8 * b * s ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hb0) (sq_nonneg s)
  linarith

/-- **Convexity of `taxedOrdFn b`**:
- for `b = 0`: convex on the full interval `[0, 2 arcsin U_30]`;
- for `0 ≤ b ≤ 16 / 100`: convex on `[37 / 200, 2 arcsin U_30]`. -/
theorem taxedOrdFn_convexOn {b dMin : ℝ}
    (hCase : (b = 0 ∧ dMin = 0) ∨ (0 ≤ b ∧ b ≤ 16 / 100 ∧ dMin = 37 / 200)) :
    ConvexOn ℝ (Set.Icc dMin (2 * Real.arcsin upperRadius)) (taxedOrdFn b) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  have hQ_gt : (9 / 2 : ℝ) < Q0 := by unfold Q0 upperRadius upperRadiusQ; norm_num
  have hcont_f : ContinuousOn (taxedOrdFn b) (Set.Icc dMin (2 * Real.arcsin upperRadius)) := by
    have hcomp : ContinuousOn (fun d => radialRho upperRadius (d / 2))
        (Set.Icc dMin (2 * Real.arcsin upperRadius)) :=
      continuousOn_radialRho_Icc.comp (continuous_id.div_const 2).continuousOn
        (fun d hd => ⟨by rcases hCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hd.1],
          by linarith [hd.2]⟩)
    have hw_cont : ContinuousOn (fun d => Real.sin d - 4 * b * (1 - Real.cos d))
        (Set.Icc dMin (2 * Real.arcsin upperRadius)) :=
      (Real.continuous_sin.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn
    exact ((continuousOn_const.mul (hcomp.pow 2)).mul hw_cont)
  have hder2 : ∀ d ∈ Set.Ioo dMin (2 * Real.arcsin upperRadius),
      ∃ f2 ≥ 0, HasDerivAt (taxedOrdDeriv b) f2 d := by
    intro d hd
    have hd0 : 0 < d := by rcases hCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hd.1]
    set t := d / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < Real.arcsin upperRadius := by dsimp [t]; linarith [hd.2]
    obtain ⟨hrad, hbq_ge, hdbq, hbqp_ge⟩ := radialLogDeriv_bounds ht0.le ht1
    have hhalf : HasDerivAt (fun y => y / 2) (1 / 2) d := by
      simpa using (hasDerivAt_id d).div_const 2
    have hdr := ((hasDerivAt_radialRho hu.ne' hrad).comp d hhalf).pow 2
    have hdbq_c := hdbq.comp d hhalf
    have hdw : HasDerivAt (fun y => Real.sin y - 4 * b * (1 - Real.cos y))
        (Real.cos d - 4 * b * Real.sin d) d := by
      have h := (Real.hasDerivAt_sin d).sub
        (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * b))
      exact h.congr_deriv (by ring)
    have hdwp : HasDerivAt (fun y => Real.cos y - 4 * b * Real.sin y)
        (-Real.sin d - 4 * b * Real.cos d) d := by
      have h := (Real.hasDerivAt_cos d).sub ((Real.hasDerivAt_sin d).const_mul (4 * b))
      exact h.congr_deriv (by ring)
    have hbr := (hdbq_c.mul hdw).add hdwp
    have htot := (hdr.const_mul (1 / 2)).mul hbr
    set rho := radialRho upperRadius t
    set bq := radialLogDeriv upperRadius t
    set bqp := upperRadius ^ 2 * Real.cos t /
      ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))
    set w := Real.sin d - 4 * b * (1 - Real.cos d)
    set wp := Real.cos d - 4 * b * Real.sin d
    set wpp := -Real.sin d - 4 * b * Real.cos d
    refine ⟨(1 / 2) * rho ^ 2 * ((bq ^ 2 + (1 / 2) * bqp) * w + 2 * bq * wp + wpp), ?_, ?_⟩
    · have hrho_pos : 0 < rho := radialRho_pos hu hu27 ht0.le ht1.le
      apply mul_nonneg (by positivity)
      set s := Real.sin t
      set c := Real.cos t
      have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le
        (ht1.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
      have hs_le : s ≤ upperRadius := by
        have h := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, ht0] : -(Real.pi / 2) ≤ t)
          (Real.arcsin_le_pi_div_two _) ht1.le
        rwa [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at h
      have hs_u : s ≤ 219 / 1000 := hs_le.trans (by unfold upperRadius upperRadiusQ; norm_num)
      have hc_le : c ≤ 1 := Real.cos_le_one t
      have hc_ge : 975 / 1000 ≤ c := by
        have hcsq : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
        have hc_nn : 0 ≤ c := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, ht0], ht1.le.trans (Real.arcsin_le_pi_div_two _)⟩
        nlinarith
      have hsd : Real.sin d = 2 * s * c := by
        rw [show d = 2 * t by dsimp [t]; ring, Real.sin_two_mul]
      have hcd : Real.cos d = 1 - 2 * s ^ 2 := by
        rw [show d = 2 * t by dsimp [t]; ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq t]
      have h1mcd : 1 - Real.cos d = 2 * s ^ 2 := by linarith
      have hw_eq : w = 2 * s * (c - 4 * b * s) := by dsimp [w]; rw [hsd, h1mcd]; ring
      have hwp_eq : wp = 1 - 2 * s ^ 2 - 8 * b * s * c := by dsimp [wp]; rw [hsd, hcd]; ring
      have hwpp_eq : wpp = -2 * s * c - 4 * b * (1 - 2 * s ^ 2) := by dsimp [wpp]; rw [hsd, hcd]; ring
      rw [hw_eq, hwp_eq, hwpp_eq]
      rcases hCase with ⟨rfl, _⟩ | ⟨hb0, hb16, rfl⟩
      · simpa only [mul_zero, zero_mul, sub_zero] using
          taxedOrd_bracket_nonneg_zero hQ_gt hs_nn hs_u hc_ge hc_le hbq_ge hbqp_ge
      · have hs_lo : 92 / 1000 ≤ s := by
          have ht_lo : (37 / 400 : ℝ) ≤ t := by dsimp [t]; linarith [hd.1]
          have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 37 / 400)
            (ht1.le.trans (Real.arcsin_le_pi_div_two _)) ht_lo
          exact sin_37_400_ge.trans hmon
        exact taxedOrd_bracket_nonneg_pos hQ_gt hs_lo hs_u hc_ge hc_le hb0 hb16 hbq_ge hbqp_ge
    · refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_def, rho, bq, bqp, w, wp, wpp]
      ring
  have hmono_d : MonotoneOn (taxedOrdDeriv b) (Set.Ioo dMin (2 * Real.arcsin upperRadius)) := by
    have hcont_d : ContinuousOn (taxedOrdDeriv b) (Set.Ioo dMin (2 * Real.arcsin upperRadius)) :=
      fun d hd => (hder2 d hd).choose_spec.2.continuousAt.continuousWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hcont_d
    · intro d hd; rw [interior_Ioo] at hd
      exact (hder2 d hd).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro d hd; rw [interior_Ioo] at hd
      obtain ⟨f2, hf2, hhd⟩ := hder2 d hd
      rw [hhd.deriv]; exact hf2
  exact monotoneOn_of_deriv_nonneg_convex hcont_f hmono_d
    (fun d hd => hasDerivAt_taxedOrdFn
      (by rcases hCase with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> linarith [hd.1]) hd.2)
where
  monotoneOn_of_deriv_nonneg_convex {a b' : ℝ} {f f' : ℝ → ℝ}
      (hc : ContinuousOn f (Set.Icc a b'))
      (hm : MonotoneOn f' (Set.Ioo a b'))
      (hd : ∀ x ∈ Set.Ioo a b', HasDerivAt f (f' x) x) :
      ConvexOn ℝ (Set.Icc a b') f := by
    have hmon_deriv : MonotoneOn (deriv f) (interior (Set.Icc a b')) := by
      rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hd x hx).deriv, (hd y hy).deriv]
      exact hm hx hy hxy
    exact hmon_deriv.convexOn_of_deriv (convex_Icc a b') hc
      (fun x hx => by rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)

/-- **Strict Convexity of `threeEdgeH upperRadius` on `[0, 2 arcsin U_30]`**. -/
theorem threeEdgeH_convexOn :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius)) (threeEdgeH upperRadius) := by
  have h := taxedOrdFn_convexOn (b := 0) (dMin := 0) (Or.inl ⟨rfl, rfl⟩)
  exact h.congr (fun d _ => taxedOrdFn_zero_eq_threeEdgeH d)

/-- Ear-cut radial function `g_ear(bc, d) = (1/2) ρ(max 0 (d/2 - α_0))² (sin d - 4 bc (1 - cos d))`. -/
def taxedEarFn (bc d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (max 0 (d / 2 - Real.arcsin upperRadius)) ^ 2 *
    (Real.sin d - 4 * bc * (1 - Real.cos d))

/-- Continuous derivative of `taxedEarFn bc` on `[0, 2 arcsin (1 / M0))`. -/
def taxedEarDeriv (bc d : ℝ) : ℝ :=
  let t := max 0 (d / 2 - Real.arcsin upperRadius)
  (1 / 2) * radialRho upperRadius t ^ 2 *
    ((if d ≤ 2 * Real.arcsin upperRadius then 0 else radialLogDeriv upperRadius t) *
      (Real.sin d - 4 * bc * (1 - Real.cos d)) +
      (Real.cos d - 4 * bc * Real.sin d))

private theorem hasDerivAt_radialRho_max_zero {x : ℝ} (heq : x / 2 - Real.arcsin upperRadius = 0) :
    HasDerivAt (fun y => radialRho upperRadius (max 0 (y / 2 - Real.arcsin upperRadius))) 0 x := by
  have h0_rad : Real.sin 0 ^ 2 < upperRadius ^ 2 := by
    rw [Real.sin_zero]; nlinarith [upperRadius_pos]
  have hd0 := hasDerivAt_radialRho upperRadius_pos.ne' h0_rad
  have hb0 : radialLogDeriv upperRadius 0 = 0 := by unfold radialLogDeriv; simp
  rw [hb0, zero_mul] at hd0
  rw [hasDerivAt_iff_isLittleO] at hd0 ⊢
  let g : ℝ → ℝ := fun y => y / 2 - Real.arcsin upperRadius
  have hg_cont : ContinuousAt g x :=
    ((continuous_id.div_const 2).sub continuous_const).continuousAt
  have hg_tend : Filter.Tendsto g (nhds x) (nhds 0) := by
    simpa only [g, heq] using hg_cont.tendsto
  have hg_bigO : (fun y => g y - 0) =O[nhds x] (fun y => y - x) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun y => ?_)
    have hdiff : g y - 0 = (1 / 2) * (y - x) := by dsimp [g]; linarith
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs]
  have hcomp := (hd0.comp_tendsto hg_tend).trans_isBigO hg_bigO
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hcomp.bound hc] with y hy
  by_cases hpos : 0 ≤ y / 2 - Real.arcsin upperRadius
  · rw [max_eq_right hpos, heq, max_eq_left le_rfl]
    simpa only [Function.comp_def, g, smul_zero, sub_zero] using hy
  · rw [max_eq_left (le_of_not_ge hpos), heq, max_eq_left le_rfl, sub_self, smul_zero, sub_zero, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg _)

theorem alpha_lt_halfBeta : Real.arcsin upperRadius < Real.arcsin (1 / M0) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hM0 : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hlt : upperRadius < 1 / M0 := by
    rw [lt_div_iff₀ hM0]
    unfold M0 Q0
    have : upperRadius * (1 / upperRadius - 1) = 1 - upperRadius := by field_simp [hu.ne']
    linarith
  exact Real.arcsin_lt_arcsin (by linarith) hlt (by rw [div_le_one hM0]; unfold M0; linarith [Q0_gt_four])

theorem halfBeta_lt_two_alpha : Real.arcsin (1 / M0) < 2 * Real.arcsin upperRadius := by
  have h1 := checkOB1U30_ok
  unfold checkOB1U30 at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have hpos := h1.1.2
  have hsub := FixedIv.sub_contains
    (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 alpha30Iv_contains)
    beta30Iv_contains
  have h0 : (0 : ℝ) < ((FixedIv.sub (FixedIv.scaleInt 4 alpha30Iv) beta30Iv).lo : ℝ) / (S : ℝ) :=
    div_pos (by exact_mod_cast hpos) S_pos_real
  linarith [hsub.1]

theorem hasDerivAt_taxedEarFn {bc d : ℝ} (_hd0 : 0 ≤ d) (hd1 : d < 2 * Real.arcsin (1 / M0)) :
    HasDerivAt (taxedEarFn bc) (taxedEarDeriv bc d) d := by
  have hdw : HasDerivAt (fun y => Real.sin y - 4 * bc * (1 - Real.cos y))
      (Real.cos d - 4 * bc * Real.sin d) d := by
    have h := (Real.hasDerivAt_sin d).sub
      (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * bc))
    exact h.congr_deriv (by ring)
  have h2a := halfBeta_lt_two_alpha
  rcases lt_trichotomy d (2 * Real.arcsin upperRadius) with hlt | heq | hgt
  · have hrho0 : radialRho upperRadius 0 = M0 := by
      rw [radialRho_eq_Q upperRadius_pos, Real.cos_zero, Real.sin_zero]; unfold M0 Q0; norm_num
    have hconst : HasDerivAt (fun y => radialRho upperRadius (max 0 (y / 2 - Real.arcsin upperRadius))) 0 d := by
      refine (hasDerivAt_const d M0).congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ y in nhds d, y / 2 - Real.arcsin upperRadius < 0 :=
        (isOpen_lt ((continuous_id.div_const 2).sub continuous_const) continuous_const).mem_nhds
          (show d / 2 - Real.arcsin upperRadius < 0 by linarith)
      exact hopen.mono fun y hy => by dsimp only; rw [max_eq_left hy.le, hrho0]
    have htot := ((hconst.pow 2).const_mul (1 / 2)).mul hdw
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold taxedEarDeriv; dsimp only [Pi.pow_apply]
    simp only [hlt.le, ↓reduceIte]; rw [max_eq_left (by linarith), hrho0]
    ring
  · have hconst := hasDerivAt_radialRho_max_zero (x := d) (by linarith)
    have htot := ((hconst.pow 2).const_mul (1 / 2)).mul hdw
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold taxedEarDeriv; dsimp only [Pi.pow_apply]
    simp only [heq.le, ↓reduceIte]; ring
  · have ht_pos : 0 < d / 2 - Real.arcsin upperRadius := by linarith
    have ht_lt : d / 2 - Real.arcsin upperRadius < Real.arcsin upperRadius := by linarith
    obtain ⟨hrad, _, _, _⟩ := radialLogDeriv_bounds ht_pos.le ht_lt
    have hlin : HasDerivAt (fun y => y / 2 - Real.arcsin upperRadius) (1 / 2) d := by
      simpa using ((hasDerivAt_id d).div_const 2).sub_const (Real.arcsin upperRadius)
    have hd_rho : HasDerivAt (fun y => radialRho upperRadius (max 0 (y / 2 - Real.arcsin upperRadius)))
        (radialLogDeriv upperRadius (d / 2 - Real.arcsin upperRadius) *
          radialRho upperRadius (d / 2 - Real.arcsin upperRadius) * (1 / 2)) d := by
      have h1 := (hasDerivAt_radialRho upperRadius_pos.ne' hrad).comp d hlin
      refine h1.congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ y in nhds d, 0 < y / 2 - Real.arcsin upperRadius :=
        (isOpen_lt continuous_const ((continuous_id.div_const 2).sub continuous_const)).mem_nhds
          (show 0 < d / 2 - Real.arcsin upperRadius by linarith)
      exact hopen.mono fun y hy => by dsimp only [Function.comp_def]; rw [max_eq_right hy.le]
    have htot := ((hd_rho.pow 2).const_mul (1 / 2)).mul hdw
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold taxedEarDeriv; dsimp only [Pi.pow_apply]
    simp only [not_le.mpr hgt, ↓reduceIte, max_eq_right ht_pos.le]
    ring

private theorem sin_half_le_of_mem_beta {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0))) :
    Real.sin (d / 2) ≤ 28 / 100 := by
  have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hM0_pos : 0 < M0 := by linarith
  have h1M_lt1 : 1 / M0 < 1 := by rw [div_lt_one hM0_pos]; linarith
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := d / 2) (y := Real.arcsin (1 / M0))
    (by linarith [Real.pi_pos, hd.1]) (Real.arcsin_le_pi_div_two (1 / M0)) (by linarith [hd.2])
  rw [Real.sin_arcsin (by linarith [div_pos one_pos hM0_pos]) h1M_lt1.le] at h1
  have h2 : 1 / M0 ≤ 28 / 100 := by rw [div_le_iff₀ hM0_pos]; linarith
  exact h1.trans h2

private theorem w_deriv_monotoneOn {bc : ℝ} (hbc : bc ≤ -(1 / 5 : ℝ)) :
    MonotoneOn (fun d => Real.cos d - 4 * bc * Real.sin d)
      (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0))) := by
  apply monotoneOn_of_deriv_nonneg (f := fun d => Real.cos d - 4 * bc * Real.sin d) (convex_Icc _ _)
    (Real.continuous_cos.sub (continuous_const.mul Real.continuous_sin)).continuousOn
  · intro d _
    exact ((Real.hasDerivAt_cos d).sub ((Real.hasDerivAt_sin d).const_mul (4 * bc))).differentiableAt.differentiableWithinAt
  · intro d hd
    rw [interior_Icc] at hd
    have hdd : HasDerivAt (fun y => Real.cos y - 4 * bc * Real.sin y)
        (-Real.sin d - 4 * bc * Real.cos d) d := by
      have h := (Real.hasDerivAt_cos d).sub ((Real.hasDerivAt_sin d).const_mul (4 * bc))
      exact h.congr_deriv (by ring)
    rw [hdd.deriv]
    have hs := sin_half_le_of_mem_beta ⟨hd.1.le, hd.2.le⟩
    have hs_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hd.1])
      (by linarith [hd.2, Real.arcsin_le_pi_div_two (1 / M0), Real.pi_pos])
    have hc_le : Real.cos (d / 2) ≤ 1 := Real.cos_le_one _
    have hc_nn : 0 ≤ Real.cos (d / 2) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hd.1, Real.pi_pos], by linarith [hd.2, Real.arcsin_le_pi_div_two (1 / M0)]⟩
    have hsd : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      exact Real.sin_two_mul (d / 2)
    have hcd : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (d / 2)]
    rw [hsd, hcd]
    have h1m : (84 / 100 : ℝ) ≤ 1 - 2 * Real.sin (d / 2) ^ 2 := by nlinarith
    have hsc : 2 * Real.sin (d / 2) * Real.cos (d / 2) ≤ 56 / 100 := by
      have := mul_le_mul hs hc_le hc_nn (by norm_num); linarith
    have hterm : (4 / 5 : ℝ) * (84 / 100) ≤ (-4 * bc) * (1 - 2 * Real.sin (d / 2) ^ 2) :=
      mul_le_mul (by linarith) h1m (by norm_num) (by linarith)
    linarith

/-- **Convexity of `w(d) = sin d - 4 bc (1 - cos d)`** on `[0, β_0]` for all `bc ≤ -1 / 5`. -/
theorem w_convexOn {bc : ℝ} (hbc : bc ≤ -(1 / 5 : ℝ)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0)))
      (fun d => Real.sin d - 4 * bc * (1 - Real.cos d)) := by
  have hd_w' (d : ℝ) : HasDerivAt (fun y => Real.sin y - 4 * bc * (1 - Real.cos y))
      (Real.cos d - 4 * bc * Real.sin d) d := by
    have h := (Real.hasDerivAt_sin d).sub
      (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * bc))
    exact h.congr_deriv (by ring)
  have hmon_d : MonotoneOn (deriv (fun d => Real.sin d - 4 * bc * (1 - Real.cos d)))
      (interior (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0)))) := by
    intro x hx y hy hxy
    rw [(hd_w' x).deriv, (hd_w' y).deriv]
    exact w_deriv_monotoneOn hbc (interior_subset hx) (interior_subset hy) hxy
  exact hmon_d.convexOn_of_deriv (convex_Icc _ _)
    (Real.continuous_sin.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn
    (fun d _ => (hd_w' d).differentiableAt.differentiableWithinAt)

/-- **Convexity of `taxedEarFn bc` on `[0, β_0]`** for all `bc ≤ -1 / 5`. -/
theorem taxedEarFn_convexOn {bc : ℝ} (hbc : bc ≤ -(1 / 5 : ℝ)) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0))) (taxedEarFn bc) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  have hQ_gt : (9 / 2 : ℝ) < Q0 := by unfold Q0 upperRadius upperRadiusQ; norm_num
  have h2a := halfBeta_lt_two_alpha
  have ha_lt_hb := alpha_lt_halfBeta
  have hcont_f : ContinuousOn (taxedEarFn bc) (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0))) := by
    have ht_cont : Continuous (fun d : ℝ => max 0 (d / 2 - Real.arcsin upperRadius)) :=
      continuous_const.max ((continuous_id.div_const 2).sub continuous_const)
    have hcomp : ContinuousOn (fun d => radialRho upperRadius (max 0 (d / 2 - Real.arcsin upperRadius)))
        (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0))) :=
      continuousOn_radialRho_Icc.comp ht_cont.continuousOn (fun d hd =>
        ⟨le_max_left _ _, max_le (Real.arcsin_nonneg.mpr hu.le) (by linarith [hd.2])⟩)
    exact (continuousOn_const.mul (hcomp.pow 2)).mul
      (Real.continuous_sin.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn
  have hrho0 : radialRho upperRadius 0 = M0 := by
    rw [radialRho_eq_Q hu, Real.cos_zero, Real.sin_zero]; unfold M0 Q0; norm_num
  have hmon_left : MonotoneOn (taxedEarDeriv bc) (Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius)) := by
    intro x hx y hy hxy
    unfold taxedEarDeriv
    simp only [hx.2, hy.2, ↓reduceIte, zero_mul, zero_add]
    rw [max_eq_left (by linarith [hx.2]), max_eq_left (by linarith [hy.2]), hrho0]
    have hsub1 : x ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0)) := ⟨hx.1, hx.2.trans (by linarith)⟩
    have hsub2 : y ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0)) := ⟨hy.1, hy.2.trans (by linarith)⟩
    exact mul_le_mul_of_nonneg_left (w_deriv_monotoneOn hbc hsub1 hsub2 hxy) (by positivity)
  have hmon_right : MonotoneOn (taxedEarDeriv bc) (Set.Ico (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0))) := by
    have hcont_r : ContinuousOn (taxedEarDeriv bc) (Set.Ico (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0))) := by
      have hlin : Continuous (fun d : ℝ => d / 2 - Real.arcsin upperRadius) :=
        (continuous_id.div_const 2).sub continuous_const
      have hrho_c : ContinuousOn (fun d => radialRho upperRadius (d / 2 - Real.arcsin upperRadius))
          (Set.Ico (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0))) :=
        continuousOn_radialRho_Icc.comp hlin.continuousOn (fun d hd => ⟨by linarith [hd.1], by linarith [hd.2]⟩)
      have hbq_c : ContinuousOn (fun d => radialLogDeriv upperRadius (d / 2 - Real.arcsin upperRadius))
          (Set.Ico (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0))) := by
        intro d hd
        obtain ⟨_, _, hdbq, _⟩ := radialLogDeriv_bounds (t := d / 2 - Real.arcsin upperRadius)
          (by linarith [hd.1]) (by linarith [hd.2])
        exact (ContinuousAt.comp (g := radialLogDeriv upperRadius)
          (f := fun y => y / 2 - Real.arcsin upperRadius) hdbq.continuousAt hlin.continuousAt).continuousWithinAt
      have haux : ContinuousOn (fun d => (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 *
          (radialLogDeriv upperRadius (d / 2 - Real.arcsin upperRadius) *
            (Real.sin d - 4 * bc * (1 - Real.cos d)) + (Real.cos d - 4 * bc * Real.sin d)))
          (Set.Ico (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0))) :=
        (continuousOn_const.mul (hrho_c.pow 2)).mul
          ((hbq_c.mul (Real.continuous_sin.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))).continuousOn).add
            (Real.continuous_cos.sub (continuous_const.mul Real.continuous_sin)).continuousOn)
      refine haux.congr fun d hd => ?_
      unfold taxedEarDeriv
      rcases eq_or_lt_of_le hd.1 with rfl | hgt
      · simp only [le_refl, ↓reduceIte, show 2 * Real.arcsin upperRadius / 2 - Real.arcsin upperRadius = 0 by ring,
          max_self, zero_mul, zero_add]
        unfold radialLogDeriv; simp
      · simp only [not_le.mpr hgt, ↓reduceIte, max_eq_right (by linarith : 0 ≤ d / 2 - Real.arcsin upperRadius)]
    have hder_r : ∀ d ∈ Set.Ioo (2 * Real.arcsin upperRadius) (2 * Real.arcsin (1 / M0)),
        ∃ f2 ≥ 0, HasDerivAt (taxedEarDeriv bc) f2 d := by
      intro d hd
      set t := d / 2 - Real.arcsin upperRadius
      have ht_pos : 0 < t := by dsimp [t]; linarith [hd.1]
      have ht_lt : t < Real.arcsin upperRadius := by dsimp [t]; linarith [hd.2]
      obtain ⟨hrad, hbq_ge, hdbq, hbqp_ge⟩ := radialLogDeriv_bounds ht_pos.le ht_lt
      have hlin : HasDerivAt (fun y => y / 2 - Real.arcsin upperRadius) (1 / 2) d := by
        simpa using ((hasDerivAt_id d).div_const 2).sub_const (Real.arcsin upperRadius)
      have hdr := ((hasDerivAt_radialRho hu.ne' hrad).comp d hlin).pow 2
      have hdbq_c := hdbq.comp d hlin
      have hdw : HasDerivAt (fun y => Real.sin y - 4 * bc * (1 - Real.cos y))
          (Real.cos d - 4 * bc * Real.sin d) d := by
        have h := (Real.hasDerivAt_sin d).sub
          (((hasDerivAt_const d (1 : ℝ)).sub (Real.hasDerivAt_cos d)).const_mul (4 * bc))
        exact h.congr_deriv (by ring)
      have hdwp : HasDerivAt (fun y => Real.cos y - 4 * bc * Real.sin y)
          (-Real.sin d - 4 * bc * Real.cos d) d := by
        have h := (Real.hasDerivAt_cos d).sub ((Real.hasDerivAt_sin d).const_mul (4 * bc))
        exact h.congr_deriv (by ring)
      have htot := (hdr.const_mul (1 / 2)).mul ((hdbq_c.mul hdw).add hdwp)
      set rho := radialRho upperRadius t
      set bq := radialLogDeriv upperRadius t
      set bqp := upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))
      set w := Real.sin d - 4 * bc * (1 - Real.cos d)
      set wp := Real.cos d - 4 * bc * Real.sin d
      set wpp := -Real.sin d - 4 * bc * Real.cos d
      refine ⟨(1 / 2) * rho ^ 2 * ((bq ^ 2 + (1 / 2) * bqp) * w + 2 * bq * wp + wpp), ?_, ?_⟩
      · have hrho_pos : 0 < rho := radialRho_pos hu hu27 ht_pos.le ht_lt.le
        apply mul_nonneg (by positivity)
        have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht_pos.le
          (ht_lt.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
        have hct_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos, ht_pos], ht_lt.le.trans (Real.arcsin_le_pi_div_two _)⟩
        have hbq_nn : 0 ≤ bq := le_trans (mul_nonneg (by linarith) hst_nn) hbq_ge
        have hbqp_nn : 0 ≤ bqp := le_trans (mul_nonneg (by linarith) hct_nn) hbqp_ge
        have ha_nn : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr hu.le
        have hd_pos : 0 < d := by linarith [hd.1]
        have hs := sin_half_le_of_mem_beta ⟨hd_pos.le, hd.2.le⟩
        have hs_nn : 0 ≤ Real.sin (d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith) (by linarith [hd.2, Real.arcsin_le_pi_div_two (1 / M0), Real.pi_pos])
        have hc_le : Real.cos (d / 2) ≤ 1 := Real.cos_le_one _
        have hc_nn : 0 ≤ Real.cos (d / 2) := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hd_pos, Real.pi_pos], by linarith [hd.2, Real.arcsin_le_pi_div_two (1 / M0)]⟩
        have hsd : Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
          conv_lhs => rw [show d = 2 * (d / 2) by ring]
          exact Real.sin_two_mul (d / 2)
        have hcd : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
          conv_lhs => rw [show d = 2 * (d / 2) by ring]
          rw [Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (d / 2)]
        have h1m : (84 / 100 : ℝ) ≤ 1 - 2 * Real.sin (d / 2) ^ 2 := by nlinarith
        have hsc : 2 * Real.sin (d / 2) * Real.cos (d / 2) ≤ 56 / 100 := by
          have := mul_le_mul hs hc_le hc_nn (by norm_num); linarith
        have hsc_nn : 0 ≤ 2 * Real.sin (d / 2) * Real.cos (d / 2) := by positivity
        have hneg4 : 0 ≤ -4 * bc := by linarith
        have hw_nn : 0 ≤ w := by
          dsimp [w]; rw [hsd, hcd]
          have h2s2 : 0 ≤ (-4 * bc) * (2 * Real.sin (d / 2) ^ 2) := mul_nonneg hneg4 (by positivity)
          linarith
        have hwp_nn : 0 ≤ wp := by
          dsimp [wp]; rw [hsd, hcd]
          have hmul : 0 ≤ (-4 * bc) * (2 * Real.sin (d / 2) * Real.cos (d / 2)) := mul_nonneg hneg4 hsc_nn
          linarith
        have hwpp_nn : 0 ≤ wpp := by
          dsimp [wpp]; rw [hsd, hcd]
          have hterm : (4 / 5 : ℝ) * (84 / 100) ≤ (-4 * bc) * (1 - 2 * Real.sin (d / 2) ^ 2) :=
            mul_le_mul (by linarith) h1m (by norm_num) hneg4
          linarith
        have ht1 : 0 ≤ (bq ^ 2 + (1 / 2) * bqp) * w := mul_nonneg (by nlinarith [sq_nonneg bq]) hw_nn
        have ht2 : 0 ≤ 2 * bq * wp := mul_nonneg (by linarith) hwp_nn
        linarith
      · refine (htot.congr_of_eventuallyEq ?_).congr_deriv ?_
        · have hopen : ∀ᶠ y in nhds d, 2 * Real.arcsin upperRadius < y :=
            (isOpen_lt continuous_const continuous_id).mem_nhds hd.1
          filter_upwards [hopen] with y hy
          unfold taxedEarDeriv
          simp only [not_le.mpr hy, ↓reduceIte, max_eq_right (by linarith : 0 ≤ y / 2 - Real.arcsin upperRadius)]
          rfl
        · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_def, rho, bq, bqp, w, wp, wpp]
          ring
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) hcont_r
    · intro d hd; rw [interior_Ico] at hd
      exact (hder_r d hd).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro d hd; rw [interior_Ico] at hd
      obtain ⟨f2, hf2, hhd⟩ := hder_r d hd
      rw [hhd.deriv]; exact hf2
  have hmon_all : MonotoneOn (deriv (taxedEarFn bc)) (interior (Set.Icc (0 : ℝ) (2 * Real.arcsin (1 / M0)))) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_taxedEarFn hx.1.le hx.2).deriv, (hasDerivAt_taxedEarFn hy.1.le hy.2).deriv]
    by_cases h1 : y ≤ 2 * Real.arcsin upperRadius
    · exact hmon_left ⟨hx.1.le, hxy.trans h1⟩ ⟨hy.1.le, h1⟩ hxy
    · by_cases h2 : 2 * Real.arcsin upperRadius ≤ x
      · exact hmon_right ⟨h2, hx.2⟩ ⟨h2.trans hxy, hy.2⟩ hxy
      · have hmid := hmon_left ⟨hx.1.le, (le_of_not_ge h2)⟩
          ⟨by linarith [Real.arcsin_nonneg.mpr hu.le], le_rfl⟩ (le_of_not_ge h2)
        have hmid2 := hmon_right ⟨le_rfl, by linarith⟩ ⟨le_of_not_ge h1, hy.2⟩ (le_of_not_ge h1)
        exact hmid.trans hmid2
  exact hmon_all.convexOn_of_deriv (convex_Icc _ _) hcont_f
    (fun d hd => by rw [interior_Icc] at hd; exact (hasDerivAt_taxedEarFn hd.1.le hd.2).differentiableAt.differentiableWithinAt)

/-- **Convexity of `t ↦ radialRho upperRadius t ^ 2` on `[0, arcsin U_30]`**. -/
theorem rho_sq_convexOn :
    ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.arcsin upperRadius))
      (fun t => radialRho upperRadius t ^ 2) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hQ_pos : 0 < Q0 := by unfold Q0; positivity
  have hd1 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius)) :
      HasDerivAt (fun y => radialRho upperRadius y ^ 2)
        (2 * radialRho upperRadius t ^ 2 * radialLogDeriv upperRadius t) t := by
    obtain ⟨hrad, _, _, _⟩ := radialLogDeriv_bounds ht.1.le ht.2
    exact ((hasDerivAt_radialRho hu.ne' hrad).pow 2).congr_deriv (by ring)
  have hder2 (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius)) :
      ∃ f2 ≥ 0, HasDerivAt (fun y => 2 * radialRho upperRadius y ^ 2 * radialLogDeriv upperRadius y) f2 t := by
    obtain ⟨hrad, hbq_ge, hdbq, hbqp_ge⟩ := radialLogDeriv_bounds ht.1.le ht.2
    have htot := (((hasDerivAt_radialRho hu.ne' hrad).pow 2).const_mul 2).mul hdbq
    have hst_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
    have hct_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, ht.1], ht.2.le.trans (Real.arcsin_le_pi_div_two _)⟩
    have hbq_nn : 0 ≤ radialLogDeriv upperRadius t := le_trans (mul_nonneg hQ_pos.le hst_nn) hbq_ge
    have hbqp_nn : 0 ≤ upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) :=
      le_trans (mul_nonneg hQ_pos.le hct_nn) hbqp_ge
    refine ⟨4 * radialRho upperRadius t ^ 2 * radialLogDeriv upperRadius t ^ 2 +
      2 * radialRho upperRadius t ^ 2 *
        (upperRadius ^ 2 * Real.cos t /
          ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))),
      by positivity, ?_⟩
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by dsimp only [Pi.pow_apply]; ring)
  have hmon : MonotoneOn (deriv (fun y => radialRho upperRadius y ^ 2))
      (interior (Set.Icc (0 : ℝ) (Real.arcsin upperRadius))) := by
    rw [interior_Icc]
    have hm : MonotoneOn (fun y => 2 * radialRho upperRadius y ^ 2 * radialLogDeriv upperRadius y)
        (Set.Ioo (0 : ℝ) (Real.arcsin upperRadius)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun t ht => (hder2 t ht).choose_spec.2.continuousAt.continuousWithinAt)
      · intro t ht; rw [interior_Ioo] at ht
        exact (hder2 t ht).choose_spec.2.differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Ioo] at ht
        obtain ⟨f2, hf2, hhd⟩ := hder2 t ht; rw [hhd.deriv]; exact hf2
    intro x hx y hy hxy
    rw [(hd1 x hx).deriv, (hd1 y hy).deriv]
    exact hm hx hy hxy
  exact hmon.convexOn_of_deriv (convex_Icc _ _) (continuousOn_radialRho_Icc.pow 2)
    (fun t ht => by rw [interior_Icc] at ht; exact (hd1 t ht).differentiableAt.differentiableWithinAt)

/-! ### Section 3: Unconditional Area-Deficit & `deep_star_deg_cap` on `D` (Deliverable 1) -/

/-- **Unconditional `B = 15` Total Area-Deficit Cap Directly on `D`**:
combines `threeEdgeH_convexOn` (Jensen's inequality on `[0, 2 arcsin U_30]`) with
`Frontend.IntervalChecks.checkDeepStarBudgetU30_ok` to certify
`totalAreaDeficit D ≤ (61 / 25) D.rho²` for EVERY `m = 30, B = 15` cover `D`. -/
theorem unconditional_b15_totalAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    totalAreaDeficit D ≤ (61 / 25 : ℝ) * D.rho ^ 2 := by
  have hU : D.rho < upperRadius := hT.1
  have hB4 := lemma_B4_ccw_order D hU
  have hmem (k : Fin D.B) : scaledPolarGap D k ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
    have hB3 := lemma_B3_scaled D hU k
    have hb1 := scaledFootprintHalfAngle_mem D hU k
    have hb2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
    rw [alphaMax_Q0_eq] at hb1 hb2
    exact ⟨(hB4.2.2.1 k).le, by linarith [hB3.2]⟩
  have hposB : (0 : ℝ) < (D.B : ℝ) := by rw [hB15]; norm_num
  have hjensen := threeEdgeH_convexOn.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin D.B => (1 : ℝ) / (D.B : ℝ))
    (p := fun k : Fin D.B => scaledPolarGap D k)
    (fun _ _ => by positivity)
    (by simp [hposB.ne'])
    (fun k _ => hmem k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hB4.2.2.2] at hjensen
  have hsum_H : (D.B : ℝ) * threeEdgeH upperRadius (2 * Real.pi / (D.B : ℝ)) ≤
      ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2 := by
    have h1 : (D.B : ℝ) * threeEdgeH upperRadius (2 * Real.pi / (D.B : ℝ)) ≤
        ∑ k : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D k) := by
      have hm := mul_le_mul_of_nonneg_left hjensen hposB.le
      have harg : 1 / (D.B : ℝ) * (2 * Real.pi) = 2 * Real.pi / (D.B : ℝ) := by ring
      have hrhs : (D.B : ℝ) * (1 / (D.B : ℝ) * ∑ i : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D i)) =
          ∑ i : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D i) := by
        field_simp [hposB.ne']
      rw [harg, hrhs] at hm
      exact hm
    exact h1.trans (Finset.sum_le_sum fun k _ => threeEdgeH_le_scaledSectorArea D hU k)
  have hB15R : (D.B : ℝ) = 15 := by exact_mod_cast hB15
  rw [hB15R] at hsum_H
  have hdef := totalAreaDeficit_le_of_scaled_lower D hU hsum_H
  have hf_eq : D.faces.card = 43 := by have := face_count_euler D; omega
  rw [hf_eq] at hdef
  have hchk := checkDeepStarBudgetU30_ok
  unfold checkDeepStarBudgetU30 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hbare := hchk.1
  cases hown : ownerFnIv q30Iv (FixedIv.divPosInt FixedIv.twoPi 15) with
  | none => rw [hown] at hbare; cases hbare
  | some tup =>
    rcases tup with ⟨fIv, lpIv, h15Iv, hpIv⟩
    rw [hown] at hbare
    have hlt : (FixedIv.scaleInt 43 a0Iv).hi <
        (FixedIv.add (FixedIv.scaleInt 15 h15Iv) (FixedIv.ofFrac 61 25)).lo :=
      of_decide_eq_true hbare
    have hd15 : (FixedIv.divPosInt FixedIv.twoPi 15).Contains (2 * Real.pi / 15) := by
      simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 15) FixedIv.twoPi_contains
    have hh15 := (ownerFnIv_sound hown hd15).2.2.1
    have h43C : (FixedIv.scaleInt 43 a0Iv).Contains (43 * A0) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 43 a0Iv_contains
    have h15C : (FixedIv.scaleInt 15 h15Iv).Contains (15 * threeEdgeH upperRadius (2 * Real.pi / 15)) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 15 hh15
    have h61C : (FixedIv.ofFrac 61 25).Contains ((61 : ℝ) / 25) := by
      simpa using FixedIv.ofFrac_contains (num := 61) (den := 25) (by decide)
    have hlhsC := FixedIv.add_contains h15C h61C
    have hdiv : ((FixedIv.scaleInt 43 a0Iv).hi : ℝ) / (S : ℝ) <
        ((FixedIv.add (FixedIv.scaleInt 15 h15Iv) (FixedIv.ofFrac 61 25)).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    have hcoeff : ((43 : ℕ) : ℝ) * A0 - ((15 : ℕ) : ℝ) * threeEdgeH upperRadius (2 * Real.pi / ((15 : ℕ) : ℝ)) ≤
        61 / 25 := by
      push_cast
      linarith [h43C.2, hlhsC.1]
    exact hdef.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

end

private def checkB16BareBool : Bool :=
  match ownerFnIv q30Iv (FixedIv.divPosInt FixedIv.twoPi 16) with
  | none => false
  | some (_, _, h16Iv, _) =>
    decide ((FixedIv.scaleInt 42 a0Iv).hi <
      (FixedIv.add (FixedIv.scaleInt 16 h16Iv) (FixedIv.ofFrac 431 100)).lo)

private theorem checkB16Bare_ok : checkB16BareBool = true := by
  decide +kernel

private def checkStar11Gt244Bool : Bool :=
  decide ((FixedIv.ofFrac 61 25).hi < starDeficitLo 11)

private theorem checkStar11Gt244_ok : checkStar11Gt244Bool = true := by
  decide +kernel

private def checkStar9Gt137Bool : Bool :=
  decide ((FixedIv.ofFrac 137 100).hi < starDeficitLo 9)

private theorem checkStar9Gt137_ok : checkStar9Gt137Bool = true := by
  decide +kernel

noncomputable section

private theorem deep_mem_interior (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) : z ∈ D.interiorSites := by
  rw [interiorSites_eq D]; exact (Finset.mem_sdiff.mp hz).1

private theorem not_adj_boundary_of_deep (D : RadialStrictVoronoiCover 30 radius)
    {z x : Fin D.m} (hz : z ∈ DeepSites D) (hx : x ∈ BoundarySites D)
    (hadj : VoronoiAdjacent D.center z x) : False := by
  have hzNotShell : z ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center :=
    (Finset.mem_sdiff.mp hz).2
  apply hzNotShell
  refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, ?_⟩
  exact ⟨x, hx, hadj⟩

/-- **Unconditional `B = 15` Deep-Star Degree Caps Directly on `D`**:
discharges `deepStarBudgetRow_sound` for `(15, 0)` unconditionally (`deg ≤ 10`,
no adjacent `deg = 4`, no two face-disjoint interior sites both having `deg ≥ 9`). -/
theorem unconditional_b15_deep_star_caps (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    (∀ z ∈ DeepSites D, siteDegree D z ≤ 10) ∧
    (∀ d₁ ∈ DeepSites D, ∀ d₂ ∈ DeepSites D,
      VoronoiAdjacent D.center d₁ d₂ →
      siteDegree D d₁ = 4 → siteDegree D d₂ = 4 → False) ∧
    (∀ z₁ ∈ D.interiorSites, ∀ z₂ ∈ D.interiorSites,
      (∀ f : D.Face, ¬ (z₁ ∈ f.val ∧ z₂ ∈ f.val)) →
      9 ≤ siteDegree D z₁ → 9 ≤ siteDegree D z₂ → False) := by
  have hdef := unconditional_b15_totalAreaDeficit_le D hT hm30 hB15
  have hrow := deepStarBudgetRow_sound D (B := 15) (e := 0) (duN := 61) (duD := 25)
    (exDeg := 9) (by simp [deepStarRowsU30]) hdef
  have h11 : (61 / 25 : ℝ) < starDeficit 11 := by
    have hchk := checkStar11Gt244_ok
    unfold checkStar11Gt244Bool at hchk
    have hlt : (FixedIv.ofFrac 61 25).hi < starDeficitLo 11 := of_decide_eq_true hchk
    have h1 := (FixedIv.ofFrac_contains (num := 61) (den := 25) (by norm_num)).2
    have h2 := starDeficitLo_sound (k := 11) (by omega)
    have hdiv : ((FixedIv.ofFrac 61 25).hi : ℝ) / (S : ℝ) < (starDeficitLo 11 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
    norm_num at h1; linarith
  refine ⟨fun z hz => ?_, hrow.1, hrow.2⟩
  have hlt := interior_deg_lt_of_deficit_cap D (rho_pos D) hdef (by omega) h11 (deep_mem_interior D hz)
  exact Nat.le_of_lt_succ hlt

/-- **Unconditional `B = 16` Bare Total Area-Deficit Cap Directly on `D`**:
proves `totalAreaDeficit D ≤ (431 / 100) D.rho²` for EVERY `m = 30, B = 16` cover `D`
(regardless of `e1, e2, a`), immediately giving unconditional `lemma_2B` (no adjacent
`deg_D = 4` deep sites since `4.31 < 10 A_0 - 4 C_1 = 4.3885`). -/
theorem unconditional_b16_bare_totalAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16) :
    totalAreaDeficit D ≤ (431 / 100 : ℝ) * D.rho ^ 2 := by
  have hU : D.rho < upperRadius := hT.1
  have hB4 := lemma_B4_ccw_order D hU
  have hmem (k : Fin D.B) : scaledPolarGap D k ∈ Set.Icc (0 : ℝ) (2 * Real.arcsin upperRadius) := by
    have hB3 := lemma_B3_scaled D hU k
    have hb1 := scaledFootprintHalfAngle_mem D hU k
    have hb2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
    rw [alphaMax_Q0_eq] at hb1 hb2
    exact ⟨(hB4.2.2.1 k).le, by linarith [hB3.2]⟩
  have hposB : (0 : ℝ) < (D.B : ℝ) := by rw [hB16]; norm_num
  have hjensen := threeEdgeH_convexOn.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin D.B => (1 : ℝ) / (D.B : ℝ))
    (p := fun k : Fin D.B => scaledPolarGap D k)
    (fun _ _ => by positivity) (by simp [hposB.ne']) (fun k _ => hmem k)
  simp only [smul_eq_mul, ← Finset.mul_sum, hB4.2.2.2] at hjensen
  have hsum_H : (D.B : ℝ) * threeEdgeH upperRadius (2 * Real.pi / (D.B : ℝ)) ≤
      ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2 := by
    have h1 : (D.B : ℝ) * threeEdgeH upperRadius (2 * Real.pi / (D.B : ℝ)) ≤
        ∑ k : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D k) := by
      have hm := mul_le_mul_of_nonneg_left hjensen hposB.le
      have harg : 1 / (D.B : ℝ) * (2 * Real.pi) = 2 * Real.pi / (D.B : ℝ) := by ring
      have hrhs : (D.B : ℝ) * (1 / (D.B : ℝ) * ∑ i : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D i)) =
          ∑ i : Fin D.B, threeEdgeH upperRadius (scaledPolarGap D i) := by field_simp [hposB.ne']
      rw [harg, hrhs] at hm; exact hm
    exact h1.trans (Finset.sum_le_sum fun k _ => threeEdgeH_le_scaledSectorArea D hU k)
  have hB16R : (D.B : ℝ) = 16 := by exact_mod_cast hB16
  rw [hB16R] at hsum_H
  have hdef := totalAreaDeficit_le_of_scaled_lower D hU hsum_H
  have hf_eq : D.faces.card = 42 := by have := face_count_euler D; omega
  rw [hf_eq] at hdef
  have hchk := checkB16Bare_ok
  unfold checkB16BareBool at hchk
  cases hown : ownerFnIv q30Iv (FixedIv.divPosInt FixedIv.twoPi 16) with
  | none => rw [hown] at hchk; cases hchk
  | some tup =>
    rcases tup with ⟨_, _, h16Iv, _⟩
    rw [hown] at hchk
    have hlt : (FixedIv.scaleInt 42 a0Iv).hi <
        (FixedIv.add (FixedIv.scaleInt 16 h16Iv) (FixedIv.ofFrac 431 100)).lo :=
      of_decide_eq_true hchk
    have hd16 : (FixedIv.divPosInt FixedIv.twoPi 16).Contains (2 * Real.pi / 16) := by
      simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 16) FixedIv.twoPi_contains
    have hh16 := (ownerFnIv_sound hown hd16).2.2.1
    have h42C : (FixedIv.scaleInt 42 a0Iv).Contains (42 * A0) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 42 a0Iv_contains
    have h16C : (FixedIv.scaleInt 16 h16Iv).Contains (16 * threeEdgeH upperRadius (2 * Real.pi / 16)) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 16 hh16
    have h431C : (FixedIv.ofFrac 431 100).Contains ((431 : ℝ) / 100) := by
      simpa using FixedIv.ofFrac_contains (num := 431) (den := 100) (by decide)
    have hlhsC := FixedIv.add_contains h16C h431C
    have hdiv : ((FixedIv.scaleInt 42 a0Iv).hi : ℝ) / (S : ℝ) <
        ((FixedIv.add (FixedIv.scaleInt 16 h16Iv) (FixedIv.ofFrac 431 100)).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    have hcoeff : ((42 : ℕ) : ℝ) * A0 - ((16 : ℕ) : ℝ) * threeEdgeH upperRadius (2 * Real.pi / ((16 : ℕ) : ℝ)) ≤
        431 / 100 := by
      push_cast; linarith [h42C.2, hlhsC.1]
    exact hdef.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

/-- **Unconditional `lemma_2B` on ALL `m = 30, B = 16` Covers**:
no two adjacent deep sites can both have degree `4` (`431/100 < 10 A_0 - 4 C_1`). -/
theorem unconditional_b16_no_adjacent_deg4_deep (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    {d₁ d₂ : Fin D.m} (hd₁ : d₁ ∈ DeepSites D) (hd₂ : d₂ ∈ DeepSites D)
    (hadj : VoronoiAdjacent D.center d₁ d₂)
    (hdeg₁ : siteDegree D d₁ = 4) (hdeg₂ : siteDegree D d₂ = 4) : False := by
  have hdef := unconditional_b16_bare_totalAreaDeficit_le D hT hm30 hB16
  exact lemma_2B_no_adjacent_deg4_deep D (rho_pos D) hdef (by norm_num) hd₁ hd₂ hadj hdeg₁ hdeg₂

/-! #### Inner-Face Deficit (`≤ 1` Boundary Vertex) & Single-Tangent Outer-Tax Transport -/

/-- Faces of `D` having at most one boundary vertex (`SSS`, `SSD`, `SDD`, `DDD`,
`OSS` faces — i.e., every face NOT of type `OOO` or `SOO`). All faces incident to
any deep site lie in `innerFaces D`. -/
def innerFaces (D : RadialStrictVoronoiCover 30 radius) : Finset D.Face :=
  Finset.univ.filter fun f => (f.val ∩ BoundarySites D).card ≤ 1

/-- Combined area deficit of all `innerFaces D`. -/
def innerAreaDeficit (D : RadialStrictVoronoiCover 30 radius) : ℝ :=
  ∑ f ∈ innerFaces D, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)

theorem innerAreaDeficit_nonneg (D : RadialStrictVoronoiCover 30 radius) :
    0 ≤ innerAreaDeficit D :=
  Finset.sum_nonneg fun f _ => face_deficit_nonneg D.normalizedCover f

/-- Every Voronoi face incident to a deep site has `0` boundary vertices, hence
belongs to `innerFaces D`. -/
theorem mem_innerFaces_of_deep (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) (f : D.Face) (hinc : z ∈ f.val) :
    f ∈ innerFaces D := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ f, ?_⟩
  have hemp : f.val ∩ BoundarySites D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxf, hxb⟩ := Finset.mem_inter.mp hx
    have hne : z ≠ x := by
      intro h; subst h
      exact (mem_interiorSites_iff D z).mp (deep_mem_interior D hz) hxb
    exact not_adj_boundary_of_deep D hz hxb (adjacent_of_face D f hne hinc hxf)
  rw [hemp, Finset.card_empty]; omega

/-- Any deep site's star deficit (`k ≥ 6`) is bounded above by `innerAreaDeficit D`. -/
theorem deep_star_deficit_le_innerAreaDeficit (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) {k : ℕ} (hk6 : 6 ≤ k) (hdeg : k ≤ siteDegree D z) :
    starDeficit k * D.rho ^ 2 ≤ innerAreaDeficit D := by
  have h1 := interior_star_deficit_lower D (deep_mem_interior D hz) hk6 hdeg
  let S : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z => f.val)
  have heq : (∑ f : IncidentFace D.center z, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext h
  have hsub : S ⊆ innerFaces D := by
    intro f hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
    exact mem_innerFaces_of_deep D hz g.val g.property
  rw [heq] at h1
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => face_deficit_nonneg D.normalizedCover f)

/-- Two face-disjoint deep stars sum to at most `innerAreaDeficit D`. -/
theorem disjoint_deep_stars_le_innerAreaDeficit (D : RadialStrictVoronoiCover 30 radius)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hdisj : ∀ f : D.Face, ¬ (z₁ ∈ f.val ∧ z₂ ∈ f.val))
    {k₁ k₂ : ℕ} (hk₁ : 6 ≤ k₁) (hk₂ : 6 ≤ k₂)
    (hd₁ : k₁ ≤ siteDegree D z₁) (hd₂ : k₂ ≤ siteDegree D z₂) :
    (starDeficit k₁ + starDeficit k₂) * D.rho ^ 2 ≤ innerAreaDeficit D := by
  let S₁ : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z₁ => f.val)
  let S₂ : Finset D.Face := Finset.univ.image (fun f : IncidentFace D.center z₂ => f.val)
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨g₂, _, hg₂⟩ := Finset.mem_image.mp h2
    exact hdisj g₁.val ⟨g₁.property, hg₂ ▸ g₂.property⟩
  have hsub : S₁ ∪ S₂ ⊆ innerFaces D := Finset.union_subset
    (fun f hf => by obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf; exact mem_innerFaces_of_deep D hz₁ g.val g.property)
    (fun f hf => by obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf; exact mem_innerFaces_of_deep D hz₂ g.val g.property)
  have heq₁ : (∑ f : IncidentFace D.center z₁, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S₁, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext h
  have heq₂ : (∑ f : IncidentFace D.center z₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)) =
      ∑ f ∈ S₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_image]; intro a _ b _ h; exact Subtype.ext h
  have h1 := interior_star_deficit_lower D (deep_mem_interior D hz₁) hk₁ hd₁
  have h2 := interior_star_deficit_lower D (deep_mem_interior D hz₂) hk₂ hd₂
  rw [heq₁] at h1; rw [heq₂] at h2
  have hunion : (∑ f ∈ S₁ ∪ S₂, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤ innerAreaDeficit D :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => face_deficit_nonneg D.normalizedCover f
  rw [Finset.sum_union hdisjS] at hunion
  linarith

/-- **Excised-Outer-Layer Area Transport to `innerAreaDeficit D`**:
given ANY set `E: Finset D.Face` of outer faces disjoint from `innerFaces D`,
if `L ≤ ((∑ k, scaledSectorArea D k) - (∑ f ∈ E, scaledFaceArea D f)) / U² + E.card * A_0`,
then `innerAreaDeficit D ≤ (D.faces.card * A_0 - L) * D.rho²`. -/
theorem innerAreaDeficit_le_of_excised_lower (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (E : Finset D.Face) (hdisj : Disjoint E (innerFaces D))
    {L : ℝ}
    (hL : L ≤ ((∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ E, scaledFaceArea D f) / upperRadius ^ 2 +
      (E.card : ℝ) * A0) :
    innerAreaDeficit D ≤ ((D.faces.card : ℝ) * A0 - L) * D.rho ^ 2 := by
  have hρ_pos : 0 < D.rho := rho_pos D
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos hρ_pos
  have hU2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
  have hsec_eq : ∑ k : Fin D.B, scaledSectorArea D k = ∑ f : D.Face, scaledFaceArea D f :=
    (lemma_B5_area_telescoping D).symm
  let R : Finset D.Face := Finset.univ \ E
  have hpart : (Finset.univ : Finset D.Face) = E ∪ R := by
    ext f; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
  have hdisjER : Disjoint E R := disjoint_sdiff_self_right
  have hin_sub_R : innerFaces D ⊆ R := fun f hf =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, Finset.disjoint_right.mp hdisj hf⟩
  have hsum_R_scaled : (∑ k : Fin D.B, scaledSectorArea D k) - ∑ f ∈ E, scaledFaceArea D f =
      ∑ f ∈ R, scaledFaceArea D f := by
    rw [hsec_eq, hpart, Finset.sum_union hdisjER]; ring
  have hsum_R_area : ∑ f ∈ R, scaledFaceArea D f = scaleFactor D.rho ^ 2 * ∑ f ∈ R, VoronoiStarArea.area f := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold scaledFaceArea VoronoiStarArea.area
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp [scaledCenter, cross, Prod.smul_mk]; ring
  have hR_card : (R.card : ℝ) + (E.card : ℝ) = (D.faces.card : ℝ) := by
    have h1 : E.card + R.card = (Finset.univ : Finset D.Face).card := by
      rw [← Finset.card_union_of_disjoint hdisjER, ← hpart]
    have h2 : (Finset.univ : Finset D.Face).card = D.faces.card := by
      rw [Finset.card_univ, Fintype.card_coe]; rfl
    have h3 : (E.card : ℝ) + (R.card : ℝ) = (D.faces.card : ℝ) := by exact_mod_cast (h1.trans h2)
    linarith
  have hsum_R_div_le : (∑ f ∈ R, scaledFaceArea D f) / upperRadius ^ 2 ≤
      (∑ f ∈ R, VoronoiStarArea.area f) / D.rho ^ 2 := by
    rw [hsum_R_area]
    have hfac := (scaleFactor_sq_mul_rho_sq_lt hρ_pos hU).le
    have hnn : 0 ≤ ∑ f ∈ R, VoronoiStarArea.area f :=
      Finset.sum_nonneg fun f _ => by
        have htp := positiveTriangle_positive D.normalizedCover f
        let t := positiveTriangle f
        have ht := positiveTriangle_valid D.normalizedCover f
        have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
        have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
        have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
        have harea : VoronoiStarArea.area f = orient (D.center t.a) (D.center t.b) (D.center t.c) / 2 := by
          change (∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2)) / 2 = _
          simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
          dsimp [orient, cross, vsub]; ring
        rw [harea]; linarith
    rw [div_le_div_iff₀ hU2 hρ2]
    nlinarith
  have hR_def_le : (∑ f ∈ R, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤
      ((D.faces.card : ℝ) * A0 - L) * D.rho ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_R_scaled] at hL
    have hL_act : L - (E.card : ℝ) * A0 ≤ (∑ f ∈ R, VoronoiStarArea.area f) / D.rho ^ 2 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hL_act hρ2.le
    rw [div_mul_cancel₀ _ hρ2.ne'] at hmul
    have hRA0 : (R.card : ℝ) * (A0 * D.rho ^ 2) = ((D.faces.card : ℝ) - (E.card : ℝ)) * A0 * D.rho ^ 2 := by
      rw [show (R.card : ℝ) = (D.faces.card : ℝ) - (E.card : ℝ) by linarith]; ring
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hin_sub_R
    fun f _ _ => face_deficit_nonneg D.normalizedCover f).trans hR_def_le

private theorem boundaryShift_two (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    boundaryShift D k 2 = D.boundary.next (D.boundary.next k) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add, boundaryShift_one, boundaryShift_one]

private theorem ordinary_edge_small_gap_lower {s1 s2 d z L : ℝ}
    (hd_pos : 0 < d) (hd_lt : d < 37 / 200)
    (hs1_lo : M0 ≤ s1) (hs2_lo : M0 ≤ s2) (hs1_hi : s1 ≤ S0) (hs2_hi : s2 ≤ S0)
    (hz0 : 0 ≤ z) (hsq_chord : z = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d))
    (hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ L * (37 / 200)) :
    L * d - (L * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))) ≤
      (1 / 2) * s1 * s2 * Real.sin d - capFn z + A0 := by
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hS0_lt : S0 < (4477 / 1000 : ℝ) := by
    unfold S0 Q0 upperRadius upperRadiusQ; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1mc : 1 - Real.cos d ≤ 1 - Real.cos (37 / 200) := by
    have hcos_ge : Real.cos (37 / 200) ≤ Real.cos d :=
      Real.antitoneOn_cos ⟨hd_pos.le, by linarith [Real.pi_gt_three]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hd_lt.le
    linarith
  have h1mc_num : 1 - Real.cos (37 / 200) ≤ 171 / 10000 := by
    have hchk : (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 37 200))).hi ≤
        (FixedIv.ofFrac 171 10000).lo := by decide +kernel
    have hsub := FixedIv.sub_contains FixedIv.one_contains
      (FixedIv.cos_contains (by simpa using FixedIv.ofFrac_contains (num := 37) (den := 200) (by norm_num)))
    have h171 := (FixedIv.ofFrac_contains (num := 171) (den := 10000) (by norm_num)).1
    have hdiv : ((FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 37 200))).hi : ℝ) / (S : ℝ) ≤
        ((FixedIv.ofFrac 171 10000).lo : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
    norm_num at h171; linarith [hsub.2]
  have hz_le148 : z ≤ 148 / 100 := by
    rw [hsq_chord]
    have hdiff_abs : |s1 - s2| ≤ 891 / 1000 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : (s1 - s2) ^ 2 ≤ (891 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs (s1 - s2)]; exact sq_le_sq' (by linarith [abs_nonneg (s1 - s2)]) hdiff_abs
    have hprod : s1 * s2 ≤ (4477 / 1000 : ℝ) * (4477 / 1000) :=
      mul_le_mul (hs1_hi.trans hS0_lt.le) (hs2_hi.trans hS0_lt.le) (by linarith) (by norm_num)
    have h1mc_nn : 0 ≤ 1 - Real.cos d := by linarith [Real.cos_le_one d]
    have h2prod : 2 * s1 * s2 * (1 - Real.cos d) ≤ 2 * ((4477 / 1000 : ℝ) * (4477 / 1000)) * (171 / 10000) := by
      have := mul_le_mul hprod (h1mc.trans h1mc_num) h1mc_nn (by norm_num); linarith
    have hnum : (891 / 1000 : ℝ) ^ 2 + 2 * ((4477 / 1000) * (4477 / 1000)) * (171 / 10000) ≤ 148 / 100 := by norm_num
    linarith
  have hcap_le : capFn z ≤ capFn (148 / 100) :=
    capFn_monotoneOn_Icc_zero_three ⟨hz0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hz_le148
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
  have hM2 : M0 ^ 2 ≤ s1 * s2 := by
    rw [_root_.sq]; exact mul_le_mul hs1_lo hs2_lo (by linarith) (by linarith)
  have hsec_ge : (1 / 2) * M0 ^ 2 * Real.sin d ≤ (1 / 2) * s1 * s2 * Real.sin d := by
    have := mul_le_mul_of_nonneg_right hM2 hsin_nn; linarith
  have hsin_secant : (Real.sin (37 / 200) / (37 / 200)) * d ≤ Real.sin d := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
      · exact Real.differentiable_sin.differentiableOn
      · exact (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn)
      · intro x hx
        rw [interior_Icc] at hx
        change deriv (deriv Real.sin) x ≤ 0
        rw [Real.deriv_sin, Real.deriv_cos]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
    have hconv_neg := hconc.2
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show (37 / 200 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by norm_num, by linarith [Real.pi_gt_three]⟩)
      (show (0 : ℝ) ≤ 1 - d / (37 / 200) by rw [sub_nonneg, div_le_one (by norm_num)]; linarith)
      (show (0 : ℝ) ≤ d / (37 / 200) by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconv_neg
    have harg : d / (37 / 200) * (37 / 200) = d := by field_simp
    rw [harg] at hconv_neg
    linarith [show Real.sin (37 / 200) / (37 / 200) * d = d / (37 / 200) * Real.sin (37 / 200) by ring]
  have hL_ge : (1 / 2) * M0 ^ 2 * (Real.sin (37 / 200) / (37 / 200)) ≤ L := by
    have hmul := mul_le_mul_of_nonneg_right hL_lo (by norm_num : (0 : ℝ) ≤ (37 / 200 : ℝ)⁻¹)
    have h1 : L * (37 / 200) * (37 / 200 : ℝ)⁻¹ = L := by ring
    have h2 : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) * (37 / 200 : ℝ)⁻¹ =
        (1 / 2) * M0 ^ 2 * (Real.sin (37 / 200) / (37 / 200)) := by ring
    linarith
  have hlow_ineq : L * d - (1 / 2) * M0 ^ 2 * Real.sin d ≤ L * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) := by
    have h1 : (L - (1 / 2) * M0 ^ 2 * (Real.sin (37 / 200) / (37 / 200))) * d ≤
        (L - (1 / 2) * M0 ^ 2 * (Real.sin (37 / 200) / (37 / 200))) * (37 / 200) :=
      mul_le_mul_of_nonneg_left hd_lt.le (by linarith)
    have h2 : (1 / 2) * M0 ^ 2 * ((Real.sin (37 / 200) / (37 / 200)) * d) ≤ (1 / 2) * M0 ^ 2 * Real.sin d :=
      mul_le_mul_of_nonneg_left hsin_secant (by positivity)
    have h3 : (1 / 2) * M0 ^ 2 * (Real.sin (37 / 200) / (37 / 200)) * (37 / 200) =
        (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) := by ring
    linarith
  linarith

/-- Direct single ordinary-edge taxed lower bound on `D` via `radial_variance_product_ge`,
`capFn_le_tangent`, and `taxedOrdFn_convexOn`. -/
theorem ordinary_edge_taxed_lower (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (k : Fin D.B)
    {zr d0 : ℝ} (hzr : zr ∈ Set.Ioo (0 : ℝ) 4)
    (hd0 : d0 ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius))
    (hb0 : 0 ≤ capDeriv zr) (hb_var : capDeriv zr ≤ 155 / 1000)
    (hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ taxedOrdDeriv (capDeriv zr) d0 * (37 / 200)) :
    let b := capDeriv zr
    let a := capFn zr - b * zr
    let L := taxedOrdDeriv b d0
    let B_hi := L * d0 - taxedOrdFn b d0 - (A0 - a)
    let B_lo := L * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))
    L * scaledPolarGap D k - max B_hi B_lo ≤
      (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 + A0 := by
  intro b a L B_hi B_lo
  have hB4 := lemma_B4_ccw_order D hU
  have hB3 := lemma_B3_scaled D hU k
  have hd_pos := hB4.2.2.1 k
  set d := scaledPolarGap D k
  set t1 := scaledFootprintHalfAngle D (D.boundary.owner k)
  set t2 := scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k))
  have ht1 := scaledFootprintHalfAngle_mem D hU k
  have ht2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
  rw [alphaMax_Q0_eq] at ht1 ht2
  have hd_le_sum : d ≤ t1 + t2 := hB3.2
  have hd_le_2a : d ≤ 2 * Real.arcsin upperRadius := by linarith [ht1.2, ht2.2]
  set s1 := scaledNormRadius D (D.boundary.owner k)
  set s2 := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
  have hs1_eq : s1 = radialRho upperRadius t1 := scaledNormRadius_eq_radialRho D hU k
  have hs2_eq : s2 = radialRho upperRadius t2 := scaledNormRadius_eq_radialRho D hU (D.boundary.next k)
  have hsec_eq : scaledSectorArea D k / upperRadius ^ 2 = (1 / 2) * s1 * s2 * Real.sin d :=
    scaledSectorArea_normalized D k
  have h7c : 7 ≤ D.boundary.count := seven_le_boundary D
  have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
    D.boundary.neighbor_labels_ne (by omega) k
  have hface_le := scaledFaceArea_div_U_sq_le_capFn D hU (boundaryEdgeFace D k) hne
    (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)
  have hchain1 := chain_polar_span_eq D hU k (r := 1) le_rfl (by decide)
  have hstep1 : ownerStep D 1 k = D.boundary.next k := rfl
  have hspan1 : chainPolarSpan D 1 k = d := by
    unfold chainPolarSpan; rw [Fin.sum_univ_one]; rfl
  have hang1 : angle (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) = d := by
    simpa only [hstep1, hspan1] using hchain1.2.2.1
  have hsq_chord : sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) / upperRadius ^ 2 =
      (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    rw [sqDist_div_U_sq_eq_chordSq, hang1, chordSq_eq_cos]
    dsimp only [s1, s2, scaledNormRadius]; ring
  set z := sqDist (scaledCenter D (D.boundary.owner k))
      (scaledCenter D (D.boundary.owner (D.boundary.next k))) / upperRadius ^ 2
  have hz0 : 0 ≤ z := div_nonneg (by dsimp [sqDist]; positivity) (sq_nonneg _)
  have hz4 : z ≤ 4 := by
    have hlt := scaled_consecutive_owner_sqDist_lt D hU k
    dsimp [z]; rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
  by_cases hbig : (37 / 200 : ℝ) ≤ d
  · have hcap_tan : capFn z ≤ a + b * z := by
      have h := capFn_le_tangent hzr.1 hzr.2 hz0 hz4
      dsimp [a, b]; linarith
    have hvar := radial_variance_product_ge ht1 ht2 hd_pos.le hd_le_sum
    rw [← hs1_eq, ← hs2_eq] at hvar
    have h2a_lt_half : 2 * Real.arcsin upperRadius < 1 / 2 := by
      have hchk : (FixedIv.scaleInt 2 alpha30Iv).hi < (FixedIv.ofFrac 1 2).lo := by decide +kernel
      have h2a : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
        simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
      have h12 := (FixedIv.ofFrac_contains (num := 1) (den := 2) (by decide)).1
      have hdiv : ((FixedIv.scaleInt 2 alpha30Iv).hi : ℝ) / (S : ℝ) <
          ((FixedIv.ofFrac 1 2).lo : ℝ) / (S : ℝ) := div_lt_div_of_pos_right (by exact_mod_cast hchk) S_pos_real
      norm_num at h12; linarith [h2a.2]
    have hw_mono : MonotoneOn (fun x => Real.sin x - 4 * b * (1 - Real.cos x))
        (Set.Icc (37 / 200 : ℝ) (2 * Real.arcsin upperRadius)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
      · intro x _; exact (((Real.hasDerivAt_sin x).sub (((hasDerivAt_const x (1 : ℝ)).sub
          (Real.hasDerivAt_cos x)).const_mul (4 * b)))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hhd : HasDerivAt (fun y => Real.sin y - 4 * b * (1 - Real.cos y))
            (Real.cos x - 4 * b * Real.sin x) x :=
          ((Real.hasDerivAt_sin x).sub (((hasDerivAt_const x (1 : ℝ)).sub
            (Real.hasDerivAt_cos x)).const_mul (4 * b))).congr_deriv (by ring)
        rw [hhd.deriv]
        have hsin_le : Real.sin x ≤ 1 / 2 :=
          (Real.sin_le (by linarith [hx.1])).trans (by linarith [hx.2, h2a_lt_half])
        have hcos_ge : (4 / 5 : ℝ) ≤ Real.cos x := by
          have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := by
            have h2 := Real.one_sub_sq_div_two_le_cos (x := x); exact h2
          nlinarith [hx.1, hx.2, h2a_lt_half]
        have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2, h2a_lt_half, Real.pi_gt_three])
        nlinarith [hb0, hb_var]
    have hw_ge_cut : Real.sin (37 / 200) - 4 * b * (1 - Real.cos (37 / 200)) ≤
        Real.sin d - 4 * b * (1 - Real.cos d) :=
      hw_mono ⟨le_rfl, by linarith [hd0.1, hd0.2]⟩ ⟨hbig, hd_le_2a⟩ hbig
    have hsin_cut : (1839 / 10000 : ℝ) ≤ Real.sin (37 / 200) := by
      have hchk : (FixedIv.ofFrac 1839 10000).hi ≤ (FixedIv.sin (FixedIv.ofFrac 37 200)).lo := by decide +kernel
      have h1 := (FixedIv.ofFrac_contains (num := 1839) (den := 10000) (by decide)).2
      have h2 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 37) (den := 200) (by decide))).1
      have hdiv : ((FixedIv.ofFrac 1839 10000).hi : ℝ) / (S : ℝ) ≤
          ((FixedIv.sin (FixedIv.ofFrac 37 200)).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
      norm_num at h1 h2; linarith
    have h1mc_cut : 1 - Real.cos (37 / 200) ≤ 171 / 10000 := by
      have hchk : (FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 37 200))).hi ≤
          (FixedIv.ofFrac 171 10000).lo := by decide +kernel
      have hsub := FixedIv.sub_contains FixedIv.one_contains
        (FixedIv.cos_contains (by simpa using FixedIv.ofFrac_contains (num := 37) (den := 200) (by decide)))
      have h171 := (FixedIv.ofFrac_contains (num := 171) (den := 10000) (by decide)).1
      have hdiv : ((FixedIv.sub FixedIv.one (FixedIv.cos (FixedIv.ofFrac 37 200))).hi : ℝ) / (S : ℝ) ≤
          ((FixedIv.ofFrac 171 10000).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hchk) S_pos_real.le
      norm_num at h171; linarith [hsub.2]
    have hw_coef : b ≤ (9 / 10 : ℝ) * (Real.sin d - 4 * b * (1 - Real.cos d)) := by
      have h1 : 4 * b * (1 - Real.cos (37 / 200)) ≤ 4 * (155 / 1000) * (171 / 10000) := by
        have hnn : 0 ≤ 1 - Real.cos (37 / 200) := by linarith [Real.cos_le_one (37 / 200 : ℝ)]
        exact mul_le_mul (by linarith) h1mc_cut hnn (by norm_num)
      linarith
    have hw_nn : 0 ≤ Real.sin d - 4 * b * (1 - Real.cos d) := by linarith [hb0]
    have hrad_collapse : taxedOrdFn b d ≤ (1 / 2) * s1 * s2 * Real.sin d - b * z := by
      unfold taxedOrdFn
      rw [hsq_chord]
      have hmul := mul_le_mul_of_nonneg_right hvar (by linarith : 0 ≤ (1 / 2) * (Real.sin d - 4 * b * (1 - Real.cos d)))
      have hdiff_nn : 0 ≤ ((9 / 10) * (Real.sin d - 4 * b * (1 - Real.cos d)) - b) * (s1 - s2) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hconv := taxedOrdFn_convexOn (b := b) (dMin := 37 / 200) (Or.inr ⟨hb0, by linarith, rfl⟩)
    have htan := convex_tangent_le hconv hd0 (hasDerivAt_taxedOrdFn (by linarith [hd0.1]) hd0.2) ⟨hbig, hd_le_2a⟩
    have hsub_eq : (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 =
        scaledSectorArea D k / upperRadius ^ 2 - scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 :=
      sub_div _ _ _
    rw [hsub_eq, hsec_eq]
    have hmax := le_max_left B_hi B_lo
    dsimp only [B_hi, L] at hmax ⊢
    linarith
  · push Not at hbig
    have hrho_band1 := lemma_B1_radial_band D hU k
    have hrho_band2 := lemma_B1_radial_band D hU (D.boundary.next k)
    have hlow := ordinary_edge_small_gap_lower hd_pos hbig
      hrho_band1.1.le hrho_band2.1.le hrho_band1.2.le hrho_band2.2.le hz0 hsq_chord hL_lo
    have hsub_eq : (scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 =
        scaledSectorArea D k / upperRadius ^ 2 - scaledFaceArea D (boundaryEdgeFace D k) / upperRadius ^ 2 :=
      sub_div _ _ _
    rw [hsub_eq, hsec_eq]
    have hmax := le_max_right B_hi B_lo
    dsimp only [B_lo] at hmax ⊢
    linarith [hlow, hface_le, hmax]

/-- For any raw `OOO` ear tip `k`, `OriginalOwnerEar.exists_faces` gives the unique
opposite partner face `rawEarBackFace D k` across the ear cut chord `{O_{k-1}, O_{k+1}}`. -/
theorem exists_raw_ear_backFace (D : RadialStrictVoronoiCover 30 radius)
    {k : Fin D.B} (hk : isRawOOOEars D k) :
    ∃ back : D.Face, back ≠ boundaryEdgeFace D k ∧
      D.boundary.owner (boundaryPrev D k) ∈ back.val ∧
      D.boundary.owner (D.boundary.next k) ∈ back.val := by
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := h7
  have hval := rawOOOEars_face_val D hk
  have hne : D.boundary.owner (D.boundary.next k) ≠ D.boundary.owner (boundaryPrev D k) := by
    have hshift := boundaryShift_eq_iff D (boundaryPrev D k) (r := 2) (s := 0) (by omega) (by omega)
    have h2 : boundaryShift D (boundaryPrev D k) 2 = D.boundary.next k := by
      rw [boundaryShift_two, boundaryNext_prev]
    rw [h2, boundaryShift_zero] at hshift
    exact D.owner_injective.ne (hshift.not.mpr (by decide))
  have hchord : VoronoiAdjacent D.center
      (D.boundary.owner (D.boundary.next (D.boundary.next (boundaryPrev D k))))
      (D.boundary.owner (boundaryPrev D k)) := by
    rw [boundaryNext_prev]
    exact adjacent_of_face D (boundaryEdgeFace D k) hne
      (by rw [hval]; simp) (by rw [hval]; simp)
  obtain ⟨ear, back, hneF, hearVal, hbackDir⟩ :=
    OriginalOwnerEar.exists_faces D.boundary D.normalizedCover D.rho_half
      D.normalizedCover D.prepared.private_points (by omega) (boundaryPrev D k) hchord
  rw [boundaryNext_prev] at hearVal hbackDir
  have hear_eq : ear = boundaryEdgeFace D k :=
    boundaryEdgeFace_unique D k (by rw [hearVal]; simp) (by rw [hearVal]; simp)
  obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover back hbackDir
  exact ⟨back, hear_eq ▸ hneF.symm, h1, h2⟩

def rawEarBackFace (D : RadialStrictVoronoiCover 30 radius)
    {k : Fin D.B} (hk : isRawOOOEars D k) : D.Face :=
  (exists_raw_ear_backFace D hk).choose

private theorem cross_eq_length_mul_sin_of_pos {p q : Point} (hcr : 0 < cross p q) :
    cross p q = length p * length q * Real.sin (angle p q) := by
  have hlag : cross p q ^ 2 + dot p q ^ 2 = length p ^ 2 * length q ^ 2 := by
    rw [length_sq, length_sq]; dsimp [cross, dot, sqNorm]; ring
  have hdot := gram p q
  have hsq : cross p q ^ 2 = (length p * length q * Real.sin (angle p q)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sin_sq]
    have : dot p q ^ 2 = length p ^ 2 * length q ^ 2 * Real.cos (angle p q) ^ 2 := by
      rw [hdot]; ring
    linarith
  have hsin_nn : 0 ≤ Real.sin (angle p q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc p q).1 (angle_mem_Icc p q).2
  have hrhs_nn : 0 ≤ length p * length q * Real.sin (angle p q) :=
    mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _)) hsin_nn
  nlinarith

/-- Exact ear-telescoping area identity on `D`:
`scaledSectorArea D (prev k) + scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)
 = cross (scaledCenter D (O_{k-1})) (scaledCenter D (O_{k+1})) / 2`. -/
theorem raw_ear_sector_telescope (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {k : Fin D.B} (hk : isRawOOOEars D k) :
    scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
      scaledFaceArea D (boundaryEdgeFace D k) =
      cross (scaledCenter D (D.boundary.owner (boundaryPrev D k)))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) / 2 := by
  let p0 := scaledCenter D (D.boundary.owner (boundaryPrev D k))
  let p1 := scaledCenter D (D.boundary.owner k)
  let p2 := scaledCenter D (D.boundary.owner (D.boundary.next k))
  have hval := rawOOOEars_face_val D hk
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := h7
  have hne01 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner k := by
    have := D.boundary.neighbor_labels_ne (by omega) (boundaryPrev D k)
    rwa [boundaryNext_prev] at this
  have hne12 : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
    D.boundary.neighbor_labels_ne (by omega) k
  have hne02 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) := by
    have hshift := boundaryShift_eq_iff D (boundaryPrev D k) (r := 0) (s := 2) (by omega) (by omega)
    have h2 : boundaryShift D (boundaryPrev D k) 2 = D.boundary.next k := by
      rw [boundaryShift_two, boundaryNext_prev]
    rw [h2, boundaryShift_zero] at hshift
    exact D.owner_injective.ne (hshift.not.mpr (by decide))
  have harea := scaledFaceArea_eq_half_abs_orient D hU (boundaryEdgeFace D k) hne01 hne02.symm hne12.symm
    (by rw [hval]; simp) (by rw [hval]; simp) (by rw [hval]; simp)
  have hdir := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
    D.boundary D.normalizedCover D.rho_half (boundaryPrev D k) (boundaryEdgeFace D k)
    (by rw [hval]; simp) (by rw [boundaryNext_prev, hval]; simp)
  rw [boundaryNext_prev] at hdir
  have hpos_or : 0 < orient p0 p1 p2 := by
    let t := positiveTriangle (boundaryEdgeFace D k)
    have htp := positiveTriangle_positive D.normalizedCover (boundaryEdgeFace D k)
    have hv := positiveTriangle_vertices (boundaryEdgeFace D k)
    rw [hval] at hv
    have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
    have hor_sc : orient p0 p1 p2 = scaleFactor D.rho ^ 2 *
        orient (D.center (D.boundary.owner (boundaryPrev D k))) (D.center (D.boundary.owner k))
          (D.center (D.boundary.owner (D.boundary.next k))) := by
      simp only [p0, p1, p2, scaledCenter, orient, cross, vsub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hor_sc]
    apply mul_pos (sq_pos_of_pos hlam)
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
    have hmem2 : D.boundary.owner (D.boundary.next k) ∈ t.vertices := by rw [hv]; simp
    simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert,
      Finset.mem_singleton] at hmem2
    rcases hdir with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
    · rcases hmem2 with h | h | h
      · exact (hne02 (ha.trans h.symm)).elim
      · exact (hne12 (hb.trans h.symm)).elim
      · rwa [ha, hb, h]
    · rcases hmem2 with h | h | h
      · have heq : orient (D.center t.a) (D.center t.b) (D.center t.c) =
            orient (D.center t.b) (D.center t.c) (D.center t.a) := by dsimp [orient, cross, vsub]; ring
        rw [heq] at htp; rwa [hb, hc, h]
      · exact (hne02 (hb.trans h.symm)).elim
      · exact (hne12 (hc.trans h.symm)).elim
    · rcases hmem2 with h | h | h
      · exact (hne12 (ha.trans h.symm)).elim
      · have heq : orient (D.center t.a) (D.center t.b) (D.center t.c) =
            orient (D.center t.c) (D.center t.a) (D.center t.b) := by dsimp [orient, cross, vsub]; ring
        rw [heq] at htp; rwa [hc, ha, h]
      · exact (hne02 (hc.trans h.symm)).elim
  rw [harea, abs_of_pos hpos_or]
  have hsec_cr (j : Fin D.B) :
      scaledSectorArea D j =
        cross (scaledCenter D (D.boundary.owner j))
          (scaledCenter D (D.boundary.owner (D.boundary.next j))) / 2 := by
    have hB4 := lemma_B4_ccw_order D hU
    have hch := chain_polar_span_eq D hU j (r := 1) le_rfl (by decide)
    have hst : ownerStep D 1 j = D.boundary.next j := rfl
    have hsp : chainPolarSpan D 1 j = scaledPolarGap D j := by
      unfold chainPolarSpan; rw [Fin.sum_univ_one]; rfl
    have hang : angle (scaledCenter D (D.boundary.owner j))
        (scaledCenter D (D.boundary.owner (D.boundary.next j))) = scaledPolarGap D j := by
      simpa only [hst, hsp] using hch.2.2.1
    have hcr := cross_eq_length_mul_sin_of_pos (hB4.2.1 j)
    rw [hang] at hcr
    unfold scaledSectorArea
    rw [hcr]; ring
  have hsec1 : scaledSectorArea D (boundaryPrev D k) = cross p0 p1 / 2 := by
    have h := hsec_cr (boundaryPrev D k)
    rwa [boundaryNext_prev] at h
  have hsec2 : scaledSectorArea D k = cross p1 p2 / 2 := hsec_cr k
  rw [hsec1, hsec2]
  dsimp only [orient, cross, vsub]; ring

/-- Direct single-ear taxed lower bound on `D` (`bc ≤ -1/5`, `d1 ∈ (0, β_0)`, `taxedEarFn_convexOn`). -/
theorem single_ear_taxed_lower (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {k : Fin D.B} (hk : isRawOOOEars D k)
    {zc d1 L : ℝ} (hzc : zc ∈ Set.Ioo (0 : ℝ) 4)
    (hd1 : d1 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)))
    (hbc : capDeriv zc ≤ -(1 / 5 : ℝ)) :
    let bc := capDeriv zc
    let ac := capFn zc - bc * zc
    let L1 := taxedEarDeriv bc d1
    let B_ear := L1 * d1 - taxedEarFn bc d1 - (2 * A0 - ac) +
      max 0 ((L - L1) * (2 * Real.arcsin (1 / M0)))
    L * (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k) - B_ear ≤
      (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
        scaledFaceArea D (boundaryEdgeFace D k) -
        scaledFaceArea D (rawEarBackFace D hk)) / upperRadius ^ 2 + 2 * A0 := by
  intro bc ac L1 B_ear
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := h7
  have hchain2 := chain_polar_span_eq D hU (boundaryPrev D k) (r := 2) (by decide) (by decide)
  have hstep2 : ownerStep D 2 (boundaryPrev D k) = D.boundary.next k := by
    change D.boundary.next (D.boundary.next (boundaryPrev D k)) = D.boundary.next k
    rw [boundaryNext_prev]
  have hspan2 : chainPolarSpan D 2 (boundaryPrev D k) =
      scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k := by
    unfold chainPolarSpan
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ownerStep, Function.iterate_zero, id_eq,
      Function.iterate_one, boundaryNext_prev]
  set d := scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k
  let p0 := scaledCenter D (D.boundary.owner (boundaryPrev D k))
  let p2 := scaledCenter D (D.boundary.owner (D.boundary.next k))
  have hcr2 : 0 < cross p0 p2 := by simpa only [hstep2] using hchain2.1
  have hang2 : angle p0 p2 = d := by simpa only [hstep2, hspan2] using hchain2.2.2.1
  have hd_pos : 0 < d := by simpa only [hspan2] using hchain2.2.2.2.1
  have hd_lt_pi : d < Real.pi := by simpa only [hspan2] using hchain2.2.2.2.2.1
  have hd_ub_t : d ≤ scaledFootprintHalfAngle D (D.boundary.owner (boundaryPrev D k)) +
      2 * Real.arcsin upperRadius +
      scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k)) := by
    have h := hchain2.2.2.2.2.2
    rw [hstep2, hspan2, alphaMax_Q0_eq] at h
    norm_num at h; linarith
  set s0 := scaledNormRadius D (D.boundary.owner (boundaryPrev D k))
  set s2 := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
  set t0 := scaledFootprintHalfAngle D (D.boundary.owner (boundaryPrev D k))
  set t2 := scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k))
  have ht0 := scaledFootprintHalfAngle_mem D hU (boundaryPrev D k)
  have ht2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
  rw [alphaMax_Q0_eq] at ht0 ht2
  have hs0_eq : s0 = radialRho upperRadius t0 := scaledNormRadius_eq_radialRho D hU (boundaryPrev D k)
  have hs2_eq : s2 = radialRho upperRadius t2 := scaledNormRadius_eq_radialRho D hU (D.boundary.next k)
  have hne02 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) := by
    have hshift := boundaryShift_eq_iff D (boundaryPrev D k) (r := 0) (s := 2) (by omega) (by omega)
    have h2 : boundaryShift D (boundaryPrev D k) 2 = D.boundary.next k := by
      rw [boundaryShift_two, boundaryNext_prev]
    rw [h2, boundaryShift_zero] at hshift
    exact D.owner_injective.ne (hshift.not.mpr (by decide))
  have hback_spec := (exists_raw_ear_backFace D hk).choose_spec
  have hback_le := scaledFaceArea_div_U_sq_le_capFn D hU (rawEarBackFace D hk) hne02
    hback_spec.2.1 hback_spec.2.2
  have hsq_chord : sqDist p0 p2 / upperRadius ^ 2 = (s0 - s2) ^ 2 + 2 * s0 * s2 * (1 - Real.cos d) := by
    rw [sqDist_div_U_sq_eq_chordSq, hang2, chordSq_eq_cos]
    dsimp only [s0, s2, scaledNormRadius]; ring
  set z := sqDist p0 p2 / upperRadius ^ 2
  have hz0 : 0 ≤ z := div_nonneg (by dsimp [sqDist]; positivity) (sq_nonneg _)
  have hz4 : z ≤ 4 := by
    have hadj : VoronoiAdjacent D.center (D.boundary.owner (boundaryPrev D k))
        (D.boundary.owner (D.boundary.next k)) :=
      adjacent_of_face D (rawEarBackFace D hk) hne02 hback_spec.2.1 hback_spec.2.2
    have hlt := scaled_voronoiAdjacent_sqDist_lt D hU hadj
    dsimp [z]; rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith
  have hM0_le0 : M0 ≤ s0 := (lemma_B1_radial_band D hU (boundaryPrev D k)).1.le
  have hM0_le2 : M0 ≤ s2 := (lemma_B1_radial_band D hU (D.boundary.next k)).1.le
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hd_le_b0 : d ≤ 2 * Real.arcsin (1 / M0) := by
    have h1mc : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (d / 2)]
    have hsin_nn : 0 ≤ Real.sin (d / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hM2 : M0 ^ 2 ≤ s0 * s2 := by nlinarith
    have hsin2 : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤ 4 := by
      rw [hsq_chord, h1mc] at hz4
      nlinarith [sq_nonneg (s0 - s2), sq_nonneg (Real.sin (d / 2))]
    have hsin_le : Real.sin (d / 2) ≤ 1 / M0 := by
      rw [le_div_iff₀ hM0_pos]; nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have has := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at has
    linarith
  have hcross_eq : cross p0 p2 / 2 / upperRadius ^ 2 = (1 / 2) * s0 * s2 * Real.sin d := by
    have hcr := cross_eq_length_mul_sin_of_pos hcr2
    rw [hang2] at hcr; rw [hcr]
    dsimp only [s0, s2, scaledNormRadius]
    field_simp [upperRadius_pos.ne']
    ring
  have hcap_tan : capFn z ≤ ac + bc * z := by
    have h := capFn_le_tangent hzc.1 hzc.2 hz0 hz4
    dsimp [ac, bc]; linarith
  set tEar := max 0 (d / 2 - Real.arcsin upperRadius)
  have htEar_le : 2 * tEar ≤ t0 + t2 := by
    dsimp [tEar]
    rcases max_cases (0 : ℝ) (d / 2 - Real.arcsin upperRadius) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [ht0.1, ht2.1]
    · rw [h]; linarith [hd_ub_t]
  have hrad_prod := radial_variance_product_ge ht0 ht2 (by dsimp [tEar]; positivity) htEar_le
  rw [← hs0_eq, ← hs2_eq, show 2 * tEar / 2 = tEar by ring] at hrad_prod
  have hrho2_le : radialRho upperRadius tEar ^ 2 ≤ s0 * s2 := by nlinarith [sq_nonneg (s0 - s2)]
  have hw_nn : 0 ≤ Real.sin d - 4 * bc * (1 - Real.cos d) := by
    have hsn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le hd_lt_pi.le
    have h1mc : 0 ≤ 1 - Real.cos d := by linarith [Real.cos_le_one d]
    nlinarith
  have hbc_diff : 0 ≤ (-bc) * (s0 - s2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hear_collapse : taxedEarFn bc d ≤ (1 / 2) * s0 * s2 * Real.sin d - bc * z := by
    unfold taxedEarFn
    rw [hsq_chord]
    have hmul := mul_le_mul_of_nonneg_right hrho2_le (by linarith : 0 ≤ (1 / 2) * (Real.sin d - 4 * bc * (1 - Real.cos d)))
    linarith
  have hconv := taxedEarFn_convexOn hbc
  have htan := convex_tangent_le hconv hd1 (hasDerivAt_taxedEarFn hd1.1.le hd1.2) ⟨hd_pos.le, hd_le_b0⟩
  have hlin_gap : (L - L1) * d ≤ max 0 ((L - L1) * (2 * Real.arcsin (1 / M0))) := by
    by_cases hsign : 0 ≤ L - L1
    · exact (mul_le_mul_of_nonneg_left hd_le_b0 hsign).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hd_pos.le).trans (le_max_left _ _)
  have htel := raw_ear_sector_telescope D hU hk
  have hsplit : (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
      scaledFaceArea D (boundaryEdgeFace D k) - scaledFaceArea D (rawEarBackFace D hk)) / upperRadius ^ 2 =
      cross p0 p2 / 2 / upperRadius ^ 2 - scaledFaceArea D (rawEarBackFace D hk) / upperRadius ^ 2 := by
    rw [htel, sub_div]
  rw [hsplit, hcross_eq]
  have hstep_ear : L * d - B_ear ≤ taxedEarFn bc d + (2 * A0 - ac) := by
    dsimp only [B_ear]; linarith [htan, hlin_gap]
  have hstep_face : (1 / 2) * s0 * s2 * Real.sin d - bc * z + (2 * A0 - ac) ≤
      (1 / 2) * s0 * s2 * Real.sin d - scaledFaceArea D (rawEarBackFace D hk) / upperRadius ^ 2 + 2 * A0 := by
    linarith [hback_le, hcap_tan]
  linarith [hstep_ear, hear_collapse, hstep_face]

/-- Clean single-ear layout: all `OOO` boundary edges are owned by `singleEarIndices D`
(i.e. zero quad caps or higher `OOO` outer caps), and every single ear's back face
is an `SOO` face (not an internal `OOO` face). In particular, this holds automatically
whenever `oooBoundaryEdges D = ∅` (`e = 0`). -/
def CleanSingleEarLayout (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  oooBoundaryEdges D = (singleEarIndices D).biUnion (earOwnedEdges D) ∧
  ∀ (k : Fin D.B) (hk : k ∈ singleEarIndices D),
    ((rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val ∩ BoundarySites D).card = 2

theorem cleanSingleEarLayout_of_ooo_empty (D : RadialStrictVoronoiCover 30 radius)
    (hemp : oooBoundaryEdges D = ∅) :
    CleanSingleEarLayout D ∧ singleEarCount D = 0 := by
  have h1 := ear_cap_edges_le_ooo D
  rw [hemp, Finset.card_empty] at h1
  have he0 : singleEarCount D = 0 := by omega
  have hse_empty : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he0
  refine ⟨⟨by rw [hemp, hse_empty]; simp, fun k hk => by rw [hse_empty] at hk; cases hk⟩, he0⟩

/-- Under `CleanSingleEarLayout D`, summing ordinary-edge and single-ear taxed lower
bounds produces an explicit upper bound on `innerAreaDeficit D`. -/
theorem innerAreaDeficit_le_of_clean_single_tangent (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (hClean : CleanSingleEarLayout D)
    {zr d0 zc d1 : ℝ}
    (hzr : zr ∈ Set.Ioo (0 : ℝ) 4)
    (hd0 : d0 ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius))
    (hb0 : 0 ≤ capDeriv zr) (hb_var : capDeriv zr ≤ 155 / 1000)
    (hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ taxedOrdDeriv (capDeriv zr) d0 * (37 / 200))
    (hEarP : singleEarCount D = 0 ∨
      (zc ∈ Set.Ioo (0 : ℝ) 4 ∧ d1 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)) ∧
        capDeriv zc ≤ -(1 / 5 : ℝ))) :
    let b := capDeriv zr
    let a := capFn zr - b * zr
    let L := taxedOrdDeriv b d0
    let B_ord := max (L * d0 - taxedOrdFn b d0 - (A0 - a))
      (L * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
    let bc := capDeriv zc
    let ac := capFn zc - bc * zc
    let L1 := taxedEarDeriv bc d1
    let B_ear := L1 * d1 - taxedEarFn bc d1 - (2 * A0 - ac) +
      max 0 ((L - L1) * (2 * Real.arcsin (1 / M0)))
    let e := singleEarCount D
    innerAreaDeficit D ≤
      ((D.faces.card : ℝ) * A0 -
        (L * (2 * Real.pi) - ((D.B - 2 * e : ℕ) : ℝ) * B_ord - (e : ℝ) * B_ear)) * D.rho ^ 2 := by
  intro b a L B_ord bc ac L1 B_ear e
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := h7
  have hB4 := lemma_B4_ccw_order D hU
  let ordEdges : Finset (Fin D.B) := Finset.univ \ oooBoundaryEdges D
  have hse_sub_raw : singleEarIndices D ⊆ rawOOOEars D := fun k hk =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.1⟩
  have hdisj_owned : (↑(singleEarIndices D) : Set (Fin D.B)).PairwiseDisjoint (earOwnedEdges D) :=
    (earOwnedEdges_pairwiseDisjoint D).subset hse_sub_raw
  have howned_eq (k : Fin D.B) (hk : k ∈ singleEarIndices D) :
      earOwnedEdges D k = {boundaryPrev D k, k} := by
    have hsp := (Finset.mem_filter.mp hk).2
    have hnq : ¬ isQuadCap D k := hsp.2
    unfold isQuadCap at hnq; push Not at hnq
    unfold earOwnedEdges; simp [hnq.1, hnq.2]
  have hooo_card : (oooBoundaryEdges D).card = 2 * e := by
    rw [hClean.1, Finset.card_biUnion hdisj_owned]
    calc
      _ = ∑ k ∈ singleEarIndices D, 2 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [earOwnedEdges_card D k, ite_eq_right (Finset.mem_filter.mp hk).2.2]
      _ = 2 * e := by simp [e, singleEarCount, Nat.mul_comm]
  have h2e_le : 2 * e ≤ D.B := by
    have := Finset.card_le_univ (oooBoundaryEdges D); rw [Fintype.card_fin] at this; omega
  have hord_card : ordEdges.card = D.B - 2 * e := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hooo_card]
  -- Build the 3 pairwise-disjoint excised face families (ordinary SOO, ear OOO, ear back SOO).
  let F_ord : Finset D.Face := ordEdges.image (boundaryEdgeFace D)
  let F_ear : Finset D.Face := (singleEarIndices D).image (boundaryEdgeFace D)
  let F_back : Finset D.Face := (singleEarIndices D).attach.image
    (fun k => rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)
  -- Helper: any `SOO` face has a UNIQUE `OO` pair (its 2 boundary sites).
  have hord_is_SOO (k : Fin D.B) (hk : k ∈ ordEdges) :
      ((boundaryEdgeFace D k).val ∩ BoundarySites D) =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} := by
    have hnot : ¬ isOOOBoundaryEdge D k := by
      have h1 := (Finset.mem_sdiff.mp hk).2
      simpa [oooBoundaryEdges] using h1
    ext x
    rw [boundaryEdgeFace_val D k]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hxb⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot hxb).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, D.boundary.owner_boundary k⟩
      · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary (D.boundary.next k)⟩
  have hback_is_SOO (k : Fin D.B) (hk : k ∈ singleEarIndices D) :
      ((rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val ∩ BoundarySites D) =
        {D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} := by
    have hsp := (exists_raw_ear_backFace D (Finset.mem_filter.mp hk).2.1).choose_spec
    have hsub : ({D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
        (rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val ∩ BoundarySites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hsp.2.1, D.boundary.owner_boundary _⟩
      · exact Finset.mem_inter.mpr ⟨hsp.2.2, D.boundary.owner_boundary _⟩
    have hne : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) := by
      have hshift := boundaryShift_eq_iff D (boundaryPrev D k) (r := 0) (s := 2) (by omega) (by omega)
      have h2 : boundaryShift D (boundaryPrev D k) 2 = D.boundary.next k := by
        rw [boundaryShift_two, boundaryNext_prev]
      rw [h2, boundaryShift_zero] at hshift
      exact D.owner_injective.ne (hshift.not.mpr (by decide))
    have hcard2 : ({D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)).card = 2 :=
      Finset.card_pair hne
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hClean.2 k hk, hcard2])).symm
  -- Pairwise distinctness of the 3 face families and injectivity of each map:
  have hord_inj : Set.InjOn (boundaryEdgeFace D) (ordEdges : Set (Fin D.B)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hpair : ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
        {D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} := by
      rw [← hord_is_SOO k₁ hk₁, ← hord_is_SOO k₂ hk₂, heq]
    have hmem : D.boundary.owner k₁ ∈ ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact D.owner_injective h
    · exfalso
      have hk1_eq : k₁ = D.boundary.next k₂ := D.owner_injective h
      have hmem2 : D.boundary.owner (D.boundary.next k₁) ∈
          ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · have : boundaryShift D k₂ 2 = boundaryShift D k₂ 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add, boundaryShift_one, boundaryShift_one,
            ← hk1_eq, boundaryShift_zero]
          exact D.owner_injective h2
        exact (by decide : 2 ≠ 0) ((boundaryShift_eq_iff D k₂ (by omega) (by omega)).mp this)
      · exact D.boundary.neighbor_labels_ne (by omega) k₁ (by rw [h2, ← hk1_eq])
  have hear_inj : Set.InjOn (boundaryEdgeFace D) (singleEarIndices D : Set (Fin D.B)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hdisj := hdisj_owned hk₁ hk₂ hne
    have h1 : k₁ ∈ earOwnedEdges D k₁ := by rw [howned_eq k₁ hk₁]; simp
    have h2 : k₂ ∈ earOwnedEdges D k₂ := by rw [howned_eq k₂ hk₂]; simp
    have hv1 := rawOOOEars_face_val D (Finset.mem_filter.mp hk₁).2.1
    have hv2 := rawOOOEars_face_val D (Finset.mem_filter.mp hk₂).2.1
    have heqV : ({D.boundary.owner (boundaryPrev D k₁), D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
        {D.boundary.owner (boundaryPrev D k₂), D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} :=
      hv1.symm.trans ((congrArg Subtype.val heq).trans hv2)
    have hmem : D.boundary.owner k₁ ∈ ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
      rw [← heqV]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hk1 : k₁ = boundaryPrev D k₂ := D.owner_injective h
      exact Finset.disjoint_left.mp hdisj h1 (by rw [howned_eq k₂ hk₂, hk1]; simp)
    · exact hne (D.owner_injective h)
    · have hk1 : k₁ = D.boundary.next k₂ := D.owner_injective h
      have hprev1 : boundaryPrev D k₁ = k₂ := by rw [hk1, boundaryPrev_next]
      exact Finset.disjoint_left.mp hdisj (by rw [howned_eq k₁ hk₁, hprev1]; simp) h2
  have hback_inj : Set.InjOn (fun k : {x // x ∈ singleEarIndices D} =>
      rawEarBackFace D (Finset.mem_filter.mp k.property).2.1) ((singleEarIndices D).attach : Set _) := by
    intro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq
    dsimp only at heq
    apply Subtype.ext
    have hpair : ({D.boundary.owner (boundaryPrev D k₁), D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
        {D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} := by
      rw [← hback_is_SOO k₁ hk₁, ← hback_is_SOO k₂ hk₂, heq]
    have hmem : D.boundary.owner (boundaryPrev D k₁) ∈
        ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact boundaryPrev_injective D (D.owner_injective h)
    · exfalso
      have h1 : boundaryPrev D k₁ = D.boundary.next k₂ := D.owner_injective h
      have hmem2 : D.boundary.owner (D.boundary.next k₁) ∈
          ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · have h2' : D.boundary.next k₁ = boundaryPrev D k₂ := D.owner_injective h2
        have hshift4 : boundaryShift D (boundaryPrev D k₂) 4 = boundaryShift D (boundaryPrev D k₂) 0 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, ← boundaryShift_add]
          have hs2 : boundaryShift D (boundaryPrev D k₂) 2 = D.boundary.next k₂ := by
            rw [boundaryShift_two, boundaryNext_prev]
          rw [hs2, ← h1]
          have hs2' : boundaryShift D (boundaryPrev D k₁) 2 = D.boundary.next k₁ := by
            rw [boundaryShift_two, boundaryNext_prev]
          rw [hs2', h2', boundaryShift_zero]
        exact (by decide : 4 ≠ 0) ((boundaryShift_eq_iff D (boundaryPrev D k₂) (by omega) (by omega)).mp hshift4)
      · have : boundaryShift D (boundaryPrev D k₁) 2 = boundaryShift D (boundaryPrev D k₁) 0 := by
          have hs2' : boundaryShift D (boundaryPrev D k₁) 2 = D.boundary.next k₁ := by
            rw [boundaryShift_two, boundaryNext_prev]
          rw [hs2', D.owner_injective h2, ← h1, boundaryShift_zero]
        exact (by decide : 2 ≠ 0) ((boundaryShift_eq_iff D (boundaryPrev D k₁) (by omega) (by omega)).mp this)
  -- Disjointness between `F_ord`, `F_ear`, `F_back`, and `innerFaces D`:
  have hcard_ear_bnd (f : D.Face) (hf : f ∈ F_ear) : (f.val ∩ BoundarySites D).card = 3 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    have hv := rawOOOEars_face_val D (Finset.mem_filter.mp hk).2.1
    have hsub : (boundaryEdgeFace D k).val ⊆ BoundarySites D := by
      rw [hv]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    rw [Finset.inter_eq_left.mpr hsub, (boundaryEdgeFace D k).card]
  have hcard_ord_bnd (f : D.Face) (hf : f ∈ F_ord) : (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hf
    rw [hord_is_SOO k hk]
    exact Finset.card_pair (D.boundary.neighbor_labels_ne (by omega) k)
  have hcard_back_bnd (f : D.Face) (hf : f ∈ F_back) : (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hf
    exact hClean.2 k hk
  have hdisj_oe : Disjoint F_ord F_ear := Finset.disjoint_left.mpr fun f h1 h2 => by
    have := hcard_ord_bnd f h1; have := hcard_ear_bnd f h2; omega
  have hdisj_eb : Disjoint F_ear F_back := Finset.disjoint_left.mpr fun f h1 h2 => by
    have := hcard_ear_bnd f h1; have := hcard_back_bnd f h2; omega
  have hdisj_ob : Disjoint F_ord F_back := Finset.disjoint_left.mpr fun f h1 h2 => by
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨k₂, hk₂⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hpair : ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
        {D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} := by
      rw [← hord_is_SOO k₁ hk₁, ← hback_is_SOO k₂ hk₂, heq]
    have hmem : D.boundary.owner k₁ ∈
        ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have hk1 : k₁ = boundaryPrev D k₂ := D.owner_injective h
      have hmem2 : D.boundary.owner (D.boundary.next k₁) ∈
          ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      rw [hk1, boundaryNext_prev] at hmem2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · exact D.boundary.neighbor_labels_ne (by omega) (boundaryPrev D k₂) (by rw [boundaryNext_prev]; exact h2.symm)
      · exact D.boundary.neighbor_labels_ne (by omega) k₂ h2
    · have hk1 : k₁ = D.boundary.next k₂ := D.owner_injective h
      have hmem2 : D.boundary.owner (D.boundary.next k₁) ∈
          ({D.boundary.owner (boundaryPrev D k₂), D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · have hshift3 : boundaryShift D (boundaryPrev D k₂) 3 = boundaryShift D (boundaryPrev D k₂) 0 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, ← boundaryShift_add]
          have hs2 : boundaryShift D (boundaryPrev D k₂) 2 = D.boundary.next k₂ := by
            rw [boundaryShift_two, boundaryNext_prev]
          rw [hs2, ← hk1, boundaryShift_one, D.owner_injective h2, boundaryShift_zero]
        exact (by decide : 3 ≠ 0) ((boundaryShift_eq_iff D (boundaryPrev D k₂) (by omega) (by omega)).mp hshift3)
      · exact D.boundary.neighbor_labels_ne (by omega) k₁ (by rw [h2, ← hk1])
  let E : Finset D.Face := F_ord ∪ F_ear ∪ F_back
  have hE_disj_inner : Disjoint E (innerFaces D) := Finset.disjoint_left.mpr fun f hE hIn => by
    have hle1 : (f.val ∩ BoundarySites D).card ≤ 1 := (Finset.mem_filter.mp hIn).2
    simp only [E, Finset.mem_union] at hE
    rcases hE with (h | h) | h
    · have := hcard_ord_bnd f h; omega
    · have := hcard_ear_bnd f h; omega
    · have := hcard_back_bnd f h; omega
  have hE_card : E.card = (D.B - 2 * e) + 2 * e := by
    have hdisj_u : Disjoint (F_ord ∪ F_ear) F_back := Finset.disjoint_union_left.mpr ⟨hdisj_ob, hdisj_eb⟩
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_oe,
      Finset.card_image_of_injOn hord_inj, Finset.card_image_of_injOn hear_inj,
      Finset.card_image_of_injOn hback_inj, Finset.card_attach, hord_card]
    dsimp [e, singleEarCount]; omega
  -- Split `∑ k: Fin D.B` into `ordEdges` + `singleEarIndices D` (each owning `{prev k, k}`).
  have hpart_edges : (Finset.univ : Finset (Fin D.B)) = ordEdges ∪ oooBoundaryEdges D := by
    ext k; simp only [ordEdges, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    tauto
  have hdisj_edges : Disjoint ordEdges (oooBoundaryEdges D) := disjoint_sdiff_self_left
  have hpair_ne (k : Fin D.B) : boundaryPrev D k ≠ k := by
    intro h; exact D.boundary.neighbor_labels_ne (by omega) (boundaryPrev D k)
      (by rw [boundaryNext_prev, h])
  have hsum_gap : (∑ k ∈ ordEdges, scaledPolarGap D k) +
      (∑ k ∈ singleEarIndices D, (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) = 2 * Real.pi := by
    rw [← hB4.2.2.2, hpart_edges, Finset.sum_union hdisj_edges, hClean.1,
      Finset.sum_biUnion hdisj_owned]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [howned_eq k hk, Finset.sum_pair (hpair_ne k)]
  have hsum_sec : (∑ k ∈ ordEdges, scaledSectorArea D k) +
      (∑ k ∈ singleEarIndices D, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k)) =
      ∑ k : Fin D.B, scaledSectorArea D k := by
    conv_rhs => rw [hpart_edges, Finset.sum_union hdisj_edges, hClean.1, Finset.sum_biUnion hdisj_owned]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [howned_eq k hk, Finset.sum_pair (hpair_ne k)]
  have hsum_E : (∑ f ∈ E, scaledFaceArea D f) =
      (∑ k ∈ ordEdges, scaledFaceArea D (boundaryEdgeFace D k)) +
      (∑ k ∈ singleEarIndices D, scaledFaceArea D (boundaryEdgeFace D k)) +
      (∑ k ∈ (singleEarIndices D).attach, scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)) := by
    have hdisj_u : Disjoint (F_ord ∪ F_ear) F_back := Finset.disjoint_union_left.mpr ⟨hdisj_ob, hdisj_eb⟩
    rw [Finset.sum_union hdisj_u, Finset.sum_union hdisj_oe,
      Finset.sum_image (fun x hx y hy h => hord_inj hx hy h),
      Finset.sum_image (fun x hx y hy h => hear_inj hx hy h),
      Finset.sum_image (fun x hx y hy h => hback_inj hx hy h)]
  have hord_sum : (∑ k ∈ ordEdges, (L * scaledPolarGap D k - B_ord)) ≤
      (∑ k ∈ ordEdges, ((scaledSectorArea D k - scaledFaceArea D (boundaryEdgeFace D k)) / upperRadius ^ 2 + A0)) :=
    Finset.sum_le_sum fun k _ => ordinary_edge_taxed_lower D hU k hzr hd0 hb0 hb_var hL_lo
  have hear_sum : (∑ k ∈ (singleEarIndices D).attach,
        (L * (scaledPolarGap D (boundaryPrev D k.val) + scaledPolarGap D k.val) - B_ear)) ≤
      (∑ k ∈ (singleEarIndices D).attach,
        ((scaledSectorArea D (boundaryPrev D k.val) + scaledSectorArea D k.val -
          scaledFaceArea D (boundaryEdgeFace D k.val) -
          scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)) / upperRadius ^ 2 + 2 * A0)) := by
    refine Finset.sum_le_sum fun ⟨k, hk⟩ _ => ?_
    rcases hEarP with he0 | ⟨hzc, hd1, hbc⟩
    · exfalso; have hemp : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he0
      rw [hemp] at hk; cases hk
    · exact single_ear_taxed_lower D hU (Finset.mem_filter.mp hk).2.1 hzc hd1 hbc
  have hsum_att_gap : (∑ k ∈ (singleEarIndices D).attach,
        (L * (scaledPolarGap D (boundaryPrev D k.val) + scaledPolarGap D k.val) - B_ear)) =
      L * (∑ k ∈ singleEarIndices D, (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) -
        (e : ℝ) * B_ear := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_attach,
      Finset.sum_attach (singleEarIndices D) (fun k => scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)]
    rfl
  have hsum_att_rhs : (∑ k ∈ (singleEarIndices D).attach,
        ((scaledSectorArea D (boundaryPrev D k.val) + scaledSectorArea D k.val -
          scaledFaceArea D (boundaryEdgeFace D k.val) -
          scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)) / upperRadius ^ 2 + 2 * A0)) =
      ((∑ k ∈ singleEarIndices D, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k)) -
        ∑ k ∈ singleEarIndices D, scaledFaceArea D (boundaryEdgeFace D k) -
        ∑ k ∈ (singleEarIndices D).attach,
          scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)) / upperRadius ^ 2 +
        (e : ℝ) * (2 * A0) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_attach,
      Finset.sum_attach (singleEarIndices D) (fun k => scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k),
      Finset.sum_attach (singleEarIndices D) (fun k => scaledFaceArea D (boundaryEdgeFace D k))]
    rfl
  apply innerAreaDeficit_le_of_excised_lower D hU E hE_disj_inner
  rw [hE_card, ← hsum_sec, hsum_E]
  rw [hsum_att_gap, hsum_att_rhs] at hear_sum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    hord_card, ← Finset.mul_sum, ← Finset.sum_div] at hord_sum
  have hadd := add_le_add hord_sum hear_sum
  have hLHS : L * (∑ k ∈ ordEdges, scaledPolarGap D k) - ((D.B - 2 * e : ℕ) : ℝ) * B_ord +
      (L * (∑ k ∈ singleEarIndices D, (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) -
        (e : ℝ) * B_ear) =
      L * (2 * Real.pi) - ((D.B - 2 * e : ℕ) : ℝ) * B_ord - (e : ℝ) * B_ear := by
    have hmul : L * (∑ k ∈ ordEdges, scaledPolarGap D k) +
        L * (∑ k ∈ singleEarIndices D, (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k)) =
        L * (2 * Real.pi) := by rw [← mul_add, hsum_gap]
    linarith
  have hRHS : ((∑ k ∈ ordEdges, scaledSectorArea D k) - ∑ k ∈ ordEdges, scaledFaceArea D (boundaryEdgeFace D k)) /
        upperRadius ^ 2 + ((D.B - 2 * e : ℕ) : ℝ) * A0 +
      (((∑ k ∈ singleEarIndices D, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k)) -
          ∑ k ∈ singleEarIndices D, scaledFaceArea D (boundaryEdgeFace D k) -
          ∑ k ∈ (singleEarIndices D).attach,
            scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1)) / upperRadius ^ 2 +
        (e : ℝ) * (2 * A0)) =
      ((∑ k ∈ ordEdges, scaledSectorArea D k) +
        (∑ k ∈ singleEarIndices D, (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k)) -
        ((∑ k ∈ ordEdges, scaledFaceArea D (boundaryEdgeFace D k)) +
          (∑ k ∈ singleEarIndices D, scaledFaceArea D (boundaryEdgeFace D k)) +
          ∑ k ∈ (singleEarIndices D).attach,
            scaledFaceArea D (rawEarBackFace D (Finset.mem_filter.mp k.property).2.1))) / upperRadius ^ 2 +
        (((D.B - 2 * e) + 2 * e : ℕ) : ℝ) * A0 := by
    push_cast; ring
  dsimp only [e, singleEarCount] at hLHS hRHS hadd ⊢
  linarith

end

/-! #### Computable Pure-Kernel Single-Tangent Outer-Deficit Table (All `12` Rows, `< 0.3s`) -/

/-- Exact rational parameters for all `12` pure single-tangent `(B, e)` rows:
`(B, e, zrN, zrD, zcN, zcD, d0N, d0D, d1N, d1D, duN, duD)`. -/
def outerDeficitSingleTangentRows :
    List (Nat × Nat × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) :=
  [(16, 0, 250, 100, 0, 1, 393, 1000, 0, 1, 98, 25),
   (16, 1, 275, 100, 385, 100, 415, 1000, 565, 1000, 23, 10),
   (17, 0, 214, 100, 0, 1, 369, 1000, 0, 1, 92, 25),
   (17, 1, 233, 100, 370, 100, 382, 1000, 565, 1000, 277, 100),
   (17, 2, 260, 100, 385, 100, 402, 1000, 557, 1000, 73, 50),
   (18, 0, 214, 100, 0, 1, 349, 1000, 0, 1, 281, 100),
   (18, 1, 214, 100, 365, 100, 358, 1000, 494, 1000, 47, 20),
   (18, 2, 233, 100, 370, 100, 371, 1000, 530, 1000, 3, 2),
   (18, 3, 255, 100, 370, 100, 386, 1000, 565, 1000, 3, 5),
   (19, 0, 214, 100, 0, 1, 331, 1000, 0, 1, 185, 100),
   (19, 1, 214, 100, 365, 100, 338, 1000, 417, 1000, 5, 4),
   (19, 2, 220, 100, 365, 100, 347, 1000, 469, 1000, 7, 10)]

/-- Outward `FixedIv` enclosure of `(taxedOrdFn b d, taxedOrdDeriv b d)` at a single point. -/
def evalTaxedOrdPointIv (bIv dIv : FixedIv) : Option (FixedIv × FixedIv) :=
  match ownerFnIv q30Iv dIv with
  | none => none
  | some (fIv, lpIv, _, _) =>
    let sd := FixedIv.sin dIv
    let cd := FixedIv.cos dIv
    let w := FixedIv.sub sd (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one cd)))
    let wp := FixedIv.sub cd (FixedIv.scaleInt 4 (FixedIv.mul bIv sd))
    let f2 := FixedIv.sq fIv
    let val := FixedIv.divPosInt (FixedIv.mul f2 w) 2
    let der := FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lpIv w) wp)) 2
    some (val, der)

/-- Outward `FixedIv` enclosure of `(taxedEarFn bc d, taxedEarDeriv bc d)` at a single point
strictly below or strictly above `2 α_0`. -/
def evalTaxedEarPointIv (bcIv dIv : FixedIv) : Option (FixedIv × FixedIv) :=
  let sd := FixedIv.sin dIv
  let cd := FixedIv.cos dIv
  let w := FixedIv.sub sd (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sub FixedIv.one cd)))
  let wp := FixedIv.sub cd (FixedIv.scaleInt 4 (FixedIv.mul bcIv sd))
  let twoA := FixedIv.scaleInt 2 alpha30Iv
  if dIv.hi < twoA.lo then
    let m2 := FixedIv.sq m30Iv
    some (FixedIv.divPosInt (FixedIv.mul m2 w) 2, FixedIv.divPosInt (FixedIv.mul m2 wp) 2)
  else if twoA.hi < dIv.lo then
    let twoT := FixedIv.sub dIv twoA
    match ownerFnIv q30Iv twoT with
    | none => none
    | some (fIv, lpIv, _, _) =>
      let f2 := FixedIv.sq fIv
      some (FixedIv.divPosInt (FixedIv.mul f2 w) 2,
            FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lpIv w) wp)) 2)
  else none

/-- Pure-kernel single-tangent verifier for one `(B, e)` outer-deficit row. -/
def checkOuterDeficitRow (B e : Nat) (zrN zrD zcN zcD d0N d0D d1N d1D duN duD : Int) : Bool :=
  if B < 2 * e || zrD ≤ 0 || d0D ≤ 0 || duD ≤ 0 then false
  else
    let zrIv := FixedIv.ofFrac zrN zrD
    let d0Iv := FixedIv.ofFrac d0N d0D
    let dCutIv := FixedIv.ofFrac 37 200
    let twoA := FixedIv.scaleInt 2 alpha30Iv
    if d0Iv.lo ≤ dCutIv.hi || twoA.lo ≤ d0Iv.hi then false
    else
      match capValDerIv zrIv, evalCapIv (FixedIv.ofFrac 148 100) with
      | some (vrIv, bIv), some capLowIv =>
        if bIv.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bIv.hi then false
        else
          let aIv := FixedIv.sub vrIv (FixedIv.mul bIv zrIv)
          let taxRIv := FixedIv.sub a0Iv aIv
          let lowTaxIv := FixedIv.sub a0Iv capLowIv
          match evalTaxedOrdPointIv bIv d0Iv with
          | none => false
          | some (g0Iv, lIv) =>
            let mSin := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
            if (FixedIv.mul lIv dCutIv).lo < mSin.hi then false
            else
              let bHi := FixedIv.sub (FixedIv.sub (FixedIv.mul lIv d0Iv) g0Iv) taxRIv
              let bLo := FixedIv.sub (FixedIv.sub (FixedIv.mul lIv dCutIv) mSin) lowTaxIv
              let bOrdHi := max bHi.hi bLo.hi
              let bOrdIv : FixedIv := ⟨min bHi.lo bLo.lo, bOrdHi⟩
              let nOrd : Int := ((B - 2 * e : Nat) : Int)
              let baseLower := FixedIv.sub (FixedIv.mul lIv FixedIv.twoPi) (FixedIv.scaleInt nOrd bOrdIv)
              let totalLowerOpt : Option FixedIv :=
                if e == 0 then some baseLower
                else if zcD ≤ 0 || d1D ≤ 0 then none
                else
                  let zcIv := FixedIv.ofFrac zcN zcD
                  let d1Iv := FixedIv.ofFrac d1N d1D
                  if d1Iv.lo ≤ 0 || beta30Iv.lo ≤ d1Iv.hi then none
                  else
                    match capValDerIv zcIv with
                    | none => none
                    | some (vcIv, bcIv) =>
                      if (FixedIv.ofFrac (-1) 5).lo < bcIv.hi then none
                      else
                        let acIv := FixedIv.sub vcIv (FixedIv.mul bcIv zcIv)
                        let taxCIv := FixedIv.sub (FixedIv.scaleInt 2 a0Iv) acIv
                        match evalTaxedEarPointIv bcIv d1Iv with
                        | none => none
                        | some (geIv, l1Iv) =>
                          let diffL := FixedIv.sub lIv l1Iv
                          let pen := FixedIv.clampNonneg (FixedIv.mul diffL beta30Iv)
                          let bEar := FixedIv.add
                            (FixedIv.sub (FixedIv.sub (FixedIv.mul l1Iv d1Iv) geIv) taxCIv) pen
                          some (FixedIv.sub baseLower (FixedIv.scaleInt (e : Int) bEar))
              match totalLowerOpt with
              | none => false
              | some totLow =>
                let f30 : Int := (58 - (B : Int))
                let defIv := FixedIv.sub (FixedIv.scaleInt f30 a0Iv) totLow
                defIv.hi < (FixedIv.ofFrac duN duD).lo
      | _, _ => false

def checkAllOuterDeficitRows12 : Bool :=
  outerDeficitSingleTangentRows.all fun (B, e, zrN, zrD, zcN, zcD, d0N, d0D, d1N, d1D, duN, duD) =>
    checkOuterDeficitRow B e zrN zrD zcN zcD d0N d0D d1N d1D duN duD

theorem checkAllOuterDeficitRows12_ok : checkAllOuterDeficitRows12 = true := by
  decide +kernel

noncomputable section

theorem evalTaxedOrdPointIv_sound {bIv dIv vIv d'Iv : FixedIv} {b d : ℝ}
    (he : evalTaxedOrdPointIv bIv dIv = some (vIv, d'Iv))
    (hb : bIv.Contains b) (hd : dIv.Contains d) :
    vIv.Contains (taxedOrdFn b d) ∧ d'Iv.Contains (taxedOrdDeriv b d) := by
  unfold evalTaxedOrdPointIv at he
  cases hown : ownerFnIv q30Iv dIv with
  | none => rw [hown] at he; cases he
  | some tup =>
    rcases tup with ⟨fIv, lpIv, _, _⟩
    rw [hown] at he; dsimp only at he
    injection he with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    obtain ⟨hf, hlp, _, _, _⟩ := ownerFnIv_sound hown hd
    have hsd := FixedIv.sin_contains hd; have hcd := FixedIv.cos_contains hd
    have h4w := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hb (FixedIv.sub_contains FixedIv.one_contains hcd))
    have h4wp := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hb hsd)
    have hw : (FixedIv.sub (FixedIv.sin dIv) (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one (FixedIv.cos dIv))))).Contains
        (Real.sin d - 4 * b * (1 - Real.cos d)) := by
      have h := FixedIv.sub_contains hsd h4w; convert h using 1; norm_num; ring
    have hwp : (FixedIv.sub (FixedIv.cos dIv) (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sin dIv)))).Contains
        (Real.cos d - 4 * b * Real.sin d) := by
      have h := FixedIv.sub_contains hcd h4wp; convert h using 1; norm_num; ring
    have hf2 := FixedIv.sq_contains hf
    have hv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2 hw)
    have hd' := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hf2 (FixedIv.add_contains (FixedIv.mul_contains hlp hw) hwp))
    refine ⟨?_, ?_⟩
    · unfold taxedOrdFn; convert hv using 1; norm_num; ring
    · unfold taxedOrdDeriv; convert hd' using 1; norm_num; ring

theorem evalTaxedEarPointIv_sound {bcIv dIv vIv d'Iv : FixedIv} {bc d : ℝ}
    (he : evalTaxedEarPointIv bcIv dIv = some (vIv, d'Iv))
    (hbc : bcIv.Contains bc) (hd : dIv.Contains d) :
    vIv.Contains (taxedEarFn bc d) ∧ d'Iv.Contains (taxedEarDeriv bc d) := by
  unfold evalTaxedEarPointIv at he; dsimp only at he
  have hsd := FixedIv.sin_contains hd; have hcd := FixedIv.cos_contains hd
  have h4w := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbc (FixedIv.sub_contains FixedIv.one_contains hcd))
  have h4wp := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbc hsd)
  have hw : (FixedIv.sub (FixedIv.sin dIv) (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sub FixedIv.one (FixedIv.cos dIv))))).Contains
      (Real.sin d - 4 * bc * (1 - Real.cos d)) := by
    have h := FixedIv.sub_contains hsd h4w; convert h using 1; norm_num; ring
  have hwp : (FixedIv.sub (FixedIv.cos dIv) (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sin dIv)))).Contains
      (Real.cos d - 4 * bc * Real.sin d) := by
    have h := FixedIv.sub_contains hcd h4wp; convert h using 1; norm_num; ring
  have h2a : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  by_cases hlt : dIv.hi < (FixedIv.scaleInt 2 alpha30Iv).lo
  · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    have hd_lt : d < 2 * Real.arcsin upperRadius := by
      have hdiv : (dIv.hi : ℝ) / (S : ℝ) < ((FixedIv.scaleInt 2 alpha30Iv).lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      linarith [hd.2, h2a.1]
    have hrho0 : radialRho upperRadius 0 = M0 := by
      rw [radialRho_eq_Q upperRadius_pos, Real.cos_zero, Real.sin_zero]; unfold M0 Q0; norm_num
    have hm2 := FixedIv.sq_contains m30Iv_contains
    have hv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hm2 hw)
    have hd' := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hm2 hwp)
    refine ⟨?_, ?_⟩
    · unfold taxedEarFn; rw [max_eq_left (by linarith), hrho0]; convert hv using 1; norm_num; ring
    · unfold taxedEarDeriv; simp only [hd_lt.le, ↓reduceIte, zero_mul, zero_add]
      rw [max_eq_left (by linarith), hrho0]; convert hd' using 1; norm_num; ring
  · simp only [hlt, ↓reduceIte] at he
    by_cases hgt : (FixedIv.scaleInt 2 alpha30Iv).hi < dIv.lo
    · simp only [hgt, ↓reduceIte] at he
      have hd_gt : 2 * Real.arcsin upperRadius < d := by
        have hdiv : ((FixedIv.scaleInt 2 alpha30Iv).hi : ℝ) / (S : ℝ) < (dIv.lo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hgt) S_pos_real
        linarith [hd.1, h2a.2]
      cases hown : ownerFnIv q30Iv (FixedIv.sub dIv (FixedIv.scaleInt 2 alpha30Iv)) with
      | none => rw [hown] at he; cases he
      | some tup =>
        rcases tup with ⟨fIv, lpIv, _, _⟩
        rw [hown] at he; dsimp only at he
        injection he with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hsubC := FixedIv.sub_contains hd h2a
        obtain ⟨hf, hlp, _, _, _⟩ := ownerFnIv_sound hown hsubC
        have hdiv2 : (d - 2 * Real.arcsin upperRadius) / 2 = d / 2 - Real.arcsin upperRadius := by ring
        rw [hdiv2] at hf hlp
        have hf2 := FixedIv.sq_contains hf
        have hv := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2 hw)
        have hd' := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains hf2 (FixedIv.add_contains (FixedIv.mul_contains hlp hw) hwp))
        have hmax : max (0 : ℝ) (d / 2 - Real.arcsin upperRadius) = d / 2 - Real.arcsin upperRadius :=
          max_eq_right (by linarith)
        refine ⟨?_, ?_⟩
        · unfold taxedEarFn; rw [hmax]; convert hv using 1; norm_num; ring
        · unfold taxedEarDeriv; simp only [not_le.mpr hd_gt, ↓reduceIte, hmax]
          convert hd' using 1; norm_num; ring
    · simp only [hgt, ↓reduceIte] at he; cases he

private theorem clampNonneg_contains_max {a : FixedIv} {x : ℝ} (ha : a.Contains x) :
    (FixedIv.clampNonneg a).Contains (max 0 x) := by
  unfold FixedIv.clampNonneg
  constructor
  · dsimp only
    by_cases h0 : 0 ≤ a.lo
    · rw [max_eq_right h0]; exact ha.1.trans (le_max_right 0 x)
    · rw [max_eq_left (le_of_not_ge h0)]; simp only [Int.cast_zero, zero_div]; exact le_max_left 0 x
  · dsimp only
    by_cases h0 : 0 ≤ a.hi
    · rw [max_eq_right h0]
      exact max_le (div_nonneg (by exact_mod_cast h0) S_pos_real.le) ha.2
    · rw [max_eq_left (le_of_not_ge h0)]; simp only [Int.cast_zero, zero_div]
      have hx : x ≤ 0 := ha.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_not_ge h0)) S_pos_real.le)
      exact max_le le_rfl hx

/-- **Master Soundness Theorem for Any Single-Tangent Outer-Deficit Row Directly on `D`**:
for ANY cover `D` (`m ∈ {29, 30}`) with `CleanSingleEarLayout D` passing
`checkOuterDeficitRow B e ... = true`, proves:
- when `D.m = 30`: `innerAreaDeficit D ≤ (duN / duD) * D.rho²`,
- when `D.m = 29`: `innerAreaDeficit D ≤ (duN / duD - 2 * A0) * D.rho²`. -/
theorem innerAreaDeficit_le_of_checkOuterDeficitRow (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : CleanSingleEarLayout D)
    {B e : Nat} {zrN zrD zcN zcD d0N d0D d1N d1D duN duD : Int}
    (hchk : checkOuterDeficitRow B e zrN zrD zcN zcD d0N d0D d1N d1D duN duD = true)
    (hB : D.B = B) (he : singleEarCount D = e) :
    innerAreaDeficit D ≤
      (((duN : ℝ) / (duD : ℝ)) - (if D.m = 29 then 2 * A0 else 0)) * D.rho ^ 2 := by
  unfold checkOuterDeficitRow at hchk; dsimp only at hchk
  by_cases hbad0 : (B < 2 * e || zrD ≤ 0 || d0D ≤ 0 || duD ≤ 0) = true
  · simp [hbad0] at hchk
  simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hchk
  have hposD : 0 < zrD ∧ 0 < d0D ∧ 0 < duD ∧ 2 * e ≤ B := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad0
    exact ⟨hbad0.1.1.2, hbad0.1.2, hbad0.2, hbad0.1.1.1⟩
  set zrIv := FixedIv.ofFrac zrN zrD
  set d0Iv := FixedIv.ofFrac d0N d0D
  set dCutIv := FixedIv.ofFrac 37 200
  set twoA := FixedIv.scaleInt 2 alpha30Iv
  by_cases hbad1 : (d0Iv.lo ≤ dCutIv.hi || twoA.lo ≤ d0Iv.hi) = true
  · simp [hbad1] at hchk
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hchk
  have hd0C : d0Iv.Contains ((d0N : ℝ) / (d0D : ℝ)) := FixedIv.ofFrac_contains hposD.2.1.ne'
  have hzrC : zrIv.Contains ((zrN : ℝ) / (zrD : ℝ)) := FixedIv.ofFrac_contains hposD.1.ne'
  have hdCutC : dCutIv.Contains ((37 : ℝ) / 200) := by
    simpa using FixedIv.ofFrac_contains (num := 37) (den := 200) (by decide)
  have h2aC : twoA.Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have hd0_mem : (d0N : ℝ) / (d0D : ℝ) ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
    have h1 : (dCutIv.hi : ℝ) / (S : ℝ) < (d0Iv.lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hbad1.1) S_pos_real
    have h2 : (d0Iv.hi : ℝ) / (S : ℝ) < (twoA.lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hbad1.2) S_pos_real
    exact ⟨lt_of_le_of_lt hdCutC.2 (h1.trans_le hd0C.1), lt_of_le_of_lt hd0C.2 (h2.trans_le h2aC.1)⟩
  cases hcapR : capValDerIv zrIv with
  | none => rw [hcapR] at hchk; simp at hchk
  | some vr_b =>
    rcases vr_b with ⟨vrIv, bIv⟩
    cases hcapL : evalCapIv (FixedIv.ofFrac 148 100) with
    | none => rw [hcapR, hcapL] at hchk; simp at hchk
    | some capLowIv =>
      rw [hcapR, hcapL] at hchk; dsimp only at hchk
      by_cases hbad2 : (bIv.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bIv.hi) = true
      · simp [hbad2] at hchk
      simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨hvrC, hbC, hzr0, hzr4⟩ := capValDerIv_sound hcapR hzrC
      have hcapLowC := evalCapIv_sound hcapL (by simpa using FixedIv.ofFrac_contains (num := 148) (den := 100) (by decide))
      have hb_bounds : 0 ≤ capDeriv ((zrN : ℝ) / (zrD : ℝ)) ∧ capDeriv ((zrN : ℝ) / (zrD : ℝ)) ≤ 155 / 1000 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad2
        have h1 : (0 : ℝ) ≤ (bIv.lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hbad2.1) S_pos_real.le
        have h2 : (bIv.hi : ℝ) / (S : ℝ) ≤ ((FixedIv.ofFrac 155 1000).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbad2.2) S_pos_real.le
        have h155 := (FixedIv.ofFrac_contains (num := 155) (den := 1000) (by decide)).1
        norm_num at h155
        exact ⟨h1.trans hbC.1, by linarith [hbC.2]⟩
      cases hordP : evalTaxedOrdPointIv bIv d0Iv with
      | none => simp [hordP] at hchk
      | some gl =>
        rcases gl with ⟨g0Iv, lIv⟩
        simp only [hordP] at hchk
        obtain ⟨hg0C, hlC⟩ := evalTaxedOrdPointIv_sound hordP hbC hd0C
        set mSin := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
        have hmSinC : mSin.Contains ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)) := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains hdCutC))
          convert h using 1; norm_num; ring
        by_cases hbad3 : (FixedIv.mul lIv dCutIv).lo < mSin.hi
        · simp [hbad3] at hchk
        simp only [hbad3, ↓reduceIte] at hchk
        have hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤
            taxedOrdDeriv (capDeriv ((zrN : ℝ) / (zrD : ℝ))) ((d0N : ℝ) / (d0D : ℝ)) * (37 / 200) := by
          have hle : (mSin.hi : ℝ) / (S : ℝ) ≤ ((FixedIv.mul lIv dCutIv).lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hbad3)) S_pos_real.le
          have hlCut := FixedIv.mul_contains hlC hdCutC
          linarith [hmSinC.2, hlCut.1]
        -- Build interval containment for `B_ord` and `B_ear`, then apply `innerAreaDeficit_le_of_clean_single_tangent`.
        set aIv := FixedIv.sub vrIv (FixedIv.mul bIv zrIv)
        set taxRIv := FixedIv.sub a0Iv aIv
        set lowTaxIv := FixedIv.sub a0Iv capLowIv
        set bHi := FixedIv.sub (FixedIv.sub (FixedIv.mul lIv d0Iv) g0Iv) taxRIv
        set bLo := FixedIv.sub (FixedIv.sub (FixedIv.mul lIv dCutIv) mSin) lowTaxIv
        set bOrdIv : FixedIv := ⟨min bHi.lo bLo.lo, max bHi.hi bLo.hi⟩
        set bVal := capDeriv ((zrN : ℝ) / (zrD : ℝ))
        set aVal := capFn ((zrN : ℝ) / (zrD : ℝ)) - bVal * ((zrN : ℝ) / (zrD : ℝ))
        set lVal := taxedOrdDeriv bVal ((d0N : ℝ) / (d0D : ℝ))
        set bOrdVal := max (lVal * ((d0N : ℝ) / (d0D : ℝ)) - taxedOrdFn bVal ((d0N : ℝ) / (d0D : ℝ)) - (A0 - aVal))
          (lVal * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
        have hbOrdC : bOrdIv.Contains bOrdVal := by
          have h1C : bHi.Contains (lVal * ((d0N : ℝ) / (d0D : ℝ)) - taxedOrdFn bVal ((d0N : ℝ) / (d0D : ℝ)) - (A0 - aVal)) :=
            FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hlC hd0C) hg0C)
              (FixedIv.sub_contains a0Iv_contains (FixedIv.sub_contains hvrC (FixedIv.mul_contains hbC hzrC)))
          have h2C : bLo.Contains (lVal * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))) :=
            FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hlC hdCutC) hmSinC)
              (FixedIv.sub_contains a0Iv_contains hcapLowC)
          constructor
          · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left bHi.lo bLo.lo) S_pos_real.le)
              (h1C.1.trans (le_max_left _ _))
          · exact max_le
              (h1C.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left bHi.hi bLo.hi) S_pos_real.le))
              (h2C.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right bHi.hi bLo.hi) S_pos_real.le))
        have hbaseC : (FixedIv.sub (FixedIv.mul lIv FixedIv.twoPi)
            (FixedIv.scaleInt ((B - 2 * e : Nat) : Int) bOrdIv)).Contains
            (lVal * (2 * Real.pi) - ((B - 2 * e : Nat) : ℝ) * bOrdVal) :=
          FixedIv.sub_contains (FixedIv.mul_contains hlC FixedIv.twoPi_contains)
            (by simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains ((B - 2 * e : Nat) : Int) hbOrdC)
        have hfaces_eq : (D.faces.card : ℝ) = ((58 - (B : Int)) : ℝ) - (if D.m = 29 then 2 else 0) := by
          have heul := face_count_euler D
          rcases hT.2.2.1 with hm29 | hm30
          · simp only [hm29, ↓reduceIte]; have : D.faces.card + B + 2 = 58 := by omega
            have hc : (D.faces.card : ℝ) + (B : ℝ) + 2 = 58 := by exact_mod_cast this
            push_cast; linarith
          · simp only [show D.m ≠ 29 by omega, ↓reduceIte, sub_zero]
            have : D.faces.card + B = 58 := by omega
            have hc : (D.faces.card : ℝ) + (B : ℝ) = 58 := by exact_mod_cast this
            push_cast; linarith
        have hduC : (FixedIv.ofFrac duN duD).Contains ((duN : ℝ) / (duD : ℝ)) :=
          FixedIv.ofFrac_contains hposD.2.2.1.ne'
        have hf30C : (FixedIv.scaleInt (58 - (B : Int)) a0Iv).Contains (((58 - (B : Int)) : ℝ) * A0) := by
          simpa using FixedIv.scaleInt_contains (58 - (B : Int)) a0Iv_contains
        by_cases he0 : e = 0
        · simp only [he0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
          have hcore := innerAreaDeficit_le_of_clean_single_tangent D hT.1 hClean
            ⟨hzr0, hzr4⟩ hd0_mem hb_bounds.1 hb_bounds.2 hL_lo (zc := 1) (d1 := 1) (Or.inl (he.trans he0))
          rw [hB, he, he0] at hcore
          simp only [Nat.cast_zero, zero_mul, sub_zero] at hcore
          have hdefC := FixedIv.sub_contains hf30C (by simpa [he0] using hbaseC)
          simp only [mul_zero, Nat.sub_zero] at hchk
          have hdiv : ((FixedIv.sub (FixedIv.scaleInt (58 - (B : Int)) a0Iv)
              (FixedIv.sub (FixedIv.mul lIv FixedIv.twoPi)
                (FixedIv.scaleInt ((B : Int)) bOrdIv))).hi : ℝ) / (S : ℝ) <
              ((FixedIv.ofFrac duN duD).lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hchk) S_pos_real
          have hcoeff : (D.faces.card : ℝ) * A0 -
              (lVal * (2 * Real.pi) - ((B - 2 * 0 : Nat) : ℝ) * bOrdVal) ≤
              (duN : ℝ) / (duD : ℝ) - (if D.m = 29 then 2 * A0 else 0) := by
            simp only [mul_zero, Nat.sub_zero]
            rw [hfaces_eq]; split_ifs <;> linarith [hdefC.2, hduC.1]
          exact hcore.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))
        · have heb : (e == 0) = false := beq_false_of_ne he0
          simp only [heb, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hbadE0 : (zcD ≤ 0 || d1D ≤ 0) = true
          · simp [hbadE0] at hchk
          simp only [hbadE0, Bool.false_eq_true, ↓reduceIte] at hchk
          have hposE : 0 < zcD ∧ 0 < d1D := by
            have hnot : ¬ (zcD ≤ 0 ∨ d1D ≤ 0) := by simpa [Bool.or_eq_true] using hbadE0
            omega
          set zcIv := FixedIv.ofFrac zcN zcD
          set d1Iv := FixedIv.ofFrac d1N d1D
          by_cases hbadE1 : (d1Iv.lo ≤ 0 || beta30Iv.lo ≤ d1Iv.hi) = true
          · simp [hbadE1] at hchk
          simp only [hbadE1, Bool.false_eq_true, ↓reduceIte] at hchk
          have hzcC : zcIv.Contains ((zcN : ℝ) / (zcD : ℝ)) := FixedIv.ofFrac_contains hposE.1.ne'
          have hd1C : d1Iv.Contains ((d1N : ℝ) / (d1D : ℝ)) := FixedIv.ofFrac_contains hposE.2.ne'
          have hd1_mem : (d1N : ℝ) / (d1D : ℝ) ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)) := by
            have hnot : ¬ (d1Iv.lo ≤ 0 ∨ beta30Iv.lo ≤ d1Iv.hi) := by simpa [Bool.or_eq_true] using hbadE1
            have h1 : (0 : ℝ) < (d1Iv.lo : ℝ) / (S : ℝ) :=
              div_pos (by exact_mod_cast (lt_of_not_ge fun h => hnot (Or.inl h))) S_pos_real
            have h2 : (d1Iv.hi : ℝ) / (S : ℝ) < (beta30Iv.lo : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (by exact_mod_cast (lt_of_not_ge fun h => hnot (Or.inr h))) S_pos_real
            exact ⟨h1.trans_le hd1C.1, lt_of_le_of_lt hd1C.2 (h2.trans_le beta30Iv_contains.1)⟩
          cases hcapC : capValDerIv zcIv with
          | none => simp [hcapC] at hchk
          | some vc_bc =>
            rcases vc_bc with ⟨vcIv, bcIv⟩
            simp only [hcapC] at hchk
            by_cases hbadE2 : (FixedIv.ofFrac (-1) 5).lo < bcIv.hi
            · simp [hbadE2] at hchk
            simp only [hbadE2, ↓reduceIte] at hchk
            obtain ⟨hvcC, hbcC, hzc0, hzc4⟩ := capValDerIv_sound hcapC hzcC
            have hbc_le : capDeriv ((zcN : ℝ) / (zcD : ℝ)) ≤ -(1 / 5 : ℝ) := by
              have h1 : (bcIv.hi : ℝ) / (S : ℝ) ≤ ((FixedIv.ofFrac (-1) 5).lo : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp hbadE2)) S_pos_real.le
              have hm15 := (FixedIv.ofFrac_contains (num := -1) (den := 5) (by decide)).1
              norm_num at hm15; linarith [hbcC.2]
            cases hearP : evalTaxedEarPointIv bcIv d1Iv with
            | none => simp [hearP] at hchk
            | some gel =>
              rcases gel with ⟨geIv, l1Iv⟩
              simp only [hearP, decide_eq_true_eq] at hchk
              obtain ⟨hgeC, hl1C⟩ := evalTaxedEarPointIv_sound hearP hbcC hd1C
              set bcVal := capDeriv ((zcN : ℝ) / (zcD : ℝ))
              set acVal := capFn ((zcN : ℝ) / (zcD : ℝ)) - bcVal * ((zcN : ℝ) / (zcD : ℝ))
              set l1Val := taxedEarDeriv bcVal ((d1N : ℝ) / (d1D : ℝ))
              set bEarVal := l1Val * ((d1N : ℝ) / (d1D : ℝ)) - taxedEarFn bcVal ((d1N : ℝ) / (d1D : ℝ)) -
                (2 * A0 - acVal) + max 0 ((lVal - l1Val) * (2 * Real.arcsin (1 / M0)))
              have hbEarC : (FixedIv.add
                  (FixedIv.sub (FixedIv.sub (FixedIv.mul l1Iv d1Iv) geIv)
                    (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vcIv (FixedIv.mul bcIv zcIv))))
                  (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub lIv l1Iv) beta30Iv))).Contains bEarVal := by
                have h2A0 : (FixedIv.scaleInt 2 a0Iv).Contains (2 * A0) := by
                  simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 a0Iv_contains
                have hpen : (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub lIv l1Iv) beta30Iv)).Contains
                    (max 0 ((lVal - l1Val) * (2 * Real.arcsin (1 / M0)))) :=
                  clampNonneg_contains_max (FixedIv.mul_contains (FixedIv.sub_contains hlC hl1C) beta30Iv_contains)
                exact FixedIv.add_contains
                  (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hl1C hd1C) hgeC)
                    (FixedIv.sub_contains h2A0 (FixedIv.sub_contains hvcC (FixedIv.mul_contains hbcC hzcC))))
                  hpen
              have htotC := FixedIv.sub_contains hbaseC
                (by simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (e : Int) hbEarC)
              have hdefC := FixedIv.sub_contains hf30C htotC
              have hdiv : ((FixedIv.sub (FixedIv.scaleInt (58 - (B : Int)) a0Iv)
                  (FixedIv.sub (FixedIv.sub (FixedIv.mul lIv FixedIv.twoPi)
                    (FixedIv.scaleInt ((B - 2 * e : Nat) : Int) bOrdIv))
                    (FixedIv.scaleInt (e : Int) (FixedIv.add
                      (FixedIv.sub (FixedIv.sub (FixedIv.mul l1Iv d1Iv) geIv)
                        (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vcIv (FixedIv.mul bcIv zcIv))))
                      (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub lIv l1Iv) beta30Iv)))))).hi : ℝ) / (S : ℝ) <
                  ((FixedIv.ofFrac duN duD).lo : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (by exact_mod_cast hchk) S_pos_real
              have hcore := innerAreaDeficit_le_of_clean_single_tangent D hT.1 hClean
                ⟨hzr0, hzr4⟩ hd0_mem hb_bounds.1 hb_bounds.2 hL_lo
                (zc := (zcN : ℝ) / (zcD : ℝ)) (d1 := (d1N : ℝ) / (d1D : ℝ))
                (Or.inr ⟨⟨hzc0, hzc4⟩, hd1_mem, hbc_le⟩)
              rw [hB, he] at hcore
              have hcoeff : (D.faces.card : ℝ) * A0 -
                  (lVal * (2 * Real.pi) - ((B - 2 * e : Nat) : ℝ) * bOrdVal - (e : ℝ) * bEarVal) ≤
                  (duN : ℝ) / (duD : ℝ) - (if D.m = 29 then 2 * A0 else 0) := by
                rw [hfaces_eq]; split_ifs <;> linarith [hdefC.2, hduC.1]
              exact hcore.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

/-- **Master Soundness Theorem for All `12` Single-Tangent Outer-Deficit Rows Directly on `D`**. -/
theorem innerAreaDeficit_le_of_singleTangentRow (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : CleanSingleEarLayout D)
    {B e : Nat} {zrN zrD zcN zcD d0N d0D d1N d1D duN duD : Int}
    (hRow : (B, e, zrN, zrD, zcN, zcD, d0N, d0D, d1N, d1D, duN, duD) ∈ outerDeficitSingleTangentRows)
    (hB : D.B = B) (he : singleEarCount D = e) :
    innerAreaDeficit D ≤
      (((duN : ℝ) / (duD : ℝ)) - (if D.m = 29 then 2 * A0 else 0)) * D.rho ^ 2 :=
  innerAreaDeficit_le_of_checkOuterDeficitRow D hT hClean
    (List.all_eq_true.mp checkAllOuterDeficitRows12_ok _ hRow) hB he

/-- **Unconditional `e = 0` (`oooBoundaryEdges D = ∅`) Inner-Deficit Caps on `D`**
across ALL `B ∈ {16, 17, 18, 19}` with no extra hypotheses. -/
theorem unconditional_e0_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : oooBoundaryEdges D = ∅) :
    (D.m = 30 → D.B = 16 → innerAreaDeficit D ≤ (98 / 25 : ℝ) * D.rho ^ 2) ∧
    (D.m = 30 → D.B = 17 → innerAreaDeficit D ≤ (92 / 25 : ℝ) * D.rho ^ 2) ∧
    (D.m = 30 → D.B = 18 → innerAreaDeficit D ≤ (281 / 100 : ℝ) * D.rho ^ 2) ∧
    (D.m = 30 → D.B = 19 → innerAreaDeficit D ≤ (185 / 100 : ℝ) * D.rho ^ 2) ∧
    (D.m = 29 → D.B = 16 → innerAreaDeficit D ≤ ((98 / 25 : ℝ) - 2 * A0) * D.rho ^ 2) := by
  obtain ⟨hcl, he0⟩ := cleanSingleEarLayout_of_ooo_empty D hClean
  refine ⟨fun hm hB => ?_, fun hm hB => ?_, fun hm hB => ?_, fun hm hB => ?_, fun hm hB => ?_⟩
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 16) (e := 0) (zrN := 250) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 393) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 98) (duD := 25)
      (by decide) hB he0
    simpa [hm] using h
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 17) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 369) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 92) (duD := 25)
      (by decide) hB he0
    simpa [hm] using h
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 18) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 349) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 281) (duD := 100)
      (by decide) hB he0
    simpa [hm] using h
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 19) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 331) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 185) (duD := 100)
      (by decide) hB he0
    simpa [hm] using h
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 16) (e := 0) (zrN := 250) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 393) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 98) (duD := 25)
      (by decide) hB he0
    simpa [hm] using h

/-! ### Section 4: Unconditional `m = 29` (`TwentyNine`) `201..203` Corollaries on `D` (Deliverable 3) -/

/-- **Unconditional `m = 29` Corollary `202` (`B = 16, e = 0`) Directly on `D`**:
every `m = 29, B = 16` cover with `oooBoundaryEdges D = ∅` satisfies:
1. `innerAreaDeficit D ≤ (98 / 25 - 2 * A0) * D.rho² < (133 / 100) * D.rho²`,
2. every deep site has `siteDegree D z ≤ 8` (`starDeficit 9 > 1.37`), AND
3. `98 / 25 - 2 * A0` strictly beats ALL five quadrilateral thresholds
   (`delta45, delta44, delta44Plus, delta444, delta444Plus`). -/
theorem m29_b16_e0_cor202_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hB16 : D.B = 16)
    (hClean : oooBoundaryEdges D = ∅) :
    innerAreaDeficit D ≤ ((98 / 25 : ℝ) - 2 * A0) * D.rho ^ 2 ∧
    (∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    ((98 / 25 : ℝ) - 2 * A0 < delta45 ∧ (98 / 25 : ℝ) - 2 * A0 < delta44 ∧
      (98 / 25 : ℝ) - 2 * A0 < delta44Plus ∧ (98 / 25 : ℝ) - 2 * A0 < delta444 ∧
      (98 / 25 : ℝ) - 2 * A0 < delta444Plus) := by
  have hdef := (unconditional_e0_innerAreaDeficit_le D hT hClean).2.2.2.2 hm29 hB16
  have hquad := twentyNine_b16_e0_beats_quad_thresholds (D30 := 98 / 25) (by norm_num)
  have h9 : (137 / 100 : ℝ) < starDeficit 9 := by
    have hchk := checkStar9Gt137_ok
    unfold checkStar9Gt137Bool at hchk
    have hlt : (FixedIv.ofFrac 137 100).hi < starDeficitLo 9 := of_decide_eq_true hchk
    have h1 := (FixedIv.ofFrac_contains (num := 137) (den := 100) (by norm_num)).2
    have h2 := starDeficitLo_sound (k := 9) (by omega)
    have hdiv : ((FixedIv.ofFrac 137 100).hi : ℝ) / (S : ℝ) < (starDeficitLo 9 : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
    norm_num at h1; linarith
  refine ⟨hdef, fun z hz => ?_, hquad⟩
  by_contra hge
  have h9z : 9 ≤ siteDegree D z := by omega
  have hst := deep_star_deficit_le_innerAreaDeficit D hz (by decide) h9z
  have hDlt : (98 / 25 : ℝ) - 2 * A0 < 137 / 100 := by linarith [A0_bounds.1]
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- **Unconditional `m = 29, B ∈ {16, 18}, e_1 ≥ 1` Single-Ear Impossibility on `D`**:
since `D_30(16, 1) ≤ 23/10 < 2 A_0` and `D_30(18, 1) ≤ 47/20 < 2 A_0` (and `e ≥ 2`
is even smaller), EVERY `m = 29` cover with `B ∈ {16, 18}` and `CleanSingleEarLayout D`
has `singleEarCount D = 0` (`innerAreaDeficit D < 0`, contradiction!). -/
theorem m29_b16_b18_single_ear_impossible (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hClean : CleanSingleEarLayout D)
    (hCase : (D.B = 16 ∧ singleEarCount D = 1) ∨
      (D.B = 18 ∧ (singleEarCount D = 1 ∨ singleEarCount D = 2 ∨ singleEarCount D = 3))) : False := by
  have hnn := innerAreaDeficit_nonneg D
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  rcases hCase with ⟨hB, he⟩ | ⟨hB, he | he | he⟩
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 16) (e := 1) (zrN := 275) (zrD := 100) (zcN := 385) (zcD := 100)
      (d0N := 415) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 23) (duD := 10)
      (by decide) hB he
    simp only [hm29, ↓reduceIte] at h
    have hneg : ((23 : ℝ) / 10 - 2 * A0) < 0 := by linarith [A0_bounds.1]
    nlinarith
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
      (d0N := 358) (d0D := 1000) (d1N := 494) (d1D := 1000) (duN := 47) (duD := 20)
      (by decide) hB he
    simp only [hm29, ↓reduceIte] at h
    have hneg : ((47 : ℝ) / 20 - 2 * A0) < 0 := by linarith [A0_bounds.1]
    nlinarith
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 2) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 371) (d0D := 1000) (d1N := 530) (d1D := 1000) (duN := 3) (duD := 2)
      (by decide) hB he
    simp only [hm29, ↓reduceIte] at h
    have hneg : ((3 : ℝ) / 2 - 2 * A0) < 0 := by linarith [A0_bounds.1]
    nlinarith
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 3) (zrN := 255) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 386) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 3) (duD := 5)
      (by decide) hB he
    simp only [hm29, ↓reduceIte] at h
    have hneg : ((3 : ℝ) / 5 - 2 * A0) < 0 := by linarith [A0_bounds.1]
    nlinarith

/-- **Unconditional `m = 29` Corollary `201` (`B = 17, e_1 = 1`) Directly on `D`**:
from `innerAreaDeficit_le_of_singleTangentRow` for `(17, 1)` (`D_30 = 277/100`),
immediately certifies `innerAreaDeficit D ≤ (277/100 - 2 A_0) D.rho² < (1/5) D.rho²`,
forcing `siteDegree D z ≤ 6` for EVERY deep site `z` AND `e_1 = 2` impossible. -/
theorem m29_b17_e1_cor201_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hB17 : D.B = 17)
    (hClean : CleanSingleEarLayout D) :
    (singleEarCount D = 2 → False) ∧
    (singleEarCount D = 1 →
      innerAreaDeficit D ≤ ((277 / 100 : ℝ) - 2 * A0) * D.rho ^ 2 ∧
      (∀ z ∈ DeepSites D, siteDegree D z ≤ 6) ∧
      ((277 / 100 : ℝ) - 2 * A0 < 8 * A0 - 4 * C1) ∧
      ((277 / 100 : ℝ) - 2 * A0 < 10 * A0 - 4 * C1)) := by
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  refine ⟨fun he2 => ?_, fun he1 => ?_⟩
  · have h := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 17) (e := 2) (zrN := 260) (zrD := 100) (zcN := 385) (zcD := 100)
      (d0N := 402) (d0D := 1000) (d1N := 557) (d1D := 1000) (duN := 73) (duD := 50)
      (by decide) hB17 he2
    simp only [hm29, ↓reduceIte] at h
    have hneg : ((73 : ℝ) / 50 - 2 * A0) < 0 := by linarith [A0_bounds.1]
    have hnn := innerAreaDeficit_nonneg D
    nlinarith
  · have hdef := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 17) (e := 1) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 382) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 277) (duD := 100)
      (by decide) hB17 he1
    simp only [hm29, ↓reduceIte] at hdef
    have hD_lt7 : (277 / 100 : ℝ) - 2 * A0 < starDeficit 7 :=
      (by linarith [A0_bounds.1] : (277 / 100 : ℝ) - 2 * A0 < 1 / 5).trans starDeficit_seven_gt_fifth
    refine ⟨hdef, fun z hz => ?_, by linarith [A0_bounds.1, single_deg4_deficit_gt],
      by linarith [A0_bounds.1, lemma_2B_numeric_constant]⟩
    by_contra hge
    have h7z : 7 ≤ siteDegree D z := by omega
    have hst := deep_star_deficit_le_innerAreaDeficit D hz (by decide) h7z
    nlinarith

/-! #### Coupled `e = 1` Pure-Convexity 5-Endpoint Bound (`B = 16 < 5/4`, `B = 17 < 238/100 < 2 A_0`) -/

private theorem radialRho_monotoneOn_Icc :
    MonotoneOn (radialRho upperRadius) (Set.Icc (0 : ℝ) (Real.arcsin upperRadius)) := by
  have hQ_pos : 0 < Q0 := by unfold Q0; exact one_div_pos.mpr upperRadius_pos
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuousOn_radialRho_Icc
  · intro t ht; rw [interior_Icc] at ht
    obtain ⟨hrad, _, _, _⟩ := radialLogDeriv_bounds ht.1.le ht.2
    exact (hasDerivAt_radialRho upperRadius_pos.ne' hrad).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    obtain ⟨hrad, hbq_ge, _, _⟩ := radialLogDeriv_bounds ht.1.le ht.2
    rw [(hasDerivAt_radialRho upperRadius_pos.ne' hrad).deriv]
    have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
    have hbq_nn : 0 ≤ radialLogDeriv upperRadius t := le_trans (mul_nonneg hQ_pos.le hsin_nn) hbq_ge
    have hrho_nn : 0 ≤ radialRho upperRadius t := by
      rw [radialRho_eq_Q upperRadius_pos]
      have hcos_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2.le.trans (Real.arcsin_le_pi_div_two _)⟩
      have hle : Real.sqrt (1 - (1 / upperRadius) ^ 2 * Real.sin t ^ 2) ≤ 1 / upperRadius * Real.cos t := by
        rw [Real.sqrt_le_left (mul_nonneg (one_div_nonneg.mpr upperRadius_pos.le) hcos_nn)]
        have hu2 : upperRadius ^ 2 < 1 := by nlinarith [upperRadius_lt_one, upperRadius_pos]
        have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
        have hmul : (1 / upperRadius * Real.cos t) ^ 2 + (1 / upperRadius) ^ 2 * Real.sin t ^ 2 = (1 / upperRadius) ^ 2 := by
          linear_combination (1 / upperRadius) ^ 2 * hsc
        have h1lt : (1 : ℝ) < (1 / upperRadius) ^ 2 := by
          rw [one_div, inv_pow, one_lt_inv₀ (sq_pos_of_pos upperRadius_pos)]; exact hu2
        linarith
      linarith
    exact mul_nonneg hbq_nn hrho_nn

private theorem S0_sq_eq : S0 ^ 2 = Q0 ^ 2 - 1 := by
  unfold S0; exact Real.sq_sqrt (by nlinarith [Q0_gt_four])

private theorem hasDerivAt_rho_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.arcsin upperRadius) :
    HasDerivAt (fun y => radialRho upperRadius y ^ 2)
      (2 * radialRho upperRadius t ^ 2 * radialLogDeriv upperRadius t) t := by
  obtain ⟨hrad, _, _, _⟩ := radialLogDeriv_bounds ht0 ht1
  exact ((hasDerivAt_radialRho upperRadius_pos.ne' hrad).pow 2).congr_deriv (by ring)

/-- Exact 5-endpoint pure-convexity bound for the coupled `e = 1` ear + 2-neighbor
Lagrange functional `Lo * d + fp * t - (1/2) ρ(t)² (sin d - 4 bc (1 - cos d)) - tax_c`
over the feasible polygon `0 ≤ d ≤ min(β_0, 2 α_0 + 2 t)`, `0 ≤ t ≤ α_0`.
Uses ONLY `w_convexOn` and `rho_sq_convexOn` — no 2D BnB. -/
theorem coupled_e1_ear_bound {bc Lo fp tax_c dr1 dr2 tr1 tr2 tr4 d t : ℝ}
    (hbc : bc ≤ -(1 / 5 : ℝ)) (hfp : 0 ≤ fp)
    (hdr1 : dr1 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)))
    (hdr2 : dr2 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)))
    (htr1 : tr1 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (htr2 : tr2 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (htr4 : tr4 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (hd0 : 0 ≤ d) (hdB : d ≤ 2 * Real.arcsin (1 / M0))
    (ht0 : 0 ≤ t) (htA : t ≤ Real.arcsin upperRadius)
    (hdt : d ≤ 2 * Real.arcsin upperRadius + 2 * t)
    (hK1b_nn : 0 ≤ (1 / 2) * ((Real.sin dr1 - 4 * bc * (1 - Real.cos dr1)) +
      (Real.cos dr1 - 4 * bc * Real.sin dr1) * (2 * Real.arcsin upperRadius - dr1)))
    (hK2a_nn : 0 ≤ (1 / 2) * ((Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)) +
      (Real.cos dr2 - 4 * bc * Real.sin dr2) * (2 * Real.arcsin upperRadius - dr2)))
    (hK2br_nn : 0 ≤ (1 / 2) * ((Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)) +
      (Real.cos dr2 - 4 * bc * Real.sin dr2) * (2 * Real.arcsin (1 / M0) - dr2)))
    (hc12_nn : 0 ≤ Real.cos dr2 - 4 * bc * Real.sin dr2)
    (htj_lt : (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2 < Real.arcsin upperRadius)
    (htj_pos : 0 < (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2)
    (hq1_ge :
      let a0 := Real.arcsin upperRadius
      let b0 := 2 * Real.arcsin (1 / M0)
      let tj := (b0 - 2 * a0) / 2
      let w2 := Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)
      let c12 := Real.cos dr2 - 4 * bc * Real.sin dr2
      let c02 := w2 - c12 * dr2
      let A3 := c02 + c12 * (2 * a0)
      let B3 := 2 * c12
      let p13 := 2 * radialRho upperRadius tj ^ 2 * radialLogDeriv upperRadius tj
      let p03 := radialRho upperRadius tj ^ 2 - p13 * tj
      2 * ((1 / 2) * B3 * p13) * tj ≤ 2 * Lo + fp - (1 / 2) * (A3 * p13 + B3 * p03)) :
    let a0 := Real.arcsin upperRadius
    let b0 := 2 * Real.arcsin (1 / M0)
    let tj := (b0 - 2 * a0) / 2
    let w1 := Real.sin dr1 - 4 * bc * (1 - Real.cos dr1)
    let c11 := Real.cos dr1 - 4 * bc * Real.sin dr1
    let c01 := w1 - c11 * dr1
    let w2 := Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)
    let c12 := Real.cos dr2 - 4 * bc * Real.sin dr2
    let c02 := w2 - c12 * dr2
    let r2p (tr : ℝ) := 2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr
    let r20 (tr : ℝ) := radialRho upperRadius tr ^ 2 - r2p tr * tr
    let e1a := fp * a0 + max 0 (-(1 / 2) * c01) * S0 ^ 2 - tax_c
    let K1b := (1 / 2) * (c01 + c11 * (2 * a0))
    let e1b := Lo * (2 * a0) - K1b * r20 tr1 - tax_c + max 0 ((fp - K1b * r2p tr1) * a0)
    let K2a := (1 / 2) * (c02 + c12 * (2 * a0))
    let e2a := Lo * (2 * a0) - K2a * r20 tr2 - tax_c + max 0 ((fp - K2a * r2p tr2) * a0)
    let A3 := c02 + c12 * (2 * a0)
    let B3 := 2 * c12
    let q0 := Lo * (2 * a0) - (1 / 2) * A3 * r20 tj - tax_c
    let q1 := 2 * Lo + fp - (1 / 2) * (A3 * r2p tj + B3 * r20 tj)
    let q2 := (1 / 2) * B3 * r2p tj
    let e2bl := q0 + q1 * tj - q2 * tj ^ 2
    let K2br := (1 / 2) * (c02 + c12 * b0)
    let e2br := Lo * b0 - K2br * r20 tr4 - tax_c +
      max ((fp - K2br * r2p tr4) * tj) ((fp - K2br * r2p tr4) * a0)
    Lo * d + fp * t - (1 / 2) * radialRho upperRadius t ^ 2 *
        (Real.sin d - 4 * bc * (1 - Real.cos d)) - tax_c ≤
      max e1a (max e1b (max e2a (max e2bl e2br))) := by
  intro a0 b0 tj w1 c11 c01 w2 c12 c02 r2p r20 e1a K1b e1b K2a e2a A3 B3 q0 q1 q2 e2bl K2br e2br
  have hw_conv := w_convexOn hbc
  have hrho_le_S0 : radialRho upperRadius t ≤ S0 := by
    have hmon := radialRho_monotoneOn_Icc ⟨ht0, htA⟩ ⟨Real.arcsin_nonneg.mpr upperRadius_pos.le, le_rfl⟩ htA
    have hS0 : radialRho upperRadius a0 = S0 := by
      rw [radialRho_eq_Q upperRadius_pos]
      unfold a0 S0 Q0
      have hsin : Real.sin (Real.arcsin upperRadius) = upperRadius :=
        Real.sin_arcsin (by linarith [upperRadius_pos]) upperRadius_lt_one.le
      have hcos : Real.cos (Real.arcsin upperRadius) = Real.sqrt (1 - upperRadius ^ 2) :=
        Real.cos_arcsin upperRadius
      have hzero : 1 - (1 / upperRadius) ^ 2 * upperRadius ^ 2 = 0 := by
        field_simp [upperRadius_pos.ne']; ring
      rw [hsin, hcos, hzero, Real.sqrt_zero, sub_zero]
      have hu := upperRadius_pos
      rw [← Real.sqrt_sq (one_div_nonneg.mpr hu.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hu.ne']
      rw [Real.sq_sqrt (by positivity)]; field_simp [hu.ne']
    linarith
  have hrho_nn : 0 ≤ radialRho upperRadius t := by
    have hmon := radialRho_monotoneOn_Icc ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht0, htA⟩ ht0
    have h0 : radialRho upperRadius 0 = M0 := by
      rw [radialRho_eq_Q upperRadius_pos, Real.cos_zero, Real.sin_zero]; unfold M0 Q0; norm_num
    have hM0 : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    linarith
  have hrho2_le_S02 : radialRho upperRadius t ^ 2 ≤ S0 ^ 2 := pow_le_pow_left₀ hrho_nn hrho_le_S0 2
  have htan_r2 (tr : ℝ) (htr : tr ∈ Set.Ioo (0 : ℝ) a0) :
      r20 tr + r2p tr * t ≤ radialRho upperRadius t ^ 2 := by
    have h := convex_tangent_le rho_sq_convexOn htr (hasDerivAt_rho_sq htr.1.le htr.2) ⟨ht0, htA⟩
    dsimp only [r20, r2p]; linarith
  -- Affine endpoint helper: if `x ∈ [lo, hi]` and `f(lo) ≤ M, f(hi) ≤ M`, then `α + β x ≤ M`.
  have haff {lo hi x α β M : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi)
      (h1 : α + β * lo ≤ M) (h2 : α + β * hi ≤ M) : α + β * x ≤ M := by
    by_cases hβ : 0 ≤ β
    · linarith [mul_le_mul_of_nonneg_left hhi hβ]
    · linarith [mul_le_mul_of_nonpos_left hlo (le_of_not_ge hβ)]
  by_cases hd_le_2a : d ≤ 2 * a0
  · -- Piece 1: `d ∈ [0, 2 a0]`, `t ∈ [0, a0]`
    have hw_hd1 : HasDerivAt (fun x => Real.sin x - 4 * bc * (1 - Real.cos x))
        (Real.cos dr1 - 4 * bc * Real.sin dr1) dr1 :=
      ((Real.hasDerivAt_sin dr1).sub (((hasDerivAt_const dr1 (1 : ℝ)).sub
        (Real.hasDerivAt_cos dr1)).const_mul (4 * bc))).congr_deriv (by ring)
    have hw_tan := convex_tangent_le hw_conv hdr1 hw_hd1 ⟨hd0, hdB⟩
    have hw_lin : c01 + c11 * d ≤ Real.sin d - 4 * bc * (1 - Real.cos d) := by
      dsimp only [c01, c11, w1]; linarith
    have hstep1 : Lo * d + fp * t - (1 / 2) * radialRho upperRadius t ^ 2 *
          (Real.sin d - 4 * bc * (1 - Real.cos d)) - tax_c ≤
        (fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c01 - tax_c) +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c11) * d := by
      have hm := mul_le_mul_of_nonneg_left hw_lin (by positivity : 0 ≤ (1 / 2) * radialRho upperRadius t ^ 2)
      linarith
    apply hstep1.trans
    apply haff hd0 hd_le_2a
    · -- `d = 0`: `≤ e1a`
      have h1 : fp * t ≤ fp * a0 := mul_le_mul_of_nonneg_left htA hfp
      have h2 : -(1 / 2) * c01 * radialRho upperRadius t ^ 2 ≤ max 0 (-(1 / 2) * c01) * S0 ^ 2 := by
        by_cases hc : 0 ≤ -(1 / 2) * c01
        · rw [max_eq_right hc]; exact mul_le_mul_of_nonneg_left hrho2_le_S02 hc
        · rw [max_eq_left (le_of_not_ge hc), zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (sq_nonneg _)
      have hm := le_max_left e1a (max e1b (max e2a (max e2bl e2br)))
      dsimp only [e1a] at hm ⊢; linarith
    · -- `d = 2 a0`: `≤ e1b`
      have hr1 := htan_r2 tr1 htr1
      have hK1b_eq : K1b = (1 / 2) * ((Real.sin dr1 - 4 * bc * (1 - Real.cos dr1)) +
          (Real.cos dr1 - 4 * bc * Real.sin dr1) * (2 * Real.arcsin upperRadius - dr1)) := by
        dsimp only [K1b, c01, c11, w1, a0]; ring
      have hK1b_ge : K1b * (r20 tr1 + r2p tr1 * t) ≤ K1b * radialRho upperRadius t ^ 2 :=
        mul_le_mul_of_nonneg_left hr1 (hK1b_eq ▸ hK1b_nn)
      have hlin_t : (fp - K1b * r2p tr1) * t ≤ max 0 ((fp - K1b * r2p tr1) * a0) := by
        by_cases hs : 0 ≤ fp - K1b * r2p tr1
        · exact (mul_le_mul_of_nonneg_left htA hs).trans (le_max_right _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) ht0).trans (le_max_left _ _)
      have hm := (le_max_left e1b (max e2a (max e2bl e2br))).trans (le_max_right e1a _)
      have hident : fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c01 - tax_c +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c11) * (2 * a0) =
          Lo * (2 * a0) + fp * t - K1b * radialRho upperRadius t ^ 2 - tax_c := by
        dsimp only [K1b]; ring
      rw [hident]; dsimp only [e1b] at hm ⊢; linarith
  · -- Piece 2: `d ∈ [2 a0, min b0 (2 a0 + 2 t)]`
    push Not at hd_le_2a
    have hw_hd2 : HasDerivAt (fun x => Real.sin x - 4 * bc * (1 - Real.cos x))
        (Real.cos dr2 - 4 * bc * Real.sin dr2) dr2 :=
      ((Real.hasDerivAt_sin dr2).sub (((hasDerivAt_const dr2 (1 : ℝ)).sub
        (Real.hasDerivAt_cos dr2)).const_mul (4 * bc))).congr_deriv (by ring)
    have hw_tan := convex_tangent_le hw_conv hdr2 hw_hd2 ⟨hd0, hdB⟩
    have hw_lin : c02 + c12 * d ≤ Real.sin d - 4 * bc * (1 - Real.cos d) := by
      dsimp only [c02, c12, w2]; linarith
    have hstep1 : Lo * d + fp * t - (1 / 2) * radialRho upperRadius t ^ 2 *
          (Real.sin d - 4 * bc * (1 - Real.cos d)) - tax_c ≤
        (fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c02 - tax_c) +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c12) * d := by
      have hm := mul_le_mul_of_nonneg_left hw_lin (by positivity : 0 ≤ (1 / 2) * radialRho upperRadius t ^ 2)
      linarith
    apply hstep1.trans
    have hleft_2a : (fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c02 - tax_c) +
        (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c12) * (2 * a0) ≤
        max e1a (max e1b (max e2a (max e2bl e2br))) := by
      have hr2 := htan_r2 tr2 htr2
      have hK2a_eq : K2a = (1 / 2) * ((Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)) +
          (Real.cos dr2 - 4 * bc * Real.sin dr2) * (2 * Real.arcsin upperRadius - dr2)) := by
        dsimp only [K2a, c02, c12, w2, a0]; ring
      have hK2a_ge : K2a * (r20 tr2 + r2p tr2 * t) ≤ K2a * radialRho upperRadius t ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (hK2a_eq ▸ hK2a_nn)
      have hlin_t : (fp - K2a * r2p tr2) * t ≤ max 0 ((fp - K2a * r2p tr2) * a0) := by
        by_cases hs : 0 ≤ fp - K2a * r2p tr2
        · exact (mul_le_mul_of_nonneg_left htA hs).trans (le_max_right _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) ht0).trans (le_max_left _ _)
      have hm := (le_max_left e2a (max e2bl e2br)).trans ((le_max_right e1b _).trans (le_max_right e1a _))
      have hident : fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c02 - tax_c +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c12) * (2 * a0) =
          Lo * (2 * a0) + fp * t - K2a * radialRho upperRadius t ^ 2 - tax_c := by
        dsimp only [K2a]; ring
      rw [hident]; dsimp only [e2a] at hm ⊢; linarith
    by_cases ht_le_tj : t ≤ tj
    · -- Right endpoint `d = 2 a0 + 2 t` (`t ∈ [0, tj]`): `≤ e2bl`.
      apply haff hd_le_2a.le hdt hleft_2a
      have htj_mem : tj ∈ Set.Ioo (0 : ℝ) a0 := ⟨htj_pos, htj_lt⟩
      have hr3 := htan_r2 tj htj_mem
      have hA3B3_nn : 0 ≤ A3 + B3 * t := by
        have hA3_nn : 0 ≤ A3 := by
          have : A3 = 2 * K2a := by dsimp only [A3, K2a]; ring
          have hK2a_eq : K2a = (1 / 2) * ((Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)) +
              (Real.cos dr2 - 4 * bc * Real.sin dr2) * (2 * Real.arcsin upperRadius - dr2)) := by
            dsimp only [K2a, c02, c12, w2, a0]; ring
          linarith [hK2a_eq ▸ hK2a_nn]
        have hB3_nn : 0 ≤ B3 := by dsimp only [B3, c12]; linarith
        nlinarith
      have hmul3 := mul_le_mul_of_nonneg_left hr3 (by linarith : 0 ≤ (1 / 2) * (A3 + B3 * t))
      have hq2_nn : 0 ≤ q2 := by
        have hB3_nn : 0 ≤ B3 := by dsimp only [B3, c12]; linarith
        obtain ⟨_, hbq_ge, _, _⟩ := radialLogDeriv_bounds htj_pos.le htj_lt
        have hsin_nn : 0 ≤ Real.sin tj := Real.sin_nonneg_of_nonneg_of_le_pi htj_pos.le
          (htj_lt.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
        have hQ_pos : 0 < Q0 := by unfold Q0; exact one_div_pos.mpr upperRadius_pos
        have hbq_nn : 0 ≤ radialLogDeriv upperRadius tj := le_trans (mul_nonneg hQ_pos.le hsin_nn) hbq_ge
        dsimp only [q2, r2p]
        exact mul_nonneg (mul_nonneg (by norm_num) hB3_nn)
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hbq_nn)
      have hquad_inc : q0 + q1 * t - q2 * t ^ 2 ≤ e2bl := by
        have hdiff : e2bl - (q0 + q1 * t - q2 * t ^ 2) = (tj - t) * (q1 - q2 * (tj + t)) := by
          dsimp only [e2bl]; ring
        have hfac2 : 0 ≤ q1 - q2 * (tj + t) := by
          have hq1_ge' : 2 * q2 * tj ≤ q1 := hq1_ge
          have hmul_le : q2 * (tj + t) ≤ q2 * (tj + tj) :=
            mul_le_mul_of_nonneg_left (by linarith [ht_le_tj]) hq2_nn
          linarith
        have hprod : 0 ≤ (tj - t) * (q1 - q2 * (tj + t)) := mul_nonneg (by linarith) hfac2
        linarith
      have hident : fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c02 - tax_c +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c12) * (2 * a0 + 2 * t) =
          Lo * (2 * a0 + 2 * t) + fp * t - (1 / 2) * (A3 + B3 * t) * radialRho upperRadius t ^ 2 - tax_c := by
        dsimp only [A3, B3]; ring
      have hident2 : Lo * (2 * a0 + 2 * t) + fp * t - (1 / 2) * (A3 + B3 * t) * (r20 tj + r2p tj * t) - tax_c =
          q0 + q1 * t - q2 * t ^ 2 := by
        dsimp only [q0, q1, q2]; ring
      have hm := (le_max_left e2bl e2br).trans
        ((le_max_right e2a _).trans ((le_max_right e1b _).trans (le_max_right e1a _)))
      linarith [hmul3, hquad_inc, hident, hident2, hm]
    · -- Right endpoint `d = b0` (`t ∈ [tj, a0]`): `≤ e2br`.
      push Not at ht_le_tj
      apply haff hd_le_2a.le hdB hleft_2a
      have hr4 := htan_r2 tr4 htr4
      have hK2br_eq : K2br = (1 / 2) * ((Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)) +
          (Real.cos dr2 - 4 * bc * Real.sin dr2) * (2 * Real.arcsin (1 / M0) - dr2)) := by
        dsimp only [K2br, c02, c12, w2, b0]; ring
      have hK2br_ge : K2br * (r20 tr4 + r2p tr4 * t) ≤ K2br * radialRho upperRadius t ^ 2 :=
        mul_le_mul_of_nonneg_left hr4 (hK2br_eq ▸ hK2br_nn)
      have hlin_t : (fp - K2br * r2p tr4) * t ≤
          max ((fp - K2br * r2p tr4) * tj) ((fp - K2br * r2p tr4) * a0) := by
        by_cases hs : 0 ≤ fp - K2br * r2p tr4
        · exact (mul_le_mul_of_nonneg_left htA hs).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left ht_le_tj.le (le_of_not_ge hs)).trans (le_max_left _ _)
      have hident : fp * t - (1 / 2) * radialRho upperRadius t ^ 2 * c02 - tax_c +
          (Lo - (1 / 2) * radialRho upperRadius t ^ 2 * c12) * b0 =
          Lo * b0 + fp * t - K2br * radialRho upperRadius t ^ 2 - tax_c := by
        dsimp only [K2br]; ring
      have hm := (le_max_right e2bl e2br).trans
        ((le_max_right e2a _).trans ((le_max_right e1b _).trans (le_max_right e1a _)))
      rw [hident]; dsimp only [e2br] at hm ⊢; linarith

end

/-- Exact rational parameters for the two coupled `e = 1` rows (`B = 16 < 5/4`
and `B = 17 < 238/100 < 2 A_0`):
`(B, zroN, zrnN, zcN, d0oN, d0nN, dr1N, dr2N, tr1N, tr2N, tr4N, duN, duD)`
(with `z*` / `100`, `d0*` / `1000`, `dr*` / `100`, `tr*` / `10000`). -/
def coupledE1Rows :
    List (Nat × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int × Int) :=
  [(16, 297, 231, 392, 415, 391, 36, 52, 1687, 1686, 1456, 5, 4),
   (17, 240, 215, 375, 388, 360, 36, 54, 1169, 1170, 947, 238, 100)]

/-- Outward `FixedIv` enclosure of `(r20 tr, r2p tr)` where `r2p = 2 ρ(tr)² b_Q(tr)`
and `r20 = ρ(tr)² - r2p * tr`. -/
def evalRhoSqTanIv (trIv : FixedIv) : Option (FixedIv × FixedIv) :=
  match ownerFnIv q30Iv (FixedIv.scaleInt 2 trIv) with
  | none => none
  | some (fIv, lpIv, _, _) =>
    let r2 := FixedIv.sq fIv
    let r2p := FixedIv.scaleInt 2 (FixedIv.mul r2 lpIv)
    let r20 := FixedIv.sub r2 (FixedIv.mul r2p trIv)
    some (r20, r2p)

/-- Outward `FixedIv` enclosure of `(c0, c1)` for tangent to `w_bc(d)` at `dr`. -/
def evalWTanIv (bcIv drIv : FixedIv) : FixedIv × FixedIv :=
  let s := FixedIv.sin drIv
  let c := FixedIv.cos drIv
  let w := FixedIv.sub s (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sub FixedIv.one c)))
  let c1 := FixedIv.sub c (FixedIv.scaleInt 4 (FixedIv.mul bcIv s))
  let c0 := FixedIv.sub w (FixedIv.mul c1 drIv)
  (c0, c1)

/-- Pure-kernel 5-endpoint verifier for one coupled `e = 1` row. -/
def checkCoupledE1Row (B : Nat) (zroN zrnN zcN d0oN d0nN dr1N dr2N tr1N tr2N tr4N duN duD : Int) : Bool :=
  if B < 7 || duD ≤ 0 then false
  else
    let zroIv := FixedIv.ofFrac zroN 100
    let zrnIv := FixedIv.ofFrac zrnN 100
    let zcIv := FixedIv.ofFrac zcN 100
    let d0oIv := FixedIv.ofFrac d0oN 1000
    let d0nIv := FixedIv.ofFrac d0nN 1000
    let dr1Iv := FixedIv.ofFrac dr1N 100
    let dr2Iv := FixedIv.ofFrac dr2N 100
    let tr1Iv := FixedIv.ofFrac tr1N 10000
    let tr2Iv := FixedIv.ofFrac tr2N 10000
    let tr4Iv := FixedIv.ofFrac tr4N 10000
    let dCutIv := FixedIv.ofFrac 37 200
    let twoA := FixedIv.scaleInt 2 alpha30Iv
    let tjIv := FixedIv.divPosInt (FixedIv.sub beta30Iv twoA) 2
    if d0oIv.lo ≤ dCutIv.hi || twoA.lo ≤ d0oIv.hi ||
       d0nIv.lo ≤ dCutIv.hi || twoA.lo ≤ d0nIv.hi ||
       dr1Iv.lo ≤ 0 || beta30Iv.lo ≤ dr1Iv.hi ||
       dr2Iv.lo ≤ 0 || beta30Iv.lo ≤ dr2Iv.hi ||
       tr1Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr1Iv.hi ||
       tr2Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr2Iv.hi ||
       tr4Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr4Iv.hi ||
       tjIv.lo ≤ 0 || alpha30Iv.lo ≤ tjIv.hi then false
    else
      match capValDerIv zroIv, capValDerIv zrnIv, capValDerIv zcIv, evalCapIv (FixedIv.ofFrac 148 100) with
      | some (vro, bo), some (vrn, bn), some (vc, bc), some capLow =>
        if bo.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bo.hi ||
           bn.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bn.hi ||
           (FixedIv.ofFrac (-1) 5).lo < bc.hi then false
        else
          match evalTaxedOrdPointIv bo d0oIv, evalTaxedOrdPointIv bn d0nIv with
          | some (vo, loIv), some (vn, lnIv) =>
            let mSin := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
            let fpIv := FixedIv.scaleInt 2 (FixedIv.sub loIv lnIv)
            if (FixedIv.mul loIv dCutIv).lo < mSin.hi ||
               (FixedIv.mul lnIv dCutIv).lo < mSin.hi ||
               fpIv.lo < 0 then false
            else
              let taxO := FixedIv.sub a0Iv (FixedIv.sub vro (FixedIv.mul bo zroIv))
              let taxN := FixedIv.sub a0Iv (FixedIv.sub vrn (FixedIv.mul bn zrnIv))
              let taxC := FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))
              let lowTax := FixedIv.sub a0Iv capLow
              let bO1 := FixedIv.sub (FixedIv.sub (FixedIv.mul loIv d0oIv) vo) taxO
              let bO2 := FixedIv.sub (FixedIv.sub (FixedIv.mul loIv dCutIv) mSin) lowTax
              let bOIv : FixedIv := ⟨min bO1.lo bO2.lo, max bO1.hi bO2.hi⟩
              let bN1 := FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv d0nIv) vn) taxN
              let bN2 := FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv dCutIv) mSin) lowTax
              let bNIv : FixedIv := ⟨min bN1.lo bN2.lo, max bN1.hi bN2.hi⟩
              let (c01, c11) := evalWTanIv bc dr1Iv
              let (c02, c12) := evalWTanIv bc dr2Iv
              let k1b := FixedIv.divPosInt (FixedIv.add c01 (FixedIv.mul c11 twoA)) 2
              let k2a := FixedIv.divPosInt (FixedIv.add c02 (FixedIv.mul c12 twoA)) 2
              let k2br := FixedIv.divPosInt (FixedIv.add c02 (FixedIv.mul c12 beta30Iv)) 2
              if k1b.lo < 0 || k2a.lo < 0 || k2br.lo < 0 || c12.lo < 0 then false
              else
                match evalRhoSqTanIv tr1Iv, evalRhoSqTanIv tr2Iv, evalRhoSqTanIv tjIv, evalRhoSqTanIv tr4Iv with
                | some (p01, p11), some (p02, p12), some (p03, p13), some (p04, p14) =>
                  let s0Sq := FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one
                  let e1a := FixedIv.sub
                    (FixedIv.add (FixedIv.mul fpIv alpha30Iv)
                      (FixedIv.mul (FixedIv.clampNonneg (FixedIv.divPosInt (FixedIv.neg c01) 2)) s0Sq))
                    taxC
                  let e1b := FixedIv.add
                    (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA) (FixedIv.mul k1b p01)) taxC)
                    (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k1b p11)) alpha30Iv))
                  let e2a := FixedIv.add
                    (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA) (FixedIv.mul k2a p02)) taxC)
                    (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2a p12)) alpha30Iv))
                  let a3 := FixedIv.add c02 (FixedIv.mul c12 twoA)
                  let b3 := FixedIv.scaleInt 2 c12
                  let q0 := FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA)
                    (FixedIv.divPosInt (FixedIv.mul a3 p03) 2)) taxC
                  let q1 := FixedIv.sub (FixedIv.add (FixedIv.scaleInt 2 loIv) fpIv)
                    (FixedIv.divPosInt (FixedIv.add (FixedIv.mul a3 p13) (FixedIv.mul b3 p03)) 2)
                  let q2 := FixedIv.divPosInt (FixedIv.mul b3 p13) 2
                  if q1.lo < (FixedIv.scaleInt 2 (FixedIv.mul q2 tjIv)).hi then false
                  else
                    let e2bl := FixedIv.sub (FixedIv.add q0 (FixedIv.mul q1 tjIv))
                      (FixedIv.mul q2 (FixedIv.sq tjIv))
                    let t4a := FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) tjIv
                    let t4b := FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) alpha30Iv
                    let t4m : FixedIv := ⟨min t4a.lo t4b.lo, max t4a.hi t4b.hi⟩
                    let e2br := FixedIv.add
                      (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv beta30Iv) (FixedIv.mul k2br p04)) taxC)
                      t4m
                    let bEarHi := max e1a.hi (max e1b.hi (max e2a.hi (max e2bl.hi e2br.hi)))
                    let bEarLo := min e1a.lo (min e1b.lo (min e2a.lo (min e2bl.lo e2br.lo)))
                    let bEarIv : FixedIv := ⟨bEarLo, bEarHi⟩
                    let totLow := FixedIv.sub
                      (FixedIv.sub
                        (FixedIv.sub
                          (FixedIv.sub (FixedIv.mul loIv FixedIv.twoPi)
                            (FixedIv.scaleInt ((B - 4 : Nat) : Int) bOIv))
                          (FixedIv.scaleInt 2 bNIv))
                        (FixedIv.mul fpIv alpha30Iv))
                      bEarIv
                    let defIv := FixedIv.sub (FixedIv.scaleInt (58 - (B : Int)) a0Iv) totLow
                    defIv.hi < (FixedIv.ofFrac duN duD).lo
                | _, _, _, _ => false
          | _, _ => false
      | _, _, _, _ => false

def checkCoupledE1Both : Bool :=
  coupledE1Rows.all fun (B, zroN, zrnN, zcN, d0oN, d0nN, dr1N, dr2N, tr1N, tr2N, tr4N, duN, duD) =>
    checkCoupledE1Row B zroN zrnN zcN d0oN d0nN dr1N dr2N tr1N tr2N tr4N duN duD

theorem checkCoupledE1Both_ok : checkCoupledE1Both = true := by
  decide +kernel

noncomputable section

private theorem evalRhoSqTanIv_sound {trIv p0Iv p1Iv : FixedIv} {tr : ℝ}
    (he : evalRhoSqTanIv trIv = some (p0Iv, p1Iv)) (htr : trIv.Contains tr) :
    p0Iv.Contains (radialRho upperRadius tr ^ 2 -
      (2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr) * tr) ∧
    p1Iv.Contains (2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr) := by
  unfold evalRhoSqTanIv at he
  cases hown : ownerFnIv q30Iv (FixedIv.scaleInt 2 trIv) with
  | none => rw [hown] at he; cases he
  | some tup =>
    rcases tup with ⟨fIv, lpIv, _, _⟩
    rw [hown] at he; dsimp only at he
    injection he with hpair; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have h2tr : (FixedIv.scaleInt 2 trIv).Contains (2 * tr) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 htr
    obtain ⟨hf, hlp, _, _, _⟩ := ownerFnIv_sound hown h2tr
    rw [show 2 * tr / 2 = tr by ring] at hf hlp
    have hr2 := FixedIv.sq_contains hf
    have hp1 : (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq fIv) lpIv)).Contains
        (2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr) := by
      have h := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hr2 hlp)
      convert h using 1; norm_num; ring
    exact ⟨FixedIv.sub_contains hr2 (FixedIv.mul_contains hp1 htr), hp1⟩

private theorem evalWTanIv_sound {bcIv drIv : FixedIv} {bc dr : ℝ}
    (hbc : bcIv.Contains bc) (hdr : drIv.Contains dr) :
    (evalWTanIv bcIv drIv).1.Contains
      ((Real.sin dr - 4 * bc * (1 - Real.cos dr)) - (Real.cos dr - 4 * bc * Real.sin dr) * dr) ∧
    (evalWTanIv bcIv drIv).2.Contains (Real.cos dr - 4 * bc * Real.sin dr) := by
  unfold evalWTanIv; dsimp only
  have hs := FixedIv.sin_contains hdr; have hc := FixedIv.cos_contains hdr
  have h4w := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbc (FixedIv.sub_contains FixedIv.one_contains hc))
  have h4c := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbc hs)
  have hw : (FixedIv.sub (FixedIv.sin drIv)
      (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sub FixedIv.one (FixedIv.cos drIv))))).Contains
      (Real.sin dr - 4 * bc * (1 - Real.cos dr)) := by
    have h := FixedIv.sub_contains hs h4w; convert h using 1; norm_num; ring
  have hc1 : (FixedIv.sub (FixedIv.cos drIv)
      (FixedIv.scaleInt 4 (FixedIv.mul bcIv (FixedIv.sin drIv)))).Contains
      (Real.cos dr - 4 * bc * Real.sin dr) := by
    have h := FixedIv.sub_contains hc h4c; convert h using 1; norm_num; ring
  exact ⟨FixedIv.sub_contains hw (FixedIv.mul_contains hc1 hdr), hc1⟩

private theorem max_iv_contains {a b : FixedIv} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) :
    (⟨min a.lo b.lo, max a.hi b.hi⟩ : FixedIv).Contains (max x y) := by
  constructor
  · exact le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left a.lo b.lo)) S_pos_real.le)
      (ha.1.trans (le_max_left x y))
  · exact max_le
      (ha.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left a.hi b.hi)) S_pos_real.le))
      (hb.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right a.hi b.hi)) S_pos_real.le))

/-- Pure geometric coupled `e = 1` lower bound on `D` (separated from `FixedIv`
unpacking). -/
private theorem coupled_e1_geometric_lower (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (hClean : CleanSingleEarLayout D) (he1 : singleEarCount D = 1)
    {zro zrn zc d0o d0n dr1 dr2 tr1 tr2 tr4 : ℝ}
    (hzro : zro ∈ Set.Ioo (0 : ℝ) 4) (hzrn : zrn ∈ Set.Ioo (0 : ℝ) 4) (hzc : zc ∈ Set.Ioo (0 : ℝ) 4)
    (hd0o : d0o ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius))
    (hd0n : d0n ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius))
    (hdr1 : dr1 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)))
    (hdr2 : dr2 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)))
    (htr1 : tr1 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (htr2 : tr2 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (htr4 : tr4 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius))
    (hbo0 : 0 ≤ capDeriv zro) (hbo_hi : capDeriv zro ≤ 155 / 1000)
    (hbn0 : 0 ≤ capDeriv zrn) (hbn_hi : capDeriv zrn ≤ 155 / 1000)
    (hbc_le : capDeriv zc ≤ -(1 / 5 : ℝ))
    (hLo_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ taxedOrdDeriv (capDeriv zro) d0o * (37 / 200))
    (hLn_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ taxedOrdDeriv (capDeriv zrn) d0n * (37 / 200))
    (hfp_nn : 0 ≤ 2 * (taxedOrdDeriv (capDeriv zro) d0o - taxedOrdDeriv (capDeriv zrn) d0n))
    (hK1b_nn : 0 ≤ (1 / 2) * ((Real.sin dr1 - 4 * capDeriv zc * (1 - Real.cos dr1)) +
      (Real.cos dr1 - 4 * capDeriv zc * Real.sin dr1) * (2 * Real.arcsin upperRadius - dr1)))
    (hK2a_nn : 0 ≤ (1 / 2) * ((Real.sin dr2 - 4 * capDeriv zc * (1 - Real.cos dr2)) +
      (Real.cos dr2 - 4 * capDeriv zc * Real.sin dr2) * (2 * Real.arcsin upperRadius - dr2)))
    (hK2br_nn : 0 ≤ (1 / 2) * ((Real.sin dr2 - 4 * capDeriv zc * (1 - Real.cos dr2)) +
      (Real.cos dr2 - 4 * capDeriv zc * Real.sin dr2) * (2 * Real.arcsin (1 / M0) - dr2)))
    (hc12_nn : 0 ≤ Real.cos dr2 - 4 * capDeriv zc * Real.sin dr2)
    (htj_pos : 0 < (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2)
    (htj_lt : (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2 < Real.arcsin upperRadius)
    (hq1_ge :
      let a0 := Real.arcsin upperRadius
      let b0 := 2 * Real.arcsin (1 / M0)
      let tj := (b0 - 2 * a0) / 2
      let bc := capDeriv zc
      let w2 := Real.sin dr2 - 4 * bc * (1 - Real.cos dr2)
      let c12 := Real.cos dr2 - 4 * bc * Real.sin dr2
      let c02 := w2 - c12 * dr2
      let A3 := c02 + c12 * (2 * a0)
      let B3 := 2 * c12
      let p13 := 2 * radialRho upperRadius tj ^ 2 * radialLogDeriv upperRadius tj
      let p03 := radialRho upperRadius tj ^ 2 - p13 * tj
      let loV := taxedOrdDeriv (capDeriv zro) d0o
      let fpV := 2 * (loV - taxedOrdDeriv (capDeriv zrn) d0n)
      2 * ((1 / 2) * B3 * p13) * tj ≤ 2 * loV + fpV - (1 / 2) * (A3 * p13 + B3 * p03)) :
    let a0 := Real.arcsin upperRadius
    let b0 := 2 * Real.arcsin (1 / M0)
    let tj := (b0 - 2 * a0) / 2
    let boV := capDeriv zro; let bnV := capDeriv zrn; let bcV := capDeriv zc
    let aoV := capFn zro - boV * zro; let anV := capFn zrn - bnV * zrn; let acV := capFn zc - bcV * zc
    let loV := taxedOrdDeriv boV d0o; let lnV := taxedOrdDeriv bnV d0n; let fpV := 2 * (loV - lnV)
    let bOV := max (loV * d0o - taxedOrdFn boV d0o - (A0 - aoV))
      (loV * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
    let bNV := max (lnV * d0n - taxedOrdFn bnV d0n - (A0 - anV))
      (lnV * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
    let w1V := Real.sin dr1 - 4 * bcV * (1 - Real.cos dr1)
    let c11V := Real.cos dr1 - 4 * bcV * Real.sin dr1
    let c01V := w1V - c11V * dr1
    let w2V := Real.sin dr2 - 4 * bcV * (1 - Real.cos dr2)
    let c12V := Real.cos dr2 - 4 * bcV * Real.sin dr2
    let c02V := w2V - c12V * dr2
    let r2p (tr : ℝ) := 2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr
    let r20 (tr : ℝ) := radialRho upperRadius tr ^ 2 - r2p tr * tr
    let taxCV := 2 * A0 - acV
    let e1a := fpV * a0 + max 0 (-(1 / 2) * c01V) * S0 ^ 2 - taxCV
    let K1b := (1 / 2) * (c01V + c11V * (2 * a0))
    let e1b := loV * (2 * a0) - K1b * r20 tr1 - taxCV + max 0 ((fpV - K1b * r2p tr1) * a0)
    let K2a := (1 / 2) * (c02V + c12V * (2 * a0))
    let e2a := loV * (2 * a0) - K2a * r20 tr2 - taxCV + max 0 ((fpV - K2a * r2p tr2) * a0)
    let A3 := c02V + c12V * (2 * a0); let B3 := 2 * c12V
    let q0 := loV * (2 * a0) - (1 / 2) * A3 * r20 tj - taxCV
    let q1 := 2 * loV + fpV - (1 / 2) * (A3 * r2p tj + B3 * r20 tj)
    let q2 := (1 / 2) * B3 * r2p tj
    let e2bl := q0 + q1 * tj - q2 * tj ^ 2
    let K2br := (1 / 2) * (c02V + c12V * b0)
    let e2br := loV * b0 - K2br * r20 tr4 - taxCV +
      max ((fpV - K2br * r2p tr4) * tj) ((fpV - K2br * r2p tr4) * a0)
    let bEar := max e1a (max e1b (max e2a (max e2bl e2br)))
    let totLow := loV * (2 * Real.pi) - ((D.B - 4 : ℕ) : ℝ) * bOV - 2 * bNV - fpV * a0 - bEar
    innerAreaDeficit D ≤ ((D.faces.card : ℝ) * A0 - totLow) * D.rho ^ 2 := by
  intro a0 b0 tj boV bnV bcV aoV anV acV loV lnV fpV bOV bNV w1V c11V c01V w2V c12V c02V
    r2p r20 taxCV e1a K1b e1b K2a e2a A3 B3 q0 q1 q2 e2bl K2br e2br bEar totLow
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  have h7B : 7 ≤ D.B := h7
  have hB4 := lemma_B4_ccw_order D hU
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp he1
  have hk_mem : k ∈ singleEarIndices D := by rw [hk_eq]; simp
  have hk_raw : isRawOOOEars D k := (Finset.mem_filter.mp hk_mem).2.1
  have hk_nq : ¬ isQuadCap D k := (Finset.mem_filter.mp hk_mem).2.2
  have howned_k : earOwnedEdges D k = {boundaryPrev D k, k} := by
    unfold isQuadCap at hk_nq; push Not at hk_nq
    unfold earOwnedEdges; simp [hk_nq.1, hk_nq.2]
  have hooo_eq : oooBoundaryEdges D = {boundaryPrev D k, k} := by
    rw [hClean.1, hk_eq, Finset.singleton_biUnion, howned_k]
  let ordEdges : Finset (Fin D.B) := Finset.univ \ oooBoundaryEdges D
  let kL : Fin D.B := boundaryPrev D (boundaryPrev D k)
  let kR : Fin D.B := D.boundary.next k
  have hsh0 : boundaryShift D kL 0 = kL := boundaryShift_zero D kL
  have hsh1 : boundaryShift D kL 1 = boundaryPrev D k := by
    rw [boundaryShift_one]; exact boundaryNext_prev D (boundaryPrev D k)
  have hsh2 : boundaryShift D kL 2 = k := by
    rw [boundaryShift_two, boundaryNext_prev, boundaryNext_prev]
  have hsh3 : boundaryShift D kL 3 = kR := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ← boundaryShift_add, hsh2, boundaryShift_one]
  have hne_sh {r s : ℕ} (hr : r < 4) (hs : s < 4) (hrs : r ≠ s) :
      boundaryShift D kL r ≠ boundaryShift D kL s :=
    (boundaryShift_eq_iff D kL (by omega) (by omega)).not.mpr hrs
  have hkL_ne_prev : kL ≠ boundaryPrev D k := hsh0 ▸ hsh1 ▸ hne_sh (by decide) (by decide) (by decide)
  have hkL_ne_k : kL ≠ k := hsh0 ▸ hsh2 ▸ hne_sh (by decide) (by decide) (by decide)
  have hkL_ne_kR : kL ≠ kR := hsh0 ▸ hsh3 ▸ hne_sh (by decide) (by decide) (by decide)
  have hprev_ne_k : boundaryPrev D k ≠ k := hsh1 ▸ hsh2 ▸ hne_sh (by decide) (by decide) (by decide)
  have hprev_ne_kR : boundaryPrev D k ≠ kR := hsh1 ▸ hsh3 ▸ hne_sh (by decide) (by decide) (by decide)
  have hk_ne_kR : k ≠ kR := hsh2 ▸ hsh3 ▸ hne_sh (by decide) (by decide) (by decide)
  have hkL_ord : kL ∈ ordEdges := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [hooo_eq]; simp [hkL_ne_prev, hkL_ne_k]
  have hkR_ord : kR ∈ ordEdges := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [hooo_eq]; simp [hprev_ne_kR.symm, hk_ne_kR.symm]
  let farOrd : Finset (Fin D.B) := ordEdges \ {kL, kR}
  have hpair_sub : ({kL, kR} : Finset (Fin D.B)) ⊆ ordEdges := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hord_part : ordEdges = farOrd ∪ {kL, kR} := by
    ext x; simp only [farOrd, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hx; by_cases h : x ∈ ({kL, kR} : Finset (Fin D.B)); exact Or.inr h; exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | hx); exact hx; exact hpair_sub hx
  have hdisj_fn : Disjoint farOrd {kL, kR} := disjoint_sdiff_self_left
  have hooo_card : (oooBoundaryEdges D).card = 2 := by
    rw [hooo_eq, Finset.card_pair hprev_ne_k]
  have hord_card : ordEdges.card = D.B - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hooo_card]
  have hfar_card : farOrd.card = D.B - 4 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, hord_card, Finset.card_pair hkL_ne_kR]; omega
  let F_ord : Finset D.Face := ordEdges.image (boundaryEdgeFace D)
  let earFace : D.Face := boundaryEdgeFace D k
  let backFace : D.Face := rawEarBackFace D hk_raw
  have hord_is_SOO (j : Fin D.B) (hj : j ∈ ordEdges) :
      ((boundaryEdgeFace D j).val ∩ BoundarySites D) =
        {D.boundary.owner j, D.boundary.owner (D.boundary.next j)} := by
    have hnot : ¬ isOOOBoundaryEdge D j := by
      have h1 := (Finset.mem_sdiff.mp hj).2; simpa [oooBoundaryEdges] using h1
    ext x; rw [boundaryEdgeFace_val D j]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hxb⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot hxb).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, D.boundary.owner_boundary j⟩
      · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary (D.boundary.next j)⟩
  have hback_spec := (exists_raw_ear_backFace D hk_raw).choose_spec
  have hne02 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next k) :=
    D.owner_injective.ne hprev_ne_kR
  have hback_is_SOO : (backFace.val ∩ BoundarySites D) =
      {D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} := by
    have hsub : ({D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
        backFace.val ∩ BoundarySites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hback_spec.2.1, D.boundary.owner_boundary _⟩
      · exact Finset.mem_inter.mpr ⟨hback_spec.2.2, D.boundary.owner_boundary _⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hClean.2 k hk_mem, Finset.card_pair hne02])).symm
  have hord_inj : Set.InjOn (boundaryEdgeFace D) (ordEdges : Set (Fin D.B)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hpair : ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) =
        {D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} := by
      rw [← hord_is_SOO k₁ hk₁, ← hord_is_SOO k₂ hk₂, heq]
    have hmem : D.boundary.owner k₁ ∈ ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact D.owner_injective h
    · exfalso
      have hk1_eq : k₁ = D.boundary.next k₂ := D.owner_injective h
      have hmem2 : D.boundary.owner (D.boundary.next k₁) ∈
          ({D.boundary.owner k₂, D.boundary.owner (D.boundary.next k₂)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · have : boundaryShift D k₂ 2 = boundaryShift D k₂ 0 := by
          rw [boundaryShift_two, ← hk1_eq, boundaryShift_zero]; exact D.owner_injective h2
        exact (by decide : 2 ≠ 0) ((boundaryShift_eq_iff D k₂ (by omega) (by omega)).mp this)
      · exact D.boundary.neighbor_labels_ne (by omega) k₁ (by rw [h2, ← hk1_eq])
  have hear_card3 : (earFace.val ∩ BoundarySites D).card = 3 := by
    have hv := rawOOOEars_face_val D hk_raw
    have hsub : earFace.val ⊆ BoundarySites D := by
      dsimp [earFace]; rw [hv]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    rw [Finset.inter_eq_left.mpr hsub, earFace.card]
  have hord_card2 (f : D.Face) (hf : f ∈ F_ord) : (f.val ∩ BoundarySites D).card = 2 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
    rw [hord_is_SOO j hj]; exact Finset.card_pair (D.boundary.neighbor_labels_ne (by omega) j)
  have hear_not_ord : earFace ∉ F_ord := fun h => by have := hord_card2 earFace h; omega
  have hback_not_ord : backFace ∉ F_ord := fun h => by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
    have hpair : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) =
        {D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} := by
      rw [← hord_is_SOO j hj, ← hback_is_SOO, heq]
    have hmem : D.boundary.owner j ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · have hj_eq : j = boundaryPrev D k := D.owner_injective h1
      have hnot := (Finset.mem_sdiff.mp hj).2; rw [hooo_eq, hj_eq] at hnot; simp at hnot
    · have hj_eq : j = D.boundary.next k := D.owner_injective h1
      have hmem2 : D.boundary.owner (D.boundary.next j) ∈
          ({D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h2 | h2
      · have hsh3' : boundaryShift D (boundaryPrev D k) 3 = boundaryShift D (boundaryPrev D k) 0 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, ← boundaryShift_add, boundaryShift_two, boundaryNext_prev,
            ← hj_eq, boundaryShift_one, D.owner_injective h2, boundaryShift_zero]
        exact (by decide : 3 ≠ 0) ((boundaryShift_eq_iff D (boundaryPrev D k) (by omega) (by omega)).mp hsh3')
      · exact D.boundary.neighbor_labels_ne (by omega) j (by rw [h2, ← hj_eq])
  have hear_ne_back : earFace ≠ backFace := hback_spec.1.symm
  let E : Finset D.Face := insert earFace (insert backFace F_ord)
  have hE_disj : Disjoint E (innerFaces D) := Finset.disjoint_left.mpr fun f hE hIn => by
    have hle1 := (Finset.mem_filter.mp hIn).2
    simp only [E, Finset.mem_insert] at hE
    rcases hE with rfl | rfl | h
    · omega
    · have := hClean.2 k hk_mem; change (backFace.val ∩ BoundarySites D).card = 2 at this; omega
    · have := hord_card2 f h; omega
  have hE_card : E.card = D.B := by
    have h1 : earFace ∉ insert backFace F_ord := by simp [hear_ne_back, hear_not_ord]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hback_not_ord,
      Finset.card_image_of_injOn hord_inj, hord_card]; omega
  have hpart_all : (Finset.univ : Finset (Fin D.B)) = ordEdges ∪ oooBoundaryEdges D := by
    ext x; simp only [ordEdges, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    exact em' _
  have hsum_gap : (∑ j ∈ farOrd, scaledPolarGap D j) +
      (scaledPolarGap D kL + scaledPolarGap D kR) +
      (scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k) = 2 * Real.pi := by
    rw [← hB4.2.2.2, hpart_all, Finset.sum_union disjoint_sdiff_self_left, hord_part,
      Finset.sum_union hdisj_fn, Finset.sum_pair hkL_ne_kR, hooo_eq, Finset.sum_pair hprev_ne_k]
  have hsum_sec : (∑ j ∈ farOrd, scaledSectorArea D j) +
      (scaledSectorArea D kL + scaledSectorArea D kR) +
      (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k) =
      ∑ j : Fin D.B, scaledSectorArea D j := by
    conv_rhs => rw [hpart_all, Finset.sum_union disjoint_sdiff_self_left, hord_part,
      Finset.sum_union hdisj_fn, Finset.sum_pair hkL_ne_kR, hooo_eq, Finset.sum_pair hprev_ne_k]
  have hsum_E : (∑ f ∈ E, scaledFaceArea D f) =
      (∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) +
      (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR)) +
      (scaledFaceArea D earFace + scaledFaceArea D backFace) := by
    have h1 : earFace ∉ insert backFace F_ord := by simp [hear_ne_back, hear_not_ord]
    rw [Finset.sum_insert h1, Finset.sum_insert hback_not_ord,
      Finset.sum_image (fun x hx y hy h => hord_inj hx hy h), hord_part,
      Finset.sum_union hdisj_fn, Finset.sum_pair hkL_ne_kR]; ring
  have hfar_sum : loV * (∑ j ∈ farOrd, scaledPolarGap D j) - ((D.B - 4 : ℕ) : ℝ) * bOV ≤
      ((∑ j ∈ farOrd, scaledSectorArea D j) -
        ∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        ((D.B - 4 : ℕ) : ℝ) * A0 := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ farOrd) =>
      ordinary_edge_taxed_lower D hU j hzro hd0o hbo0 hbo_hi hLo_lo
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hfar_card, ← Finset.mul_sum, ← Finset.sum_div] at h
    exact h
  have hkL_lo := ordinary_edge_taxed_lower D hU kL hzrn hd0n hbn0 hbn_hi hLn_lo
  have hkR_lo := ordinary_edge_taxed_lower D hU kR hzrn hd0n hbn0 hbn_hi hLn_lo
  set tA := scaledFootprintHalfAngle D (D.boundary.owner (boundaryPrev D k))
  set tB := scaledFootprintHalfAngle D (D.boundary.owner (D.boundary.next k))
  set tAvg := (tA + tB) / 2
  have htA_m := scaledFootprintHalfAngle_mem D hU (boundaryPrev D k)
  have htB_m := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
  have htL_m := scaledFootprintHalfAngle_mem D hU kL
  have htR_m := scaledFootprintHalfAngle_mem D hU (D.boundary.next kR)
  rw [alphaMax_Q0_eq] at htA_m htB_m htL_m htR_m
  have hB3_L := (lemma_B3_scaled D hU kL).2
  have hB3_R := (lemma_B3_scaled D hU kR).2
  rw [show D.boundary.next kL = boundaryPrev D k from boundaryNext_prev D (boundaryPrev D k)] at hB3_L
  have hdLR_le : scaledPolarGap D kL + scaledPolarGap D kR ≤ 2 * a0 + 2 * tAvg := by
    have ha0 : a0 = Real.arcsin upperRadius := rfl
    have htAvg : tAvg = (tA + tB) / 2 := rfl
    linarith only [hB3_L, hB3_R, htL_m.2, htR_m.2, ha0, htAvg]
  have hchain2 := chain_polar_span_eq D hU (boundaryPrev D k) (r := 2) (by decide) (by decide)
  have hstep2 : ownerStep D 2 (boundaryPrev D k) = D.boundary.next k := by
    change D.boundary.next (D.boundary.next (boundaryPrev D k)) = D.boundary.next k; rw [boundaryNext_prev]
  have hspan2 : chainPolarSpan D 2 (boundaryPrev D k) =
      scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k := by
    unfold chainPolarSpan; rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ownerStep, Function.iterate_zero, id_eq,
      Function.iterate_one, boundaryNext_prev]
  set dE := scaledPolarGap D (boundaryPrev D k) + scaledPolarGap D k
  let p0 := scaledCenter D (D.boundary.owner (boundaryPrev D k))
  let p2 := scaledCenter D (D.boundary.owner (D.boundary.next k))
  have hcr2 : 0 < cross p0 p2 := by simpa only [hstep2] using hchain2.1
  have hang2 : angle p0 p2 = dE := by simpa only [hstep2, hspan2] using hchain2.2.2.1
  have hdE_pos : 0 < dE := by simpa only [hspan2] using hchain2.2.2.2.1
  have hdE_lt_pi : dE < Real.pi := by simpa only [hspan2] using hchain2.2.2.2.2.1
  have hdE_le_t : dE ≤ 2 * a0 + 2 * tAvg := by
    have h := hchain2.2.2.2.2.2; rw [hstep2, hspan2, alphaMax_Q0_eq] at h
    have ha0 : a0 = Real.arcsin upperRadius := rfl
    have htAvg : tAvg = (tA + tB) / 2 := rfl
    norm_num at h; linarith only [h, ha0, htAvg]
  set sA := scaledNormRadius D (D.boundary.owner (boundaryPrev D k))
  set sB := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
  have hsA_eq : sA = radialRho upperRadius tA := scaledNormRadius_eq_radialRho D hU (boundaryPrev D k)
  have hsB_eq : sB = radialRho upperRadius tB := scaledNormRadius_eq_radialRho D hU (D.boundary.next k)
  have hback_le := scaledFaceArea_div_U_sq_le_capFn D hU backFace hne02 hback_spec.2.1 hback_spec.2.2
  set zE := sqDist p0 p2 / upperRadius ^ 2
  have hsq_chord : zE = (sA - sB) ^ 2 + 2 * sA * sB * (1 - Real.cos dE) := by
    dsimp only [zE]; rw [sqDist_div_U_sq_eq_chordSq, hang2, chordSq_eq_cos]
    dsimp only [sA, sB, scaledNormRadius]; ring
  have hz0 : 0 ≤ zE := div_nonneg (by dsimp [sqDist]; positivity) (sq_nonneg _)
  have hz4 : zE ≤ 4 := by
    have hadj := adjacent_of_face D backFace hne02 hback_spec.2.1 hback_spec.2.2
    have hlt := scaled_voronoiAdjacent_sqDist_lt D hU hadj
    dsimp [zE]; rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]; linarith only [hlt]
  have hM0_leA : M0 ≤ sA := (lemma_B1_radial_band D hU (boundaryPrev D k)).1.le
  have hM0_leB : M0 ≤ sB := (lemma_B1_radial_band D hU (D.boundary.next k)).1.le
  have hM0_pos : 0 < M0 := by unfold M0; linarith only [Q0_gt_four]
  have hdE_le_b0 : dE ≤ b0 := by
    have h1mc : 1 - Real.cos dE = 2 * Real.sin (dE / 2) ^ 2 := by
      conv_lhs => rw [show dE = 2 * (dE / 2) by ring]
      rw [Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq (dE / 2)]
    have hsin_nn : 0 ≤ Real.sin (dE / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hdE_pos]) (by linarith only [hdE_lt_pi, Real.pi_pos])
    have hM2 : M0 ^ 2 ≤ sA * sB := by rw [_root_.sq]; exact mul_le_mul hM0_leA hM0_leB hM0_pos.le (by linarith only [hM0_pos, hM0_leA])
    have hsin2 : 4 * M0 ^ 2 * Real.sin (dE / 2) ^ 2 ≤ 4 := by
      rw [hsq_chord, h1mc] at hz4
      have h1 : 4 * M0 ^ 2 * Real.sin (dE / 2) ^ 2 ≤ 4 * (sA * sB) * Real.sin (dE / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM2]) (sq_nonneg _)
      have hring : 2 * sA * sB * (2 * Real.sin (dE / 2) ^ 2) = 4 * (sA * sB) * Real.sin (dE / 2) ^ 2 := by ring
      linarith only [hz4, h1, hring, sq_nonneg (sA - sB)]
    have hsin_le : Real.sin (dE / 2) ≤ 1 / M0 := by
      rw [le_div_iff₀ hM0_pos]
      have hsq : (Real.sin (dE / 2) * M0) ^ 2 ≤ 1 ^ 2 := by
        have : (Real.sin (dE / 2) * M0) ^ 2 = M0 ^ 2 * Real.sin (dE / 2) ^ 2 := by ring
        linarith only [hsin2, this]
      exact (abs_le.mp (abs_le_of_sq_le_sq hsq zero_le_one)).2
    have has := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin (by linarith only [hdE_pos, Real.pi_pos]) (by linarith only [hdE_lt_pi])] at has
    have hb0 : b0 = 2 * Real.arcsin (1 / M0) := rfl
    linarith only [has, hb0]
  have hcross_eq : cross p0 p2 / 2 / upperRadius ^ 2 = (1 / 2) * sA * sB * Real.sin dE := by
    have hcr := cross_eq_length_mul_sin_of_pos hcr2
    rw [hang2] at hcr; rw [hcr]; dsimp only [sA, sB, scaledNormRadius]
    field_simp [upperRadius_pos.ne']; ring
  have hrad_prod := radial_variance_product_ge htA_m htB_m
    (by have htAvg : tAvg = (tA + tB) / 2 := rfl; linarith only [htA_m.1, htB_m.1, htAvg])
    (by have htAvg : tAvg = (tA + tB) / 2 := rfl; linarith only [htAvg] : 2 * tAvg ≤ tA + tB)
  rw [← hsA_eq, ← hsB_eq, show 2 * tAvg / 2 = tAvg by ring] at hrad_prod
  have hrho2_le : radialRho upperRadius tAvg ^ 2 ≤ sA * sB := by linarith only [hrad_prod, sq_nonneg (sA - sB)]
  have hcap_tan : capFn zE ≤ acV + bcV * zE := by
    have h := capFn_le_tangent hzc.1 hzc.2 hz0 hz4
    have hac : acV = capFn zc - bcV * zc := rfl
    have hbc : bcV = capDeriv zc := rfl
    linarith only [h, hac, hbc]
  have hear_w : (1 / 2) * radialRho upperRadius tAvg ^ 2 *
      (Real.sin dE - 4 * bcV * (1 - Real.cos dE)) ≤ (1 / 2) * sA * sB * Real.sin dE - bcV * zE := by
    have hbc_neg : bcV ≤ -(1 / 5 : ℝ) := hbc_le
    have hw_nn : 0 ≤ Real.sin dE - 4 * bcV * (1 - Real.cos dE) := by
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hdE_pos.le hdE_lt_pi.le
      have h1mc : 0 ≤ 1 - Real.cos dE := by linarith only [Real.cos_le_one dE]
      have hmul : 0 ≤ (-4 * bcV) * (1 - Real.cos dE) := mul_nonneg (by linarith only [hbc_neg]) h1mc
      linarith only [hsn, hmul]
    have hm := mul_le_mul_of_nonneg_right hrho2_le (by linarith only [hw_nn] : 0 ≤ (1 / 2) * (Real.sin dE - 4 * bcV * (1 - Real.cos dE)))
    have hbc_sq : 0 ≤ (-bcV) * (sA - sB) ^ 2 := mul_nonneg (by linarith only [hbc_neg]) (sq_nonneg _)
    have hring : (sA * sB) * ((1 / 2) * (Real.sin dE - 4 * bcV * (1 - Real.cos dE))) + (-bcV) * (sA - sB) ^ 2 =
        (1 / 2) * sA * sB * Real.sin dE - bcV * ((sA - sB) ^ 2 + 2 * sA * sB * (1 - Real.cos dE)) := by ring
    have hringL : radialRho upperRadius tAvg ^ 2 * ((1 / 2) * (Real.sin dE - 4 * bcV * (1 - Real.cos dE))) =
        (1 / 2) * radialRho upperRadius tAvg ^ 2 * (Real.sin dE - 4 * bcV * (1 - Real.cos dE)) := by ring
    rw [hsq_chord]; linarith only [hm, hbc_sq, hring, hringL]
  have hear_5pt := coupled_e1_ear_bound (tax_c := taxCV) hbc_le hfp_nn hdr1 hdr2 htr1 htr2 htr4
    hdE_pos.le hdE_le_b0
    (by have htAvg : tAvg = (tA + tB) / 2 := rfl; linarith only [htA_m.1, htB_m.1, htAvg])
    (by have htAvg : tAvg = (tA + tB) / 2 := rfl; have ha0 : a0 = Real.arcsin upperRadius := rfl; linarith only [htA_m.2, htB_m.2, htAvg, ha0])
    hdE_le_t hK1b_nn hK2a_nn hK2br_nn hc12_nn htj_lt htj_pos hq1_ge
  have htel := raw_ear_sector_telescope D hU hk_raw
  have hear_geom : loV * dE + fpV * tAvg - bEar ≤
      (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
        scaledFaceArea D earFace - scaledFaceArea D backFace) / upperRadius ^ 2 + 2 * A0 := by
    have hsplit : (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
        scaledFaceArea D earFace - scaledFaceArea D backFace) / upperRadius ^ 2 =
        cross p0 p2 / 2 / upperRadius ^ 2 - scaledFaceArea D backFace / upperRadius ^ 2 := by
      dsimp only [earFace]; rw [htel, sub_div]
    rw [hsplit, hcross_eq]
    have htax_eq : taxCV = 2 * A0 - acV := rfl
    have h1 : loV * dE + fpV * tAvg - bEar ≤
        (1 / 2) * radialRho upperRadius tAvg ^ 2 * (Real.sin dE - 4 * bcV * (1 - Real.cos dE)) + (2 * A0 - acV) := by
      rw [← htax_eq]; linarith only [hear_5pt]
    linarith only [h1, hear_w, hback_le, hcap_tan]
  have hnbr_geom : loV * (scaledPolarGap D kL + scaledPolarGap D kR) - fpV * a0 - fpV * tAvg - 2 * bNV ≤
      (scaledSectorArea D kL + scaledSectorArea D kR -
        (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR))) / upperRadius ^ 2 + 2 * A0 := by
    have hfp_eq : fpV = 2 * (loV - lnV) := rfl
    have hmu : (loV - lnV) * (scaledPolarGap D kL + scaledPolarGap D kR) ≤ fpV * a0 + fpV * tAvg := by
      have h := mul_le_mul_of_nonneg_left hdLR_le (by linarith only [hfp_nn, hfp_eq] : 0 ≤ loV - lnV)
      linarith only [h, hfp_eq]
    have hsubL : (scaledSectorArea D kL - scaledFaceArea D (boundaryEdgeFace D kL)) / upperRadius ^ 2 +
        (scaledSectorArea D kR - scaledFaceArea D (boundaryEdgeFace D kR)) / upperRadius ^ 2 =
        (scaledSectorArea D kL + scaledSectorArea D kR -
          (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR))) / upperRadius ^ 2 := by ring
    have hL' : lnV * scaledPolarGap D kL - bNV ≤
        (scaledSectorArea D kL - scaledFaceArea D (boundaryEdgeFace D kL)) / upperRadius ^ 2 + A0 := hkL_lo
    have hR' : lnV * scaledPolarGap D kR - bNV ≤
        (scaledSectorArea D kR - scaledFaceArea D (boundaryEdgeFace D kR)) / upperRadius ^ 2 + A0 := hkR_lo
    have hring : loV * (scaledPolarGap D kL + scaledPolarGap D kR) =
        lnV * scaledPolarGap D kL + lnV * scaledPolarGap D kR +
          (loV - lnV) * (scaledPolarGap D kL + scaledPolarGap D kR) := by ring
    linarith only [hL', hR', hmu, hsubL, hring]
  apply innerAreaDeficit_le_of_excised_lower D hU E hE_disj
  rw [hE_card, ← hsum_sec, hsum_E]
  have hBcast : ((D.B - 4 : ℕ) : ℝ) + 4 = (D.B : ℝ) := by
    have : (D.B - 4) + 4 = D.B := by omega
    exact_mod_cast this
  have hdiv_sum : ((∑ j ∈ farOrd, scaledSectorArea D j) -
        ∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
      (scaledSectorArea D kL + scaledSectorArea D kR -
        (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR))) / upperRadius ^ 2 +
      (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
        scaledFaceArea D earFace - scaledFaceArea D backFace) / upperRadius ^ 2 =
      ((∑ j ∈ farOrd, scaledSectorArea D j) +
        (scaledSectorArea D kL + scaledSectorArea D kR) +
        (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k) -
        ((∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) +
          (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR)) +
          (scaledFaceArea D earFace + scaledFaceArea D backFace))) / upperRadius ^ 2 := by ring
  have hgap_mul : loV * (∑ j ∈ farOrd, scaledPolarGap D j) +
      loV * (scaledPolarGap D kL + scaledPolarGap D kR) + loV * dE = loV * (2 * Real.pi) := by
    dsimp only [dE]; rw [← mul_add, ← mul_add, hsum_gap]
  have htot_sum : totLow ≤
      ((∑ j ∈ farOrd, scaledSectorArea D j) +
        (scaledSectorArea D kL + scaledSectorArea D kR) +
        (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k) -
        ((∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) +
          (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR)) +
          (scaledFaceArea D earFace + scaledFaceArea D backFace))) / upperRadius ^ 2 +
        (D.B : ℝ) * A0 := by
    have hadd3 := add_le_add (add_le_add hfar_sum hnbr_geom) hear_geom
    have htot_eq : totLow = loV * (2 * Real.pi) - ((D.B - 4 : ℕ) : ℝ) * bOV - 2 * bNV - fpV * a0 - bEar := rfl
    have hL_eq : loV * (∑ j ∈ farOrd, scaledPolarGap D j) - ((D.B - 4 : ℕ) : ℝ) * bOV +
        (loV * (scaledPolarGap D kL + scaledPolarGap D kR) - fpV * a0 - fpV * tAvg - 2 * bNV) +
        (loV * dE + fpV * tAvg - bEar) = totLow := by
      linarith only [hgap_mul, htot_eq]
    have hR_eq : ((∑ j ∈ farOrd, scaledSectorArea D j) -
          ∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        ((D.B - 4 : ℕ) : ℝ) * A0 +
        ((scaledSectorArea D kL + scaledSectorArea D kR -
          (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR))) / upperRadius ^ 2 + 2 * A0) +
        ((scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k -
          scaledFaceArea D earFace - scaledFaceArea D backFace) / upperRadius ^ 2 + 2 * A0) =
        ((∑ j ∈ farOrd, scaledSectorArea D j) +
          (scaledSectorArea D kL + scaledSectorArea D kR) +
          (scaledSectorArea D (boundaryPrev D k) + scaledSectorArea D k) -
          ((∑ j ∈ farOrd, scaledFaceArea D (boundaryEdgeFace D j)) +
            (scaledFaceArea D (boundaryEdgeFace D kL) + scaledFaceArea D (boundaryEdgeFace D kR)) +
            (scaledFaceArea D earFace + scaledFaceArea D backFace))) / upperRadius ^ 2 +
          (D.B : ℝ) * A0 := by
      have hB_mul : ((D.B - 4 : ℕ) : ℝ) * A0 + 2 * A0 + 2 * A0 = (D.B : ℝ) * A0 := by
        linear_combination A0 * hBcast
      linarith only [hdiv_sum, hB_mul]
    rw [hL_eq, hR_eq] at hadd3
    exact hadd3
  exact htot_sum

/-- **Master Coupled `e = 1` Inner-Deficit Theorem Directly on `D`**:
proves the sharp coupled `e = 1` bound for ANY cover `D` (`m ∈ {29, 30}`) with
`CleanSingleEarLayout D`, `singleEarCount D = 1`, and `D.B ∈ {16, 17}`:
- `m = 30, B = 16, e_1 = 1`: `innerAreaDeficit D ≤ (5 / 4) * D.rho²`,
- `m = 30, B = 17, e_1 = 1`: `innerAreaDeficit D ≤ (238 / 100) * D.rho²`,
- `m = 29, B = 17, e_1 = 1`: `innerAreaDeficit D ≤ (238 / 100 - 2 * A0) * D.rho² < 0`. -/
theorem coupled_e1_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : CleanSingleEarLayout D)
    {B : Nat} {zroN zrnN zcN d0oN d0nN dr1N dr2N tr1N tr2N tr4N duN duD : Int}
    (hRow : (B, zroN, zrnN, zcN, d0oN, d0nN, dr1N, dr2N, tr1N, tr2N, tr4N, duN, duD) ∈ coupledE1Rows)
    (hB : D.B = B) (he1 : singleEarCount D = 1) :
    innerAreaDeficit D ≤
      (((duN : ℝ) / (duD : ℝ)) - (if D.m = 29 then 2 * A0 else 0)) * D.rho ^ 2 := by
  have hchk := List.all_eq_true.mp checkCoupledE1Both_ok _ hRow
  unfold checkCoupledE1Row at hchk; dsimp only at hchk
  have hbad0 : ¬ (B < 7 || duD ≤ 0) = true := by intro h; simp [h] at hchk
  simp only [hbad0, Bool.false_eq_true, ↓reduceIte] at hchk
  have hduD_pos : 0 < duD := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad0; exact hbad0.2
  set zroIv := FixedIv.ofFrac zroN 100
  set zrnIv := FixedIv.ofFrac zrnN 100
  set zcIv := FixedIv.ofFrac zcN 100
  set d0oIv := FixedIv.ofFrac d0oN 1000
  set d0nIv := FixedIv.ofFrac d0nN 1000
  set dr1Iv := FixedIv.ofFrac dr1N 100
  set dr2Iv := FixedIv.ofFrac dr2N 100
  set tr1Iv := FixedIv.ofFrac tr1N 10000
  set tr2Iv := FixedIv.ofFrac tr2N 10000
  set tr4Iv := FixedIv.ofFrac tr4N 10000
  set dCutIv := FixedIv.ofFrac 37 200
  set twoA := FixedIv.scaleInt 2 alpha30Iv
  set tjIv := FixedIv.divPosInt (FixedIv.sub beta30Iv twoA) 2
  have hbad1 : ¬ (d0oIv.lo ≤ dCutIv.hi || twoA.lo ≤ d0oIv.hi ||
      d0nIv.lo ≤ dCutIv.hi || twoA.lo ≤ d0nIv.hi ||
      dr1Iv.lo ≤ 0 || beta30Iv.lo ≤ dr1Iv.hi ||
      dr2Iv.lo ≤ 0 || beta30Iv.lo ≤ dr2Iv.hi ||
      tr1Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr1Iv.hi ||
      tr2Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr2Iv.hi ||
      tr4Iv.lo ≤ 0 || alpha30Iv.lo ≤ tr4Iv.hi ||
      tjIv.lo ≤ 0 || alpha30Iv.lo ≤ tjIv.hi) = true := by intro h; simp [h] at hchk
  simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
  have hzroC : zroIv.Contains ((zroN : ℝ) / 100) := by simpa using FixedIv.ofFrac_contains (num := zroN) (den := 100) (by norm_num)
  have hzrnC : zrnIv.Contains ((zrnN : ℝ) / 100) := by simpa using FixedIv.ofFrac_contains (num := zrnN) (den := 100) (by norm_num)
  have hzcC : zcIv.Contains ((zcN : ℝ) / 100) := by simpa using FixedIv.ofFrac_contains (num := zcN) (den := 100) (by norm_num)
  have hd0oC : d0oIv.Contains ((d0oN : ℝ) / 1000) := by simpa using FixedIv.ofFrac_contains (num := d0oN) (den := 1000) (by norm_num)
  have hd0nC : d0nIv.Contains ((d0nN : ℝ) / 1000) := by simpa using FixedIv.ofFrac_contains (num := d0nN) (den := 1000) (by norm_num)
  have hdr1C : dr1Iv.Contains ((dr1N : ℝ) / 100) := by simpa using FixedIv.ofFrac_contains (num := dr1N) (den := 100) (by norm_num)
  have hdr2C : dr2Iv.Contains ((dr2N : ℝ) / 100) := by simpa using FixedIv.ofFrac_contains (num := dr2N) (den := 100) (by norm_num)
  have htr1C : tr1Iv.Contains ((tr1N : ℝ) / 10000) := by simpa using FixedIv.ofFrac_contains (num := tr1N) (den := 10000) (by norm_num)
  have htr2C : tr2Iv.Contains ((tr2N : ℝ) / 10000) := by simpa using FixedIv.ofFrac_contains (num := tr2N) (den := 10000) (by norm_num)
  have htr4C : tr4Iv.Contains ((tr4N : ℝ) / 10000) := by simpa using FixedIv.ofFrac_contains (num := tr4N) (den := 10000) (by norm_num)
  have hdCutC : dCutIv.Contains ((37 : ℝ) / 200) := by simpa using FixedIv.ofFrac_contains (num := 37) (den := 200) (by norm_num)
  have h2aC : twoA.Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have htjC : tjIv.Contains ((2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2) := by
    have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sub_contains beta30Iv_contains h2aC)
    simpa only [Int.cast_ofNat] using h
  have hlt_real {i j : FixedIv} {x y : ℝ} (hx : i.Contains x) (hy : j.Contains y) (h : i.hi < j.lo) : x < y :=
    lt_of_le_of_lt hx.2 ((div_lt_div_of_pos_right (Int.cast_lt.mpr h) S_pos_real).trans_le hy.1)
  have hpos_real {i : FixedIv} {x : ℝ} (hx : i.Contains x) (h : 0 < i.lo) : 0 < x :=
    (div_pos (Int.cast_pos.mpr h) S_pos_real).trans_le hx.1
  have hnn_real {i : FixedIv} {x : ℝ} (hx : i.Contains x) (h : 0 ≤ i.lo) : 0 ≤ x :=
    (div_nonneg (by exact_mod_cast h) S_pos_real.le).trans hx.1
  have hd0o_mem : (d0oN : ℝ) / 1000 ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius) :=
    ⟨hlt_real hdCutC hd0oC hbad1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hlt_real hd0oC h2aC hbad1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hd0n_mem : (d0nN : ℝ) / 1000 ∈ Set.Ioo (37 / 200 : ℝ) (2 * Real.arcsin upperRadius) :=
    ⟨hlt_real hdCutC hd0nC hbad1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hlt_real hd0nC h2aC hbad1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hdr1_mem : (dr1N : ℝ) / 100 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)) :=
    ⟨hpos_real hdr1C hbad1.1.1.1.1.1.1.1.1.1.1.1.2, hlt_real hdr1C beta30Iv_contains hbad1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hdr2_mem : (dr2N : ℝ) / 100 ∈ Set.Ioo (0 : ℝ) (2 * Real.arcsin (1 / M0)) :=
    ⟨hpos_real hdr2C hbad1.1.1.1.1.1.1.1.1.1.2, hlt_real hdr2C beta30Iv_contains hbad1.1.1.1.1.1.1.1.1.2⟩
  have htr1_mem : (tr1N : ℝ) / 10000 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius) :=
    ⟨hpos_real htr1C hbad1.1.1.1.1.1.1.1.2, hlt_real htr1C alpha30Iv_contains hbad1.1.1.1.1.1.1.2⟩
  have htr2_mem : (tr2N : ℝ) / 10000 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius) :=
    ⟨hpos_real htr2C hbad1.1.1.1.1.1.2, hlt_real htr2C alpha30Iv_contains hbad1.1.1.1.1.2⟩
  have htr4_mem : (tr4N : ℝ) / 10000 ∈ Set.Ioo (0 : ℝ) (Real.arcsin upperRadius) :=
    ⟨hpos_real htr4C hbad1.1.1.1.2, hlt_real htr4C alpha30Iv_contains hbad1.1.1.2⟩
  have htj_pos : 0 < (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2 :=
    hpos_real htjC hbad1.1.2
  have htj_lt : (2 * Real.arcsin (1 / M0) - 2 * Real.arcsin upperRadius) / 2 < Real.arcsin upperRadius :=
    hlt_real htjC alpha30Iv_contains hbad1.2
  cases hcapO : capValDerIv zroIv with
  | none => rw [hcapO] at hchk; simp at hchk
  | some pO =>
    rcases pO with ⟨vro, bo⟩
    cases hcapN : capValDerIv zrnIv with
    | none => rw [hcapO, hcapN] at hchk; simp at hchk
    | some pN =>
      rcases pN with ⟨vrn, bn⟩
      cases hcapC : capValDerIv zcIv with
      | none => rw [hcapO, hcapN, hcapC] at hchk; simp at hchk
      | some pC =>
        rcases pC with ⟨vc, bc⟩
        cases hcapL : evalCapIv (FixedIv.ofFrac 148 100) with
        | none => rw [hcapO, hcapN, hcapC, hcapL] at hchk; simp at hchk
        | some capLow =>
          rw [hcapO, hcapN, hcapC, hcapL] at hchk; dsimp only at hchk
          have hbad2 : ¬ (bo.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bo.hi ||
              bn.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bn.hi ||
              (FixedIv.ofFrac (-1) 5).lo < bc.hi) = true := by intro h; simp [h] at hchk
          simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hchk
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad2
          obtain ⟨hvroC, hboC, hzro0, hzro4⟩ := capValDerIv_sound hcapO hzroC
          obtain ⟨hvrnC, hbnC, hzrn0, hzrn4⟩ := capValDerIv_sound hcapN hzrnC
          obtain ⟨hvcC, hbcC, hzc0, hzc4⟩ := capValDerIv_sound hcapC hzcC
          have hcapLowC := evalCapIv_sound hcapL (by simpa using FixedIv.ofFrac_contains (num := 148) (den := 100) (by norm_num))
          have h155 := (FixedIv.ofFrac_contains (num := 155) (den := 1000) (by norm_num)).1
          have hm15 := (FixedIv.ofFrac_contains (num := -1) (den := 5) (by norm_num)).1
          norm_num at h155 hm15
          have hbo0 : 0 ≤ capDeriv ((zroN : ℝ) / 100) := hnn_real hboC hbad2.1.1.1.1
          have hbo_hi : capDeriv ((zroN : ℝ) / 100) ≤ 155 / 1000 := by
            have := div_le_div_of_nonneg_right (Int.cast_le.mpr hbad2.1.1.1.2) S_pos_real.le; linarith [hboC.2]
          have hbn0 : 0 ≤ capDeriv ((zrnN : ℝ) / 100) := hnn_real hbnC hbad2.1.1.2
          have hbn_hi : capDeriv ((zrnN : ℝ) / 100) ≤ 155 / 1000 := by
            have := div_le_div_of_nonneg_right (Int.cast_le.mpr hbad2.1.2) S_pos_real.le; linarith [hbnC.2]
          have hbc_le : capDeriv ((zcN : ℝ) / 100) ≤ -(1 / 5 : ℝ) := by
            have := div_le_div_of_nonneg_right (Int.cast_le.mpr hbad2.2) S_pos_real.le; linarith [hbcC.2]
          cases hordO : evalTaxedOrdPointIv bo d0oIv with
          | none => rw [hordO] at hchk; simp at hchk
          | some pVO =>
            rcases pVO with ⟨vo, loIv⟩
            cases hordN : evalTaxedOrdPointIv bn d0nIv with
            | none => rw [hordO, hordN] at hchk; simp at hchk
            | some pVN =>
              rcases pVN with ⟨vn, lnIv⟩
              rw [hordO, hordN] at hchk; dsimp only at hchk
              set mSin := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
              set fpIv := FixedIv.scaleInt 2 (FixedIv.sub loIv lnIv)
              have hbad3 : ¬ ((FixedIv.mul loIv dCutIv).lo < mSin.hi ||
                  (FixedIv.mul lnIv dCutIv).lo < mSin.hi || fpIv.lo < 0) = true := by intro h; simp [h] at hchk
              simp only [hbad3, Bool.false_eq_true, ↓reduceIte] at hchk
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad3
              obtain ⟨hvoC, hloC⟩ := evalTaxedOrdPointIv_sound hordO hboC hd0oC
              obtain ⟨hvnC, hlnC⟩ := evalTaxedOrdPointIv_sound hordN hbnC hd0nC
              have hmSinC : mSin.Contains ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains hdCutC))
                convert h using 1; norm_num; ring
              set boV := capDeriv ((zroN : ℝ) / 100)
              set bnV := capDeriv ((zrnN : ℝ) / 100)
              set bcV := capDeriv ((zcN : ℝ) / 100)
              set aoV := capFn ((zroN : ℝ) / 100) - boV * ((zroN : ℝ) / 100)
              set anV := capFn ((zrnN : ℝ) / 100) - bnV * ((zrnN : ℝ) / 100)
              set acV := capFn ((zcN : ℝ) / 100) - bcV * ((zcN : ℝ) / 100)
              set loV := taxedOrdDeriv boV ((d0oN : ℝ) / 1000)
              set lnV := taxedOrdDeriv bnV ((d0nN : ℝ) / 1000)
              set fpV := 2 * (loV - lnV)
              have hfpC : fpIv.Contains fpV := by
                simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 (FixedIv.sub_contains hloC hlnC)
              have hfp_nn : 0 ≤ fpV := hnn_real hfpC hbad3.2
              have hLo_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ loV * (37 / 200) := by
                have h := div_le_div_of_nonneg_right (Int.cast_le.mpr hbad3.1.1) S_pos_real.le
                linarith [hmSinC.2, (FixedIv.mul_contains hloC hdCutC).1]
              have hLn_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ lnV * (37 / 200) := by
                have h := div_le_div_of_nonneg_right (Int.cast_le.mpr hbad3.1.2) S_pos_real.le
                linarith [hmSinC.2, (FixedIv.mul_contains hlnC hdCutC).1]
              set c01 := (evalWTanIv bc dr1Iv).1; set c11 := (evalWTanIv bc dr1Iv).2
              set c02 := (evalWTanIv bc dr2Iv).1; set c12 := (evalWTanIv bc dr2Iv).2
              set k1b := FixedIv.divPosInt (FixedIv.add c01 (FixedIv.mul c11 twoA)) 2
              set k2a := FixedIv.divPosInt (FixedIv.add c02 (FixedIv.mul c12 twoA)) 2
              set k2br := FixedIv.divPosInt (FixedIv.add c02 (FixedIv.mul c12 beta30Iv)) 2
              have hbad4 : ¬ (k1b.lo < 0 || k2a.lo < 0 || k2br.lo < 0 || c12.lo < 0) = true := by
                intro h; simp [h] at hchk
              simp only [hbad4, Bool.false_eq_true, ↓reduceIte] at hchk
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad4
              obtain ⟨hc01C, hc11C⟩ := evalWTanIv_sound hbcC hdr1C
              obtain ⟨hc02C, hc12C⟩ := evalWTanIv_sound hbcC hdr2C
              have hk1bC : k1b.Contains ((1 / 2) * ((Real.sin ((dr1N : ℝ) / 100) - 4 * bcV * (1 - Real.cos ((dr1N : ℝ) / 100))) +
                  (Real.cos ((dr1N : ℝ) / 100) - 4 * bcV * Real.sin ((dr1N : ℝ) / 100)) *
                    (2 * Real.arcsin upperRadius - (dr1N : ℝ) / 100))) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.add_contains hc01C (FixedIv.mul_contains hc11C h2aC))
                convert h using 1; norm_num; ring
              have hk2aC : k2a.Contains ((1 / 2) * ((Real.sin ((dr2N : ℝ) / 100) - 4 * bcV * (1 - Real.cos ((dr2N : ℝ) / 100))) +
                  (Real.cos ((dr2N : ℝ) / 100) - 4 * bcV * Real.sin ((dr2N : ℝ) / 100)) *
                    (2 * Real.arcsin upperRadius - (dr2N : ℝ) / 100))) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.add_contains hc02C (FixedIv.mul_contains hc12C h2aC))
                convert h using 1; norm_num; ring
              have hk2brC : k2br.Contains ((1 / 2) * ((Real.sin ((dr2N : ℝ) / 100) - 4 * bcV * (1 - Real.cos ((dr2N : ℝ) / 100))) +
                  (Real.cos ((dr2N : ℝ) / 100) - 4 * bcV * Real.sin ((dr2N : ℝ) / 100)) *
                    (2 * Real.arcsin (1 / M0) - (dr2N : ℝ) / 100))) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                  (FixedIv.add_contains hc02C (FixedIv.mul_contains hc12C beta30Iv_contains))
                convert h using 1; norm_num; ring
              have hK1b_nn := hnn_real hk1bC hbad4.1.1.1
              have hK2a_nn := hnn_real hk2aC hbad4.1.1.2
              have hK2br_nn := hnn_real hk2brC hbad4.1.2
              have hc12_nn := hnn_real hc12C hbad4.2
              cases hr1 : evalRhoSqTanIv tr1Iv with
              | none => rw [hr1] at hchk; simp at hchk
              | some t1p =>
                rcases t1p with ⟨p01, p11⟩
                cases hr2 : evalRhoSqTanIv tr2Iv with
                | none => rw [hr1, hr2] at hchk; simp at hchk
                | some t2p =>
                  rcases t2p with ⟨p02, p12⟩
                  cases hr3 : evalRhoSqTanIv tjIv with
                  | none => rw [hr1, hr2, hr3] at hchk; simp at hchk
                  | some t3p =>
                    rcases t3p with ⟨p03, p13⟩
                    cases hr4 : evalRhoSqTanIv tr4Iv with
                    | none => rw [hr1, hr2, hr3, hr4] at hchk; simp at hchk
                    | some t4p =>
                      rcases t4p with ⟨p04, p14⟩
                      rw [hr1, hr2, hr3, hr4] at hchk; dsimp only at hchk
                      obtain ⟨hp01C, hp11C⟩ := evalRhoSqTanIv_sound hr1 htr1C
                      obtain ⟨hp02C, hp12C⟩ := evalRhoSqTanIv_sound hr2 htr2C
                      obtain ⟨hp03C, hp13C⟩ := evalRhoSqTanIv_sound hr3 htjC
                      obtain ⟨hp04C, hp14C⟩ := evalRhoSqTanIv_sound hr4 htr4C
                      set a3Iv := FixedIv.add c02 (FixedIv.mul c12 twoA)
                      set b3Iv := FixedIv.scaleInt 2 c12
                      set q1Iv := FixedIv.sub (FixedIv.add (FixedIv.scaleInt 2 loIv) fpIv)
                        (FixedIv.divPosInt (FixedIv.add (FixedIv.mul a3Iv p13) (FixedIv.mul b3Iv p03)) 2)
                      set q2Iv := FixedIv.divPosInt (FixedIv.mul b3Iv p13) 2
                      have hbad5 : ¬ (q1Iv.lo < (FixedIv.scaleInt 2 (FixedIv.mul q2Iv tjIv)).hi) := by
                        intro h; simp [h] at hchk
                      simp only [hbad5, ↓reduceIte, decide_eq_true_eq] at hchk
                      have hq1_le_check : (FixedIv.scaleInt 2 (FixedIv.mul q2Iv tjIv)).hi ≤ q1Iv.lo := not_lt.mp hbad5
                      set a0 := Real.arcsin upperRadius
                      set b0 := 2 * Real.arcsin (1 / M0)
                      set tj := (b0 - 2 * a0) / 2
                      set w1V := Real.sin ((dr1N : ℝ) / 100) - 4 * bcV * (1 - Real.cos ((dr1N : ℝ) / 100))
                      set c11V := Real.cos ((dr1N : ℝ) / 100) - 4 * bcV * Real.sin ((dr1N : ℝ) / 100)
                      set c01V := w1V - c11V * ((dr1N : ℝ) / 100)
                      set w2V := Real.sin ((dr2N : ℝ) / 100) - 4 * bcV * (1 - Real.cos ((dr2N : ℝ) / 100))
                      set c12V := Real.cos ((dr2N : ℝ) / 100) - 4 * bcV * Real.sin ((dr2N : ℝ) / 100)
                      set c02V := w2V - c12V * ((dr2N : ℝ) / 100)
                      set r2pFn : ℝ → ℝ := fun tr => 2 * radialRho upperRadius tr ^ 2 * radialLogDeriv upperRadius tr
                      set r20Fn : ℝ → ℝ := fun tr => radialRho upperRadius tr ^ 2 - r2pFn tr * tr
                      set taxOV := A0 - aoV; set taxNV := A0 - anV; set taxCV := 2 * A0 - acV
                      set A3V := c02V + c12V * (2 * a0); set B3V := 2 * c12V
                      set q0V := loV * (2 * a0) - (1 / 2) * A3V * r20Fn tj - taxCV
                      set q1V := 2 * loV + fpV - (1 / 2) * (A3V * r2pFn tj + B3V * r20Fn tj)
                      set q2V := (1 / 2) * B3V * r2pFn tj
                      have ha3C : a3Iv.Contains A3V := FixedIv.add_contains hc02C (FixedIv.mul_contains hc12C h2aC)
                      have hb3C : b3Iv.Contains B3V := by
                        simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hc12C
                      have hq1C : q1Iv.Contains q1V := by
                        have h1 := FixedIv.add_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hloC) hfpC
                        have h2 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                          (FixedIv.add_contains (FixedIv.mul_contains ha3C hp13C) (FixedIv.mul_contains hb3C hp03C))
                        have h3 := FixedIv.sub_contains h1 h2; convert h3 using 1; norm_num; ring
                      have hq2C : q2Iv.Contains q2V := by
                        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hb3C hp13C)
                        convert h using 1; norm_num; ring
                      have hq1_ge : 2 * q2V * tj ≤ q1V := by
                        have h2q := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hq2C htjC)
                        have hdiv := div_le_div_of_nonneg_right (Int.cast_le.mpr hq1_le_check) S_pos_real.le
                        norm_num at h2q; linarith [h2q.2, hq1C.1]
                      have htot_exc := coupled_e1_geometric_lower D hT.1 hClean he1
                        ⟨hzro0, hzro4⟩ ⟨hzrn0, hzrn4⟩ ⟨hzc0, hzc4⟩ hd0o_mem hd0n_mem
                        hdr1_mem hdr2_mem htr1_mem htr2_mem htr4_mem
                        hbo0 hbo_hi hbn0 hbn_hi hbc_le hLo_lo hLn_lo hfp_nn
                        hK1b_nn hK2a_nn hK2br_nn hc12_nn htj_pos htj_lt hq1_ge
                      rw [hB] at htot_exc
                      set bOV := max (loV * ((d0oN : ℝ) / 1000) - taxedOrdFn boV ((d0oN : ℝ) / 1000) - taxOV)
                        (loV * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
                      set bNV := max (lnV * ((d0nN : ℝ) / 1000) - taxedOrdFn bnV ((d0nN : ℝ) / 1000) - taxNV)
                        (lnV * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100)))
                      set e1aV := fpV * a0 + max 0 (-(1 / 2) * c01V) * S0 ^ 2 - taxCV
                      set K1bV := (1 / 2) * (c01V + c11V * (2 * a0))
                      set e1bV := loV * (2 * a0) - K1bV * r20Fn ((tr1N : ℝ) / 10000) - taxCV +
                        max 0 ((fpV - K1bV * r2pFn ((tr1N : ℝ) / 10000)) * a0)
                      set K2aV := (1 / 2) * (c02V + c12V * (2 * a0))
                      set e2aV := loV * (2 * a0) - K2aV * r20Fn ((tr2N : ℝ) / 10000) - taxCV +
                        max 0 ((fpV - K2aV * r2pFn ((tr2N : ℝ) / 10000)) * a0)
                      set e2blV := q0V + q1V * tj - q2V * tj ^ 2
                      set K2brV := (1 / 2) * (c02V + c12V * b0)
                      set e2brV := loV * b0 - K2brV * r20Fn ((tr4N : ℝ) / 10000) - taxCV +
                        max ((fpV - K2brV * r2pFn ((tr4N : ℝ) / 10000)) * tj)
                            ((fpV - K2brV * r2pFn ((tr4N : ℝ) / 10000)) * a0)
                      set bEarV := max e1aV (max e1bV (max e2aV (max e2blV e2brV)))
                      set totLowV := loV * (2 * Real.pi) - ((B - 4 : ℕ) : ℝ) * bOV - 2 * bNV - fpV * a0 - bEarV
                      -- Finally show `FixedIv` contains `totLowV` and conclude from `hchk`.
                      have htaxOC : (FixedIv.sub a0Iv (FixedIv.sub vro (FixedIv.mul bo zroIv))).Contains taxOV :=
                        FixedIv.sub_contains a0Iv_contains (FixedIv.sub_contains hvroC (FixedIv.mul_contains hboC hzroC))
                      have htaxNC : (FixedIv.sub a0Iv (FixedIv.sub vrn (FixedIv.mul bn zrnIv))).Contains taxNV :=
                        FixedIv.sub_contains a0Iv_contains (FixedIv.sub_contains hvrnC (FixedIv.mul_contains hbnC hzrnC))
                      have h2A0C : (FixedIv.scaleInt 2 a0Iv).Contains (2 * A0) := by
                        simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 a0Iv_contains
                      have htaxCC : (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))).Contains taxCV :=
                        FixedIv.sub_contains h2A0C (FixedIv.sub_contains hvcC (FixedIv.mul_contains hbcC hzcC))
                      have hlowTaxC : (FixedIv.sub a0Iv capLow).Contains (A0 - capFn (148 / 100)) :=
                        FixedIv.sub_contains a0Iv_contains hcapLowC
                      have hbOC := max_iv_contains
                        (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC hd0oC) hvoC) htaxOC)
                        (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC hdCutC) hmSinC) hlowTaxC)
                      have hbNC := max_iv_contains
                        (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hlnC hd0nC) hvnC) htaxNC)
                        (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hlnC hdCutC) hmSinC) hlowTaxC)
                      have hs0SqC : (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one).Contains (S0 ^ 2) := by
                        rw [S0_sq_eq]
                        exact FixedIv.sub_contains (FixedIv.sq_contains q30Iv_contains) FixedIv.one_contains
                      have he1aC : (FixedIv.sub (FixedIv.add (FixedIv.mul fpIv alpha30Iv)
                          (FixedIv.mul (FixedIv.clampNonneg (FixedIv.divPosInt (FixedIv.neg c01) 2))
                            (FixedIv.sub (FixedIv.sq q30Iv) FixedIv.one)))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv)))).Contains e1aV := by
                        have hneg := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.neg_contains hc01C)
                        have hcl : (FixedIv.clampNonneg (FixedIv.divPosInt (FixedIv.neg c01) 2)).Contains (max 0 (-(1 / 2) * c01V)) := by
                          have h := clampNonneg_contains_max hneg; convert h using 1; exact congrArg (max 0) (by norm_num; ring)
                        exact FixedIv.sub_contains (FixedIv.add_contains (FixedIv.mul_contains hfpC alpha30Iv_contains)
                          (FixedIv.mul_contains hcl hs0SqC)) htaxCC
                      have he1bC : (FixedIv.add (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA) (FixedIv.mul k1b p01))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))))
                          (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k1b p11)) alpha30Iv))).Contains e1bV := by
                        have hk1bC' : k1b.Contains K1bV := by convert hk1bC using 1; dsimp only [K1bV, c01V, c11V, w1V, a0]; ring
                        exact FixedIv.add_contains
                          (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC h2aC)
                            (FixedIv.mul_contains hk1bC' hp01C)) htaxCC)
                          (clampNonneg_contains_max (FixedIv.mul_contains (FixedIv.sub_contains hfpC
                            (FixedIv.mul_contains hk1bC' hp11C)) alpha30Iv_contains))
                      have he2aC : (FixedIv.add (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA) (FixedIv.mul k2a p02))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))))
                          (FixedIv.clampNonneg (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2a p12)) alpha30Iv))).Contains e2aV := by
                        have hk2aC' : k2a.Contains K2aV := by convert hk2aC using 1; dsimp only [K2aV, c02V, c12V, w2V, a0]; ring
                        exact FixedIv.add_contains
                          (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC h2aC)
                            (FixedIv.mul_contains hk2aC' hp02C)) htaxCC)
                          (clampNonneg_contains_max (FixedIv.mul_contains (FixedIv.sub_contains hfpC
                            (FixedIv.mul_contains hk2aC' hp12C)) alpha30Iv_contains))
                      have hq0C : (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA)
                          (FixedIv.divPosInt (FixedIv.mul a3Iv p03) 2))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv)))).Contains q0V := by
                        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains ha3C hp03C)
                        have h2 := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC h2aC) h) htaxCC
                        convert h2 using 1; norm_num; ring
                      have he2blC : (FixedIv.sub (FixedIv.add (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv twoA)
                          (FixedIv.divPosInt (FixedIv.mul a3Iv p03) 2))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))))
                          (FixedIv.mul q1Iv tjIv)) (FixedIv.mul q2Iv (FixedIv.sq tjIv))).Contains e2blV :=
                        FixedIv.sub_contains (FixedIv.add_contains hq0C (FixedIv.mul_contains hq1C htjC))
                          (FixedIv.mul_contains hq2C (FixedIv.sq_contains htjC))
                      have he2brC : (FixedIv.add (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv beta30Iv) (FixedIv.mul k2br p04))
                          (FixedIv.sub (FixedIv.scaleInt 2 a0Iv) (FixedIv.sub vc (FixedIv.mul bc zcIv))))
                          ⟨min (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) tjIv).lo
                              (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) alpha30Iv).lo,
                           max (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) tjIv).hi
                              (FixedIv.mul (FixedIv.sub fpIv (FixedIv.mul k2br p14)) alpha30Iv).hi⟩).Contains e2brV := by
                        have hk2brC' : k2br.Contains K2brV := by convert hk2brC using 1; dsimp only [K2brV, c02V, c12V, w2V, b0]; ring
                        exact FixedIv.add_contains
                          (FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hloC beta30Iv_contains)
                            (FixedIv.mul_contains hk2brC' hp04C)) htaxCC)
                          (max_iv_contains
                            (FixedIv.mul_contains (FixedIv.sub_contains hfpC (FixedIv.mul_contains hk2brC' hp14C)) htjC)
                            (FixedIv.mul_contains (FixedIv.sub_contains hfpC (FixedIv.mul_contains hk2brC' hp14C)) alpha30Iv_contains))
                      have hbEarC := max_iv_contains he1aC (max_iv_contains he1bC
                        (max_iv_contains he2aC (max_iv_contains he2blC he2brC)))
                      have htotC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.sub_contains
                        (FixedIv.sub_contains (FixedIv.mul_contains hloC FixedIv.twoPi_contains)
                          (by simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains ((B - 4 : Nat) : Int) hbOC))
                        (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hbNC))
                        (FixedIv.mul_contains hfpC alpha30Iv_contains)) hbEarC
                      have hf30C : (FixedIv.scaleInt (58 - (B : Int)) a0Iv).Contains (((58 - (B : Int)) : ℝ) * A0) := by
                        simpa using FixedIv.scaleInt_contains (58 - (B : Int)) a0Iv_contains
                      have hdefC := FixedIv.sub_contains hf30C htotC
                      have hduC : (FixedIv.ofFrac duN duD).Contains ((duN : ℝ) / (duD : ℝ)) :=
                        FixedIv.ofFrac_contains hduD_pos.ne'
                      have hdef_lt_du : (((58 - (B : Int)) : ℝ) * A0 - totLowV) < (duN : ℝ) / (duD : ℝ) := by
                        have hdiv : ((FixedIv.sub (FixedIv.scaleInt (58 - (B : Int)) a0Iv)
                            (FixedIv.sub (FixedIv.sub (FixedIv.sub (FixedIv.sub
                              (FixedIv.mul loIv FixedIv.twoPi)
                              (FixedIv.scaleInt ((B - 4 : Nat) : Int)
                                ⟨min (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv d0oIv) vo)
                                    (FixedIv.sub a0Iv (FixedIv.sub vro (FixedIv.mul bo zroIv)))).lo
                                  (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv dCutIv) mSin)
                                    (FixedIv.sub a0Iv capLow)).lo,
                                 max (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv d0oIv) vo)
                                    (FixedIv.sub a0Iv (FixedIv.sub vro (FixedIv.mul bo zroIv)))).hi
                                  (FixedIv.sub (FixedIv.sub (FixedIv.mul loIv dCutIv) mSin)
                                    (FixedIv.sub a0Iv capLow)).hi⟩))
                              (FixedIv.scaleInt 2
                                ⟨min (FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv d0nIv) vn)
                                    (FixedIv.sub a0Iv (FixedIv.sub vrn (FixedIv.mul bn zrnIv)))).lo
                                  (FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv dCutIv) mSin)
                                    (FixedIv.sub a0Iv capLow)).lo,
                                 max (FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv d0nIv) vn)
                                    (FixedIv.sub a0Iv (FixedIv.sub vrn (FixedIv.mul bn zrnIv)))).hi
                                  (FixedIv.sub (FixedIv.sub (FixedIv.mul lnIv dCutIv) mSin)
                                    (FixedIv.sub a0Iv capLow)).hi⟩))
                              (FixedIv.mul fpIv alpha30Iv)) _)).hi : ℝ) / (S : ℝ) <
                            ((FixedIv.ofFrac duN duD).lo : ℝ) / (S : ℝ) :=
                          div_lt_div_of_pos_right (Int.cast_lt.mpr hchk) S_pos_real
                        exact lt_of_le_of_lt hdefC.2 (hdiv.trans_le hduC.1)
                      have hfaces_eq : (D.faces.card : ℝ) = ((58 - (B : Int)) : ℝ) - (if D.m = 29 then 2 else 0) := by
                        have heul := face_count_euler D
                        rcases hT.2.2.1 with hm29 | hm30
                        · simp only [hm29, ↓reduceIte]; have : D.faces.card + B + 2 = 58 := by omega
                          have hc : (D.faces.card : ℝ) + (B : ℝ) + 2 = 58 := by exact_mod_cast this
                          push_cast; linarith
                        · simp only [show D.m ≠ 29 by omega, ↓reduceIte, sub_zero]
                          have : D.faces.card + B = 58 := by omega
                          have hc : (D.faces.card : ℝ) + (B : ℝ) = 58 := by exact_mod_cast this
                          push_cast; linarith
                      have hcoeff : (D.faces.card : ℝ) * A0 - totLowV ≤
                          (duN : ℝ) / (duD : ℝ) - (if D.m = 29 then 2 * A0 else 0) := by
                        rw [hfaces_eq]; split_ifs <;> linarith [hdef_lt_du]
                      exact htot_exc.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

/-- **Sharp Coupled `(B = 16, e_1 = 1)` Inner-Deficit Bound Directly on `D`**:
`innerAreaDeficit D ≤ (5 / 4) * D.rho²` (closing the `(16, 1, 5, 4, 8)` row of `deepStarRowsU30`!). -/
theorem coupled_b16_e1_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hClean : CleanSingleEarLayout D) (he1 : singleEarCount D = 1) :
    innerAreaDeficit D ≤ (5 / 4 : ℝ) * D.rho ^ 2 := by
  have h := coupled_e1_innerAreaDeficit_le D hT hClean
    (B := 16) (zroN := 297) (zrnN := 231) (zcN := 392) (d0oN := 415) (d0nN := 391)
    (dr1N := 36) (dr2N := 52) (tr1N := 1687) (tr2N := 1686) (tr4N := 1456)
    (duN := 5) (duD := 4) (by simp [coupledE1Rows]) hB16 he1
  simpa [hm30] using h

/-- **Sharp Coupled `(B = 17, e_1 = 1)` Inner-Deficit Bound Directly on `D`**:
`innerAreaDeficit D ≤ (238 / 100) * D.rho² < (2 * A0) * D.rho²`. -/
theorem coupled_b17_e1_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hClean : CleanSingleEarLayout D) (he1 : singleEarCount D = 1) :
    innerAreaDeficit D ≤ (238 / 100 : ℝ) * D.rho ^ 2 := by
  have h := coupled_e1_innerAreaDeficit_le D hT hClean
    (B := 17) (zroN := 240) (zrnN := 215) (zcN := 375) (d0oN := 388) (d0nN := 360)
    (dr1N := 36) (dr2N := 54) (tr1N := 1169) (tr2N := 1170) (tr4N := 947)
    (duN := 238) (duD := 100) (by simp [coupledE1Rows]) hB17 he1
  simpa [hm30] using h

/-- **Unconditional `m = 29, B = 17, e_1 = 1` Impossibility Directly on `D`**
(discharging BOTH Corollary `201` AND Corollary `203` `m29_b17_d1_e1` in one stroke!):
since `D_30(17, 1) ≤ 238/100 < 2 * A0 = 2.598`, ANY `m = 29, B = 17` cover with
`CleanSingleEarLayout D` and `singleEarCount D = 1` has `innerAreaDeficit D < 0`. -/
theorem m29_b17_e1_impossible (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) (hB17 : D.B = 17)
    (hClean : CleanSingleEarLayout D) (he1 : singleEarCount D = 1) : False := by
  have h := coupled_e1_innerAreaDeficit_le D hT hClean
    (B := 17) (zroN := 240) (zrnN := 215) (zcN := 375) (d0oN := 388) (d0nN := 360)
    (dr1N := 36) (dr2N := 54) (tr1N := 1169) (tr2N := 1170) (tr4N := 947)
    (duN := 238) (duD := 100) (by simp [coupledE1Rows]) hB17 he1
  simp only [hm29, ↓reduceIte] at h
  have hnn := innerAreaDeficit_nonneg D
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  have hneg : (238 / 100 : ℝ) - 2 * A0 < 0 := by linarith [A0_bounds.1]
  nlinarith

/-! #### Single `deg = 4` Deep-Star 8-Face Inner Deficit Bound Directly on `D` -/

/-- External face edge bound directly on any `D.Face` containing two distinct sites `a, b`. -/
private theorem external_face_edge_bound (D : RadialStrictVoronoiCover 30 radius)
    (h : D.Face) {a b : Fin D.m} (hab : a ≠ b) (ha : a ∈ h.val) (hb : b ∈ h.val) :
    sqDist (D.center a) (D.center b) / 4 + VoronoiStarArea.area h ≤ C1 * D.rho ^ 2 := by
  obtain ⟨c, hc, hca, hcb⟩ := face_exists_third_label h a b
  have harea : VoronoiStarArea.area h = |orient (D.center a) (D.center b) (D.center c)| / 2 := by
    let t := positiveTriangle h
    have ht := positiveTriangle_valid D.normalizedCover h
    have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h' => ht.1.1 (congrArg Prod.fst h')
    have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h' => ht.2.2.1 (congrArg Prod.fst h').symm
    have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h' => ht.2.1.1 (congrArg Prod.fst h')
    have ha_eq : VoronoiStarArea.area h = orient (D.center t.a) (D.center t.b) (D.center t.c) / 2 := by
      change (∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2)) / 2 = _
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    have hpos := positiveTriangle_positive D.normalizedCover h
    have hv : t.vertices = {a, b, c} :=
      (positiveTriangle_vertices h).trans (face_vertices_of_three D.normalizedCover h hab hca.symm hcb.symm ha hb hc)
    have hmem (x : Fin D.m) (hx : x ∈ t.vertices) : x = a ∨ x = b ∨ x = c := by rw [hv] at hx; simpa using hx
    have hta := hmem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have htb := hmem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have htc := hmem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hne1 : t.a ≠ t.b := ht.1.1; have hne2 : t.b ≠ t.c := ht.2.1.1; have hne3 : t.c ≠ t.a := ht.2.2.1
    have hpos' : 0 < orient (D.center t.a) (D.center t.b) (D.center t.c) := hpos
    have hperm (x y' z' : Point) (hp : 0 < orient x y' z')
        (he : orient x y' z' = orient (D.center a) (D.center b) (D.center c) ∨
          orient x y' z' = -orient (D.center a) (D.center b) (D.center c)) :
        orient x y' z' = |orient (D.center a) (D.center b) (D.center c)| := by
      rcases he with h' | h'
      · rw [h', abs_of_pos (h' ▸ hp)]
      · rw [h', abs_of_neg (by linarith)]
    rw [ha_eq]; congr 1
    rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;> rcases htc with htc | htc | htc
    all_goals simp only [hta, htb, htc] at hne1 hne2 hne3 hpos' ⊢
    all_goals try exact (hne1 rfl).elim
    all_goals try exact (hne2 rfl).elim
    all_goals try exact (hne3 rfl).elim
    all_goals exact hperm _ _ _ hpos' (by dsimp [orient, cross, vsub]; first | (left; ring1) | (right; ring1))
  rw [harea]
  exact DiskCovering.N30.Lower.Geometry.StarAreaReduction.single_edge_external_face_bound (rho_pos D)
    (D.witness_equal_distance h ha hb) (D.witness_equal_distance h hc ha) (D.witness_rods h ha)

/-- **Single `deg = 4` Deep-Star 8-Face Deficit Directly on `D`**:
every degree-4 deep site `z ∈ DeepSites D` contributes `8` pairwise-distinct faces
all lying inside `innerFaces D` whose combined area deficit is at least
`(8 * A0 - 4 * C1) * D.rho² > 1.7902 * D.rho²`. -/
theorem single_deg4_deep_star_deficit_lower (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) (hdeg : siteDegree D z = 4) :
    (8 * A0 - 4 * C1) * D.rho ^ 2 ≤ innerAreaDeficit D := by
  have hz_int : z ∈ D.interiorSites := deep_mem_interior D hz
  have hz_nb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz_int
  have hdeg_pos : 0 < (neighbors D.center z).card := by unfold siteDegree at hdeg; omega
  obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hdeg_pos
  have hzy : VoronoiAdjacent D.center z y := mem_neighbors.mp hy_mem
  have hpair_card : (Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val)).card = 2 :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
      D.normalizedCover hz_nb hzy
  obtain ⟨fu, fv, hfuv_ne, hfuv_eq⟩ := Finset.card_eq_two.mp hpair_card
  have hfu_m : z ∈ fu.val ∧ y ∈ fu.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fu ∈ _)).2
  have hfv_m : z ∈ fv.val ∧ y ∈ fv.val := (Finset.mem_filter.mp (by rw [hfuv_eq]; simp : fv ∈ _)).2
  obtain ⟨u, hu_fu, huz, huy⟩ := face_exists_third_label fu z y
  obtain ⟨v, hv_fv, hvz, hvy⟩ := face_exists_third_label fv z y
  have hfu_val : fu.val = {z, y, u} :=
    face_vertices_of_three D.normalizedCover fu hzy.1 huz.symm huy.symm hfu_m.1 hfu_m.2 hu_fu
  have hfv_val : fv.val = {z, y, v} :=
    face_vertices_of_three D.normalizedCover fv hzy.1 hvz.symm hvy.symm hfv_m.1 hfv_m.2 hv_fv
  have huv : u ≠ v := fun h => hfuv_ne (Subtype.ext (hfu_val.trans (h ▸ hfv_val.symm)))
  have hzu : VoronoiAdjacent D.center z u := adjacent_of_face D fu huz.symm (by rw [hfu_val]; simp) (by rw [hfu_val]; simp)
  have hzv : VoronoiAdjacent D.center z v := adjacent_of_face D fv hvz.symm (by rw [hfv_val]; simp) (by rw [hfv_val]; simp)
  obtain ⟨w, hzw, hwy, hwu, hwv, hno_yw, hgu_mem, hgv_mem⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzy hzu hzv huy.symm hvy.symm huv
      (hfu_val ▸ fu.prop) (hfv_val ▸ fv.prop)
  let gu : D.Face := ⟨{z, u, w}, hgu_mem⟩
  let gv : D.Face := ⟨{z, v, w}, hgv_mem⟩
  have hgu_val : gu.val = {z, u, w} := rfl
  have hgv_val : gv.val = {z, v, w} := rfl
  -- Also `¬ VoronoiAdjacent D.center u v` by applying `exists_fourth_neighbor_faces` from `u`.
  have hfu_u : ({z, u, y} : Finset (Fin D.m)) ∈ voronoiFaces D.center := by
    have : ({z, u, y} : Finset (Fin D.m)) = fu.val := by rw [hfu_val]; ext x; simp; tauto
    exact this ▸ fu.prop
  have hgu_u : ({z, u, w} : Finset (Fin D.m)) ∈ voronoiFaces D.center := hgu_mem
  obtain ⟨v', _, hv'u, hv'y, hv'w, hno_uv', hfv'_m, hgv'_m⟩ :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.exists_fourth_neighbor_faces
      D.normalizedCover D.prepared.private_points hz_nb hdeg hzu hzy hzw huy hwu.symm hwy.symm hfu_u hgu_u
  have hv'_eq_v : v' = v := by
    have hfv' : (⟨{z, y, v'}, hfv'_m⟩ : D.Face) ∈ Finset.univ.filter (fun f : D.Face => z ∈ f.val ∧ y ∈ f.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩
    rw [hfuv_eq, Finset.mem_insert, Finset.mem_singleton] at hfv'
    rcases hfv' with h1 | h2
    · exfalso
      have hv'in : v' ∈ fu.val := by rw [← h1]; simp
      rw [hfu_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h] at hcard
        have : ({z, y, z} : Finset (Fin D.m)).card ≤ 2 := by
          rw [show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto]; exact Finset.card_le_two
        omega
      · exact hv'y h
      · exact hv'u h
    · have hv'in : v' ∈ fv.val := by rw [← h2]; simp
      rw [hfv_val] at hv'in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'in
      rcases hv'in with h | h | h
      · have hcard : ({z, y, v'} : Finset (Fin D.m)).card = 3 :=
          VoronoiFace.card (⟨{z, y, v'}, hfv'_m⟩ : D.Face)
        rw [h] at hcard
        have : ({z, y, z} : Finset (Fin D.m)).card ≤ 2 := by
          rw [show ({z, y, z} : Finset (Fin D.m)) = {z, y} by ext; simp; tauto]; exact Finset.card_le_two
        omega
      · exact (hv'y h).elim
      · exact h
  have hno_uv : ¬ VoronoiAdjacent D.center u v := hv'_eq_v ▸ hno_uv'
  -- All 4 neighbors of deep site `z` are interior sites.
  have hmem_int_of_adj {x : Fin D.m} (hadj : VoronoiAdjacent D.center z x) : x ∈ D.interiorSites := by
    rw [interiorSites_eq D]
    by_contra hnot
    have hxb : x ∈ BoundarySites D := by
      by_contra hnb; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnb⟩)
    exact not_adj_boundary_of_deep D hz hxb hadj
  have hy_int : y ∈ D.interiorSites := hmem_int_of_adj hzy
  have hu_int : u ∈ D.interiorSites := hmem_int_of_adj hzu
  have hv_int : v ∈ D.interiorSites := hmem_int_of_adj hzv
  have hw_int : w ∈ D.interiorSites := hmem_int_of_adj hzw
  -- External faces across the 4 link edges `y-u, u-w, w-v, v-y`:
  obtain ⟨h1, hh1_ne, hh1_y, hh1_u⟩ :=
    interior_edge_second_face_of_mem D hy_int fu (by rw [hfu_val]; simp) (by rw [hfu_val]; simp) huy.symm
  obtain ⟨h2, hh2_ne, hh2_u, hh2_w⟩ :=
    interior_edge_second_face_of_mem D hu_int gu (by rw [hgu_val]; simp) (by rw [hgu_val]; simp) hwu.symm
  obtain ⟨h3, hh3_ne, hh3_w, hh3_v⟩ :=
    interior_edge_second_face_of_mem D hw_int gv (by rw [hgv_val]; simp) (by rw [hgv_val]; simp) hwv
  obtain ⟨h4, hh4_ne, hh4_v, hh4_y⟩ :=
    interior_edge_second_face_of_mem D hv_int fv (by rw [hfv_val]; simp) (by rw [hfv_val]; simp) hvy
  -- Pairwise distinctness of all 8 faces:
  have hneF {f g : D.Face} {x : Fin D.m} (hf : x ∈ f.val) (hg : x ∉ g.val) : f ≠ g :=
    fun h => hg (h ▸ hf)
  have hne_fugu : fu ≠ gu := hneF (x := y) (by rw [hfu_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fugv : fu ≠ gv := hneF (x := y) (by rw [hfu_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_fvgu : fv ≠ gu := hneF (x := y) (by rw [hfv_val]; simp) (by rw [hgu_val]; simp [hzy.1.symm, huy.symm, hwy.symm])
  have hne_fvgv : fv ≠ gv := hneF (x := y) (by rw [hfv_val]; simp) (by rw [hgv_val]; simp [hzy.1.symm, hvy.symm, hwy.symm])
  have hne_gugv : gu ≠ gv := hneF (x := u) (by rw [hgu_val]; simp) (by rw [hgv_val]; simp [huz, huv, hwu.symm])
  have hz_not_h1 : z ∉ h1.val := fun hz1 =>
    hh1_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h1 hzy.1 huz.symm huy.symm hz1 hh1_y hh1_u).trans hfu_val.symm))
  have hz_not_h2 : z ∉ h2.val := fun hz2 =>
    hh2_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h2 huz.symm hzw.1 hwu.symm hz2 hh2_u hh2_w).trans hgu_val.symm))
  have hz_not_h3 : z ∉ h3.val := fun hz3 =>
    hh3_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h3 hvz.symm hzw.1 hwv.symm hz3 hh3_v hh3_w).trans hgv_val.symm))
  have hz_not_h4 : z ∉ h4.val := fun hz4 =>
    hh4_ne (Subtype.ext ((face_vertices_of_three D.normalizedCover h4 hzy.1 hvz.symm hvy.symm hz4 hh4_y hh4_v).trans hfv_val.symm))
  have hh12 : h1 ≠ h2 := fun h => hno_yw (adjacent_of_face D h1 hwy.symm hh1_y (h ▸ hh2_w))
  have hh23 : h2 ≠ h3 := fun h => hno_uv (adjacent_of_face D h2 huv hh2_u (h ▸ hh3_v))
  have hh34 : h3 ≠ h4 := fun h => hno_yw (adjacent_of_face D h3 hwy.symm (h ▸ hh4_y) hh3_w)
  have hh41 : h4 ≠ h1 := fun h => hno_uv (adjacent_of_face D h4 huv.symm hh4_v (h ▸ hh1_u)).symm
  have hh13 : h1 ≠ h3 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h1.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hh1_y
      · exact hh1_u
      · exact h ▸ hh3_w
      · exact h ▸ hh3_v
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h1.card] at this; omega
  have hh24 : h2 ≠ h4 := fun h => by
    have hsub : ({y, u, w, v} : Finset (Fin D.m)) ⊆ h2.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h ▸ hh4_y
      · exact hh2_u
      · exact hh2_w
      · exact h ▸ hh4_v
    have h4c : ({y, u, w, v} : Finset (Fin D.m)).card = 4 := by
      simp [huy.symm, hwy.symm, hvy.symm, hwu.symm, huv, hwv]
    have := Finset.card_le_card hsub; rw [h4c, h2.card] at this; omega
  -- 4-face internal patch area ≤ `(sqDist y u + sqDist u w + sqDist w v + sqDist v y) / 4`:
  -- Decompose the 4 star triangles `{z, y, u}, {z, u, w}, {z, w, v}, {z, v, y}` directly via `quad_shoelace_le_quarter_sum`.
  -- Wait: even simpler! Every star face `{z, a, b}` has `area f = |orient (c z) (c a) (c b)| / 2`, AND the 4 faces
  -- have positive CCW orientations around `z` (sum of `cross` around the boundary of `S₄ = {fu, gu, gv, fv}`),
  -- which by `VoronoiFullStar` / `VoronoiFaceOrientation` equals `±(cross y u + cross u w + cross w v + cross v y) / 2`.
  let S4 : Finset D.Face := {fu, gu, gv, fv}
  have hS4_card : S4.card = 4 := by
    simp [S4, hne_fugu, hne_fugv, hfuv_ne, hne_gugv, hne_fvgu.symm, hne_fvgv.symm]
  have hS4_area : (∑ f ∈ S4, VoronoiStarArea.area f) ≤
      (sqDist (D.center y) (D.center u) + sqDist (D.center u) (D.center w) +
        sqDist (D.center w) (D.center v) + sqDist (D.center v) (D.center y)) / 4 := by
    -- Compute via `sum_faces_eq_boundary` on `S4`.
    let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
    let bndE := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges S4
      (fun f => directedEdges (positiveTriangle f))
    have hS4_sum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
      S4 (fun f => directedEdges (positiveTriangle f)) wt
      (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
      (fun e _ => by dsimp [wt, cross]; ring)
    have hsum_eq : (∑ f ∈ S4, VoronoiStarArea.area f) = (∑ e ∈ bndE, wt e) / 2 := by
      unfold VoronoiStarArea.area; rw [← Finset.sum_div, hS4_sum]
    -- Show `bndE` is either `{(y,u),(u,w),(w,v),(v,y)}` or its reverse.
    have hno_z (e : Fin D.m × Fin D.m) (he : e ∈ bndE) : e.1 ≠ z ∧ e.2 ≠ z := by
      obtain ⟨heIn, heNot⟩ := Finset.mem_filter.mp he
      obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp heIn
      obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
      have hnot_eq (x : Fin D.m) (hxz : x = z) (hother : Fin D.m) (hox : hother ≠ z)
          (hfz : z ∈ f.val) (hfo : hother ∈ f.val) (hed : (z, hother) = e ∨ (hother, z) = e) : False := by
        -- Every spoke `{z, hother}` belongs to 2 faces of `S4`.
        have h2f : ∃ g ∈ S4, g ≠ f ∧ z ∈ g.val ∧ hother ∈ g.val := by
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hfS
          rcases hfS with rfl | rfl | rfl | rfl
          · rw [hfu_val] at hfo; simp only [Finset.mem_insert, Finset.mem_singleton] at hfo
            rcases hfo with rfl | rfl | rfl
            · exact (hox rfl).elim
            · exact ⟨fv, by simp [S4], hfuv_ne.symm, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
            · exact ⟨gu, by simp [S4], hne_fugu.symm, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · rw [hgu_val] at hfo; simp only [Finset.mem_insert, Finset.mem_singleton] at hfo
            rcases hfo with rfl | rfl | rfl
            · exact (hox rfl).elim
            · exact ⟨fu, by simp [S4], hne_fugu, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
            · exact ⟨gv, by simp [S4], hne_gugv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
          · rw [hgv_val] at hfo; simp only [Finset.mem_insert, Finset.mem_singleton] at hfo
            rcases hfo with rfl | rfl | rfl
            · exact (hox rfl).elim
            · exact ⟨fv, by simp [S4], hne_fvgv, by rw [hfv_val]; simp, by rw [hfv_val]; simp⟩
            · exact ⟨gu, by simp [S4], hne_gugv, by rw [hgu_val]; simp, by rw [hgu_val]; simp⟩
          · rw [hfv_val] at hfo; simp only [Finset.mem_insert, Finset.mem_singleton] at hfo
            rcases hfo with rfl | rfl | rfl
            · exact (hox rfl).elim
            · exact ⟨fu, by simp [S4], hfuv_ne, by rw [hfu_val]; simp, by rw [hfu_val]; simp⟩
            · exact ⟨gv, by simp [S4], hne_fvgv.symm, by rw [hgv_val]; simp, by rw [hgv_val]; simp⟩
        obtain ⟨g, hgS, hgf, hgz, hgo⟩ := h2f
        have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle g)
          (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
          ⟨hab, by rcases hed with h | h <;> rw [← h] <;> rw [positiveTriangle_vertices] <;> assumption,
                by rcases hed with h | h <;> rw [← h] <;> rw [positiveTriangle_vertices] <;> assumption⟩
        rcases hor with hfor | hrev
        · exact hgf (directed_edge_unique D.normalizedCover g f e hfor hef)
        · exact heNot (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
      exact ⟨fun h1 => hnot_eq e.1 h1 e.2 (h1 ▸ hab.symm) (h1 ▸ ha) hb (Or.inl (by rw [← h1])),
             fun h2 => hnot_eq e.2 h2 e.1 (h2 ▸ hab) (h2 ▸ hb) ha (Or.inr (by rw [← h2]))⟩
    have hdir_share {f g : D.Face} {a b c : Fin D.m} (hf : f.val = {z, a, b}) (hg : g.val = {z, b, c})
        (hfg : f ≠ g) (hab : a ≠ b) (hbc : b ≠ c) (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) :
        ((a, b) ∈ directedEdges (positiveTriangle f) → (b, c) ∈ directedEdges (positiveTriangle g)) ∧
        ((b, a) ∈ directedEdges (positiveTriangle f) → (c, b) ∈ directedEdges (positiveTriangle g)) := by
      have hnext_edge (F : D.Face) {p q r : Fin D.m} (hF : F.val = {p, q, r})
          (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p) (hpq_in : (p, q) ∈ directedEdges (positiveTriangle F)) :
          (q, r) ∈ directedEdges (positiveTriangle F) ∧ (r, p) ∈ directedEdges (positiveTriangle F) := by
        let t := positiveTriangle F
        have hv : t.vertices = {p, q, r} := (positiveTriangle_vertices F).trans hF
        have hr_mem : r ∈ t.vertices := by rw [hv]; simp
        simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpq_in ⊢
        simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hr_mem
        rcases hpq_in with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨hc, ha⟩
        · rcases hr_mem with h | h | h
          · exact (hrp (h.trans ha.symm)).elim
          · exact (hqr (hb.trans h.symm)).elim
          · exact ⟨Or.inr (Or.inl ⟨hb, h⟩), Or.inr (Or.inr ⟨h, ha⟩)⟩
        · rcases hr_mem with h | h | h
          · exact ⟨Or.inr (Or.inr ⟨hc, h⟩), Or.inl ⟨h, hb⟩⟩
          · exact (hrp (h.trans hb.symm)).elim
          · exact (hqr (hc.trans h.symm)).elim
        · rcases hr_mem with h | h | h
          · exact (hqr (ha.trans h.symm)).elim
          · exact ⟨Or.inl ⟨ha, h⟩, Or.inr (Or.inl ⟨h, hc⟩)⟩
          · exact (hrp (h.trans hc.symm)).elim
      have hrot3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₂, x₃, x₁} := by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      have hswp3 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₃, x₂, x₁} := by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      have hswp23 {x₁ x₂ x₃ : Fin D.m} : ({x₁, x₂, x₃} : Finset (Fin D.m)) = {x₁, x₃, x₂} := by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      constructor
      · intro habF
        have hbz := (hnext_edge f (hf.trans hrot3) hab hzb.symm hza habF).1
        have hzbG : (z, b) ∈ directedEdges (positiveTriangle g) := by
          have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle g)
            (positiveTriangle_valid D.normalizedCover g) b z).mpr
            ⟨hzb.symm, by rw [positiveTriangle_vertices, hg]; simp, by rw [positiveTriangle_vertices, hg]; simp⟩
          rcases hor with hfor | hrev
          · exact (hfg (directed_edge_unique D.normalizedCover f g (b, z) hbz hfor)).elim
          · exact hrev
        exact (hnext_edge g hg hzb hbc hzc.symm hzbG).1
      · intro hbaF
        have hzb_e := (hnext_edge f (hf.trans hswp3) hab.symm hza.symm hzb hbaF).2
        have hbzG : (b, z) ∈ directedEdges (positiveTriangle g) := by
          have hor := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle g)
            (positiveTriangle_valid D.normalizedCover g) z b).mpr
            ⟨hzb, by rw [positiveTriangle_vertices, hg]; simp, by rw [positiveTriangle_vertices, hg]; simp⟩
          rcases hor with hfor | hrev
          · exact (hfg (directed_edge_unique D.normalizedCover f g (z, b) hzb_e hfor)).elim
          · exact hrev
        exact (hnext_edge g (hg.trans (hrot3.trans hswp23)) hzb.symm hzc hbc.symm hbzG).2
    -- Use `hdir_share` around `fu → gu → gv → fv`:
    have hor_fu := (directed_or_swap_iff (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph D.center) (positiveTriangle fu)
      (positiveTriangle_valid D.normalizedCover fu) y u).mpr
      ⟨huy.symm, by rw [positiveTriangle_vertices, hfu_val]; simp, by rw [positiveTriangle_vertices, hfu_val]; simp⟩
    have hswp_gv : gv.val = {z, w, v} := by
      rw [hgv_val]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hswp_fv : fv.val = {z, v, y} := by
      rw [hfv_val]; ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    have hs1 := hdir_share hfu_val hgu_val hne_fugu huy.symm hwu.symm hzy.1 huz.symm hzw.1
    have hs2 := hdir_share hgu_val hswp_gv hne_gugv hwu.symm hwv huz.symm hzw.1 hvz.symm
    have hs3 := hdir_share hswp_gv hswp_fv hne_fvgv.symm hwv hvy hzw.1 hvz.symm hzy.1
    have hnot_in_S4 {a b : Fin D.m} {f0 : D.Face} (hf0 : f0 ∈ S4)
        (honly : ∀ g ∈ S4, a ∈ g.val → b ∈ g.val → g = f0)
        (hdir : (a, b) ∈ directedEdges (positiveTriangle f0)) :
        (a, b) ∈ bndE ∧ (b, a) ∉ bndE := by
      have hba_not : (b, a) ∉ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges S4
          (fun f => directedEdges (positiveTriangle f)) := by
        intro hmem
        obtain ⟨g, hgS, hge⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨_, _, hb, ha, hba, _, _, _⟩ := directed_edge_owners D.normalizedCover g hge
        have hgf := honly g hgS ha hb; subst hgf
        have ht := positiveTriangle_valid D.normalizedCover g
        have h1 := ht.1.ne; have h2 := ht.2.1.ne; have h3 := ht.2.2.ne
        simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir hge
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hge with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
        · exact h1 p.symm
        · exact h3 q.symm
        · exact h2 p
        · exact h3 p
        · exact h2 p.symm
        · exact h1 q.symm
        · exact h2 q.symm
        · exact h1 p
        · exact h3 p.symm
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f0, hf0, hdir⟩, hba_not⟩,
        fun h => hba_not (Finset.mem_filter.mp h).1⟩
    have hbnd_sub : bndE ⊆ {(y, u), (u, y), (u, w), (w, u), (w, v), (v, w), (v, y), (y, v)} := by
      intro e he
      have hnz := hno_z e he
      obtain ⟨f, hfS, hef⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
      obtain ⟨_, _, ha, hb, hab, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
      rcases e with ⟨a, b⟩; dsimp only at ha hb hab hnz
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hfS
      rcases hfS with rfl | rfl | rfl | rfl
      · rw [hfu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact (hnz.1 rfl).elim | exact (hnz.2 rfl).elim
                | simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [hgu_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact (hnz.1 rfl).elim | exact (hnz.2 rfl).elim
                | simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [hgv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact (hnz.1 rfl).elim | exact (hnz.2 rfl).elim
                | simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [hfv_val] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact (hnz.1 rfl).elim | exact (hnz.2 rfl).elim
                | simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    have honly_yu : ∀ g ∈ S4, y ∈ g.val → u ∈ g.val → g = fu := fun g hg hy hu => by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rfl
      · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
      · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
      · rw [hfv_val] at hu; simp [huz, huy, huv] at hu
    have honly_uw : ∀ g ∈ S4, u ∈ g.val → w ∈ g.val → g = gu := fun g hg hu hw => by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
      · rfl
      · rw [hgv_val] at hu; simp [huz, huv, hwu.symm] at hu
      · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw
    have honly_wv : ∀ g ∈ S4, w ∈ g.val → v ∈ g.val → g = gv := fun g hg hw hv => by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [hfu_val] at hw; simp [hzw.1.symm, hwy, hwu] at hw
      · rw [hgu_val] at hv; simp [hvz, huv.symm, hwv.symm] at hv
      · rfl
      · rw [hfv_val] at hw; simp [hzw.1.symm, hwy, hwv] at hw
    have honly_vy : ∀ g ∈ S4, v ∈ g.val → y ∈ g.val → g = fv := fun g hg hv hy => by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [hfu_val] at hv; simp [hvz, hvy, huv.symm] at hv
      · rw [hgu_val] at hy; simp [hzy.1.symm, huy.symm, hwy.symm] at hy
      · rw [hgv_val] at hy; simp [hzy.1.symm, hvy.symm, hwy.symm] at hy
      · rfl
    have hq := DiskCovering.N30.Lower.Geometry.StarAreaReduction.quad_shoelace_le_quarter_sum (D.center y) (D.center u) (D.center w) (D.center v)
    rw [hsum_eq]
    rcases hor_fu with hfor | hrev
    · have h1 := hnot_in_S4 (by simp [S4]) honly_yu hfor
      have h2 := hnot_in_S4 (by simp [S4]) honly_uw (hs1.1 hfor)
      have h3 := hnot_in_S4 (by simp [S4]) honly_wv (hs2.1 (hs1.1 hfor))
      have h4 := hnot_in_S4 (by simp [S4]) honly_vy (hs3.1 (hs2.1 (hs1.1 hfor)))
      have hbe : bndE = {(y, u), (u, w), (w, v), (v, y)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h1.2 he).elim
          · exact Or.inr (Or.inl rfl)
          · exact (h2.2 he).elim
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact (h3.2 he).elim
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact (h4.2 he).elim
        · rintro (rfl | rfl | rfl | rfl); exact h1.1; exact h2.1; exact h3.1; exact h4.1
      rw [hbe]
      have hs : (∑ e ∈ ({(y, u), (u, w), (w, v), (v, y)} : Finset _), wt e) =
          cross (D.center y) (D.center u) + cross (D.center u) (D.center w) +
          cross (D.center w) (D.center v) + cross (D.center v) (D.center y) := by
        rw [Finset.sum_insert (by simp [huy.symm, hwy.symm, hvy.symm]),
            Finset.sum_insert (by simp [hwu.symm, huv]),
            Finset.sum_insert (by simp [hwv]),
            Finset.sum_singleton]
        dsimp only [wt]; ring
      rw [hs]; linarith [le_abs_self (cross (D.center y) (D.center u) + cross (D.center u) (D.center w) +
        cross (D.center w) (D.center v) + cross (D.center v) (D.center y))]
    · have h1 := hnot_in_S4 (by simp [S4]) (fun g hg hu hy => honly_yu g hg hy hu) hrev
      have h2 := hnot_in_S4 (by simp [S4]) (fun g hg hw hu => honly_uw g hg hu hw) (hs1.2 hrev)
      have h3 := hnot_in_S4 (by simp [S4]) (fun g hg hv hw => honly_wv g hg hw hv) (hs2.2 (hs1.2 hrev))
      have h4 := hnot_in_S4 (by simp [S4]) (fun g hg hy hv => honly_vy g hg hv hy) (hs3.2 (hs2.2 (hs1.2 hrev)))
      have hbe : bndE = {(u, y), (w, u), (v, w), (y, v)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he; have hm := hbnd_sub he; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (h1.2 he).elim
          · exact Or.inl rfl
          · exact (h2.2 he).elim
          · exact Or.inr (Or.inl rfl)
          · exact (h3.2 he).elim
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact (h4.2 he).elim
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (rfl | rfl | rfl | rfl); exact h1.1; exact h2.1; exact h3.1; exact h4.1
      rw [hbe]
      have hs : (∑ e ∈ ({(u, y), (w, u), (v, w), (y, v)} : Finset _), wt e) =
          -(cross (D.center y) (D.center u) + cross (D.center u) (D.center w) +
            cross (D.center w) (D.center v) + cross (D.center v) (D.center y)) := by
        rw [Finset.sum_insert (by simp [hwu.symm, huv, huy]),
            Finset.sum_insert (by simp [hwv, hwy]),
            Finset.sum_insert (by simp [hvy]),
            Finset.sum_singleton]
        dsimp only [wt, cross]; ring
      rw [hs]; linarith [neg_le_abs (cross (D.center y) (D.center u) + cross (D.center u) (D.center w) +
        cross (D.center w) (D.center v) + cross (D.center v) (D.center y))]
  -- External bounds on `h1, h2, h3, h4` via `external_face_edge_bound`:
  have he1 := external_face_edge_bound D h1 huy.symm hh1_y hh1_u
  have he2 := external_face_edge_bound D h2 hwu.symm hh2_u hh2_w
  have he3 := external_face_edge_bound D h3 hwv hh3_w hh3_v
  have he4 := external_face_edge_bound D h4 hvy hh4_v hh4_y
  -- Assemble the 8-face inner patch `S8 ⊆ innerFaces D`.
  let S8 : Finset D.Face := insert h1 (insert h2 (insert h3 (insert h4 S4)))
  have hnotS4 (h : D.Face) (hz_n : z ∉ h.val) : h ∉ S4 := fun hm => by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hz_n (by rw [hfu_val]; simp)
    · exact hz_n (by rw [hgu_val]; simp)
    · exact hz_n (by rw [hgv_val]; simp)
    · exact hz_n (by rw [hfv_val]; simp)
  have hh4_not : h4 ∉ S4 := hnotS4 h4 hz_not_h4
  have hh3_not : h3 ∉ insert h4 S4 := by simp [hh34, hnotS4 h3 hz_not_h3]
  have hh2_not : h2 ∉ insert h3 (insert h4 S4) := by simp [hh23, hh24, hnotS4 h2 hz_not_h2]
  have hh1_not : h1 ∉ insert h2 (insert h3 (insert h4 S4)) := by simp [hh12, hh13, hh41.symm, hnotS4 h1 hz_not_h1]
  have hS8_card : S8.card = 8 := by
    simp only [S8, Finset.card_insert_of_notMem hh1_not, Finset.card_insert_of_notMem hh2_not,
      Finset.card_insert_of_notMem hh3_not, Finset.card_insert_of_notMem hh4_not, hS4_card]
  have hmem_inner_of_two_int (h : D.Face) {a b : Fin D.m} (hab : a ≠ b)
      (ha : a ∈ h.val) (hb : b ∈ h.val) (hai : a ∈ D.interiorSites) (hbi : b ∈ D.interiorSites) :
      h ∈ innerFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
    have hsub : h.val ∩ BoundarySites D ⊆ h.val \ {a, b} := by
      intro x hx; obtain ⟨hxh, hxb⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxh, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hxa => (mem_interiorSites_iff D a).mp hai (hxa ▸ hxb),
             fun hxb' => (mem_interiorSites_iff D b).mp hbi (hxb' ▸ hxb)⟩
    have h2sub : ({a, b} : Finset (Fin D.m)) ⊆ h.val := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset h2sub, Finset.card_pair hab, h.card] at hcard
    omega
  have hS8_sub : S8 ⊆ innerFaces D := by
    intro f hf
    simp only [S8, S4, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem_inner_of_two_int f huy.symm hh1_y hh1_u hy_int hu_int
    · exact hmem_inner_of_two_int f hwu.symm hh2_u hh2_w hu_int hw_int
    · exact hmem_inner_of_two_int f hwv hh3_w hh3_v hw_int hv_int
    · exact hmem_inner_of_two_int f hvy hh4_v hh4_y hv_int hy_int
    · exact mem_innerFaces_of_deep D hz f (by rw [hfu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gu (by rw [hgu_val]; simp)
    · exact mem_innerFaces_of_deep D hz gv (by rw [hgv_val]; simp)
    · exact mem_innerFaces_of_deep D hz f (by rw [hfv_val]; simp)
  have hS8_area : (∑ f ∈ S8, VoronoiStarArea.area f) =
      VoronoiStarArea.area h1 + VoronoiStarArea.area h2 + VoronoiStarArea.area h3 + VoronoiStarArea.area h4 +
        (∑ f ∈ S4, VoronoiStarArea.area f) := by
    simp only [S8, Finset.sum_insert hh1_not, Finset.sum_insert hh2_not,
      Finset.sum_insert hh3_not, Finset.sum_insert hh4_not]; ring
  have hS8_def : (8 * A0 - 4 * C1) * D.rho ^ 2 ≤ ∑ f ∈ S8, (A0 * D.rho ^ 2 - VoronoiStarArea.area f) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS8_card, nsmul_eq_mul, hS8_area]
    push_cast; linarith
  exact hS8_def.trans (Finset.sum_le_sum_of_subset_of_nonneg hS8_sub
    fun f _ _ => face_deficit_nonneg D.normalizedCover f)

/-- Whenever `innerAreaDeficit D ≤ D_ub * D.rho²` with `D_ub < 8 * A0 - 4 * C1`
(`1.7902`), NO deep site of `D` can have degree `4`. -/
theorem no_deg4_deep_of_innerAreaDeficit_lt (D : RadialStrictVoronoiCover 30 radius)
    {D_ub : ℝ} (hdef : innerAreaDeficit D ≤ D_ub * D.rho ^ 2)
    (hD : D_ub < 17902 / 10000) {z : Fin D.m} (hz : z ∈ DeepSites D)
    (hdeg : siteDegree D z = 4) : False := by
  have h1 := single_deg4_deep_star_deficit_lower D hz hdeg
  have h2 := single_deg4_deficit_gt
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- Helper: any two face-disjoint deep sites cannot both have degree `≥ k`
whenever `innerAreaDeficit D ≤ D_ub * D.rho²` and `D_ub < 2 * starDeficit k`. -/
theorem no_two_disjoint_deep_deg_ge_of_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    {D_ub : ℝ} (hdef : innerAreaDeficit D ≤ D_ub * D.rho ^ 2)
    {k : ℕ} (hk6 : 6 ≤ k) (hD : D_ub < 2 * starDeficit k)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D)
    (hdisj : ∀ f : D.Face, ¬ (z₁ ∈ f.val ∧ z₂ ∈ f.val))
    (hd₁ : k ≤ siteDegree D z₁) (hd₂ : k ≤ siteDegree D z₂) : False := by
  have h1 := disjoint_deep_stars_le_innerAreaDeficit D hz₁ hz₂ hdisj hk6 hk6 hd₁ hd₂
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- Helper: any single deep site has degree `< k` whenever
`innerAreaDeficit D ≤ D_ub * D.rho²` and `D_ub < starDeficit k`. -/
theorem deep_deg_lt_of_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    {D_ub : ℝ} (hdef : innerAreaDeficit D ≤ D_ub * D.rho ^ 2)
    {k : ℕ} (hk6 : 6 ≤ k) (hD : D_ub < starDeficit k)
    {z : Fin D.m} (hz : z ∈ DeepSites D) : siteDegree D z < k := by
  by_contra hge
  have h1 := deep_star_deficit_le_innerAreaDeficit D hz hk6 (Nat.le_of_not_lt hge)
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith

/-- **Unconditional Single `deg = 4` Deep-Site Exclusions on Tight `(B, e)` Rows**:
on EVERY `(B, e)` row with `innerAreaDeficit D ≤ D_ub * D.rho²` and `D_ub < 1.7902`
(`(16, 1)`, `(17, 2)`, `(18, 2)`, `(18, 3)`, `(19, 1)`, `(19, 2)`), NO deep site of `D`
can have degree `4`. -/
theorem deep_star_no_deg4_for_tight_ear_rows (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hClean : CleanSingleEarLayout D) :
    ((D.B = 16 ∧ singleEarCount D = 1) ∨
     (D.B = 17 ∧ singleEarCount D = 2) ∨
     (D.B = 18 ∧ singleEarCount D = 2) ∨
     (D.B = 18 ∧ singleEarCount D = 3) ∨
     (D.B = 19 ∧ singleEarCount D = 1) ∨
     (D.B = 19 ∧ singleEarCount D = 2)) →
    ∀ z ∈ DeepSites D, siteDegree D z ≠ 4 := by
  intro hcase z hz hdeg
  rcases hcase with ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩ | ⟨hB, he⟩
  · exact no_deg4_deep_of_innerAreaDeficit_lt D
      (coupled_b16_e1_innerAreaDeficit_le D hT hm30 hB hClean he) (by norm_num) hz hdeg
  · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 17) (e := 2) (zrN := 260) (zrD := 100) (zcN := 385) (zcD := 100)
      (d0N := 402) (d0D := 1000) (d1N := 557) (d1D := 1000) (duN := 73) (duD := 50)
      (by decide) hB he
    simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
    exact no_deg4_deep_of_innerAreaDeficit_lt D hd (by norm_num) hz hdeg
  · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 2) (zrN := 233) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 371) (d0D := 1000) (d1N := 530) (d1D := 1000) (duN := 3) (duD := 2)
      (by decide) hB he
    simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
    exact no_deg4_deep_of_innerAreaDeficit_lt D hd (by norm_num) hz hdeg
  · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 3) (zrN := 255) (zrD := 100) (zcN := 370) (zcD := 100)
      (d0N := 386) (d0D := 1000) (d1N := 565) (d1D := 1000) (duN := 3) (duD := 5)
      (by decide) hB he
    simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
    exact no_deg4_deep_of_innerAreaDeficit_lt D hd (by norm_num) hz hdeg
  · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 19) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
      (d0N := 338) (d0D := 1000) (d1N := 417) (d1D := 1000) (duN := 5) (duD := 4)
      (by decide) hB he
    simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
    exact no_deg4_deep_of_innerAreaDeficit_lt D hd (by norm_num) hz hdeg
  · have hd := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 19) (e := 2) (zrN := 220) (zrD := 100) (zcN := 365) (zcD := 100)
      (d0N := 347) (d0D := 1000) (d1N := 469) (d1D := 1000) (duN := 7) (duD := 10)
      (by decide) hB he
    simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hd
    exact no_deg4_deep_of_innerAreaDeficit_lt D hd (by norm_num) hz hdeg

/-! ### Section 5: `ooo` Outer-Cap Angle & `p = 0` Area Realization on `D` -/

/-- Exact enclosure of `arcsin (2 / M0)` from `Frontend.IntervalChecks.checkU30TranscendentalWitnesses_ok`. -/
theorem asin2MIv_contains : asin2MIv.Contains (Real.arcsin (2 / M0)) := by
  have hw := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkU30TranscendentalWitnesses_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have hd := hw.2
  cases hdiv : FixedIv.div (FixedIv.ofInt 2) m30Iv with
  | none => simp [hdiv] at hd
  | some twoM =>
    simp only [hdiv, beq_iff_eq] at hd
    have h2 : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
      simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
    have hdivC := (FixedIv.div_contains hdiv h2 m30Iv_contains).1
    exact DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.certAsinIv_contains hd hdivC

/-- Exact 2D CCW chain rotation identity for arbitrary step count `r`:
if every consecutive step `p t → p (t + 1)` has `0 < cross (p t) (p (t + 1))`, then
`dot (p 0) (p r) = |p 0| |p r| cos(∑ angle)` and `cross (p 0) (p r) = |p 0| |p r| sin(∑ angle)`. -/
private theorem positive_chain_dot_cross :
    ∀ (r : ℕ) (p : ℕ → Point), 0 < length (p 0) →
      (∀ t < r, 0 < cross (p t) (p (t + 1))) →
      let θ := ∑ t : Fin r, angle (p t.val) (p (t.val + 1))
      dot (p 0) (p r) = length (p 0) * length (p r) * Real.cos θ ∧
      cross (p 0) (p r) = length (p 0) * length (p r) * Real.sin θ := by
  intro r
  induction r with
  | zero =>
    intro p _ _
    simp only [Fin.sum_univ_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    refine ⟨?_, by dsimp [cross]; ring⟩
    have h := length_sq (p 0)
    dsimp [dot, sqNorm] at h ⊢; nlinarith
  | succ m ih =>
    intro p hlen0 hcr
    have hih := ih p hlen0 (fun t ht => hcr t (by omega))
    set θm := ∑ t : Fin m, angle (p t.val) (p (t.val + 1))
    set δ := angle (p m) (p (m + 1))
    have hsplit : (∑ t : Fin (m + 1), angle (p t.val) (p (t.val + 1))) = θm + δ :=
      Fin.sum_univ_castSucc _
    have hcm : 0 < cross (p m) (p (m + 1)) := hcr m (by omega)
    have hlenm_pos : 0 < length (p m) := by
      by_contra h; push Not at h
      have h0 : length (p m) = 0 := le_antisymm h (length_nonneg _)
      have hsq : sqNorm (p m) = 0 := by rw [← length_sq, h0]; ring
      have hp0 : p m = (0, 0) := by apply Prod.ext <;> dsimp [sqNorm] at hsq <;> nlinarith
      rw [hp0] at hcm; dsimp [cross] at hcm; linarith
    have hlen1_pos : 0 < length (p (m + 1)) := by
      by_contra h; push Not at h
      have h0 : length (p (m + 1)) = 0 := le_antisymm h (length_nonneg _)
      have hsq : sqNorm (p (m + 1)) = 0 := by rw [← length_sq, h0]; ring
      have hp0 : p (m + 1) = (0, 0) := by apply Prod.ext <;> dsimp [sqNorm] at hsq <;> nlinarith
      rw [hp0] at hcm; dsimp [cross] at hcm; linarith
    have hdot_step : dot (p m) (p (m + 1)) = length (p m) * length (p (m + 1)) * Real.cos δ :=
      gram (p m) (p (m + 1))
    have hcr_step : cross (p m) (p (m + 1)) = length (p m) * length (p (m + 1)) * Real.sin δ :=
      cross_eq_length_mul_sin_of_pos hcm
    have hsq_m : (p m).1 ^ 2 + (p m).2 ^ 2 = length (p m) ^ 2 := by
      rw [length_sq]; rfl
    have hid_dot : length (p m) ^ 2 * dot (p 0) (p (m + 1)) =
        dot (p 0) (p m) * dot (p m) (p (m + 1)) - cross (p 0) (p m) * cross (p m) (p (m + 1)) := by
      rw [← hsq_m]; dsimp [dot, cross]; ring
    have hid_cr : length (p m) ^ 2 * cross (p 0) (p (m + 1)) =
        cross (p 0) (p m) * dot (p m) (p (m + 1)) + dot (p 0) (p m) * cross (p m) (p (m + 1)) := by
      rw [← hsq_m]; dsimp [dot, cross]; ring
    dsimp only
    rw [hsplit, Real.cos_add, Real.sin_add]
    have hlm2 : length (p m) ^ 2 ≠ 0 := pow_ne_zero 2 hlenm_pos.ne'
    constructor
    · apply mul_left_cancel₀ hlm2
      rw [hid_dot, hih.1, hih.2, hdot_step, hcr_step]; ring
    · apply mul_left_cancel₀ hlm2
      rw [hid_cr, hih.1, hih.2, hdot_step, hcr_step]; ring

/-- For ANY `r < D.B`, `chainPolarSpan D r k ∈ [0, 2π)` satisfies exact cosine equality
with `angle (scaledCenter D (O_k)) (scaledCenter D (O_{k+r}))` and exact min-arc identity. -/
theorem chainPolarSpan_angle_identity {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) {r : ℕ} (hr : r ≤ D.B) :
    let p := scaledCenter D (D.boundary.owner k)
    let q := scaledCenter D (D.boundary.owner (ownerStep D r k))
    0 ≤ chainPolarSpan D r k ∧
    chainPolarSpan D r k ≤ 2 * Real.pi ∧
    dot p q = length p * length q * Real.cos (chainPolarSpan D r k) ∧
    cross p q = length p * length q * Real.sin (chainPolarSpan D r k) ∧
    angle p q = min (chainPolarSpan D r k) (2 * Real.pi - chainPolarSpan D r k) := by
  intro p q
  have hB4 := lemma_B4_ccw_order D hU
  let seq : ℕ → Point := fun t => scaledCenter D (D.boundary.owner (ownerStep D t k))
  have hstep_next (t : ℕ) : D.boundary.next (ownerStep D t k) = ownerStep D (t + 1) k :=
    (Function.iterate_succ_apply' D.boundary.next t k).symm
  have hcr_step (t : ℕ) : 0 < cross (seq t) (seq (t + 1)) := by
    dsimp [seq]; rw [← hstep_next t]; exact hB4.2.1 (ownerStep D t k)
  have hang_step (t : ℕ) : angle (seq t) (seq (t + 1)) = scaledPolarGap D (ownerStep D t k) := by
    dsimp [seq]; rw [← hstep_next t]
    unfold scaledPolarGap Geometry.Basic.SignedAngle.value
    simp [(hB4.2.1 (ownerStep D t k)).le]
  have hsum_eq : (∑ t : Fin r, angle (seq t.val) (seq (t.val + 1))) = chainPolarSpan D r k := by
    unfold chainPolarSpan; exact Finset.sum_congr rfl fun t _ => hang_step t.val
  have hlen0 : 0 < length (seq 0) := scaled_owner_length_pos D hU k
  obtain ⟨hdot, hcr⟩ := positive_chain_dot_cross r seq hlen0 (fun t _ => hcr_step t)
  rw [hsum_eq] at hdot hcr
  have hnn : 0 ≤ chainPolarSpan D r k :=
    Finset.sum_nonneg fun t _ => (hB4.2.2.1 _).le
  have hownerStep_eq (t : ℕ) : ownerStep D t k = boundaryShift D k t := by
    induction t with
    | zero => simp [ownerStep, boundaryShift_zero]
    | succ m ih =>
      rw [← hstep_next m, ih, show m + 1 = m + 1 from rfl, ← boundaryShift_add, boundaryShift_one]
  have hle2pi : chainPolarSpan D r k ≤ 2 * Real.pi := by
    have hinj : Set.InjOn (fun t : Fin r => ownerStep D t.val k) ((Finset.univ : Finset (Fin r)) : Set (Fin r)) := by
      intro a _ b _ hab
      dsimp only at hab
      rw [hownerStep_eq, hownerStep_eq] at hab
      exact Fin.ext ((boundaryShift_eq_iff D k (by omega) (by omega)).mp hab)
    have hsub : (Finset.univ.image (fun t : Fin r => ownerStep D t.val k)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have h1 : chainPolarSpan D r k =
        ∑ j ∈ Finset.univ.image (fun t : Fin r => ownerStep D t.val k), scaledPolarGap D j := by
      unfold chainPolarSpan; rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    rw [h1, ← hB4.2.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hB4.2.2.1 j).le
  have hlenp : 0 < length p := scaled_owner_length_pos D hU k
  have hlenq : 0 < length q := scaled_owner_length_pos D hU (ownerStep D r k)
  have hcos_eq : Real.cos (angle p q) = Real.cos (chainPolarSpan D r k) := by
    have hg := gram p q
    have hmul : length p * length q ≠ 0 := (mul_pos hlenp hlenq).ne'
    exact mul_left_cancel₀ hmul (hg.symm.trans hdot)
  have hang_eq : angle p q = min (chainPolarSpan D r k) (2 * Real.pi - chainPolarSpan D r k) := by
    have ha_mem := angle_mem_Icc p q
    by_cases hpi : chainPolarSpan D r k ≤ Real.pi
    · rw [min_eq_left (by linarith)]
      exact Real.injOn_cos ha_mem ⟨hnn, hpi⟩ hcos_eq
    · push Not at hpi
      rw [min_eq_right (by linarith)]
      have hcos2 : Real.cos (2 * Real.pi - chainPolarSpan D r k) = Real.cos (chainPolarSpan D r k) := by
        rw [Real.cos_two_pi_sub]
      exact Real.injOn_cos ha_mem ⟨by linarith, by linarith⟩ (hcos_eq.trans hcos2.symm)
  exact ⟨hnn, hle2pi, hdot, hcr, hang_eq⟩

/-- Complementary arc sum: for any `r ≤ D.B`,
`chainPolarSpan D r k + chainPolarSpan D (D.B - r) (ownerStep D r k) = 2 * Real.pi`. -/
theorem chainPolarSpan_add_compl {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) {r : ℕ} (hr : r ≤ D.B) :
    chainPolarSpan D r k + chainPolarSpan D (D.B - r) (ownerStep D r k) = 2 * Real.pi := by
  have hB4 := lemma_B4_ccw_order D hU
  have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
    induction t with
    | zero => simp [ownerStep, boundaryShift_zero]
    | succ m ih =>
      have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
        (Function.iterate_succ_apply' D.boundary.next m x).symm
      rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
  let S1 : Finset (Fin D.B) := Finset.univ.image (fun t : Fin r => boundaryShift D k t.val)
  let S2 : Finset (Fin D.B) := Finset.univ.image (fun t : Fin (D.B - r) => boundaryShift D k (r + t.val))
  have hinj1 : Set.InjOn (fun t : Fin r => boundaryShift D k t.val) ((Finset.univ : Finset (Fin r)) : Set (Fin r)) :=
    fun a _ b _ h => Fin.ext ((boundaryShift_eq_iff D k (by omega) (by omega)).mp h)
  have hinj2 : Set.InjOn (fun t : Fin (D.B - r) => boundaryShift D k (r + t.val))
      ((Finset.univ : Finset (Fin (D.B - r))) : Set (Fin (D.B - r))) := fun a _ b _ h =>
    Fin.ext (by have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp h; omega)
  have h1 : chainPolarSpan D r k = ∑ j ∈ S1, scaledPolarGap D j := by
    unfold chainPolarSpan S1
    rw [Finset.sum_image (fun a ha b hb h => hinj1 ha hb h)]
    exact Finset.sum_congr rfl fun t _ => by rw [hownerStep_eq]
  have h2 : chainPolarSpan D (D.B - r) (ownerStep D r k) = ∑ j ∈ S2, scaledPolarGap D j := by
    unfold chainPolarSpan S2
    rw [Finset.sum_image (fun a ha b hb h => hinj2 ha hb h)]
    exact Finset.sum_congr rfl fun t _ => by
      rw [hownerStep_eq, hownerStep_eq, boundaryShift_add]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
    have := (boundaryShift_eq_iff D k (by omega) (by omega)).mp hb
    omega
  have hunion : S1 ∪ S2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2]
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  rw [h1, h2, ← Finset.sum_union hdisj, hunion, hB4.2.2.2]

/-- Pure-angle bound on any `OO` Voronoi chord: `angle (scaledCenter D O_a) (scaledCenter D O_b) < β_0`. -/
theorem oo_chord_angle_lt_beta0 (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {i j : Fin D.B}
    (hadj : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    angle (scaledCenter D (D.boundary.owner i)) (scaledCenter D (D.boundary.owner j)) <
      2 * Real.arcsin (1 / M0) := by
  have hi := (lemma_B1_radial_band D hU i).1
  have hj := (lemma_B1_radial_band D hU j).1
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hsq := scaled_voronoiAdjacent_sqDist_lt D hU hadj
  set p := scaledCenter D (D.boundary.owner i)
  set q := scaledCenter D (D.boundary.owner j)
  have hsq_eq : sqDist p q / upperRadius ^ 2 =
      (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j)) ^ 2 +
      4 * scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j) *
        Real.sin (angle p q / 2) ^ 2 := by
    rw [sqDist_div_U_sq_eq_chordSq]; unfold chordSq; rfl
  have hlt4 : sqDist p q / upperRadius ^ 2 < 4 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hu0)]; linarith
  have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j) := by
    rw [_root_.sq]; exact mul_lt_mul hi hj.le hM0_pos (by linarith)
  have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1]) (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
  have hsin_lt : Real.sin (angle p q / 2) < 1 / M0 := by
    rw [lt_div_iff₀ hM0_pos]
    have hsq1 : (Real.sin (angle p q / 2) * M0) ^ 2 < 1 ^ 2 := by
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j)) *
            Real.sin (angle p q / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h2 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 4 := by
        rw [hsq_eq] at hlt4; linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j))]
      have : (Real.sin (angle p q / 2) * M0) ^ 2 = M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 := by ring
      linarith
    have hnn : 0 ≤ Real.sin (angle p q / 2) * M0 := mul_nonneg hsin_nn hM0_pos.le
    nlinarith
  have h1M : 1 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]
  have has := Real.arcsin_lt_arcsin (by linarith) hsin_lt h1M
  rw [Real.arcsin_sin (by linarith [(angle_mem_Icc p q).1, Real.pi_pos]) (by linarith [(angle_mem_Icc p q).2])] at has
  linarith

/-- **Unconditional `B = 15` Zero-`OOO` Theorem Directly on `D`** (zero extra hypotheses!):
no `B = 15` residual strict cover `D` can have ANY `OOO` boundary edge (and hence
`singleEarCount D = 0` and `quadCapCount D = 0` unconditionally!). -/
theorem unconditional_b15_ooo_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB15 : D.B = 15) :
    oooBoundaryEdges D = ∅ ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 := by
  have hEmpty : oooBoundaryEdges D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hapex_b : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hk).2
    obtain ⟨j, hj⟩ := (D.boundary.owner_range (boundaryEdgeApex D k)).mp hapex_b
    have hsp := boundaryEdgeApex_spec D k
    have hjk : j ≠ k := fun h => hsp.2.1 (by rw [← hj, h])
    have hj_next : j ≠ D.boundary.next k := fun h => hsp.2.2 (by rw [← hj, h])
    have hadj1 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next k)) (D.boundary.owner j) := by
      rw [hj]
      exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.2.symm (boundaryEdgeFace_mem_right D k) hsp.1
    have hadj2 : VoronoiAdjacent D.center (D.boundary.owner j) (D.boundary.owner k) := by
      rw [hj]
      exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D k)
    -- Locate `j` as `ownerStep D r (next k)` with `1 ≤ r ≤ 13`:
    let r : ℕ := (j.val + D.B - (D.boundary.next k).val) % D.B
    have hstep_val (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B := by
      induction t with
      | zero => simp [ownerStep, Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
          (Function.iterate_succ_apply' D.boundary.next m x).symm
        rw [← hstep]; change ((ownerStep D m x).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
    have hstep_r : ownerStep D r (D.boundary.next k) = j := by
      apply Fin.ext; rw [hstep_val]; dsimp only [r]
      rw [Nat.add_mod_mod]
      have hnk_lt : (D.boundary.next k).val < D.B := (D.boundary.next k).isLt
      have h1 : (D.boundary.next k).val + (j.val + D.B - (D.boundary.next k).val) = j.val + D.B := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hr_lt : r < D.B := Nat.mod_lt _ (by omega)
    have hr_ge1 : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      rw [hr0] at hstep_r; exact hj_next hstep_r.symm
    have hr_le13 : r ≤ 13 := by
      by_contra h14; have hr14 : r = 14 := by omega
      have hnext14 : ownerStep D 14 (D.boundary.next k) = k := by
        apply Fin.ext; rw [hstep_val]; change ((k.val + 1) % D.B + 14) % D.B = k.val
        rw [Nat.mod_add_mod, show k.val + 1 + 14 = k.val + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [hr14, hnext14] at hstep_r
      exact hjk hstep_r.symm
    have hstep_r1 : ownerStep D (r + 1) k = j := by
      have : ownerStep D (r + 1) k = ownerStep D r (D.boundary.next k) := by
        unfold ownerStep; rw [Function.iterate_succ_apply]
      rw [this, hstep_r]
    -- Polar spans `S1` (from `next k` to `j`, `r` steps) and `S2` (from `j` to `k`, `14 - r` steps):
    have hid1 := chainPolarSpan_angle_identity D hT.1 (D.boundary.next k) (r := r) (by omega)
    have hid2 := chainPolarSpan_angle_identity D hT.1 k (r := r + 1) (by omega)
    have hcomp2 := chainPolarSpan_add_compl D hT.1 k (r := r + 1) (by omega)
    have hsplit : chainPolarSpan D (r + 1) k = scaledPolarGap D k + chainPolarSpan D r (D.boundary.next k) := by
      unfold chainPolarSpan
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, ownerStep, Function.iterate_zero, id_eq, Function.iterate_succ_apply]
    have ha1 : angle (scaledCenter D (D.boundary.owner (D.boundary.next k))) (scaledCenter D (D.boundary.owner j)) <
        2 * Real.arcsin (1 / M0) := oo_chord_angle_lt_beta0 D hT.1 hadj1
    have ha2 : angle (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner j)) <
        2 * Real.arcsin (1 / M0) := by
      have hsym : angle (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner j)) =
          angle (scaledCenter D (D.boundary.owner j)) (scaledCenter D (D.boundary.owner k)) :=
        DiskCovering.Geometry.Basic.VectorAngle.angle_symm _ _
      rw [hsym]; exact oo_chord_angle_lt_beta0 D hT.1 hadj2
    rw [hstep_r] at hid1
    rw [hstep_r1] at hid2 hcomp2
    have hmin1 : min (chainPolarSpan D r (D.boundary.next k))
        (2 * Real.pi - chainPolarSpan D r (D.boundary.next k)) < 2 * Real.arcsin (1 / M0) :=
      hid1.2.2.2.2 ▸ ha1
    have hmin2 : min (chainPolarSpan D (r + 1) k) (2 * Real.pi - chainPolarSpan D (r + 1) k) <
        2 * Real.arcsin (1 / M0) := hid2.2.2.2.2 ▸ ha2
    have hgap_le (m : Fin D.B) : scaledPolarGap D m ≤ 2 * Real.arcsin upperRadius := by
      have hb3 := (lemma_B3_scaled D hT.1 m).2
      have h1 := (scaledFootprintHalfAngle_mem D hT.1 m).2
      have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next m)).2
      rw [alphaMax_Q0_eq] at h1 h2; linarith
    have hchain_le (x : Fin D.B) (t : ℕ) : chainPolarSpan D t x ≤ (t : ℝ) * (2 * Real.arcsin upperRadius) := by
      unfold chainPolarSpan
      calc
        _ ≤ ∑ _ : Fin t, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun _ _ => hgap_le _
        _ = (t : ℝ) * (2 * Real.arcsin upperRadius) := by simp
    have h2pi_eq := (lemma_B4_ccw_order D hT.1).2.2.2
    have hb0_lt : 2 * Real.arcsin (1 / M0) < 2 := by
      have hb := beta30Iv_contains.2
      have hlt : beta30Iv.hi < 2 * S := by decide +kernel
      have hdiv : (beta30Iv.hi : ℝ) / (S : ℝ) < ((2 * S : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at hdiv; linarith
    have h2a0_lt : 2 * Real.arcsin upperRadius < 1 := by
      have ha := alpha30Iv_contains.2
      have hlt : 2 * alpha30Iv.hi < S := by decide +kernel
      have hdiv : ((2 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      rw [div_self S_ne_zero_real] at hdiv; push_cast at hdiv; rw [mul_div_assoc] at hdiv; linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h15_row : (15, 1, 1) ∈ oooAngleFrontierRows := by simp [oooAngleFrontierRows]
    rcases lt_or_ge (chainPolarSpan D (r + 1) k) (2 * Real.arcsin (1 / M0)) with hshort | hlong
    · -- `O_k → ... → O_j` has span `< β_0`, leaving `14 - r ≤ 13` edges.
      have hcompl_le : chainPolarSpan D (D.B - (r + 1)) j ≤ 13 * (2 * Real.arcsin upperRadius) := by
        have h1 := hchain_le j (D.B - (r + 1))
        have h13 : ((D.B - (r + 1) : ℕ) : ℝ) ≤ 13 := by exact_mod_cast (show D.B - (r + 1) ≤ 13 by omega)
        have ha_nn : 0 ≤ 2 * Real.arcsin upperRadius := by
          have := (scaledFootprintHalfAngle_mem D hT.1 k).1; have := (scaledFootprintHalfAngle_mem D hT.1 k).2
          rw [alphaMax_Q0_eq] at this; linarith
        nlinarith
      exact ooo_angle_frontier_excluded D hT.1 h15_row (by
        rw [h2pi_eq]; simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, one_mul]; linarith)
    · -- `2π - chainPolarSpan D (r + 1) k < β_0`, so `chainPolarSpan D r (next k) > 2π - β_0 - 2 α_0 > β_0`,
      -- forcing `2π - chainPolarSpan D r (next k) < β_0` while `r ≤ 13`.
      have hc2 : 2 * Real.pi - chainPolarSpan D (r + 1) k < 2 * Real.arcsin (1 / M0) := by
        rw [min_lt_iff] at hmin2; exact hmin2.resolve_left (not_lt.mpr hlong)
      have hr_le : chainPolarSpan D r (D.boundary.next k) ≤ 13 * (2 * Real.arcsin upperRadius) := by
        have h1 := hchain_le (D.boundary.next k) r
        have h13 : (r : ℝ) ≤ 13 := by exact_mod_cast hr_le13
        have ha_nn : 0 ≤ 2 * Real.arcsin upperRadius := by
          have := (scaledFootprintHalfAngle_mem D hT.1 k).1; have := (scaledFootprintHalfAngle_mem D hT.1 k).2
          rw [alphaMax_Q0_eq] at this; linarith
        nlinarith
      have hrem_lt : 2 * Real.pi - chainPolarSpan D r (D.boundary.next k) < 2 * Real.arcsin (1 / M0) := by
        rw [min_lt_iff] at hmin1
        refine hmin1.resolve_left (not_lt.mpr ?_)
        have hk_le := hgap_le k; linarith
      exact ooo_angle_frontier_excluded D hT.1 h15_row (by
        rw [h2pi_eq]; simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, one_mul]; linarith)
  have he := ear_cap_edges_le_ooo D
  rw [hEmpty, Finset.card_empty] at he
  exact ⟨hEmpty, by omega, by omega⟩

/-- Concrete decomposition of a boundary cover's `OOO` outer-cap components:
`nCut` disjoint boundary arcs `C_i` (`i: Fin nCut`) of `k_i + 1` consecutive
boundary edges (`1 ≤ k_i`, `∑ k_i = kSum`), each closed by an actual `OO` cut chord
`(O_{a_i}, O_{a_i + k_i + 1})` with an actual backing face `back_i` and `k_i`
excised `OOO` faces inside the cap. -/
structure OOOCapDecomposition (D : RadialStrictVoronoiCover 30 radius)
    (nCut kSum : ℕ) where
  startIdx : Fin nCut → Fin D.B
  capFaces : Fin nCut → ℕ
  capFaces_pos : ∀ i, 1 ≤ capFaces i
  capFaces_sum : (∑ i, capFaces i) = kSum
  cap_total_le : kSum + nCut ≤ D.B
  cut_adj : ∀ i, VoronoiAdjacent D.center (D.boundary.owner (startIdx i))
    (D.boundary.owner (ownerStep D (capFaces i + 1) (startIdx i)))
  cut_short : ∀ i, chainPolarSpan D (capFaces i + 1) (startIdx i) ≤ 2 * Real.arcsin (1 / M0)
  arcEdges : Fin nCut → Finset (Fin D.B)
  arcEdges_eq : ∀ i, arcEdges i =
    Finset.univ.image (fun t : Fin (capFaces i + 1) => ownerStep D t.val (startIdx i))
  arcEdges_disj : Pairwise fun i j => Disjoint (arcEdges i) (arcEdges j)
  excisedFaces : Fin nCut → Finset D.Face
  excisedFaces_card : ∀ i, (excisedFaces i).card = capFaces i
  excisedFaces_disj : Pairwise fun i j => Disjoint (excisedFaces i) (excisedFaces j)
  backFace : Fin nCut → D.Face
  backFace_left : ∀ i, D.boundary.owner (startIdx i) ∈ (backFace i).val
  backFace_right : ∀ i, D.boundary.owner (ownerStep D (capFaces i + 1) (startIdx i)) ∈ (backFace i).val
  backFace_not_excised : ∀ i j, backFace i ∉ excisedFaces j
  backFace_inj : Function.Injective backFace
  telescope_cap : ∀ i,
    (∑ j ∈ arcEdges i, scaledSectorArea D j) - (∑ f ∈ excisedFaces i, scaledFaceArea D f) =
      cross (scaledCenter D (D.boundary.owner (startIdx i)))
        (scaledCenter D (D.boundary.owner (ownerStep D (capFaces i + 1) (startIdx i)))) / 2

/-- **Direct `ooo` Pure-Angle Frontier Realization on `D`**:
every `(D.B, nCut, kSum)` in `Frontend.IntervalChecks.oooAngleFrontierRows` (or dominated
by one) is impossible on `D`. -/
theorem ooo_angle_frontier_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {nCut kSum : ℕ}
    (dec : OOOCapDecomposition D nCut kSum)
    {ncA ksA : ℕ} (hRow : (D.B, ncA, ksA) ∈ oooAngleFrontierRows)
    (hnc : ncA ≤ nCut) (hks : ksA ≤ kSum) (hdiff : nCut - ncA ≤ kSum - ksA) : False := by
  let cutU : Finset (Fin D.B) := Finset.univ.biUnion dec.arcEdges
  let ordE : Finset (Fin D.B) := Finset.univ \ cutU
  have hpart : (Finset.univ : Finset (Fin D.B)) = ordE ∪ cutU := by
    ext x; simp only [ordE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
    exact em' _
  have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
    induction t with
    | zero => simp [ownerStep, boundaryShift_zero]
    | succ m ih =>
      have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
        (Function.iterate_succ_apply' D.boundary.next m x).symm
      rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
  have harc_card (i : Fin nCut) : (dec.arcEdges i).card = dec.capFaces i + 1 := by
    rw [dec.arcEdges_eq i, Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      dsimp only at hab
      rw [hownerStep_eq, hownerStep_eq] at hab
      have hlt : dec.capFaces i + 1 ≤ D.B := by
        have hle : dec.capFaces i ≤ kSum :=
          calc dec.capFaces i ≤ ∑ j, dec.capFaces j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = kSum := dec.capFaces_sum
        have h1 : 1 ≤ nCut := by have := i.isLt; omega
        have := dec.cap_total_le; omega
      exact Fin.ext ((boundaryShift_eq_iff D (dec.startIdx i) (by omega) (by omega)).mp hab)
  have hcutU_card : cutU.card = kSum + nCut := by
    unfold cutU
    rw [Finset.card_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
    simp_rw [harc_card, Finset.sum_add_distrib, dec.capFaces_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hordE_card : ordE.card = D.B - kSum - nCut := by
    unfold ordE; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcutU_card]
    omega
  have hgap_le (m : Fin D.B) : scaledPolarGap D m ≤ 2 * Real.arcsin upperRadius := by
    have hb3 := (lemma_B3_scaled D hT.1 m).2
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 m).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next m)).2
    rw [alphaMax_Q0_eq] at h1 h2; linarith
  have harc_sum (i : Fin nCut) : (∑ j ∈ dec.arcEdges i, scaledPolarGap D j) =
      chainPolarSpan D (dec.capFaces i + 1) (dec.startIdx i) := by
    rw [dec.arcEdges_eq i, Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      dsimp only at hab
      rw [hownerStep_eq, hownerStep_eq] at hab
      have hlt : dec.capFaces i + 1 ≤ D.B := by
        have hle : dec.capFaces i ≤ kSum :=
          calc dec.capFaces i ≤ ∑ j, dec.capFaces j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            _ = kSum := dec.capFaces_sum
        have := i.isLt; have := dec.cap_total_le; omega
      exact Fin.ext ((boundaryShift_eq_iff D (dec.startIdx i) (by omega) (by omega)).mp hab)
  have hsum_le : (∑ j : Fin D.B, scaledPolarGap D j) ≤
      ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) := by
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left]
    have h1 : (∑ j ∈ ordE, scaledPolarGap D j) ≤
        ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
      calc
        _ ≤ ∑ _ ∈ ordE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => hgap_le j
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hordE_card]
    have h2 : (∑ j ∈ cutU, scaledPolarGap D j) ≤ (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) := by
      unfold cutU
      rw [Finset.sum_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
      calc
        _ ≤ ∑ _ : Fin nCut, (2 * Real.arcsin (1 / M0)) := Finset.sum_le_sum fun i _ => by
            rw [harc_sum i]; exact dec.cut_short i
        _ = _ := by simp
    linarith
  -- Monotonicity from `(ncA, ksA)` to `(nCut, kSum)`: since `β_0 < 4 α_0`, each extra cut
  -- replacing `2` ordinary edges decreases the angle upper bound (`β_0 - 4 α_0 < 0`).
  have hb0_lt_4a0 : 2 * Real.arcsin (1 / M0) < 4 * Real.arcsin upperRadius := by
    have h := halfBeta_lt_two_alpha; linarith
  have ha0_nn : 0 ≤ 2 * Real.arcsin upperRadius := by
    have := (scaledFootprintHalfAngle_mem D hT.1 ⟨0, by have := seven_le_boundary D; omega⟩).1
    have := (scaledFootprintHalfAngle_mem D hT.1 ⟨0, by have := seven_le_boundary D; omega⟩).2
    rw [alphaMax_Q0_eq] at this; linarith
  have hmon : ((D.B - kSum - nCut : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nCut : ℝ) * (2 * Real.arcsin (1 / M0)) ≤
      ((D.B - ksA - ncA : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (ncA : ℝ) * (2 * Real.arcsin (1 / M0)) := by
    have hord_diff : D.B - ksA - ncA = (D.B - kSum - nCut) + (kSum - ksA) + (nCut - ncA) := by
      have := dec.cap_total_le; omega
    have hnc_eq : (nCut : ℝ) = (ncA : ℝ) + ((nCut - ncA : ℕ) : ℝ) := by
      exact_mod_cast (show nCut = ncA + (nCut - ncA) by omega)
    have hks_ge : ((nCut - ncA : ℕ) : ℝ) ≤ ((kSum - ksA : ℕ) : ℝ) := by exact_mod_cast hdiff
    rw [hord_diff, hnc_eq]; push_cast
    nlinarith [hb0_lt_4a0, ha0_nn]
  exact ooo_angle_frontier_excluded D hT.1 hRow (hsum_le.trans hmon)

/-- Convexity of `v ↦ chordSlope * v + A_0 - cap_0(2 M_0² (1 - cos v))` on `[0, β_0]`
for any `v_0` with `capDeriv(2 M_0² (1 - cos v_0)) < 0`: the tangent lower bound holds
globally on `v ∈ [0, β_0]` AND beats the actual `OOO` cut chord contribution. -/
private theorem ooo_p0_cut_chord_lower {sA sB v v0 : ℝ}
    (hsA : M0 ≤ sA) (hsB : M0 ≤ sB)
    (hv0 : 0 < v) (hv_le : v ≤ 2 * Real.arcsin (1 / M0))
    (hv0_pos : 0 < v0) (hv0_le : v0 ≤ 2 * Real.arcsin (1 / M0))
    {z : ℝ} (hz_eq : z = (sA - sB) ^ 2 + 2 * sA * sB * (1 - Real.cos v)) (hz4 : z ≤ 4)
    (hz0_lo : 3 < 2 * M0 ^ 2 * (1 - Real.cos v0))
    (hz0_hi : 2 * M0 ^ 2 * (1 - Real.cos v0) < 4)
    (hcapD_neg : capDeriv (2 * M0 ^ 2 * (1 - Real.cos v0)) < 0) :
    let b0 := 2 * Real.arcsin (1 / M0)
    let chordSlope := M0 ^ 2 * Real.sin b0 / (2 * b0)
    let z0 := 2 * M0 ^ 2 * (1 - Real.cos v0)
    let eVal := chordSlope * v0 + A0 - capFn z0
    let eDer := chordSlope - 2 * M0 ^ 2 * Real.sin v0 * capDeriv z0
    eVal + eDer * (v - v0) ≤ (1 / 2) * sA * sB * Real.sin v + A0 - capFn z := by
  intro b0 chordSlope z0 eVal eDer
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hb0_pos : 0 < b0 := by
    dsimp only [b0]; have : 0 < 1 / M0 := div_pos one_pos hM0_pos
    have := Real.arcsin_pos.mpr this; linarith
  have hb0_lt_pi : b0 < Real.pi := by
    have hb := beta30Iv_contains.2
    have hlt : beta30Iv.hi < 2 * S := by decide +kernel
    have hdiv : (beta30Iv.hi : ℝ) / (S : ℝ) < ((2 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at hdiv
    dsimp only [b0]; linarith [Real.pi_gt_three]
  -- 1. Concavity of `sin` on `[0, b0]`: `sin v ≥ (sin b0 / b0) * v`, and `sA * sB ≥ M0²`.
  have hsin_conc : (Real.sin b0 / b0) * v ≤ Real.sin v := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
        Real.differentiable_sin.differentiableOn
        (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn)
      intro x hx
      rw [interior_Icc] at hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        Real.deriv_sin, Real.deriv_cos]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le]
    have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hbm : b0 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hb0_pos.le, hb0_lt_pi.le⟩
    have ht0 : 0 ≤ v / b0 := div_nonneg hv0.le hb0_pos.le
    have ht1 : 0 ≤ 1 - v / b0 := by rw [sub_nonneg, div_le_one hb0_pos]; exact hv_le
    have hcomb := hconc.2 h0m hbm ht1 ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, div_mul_cancel₀ _ hb0_pos.ne'] at hcomb
    have hring : v / b0 * Real.sin b0 = Real.sin b0 / b0 * v := by ring
    linarith
  have hM2_le : M0 ^ 2 ≤ sA * sB := by rw [_root_.sq]; exact mul_le_mul hsA hsB hM0_pos.le (by linarith)
  have hsin_nn : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0.le (hv_le.trans hb0_lt_pi.le)
  have hsec_ge : chordSlope * v ≤ (1 / 2) * sA * sB * Real.sin v := by
    have h1 : (1 / 2) * M0 ^ 2 * Real.sin v ≤ (1 / 2) * (sA * sB) * Real.sin v :=
      mul_le_mul_of_nonneg_right (by linarith) hsin_nn
    have h2 : chordSlope * v ≤ (1 / 2) * M0 ^ 2 * Real.sin v := by
      have hm := mul_le_mul_of_nonneg_left hsin_conc (by positivity : (0 : ℝ) ≤ (1 / 2) * M0 ^ 2)
      have hring : chordSlope * v = (1 / 2) * M0 ^ 2 * (Real.sin b0 / b0 * v) := by
        dsimp only [chordSlope]; ring
      linarith
    linarith
  -- 2. Concavity of `capFn` at `z0 ∈ (3, 4)` with `capDeriv z0 < 0` + `z ≥ 2 M0² (1 - cos v)`.
  have hz_nn : 0 ≤ z := by
    rw [hz_eq]; have h1 : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    nlinarith [sq_nonneg (sA - sB), mul_pos (by linarith : 0 < sA) (by linarith : 0 < sB)]
  have hcap_tan : capFn z ≤ capFn z0 + capDeriv z0 * (z - z0) :=
    capFn_le_tangent (by linarith) hz0_hi hz_nn hz4
  have hz_ge : 2 * M0 ^ 2 * (1 - Real.cos v) ≤ z := by
    rw [hz_eq]
    have h1 : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    have h2 : 2 * M0 ^ 2 * (1 - Real.cos v) ≤ 2 * (sA * sB) * (1 - Real.cos v) :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    linarith [sq_nonneg (sA - sB)]
  have hcap_le_v : capFn z ≤ capFn z0 + capDeriv z0 * (2 * M0 ^ 2 * (1 - Real.cos v) - z0) := by
    have hm := mul_le_mul_of_nonpos_left hz_ge hcapD_neg.le
    linarith
  -- 3. Convexity of `v ↦ 1 - cos v` on `[0, π/2]` (`cos v ≥ 0` on `[0, b0]` since `b0 < 1 < π/2`!):
  have h1mc_tan : (1 - Real.cos v0) + Real.sin v0 * (v - v0) ≤ 1 - Real.cos v := by
    have hb0_halfPi : b0 < Real.pi / 2 := by
      have hb := beta30Iv_contains.2
      have hlt : 2 * beta30Iv.hi < piLo := by decide +kernel
      have hpi : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
      have hdiv : ((2 * beta30Iv.hi : Int) : ℝ) / (S : ℝ) < (piLo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_assoc] at hdiv
      dsimp only [b0]; linarith
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t => 1 - Real.cos t) := by
      apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop)
      · have hd : deriv (fun t => 1 - Real.cos t) = Real.sin := by
          funext t; exact ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring) |>.deriv
        rw [hd]; exact Real.differentiable_sin.differentiableOn
      · intro x hx; rw [interior_Icc] at hx
        have hd : deriv (fun t => 1 - Real.cos t) = Real.sin := by
          funext t; exact ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring) |>.deriv
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd, Real.deriv_sin]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    exact convex_tangent_le hconv ⟨hv0_pos, hv0_le.trans_lt hb0_halfPi⟩
      (((hasDerivAt_const v0 (1 : ℝ)).sub (Real.hasDerivAt_cos v0)).congr_deriv (by ring))
      ⟨hv0.le, (hv_le.trans_lt hb0_halfPi).le⟩
  have hcap_lin : capFn z ≤ capFn z0 + 2 * M0 ^ 2 * Real.sin v0 * capDeriv z0 * (v - v0) := by
    have hdiff : 2 * M0 ^ 2 * Real.sin v0 * (v - v0) ≤ 2 * M0 ^ 2 * (1 - Real.cos v) - z0 := by
      dsimp only [z0]; nlinarith [sq_nonneg M0]
    have hm := mul_le_mul_of_nonpos_left hdiff hcapD_neg.le
    linarith
  dsimp only [eVal, eDer]; linarith

/-- **Direct `ooo` `p = 0` Convex Cut-Chord Area Realization on `D`**:
connects `OOOCapDecomposition D nCut kSum` directly into `Frontend.IntervalChecks.checkOOOP0AreaRows_ok`
(all `10` rows across `B ∈ {16, 17, 18}`), certifying `False` on `D`. -/
theorem ooo_p0_area_row_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) {nCut kSum : ℕ}
    (dec : OOOCapDecomposition D nCut kSum)
    {tauN vN gN gD : Int}
    (hRow : (D.B, nCut, kSum, tauN, vN, gN, gD) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooP0AreaRows) : False := by
  have hchk := checkOOOP0AreaRows_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOP0AreaRows at hchk
  set m2 := FixedIv.sq m30Iv
  cases hinv : FixedIv.inv m2 with
  | none => simp [m2, hinv] at hchk
  | some invM2 =>
    cases hrt : fastSqrt (FixedIv.sub FixedIv.one invM2) with
    | none => simp [m2, hinv, hrt] at hchk
    | some rt =>
      cases htwoM : FixedIv.div (FixedIv.ofInt 2) m30Iv with
      | none => simp [m2, hinv, hrt, htwoM] at hchk
      | some twoM =>
        set sinBetaIv := FixedIv.mul twoM rt
        cases hcs : FixedIv.div (FixedIv.mul m2 sinBetaIv) (FixedIv.scaleInt 2 beta30Iv) with
        | none => simp [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hchk
        | some chordSlopeIv =>
          simp only [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hchk
          have hrowOk := List.all_eq_true.mp hchk (D.B, nCut, kSum, tauN, vN, gN, gD) hRow
          unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOP0AreaRow at hrowOk
          have hnotB : ¬ (D.B < kSum + nCut) := not_lt.mpr dec.cap_total_le
          simp only [hnotB, ↓reduceIte] at hrowOk
          set tauIv := FixedIv.ofFrac tauN 1000000000
          set vIv := FixedIv.ofFrac vN 1000000000
          cases hown : ownerFnIv q30Iv tauIv with
          | none => simp [tauIv, hown] at hrowOk
          | some q4 =>
            rcases q4 with ⟨fIv, lpIv, hVal, hpVal⟩
            simp only [tauIv, hown] at hrowOk
            set zIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sub FixedIv.one (FixedIv.cos vIv)))
            by_cases hzbad : zIv.lo ≤ 3 * S || 4 * S ≤ zIv.hi
            · simp [zIv, vIv, hzbad] at hrowOk
            simp only [zIv, vIv, hzbad, Bool.false_eq_true, ↓reduceIte] at hrowOk
            cases hcvd : capValDerIv zIv with
            | none => simp [zIv, vIv, hcvd] at hrowOk
            | some vd =>
              rcases vd with ⟨capV, capD⟩
              simp only [zIv, vIv, hcvd] at hrowOk
              by_cases hcapD_bad : 0 ≤ capD.hi
              · simp [hcapD_bad] at hrowOk
              simp only [hcapD_bad, ↓reduceIte] at hrowOk
              set eValIv := FixedIv.sub (FixedIv.add (FixedIv.mul chordSlopeIv vIv) a0Iv) capV
              set eDerIv := FixedIv.sub chordSlopeIv
                (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.mul (FixedIv.sin vIv) capD)))
              set cLo := min hpVal.lo eDerIv.lo
              by_cases hcbad : cLo ≤ 0
              · simp [cLo, eDerIv, hcbad] at hrowOk
              simp only [cLo, eDerIv, eValIv, hcbad, ↓reduceIte, decide_eq_true_eq] at hrowOk
              -- Prove `chordSlopeIv.Contains (M0^2 * sin b0 / (2 * b0))`:
              have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
              have hm2C : m2.Contains (M0 ^ 2) := FixedIv.sq_contains m30Iv_contains
              have hinvC := (FixedIv.inv_contains hinv hm2C).1
              have h1mC : (FixedIv.sub FixedIv.one invM2).Contains (1 - (1 / M0) ^ 2) := by
                have h := FixedIv.sub_contains FixedIv.one_contains hinvC
                convert h using 1; field_simp [hM0_pos.ne']
              have hrtC := (fastSqrt_contains hrt h1mC).1
              have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
                simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
              have htwoMC := (FixedIv.div_contains htwoM h2C m30Iv_contains).1
              have hsinBeta_eq : Real.sin (2 * Real.arcsin (1 / M0)) =
                  (2 / M0) * Real.sqrt (1 - (1 / M0) ^ 2) := by
                rw [Real.sin_two_mul, Real.sin_arcsin (by linarith [div_pos one_pos hM0_pos])
                  (by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]), Real.cos_arcsin]
                ring
              have hsinBetaC : sinBetaIv.Contains (Real.sin (2 * Real.arcsin (1 / M0))) := by
                rw [hsinBeta_eq]; exact FixedIv.mul_contains htwoMC hrtC
              have h2bC : (FixedIv.scaleInt 2 beta30Iv).Contains (2 * (2 * Real.arcsin (1 / M0))) := by
                simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 beta30Iv_contains
              have hcsC : chordSlopeIv.Contains (M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) /
                  (2 * (2 * Real.arcsin (1 / M0)))) :=
                (FixedIv.div_contains hcs (FixedIv.mul_contains hm2C hsinBetaC) h2bC).1
              -- Concrete range facts for `(tau, v, gN, gD)` across the 10 rows:
              have hrowParams : 0 < tauN ∧ tauN < 435000000 ∧ 0 < vN ∧ vN < 565000000 ∧ 0 < gN ∧ 0 < gD := by
                simp only [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooP0AreaRows, List.mem_cons, List.not_mem_nil,
                  or_false, Prod.mk.injEq] at hRow
                rcases hRow with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
                  ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
                  ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
                  ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
                  ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ <;> decide
              set tauV : ℝ := (tauN : ℝ) / 1000000000
              set vV : ℝ := (vN : ℝ) / 1000000000
              have htauC : tauIv.Contains tauV := FixedIv.ofFrac_contains (by decide)
              have hvC : vIv.Contains vV := FixedIv.ofFrac_contains (by decide)
              have htau_pos : 0 < tauV := by dsimp [tauV]; exact div_pos (by exact_mod_cast hrowParams.1) (by norm_num)
              have htau_lt : tauV < 2 * Real.arcsin upperRadius := by
                have h2a := alpha30Iv_contains.1
                have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
                have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
                have ht : tauV < 435 / 1000 := by
                  dsimp [tauV]; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
                  exact_mod_cast (show tauN * 1000 < 435 * 1000000000 by omega)
                linarith
              have hv_pos : 0 < vV := by dsimp [vV]; exact div_pos (by exact_mod_cast hrowParams.2.2.1) (by norm_num)
              have hv_le : vV ≤ 2 * Real.arcsin (1 / M0) := by
                have hb := beta30Iv_contains.1
                have hlt : 565 * S < 1000 * beta30Iv.lo := by decide +kernel
                have hdiv : ((565 * S : Int) : ℝ) / (S : ℝ) < ((1000 * beta30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
                have hv' : vV < 565 / 1000 := by
                  dsimp [vV]; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
                  exact_mod_cast (show vN * 1000 < 565 * 1000000000 by omega)
                linarith
              obtain ⟨_, _, hhC, hhpC, _⟩ := ownerFnIv_sound hown htauC
              set z0 := 2 * M0 ^ 2 * (1 - Real.cos vV)
              have hzC : zIv.Contains z0 := by
                have h := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hm2C
                  (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hvC)))
                dsimp only [zIv, z0, m2] at h ⊢
                convert h using 1; norm_num; ring
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hzbad
              have hz0_lo : 3 < z0 := by
                have h1 : ((3 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hzbad.1) S_pos_real
                push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at h1; exact h1.trans_le hzC.1
              have hz0_hi : z0 < 4 := by
                have h1 : (zIv.hi : ℝ) / (S : ℝ) < ((4 * S : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hzbad.2) S_pos_real
                push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at h1; exact hzC.2.trans_lt h1
              obtain ⟨hcapVC, hcapDC, _, _⟩ := capValDerIv_sound hcvd hzC
              have hcapD_neg : capDeriv z0 < 0 := by
                have hneg : capD.hi < 0 := Int.lt_of_not_ge hcapD_bad
                have h1 : (capD.hi : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) S_pos_real
                exact hcapDC.2.trans_lt h1
              set chordSlope := M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) / (2 * (2 * Real.arcsin (1 / M0)))
              set eVal := chordSlope * vV + A0 - capFn z0
              set eDer := chordSlope - 2 * M0 ^ 2 * Real.sin vV * capDeriv z0
              have heValC : eValIv.Contains eVal :=
                FixedIv.sub_contains (FixedIv.add_contains (FixedIv.mul_contains hcsC hvC) a0Iv_contains) hcapVC
              have heDerC : eDerIv.Contains eDer := by
                have h := FixedIv.sub_contains hcsC
                  (FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hm2C
                    (FixedIv.mul_contains (FixedIv.sin_contains hvC) hcapDC)))
                dsimp only [eDerIv, eDer, m2] at h ⊢
                convert h using 1; norm_num; ring
              set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
              have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                  (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2)) := by
                have h1 : (cLo : ℝ) / (S : ℝ) ≤ (hpVal.lo : ℝ) / (S : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast min_le_left hpVal.lo eDerIv.lo) S_pos_real.le
                have hring : (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                    (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2)) =
                    (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                    (radialLogDeriv upperRadius (tauV / 2) * Real.sin tauV + Real.cos tauV) := by ring
                rw [hring]; exact h1.trans hhpC.1
              have hc_le_eDer : cVal ≤ eDer := by
                have h1 : (cLo : ℝ) / (S : ℝ) ≤ (eDerIv.lo : ℝ) / (S : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast min_le_right hpVal.lo eDerIv.lo) S_pos_real.le
                exact h1.trans heDerC.1
              -- Now lower-bound `totalFaceArea D` using the `nOrd` ordinary sectors + `nCut` `OOO` cuts.
              let cutU : Finset (Fin D.B) := Finset.univ.biUnion dec.arcEdges
              let ordE : Finset (Fin D.B) := Finset.univ \ cutU
              let E_all : Finset D.Face :=
                (Finset.univ.biUnion dec.excisedFaces) ∪ (Finset.univ.image dec.backFace)
              have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
                induction t with
                | zero => simp [ownerStep, boundaryShift_zero]
                | succ m ih =>
                  have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
                    (Function.iterate_succ_apply' D.boundary.next m x).symm
                  rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
              have harc_card (i : Fin nCut) : (dec.arcEdges i).card = dec.capFaces i + 1 := by
                rw [dec.arcEdges_eq i, Finset.card_image_of_injOn]
                · simp
                · intro a _ b _ hab
                  dsimp only at hab
                  rw [hownerStep_eq, hownerStep_eq] at hab
                  have hle : dec.capFaces i ≤ kSum :=
                    calc dec.capFaces i ≤ ∑ j, dec.capFaces j :=
                          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      _ = kSum := dec.capFaces_sum
                  have := i.isLt; have := dec.cap_total_le
                  exact Fin.ext ((boundaryShift_eq_iff D (dec.startIdx i) (by omega) (by omega)).mp hab)
              have hcutU_card : cutU.card = kSum + nCut := by
                unfold cutU
                rw [Finset.card_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
                simp_rw [harc_card, Finset.sum_add_distrib, dec.capFaces_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              have hordE_card : ordE.card = D.B - kSum - nCut := by
                unfold ordE; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcutU_card]
                omega
              have hE_disj : Disjoint (Finset.univ.biUnion dec.excisedFaces) (Finset.univ.image dec.backFace) := by
                rw [Finset.disjoint_left]
                intro f hf1 hf2
                obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf1
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf2
                exact dec.backFace_not_excised i j hfj
              have hE_card : E_all.card = kSum + nCut := by
                unfold E_all
                rw [Finset.card_union_of_disjoint hE_disj,
                  Finset.card_biUnion (fun i _ j _ hij => dec.excisedFaces_disj hij),
                  Finset.card_image_of_injective _ dec.backFace_inj]
                simp_rw [dec.excisedFaces_card, dec.capFaces_sum, Finset.card_univ, Fintype.card_fin]
              -- Sum `scaledFaceArea D f / U² ≤ A0` on `Finset.univ \ E_all` (`58 - B - kSum - nCut` faces):
              have hF_card : (Finset.univ \ E_all : Finset D.Face).card = 58 - D.B - kSum - nCut := by
                have heul := face_count_euler D
                have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hE_card]
                have := dec.cap_total_le; omega
              have hrest_le : (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) / upperRadius ^ 2 ≤
                  ((58 - D.B - kSum - nCut : ℕ) : ℝ) * A0 := by
                rw [Finset.sum_div]
                calc
                  _ ≤ ∑ _ ∈ Finset.univ \ E_all, A0 :=
                        Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hF_card]
              have hsec_eq_face : (∑ j : Fin D.B, scaledSectorArea D j) =
                  (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) +
                  (∑ i : Fin nCut, ∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) +
                  (∑ i : Fin nCut, scaledFaceArea D (dec.backFace i)) := by
                rw [← lemma_B5_area_telescoping D]
                have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ E_all) ∪ E_all := by
                  ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
                  exact em' _
                conv_lhs => rw [hpartF, Finset.sum_union disjoint_sdiff_self_left]
                unfold E_all
                rw [Finset.sum_union hE_disj, Finset.sum_biUnion (fun i _ j _ hij => dec.excisedFaces_disj hij),
                  Finset.sum_image (fun a _ b _ h => dec.backFace_inj h), add_assoc]
              have hpart_B : (Finset.univ : Finset (Fin D.B)) = ordE ∪ cutU := by
                ext x; simp only [ordE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
                exact em' _
              have hord_lower : (∑ j ∈ ordE, (threeEdgeH upperRadius tauV -
                  ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                    (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * tauV +
                  cVal * scaledPolarGap D j)) ≤ (∑ j ∈ ordE, scaledSectorArea D j) / upperRadius ^ 2 := by
                rw [Finset.sum_div]
                refine Finset.sum_le_sum fun j _ => ?_
                have hd_pos := (lemma_B4_ccw_order D hT.1).2.2.1 j
                have hd_le : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
                  have hb3 := (lemma_B3_scaled D hT.1 j).2
                  have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
                  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
                  rw [alphaMax_Q0_eq] at h1 h2; linarith
                have htan := convex_tangent_le threeEdgeH_convexOn ⟨htau_pos, htau_lt⟩
                  (DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.hasDerivAt_threeEdgeH upperRadius_pos.ne' (by
                    have hsin : Real.sin (tauV / 2) < upperRadius := by
                      have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
                        (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two _) (by linarith : tauV / 2 < Real.arcsin upperRadius)
                      rwa [Real.sin_arcsin (by linarith [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
                    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
                      (by linarith [Real.arcsin_le_pi_div_two upperRadius])
                    nlinarith))
                  ⟨hd_pos.le, hd_le⟩
                have hsec := threeEdgeH_le_scaledSectorArea D hT.1 j
                have hmono_c : cVal * scaledPolarGap D j ≤
                    ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                      (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * scaledPolarGap D j :=
                  mul_le_mul_of_nonneg_right hc_le_hp hd_pos.le
                linarith
              have harc_sum (i : Fin nCut) : (∑ j ∈ dec.arcEdges i, scaledPolarGap D j) =
                  chainPolarSpan D (dec.capFaces i + 1) (dec.startIdx i) := by
                rw [dec.arcEdges_eq i, Finset.sum_image]
                · rfl
                · intro a _ b _ hab
                  dsimp only at hab
                  rw [hownerStep_eq, hownerStep_eq] at hab
                  have hle : dec.capFaces i ≤ kSum :=
                    calc dec.capFaces i ≤ ∑ j, dec.capFaces j :=
                          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      _ = kSum := dec.capFaces_sum
                  have := i.isLt; have := dec.cap_total_le
                  exact Fin.ext ((boundaryShift_eq_iff D (dec.startIdx i) (by omega) (by omega)).mp hab)
              have hcut_lower : (∑ i : Fin nCut, (eVal - eDer * vV + cVal * (∑ j ∈ dec.arcEdges i, scaledPolarGap D j))) ≤
                  ((∑ j ∈ cutU, scaledSectorArea D j) -
                    (∑ i : Fin nCut, ∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) -
                    (∑ i : Fin nCut, scaledFaceArea D (dec.backFace i))) / upperRadius ^ 2 +
                    (nCut : ℝ) * A0 := by
                have hcut_split : (∑ j ∈ cutU, scaledSectorArea D j) =
                    ∑ i : Fin nCut, ∑ j ∈ dec.arcEdges i, scaledSectorArea D j :=
                  Finset.sum_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)
                rw [hcut_split, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div,
                  show (nCut : ℝ) * A0 = ∑ _ : Fin nCut, A0 by simp, ← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun i _ => ?_
                have htel := dec.telescope_cap i
                rw [htel, harc_sum i]
                set v_i := chainPolarSpan D (dec.capFaces i + 1) (dec.startIdx i)
                set p_i := scaledCenter D (D.boundary.owner (dec.startIdx i))
                set q_i := scaledCenter D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i)))
                have hleB : dec.capFaces i + 1 ≤ D.B := by
                  have hle : dec.capFaces i ≤ kSum :=
                    calc dec.capFaces i ≤ ∑ j, dec.capFaces j :=
                          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      _ = kSum := dec.capFaces_sum
                  have := i.isLt; have := dec.cap_total_le; omega
                have hid := chainPolarSpan_angle_identity D hT.1 (dec.startIdx i) hleB
                have hv_pos_i : 0 < v_i := by
                  unfold v_i chainPolarSpan
                  exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
                    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                have hv_le_i : v_i ≤ 2 * Real.arcsin (1 / M0) := dec.cut_short i
                have hb0_lt_pi : 2 * Real.arcsin (1 / M0) < Real.pi := by
                  have hb := beta30Iv_contains.2
                  have hlt : beta30Iv.hi < 2 * S := by decide +kernel
                  have hdiv : (beta30Iv.hi : ℝ) / (S : ℝ) < ((2 * S : Int) : ℝ) / (S : ℝ) :=
                    div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                  push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at hdiv
                  linarith [Real.pi_gt_three]
                have hang_eq : angle p_i q_i = v_i := by
                  have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
                have hcr_eq : cross p_i q_i / 2 / upperRadius ^ 2 =
                    (1 / 2) * scaledNormRadius D (D.boundary.owner (dec.startIdx i)) *
                      scaledNormRadius D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))) *
                      Real.sin v_i := by
                  rw [hid.2.2.2.1]; dsimp only [scaledNormRadius]
                  field_simp [upperRadius_pos.ne']; ring
                have hback_le : scaledFaceArea D (dec.backFace i) / upperRadius ^ 2 ≤
                    capFn (sqDist p_i q_i / upperRadius ^ 2) :=
                  scaledFaceArea_div_U_sq_le_capFn D hT.1 (dec.backFace i) (dec.cut_adj i).1
                    (dec.backFace_left i) (dec.backFace_right i)
                have hsq_eq : sqDist p_i q_i / upperRadius ^ 2 =
                    (scaledNormRadius D (D.boundary.owner (dec.startIdx i)) -
                      scaledNormRadius D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i)))) ^ 2 +
                    2 * scaledNormRadius D (D.boundary.owner (dec.startIdx i)) *
                      scaledNormRadius D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))) *
                      (1 - Real.cos v_i) := by
                  rw [sqDist_div_U_sq_eq_chordSq, hang_eq, chordSq_eq_cos]
                  dsimp only [p_i, q_i, scaledNormRadius]; ring
                have hz4_i : sqDist p_i q_i / upperRadius ^ 2 ≤ 4 := by
                  rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]
                  exact (scaled_voronoiAdjacent_sqDist_lt D hT.1 (dec.cut_adj i)).le
                have hcut_lb := ooo_p0_cut_chord_lower
                  (lemma_B1_radial_band D hT.1 (dec.startIdx i)).1.le
                  (lemma_B1_radial_band D hT.1 (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))).1.le
                  hv_pos_i hv_le_i hv_pos hv_le hsq_eq hz4_i hz0_lo hz0_hi hcapD_neg
                have hc_mono : cVal * v_i ≤ eDer * v_i := mul_le_mul_of_nonneg_right hc_le_eDer hv_pos_i.le
                rw [sub_div, hcr_eq]; linarith
              -- Combine `hord_lower`, `hcut_lower`, `hrest_le` and contradict `hrowOk`.
              have hsum_gap : (∑ j ∈ ordE, scaledPolarGap D j) +
                  (∑ i : Fin nCut, ∑ j ∈ dec.arcEdges i, scaledPolarGap D j) = 2 * Real.pi := by
                rw [← Finset.sum_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij),
                  ← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B, (lemma_B4_ccw_order D hT.1).2.2.2]
              have hsum_sec : (∑ j ∈ ordE, scaledSectorArea D j) + (∑ j ∈ cutU, scaledSectorArea D j) =
                  ∑ j : Fin D.B, scaledSectorArea D j := by
                rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B]
              have hgeom_upper : ((D.B - kSum - nCut : ℕ) : ℝ) *
                    (threeEdgeH upperRadius tauV -
                      ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                        (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * tauV) +
                  (nCut : ℝ) * (eVal - eDer * vV) + cVal * (2 * Real.pi) ≤
                  ((58 - D.B - kSum : ℕ) : ℝ) * A0 := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hordE_card,
                  ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin] at hord_lower hcut_lower
                have hadd := add_le_add hord_lower hcut_lower
                have hmul2pi : cVal * (∑ j ∈ ordE, scaledPolarGap D j) +
                    cVal * (∑ i : Fin nCut, ∑ j ∈ dec.arcEdges i, scaledPolarGap D j) = cVal * (2 * Real.pi) := by
                  rw [← mul_add, hsum_gap]
                have hf_eq : ((58 - D.B - kSum - nCut : ℕ) : ℝ) * A0 + (nCut : ℝ) * A0 =
                    ((58 - D.B - kSum : ℕ) : ℝ) * A0 := by
                  have hB19 : D.B ≤ 19 := by
                    have hB := hT.2.2.2.2 hm30
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
                    rcases hB with h | h | h | h | h <;> omega
                  have hnat : (58 - D.B - kSum - nCut) + nCut = 58 - D.B - kSum := by
                    have := dec.cap_total_le; omega
                  have hcast : ((58 - D.B - kSum - nCut : ℕ) : ℝ) + (nCut : ℝ) =
                      ((58 - D.B - kSum : ℕ) : ℝ) := by exact_mod_cast hnat
                  rw [← add_mul, hcast]
                have hrhs_eq : (∑ j ∈ ordE, scaledSectorArea D j) / upperRadius ^ 2 +
                    (((∑ j ∈ cutU, scaledSectorArea D j) -
                      (∑ i : Fin nCut, ∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) -
                      (∑ i : Fin nCut, scaledFaceArea D (dec.backFace i))) / upperRadius ^ 2 + (nCut : ℝ) * A0) =
                    (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) / upperRadius ^ 2 + (nCut : ℝ) * A0 := by
                  have hdiff : (∑ j ∈ ordE, scaledSectorArea D j) +
                      ((∑ j ∈ cutU, scaledSectorArea D j) -
                        (∑ i : Fin nCut, ∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) -
                        (∑ i : Fin nCut, scaledFaceArea D (dec.backFace i))) =
                      ∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f := by linarith [hsum_sec, hsec_eq_face]
                  rw [← add_assoc, ← add_div, hdiff]
                linarith [hadd, hmul2pi, hrhs_eq, hrest_le, hf_eq]
              -- Compare `hgeom_upper` with the `FixedIv` strictly positive lower bound from `hrowOk`:
              have hhpC' : hpVal.Contains ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                  (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) := by
                convert hhpC using 1; ring
              have htOrdC : (FixedIv.scaleInt ((D.B - kSum - nCut : ℕ) : Int)
                  (FixedIv.sub hVal (FixedIv.mul hpVal tauIv))).Contains
                  (((D.B - kSum - nCut : ℕ) : ℝ) *
                    (threeEdgeH upperRadius tauV -
                      ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                        (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * tauV)) := by
                simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains ((D.B - kSum - nCut : ℕ) : Int)
                  (FixedIv.sub_contains hhC (FixedIv.mul_contains hhpC' htauC))
              have htCutC : (FixedIv.scaleInt (nCut : Int)
                  (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))).Contains
                  ((nCut : ℝ) * (eVal - eDer * vV)) := by
                simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (nCut : Int)
                  (FixedIv.sub_contains heValC (FixedIv.mul_contains heDerC hvC))
              have h2piC : (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)).Contains (2 * Real.pi * cVal) :=
                FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo)
              have hlowC := FixedIv.add_contains (FixedIv.add_contains htOrdC htCutC) h2piC
              have hfRemC : (FixedIv.scaleInt ((58 - D.B - kSum : ℕ) : Int) a0Iv).Contains
                  (((58 - D.B - kSum : ℕ) : ℝ) * A0) := by
                simpa only [Int.cast_natCast] using
                  FixedIv.scaleInt_contains ((58 - D.B - kSum : ℕ) : Int) a0Iv_contains
              have hgapC := FixedIv.sub_contains hlowC hfRemC
              have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
                FixedIv.ofFrac_contains (by omega)
              have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
                div_pos (by exact_mod_cast hrowParams.2.2.2.2.1) (by exact_mod_cast hrowParams.2.2.2.2.2)
              have hlt : ((FixedIv.ofFrac gN gD).hi : ℝ) / (S : ℝ) <
                  ((FixedIv.sub (FixedIv.add (FixedIv.add
                    (FixedIv.scaleInt ((D.B - kSum - nCut : ℕ) : Int) (FixedIv.sub hVal (FixedIv.mul hpVal tauIv)))
                    (FixedIv.scaleInt (nCut : Int) (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))))
                    (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)))
                    (FixedIv.scaleInt ((58 - D.B - kSum : ℕ) : Int) a0Iv)).lo : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (by exact_mod_cast hrowOk) S_pos_real
              have hstrict : (0 : ℝ) <
                  (((D.B - kSum - nCut : ℕ) : ℝ) *
                      (threeEdgeH upperRadius tauV -
                        ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                          (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * tauV) +
                    (nCut : ℝ) * (eVal - eDer * vV) + 2 * Real.pi * cVal) -
                  ((58 - D.B - kSum : ℕ) : ℝ) * A0 :=
                lt_of_lt_of_le (lt_of_lt_of_le hg_pos hgC.2) (hlt.le.trans hgapC.1)
              linarith

/-- **Complete `ooo` Whitelist Theorem Directly on `D`** (`B ∈ {15, 16, 17, 18}`):
combining `ooo_angle_frontier_excluded_on_cover`, `ooo_p0_area_row_excluded_on_cover`,
and `Frontend.IntervalChecks.checkOOOFrontierComplete_ok`, every non-empty `OOO`
decomposition `dec: OOOCapDecomposition D nCut kSum` (`1 ≤ nCut ≤ kSum`) satisfies
`(D.B, nCut, kSum) ∈ Frontend.IntervalChecks.oooWhitelist`. -/
theorem ooo_whitelist_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB_le : D.B ≤ 18)
    {nCut kSum : ℕ} (hnc1 : 1 ≤ nCut) (dec : OOOCapDecomposition D nCut kSum) :
    (D.B, nCut, kSum) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist := by
  have hks_ge : nCut ≤ kSum := by
    rw [← dec.capFaces_sum]
    calc nCut = ∑ _ : Fin nCut, 1 := by simp
      _ ≤ ∑ i : Fin nCut, dec.capFaces i := Finset.sum_le_sum fun i _ => dec.capFaces_pos i
  have hB_in : D.B ∈ ([15, 16, 17, 18] : List Nat) := by
    have hB := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h | h | h <;> simp [h] ; omega
  have hnc_lt : nCut - 1 < D.B / 2 := by have := dec.cap_total_le; omega
  have hnc_eq : nCut - 1 + 1 = nCut := by omega
  have hks_lt : kSum < D.B - (nCut - 1 + 1) + 1 := by have := dec.cap_total_le; omega
  have hcomp := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOFrontierComplete_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkOOOFrontierComplete at hcomp
  have h1 := List.all_eq_true.mp hcomp D.B hB_in
  have h2 := List.all_eq_true.mp h1 (nCut - 1) (List.mem_range.mpr hnc_lt)
  have h3 := List.all_eq_true.mp h2 kSum (List.mem_range.mpr hks_lt)
  simp only [hnc_eq, show ¬ kSum < nCut by omega, ↓reduceIte] at h3
  by_cases hwl : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist.contains (D.B, nCut, kSum)
  · exact List.contains_iff_mem.mp hwl
  simp only [hwl, Bool.false_eq_true, ↓reduceIte] at h3
  by_cases hp0 : (DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooP0AreaRows.map fun (B, nc, ks, _, _, _, _) => (B, nc, ks)).contains
      (D.B, nCut, kSum)
  · exfalso
    have hmem := List.contains_iff_mem.mp hp0
    rw [List.mem_map] at hmem
    obtain ⟨⟨B', nc', ks', tN, vN, gN, gD⟩, hrow, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ooo_p0_area_row_excluded_on_cover D hT hm30 dec hrow
  simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h3
  exfalso
  obtain ⟨⟨B0, ncA, ksA⟩, hrowA, hdom⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨⟨rfl, hncA⟩, hdiff⟩, hksA⟩
  exact ooo_angle_frontier_excluded_on_cover D hT dec hrowA hncA hksA hdiff

end

/-! #### Pure-Kernel `B = 19, e_1 ≥ 3` Impossibility Check -/

def checkB19EGe3NegBool : Bool :=
  ([3, 4, 5, 6, 7, 8, 9] : List Nat).all fun e =>
    checkOuterDeficitRow 19 e 214 100 360 100 360 1000 525 1000 (-1) 20

private theorem checkB19EGe3Neg_ok : checkB19EGe3NegBool = true := by
  decide +kernel

noncomputable section

/-- **Direct `B = 19, e_1 ≥ 3` Impossibility on `D`**:
reusing `innerAreaDeficit_le_of_checkOuterDeficitRow` with the certified single-tangent
witness `(zr = 214/100, zc = 360/100, d0 = 360/1000, d1 = 525/1000)` proves
`innerAreaDeficit D ≤ (-1/20) * D.rho² < 0` for all `3 ≤ singleEarCount D` on `B = 19`,
hence `singleEarCount D ≤ 2` unconditionally for any clean single-ear layout on `B = 19`. -/
theorem b19_clean_singleEarCount_le_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19)
    (hClean : CleanSingleEarLayout D) : singleEarCount D ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hle9 : singleEarCount D ≤ 9 := by
    have h2e := hClean.1
    have hcard_le : (oooBoundaryEdges D).card ≤ D.B := by
      have h := Finset.card_le_univ (oooBoundaryEdges D)
      simpa only [Fintype.card_fin] using h
    have he2 : 2 * singleEarCount D ≤ D.B := by
      have hle_ooo := ear_cap_edges_le_ooo D
      omega
    omega
  have he_in : singleEarCount D ∈ ([3, 4, 5, 6, 7, 8, 9] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hchk := List.all_eq_true.mp checkB19EGe3Neg_ok (singleEarCount D) he_in
  have hle := innerAreaDeficit_le_of_checkOuterDeficitRow D hT hClean hchk hB19 rfl
  simp only [hm30, show (30 : ℕ) ≠ 29 by decide, ↓reduceIte, sub_zero] at hle
  have hnn := innerAreaDeficit_nonneg D
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  norm_num at hle
  nlinarith

end

/-! ### Section 6: `angle_dlen4`, `short_sep`, and Unconditional `maxFanDegree D ≤ gReqByB D.B` -/

/-- Pure-kernel 16-subinterval monotonicity grid certifying `ρ(π - 11 α_0 - u) * sin u > 2`
for all `u ∈ [π - 12 α_0, arcsin(2 / M_0)] ⊆ [503/1000, 592/1000]`, plus `n ≤ 11` pure angle. -/
def checkAngleDlen4GridBool : Bool :=
  let piM12 := FixedIv.sub FixedIv.pi (FixedIv.scaleInt 12 alpha30Iv)
  let piM11 := FixedIv.sub FixedIv.pi (FixedIv.scaleInt 11 alpha30Iv)
  let domOk :=
    (FixedIv.ofFrac 503 1000).hi < piM12.lo &&
    asin2MIv.hi < (FixedIv.ofFrac 592 1000).lo &&
    (FixedIv.add (FixedIv.scaleInt 22 alpha30Iv) (FixedIv.scaleInt 2 asin2MIv)).hi < FixedIv.twoPi.lo
  let gridOk := (List.range 16).all fun i =>
    let aIv := FixedIv.ofFrac (5030 * 16 + (i : Int) * 890) (10000 * 16)
    let bIv := FixedIv.ofFrac (5030 * 16 + ((i + 1 : Nat) : Int) * 890) (10000 * 16)
    let tIv := FixedIv.sub piM11 bIv
    if tIv.lo ≤ 0 || alpha30Iv.lo ≤ tIv.hi then false
    else
      match evalFastRhoIv tIv with
      | none => false
      | some rIv => (FixedIv.ofInt 2).hi < (FixedIv.mul rIv (FixedIv.sin aIv)).lo
  domOk && gridOk

private theorem checkAngleDlen4Grid_ok : checkAngleDlen4GridBool = true := by
  decide +kernel

/-- Pure-kernel check that `ellMValDerIv` has derivative lower bound `> 12` at
the four tangent points used in `checkB16TwoLeavesAndB17_ok`. -/
def checkEllMDerivGt12Bool : Bool :=
  ([1146304821, 1148834294, 1179091236, 1160390639] : List Int).all fun num =>
    match DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv (FixedIv.ofFrac num 1000000000) with
    | some (_, dp) => 12 * S < dp.lo
    | none => false

private theorem checkEllMDerivGt12_ok : checkEllMDerivGt12Bool = true := by
  decide +kernel

noncomputable section

private theorem scaleNat_contains (n : ℕ) {a : FixedIv} {x : ℝ} (ha : a.Contains x) :
    (FixedIv.scaleInt (n : Int) a).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) ha

private theorem fixedIv_lt_of_hi_lt_lo {a b : FixedIv} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hlt : a.hi < b.lo) : x < y := by
  have hdiv : (a.hi : ℝ) / (S : ℝ) < (b.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  exact lt_of_le_of_lt ha.2 (hdiv.trans_le hb.1)

private theorem sin_71_125_gt : (537 / 1000 : ℝ) < Real.sin (71 / 125) := by
  have h1 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))).1
  have hlt : 537 * S < 1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo := by decide +kernel
  have hdiv : ((537 * S : Int) : ℝ) / (S : ℝ) < ((1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo : Int) : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith

private theorem finset_card4_sum {α : Type*} [DecidableEq α] (a b c d : α) (f : α → ℝ)
    (hcard : ({a, b, c, d} : Finset α).card = 4) :
    (∑ x ∈ ({a, b, c, d} : Finset α), f x) = f a + f b + f c + f d := by
  have hab : a ≠ b := by
    rintro rfl; have : ({a, a, c, d} : Finset α).card ≤ 3 := by
      rw [show ({a, a, c, d} : Finset α) = {a, c, d} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  have hac : a ≠ c := by
    rintro rfl; have : ({a, b, a, d} : Finset α).card ≤ 3 := by
      rw [show ({a, b, a, d} : Finset α) = {a, b, d} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  have had : a ≠ d := by
    rintro rfl; have : ({a, b, c, a} : Finset α).card ≤ 3 := by
      rw [show ({a, b, c, a} : Finset α) = {a, b, c} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  have hbc : b ≠ c := by
    rintro rfl; have : ({a, b, b, d} : Finset α).card ≤ 3 := by
      rw [show ({a, b, b, d} : Finset α) = {a, b, d} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  have hbd : b ≠ d := by
    rintro rfl; have : ({a, b, c, b} : Finset α).card ≤ 3 := by
      rw [show ({a, b, c, b} : Finset α) = {a, b, c} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  have hcd : c ≠ d := by
    rintro rfl; have : ({a, b, c, c} : Finset α).card ≤ 3 := by
      rw [show ({a, b, c, c} : Finset α) = {a, b, c} by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]; exact Finset.card_le_three
    omega
  rw [Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]; ring

private theorem threeEdgeH_tangent_at_gap {dlV cVal : ℝ}
    (hdl_pos : 0 < dlV) (hdl_lt : dlV < 2 * Real.arcsin upperRadius)
    (hc_le : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
      (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)))
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius) (j : Fin D.B) :
    threeEdgeH upperRadius dlV -
      ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
        (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV +
      cVal * scaledPolarGap D j ≤ scaledSectorArea D j / upperRadius ^ 2 := by
  have hd_pos := (lemma_B4_ccw_order D hU).2.2.1 j
  have hd_le : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
    have hb3 := (lemma_B3_scaled D hU j).2
    have h1 := (scaledFootprintHalfAngle_mem D hU j).2
    have h2 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next j)).2
    rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
  have hsin : Real.sin (dlV / 2) < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith only [hdl_pos, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (by linarith only [hdl_lt] : dlV / 2 < Real.arcsin upperRadius)
    rwa [Real.sin_arcsin (by linarith only [upperRadius_lt_one, upperRadius_pos]) upperRadius_lt_one.le] at h
  have hnn : 0 ≤ Real.sin (dlV / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hdl_pos])
    (by linarith only [hdl_lt, Real.arcsin_le_pi_div_two upperRadius, Real.pi_pos])
  have htan := convex_tangent_le threeEdgeH_convexOn ⟨hdl_pos, hdl_lt⟩
    (DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.hasDerivAt_threeEdgeH upperRadius_pos.ne' (by nlinarith only [hsin, hnn]))
    ⟨hd_pos.le, hd_le⟩
  have hsec := threeEdgeH_le_scaledSectorArea D hU j
  have hmc := mul_le_mul_of_nonneg_right hc_le hd_pos.le
  linarith only [htan, hsec, hmc]

/-- **Universal `angle_dlen4` 2-Edge Cap Exclusion on `D`**:
for ANY shell/interior site `s` adjacent to two boundary owners `O_a, O_{a+L}` (`1 ≤ L < D.B`)
spanning a short arc `chainPolarSpan D L a < 2 * arcsin(2 / M_0)`, the remaining
`n = D.B - L` boundary edges MUST satisfy `13 ≤ n`.
(In particular, `B = 15 ⇒ L ≤ 2`, `B = 16 ⇒ L ≤ 3`, `B = 17 ⇒ L ≤ 4`, `B = 18 ⇒ L ≤ 5`, `B = 19 ⇒ L ≤ 6`!) -/
theorem angle_dlen4_two_edge_cap_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {L : ℕ}
    (_hL1 : 1 ≤ L) (hLB : L < D.B)
    (ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a))
    (hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)))
    (hshort : chainPolarSpan D L a < 2 * Real.arcsin (2 / M0))
    (hn12 : D.B - L ≤ 12) : False := by
  have hchk := checkAngleDlen4Grid_ok
  unfold checkAngleDlen4GridBool at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hdom1 : (503 / 1000 : ℝ) < Real.pi - 12 * Real.arcsin upperRadius := by
    have h1 := (FixedIv.ofFrac_contains (num := 503) (den := 1000) (by decide)).2
    have h2 := (FixedIv.sub_contains FixedIv.pi_contains
      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 12 alpha30Iv_contains)).1
    have hlt : ((FixedIv.ofFrac 503 1000).hi : ℝ) / (S : ℝ) <
        ((FixedIv.sub FixedIv.pi (FixedIv.scaleInt 12 alpha30Iv)).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hchk.1.1.1) S_pos_real
    linarith
  have hdom2 : Real.arcsin (2 / M0) < 592 / 1000 := by
    have h1 := asin2MIv_contains.2
    have h2 := (FixedIv.ofFrac_contains (num := 592) (den := 1000) (by decide)).1
    have hlt : (asin2MIv.hi : ℝ) / (S : ℝ) < ((FixedIv.ofFrac 592 1000).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hchk.1.1.2) S_pos_real
    linarith
  have hdom11 : 22 * Real.arcsin upperRadius + 2 * Real.arcsin (2 / M0) < 2 * Real.pi := by
    have h1 := (FixedIv.add_contains
      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 22 alpha30Iv_contains)
      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains)).2
    have hlt : ((FixedIv.add (FixedIv.scaleInt 22 alpha30Iv) (FixedIv.scaleInt 2 asin2MIv)).hi : ℝ) / (S : ℝ) <
        (FixedIv.twoPi.lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hchk.1.2) S_pos_real
    exact lt_of_le_of_lt h1 (hlt.trans_le FixedIv.twoPi_contains.1)
  -- Complement arc has `n = D.B - L` edges from `b = ownerStep D L a` back to `a`.
  set b := ownerStep D L a
  have hstep_back : ownerStep D (D.B - L) b = a := by
    have hval (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B := by
      induction t with
      | zero => simp [ownerStep, Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
          (Function.iterate_succ_apply' D.boundary.next m x).symm
        rw [← hstep]; change ((ownerStep D m x).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
    apply Fin.ext; dsimp only [b]; rw [hval, hval, Nat.mod_add_mod,
      show a.val + L + (D.B - L) = a.val + D.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hcomp_sum := chainPolarSpan_add_compl D hT.1 a (r := L) (by omega)
  have hcomp_ub := chainPolarSpan_upper D hT.1 b (D.B - L) (by omega)
  rw [hstep_back, alphaMax_Q0_eq] at hcomp_ub
  have hta_m := scaledFootprintHalfAngle_mem D hT.1 a
  have htb_m := scaledFootprintHalfAngle_mem D hT.1 b
  rw [alphaMax_Q0_eq] at hta_m htb_m
  -- Case 1: `D.B - L ≤ 11` -> pure angle contradiction.
  by_cases hn11 : D.B - L ≤ 11
  · have hn10 : ((D.B - L - 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast (show D.B - L - 1 ≤ 10 by omega)
    have ha0_nn : 0 ≤ Real.arcsin upperRadius := hta_m.1.trans hta_m.2
    have hcomp_le22 : chainPolarSpan D (D.B - L) b ≤ 22 * Real.arcsin upperRadius := by
      nlinarith [hcomp_ub, hta_m.2, htb_m.2]
    linarith [hcomp_sum, hshort, hdom11]
  -- Case 2: `D.B - L = 12` -> `tAvg ≥ π - 11 α_0 - u` and `ρ(tAvg) * sin u > 2`.
  have hn12_eq : D.B - L = 12 := by omega
  rw [hn12_eq] at hcomp_ub hcomp_sum
  simp only [Nat.reduceSub, Nat.cast_ofNat] at hcomp_ub
  change chainPolarSpan D L a + chainPolarSpan D 12 b = 2 * Real.pi at hcomp_sum
  set u := chainPolarSpan D L a / 2
  set tAvg := (scaledFootprintHalfAngle D (D.boundary.owner a) +
    scaledFootprintHalfAngle D (D.boundary.owner b)) / 2
  have hu_lo : Real.pi - 12 * Real.arcsin upperRadius ≤ u := by
    have hu_def : u = chainPolarSpan D L a / 2 := rfl
    linarith [hcomp_sum, hcomp_ub, hta_m.2, htb_m.2, hu_def]
  have hu_hi : u < Real.arcsin (2 / M0) := by dsimp only [u]; linarith
  have htAvg_ge : Real.pi - 11 * Real.arcsin upperRadius - u ≤ tAvg := by
    have hu_def : u = chainPolarSpan D L a / 2 := rfl
    have ht_def : tAvg = (scaledFootprintHalfAngle D (D.boundary.owner a) +
      scaledFootprintHalfAngle D (D.boundary.owner b)) / 2 := rfl
    linarith [hcomp_sum, hcomp_ub, hu_def, ht_def]
  have htAvg_le : tAvg ≤ Real.arcsin upperRadius := by dsimp only [tAvg]; linarith [hta_m.2, htb_m.2]
  -- Locate `u ∈ [503/1000, 592/1000]` in one of the 16 uniform bins `i: Fin 16`:
  have hu_in : (503 / 1000 : ℝ) < u ∧ u < 592 / 1000 := ⟨hdom1.trans_le hu_lo, hu_hi.trans hdom2⟩
  let idxNat : ℕ := min 15 (Nat.floor ((u - 503 / 1000) * (10000 * 16 / 890)))
  have hidx_lt : idxNat < 16 := by dsimp [idxNat]; omega
  set aBin : ℝ := ((5030 * 16 + (idxNat : Int) * 890 : Int) : ℝ) / ((10000 * 16 : Int) : ℝ)
  set bBin : ℝ := ((5030 * 16 + ((idxNat + 1 : Nat) : Int) * 890 : Int) : ℝ) / ((10000 * 16 : Int) : ℝ)
  have hu_bin : aBin ≤ u ∧ u ≤ bBin := by
    have hfl_nn : 0 ≤ (u - 503 / 1000) * (10000 * 16 / 890) := by nlinarith [hu_in.1]
    have hfl_lt16 : (u - 503 / 1000) * (10000 * 16 / 890) < 16 := by nlinarith [hu_in.2]
    have hnat_lt16 : Nat.floor ((u - 503 / 1000) * (10000 * 16 / 890)) < 16 :=
      (Nat.floor_lt hfl_nn).mpr (by norm_num; linarith)
    have hidx_eq : idxNat = Nat.floor ((u - 503 / 1000) * (10000 * 16 / 890)) :=
      Nat.min_eq_right (by omega)
    have hfl1 := Nat.floor_le hfl_nn
    have hfl2 := Nat.lt_floor_add_one ((u - 503 / 1000) * (10000 * 16 / 890))
    rw [← hidx_eq] at hfl1 hfl2
    dsimp only [aBin, bBin]; push_cast
    constructor <;> linarith
  have hbinOk := List.all_eq_true.mp hchk.2 idxNat (List.mem_range.mpr hidx_lt)
  set aIv := FixedIv.ofFrac (5030 * 16 + (idxNat : Int) * 890) (10000 * 16)
  set bIv := FixedIv.ofFrac (5030 * 16 + ((idxNat + 1 : Nat) : Int) * 890) (10000 * 16)
  set tIv := FixedIv.sub (FixedIv.sub FixedIv.pi (FixedIv.scaleInt 11 alpha30Iv)) bIv
  change (if (tIv.lo ≤ 0 || alpha30Iv.lo ≤ tIv.hi) = true then false
    else match evalFastRhoIv tIv with
      | none => false
      | some rIv => decide ((FixedIv.ofInt 2).hi < (FixedIv.mul rIv (FixedIv.sin aIv)).lo)) = true at hbinOk
  by_cases htbad : (tIv.lo ≤ 0 || alpha30Iv.lo ≤ tIv.hi) = true
  · rw [ite_eq_left htbad] at hbinOk; cases hbinOk
  rw [ite_eq_right htbad] at hbinOk
  cases hrho : evalFastRhoIv tIv with
  | none => rw [hrho] at hbinOk; cases hbinOk
  | some rIv =>
    rw [hrho] at hbinOk
    simp only [decide_eq_true_eq] at hbinOk
    have haBinC : aIv.Contains aBin := FixedIv.ofFrac_contains (by decide)
    have hbBinC : bIv.Contains bBin := FixedIv.ofFrac_contains (by decide)
    set tLow := Real.pi - 11 * Real.arcsin upperRadius - bBin
    have htLowC : tIv.Contains tLow :=
      FixedIv.sub_contains
        (FixedIv.sub_contains FixedIv.pi_contains
          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 11 alpha30Iv_contains))
        hbBinC
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at htbad
    have htLow_pos : 0 < tLow := by
      have h1 : (0 : ℝ) < (tIv.lo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast htbad.1) S_pos_real
      exact h1.trans_le htLowC.1
    have htLow_lt : tLow < Real.arcsin upperRadius := by
      have h1 : (tIv.hi : ℝ) / (S : ℝ) < (alpha30Iv.lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast htbad.2) S_pos_real
      exact lt_of_le_of_lt htLowC.2 (h1.trans_le alpha30Iv_contains.1)
    have hrad_nn : 0 ≤ upperRadius ^ 2 - Real.sin tLow ^ 2 := by
      have hsin_le : Real.sin tLow ≤ upperRadius := by
        have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (Real.arcsin_le_pi_div_two _) htLow_lt.le
        rwa [Real.sin_arcsin (by linarith [upperRadius_pos, upperRadius_lt_one]) upperRadius_lt_one.le] at h
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi htLow_pos.le
        (htLow_lt.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
      nlinarith only [hsin_le, hsin_nn, upperRadius_pos]
    have hrIvC := evalFastRhoIv_sound hrho htLowC hrad_nn
    have hprod_gt2 : 2 < radialRho upperRadius tLow * Real.sin aBin := by
      have hprodC := FixedIv.mul_contains hrIvC (FixedIv.sin_contains haBinC)
      have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
        simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
      have hlt : ((FixedIv.ofInt 2).hi : ℝ) / (S : ℝ) <
          ((FixedIv.mul rIv (FixedIv.sin aIv)).lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hbinOk) S_pos_real
      exact lt_of_le_of_lt h2C.2 (hlt.trans_le hprodC.1)
    -- Monotonicity: `radialRho tLow ≤ radialRho tAvg` and `sin aBin ≤ sin u`.
    have hrho_le : radialRho upperRadius tLow ≤ radialRho upperRadius tAvg :=
      radialRho_monotoneOn_Icc ⟨htLow_pos.le, htLow_lt.le⟩ ⟨by linarith, htAvg_le⟩ (by dsimp [tLow]; linarith [hu_bin.2])
    have haBin_pos : 0 < aBin := by dsimp [aBin]; positivity
    have hu_le_halfPi : u ≤ Real.pi / 2 := by linarith [hu_in.2, Real.pi_gt_three]
    have hsin_le : Real.sin aBin ≤ Real.sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_le_halfPi hu_bin.1
    have hrho_pos : 0 < radialRho upperRadius tLow :=
      radialRho_pos upperRadius_pos (by unfold upperRadius upperRadiusQ; norm_num) htLow_pos.le htLow_lt.le
    have hsin_pos : 0 < Real.sin aBin :=
      Real.sin_pos_of_pos_of_lt_pi haBin_pos (by linarith [hu_bin.1, hu_le_halfPi, Real.pi_pos])
    have hprod_gt : 2 < radialRho upperRadius tAvg * Real.sin u := by
      have h1 : radialRho upperRadius tLow * Real.sin aBin ≤ radialRho upperRadius tAvg * Real.sin u :=
        mul_le_mul hrho_le hsin_le hsin_pos.le (by linarith)
      linarith
    -- Contradict `|O_a - O_b| < 4 U` (from 2-edge path `O_a ~ s ~ O_b`) via `radial_variance_product_ge`.
    have hdist_lt16 : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) <
        16 * upperRadius ^ 2 :=
      scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj
    have hid := chainPolarSpan_angle_identity D hT.1 a (r := L) (by omega)
    have h2u_lt_pi : chainPolarSpan D L a < Real.pi := by linarith [hu_in.2, Real.pi_gt_three]
    have hang_eq : angle (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) = 2 * u := by
      have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; dsimp only [b, u]; linarith
    have hsq_eq : sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) / upperRadius ^ 2 =
        (scaledNormRadius D (D.boundary.owner a) - scaledNormRadius D (D.boundary.owner b)) ^ 2 +
        4 * scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner b) * Real.sin u ^ 2 := by
      rw [sqDist_div_U_sq_eq_chordSq, hang_eq]; unfold chordSq; rw [show 2 * u / 2 = u by ring]
      dsimp only [scaledNormRadius]
    have hprod := radial_variance_product_ge hta_m htb_m (by dsimp [tAvg]; linarith [hta_m.1, htb_m.1])
      (by dsimp [tAvg]; linarith : 2 * tAvg ≤ scaledFootprintHalfAngle D (D.boundary.owner a) +
        scaledFootprintHalfAngle D (D.boundary.owner b))
    rw [← scaledNormRadius_eq_radialRho D hT.1 a, ← scaledNormRadius_eq_radialRho D hT.1 b,
      show 2 * tAvg / 2 = tAvg by ring] at hprod
    have hge16 : 16 < sqDist (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) / upperRadius ^ 2 := by
      rw [hsq_eq]
      have h1 : 4 * (radialRho upperRadius tAvg * Real.sin u) ^ 2 ≤
          4 * scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner b) * Real.sin u ^ 2 := by
        have hsq_le : radialRho upperRadius tAvg ^ 2 ≤
            scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner b) := by
          linarith only [hprod, sq_nonneg (scaledNormRadius D (D.boundary.owner a) - scaledNormRadius D (D.boundary.owner b))]
        have hm := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (Real.sin u))
        linarith only [hm, show 4 * (radialRho upperRadius tAvg * Real.sin u) ^ 2 =
          4 * (radialRho upperRadius tAvg ^ 2 * Real.sin u ^ 2) by ring]
      nlinarith only [h1, hprod_gt, sq_nonneg (scaledNormRadius D (D.boundary.owner a) - scaledNormRadius D (D.boundary.owner b))]
    have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
    rw [lt_div_iff₀ hu2] at hge16; linarith

/-- **Exact Circle-Arc Hull Lemma for Any Shell Site `s`**:
all boundary neighbors `O_k` of a shell site `s` (`fanDegree D s = g ≥ 1`) lie inside
a single CCW arc `a .. ownerStep D L a` (`g ≤ L < D.B`) whose endpoints `O_a, O_{a+L}`
are both adjacent to `s`, whose polar span is `< 2 * arcsin(2 / M_0)`, and which contains
every edge in `shellBoundaryEdges D s`. -/
theorem shell_fan_arc_hull (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} (hg : 1 ≤ fanDegree D s) :
    ∃ (a : Fin D.B) (L : ℕ), fanDegree D s ≤ L ∧ L < D.B ∧
      VoronoiAdjacent D.center s (D.boundary.owner a) ∧
      VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a)) ∧
      chainPolarSpan D L a < 2 * Real.arcsin (2 / M0) ∧
      shellBoundaryEdges D s ⊆ Finset.univ.image (fun t : Fin L => ownerStep D t.val a) := by
  have hB4 := lemma_B4_ccw_order D hT.1
  -- Pairwise angle between any two boundary neighbors of `s` is `< 2 * arcsin(2 / M0)`:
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
    have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j) := by
      rw [_root_.sq]; exact mul_lt_mul hri hrj.le hM0_pos (by linarith)
    have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc p q).1])
        (by linarith [(angle_mem_Icc p q).2, Real.pi_pos])
    have hsin_lt : Real.sin (angle p q / 2) < 2 / M0 := by
      rw [lt_div_iff₀ hM0_pos]
      have h1 : 4 * M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 < 16 := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 * M0 ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner i) * scaledNormRadius D (D.boundary.owner j))) (sq_nonneg (Real.sin (angle p q / 2)))
        rw [hsq_eq] at hlt16
        linarith [sq_nonneg (scaledNormRadius D (D.boundary.owner i) - scaledNormRadius D (D.boundary.owner j))]
      have hsq4 : (Real.sin (angle p q / 2) * M0) ^ 2 < 2 ^ 2 := by
        have : (Real.sin (angle p q / 2) * M0) ^ 2 = M0 ^ 2 * Real.sin (angle p q / 2) ^ 2 := by ring
        linarith
      nlinarith [mul_nonneg hsin_nn hM0_pos.le]
    have h2M : 2 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]
    have has := Real.arcsin_lt_arcsin (by linarith) hsin_lt h2M
    rw [Real.arcsin_sin (by linarith [(angle_mem_Icc p q).1, Real.pi_pos]) (by linarith [(angle_mem_Icc p q).2])] at has
    linarith
  have h2a2M_lt : 2 * Real.arcsin (2 / M0) < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
  -- Pick any base edge `k0 ∈ shellBoundaryEdges D s` and set `u0:= k0`:
  obtain ⟨u0, hu0_mem⟩ := Finset.card_pos.mp (show 0 < (shellBoundaryEdges D s).card by exact hg)
  have hu0_adj : VoronoiAdjacent D.center s (D.boundary.owner u0) := by
    have hap := (Finset.mem_filter.mp hu0_mem).2
    have hsp := boundaryEdgeApex_spec D u0; rw [hap] at hsp
    exact adjacent_of_face D (boundaryEdgeFace D u0) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D u0)
  let adjSet : Finset ℕ := (Finset.range D.B).filter (fun r =>
    VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D r u0)))
  let posSet : Finset ℕ := adjSet.filter (fun r => chainPolarSpan D r u0 < 2 * Real.arcsin (2 / M0))
  let negSet : Finset ℕ := adjSet.filter (fun r => 2 * Real.pi - 2 * Real.arcsin (2 / M0) < chainPolarSpan D r u0)
  have h0_pos : 0 ∈ posSet := by
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨by have := seven_le_boundary D; omega, by simpa [ownerStep] using hu0_adj⟩, ?_⟩
    unfold chainPolarSpan; simp only [Fin.sum_univ_zero]
    have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    have := Real.arcsin_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos); linarith
  have hadj_part : ∀ r ∈ adjSet, r ∈ posSet ∨ r ∈ negSet := by
    intro r hr
    have hrB : r < D.B := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hradj := (Finset.mem_filter.mp hr).2
    have hid := chainPolarSpan_angle_identity D hT.1 u0 (r := r) (by omega)
    have hang := hpair_ang hu0_adj hradj
    rw [hid.2.2.2.2, min_lt_iff] at hang
    rcases hang with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hr, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hr, by linarith⟩)
  let rMax : ℕ := posSet.max' ⟨0, h0_pos⟩
  have hrMax_mem : rMax ∈ posSet := Finset.max'_mem posSet ⟨0, h0_pos⟩
  have hrMax_lt : rMax < D.B := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrMax_mem).1).1
  have hrMax_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D rMax u0)) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hrMax_mem).1).2
  have hrMax_span : chainPolarSpan D rMax u0 < 2 * Real.arcsin (2 / M0) :=
    (Finset.mem_filter.mp hrMax_mem).2
  let rMin : ℕ := if hne : negSet.Nonempty then negSet.min' hne else D.B
  have hrMin_leB : rMin ≤ D.B := by
    dsimp only [rMin]; split_ifs with hne
    · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem negSet hne)).1).1).le
    · exact le_rfl
  have hstep_B (x : Fin D.B) : ownerStep D D.B x = x := by
    have hval (t : ℕ) (y : Fin D.B) : (ownerStep D t y).val = (y.val + t) % D.B := by
      induction t with
      | zero => simp [ownerStep, Nat.mod_eq_of_lt y.isLt]
      | succ m ih =>
        have hstep : D.boundary.next (ownerStep D m y) = ownerStep D (m + 1) y :=
          (Function.iterate_succ_apply' D.boundary.next m y).symm
        rw [← hstep]; change ((ownerStep D m y).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
    apply Fin.ext; rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  have hrMin_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D rMin u0)) := by
    dsimp only [rMin]; split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem negSet hne)).1).2
    · rw [hstep_B]; exact hu0_adj
  have hrMin_gt : rMax < rMin := by
    dsimp only [rMin]; split_ifs with hne
    · by_contra hle; push Not at hle
      have hspan_neg : 2 * Real.pi - 2 * Real.arcsin (2 / M0) < chainPolarSpan D (negSet.min' hne) u0 :=
        (Finset.mem_filter.mp (Finset.min'_mem negSet hne)).2
      have hmono : chainPolarSpan D (negSet.min' hne) u0 ≤ chainPolarSpan D rMax u0 := by
        unfold chainPolarSpan
        have hsub : (Finset.univ.image (fun t : Fin (negSet.min' hne) => (⟨t.val, by omega⟩ : Fin rMax))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have heq : (∑ t : Fin (negSet.min' hne), scaledPolarGap D (ownerStep D t.val u0)) =
            ∑ t ∈ Finset.univ.image (fun t : Fin (negSet.min' hne) => (⟨t.val, by omega⟩ : Fin rMax)),
              scaledPolarGap D (ownerStep D t.val u0) := by
          rw [Finset.sum_image]; intro x _ y _ h; dsimp only at h; exact Fin.ext (by simpa using congrArg Fin.val h)
        rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (hB4.2.2.1 _).le
      linarith [Real.pi_gt_three]
    · exact hrMax_lt
  set a := ownerStep D rMin u0
  set L := (D.B - rMin) + rMax
  have hL_ltB : L < D.B := by dsimp [L]; omega
  have hstep_add (m n : ℕ) (x : Fin D.B) : ownerStep D (m + n) x = ownerStep D n (ownerStep D m x) := by
    unfold ownerStep; rw [add_comm, Function.iterate_add_apply]
  have hstep_aL : ownerStep D L a = ownerStep D rMax u0 := by
    dsimp only [L, a]; rw [← hstep_add, show rMin + (D.B - rMin + rMax) = D.B + rMax by omega,
      hstep_add, hstep_B]
  have hspan_aL : chainPolarSpan D L a = (2 * Real.pi - chainPolarSpan D rMin u0) + chainPolarSpan D rMax u0 := by
    have hsplit : chainPolarSpan D L a =
        chainPolarSpan D (D.B - rMin) a + chainPolarSpan D rMax (ownerStep D (D.B - rMin) a) := by
      unfold chainPolarSpan
      have hcast : ∀ (k1 k2 : ℕ) (f : ℕ → ℝ),
          (∑ t : Fin (k1 + k2), f t.val) = (∑ t : Fin k1, f t.val) + (∑ t : Fin k2, f (k1 + t.val)) :=
        fun k1 k2 f => Fin.sum_univ_add (f := fun t : Fin (k1 + k2) => f t.val)
      rw [hcast (D.B - rMin) rMax (fun t => scaledPolarGap D (ownerStep D t a))]
      congr 1; apply Finset.sum_congr rfl; intro t _; rw [hstep_add]
    have haB : ownerStep D (D.B - rMin) a = u0 := by
      dsimp only [a]; rw [← hstep_add, show rMin + (D.B - rMin) = D.B by omega, hstep_B]
    have hcomp := chainPolarSpan_add_compl D hT.1 u0 hrMin_leB
    rw [hsplit, haB]; linarith
  have hspan_lt_2b : chainPolarSpan D L a < 2 * (2 * Real.arcsin (2 / M0)) := by
    rw [hspan_aL]
    have hrMin_span : 2 * Real.pi - chainPolarSpan D rMin u0 < 2 * Real.arcsin (2 / M0) := by
      dsimp only [rMin]; split_ifs with hne
      · linarith [(Finset.mem_filter.mp (Finset.min'_mem negSet hne)).2]
      · have hB_span : chainPolarSpan D D.B u0 = 2 * Real.pi := by
          have h := chainPolarSpan_add_compl D hT.1 u0 (r := D.B) le_rfl
          rw [Nat.sub_self] at h
          have h0 : chainPolarSpan D 0 (ownerStep D D.B u0) = 0 := by
            unfold chainPolarSpan; exact Fin.sum_univ_zero _
          linarith
        rw [hB_span]; have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
        have := Real.arcsin_pos.mpr (div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos); linarith
    linarith
  have hspan_short : chainPolarSpan D L a < 2 * Real.arcsin (2 / M0) := by
    have hid := chainPolarSpan_angle_identity D hT.1 a (r := L) (by omega)
    have hang := hpair_ang hrMin_adj (hstep_aL ▸ hrMax_adj)
    rw [hid.2.2.2.2, min_lt_iff] at hang
    exact hang.resolve_right (by linarith [Real.pi_gt_three])
  -- Every `k ∈ shellBoundaryEdges D s` lies in the arc `{ownerStep D t a | t < L}`:
  have hsub : shellBoundaryEdges D s ⊆ Finset.univ.image (fun t : Fin L => ownerStep D t.val a) := by
    intro k hk
    have hap := (Finset.mem_filter.mp hk).2
    have hsp := boundaryEdgeApex_spec D k; rw [hap] at hsp
    have hk_adj : VoronoiAdjacent D.center s (D.boundary.owner k) :=
      adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D k)
    have hkn_adj : VoronoiAdjacent D.center s (D.boundary.owner (D.boundary.next k)) :=
      adjacent_of_face D (boundaryEdgeFace D k) hsp.2.2 hsp.1 (boundaryEdgeFace_mem_right D k)
    -- Write `k = ownerStep D r u0` with `r < D.B`:
    let r : ℕ := (k.val + D.B - u0.val) % D.B
    have hval (t : ℕ) (x : Fin D.B) : (ownerStep D t x).val = (x.val + t) % D.B := by
      induction t with
      | zero => simp [ownerStep, Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
          (Function.iterate_succ_apply' D.boundary.next m x).symm
        rw [← hstep]; change ((ownerStep D m x).val + 1) % D.B = _; rw [ih, Nat.mod_add_mod]; ring_nf
    have hstep_r : ownerStep D r u0 = k := by
      apply Fin.ext; rw [hval]; dsimp only [r]; rw [Nat.add_mod_mod]
      have h1 : u0.val + (k.val + D.B - u0.val) = k.val + D.B := by have := u0.isLt; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hr_lt : r < D.B := Nat.mod_lt _ (by have := seven_le_boundary D; omega)
    have hr_mem : r ∈ adjSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hstep_r ▸ hk_adj⟩
    have hr_not_max : r ≠ rMax := by
      intro hrm
      have hk_eq : k = ownerStep D L a := by rw [hstep_aL, ← hrm, hstep_r]
      -- Then `next k = ownerStep D (rMax + 1) u0` is ALSO adjacent to `s`, contradicting maximality of `rMax`.
      have hnext_r : D.boundary.next k = ownerStep D ((rMax + 1) % D.B) u0 := by
        apply Fin.ext; rw [hval]; change (k.val + 1) % D.B = _; rw [← hstep_r, hrm, hval, Nat.mod_add_mod, Nat.add_mod_mod]; ring_nf
      have hr1_lt : (rMax + 1) % D.B < D.B := Nat.mod_lt _ (by have := seven_le_boundary D; omega)
      have hr1_adj : (rMax + 1) % D.B ∈ adjSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, hnext_r ▸ hkn_adj⟩
      have hgap_k : scaledPolarGap D k ≤ 2 * Real.arcsin upperRadius := by
        have hb3 := (lemma_B3_scaled D hT.1 k).2
        have h1 := (scaledFootprintHalfAngle_mem D hT.1 k).2
        have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next k)).2
        rw [alphaMax_Q0_eq] at h1 h2; linarith
      have h2a0_lt : 2 * Real.arcsin upperRadius < 1 := by
        have ha := alpha30Iv_contains.2
        have hlt : 2 * alpha30Iv.hi < S := by decide +kernel
        have hdiv : ((2 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
        rw [div_self S_ne_zero_real] at hdiv; push_cast at hdiv; rw [mul_div_assoc] at hdiv; linarith
      by_cases hwrap : rMax + 1 < D.B
      · rw [Nat.mod_eq_of_lt hwrap] at hr1_adj
        have hsp1 : chainPolarSpan D (rMax + 1) u0 = chainPolarSpan D rMax u0 + scaledPolarGap D k := by
          unfold chainPolarSpan; rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ← hrm, hstep_r]
        rcases hadj_part (rMax + 1) hr1_adj with hpos | hneg
        · have := Finset.le_max' posSet (rMax + 1) hpos; omega
        · have := (Finset.mem_filter.mp hneg).2; linarith [Real.pi_gt_three]
      · -- `rMax = D.B - 1`, contradicting `rMax < rMin ≤ D.B` only if `rMin = D.B` and `L = D.B - 1`,
        -- in which case `chainPolarSpan D (D.B - 1) u0 = 2π - δ_k > 5 > 1.2`, contradicting `hrMax_span`.
        have hrB : rMax + 1 = D.B := by omega
        have hcomp := chainPolarSpan_add_compl D hT.1 u0 (r := rMax) (by omega)
        have h1 : chainPolarSpan D (D.B - rMax) (ownerStep D rMax u0) = scaledPolarGap D k := by
          generalize hk1 : D.B - rMax = m1
          have hm1 : m1 = 1 := by omega
          subst hm1
          unfold chainPolarSpan; rw [Fin.sum_univ_one]
          simp only [Fin.val_zero, ownerStep, Function.iterate_zero, id_eq]
          rw [← hrm]; exact congrArg (scaledPolarGap D) hstep_r
        rw [h1] at hcomp; linarith [Real.pi_gt_three]
    rcases hadj_part r hr_mem with hpos | hneg
    · have hle := Finset.le_max' posSet r hpos
      refine Finset.mem_image.mpr ⟨⟨(D.B - rMin) + r, by dsimp [L]; omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [a]; rw [← hstep_add, show rMin + (D.B - rMin + r) = D.B + r by omega,
        hstep_add, hstep_B, hstep_r]
    · have hne : negSet.Nonempty := ⟨r, hneg⟩
      have hge : rMin ≤ r := by dsimp only [rMin]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact Finset.min'_le negSet r hneg
      refine Finset.mem_image.mpr ⟨⟨r - rMin, by dsimp [L]; omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [a]; rw [← hstep_add, show rMin + (r - rMin) = r by omega, hstep_r]
  have hg_le_L : fanDegree D s ≤ L := by
    unfold fanDegree
    calc (shellBoundaryEdges D s).card
        ≤ (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  exact ⟨a, L, hg_le_L, hL_ltB, hrMin_adj, hstep_aL ▸ hrMax_adj, hspan_short, hsub⟩

/-- **Exact `g`-Face Fan Sector-Face Telescoping Identity**:
for `L` consecutive `SOO` faces `{s, O_{a+j}, O_{a+j+1}}` (`j = 0..L-1`) around a shell
site `s`, `∑_{j=0}^{L-1} (sector_j - face_j) = cross(p_0, p_L)/2 - orient(s', p_0, p_L)/2`. -/
theorem fan_sector_face_telescope (D : RadialStrictVoronoiCover 30 radius)
    (_hU : D.rho < upperRadius) {s : Fin D.m} {a : Fin D.B} {L : ℕ}
    (_hL1 : 1 ≤ L) (_hLB : L < D.B)
    (hall : ∀ j : Fin L, boundaryEdgeApex D (ownerStep D j.val a) = s) :
    (∑ j : Fin L, (scaledSectorArea D (ownerStep D j.val a) -
        scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)))) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D L a))) / 2 := by
  have hface_eq (j : Fin L) :
      scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)) =
        orient (scaledCenter D s)
          (scaledCenter D (D.boundary.owner (ownerStep D j.val a)))
          (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) a))) / 2 := by
    set k := ownerStep D j.val a
    have hstep : D.boundary.next k = ownerStep D (j.val + 1) a :=
      (Function.iterate_succ_apply' D.boundary.next j.val a).symm
    let f := boundaryEdgeFace D k
    have hdir := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
      D.boundary D.normalizedCover D.rho_half k f (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)
    have hfv : f.val = {D.boundary.owner k, D.boundary.owner (D.boundary.next k), s} := by
      have := boundaryEdgeFace_val D k; rw [hall j] at this; exact this
    have hsp := boundaryEdgeApex_spec D k; rw [hall j] at hsp
    have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) := by
      have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
      exact D.boundary.neighbor_labels_ne (by omega) k
    have htri := positiveTriangle_valid D.normalizedCover f
    let t := positiveTriangle f
    have htv : t.vertices = {D.boundary.owner k, D.boundary.owner (D.boundary.next k), s} :=
      (positiveTriangle_vertices f).trans hfv
    have hfollow := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges htri hdir
      (by rw [htv]; simp : s ∈ t.vertices) hsp.2.1 hsp.2.2
    have hde : directedEdges t =
        {(D.boundary.owner k, D.boundary.owner (D.boundary.next k)),
         (D.boundary.owner (D.boundary.next k), s), (s, D.boundary.owner k)} := by
      have hsub : ({(D.boundary.owner k, D.boundary.owner (D.boundary.next k)),
          (D.boundary.owner (D.boundary.next k), s), (s, D.boundary.owner k)} : Finset (Fin D.m × Fin D.m)) ⊆
          directedEdges t := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hdir
        · exact hfollow.1
        · exact hfollow.2
      have hcard_rhs : ({(D.boundary.owner k, D.boundary.owner (D.boundary.next k)),
          (D.boundary.owner (D.boundary.next k), s), (s, D.boundary.owner k)} : Finset (Fin D.m × Fin D.m)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hsp.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hsp.2.2.symm]), Finset.card_singleton]
      have hcard_lhs : (directedEdges t).card ≤ 3 := by
        unfold directedEdges
        calc
          _ ≤ (Finset.card {(t.b, t.c), (t.c, t.a)}) + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.card {(t.c, t.a)} + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    unfold scaledFaceArea
    rw [hde, Finset.sum_insert (by simp [hne, hsp.2.1.symm]),
      Finset.sum_insert (by simp [hsp.2.2.symm]), Finset.sum_singleton, hstep]
    dsimp [orient, cross, vsub]; ring
  have hterm (j : Fin L) :
      scaledSectorArea D (ownerStep D j.val a) -
        scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)) =
      (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) a))) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D j.val a)))) / 2 := by
    rw [hface_eq j, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross D (ownerStep D j.val a)]
    have hstep : D.boundary.next (ownerStep D j.val a) = ownerStep D (j.val + 1) a :=
      (Function.iterate_succ_apply' D.boundary.next j.val a).symm
    rw [hstep]; dsimp [orient, cross, vsub]; ring
  simp_rw [hterm, ← Finset.sum_div]
  have htel : (∑ j : Fin L, (cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (j.val + 1) a))) -
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D j.val a))))) =
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D L a))) -
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner a)) := by
    have h := Fin.sum_univ_eq_sum_range (fun t =>
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D (t + 1) a))) -
      cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D t a)))) L
    rw [h, Finset.sum_range_sub (fun t => cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D t a))))]
    rfl
  rw [htel]; dsimp [orient, cross, vsub]; ring

/-- **Heron 2-Edge Triangle Area Bound**: if `|s - p| < 2 U` and `|s - q| < 2 U`
with `z:= |p - q|² / (4 U²) ∈ (0, 4)`, then `|orient s p q| / (2 U²) ≤ √(z (4 - z))`. -/
theorem heron_two_edge_cap_bound {s p q : Point} {U : ℝ} (hU : 0 < U)
    (hsp : sqDist s p ≤ 4 * U ^ 2) (hsq : sqDist s q ≤ 4 * U ^ 2) :
    let z := sqDist p q / (4 * U ^ 2)
    |orient s p q| / (2 * U ^ 2) ≤ Real.sqrt (z * (4 - z)) := by
  intro z
  have hu2 : 0 < U ^ 2 := sq_pos_of_pos hU
  let m : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
  have hpar : 2 * sqDist s m + sqDist p q / 2 = sqDist s p + sqDist s q := by
    dsimp [m, sqDist]; ring
  have hsm_le : sqDist s m ≤ 4 * U ^ 2 - sqDist p q / 4 := by linarith
  have hor_eq : orient s p q = cross (vsub q p) (vsub s m) := by
    dsimp [orient, cross, vsub, m]; ring
  have hcs : cross (vsub q p) (vsub s m) ^ 2 ≤ sqDist p q * sqDist s m := by
    dsimp [cross, vsub, sqDist]
    nlinarith [sq_nonneg ((q.1 - p.1) * (s.1 - m.1) + (q.2 - p.2) * (s.2 - m.2))]
  have hor_sq : (|orient s p q| / (2 * U ^ 2)) ^ 2 ≤ z * (4 - z) := by
    rw [div_pow, sq_abs, hor_eq]
    have h1 : cross (vsub q p) (vsub s m) ^ 2 ≤ sqDist p q * (4 * U ^ 2 - sqDist p q / 4) :=
      hcs.trans (mul_le_mul_of_nonneg_left hsm_le (by dsimp [sqDist]; positivity))
    have h2 : sqDist p q * (4 * U ^ 2 - sqDist p q / 4) / (2 * U ^ 2) ^ 2 = z * (4 - z) := by
      dsimp only [z]; field_simp [hU.ne']; ring
    rw [← h2]; exact div_le_div_of_nonneg_right h1 (by positivity)
  exact Real.le_sqrt_of_sq_le hor_sq

/-- **6-Line Exact Radial Descent (`ellM` Lower Bound)** on `r₁, r₂ ∈ [M₀, S₀]`,
`d ∈ [71/125, 2 arcsin(2/M₀))`: lowering `r₁, r₂` to `M₀` strictly lowers
`(1/2) r₁ r₂ sin d - √(z (4 - z))` where `z = ((r₁ - r₂)² + 2 r₁ r₂ (1 - cos d)) / 4`. -/
def ellMFn (d : ℝ) : ℝ :=
  let z := M0 ^ 2 * Real.sin (d / 2) ^ 2
  (1 / 2) * M0 ^ 2 * Real.sin d - Real.sqrt (z * (4 - z))

def ellMDeriv (d : ℝ) : ℝ :=
  let z := M0 ^ 2 * Real.sin (d / 2) ^ 2
  (1 / 2) * M0 ^ 2 * Real.cos d + (z - 2) * (M0 ^ 2 * Real.sin d) / (2 * Real.sqrt (z * (4 - z)))

private def radialDescentFn (r2 d x : ℝ) : ℝ :=
  let z := ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4
  (1 / 2) * x * r2 * Real.sin d - Real.sqrt (z * (4 - z))

private theorem radial_descent_one_var {r1 r2 d : ℝ}
    (hr1 : M0 ≤ r1) (hr1S : r1 ≤ S0) (hr2 : M0 ≤ r2) (hr2S : r2 ≤ S0)
    (hd0 : 71 / 125 ≤ d) (hd1 : d < 2 * Real.arcsin (2 / M0))
    (hz4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4 < 4) :
    radialDescentFn r2 d M0 ≤ radialDescentFn r2 d r1 := by
  have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hS0_lt : S0 < 448 / 100 := by
    have hsq : S0 ^ 2 < (448 / 100 : ℝ) ^ 2 := by rw [S0_sq_eq]; unfold Q0 upperRadius upperRadiusQ; norm_num
    nlinarith [show 0 ≤ S0 by unfold S0; exact Real.sqrt_nonneg _]
  have hd_lt_12 : d < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
  have hsin_d_ge : (537 / 1000 : ℝ) < Real.sin d := by
    have hcut : (537 / 1000 : ℝ) < Real.sin (71 / 125) := by
      have h1 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))).1
      have hlt : 537 * S < 1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo := by decide +kernel
      have hdiv : ((537 * S : Int) : ℝ) / (S : ℝ) < ((1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
    have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) hd0
    linarith
  have hsin_h_ge : (28 / 100 : ℝ) < Real.sin (d / 2) := by
    have hcut : (28 / 100 : ℝ) < Real.sin (71 / 250) := by
      have h1 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 71) (den := 250) (by decide))).1
      have hlt : 28 * S < 100 * (FixedIv.sin (FixedIv.ofFrac 71 250)).lo := by decide +kernel
      have hdiv : ((28 * S : Int) : ℝ) / (S : ℝ) < ((100 * (FixedIv.sin (FixedIv.ofFrac 71 250)).lo : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
    have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) (by linarith : 71 / 250 ≤ d / 2)
    linarith
  -- Show `z(x)` stays in `(1, 4)` for all `x ∈ [M0, r1]` (since `z(x)` is convex in `x`, max at endpoints `M0, r1`):
  have hz_id (x : ℝ) : ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4 =
      ((x - r2 * Real.cos d) ^ 2 + (r2 * Real.sin d) ^ 2) / 4 := by
    have h := Real.sin_sq_add_cos_sq d; linear_combination -(r2 ^ 2 / 4) * h
  have hz_gt1 (x : ℝ) (hx : M0 ≤ x) : 1 < ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4 := by
    have h1mc : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (d / 2)]
    rw [h1mc]
    have hxr : M0 ^ 2 ≤ x * r2 := by nlinarith
    have hM2 : (128 / 10 : ℝ) < M0 ^ 2 := by nlinarith
    have hs2 : (784 / 10000 : ℝ) < Real.sin (d / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (x - r2)]
  have hz_M0_lt4 : ((M0 - r2) ^ 2 + 2 * M0 * r2 * (1 - Real.cos d)) / 4 < 4 := by
    by_cases hc : M0 ≤ r2 * Real.cos d
    · rw [hz_id M0]
      have h1 : (M0 - r2 * Real.cos d) ^ 2 + (r2 * Real.sin d) ^ 2 = r2 ^ 2 - M0 * (2 * r2 * Real.cos d - M0) := by
        linear_combination r2 ^ 2 * Real.sin_sq_add_cos_sq d
      rw [h1]
      have hprod : M0 ^ 2 ≤ M0 * (2 * r2 * Real.cos d - M0) := by nlinarith
      nlinarith
    · push Not at hc
      rw [hz_id M0]; rw [hz_id r1] at hz4
      have : (M0 - r2 * Real.cos d) ^ 2 ≤ (r1 - r2 * Real.cos d) ^ 2 := by nlinarith
      linarith
  have hz_lt4 (x : ℝ) (hx0 : M0 ≤ x) (hx1 : x ≤ r1) : ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4 < 4 := by
    rw [hz_id x]; rw [hz_id M0] at hz_M0_lt4; rw [hz_id r1] at hz4
    have hsq : (x - r2 * Real.cos d) ^ 2 ≤ max ((M0 - r2 * Real.cos d) ^ 2) ((r1 - r2 * Real.cos d) ^ 2) := by
      by_cases h : x ≤ r2 * Real.cos d
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    rcases max_cases ((M0 - r2 * Real.cos d) ^ 2) ((r1 - r2 * Real.cos d) ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [hm] at hsq <;> linarith
  -- Apply `monotoneOn_of_hasDerivWithinAt_nonneg` on `[M0, r1]`.
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc M0 r1) :
      let z := ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4
      HasDerivAt (radialDescentFn r2 d) ((1 / 2) * r2 * Real.sin d -
        (2 - z) * (x - r2 * Real.cos d) / (2 * Real.sqrt (z * (4 - z)))) x := by
    intro z
    have hz1_x : 1 < z := hz_gt1 x hx.1
    have hz4_x : z < 4 := hz_lt4 x hx.1 hx.2
    have hrad : 0 < z * (4 - z) := mul_pos (by linarith) (sub_pos.mpr hz4_x)
    have hzd : HasDerivAt (fun t => ((t - r2) ^ 2 + 2 * t * r2 * (1 - Real.cos d)) / 4)
        ((x - r2 * Real.cos d) / 2) x := by
      have h1 := ((((hasDerivAt_id x).sub_const r2).pow 2).add
        (((hasDerivAt_id x).const_mul 2).mul_const (r2 * (1 - Real.cos d)))).div_const 4
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by
        dsimp only [Pi.add_apply, Pi.pow_apply, id_eq]; ring)).congr_deriv
        (by dsimp only [id_eq]; norm_num; ring)
    have hq : HasDerivAt (fun t =>
        (((t - r2) ^ 2 + 2 * t * r2 * (1 - Real.cos d)) / 4) *
        (4 - ((t - r2) ^ 2 + 2 * t * r2 * (1 - Real.cos d)) / 4))
        ((2 - z) * (x - r2 * Real.cos d)) x := by
      have h := hzd.mul ((hasDerivAt_const x (4 : ℝ)).sub hzd)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by dsimp only [Pi.sub_apply, z]; ring)
    have hrt := hq.sqrt hrad.ne'
    have hlin : HasDerivAt (fun t => (1 / 2) * t * r2 * Real.sin d) ((1 / 2) * r2 * Real.sin d) x := by
      have h := (((hasDerivAt_id x).const_mul (1 / 2)).mul_const r2).mul_const (Real.sin d)
      exact h.congr_deriv (by ring)
    have htot := hlin.sub hrt
    exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hmono : MonotoneOn (radialDescentFn r2 d) (Set.Icc M0 r1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hxm := interior_subset hx
    rw [(hderiv x hxm).deriv]
    set z := ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4
    have hz1 : 1 < z := hz_gt1 x hxm.1
    have hz4x : z < 4 := hz_lt4 x hxm.1 hxm.2
    have hrad : 0 < z * (4 - z) := mul_pos (by linarith) (sub_pos.mpr hz4x)
    have hrt_pos : 0 < Real.sqrt (z * (4 - z)) := Real.sqrt_pos.mpr hrad
    have hmain : (96 / 100 : ℝ) < (1 / 2) * r2 * Real.sin d := by nlinarith only [hM0_gt, hr2, hsin_d_ge]
    by_cases hsign : (2 - z) * (x - r2 * Real.cos d) ≤ 0
    · have hdiv_le : (2 - z) * (x - r2 * Real.cos d) / (2 * Real.sqrt (z * (4 - z))) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hsign (by positivity)
      linarith
    · push Not at hsign
      have hxc : r2 * Real.cos d < x := by
        by_contra hle; push Not at hle
        have h4z : 4 * z = r2 ^ 2 - x * (2 * r2 * Real.cos d - x) := by
          have := hz_id x; dsimp only [z] at this ⊢
          linear_combination 4 * this + r2 ^ 2 * Real.sin_sq_add_cos_sq d
        have hprod : x ^ 2 ≤ x * (2 * r2 * Real.cos d - x) := by nlinarith only [hxm.1, hM0_gt, hle]
        have hz_lt2 : z < 2 := by nlinarith only [h4z, hprod, hxm.1, hr2, hr2S, hM0_gt, hS0_lt]
        nlinarith only [hsign, hle, hz_lt2]
      have hz_lt2 : z < 2 := by nlinarith only [hsign, hxc]
      have hx_le_2rz : x - r2 * Real.cos d ≤ 2 * Real.sqrt z := by
        have hsq : (x - r2 * Real.cos d) ^ 2 ≤ 4 * z := by
          have := hz_id x; dsimp only [z] at this ⊢; nlinarith only [this, sq_nonneg (r2 * Real.sin d)]
        have h2 : (x - r2 * Real.cos d) ^ 2 ≤ (2 * Real.sqrt z) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
        nlinarith only [h2, Real.sqrt_nonneg z, hxc]
      have hquot_le : (2 - z) * (x - r2 * Real.cos d) / (2 * Real.sqrt (z * (4 - z))) ≤ 10 / 14 := by
        rw [div_le_iff₀ (by positivity)]
        have hrt_mul : Real.sqrt (z * (4 - z)) = Real.sqrt z * Real.sqrt (4 - z) :=
          Real.sqrt_mul (by linarith) (4 - z)
        rw [hrt_mul]
        have h4z_ge : (14 / 10 : ℝ) < Real.sqrt (4 - z) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith
        have hrz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr (by linarith)
        have h1 : (2 - z) * (x - r2 * Real.cos d) ≤ 1 * (2 * Real.sqrt z) :=
          mul_le_mul (by linarith) hx_le_2rz (by linarith) (by norm_num)
        nlinarith only [h1, h4z_ge, hrz_pos]
      linarith only [hmain, hquot_le]
  exact hmono ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1

/-- **Full 2-Variable Radial Descent (`ellMFn` Lower Bound)**:
for ANY `r₁, r₂ ∈ [M₀, S₀]` and `d ∈ [71/125, 2 arcsin(2/M₀))` with `z < 4`,
`ellMFn d ≤ (1/2) r₁ r₂ sin d - √(z (4 - z))`. -/
theorem radial_descent_ellM {r1 r2 d : ℝ}
    (hr1 : M0 ≤ r1) (hr1S : r1 ≤ S0) (hr2 : M0 ≤ r2) (hr2S : r2 ≤ S0)
    (hd0 : 71 / 125 ≤ d) (hd1 : d < 2 * Real.arcsin (2 / M0))
    (hz4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4 < 4) :
    let z := ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4
    ellMFn d ≤ (1 / 2) * r1 * r2 * Real.sin d - Real.sqrt (z * (4 - z)) := by
  intro z
  have h1 := radial_descent_one_var hr1 hr1S hr2 hr2S hd0 hd1 hz4
  have hzM_lt4 : ((r2 - M0) ^ 2 + 2 * r2 * M0 * (1 - Real.cos d)) / 4 < 4 := by
    have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    have hS0_lt : S0 < 448 / 100 := by
      have hsq : S0 ^ 2 < (448 / 100 : ℝ) ^ 2 := by rw [S0_sq_eq]; unfold Q0 upperRadius upperRadiusQ; norm_num
      nlinarith [show 0 ≤ S0 by unfold S0; exact Real.sqrt_nonneg _]
    have hz_id (x : ℝ) : ((x - r2) ^ 2 + 2 * x * r2 * (1 - Real.cos d)) / 4 =
        ((x - r2 * Real.cos d) ^ 2 + (r2 * Real.sin d) ^ 2) / 4 := by
      linear_combination -(r2 ^ 2 / 4) * Real.sin_sq_add_cos_sq d
    have hsym : ((r2 - M0) ^ 2 + 2 * r2 * M0 * (1 - Real.cos d)) / 4 =
        ((M0 - r2) ^ 2 + 2 * M0 * r2 * (1 - Real.cos d)) / 4 := by ring
    rw [hsym, hz_id M0]
    by_cases hc : M0 ≤ r2 * Real.cos d
    · have hsq : (M0 - r2 * Real.cos d) ^ 2 + (r2 * Real.sin d) ^ 2 = r2 ^ 2 - M0 * (2 * r2 * Real.cos d - M0) := by
        linear_combination r2 ^ 2 * Real.sin_sq_add_cos_sq d
      rw [hsq]
      have hprod : M0 ^ 2 ≤ M0 * (2 * r2 * Real.cos d - M0) := by nlinarith
      nlinarith
    · push Not at hc; rw [hz_id r1] at hz4
      have : (M0 - r2 * Real.cos d) ^ 2 ≤ (r1 - r2 * Real.cos d) ^ 2 := by nlinarith
      linarith
  have hM0_leS : M0 ≤ S0 := by
    have hsq : M0 ^ 2 ≤ S0 ^ 2 := by rw [S0_sq_eq]; unfold M0; nlinarith [Q0_gt_four]
    nlinarith [show 0 ≤ M0 by unfold M0; linarith [Q0_gt_four], show 0 ≤ S0 by unfold S0; exact Real.sqrt_nonneg _]
  have h2 := radial_descent_one_var hr2 hr2S le_rfl hM0_leS hd0 hd1 hzM_lt4
  have hsym2 : ((r2 - M0) ^ 2 + 2 * r2 * M0 * (1 - Real.cos d)) / 4 =
      ((M0 - r2) ^ 2 + 2 * M0 * r2 * (1 - Real.cos d)) / 4 := by ring
  have hbase : ((M0 - M0) ^ 2 + 2 * M0 * M0 * (1 - Real.cos d)) / 4 = M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
    have h1mc : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (d / 2)]
    rw [h1mc]; ring
  unfold radialDescentFn at h1 h2
  dsimp only at h1 h2
  rw [hsym2, hbase] at h2
  unfold ellMFn
  have hring1 : (1 / 2) * M0 * M0 * Real.sin d = (1 / 2) * M0 ^ 2 * Real.sin d := by ring
  have hring2 : (1 / 2) * r2 * M0 * Real.sin d = (1 / 2) * M0 * r2 * Real.sin d := by ring
  linarith

/-- First and strictly positive second derivative of `ellMFn` on `[71/125, 2 arcsin(2/M₀))`. -/
private theorem ellMFn_deriv_and_deriv2_pos {x : ℝ}
    (hx : x ∈ Set.Ico (71 / 125 : ℝ) (2 * Real.arcsin (2 / M0))) :
    HasDerivAt ellMFn (ellMDeriv x) x ∧ ∃ d2, 0 < d2 ∧ HasDerivAt ellMDeriv d2 x := by
  have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hM0_pos : 0 < M0 := by linarith
  have hM2_ge : (128 / 10 : ℝ) < M0 ^ 2 := by nlinarith
  have hd_lt_12 : x < 12 / 10 := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith [hx.2]
  have hsin_ge : (28 / 100 : ℝ) < Real.sin (x / 2) := by
    have hcut : (28 / 100 : ℝ) < Real.sin (71 / 250) := by
      have h1 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 71) (den := 250) (by decide))).1
      have hlt : 28 * S < 100 * (FixedIv.sin (FixedIv.ofFrac 71 250)).lo := by decide +kernel
      have hdiv : ((28 * S : Int) : ℝ) / (S : ℝ) < ((100 * (FixedIv.sin (FixedIv.ofFrac 71 250)).lo : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
    have hmon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [hd_lt_12, Real.pi_gt_three]) (by linarith [hx.1] : 71 / 250 ≤ x / 2)
    linarith
  have hsin_lt : Real.sin (x / 2) < 2 / M0 := by
    have h2M : 2 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; linarith
    have h2M_nn : -(1 : ℝ) ≤ 2 / M0 := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hM0_pos]
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos])
      (Real.arcsin_le_pi_div_two _) (by linarith [hx.2] : x / 2 < Real.arcsin (2 / M0))
    rwa [Real.sin_arcsin h2M_nn h2M] at h
  set z := M0 ^ 2 * Real.sin (x / 2) ^ 2
  have hz1 : 1 < z := by
    have hs2 : (784 / 10000 : ℝ) < Real.sin (x / 2) ^ 2 := by nlinarith
    dsimp only [z]; nlinarith
  have hz4 : z < 4 := by
    have hmul : M0 * Real.sin (x / 2) < 2 := by rw [mul_comm]; exact (lt_div_iff₀ hM0_pos).mp hsin_lt
    have hnn : 0 ≤ M0 * Real.sin (x / 2) := by nlinarith
    dsimp only [z]; nlinarith [show M0 ^ 2 * Real.sin (x / 2) ^ 2 = (M0 * Real.sin (x / 2)) ^ 2 by ring]
  have hrad : 0 < z * (4 - z) := mul_pos (by linarith) (sub_pos.mpr hz4)
  have hrt_pos : 0 < Real.sqrt (z * (4 - z)) := Real.sqrt_pos.mpr hrad
  have hzd : HasDerivAt (fun t => M0 ^ 2 * Real.sin (t / 2) ^ 2) ((1 / 2) * M0 ^ 2 * Real.sin x) x := by
    have hhalf : HasDerivAt (fun t => t / 2) (1 / 2) x := by simpa using (hasDerivAt_id x).div_const 2
    have h := ((hhalf.sin).pow 2).const_mul (M0 ^ 2)
    apply h.congr_deriv
    have hs2 := Real.sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at hs2
    norm_num; linear_combination -((1 / 2) * M0 ^ 2) * hs2
  have hq : HasDerivAt (fun t => (M0 ^ 2 * Real.sin (t / 2) ^ 2) * (4 - M0 ^ 2 * Real.sin (t / 2) ^ 2))
      ((2 - z) * (M0 ^ 2 * Real.sin x)) x := by
    have h := hzd.mul ((hasDerivAt_const x (4 : ℝ)).sub hzd)
    exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by dsimp only [Pi.sub_apply, z]; ring)
  have hrt := hq.sqrt hrad.ne'
  have hD1 : HasDerivAt ellMFn (ellMDeriv x) x := by
    have h1 := (Real.hasDerivAt_sin x).const_mul ((1 / 2) * M0 ^ 2)
    have htot := h1.sub hrt
    exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by unfold ellMDeriv; dsimp only [z]; field_simp [hrt_pos.ne']; ring)
  refine ⟨hD1, (1 / 2) * M0 ^ 2 * (-Real.sin x + Real.cos x * (z - 2) / Real.sqrt (z * (4 - z)) +
      2 * M0 ^ 2 * Real.sin x ^ 2 / (Real.sqrt (z * (4 - z)) ^ 3)), ?_, ?_⟩
  · have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hd_lt_12, Real.pi_gt_three])
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], by linarith [hd_lt_12, Real.pi_gt_three]⟩
    have hM2sin2 : M0 ^ 2 * Real.sin x ^ 2 = 4 * z * (1 - z / M0 ^ 2) := by
      have hs2 := Real.sin_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at hs2
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      have hdiv : z / M0 ^ 2 = Real.sin (x / 2) ^ 2 := by dsimp only [z]; field_simp [hM0_pos.ne']
      rw [hs2, hdiv]; dsimp only [z]
      linear_combination 4 * M0 ^ 2 * Real.sin (x / 2) ^ 2 * hsc
    have h1mz : (68 / 100 : ℝ) < 1 - z / M0 ^ 2 := by
      rw [lt_sub_comm, div_lt_iff₀ (sq_pos_of_pos hM0_pos)]; nlinarith
    apply mul_pos (by positivity)
    have hnum_pos : 0 < 2 * M0 ^ 2 * Real.sin x ^ 2 - Real.sin x * Real.sqrt (z * (4 - z)) ^ 3 +
        Real.cos x * (z - 2) * (z * (4 - z)) := by
      by_cases hz2 : 2 ≤ z
      · have hterm3 : 0 ≤ Real.cos x * (z - 2) * (z * (4 - z)) := mul_nonneg (mul_nonneg hcos_pos.le (by linarith)) hrad.le
        have hrt3 : Real.sqrt (z * (4 - z)) ^ 3 ≤ 8 := by
          have hle4 : z * (4 - z) ≤ 2 ^ 2 := by nlinarith [sq_nonneg (z - 2)]
          have hle2 : Real.sqrt (z * (4 - z)) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hle4⟩
          calc Real.sqrt (z * (4 - z)) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hrt_pos.le hle2 3
            _ = 8 := by norm_num
        have hsin_le1 : Real.sin x ≤ 1 := Real.sin_le_one x
        have h2M : 10 < 2 * M0 ^ 2 * Real.sin x ^ 2 := by
          rw [show 2 * M0 ^ 2 * Real.sin x ^ 2 = 2 * (M0 ^ 2 * Real.sin x ^ 2) by ring, hM2sin2]; nlinarith
        nlinarith
      · push Not at hz2
        have h1mz2 : (84 / 100 : ℝ) < 1 - z / M0 ^ 2 := by
          rw [lt_sub_comm, div_lt_iff₀ (sq_pos_of_pos hM0_pos)]; nlinarith
        have h2M : (672 / 100 : ℝ) * z < 2 * M0 ^ 2 * Real.sin x ^ 2 := by
          rw [show 2 * M0 ^ 2 * Real.sin x ^ 2 = 2 * (M0 ^ 2 * Real.sin x ^ 2) by ring, hM2sin2]; nlinarith
        have hcos_le1 : Real.cos x ≤ 1 := Real.cos_le_one x
        have h2z_le : (2 - z) * (z * (4 - z)) ≤ 3 * z := by nlinarith [sq_nonneg (z - 1)]
        have hsin_le : Real.sin x ≤ 2 * Real.sqrt z / M0 := by
          have hsq : Real.sin x ^ 2 ≤ (2 * Real.sqrt z / M0) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
            rw [le_div_iff₀ (sq_pos_of_pos hM0_pos), mul_comm, hM2sin2]
            have : 0 ≤ z / M0 ^ 2 := div_nonneg (by linarith) (sq_nonneg M0)
            nlinarith
          nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg z)) hM0_pos.le]
        have hpoly36 : z ^ 2 * (4 - z) ^ 3 ≤ 36 := by
          have hbern : 36 - z ^ 2 * (4 - z) ^ 3 = 1908 / 3125 + (z - 8 / 5) ^ 2 *
              (2913 / 125 * (2 - z) ^ 3 + 9074 / 125 * (2 - z) ^ 2 * (z - 1) +
               8684 / 125 * (2 - z) * (z - 1) ^ 2 + 2648 / 125 * (z - 1) ^ 3) := by ring
          have hu : 0 ≤ 2 - z := by linarith
          have hv : 0 ≤ z - 1 := by linarith
          have hnn : 0 ≤ 36 - z ^ 2 * (4 - z) ^ 3 := by rw [hbern]; positivity
          linarith
        have hrz4 : z * Real.sqrt (4 - z) ^ 3 ≤ 6 := by
          have hsq : (z * Real.sqrt (4 - z) ^ 3) ^ 2 ≤ 6 ^ 2 := by
            have h3 : (Real.sqrt (4 - z) ^ 3) ^ 2 = (4 - z) ^ 3 := by
              rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by linarith)]
            rw [mul_pow, h3]; linarith
          nlinarith [Real.sqrt_nonneg (4 - z), show 0 ≤ z * Real.sqrt (4 - z) ^ 3 by positivity]
        have hrt_mul : Real.sqrt (z * (4 - z)) ^ 3 = z * Real.sqrt z * Real.sqrt (4 - z) ^ 3 := by
          rw [Real.sqrt_mul (by linarith), mul_pow, show Real.sqrt z ^ 3 = Real.sqrt z ^ 2 * Real.sqrt z by ring,
            Real.sq_sqrt (by linarith)]
        have hterm1 : Real.sin x * Real.sqrt (z * (4 - z)) ^ 3 ≤ (336 / 100 : ℝ) * z := by
          rw [hrt_mul]
          have h1 : Real.sin x * (z * Real.sqrt z * Real.sqrt (4 - z) ^ 3) ≤
              (2 * Real.sqrt z / M0) * (z * Real.sqrt z * Real.sqrt (4 - z) ^ 3) :=
            mul_le_mul_of_nonneg_right hsin_le (by positivity)
          have h2 : (2 * Real.sqrt z / M0) * (z * Real.sqrt z * Real.sqrt (4 - z) ^ 3) =
              (2 / M0) * z * (z * Real.sqrt (4 - z) ^ 3) := by
            have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ z)
            have hmul : (2 * Real.sqrt z / M0) * (z * Real.sqrt z * Real.sqrt (4 - z) ^ 3) =
                (2 / M0) * z * (Real.sqrt z ^ 2 * Real.sqrt (4 - z) ^ 3) := by ring
            rw [hmul, hsq]
          have h2M : 2 / M0 ≤ 56 / 100 := by rw [div_le_iff₀ hM0_pos]; linarith
          rw [h2] at h1
          have h3 : (2 / M0) * z * (z * Real.sqrt (4 - z) ^ 3) ≤ (56 / 100) * z * 6 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2M (by linarith)) hrz4 (by positivity) (by positivity)
          linarith only [h1, h3]
        have hcos_term : Real.cos x * (z - 2) * (z * (4 - z)) ≥ -(3 * z) := by
          have h1 : Real.cos x * ((2 - z) * (z * (4 - z))) ≤ 1 * (3 * z) :=
            mul_le_mul hcos_le1 h2z_le (mul_nonneg (by linarith) hrad.le) (by norm_num)
          linarith only [h1]
        linarith only [h2M, hterm1, hcos_term, hz1]
    have hrewrite : -Real.sin x + Real.cos x * (z - 2) / Real.sqrt (z * (4 - z)) +
        2 * M0 ^ 2 * Real.sin x ^ 2 / Real.sqrt (z * (4 - z)) ^ 3 =
        (2 * M0 ^ 2 * Real.sin x ^ 2 - Real.sin x * Real.sqrt (z * (4 - z)) ^ 3 +
          Real.cos x * (z - 2) * (z * (4 - z))) / Real.sqrt (z * (4 - z)) ^ 3 := by
      have hsq : Real.sqrt (z * (4 - z)) ^ 2 = z * (4 - z) := Real.sq_sqrt hrad.le
      field_simp [hrt_pos.ne']; linear_combination Real.cos x * (z - 2) * hsq
    rw [hrewrite]; exact div_pos hnum_pos (pow_pos hrt_pos 3)
  · have hnum := (hzd.sub_const 2).mul ((Real.hasDerivAt_sin x).const_mul (M0 ^ 2))
    have hquot := hnum.div (hrt.const_mul 2) (by positivity)
    have hfirst := (Real.hasDerivAt_cos x).const_mul ((1 / 2) * M0 ^ 2)
    have htot := hfirst.add hquot
    refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    set R := Real.sqrt (z * (4 - z))
    have hR : R ≠ 0 := hrt_pos.ne'
    have hsq : R ^ 2 = z * (4 - z) := Real.sq_sqrt hrad.le
    change (1 / 2) * M0 ^ 2 * -Real.sin x +
        (((1 / 2 * M0 ^ 2 * Real.sin x) * (M0 ^ 2 * Real.sin x) + (z - 2) * (M0 ^ 2 * Real.cos x)) * (2 * R) -
          ((z - 2) * (M0 ^ 2 * Real.sin x)) * (2 * ((2 - z) * (M0 ^ 2 * Real.sin x) / (2 * R)))) /
          (2 * R) ^ 2 =
        (1 / 2) * M0 ^ 2 * (-Real.sin x + Real.cos x * (z - 2) / R + 2 * M0 ^ 2 * Real.sin x ^ 2 / R ^ 3)
    have hdiff : ((1 / 2) * M0 ^ 2 * -Real.sin x +
        (((1 / 2 * M0 ^ 2 * Real.sin x) * (M0 ^ 2 * Real.sin x) + (z - 2) * (M0 ^ 2 * Real.cos x)) * (2 * R) -
          ((z - 2) * (M0 ^ 2 * Real.sin x)) * (2 * ((2 - z) * (M0 ^ 2 * Real.sin x) / (2 * R)))) /
          (2 * R) ^ 2) -
        ((1 / 2) * M0 ^ 2 * (-Real.sin x + Real.cos x * (z - 2) / R + 2 * M0 ^ 2 * Real.sin x ^ 2 / R ^ 3)) =
        M0 ^ 4 * Real.sin x ^ 2 * (R ^ 2 - z * (4 - z)) / (4 * R ^ 3) := by
      field_simp [hR]; ring
    rw [hsq, sub_self, mul_zero, zero_div] at hdiff
    linarith

/-- **Strict Convexity of `ellMFn` on `[71/125, 2 arcsin(2/M₀))`**:
proves `ellMFn d₀ + ellMDeriv d₀ * (d - d₀) ≤ ellMFn d` on the full domain. -/
theorem ellMFn_tangent_le {d0 d : ℝ}
    (hd0 : d0 ∈ Set.Ioo (71 / 125 : ℝ) (2 * Real.arcsin (2 / M0)))
    (hd : d ∈ Set.Ico (71 / 125 : ℝ) (2 * Real.arcsin (2 / M0))) :
    ellMFn d0 + ellMDeriv d0 * (d - d0) ≤ ellMFn d := by
  let b' := (max d0 d + 2 * Real.arcsin (2 / M0)) / 2
  have hsub_dom : Set.Icc (71 / 125 : ℝ) b' ⊆ Set.Ico (71 / 125 : ℝ) (2 * Real.arcsin (2 / M0)) := fun x hx =>
    ⟨hx.1, lt_of_le_of_lt hx.2 (by dsimp only [b']; linarith [max_lt hd0.2 hd.2])⟩
  have hmonoD : MonotoneOn ellMDeriv (Set.Icc (71 / 125 : ℝ) b') := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (ellMFn_deriv_and_deriv2_pos (hsub_dom hx)).2.choose_spec.2.continuousAt.continuousWithinAt)
      (fun x hx => (ellMFn_deriv_and_deriv2_pos (hsub_dom (interior_subset hx))).2.choose_spec.2.differentiableAt.differentiableWithinAt)
    intro x hx
    obtain ⟨d2, hd2_pos, hd2⟩ := (ellMFn_deriv_and_deriv2_pos (hsub_dom (interior_subset hx))).2
    rw [hd2.deriv]; exact hd2_pos.le
  have hconv : ConvexOn ℝ (Set.Icc (71 / 125 : ℝ) b') ellMFn := by
    have hmon_deriv : MonotoneOn (deriv ellMFn) (interior (Set.Icc (71 / 125 : ℝ) b')) := by
      intro x hx y hy hxy
      rw [(ellMFn_deriv_and_deriv2_pos (hsub_dom (interior_subset hx))).1.deriv,
          (ellMFn_deriv_and_deriv2_pos (hsub_dom (interior_subset hy))).1.deriv]
      exact hmonoD (interior_subset hx) (interior_subset hy) hxy
    exact hmon_deriv.convexOn_of_deriv (convex_Icc _ _)
      (fun x hx => (ellMFn_deriv_and_deriv2_pos (hsub_dom hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (ellMFn_deriv_and_deriv2_pos (hsub_dom (interior_subset hx))).1.differentiableAt.differentiableWithinAt)
  exact convex_tangent_le hconv
    ⟨hd0.1, by dsimp only [b']; linarith [le_max_left d0 d, max_lt hd0.2 hd.2]⟩
    (ellMFn_deriv_and_deriv2_pos ⟨hd0.1.le, hd0.2⟩).1
    ⟨hd.1, by dsimp only [b']; linarith [le_max_right d0 d, max_lt hd0.2 hd.2]⟩

/-- Soundness of `Frontend.IntervalChecks.ellMValDerIv`. -/
theorem ellMValDerIv_sound {dIv vIv dpIv : FixedIv} {d : ℝ}
    (he : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv dIv = some (vIv, dpIv)) (hd : dIv.Contains d) :
    vIv.Contains (ellMFn d) ∧ dpIv.Contains (ellMDeriv d) := by
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv at he
  set m2 := FixedIv.sq m30Iv
  set sh := FixedIv.sin (FixedIv.divPosInt dIv 2)
  set zIv := FixedIv.mul m2 (FixedIv.sq sh)
  set radIv := FixedIv.mul zIv (FixedIv.sub (FixedIv.ofInt 4) zIv)
  by_cases hbad : (zIv.lo ≤ 0 || 4 * S ≤ zIv.hi || radIv.lo ≤ 0) = true
  · simp [m2, sh, zIv, radIv, hbad] at he
  simp only [m2, sh, zIv, radIv, hbad, Bool.false_eq_true, ↓reduceIte] at he
  change (match fastSqrt radIv with
    | none => none
    | some r =>
      match FixedIv.div (FixedIv.mul (FixedIv.sub zIv (FixedIv.ofInt 2))
          (FixedIv.mul m2 (FixedIv.sin dIv))) (FixedIv.scaleInt 2 r) with
      | none => none
      | some t2 =>
        some (FixedIv.sub (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.sin dIv)) 2) r,
              FixedIv.add (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.cos dIv)) 2) t2)) = some (vIv, dpIv) at he
  cases hrt : fastSqrt radIv with
  | none => simp [hrt] at he
  | some rIv =>
    simp only [hrt] at he
    cases ht2 : FixedIv.div (FixedIv.mul (FixedIv.sub zIv (FixedIv.ofInt 2))
        (FixedIv.mul m2 (FixedIv.sin dIv))) (FixedIv.scaleInt 2 rIv) with
    | none => simp [ht2] at he
    | some t2 =>
      simp only [ht2, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      have hm2C : m2.Contains (M0 ^ 2) := FixedIv.sq_contains m30Iv_contains
      have hd2C : (FixedIv.divPosInt dIv 2).Contains (d / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
      have hzC : zIv.Contains (M0 ^ 2 * Real.sin (d / 2) ^ 2) :=
        FixedIv.mul_contains hm2C (FixedIv.sq_contains (FixedIv.sin_contains hd2C))
      have h4C : (FixedIv.ofInt 4).Contains (4 : ℝ) := by
        simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 4
      have hradC : radIv.Contains ((M0 ^ 2 * Real.sin (d / 2) ^ 2) * (4 - M0 ^ 2 * Real.sin (d / 2) ^ 2)) :=
        FixedIv.mul_contains hzC (FixedIv.sub_contains h4C hzC)
      have hrtC := (fastSqrt_contains hrt hradC).1
      have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
        simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
      have ht2C := (FixedIv.div_contains ht2
        (FixedIv.mul_contains (FixedIv.sub_contains hzC h2C) (FixedIv.mul_contains hm2C (FixedIv.sin_contains hd)))
        (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hrtC)).1
      constructor
      · unfold ellMFn
        have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains hm2C (FixedIv.sin_contains hd))
        have hsub := FixedIv.sub_contains h1 hrtC
        convert hsub using 1; norm_num; ring
      · unfold ellMDeriv
        have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains hm2C (FixedIv.cos_contains hd))
        have hadd := FixedIv.add_contains h1 ht2C
        convert hadd using 1; norm_num; ring

private theorem ellMDeriv_ge12_of_mem {num : Int}
    (hmem : num ∈ ([1146304821, 1148834294, 1179091236, 1160390639] : List Int))
    {vIv dpIv : FixedIv}
    (hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv (FixedIv.ofFrac num 1000000000) = some (vIv, dpIv))
    (hdpC : dpIv.Contains (ellMDeriv ((num : ℝ) / 1000000000))) :
    (12 : ℝ) ≤ ellMDeriv ((num : ℝ) / 1000000000) := by
  have hchk := List.all_eq_true.mp checkEllMDerivGt12_ok num hmem
  rw [hell] at hchk
  have hlo : 12 * S < dpIv.lo := of_decide_eq_true hchk
  have hdiv : ((12 * S : Int) : ℝ) / (S : ℝ) < (dpIv.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlo) S_pos_real
  have h12 : ((12 * S : Int) : ℝ) / (S : ℝ) = (12 : ℝ) := by
    push_cast; rw [mul_div_cancel_right₀ _ S_ne_zero_real]
  rw [h12] at hdiv
  exact le_of_lt (hdiv.trans_le hdpC.1)

/-- **Direct `short_sep` Single-Cap Realization on `D`** (`C_12..C_15`):
connects ANY `g`-face contiguous `SOO` fan around a shell site `s` (with `n = D.B - g ∈ {12, 13, 14, 15}`
and `D.faces.card - g ≤ fRem`) directly into `Frontend.IntervalChecks.checkShortSepSingleCaps_ok`,
yielding `False`. -/
theorem short_sep_single_cap_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {g n fRem : ℕ}
    (hg1 : 1 ≤ g) (hgB : g < D.B) (hn_eq : n = D.B - g) (hf_le : D.faces.card - g ≤ fRem)
    (hall : ∀ j : Fin g, boundaryEdgeApex D (ownerStep D j.val a) = s)
    (hshort : chainPolarSpan D g a < 2 * Real.arcsin (2 / M0))
    {tauN gN gD : Int}
    (hRow : (n, fRem, tauN, gN, gD) ∈
      ([(12, 38, 1169837685, 1, 2), (13, 35, 1146511781, 7, 10),
        (14, 34, 1128410974, 3, 20), (15, 33, 1113647128, 1, 5)] : List (Nat × Nat × Int × Int × Int))) :
    False := by
  have hchk := checkShortSepSingleCaps_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkShortSepSingleCaps at hchk
  have hrowOk := List.all_eq_true.mp hchk (n, fRem, tauN, gN, gD) hRow
  clear hchk
  dsimp only at hrowOk
  set cutIv := FixedIv.ofFrac 71 125
  set twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  set m2 := FixedIv.sq m30Iv
  set sinCut := FixedIv.sin cutIv
  set tauIv := FixedIv.ofFrac tauN 1000000000
  set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi tauIv) (n : Int)
  generalize hown : ownerFnIv q30Iv dlIv = ownRes at hrowOk
  cases ownRes with
  | none => simp only at hrowOk; cases hrowOk
  | some q4 =>
    rcases q4 with ⟨_, _, hvIv, hpIv⟩
    generalize hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv tauIv = ellRes at hrowOk
    cases ellRes with
    | none => simp only at hrowOk; cases hrowOk
    | some evp =>
      rcases evp with ⟨evIv, epIv⟩
      dsimp only at hrowOk
      set cLo := min hpIv.lo epIv.lo
      by_cases hbad : (cLo ≤ 0 || tauIv.lo ≤ cutIv.hi || twoAsin2M.lo ≤ tauIv.hi) = true
      · rw [ite_eq_left hbad] at hrowOk; cases hrowOk
      rw [ite_eq_right hbad] at hrowOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrowOk
      have hparams : 12 ≤ n ∧ 0 < gN ∧ 0 < gD := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
        rcases hRow with ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ |
          ⟨rfl, _, _, rfl, rfl⟩ | ⟨rfl, _, _, rfl, rfl⟩ <;> decide
      have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
        induction t with
        | zero => simp [ownerStep, boundaryShift_zero]
        | succ m ih =>
          have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
            (Function.iterate_succ_apply' D.boundary.next m x).symm
          rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
      let fanE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin g => ownerStep D j.val a)
      let remE : Finset (Fin D.B) := Finset.univ \ fanE
      let fanF : Finset D.Face := Finset.univ.image (fun j : Fin g => boundaryEdgeFace D (ownerStep D j.val a))
      have hinj_e : Set.InjOn (fun j : Fin g => ownerStep D j.val a) ((Finset.univ : Finset (Fin g)) : Set (Fin g)) :=
        fun i _ j _ h => by
          dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
          exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
      have hinj_f : Function.Injective (fun j : Fin g => boundaryEdgeFace D (ownerStep D j.val a)) := by
        intro i j hij
        dsimp only at hij
        have hv1 := boundaryEdgeFace_val D (ownerStep D i.val a)
        have hv2 := boundaryEdgeFace_val D (ownerStep D j.val a)
        rw [hij] at hv1
        have h1 : D.boundary.owner (ownerStep D i.val a) ∈ (boundaryEdgeFace D (ownerStep D j.val a)).val := by
          rw [hv1]; simp
        have h2 : D.boundary.owner (D.boundary.next (ownerStep D i.val a)) ∈ (boundaryEdgeFace D (ownerStep D j.val a)).val := by
          rw [hv1]; simp
        rw [hv2, hall j] at h1 h2
        have hnot_s1 : D.boundary.owner (ownerStep D i.val a) ≠ s :=
          fun h => (boundaryEdgeApex_spec D (ownerStep D i.val a)).2.1 (by rw [hall i, h])
        have hnot_s2 : D.boundary.owner (D.boundary.next (ownerStep D i.val a)) ≠ s :=
          fun h => (boundaryEdgeApex_spec D (ownerStep D i.val a)).2.2 (by rw [hall i, h])
        simp only [Finset.mem_insert, Finset.mem_singleton, hnot_s1, hnot_s2, or_false] at h1 h2
        have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
        have hne_i : D.boundary.owner (ownerStep D i.val a) ≠ D.boundary.owner (D.boundary.next (ownerStep D i.val a)) :=
          D.boundary.neighbor_labels_ne (by omega) _
        have hcase : ownerStep D i.val a = ownerStep D j.val a := by
          rcases h1 with h1 | h1
          · exact D.owner_injective h1
          · rcases h2 with h2 | h2
            · exfalso
              have hi_eq := D.owner_injective h1
              have hj_eq := D.owner_injective h2
              rw [hi_eq] at hj_eq
              exact D.boundary.next_next_ne_self (by omega) (ownerStep D j.val a) hj_eq
            · exact (hne_i (h1.trans h2.symm)).elim
        exact hinj_e (Finset.mem_univ i) (Finset.mem_univ j) hcase
      have hfanE_card : fanE.card = g := by
        unfold fanE; rw [Finset.card_image_of_injOn hinj_e]; simp
      have hremE_card : remE.card = n := by
        unfold remE; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hfanE_card]; omega
      have hfanF_card : fanF.card = g := by
        unfold fanF; rw [Finset.card_image_of_injective _ hinj_f]; simp
      have hF_rem_le : (Finset.univ \ fanF : Finset D.Face).card ≤ fRem := by
        have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hfanF_card]; omega
      -- Core telescoping inequality on `D`:
      -- `(∑ j ∈ remE, scaledSectorArea D j + cross(p_0, p_g)/2 - orient(s', p_0, p_g)/2) / U² ≤ fRem * A0`.
      have hgeom_cap : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
          (cross (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2 -
          orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2) / upperRadius ^ 2 ≤
          (fRem : ℝ) * A0 := by
        have htel := fan_sector_face_telescope D hT.1 hg1 hgB hall
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ fanF) ∪ fanF := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hsec_fan : (∑ j ∈ fanE, scaledSectorArea D j) = ∑ j : Fin g, scaledSectorArea D (ownerStep D j.val a) := by
          unfold fanE; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have hface_fan : (∑ f ∈ fanF, scaledFaceArea D f) = ∑ j : Fin g, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)) := by
          unfold fanF; rw [Finset.sum_image (fun i _ j _ h => hinj_f h)]
        have hdiff_eq : (∑ j ∈ remE, scaledSectorArea D j) +
            (cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2 -
            orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2) =
            ∑ f ∈ Finset.univ \ fanF, scaledFaceArea D f := by
          have hB5 := lemma_B5_area_telescoping D
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hsec_fan] at hB5
          rw [hpartF, Finset.sum_union disjoint_sdiff_self_left, hface_fan] at hB5
          rw [← htel, Finset.sum_sub_distrib]; linarith
        rw [← add_div, hdiff_eq, Finset.sum_div]
        calc
          _ ≤ ∑ _ ∈ Finset.univ \ fanF, A0 := Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
          _ = ((Finset.univ \ fanF : Finset D.Face).card : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (fRem : ℝ) * A0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hF_rem_le) A0_pos.le
      set dCap := chainPolarSpan D g a
      have hdCap_pos : 0 < dCap := by
        unfold dCap chainPolarSpan
        exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hrem_sum : (∑ j ∈ remE, scaledPolarGap D j) = 2 * Real.pi - dCap := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ fanE := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hfan_sum : (∑ j ∈ fanE, scaledPolarGap D j) = dCap := by
          unfold fanE dCap chainPolarSpan; rw [Finset.sum_image (fun i hi j hj h => hinj_e hi hj h)]
        have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, hfan_sum] at h2pi; linarith
      -- Bounding the cap term via `heron_two_edge_cap_bound`:
      have ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a) := by
        have hsp := boundaryEdgeApex_spec D a
        have h0 : boundaryEdgeApex D a = s := by simpa [ownerStep] using hall ⟨0, by omega⟩
        rw [h0] at hsp; exact adjacent_of_face D (boundaryEdgeFace D a) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D a)
      have hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D g a)) := by
        set kLast := ownerStep D (g - 1) a
        have hstep : D.boundary.next kLast = ownerStep D g a := by
          dsimp only [kLast]; rw [show g = (g - 1) + 1 by omega]
          exact (Function.iterate_succ_apply' D.boundary.next (g - 1) a).symm
        have hsp := boundaryEdgeApex_spec D kLast
        have hlast : boundaryEdgeApex D kLast = s := hall ⟨g - 1, by omega⟩
        rw [hlast, hstep] at hsp
        have hmr := boundaryEdgeFace_mem_right D kLast; rw [hstep] at hmr
        exact adjacent_of_face D (boundaryEdgeFace D kLast) hsp.2.2 hsp.1 hmr
      set p0 := scaledCenter D (D.boundary.owner a)
      set pG := scaledCenter D (D.boundary.owner (ownerStep D g a))
      set r1 := scaledNormRadius D (D.boundary.owner a)
      set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D g a))
      have hr1 := lemma_B1_radial_band D hT.1 a
      have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D g a)
      have hid := chainPolarSpan_angle_identity D hT.1 a (r := g) (by omega)
      have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
        have h1 := asin2MIv_contains.2
        have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
        have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        linarith [Real.pi_gt_three]
      have hang_eq : angle p0 pG = dCap := by
        have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
      have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin dCap := by
        rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
      have hheron := heron_two_edge_cap_bound upperRadius_pos
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
        (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
      have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) =
          ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 := by
        have h := sqDist_div_U_sq_eq_chordSq p0 pG
        rw [hang_eq, chordSq_eq_cos] at h
        have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
        rw [h4, h]; dsimp only [r1, r2, p0, pG, scaledNormRadius]; ring
      have hz_lt4 : ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4 < 4 := by
        have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
        rw [← hz_eq, div_lt_iff₀ hu4]
        linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
      have hcap_ge_raw : (1 / 2) * r1 * r2 * Real.sin dCap -
          Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
            (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤
          (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
        rw [sub_div, hcr_eq, ← hz_eq]
        have habs := le_abs_self (orient (scaledCenter D s) p0 pG)
        have hdiv : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 ≤
            |orient (scaledCenter D s) p0 pG| / (2 * upperRadius ^ 2) := by
          have : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 =
              orient (scaledCenter D s) p0 pG / (2 * upperRadius ^ 2) := by ring
          rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
        linarith [hheron]
      -- Split on `dCap ≥ 71 / 125` (main convex tangent check) vs `dCap < 71 / 125` (`lowOk` patch).
      by_cases hd_ge : (71 / 125 : ℝ) ≤ dCap
      · have hell_ge := (radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hz_lt4).trans hcap_ge_raw
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        set tauV : ℝ := (tauN : ℝ) / 1000000000
        set dlV : ℝ := (2 * Real.pi - tauV) / (n : ℝ)
        have htauC : tauIv.Contains tauV := FixedIv.ofFrac_contains (by decide)
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
            (FixedIv.sub_contains FixedIv.twoPi_contains htauC)
          simpa only [Int.cast_natCast] using h
        have htau_ge : (71 / 125 : ℝ) < tauV := by
          have h1 := (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)).2
          have hlt : (cutIv.hi : ℝ) / (S : ℝ) < (tauIv.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.1.2) S_pos_real
          exact lt_of_le_of_lt h1 (hlt.trans_le htauC.1)
        have htau_lt : tauV < 2 * Real.arcsin (2 / M0) := by
          have h1 : (tauIv.hi : ℝ) / (S : ℝ) < (twoAsin2M.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hbad.2) S_pos_real
          have h2 : twoAsin2M.Contains (2 * Real.arcsin (2 / M0)) := by
            simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains
          exact lt_of_le_of_lt htauC.2 (h1.trans_le h2.1)
        have hdl_pos : 0 < dlV := by
          dsimp only [dlV]; exact div_pos (by linarith [htau_lt, h2a2M_lt_pi]) (by exact_mod_cast (show 0 < n by omega))
        have hdl_lt : dlV < 2 * Real.arcsin upperRadius := by
          -- Checked directly from the 4 exact rows (`tauN > 1.113`, `n ≥ 12` => `(2π - 1.113)/12 < 0.431 < 0.4396`).
          have htau_gt11 : (111 / 100 : ℝ) < tauV := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
            dsimp only [tauV]
            rcases hRow with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ <;> norm_num
          have h2a := alpha30Iv_contains.1
          have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
          have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hparams.1
          have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
          dsimp only [dlV]; rw [div_lt_iff₀ (by linarith)]; nlinarith
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell htauC
        clear hown hell
        set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
        have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have h1 : (cLo : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo epIv.lo)) S_pos_real.le
          have hring : (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
              (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) := by ring
          rw [hring]; exact h1.trans hhpC.1
        have hc_le_ep : cVal ≤ ellMDeriv tauV :=
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpIv.lo epIv.lo)) S_pos_real.le).trans hepC.1
        have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            cVal * (2 * Real.pi - dCap) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          rw [← hrem_sum, Finset.mul_sum, Finset.sum_div]
          have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV -
              ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) =
              ∑ _ ∈ remE, (threeEdgeH upperRadius dlV -
                ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                  (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) := by
            rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          rw [hconst, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdl_pos hdl_lt hc_le_hp D hT.1 j
        have hcap_tan := ellMFn_tangent_le ⟨htau_ge, htau_lt⟩ ⟨hd_ge, hshort⟩
        have hcap_lb : ellMFn tauV - ellMDeriv tauV * tauV + cVal * dCap ≤ ellMFn dCap := by
          have hmc := mul_le_mul_of_nonneg_right hc_le_ep hdCap_pos.le
          linarith only [hcap_tan, hmc]
        have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            (ellMFn tauV - ellMDeriv tauV * tauV) + 2 * Real.pi * cVal ≤ (fRem : ℝ) * A0 := by
          have hpi_eq : cVal * (2 * Real.pi - dCap) + cVal * dCap = 2 * Real.pi * cVal := by ring
          linarith only [hgeom_cap, hrem_lb, hell_ge, hcap_lb, hpi_eq]
        -- Contradict `hrowOk.1`.
        have hhpC' : hpIv.Contains ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) := by
          rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
            (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
          exact hhpC
        have hscN := scaleNat_contains n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
        have hlowC := FixedIv.add_contains
          (FixedIv.add_contains hscN (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC htauC)))
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo))
        have hgapC := FixedIv.sub_contains hlowC (scaleNat_contains fRem a0Iv_contains)
        have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
          FixedIv.ofFrac_contains hparams.2.2.ne'
        have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
          div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
        have hstrict := fixedIv_lt_of_hi_lt_lo hgC hgapC hrowOk.1
        linarith only [htot_le, hg_pos, hstrict]
      · -- Near-zero branch `0 < dCap < 71 / 125`: closed by `hrowOk.2`.
        push Not at hd_ge
        have hlowOk := hrowOk.2
        clear hown hell hbad hrowOk
        by_cases h1213 : n = 12 ∨ n = 13
        · have hb : (n == 12 || n == 13) = true := by rcases h1213 with rfl | rfl <;> decide
          rw [hb] at hlowOk
          simp only [↓reduceIte, decide_eq_true_eq] at hlowOk
          have hsubC : (FixedIv.sub (FixedIv.sub FixedIv.twoPi (FixedIv.scaleInt (2 * n : Int) alpha30Iv)) cutIv).Contains
              (2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125) := by
            have h2n : (FixedIv.scaleInt (2 * n : Int) alpha30Iv).Contains ((2 * n : ℝ) * Real.arcsin upperRadius) := by
              have h := FixedIv.scaleInt_contains (2 * n : Int) alpha30Iv_contains
              simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
            exact FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains h2n)
              (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))
          have hgt0 : 0 < 2 * Real.pi - (2 * n : ℝ) * Real.arcsin upperRadius - 71 / 125 :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast hlowOk) S_pos_real) hsubC.1
          have hrem_le : 2 * Real.pi - dCap ≤ (n : ℝ) * (2 * Real.arcsin upperRadius) := by
            rw [← hrem_sum]
            calc _ ≤ ∑ _ ∈ remE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                  have hb3 := (lemma_B3_scaled D hT.1 j).2
                  have h1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
                  have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
                  rw [alphaMax_Q0_eq] at h1 h2; linarith
              _ = (n : ℝ) * (2 * Real.arcsin upperRadius) := by rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          linarith
        · have hb : (n == 12 || n == 13) = false := by
            have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
            have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
            simp [beq_false_of_ne h1, beq_false_of_ne h2]
          rw [hb] at hlowOk
          simp only [Bool.false_eq_true, ↓reduceIte] at hlowOk
          set dLowIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi cutIv) (n : Int)
          cases hownL : ownerFnIv q30Iv dLowIv with
          | none => rw [hownL] at hlowOk; cases hlowOk
          | some q4L =>
            rcases q4L with ⟨_, _, hLowIv, hpLowIv⟩
            rw [hownL] at hlowOk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlowOk
            have hn14 : 14 ≤ n := by
              have := hparams.1
              have h1 : n ≠ 12 := fun h => h1213 (Or.inl h)
              have h2 : n ≠ 13 := fun h => h1213 (Or.inr h)
              omega
            set dLow : ℝ := (2 * Real.pi - 71 / 125) / (n : ℝ)
            have hcutC : cutIv.Contains (71 / 125 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)
            have hdLowC : dLowIv.Contains dLow := by
              have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
                (FixedIv.sub_contains FixedIv.twoPi_contains hcutC)
              simpa only [Int.cast_natCast] using h
            have hdLow_pos : 0 < dLow := by
              dsimp only [dLow]; exact div_pos (by linarith only [Real.pi_gt_three]) (by exact_mod_cast (show 0 < n by omega))
            have hdLow_lt : dLow < 2 * Real.arcsin upperRadius := by
              have h2a := alpha30Iv_contains.1
              have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
              have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
              push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
              have hn14R : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn14
              have hpi : Real.pi < 31416 / 10000 := by linarith only [Real.pi_lt_d4]
              dsimp only [dLow]; rw [div_lt_iff₀ (by linarith only [hn14R])]; nlinarith only [h2a, hdiv, hn14R, hpi]
            obtain ⟨_, _, hhLC, hhpLC, _⟩ := ownerFnIv_sound hownL hdLowC
            clear hownL
            have hhpLC' : hpLowIv.Contains ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) := by
              rw [show (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) =
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (radialLogDeriv upperRadius (dLow / 2) * Real.sin dLow + Real.cos dLow) by ring]
              exact hhpLC
            -- Since `hpLow > M0^2 / 2`, the lower bound `n * h_Q((2π - dCap)/n) + (1/2) M0^2 sin dCap - 2`
            -- is DECREASING in `dCap` on `(0, 71/125]`, so its minimum is at `dCap = 71/125`.
            have hhp_gt_halfM2 : (1 / 2) * M0 ^ 2 <
                (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2)) := by
              have hm2H : (FixedIv.divPosInt m2 2).Contains ((1 / 2) * M0 ^ 2) := by
                have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sq_contains m30Iv_contains)
                convert h using 1; norm_num; ring
              have hsubC := FixedIv.sub_contains hhpLC' hm2H
              have hpos : (0 : ℝ) < ((FixedIv.sub hpLowIv (FixedIv.divPosInt m2 2)).lo : ℝ) / (S : ℝ) :=
                div_pos (Int.cast_pos.mpr hlowOk.1) S_pos_real
              linarith only [hsubC.1, hpos]
            have hrem_tan : (n : ℝ) * threeEdgeH upperRadius dLow +
                ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                  (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) * (71 / 125 - dCap) ≤
                (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
              set sL := (1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))
              have h1 : (∑ j ∈ remE, (threeEdgeH upperRadius dLow - sL * dLow + sL * scaledPolarGap D j)) ≤
                  (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
                rw [Finset.sum_div]
                exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdLow_pos hdLow_lt le_rfl D hT.1 j
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
                hremE_card, ← Finset.mul_sum, hrem_sum] at h1
              have hnd : (n : ℝ) * dLow = 2 * Real.pi - 71 / 125 := by
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
                dsimp only [dLow]; field_simp [hn0]
              have hlin : (n : ℝ) * threeEdgeH upperRadius dLow - (n : ℝ) * (sL * dLow) + sL * (2 * Real.pi - dCap) =
                  (n : ℝ) * threeEdgeH upperRadius dLow + sL * (71 / 125 - dCap) := by
                linear_combination -sL * hnd
              linarith only [h1, hlin]
            have hcap_low : (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 - (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
              have hrt_le2 : Real.sqrt ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) *
                  (4 - ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4)) ≤ 2 := by
                apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
                nlinarith only [sq_nonneg ((((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dCap)) / 4) - 2)]
              have hsin_diff : Real.sin (71 / 125) - Real.sin dCap ≤ 71 / 125 - dCap := by
                have h := Real.abs_sin_sub_sin_le (71 / 125) dCap
                have h1 := (abs_le.mp h).2
                rw [abs_of_nonneg (by linarith only [hd_ge])] at h1; exact h1
              have hM2_le : M0 ^ 2 ≤ r1 * r2 := by
                rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith only [Q0_gt_four])
                  (by unfold M0 at *; linarith only [Q0_gt_four, hr1.1])
              have hsin_nn : 0 ≤ Real.sin dCap := Real.sin_nonneg_of_nonneg_of_le_pi hdCap_pos.le
                (by linarith only [hd_ge, Real.pi_gt_three])
              have h1 : (1 / 2) * M0 ^ 2 * Real.sin dCap ≤ (1 / 2) * r1 * r2 * Real.sin dCap := by
                have := mul_le_mul_of_nonneg_right (by linarith only [hM2_le] : (1 / 2) * M0 ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
                linarith only [this]
              have h2 : (1 / 2) * M0 ^ 2 * (Real.sin (71 / 125) - Real.sin dCap) ≤ (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_left hsin_diff (by positivity)
              linarith only [hcap_ge_raw, hrt_le2, h1, h2]
            have hgn_le : (n : ℝ) * threeEdgeH upperRadius dLow + (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 ≤
                (fRem : ℝ) * A0 := by
              have hpos_diff : 0 < 71 / 125 - dCap := by linarith only [hd_ge]
              have hslope_gain : (1 / 2) * M0 ^ 2 * (71 / 125 - dCap) ≤
                  ((1 / 2) * radialRho upperRadius (dLow / 2) ^ 2 *
                    (Real.cos dLow + Real.sin dLow * radialLogDeriv upperRadius (dLow / 2))) * (71 / 125 - dCap) :=
                mul_le_mul_of_nonneg_right hhp_gt_halfM2.le hpos_diff.le
              linarith only [hgeom_cap, hrem_tan, hcap_low, hslope_gain]
            -- Contradict `hlowOk.2`.
            have hsinCutC : sinCut.Contains (Real.sin (71 / 125)) := FixedIv.sin_contains hcutC
            have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
              simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
            have hmSinC : (FixedIv.divPosInt (FixedIv.mul m2 sinCut) 2).Contains ((1 / 2) * M0 ^ 2 * Real.sin (71 / 125)) := by
              have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) hsinCutC)
              convert h using 1; norm_num; ring
            have hgnC := FixedIv.sub_contains
              (FixedIv.add_contains (scaleNat_contains n hhLC) hmSinC) h2C
            have hgLowC := FixedIv.sub_contains hgnC (scaleNat_contains fRem a0Iv_contains)
            have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) :=
              FixedIv.ofFrac_contains hparams.2.2.ne'
            have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) :=
              div_pos (Int.cast_pos.mpr hparams.2.1) (Int.cast_pos.mpr hparams.2.2)
            have hstrict := fixedIv_lt_of_hi_lt_lo hgC hgLowC hlowOk.2
            linarith only [hgn_le, hg_pos, hstrict]

/-- **UNCONDITIONAL `maxFanDegree D ≤ gReqByB D.B` Directly on EVERY `m = 30` Residual Cover `D`**
(`B = 15 ⇒ g ≤ 2`, `B = 16 ⇒ g ≤ 3`, `B ∈ {17, 18, 19} ⇒ g ≤ 4` — no extra hypotheses!):
combines `shell_fan_arc_hull`, `angle_dlen4_two_edge_cap_excluded` (`n ≤ 12`),
no-separating-triangle `three_cycle_is_face` (`L = g + 1` impossible!), and
`short_sep_single_cap_excluded_on_cover` (`C_13` & `C_14` from `Frontend.IntervalChecks`). -/
theorem unconditional_maxFanDegree_le_gReqByB (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    maxFanDegree D ≤ gReqByB D.B ∧
    maxCoreFanDegree D ≤ gReqByB D.B ∧
    maxTipFanDegree D ≤ gReqByB D.B := by
  have hmax : maxFanDegree D ≤ gReqByB D.B := by
    unfold maxFanDegree
    refine Finset.sup_le fun s hs => ?_
    by_contra hgt; push Not at hgt
    have hg1 : 1 ≤ fanDegree D s := by
      have : 2 ≤ gReqByB D.B := by unfold gReqByB; split_ifs <;> omega
      omega
    obtain ⟨a, L, hg_le_L, hLB, ha_adj, hb_adj, hshort, hsub⟩ := shell_fan_arc_hull D hT hg1
    have hB_in := hT.2.2.2.2 hm30
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in
    -- If `D.B - L ≤ 12`, immediate contradiction from `angle_dlen4_two_edge_cap_excluded`.
    by_cases hn12 : D.B - L ≤ 12
    · exact angle_dlen4_two_edge_cap_excluded D hT (by omega) hLB ha_adj hb_adj hshort hn12
    -- Otherwise `13 ≤ D.B - L` and `gReqByB D.B < fanDegree D s ≤ L`.
    -- For `B ∈ {15, 16, 17}`: `gReqByB B = B - 13`, so `gReqByB B < L => D.B - L ≤ 12`.
    -- Only `(B = 18, g = L = 5)` (`n = 13`) and `(B = 19, g = 5, L ∈ {5, 6})` (`n ∈ {13, 14}`) remain.
    have hcases : (D.B = 18 ∧ fanDegree D s = 5 ∧ L = 5) ∨
        (D.B = 19 ∧ fanDegree D s = 5 ∧ L = 5) ∨
        (D.B = 19 ∧ fanDegree D s = 5 ∧ L = 6) ∨
        (D.B = 19 ∧ fanDegree D s = 6 ∧ L = 6) := by
      rcases hB_in with hB | hB | hB | hB | hB <;> simp [hB, gReqByB] at hgt hn12 hg_le_L ⊢ <;> omega
    have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
      induction t with
      | zero => simp [ownerStep, boundaryShift_zero]
      | succ m ih =>
        have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
          (Function.iterate_succ_apply' D.boundary.next m x).symm
        rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
    have hinj_arc : Set.InjOn (fun t : Fin L => ownerStep D t.val a) ((Finset.univ : Finset (Fin L)) : Set (Fin L)) :=
      fun i _ j _ h => by
        dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
        exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
    have harc_card : (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)).card = L := by
      rw [Finset.card_image_of_injOn hinj_arc]; simp
    have hall_of_eq (heqL : fanDegree D s = L) : ∀ j : Fin L, boundaryEdgeApex D (ownerStep D j.val a) = s := by
      have hset_eq : shellBoundaryEdges D s = Finset.univ.image (fun t : Fin L => ownerStep D t.val a) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [harc_card]; exact heqL.ge)
      intro j
      have hmem : ownerStep D j.val a ∈ shellBoundaryEdges D s := by
        rw [hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
    have heul := face_count_euler D
    rcases hcases with ⟨hB, hg, hL⟩ | ⟨hB, hg, hL⟩ | ⟨hB, hg, hL⟩ | ⟨hB, hg, hL⟩
    · exact short_sep_single_cap_excluded_on_cover D hT (a := a) (g := L) (n := 13) (fRem := 35)
        (tauN := 1146511781) (gN := 7) (gD := 10)
        (by omega) hLB (by omega) (by omega) (hall_of_eq (by omega)) hshort (by simp)
    · exact short_sep_single_cap_excluded_on_cover D hT (a := a) (g := L) (n := 14) (fRem := 34)
        (tauN := 1128410974) (gN := 3) (gD := 20)
        (by omega) hLB (by omega) (by omega) (hall_of_eq (by omega)) hshort (by simp)
    · -- `B = 19, g = 5, L = 6`: the single missing edge `kMiss` in the 6-edge arc has BOTH endpoints
      -- adjacent to `s`, so `{s, O_{kMiss}, O_{next kMiss}}` is a 3-cycle -> actual face by `three_cycle_is_face`.
      have hdiff_card : ((Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, harc_card]; change L - fanDegree D s = 1; omega
      obtain ⟨kMiss, hkMiss_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hkMiss_mem : kMiss ∈ (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s := by
        rw [hkMiss_eq]; simp
      obtain ⟨jM, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hkMiss_mem).1
      have hnot_in : ownerStep D jM.val a ∉ shellBoundaryEdges D s := (Finset.mem_sdiff.mp hkMiss_mem).2
      have hother_in : ∀ t : Fin L, t ≠ jM → ownerStep D t.val a ∈ shellBoundaryEdges D s := by
        intro t ht
        by_contra hnt
        have hmem : ownerStep D t.val a ∈ (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, hnt⟩
        rw [hkMiss_eq, Finset.mem_singleton] at hmem
        exact ht (hinj_arc (Finset.mem_univ t) (Finset.mem_univ jM) hmem)
      have hleft_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D jM.val a)) := by
        by_cases hj0 : jM.val = 0
        · rw [hj0]; simpa [ownerStep] using ha_adj
        · have hprev := hother_in ⟨jM.val - 1, by omega⟩
            (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
          have hap := (Finset.mem_filter.mp hprev).2
          have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val - 1) a); rw [hap] at hsp
          have hstep : D.boundary.next (ownerStep D (jM.val - 1) a) = ownerStep D jM.val a := by
            have h := (Function.iterate_succ_apply' D.boundary.next (jM.val - 1) a).symm
            rwa [show (jM.val - 1).succ = jM.val by omega] at h
          rw [← hstep]
          exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val - 1) a)) hsp.2.2 hsp.1
            (boundaryEdgeFace_mem_right D _)
      have hright_adj : VoronoiAdjacent D.center s (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) := by
        have hstep : D.boundary.next (ownerStep D jM.val a) = ownerStep D (jM.val + 1) a :=
          (Function.iterate_succ_apply' D.boundary.next jM.val a).symm
        rw [hstep]
        by_cases hjL : jM.val + 1 = L
        · rw [hjL]; exact hb_adj
        · have hnext := hother_in ⟨jM.val + 1, by omega⟩
            (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega)
          have hap := (Finset.mem_filter.mp hnext).2
          have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val + 1) a); rw [hap] at hsp
          exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val + 1) a)) hsp.2.1 hsp.1
            (boundaryEdgeFace_mem_left D _)
      have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
      have hedge_adj : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D jM.val a))
          (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) :=
        adjacent_of_face D (boundaryEdgeFace D (ownerStep D jM.val a))
          (D.boundary.neighbor_labels_ne (by omega) _)
          (boundaryEdgeFace_mem_left D _) (boundaryEdgeFace_mem_right D _)
      obtain ⟨f3, hf3⟩ := three_cycle_is_face D hedge_adj hright_adj.symm hleft_adj
      have hf3_eq : f3 = boundaryEdgeFace D (ownerStep D jM.val a) :=
        boundaryEdgeFace_unique D (ownerStep D jM.val a) (by rw [hf3]; simp) (by rw [hf3]; simp)
      have hs_in : s ∈ (boundaryEdgeFace D (ownerStep D jM.val a)).val := by rw [← hf3_eq, hf3]; simp
      have hbv := boundaryEdgeFace_val D (ownerStep D jM.val a)
      rw [hbv] at hs_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
      rcases hs_in with hs1 | hs2 | hs3
      · exact hleft_adj.1 hs1
      · exact hright_adj.1 hs2
      · exact hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs3.symm⟩)
    · exact short_sep_single_cap_excluded_on_cover D hT (a := a) (g := L) (n := 13) (fRem := 35)
        (tauN := 1146511781) (gN := 7) (gD := 10)
        (by omega) hLB (by omega) (by omega) (hall_of_eq (by omega)) hshort (by simp)
  have hcore : maxCoreFanDegree D ≤ maxFanDegree D :=
    Finset.sup_mono Finset.sdiff_subset
  have htip : maxTipFanDegree D ≤ maxFanDegree D :=
    Finset.sup_mono ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
  exact ⟨hmax, hcore.trans hmax, htip.trans hmax⟩

/-! ### Section 7: `psi2` Convex Lower Envelope, `B = 16 / 17` Two-Cap Exclusions, `three_span16`, & `gap2` -/

/-- Exact `span = 2` leaf base sector term `(1/2) ρ(d/2 - α_0)² sin d`. -/
def psi2Base (d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 * Real.sin d

/-- Exact `span = 2` leaf normalized squared chord `(1/2) ρ(d/2 - α_0)² (1 - cos d)`. -/
def psi2Z (d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 * (1 - Real.cos d)

/-- Exact `span = 2` leaf cap lower function `psi2Base d - √(z(4 - z))`. -/
def psi2Fn (d : ℝ) : ℝ :=
  psi2Base d - Real.sqrt (psi2Z d * (4 - psi2Z d))

/-- Smooth `C¹` globally convex lower envelope of `psi2Fn` on `(2 α_0, d_max)`:
replaces `√(z(4 - z))` by its maximum `2` on `z ≤ 2`, matching value AND first
derivative continuously at `z = 2`. -/
def psi2Env (d : ℝ) : ℝ :=
  if psi2Z d ≤ 2 then psi2Base d - 2 else psi2Fn d

def psi2BaseDeriv (d : ℝ) : ℝ :=
  let t := d / 2 - Real.arcsin upperRadius
  (1 / 2) * radialRho upperRadius t ^ 2 * (radialLogDeriv upperRadius t * Real.sin d + Real.cos d)

def psi2ZDeriv (d : ℝ) : ℝ :=
  let t := d / 2 - Real.arcsin upperRadius
  (1 / 2) * radialRho upperRadius t ^ 2 * (radialLogDeriv upperRadius t * (1 - Real.cos d) + Real.sin d)

def psi2Deriv (d : ℝ) : ℝ :=
  let z := psi2Z d
  psi2BaseDeriv d + (z - 2) * psi2ZDeriv d / Real.sqrt (z * (4 - z))

def psi2EnvDeriv (d : ℝ) : ℝ :=
  if psi2Z d ≤ 2 then psi2BaseDeriv d else psi2Deriv d

/-- Soundness of `Frontend.IntervalChecks.psi2ValDerIv`: encloses `(psi2Fn d, psi2Deriv d)`
and certifies `2 α_0 < d < 4 α_0`, `2 < psi2Z d < 4`, and `M_0² / 2 < psi2Deriv d`. -/
theorem psi2ValDerIv_sound {dIv vIv dpIv : FixedIv} {d : ℝ}
    (he : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv dIv = some (vIv, dpIv)) (hd : dIv.Contains d) :
    vIv.Contains (psi2Fn d) ∧ dpIv.Contains (psi2Deriv d) ∧
    2 * Real.arcsin upperRadius < d ∧ d < 4 * Real.arcsin upperRadius ∧
    2 < psi2Z d ∧ psi2Z d < 4 ∧ (1 / 2) * M0 ^ 2 < psi2Deriv d := by
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv at he
  dsimp only at he
  set tIv := FixedIv.sub (FixedIv.divPosInt dIv 2) alpha30Iv
  have htC : tIv.Contains (d / 2 - Real.arcsin upperRadius) :=
    FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd)
      alpha30Iv_contains
  by_cases htbad : (tIv.lo ≤ 0 || alpha30Iv.lo ≤ tIv.hi) = true
  · rw [ite_eq_left htbad] at he; cases he
  rw [ite_eq_right htbad] at he
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at htbad
  have ht_pos : 0 < d / 2 - Real.arcsin upperRadius :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast htbad.1) S_pos_real) htC.1
  have ht_lt : d / 2 - Real.arcsin upperRadius < Real.arcsin upperRadius :=
    lt_of_le_of_lt htC.2 ((div_lt_div_of_pos_right (by exact_mod_cast htbad.2) S_pos_real).trans_le alpha30Iv_contains.1)
  cases hown : ownerFnIv q30Iv (FixedIv.scaleInt 2 tIv) with
  | none => rw [hown] at he; cases he
  | some q4 =>
    rcases q4 with ⟨fIv, lpIv, _, _⟩
    rw [hown] at he
    dsimp only at he
    have h2tC : (FixedIv.scaleInt 2 tIv).Contains (2 * (d / 2 - Real.arcsin upperRadius)) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 htC
    obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound hown h2tC
    have harg : 2 * (d / 2 - Real.arcsin upperRadius) / 2 = d / 2 - Real.arcsin upperRadius := by ring
    rw [harg] at hfC hlpC
    set pIv := FixedIv.sq fIv
    set zIv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sub FixedIv.one (FixedIv.cos dIv))) 2
    have hzC : zIv.Contains (psi2Z d) := by
      have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
        (FixedIv.mul_contains (FixedIv.sq_contains hfC)
          (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd)))
      unfold psi2Z; convert h using 1; norm_num; ring
    by_cases hzbad : (zIv.lo ≤ 2 * S || 4 * S ≤ zIv.hi) = true
    · rw [ite_eq_left hzbad] at he; cases he
    rw [ite_eq_right hzbad] at he
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hzbad
    have hz2 : 2 < psi2Z d := by
      have h1 : ((2 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hzbad.1) S_pos_real
      push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at h1; exact h1.trans_le hzC.1
    have hz4 : psi2Z d < 4 := by
      have h1 : (zIv.hi : ℝ) / (S : ℝ) < ((4 * S : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hzbad.2) S_pos_real
      push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at h1; exact hzC.2.trans_lt h1
    cases hrt : fastSqrt (FixedIv.mul zIv (FixedIv.sub (FixedIv.ofInt 4) zIv)) with
    | none => rw [hrt] at he; cases he
    | some rIv =>
      rw [hrt] at he
      dsimp only at he
      set zpIv := FixedIv.divPosInt
        (FixedIv.mul pIv (FixedIv.add (FixedIv.mul lpIv (FixedIv.sub FixedIv.one (FixedIv.cos dIv)))
          (FixedIv.sin dIv))) 2
      cases ht2 : FixedIv.div (FixedIv.mul (FixedIv.sub zIv (FixedIv.ofInt 2)) zpIv) rIv with
      | none => rw [ht2] at he; cases he
      | some t2 =>
        rw [ht2] at he
        dsimp only at he
        set valIv := FixedIv.sub (FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sin dIv)) 2) rIv
        set derIv := FixedIv.add (FixedIv.divPosInt (FixedIv.mul pIv
          (FixedIv.add (FixedIv.mul lpIv (FixedIv.sin dIv)) (FixedIv.cos dIv))) 2) t2
        set halfM2 := FixedIv.divPosInt (FixedIv.sq m30Iv) 2
        by_cases hdbad : (FixedIv.sub derIv halfM2).lo ≤ 0
        · rw [ite_eq_left hdbad] at he; cases he
        rw [ite_eq_right hdbad] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        have h4C : (FixedIv.ofInt 4).Contains (4 : ℝ) := by
          simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 4
        have h2C : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
          simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
        have hrtC := (fastSqrt_contains hrt (FixedIv.mul_contains hzC (FixedIv.sub_contains h4C hzC))).1
        have hzpC : zpIv.Contains (psi2ZDeriv d) := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
            (FixedIv.mul_contains (FixedIv.sq_contains hfC)
              (FixedIv.add_contains (FixedIv.mul_contains hlpC
                (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd)))
                (FixedIv.sin_contains hd)))
          unfold psi2ZDeriv; convert h using 1; norm_num; ring
        have ht2C := (FixedIv.div_contains ht2
          (FixedIv.mul_contains (FixedIv.sub_contains hzC h2C) hzpC) hrtC).1
        have hvalC : valIv.Contains (psi2Fn d) := by
          have hbase : (FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sin dIv)) 2).Contains (psi2Base d) := by
            have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
              (FixedIv.mul_contains (FixedIv.sq_contains hfC) (FixedIv.sin_contains hd))
            unfold psi2Base; convert h using 1; norm_num; ring
          exact FixedIv.sub_contains hbase hrtC
        have hderC : derIv.Contains (psi2Deriv d) := by
          have hbd : (FixedIv.divPosInt (FixedIv.mul pIv
              (FixedIv.add (FixedIv.mul lpIv (FixedIv.sin dIv)) (FixedIv.cos dIv))) 2).Contains (psi2BaseDeriv d) := by
            have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
              (FixedIv.mul_contains (FixedIv.sq_contains hfC)
                (FixedIv.add_contains (FixedIv.mul_contains hlpC (FixedIv.sin_contains hd))
                  (FixedIv.cos_contains hd)))
            unfold psi2BaseDeriv; convert h using 1; norm_num; ring
          exact FixedIv.add_contains hbd ht2C
        have hhm2C : halfM2.Contains ((1 / 2) * M0 ^ 2) := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sq_contains m30Iv_contains)
          convert h using 1; norm_num; ring
        have hsubC := FixedIv.sub_contains hderC hhm2C
        have hgt0 : (0 : ℝ) < ((FixedIv.sub derIv halfM2).lo : ℝ) / (S : ℝ) :=
          div_pos (by exact_mod_cast (lt_of_not_ge hdbad)) S_pos_real
        exact ⟨hvalC, hderC, by linarith, by linarith, hz2, hz4, by linarith [hsubC.1]⟩

/-- Derivatives and strict positivity of `psi2Base''` and `psi2Z''` on `(2 α_0, 4 α_0)`. -/
private theorem psi2_base_z_derivs {x : ℝ}
    (hx1 : 2 * Real.arcsin upperRadius < x) (hx2 : x < 4 * Real.arcsin upperRadius) :
    HasDerivAt psi2Base (psi2BaseDeriv x) x ∧
    HasDerivAt psi2Z (psi2ZDeriv x) x ∧
    0 < psi2ZDeriv x ∧
    (∃ b2, 0 < b2 ∧ HasDerivAt psi2BaseDeriv b2 x) ∧
    (∃ z2, 0 < z2 ∧ HasDerivAt psi2ZDeriv z2 x) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := (upperRadius_lt_quarter.trans (by norm_num)).le
  set t := x / 2 - Real.arcsin upperRadius
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t < Real.arcsin upperRadius := by dsimp [t]; linarith
  obtain ⟨hrad, hbq_ge, hdbq, hbqp_ge⟩ := radialLogDeriv_bounds ht0.le ht1
  have hQ_gt : (9 / 2 : ℝ) < Q0 := by unfold Q0 upperRadius upperRadiusQ; norm_num
  have hrho_pos : 0 < radialRho upperRadius t := radialRho_pos hu hu27 ht0.le ht1.le
  have h4a_lt_1 : 4 * Real.arcsin upperRadius < 1 := by
    have ha := alpha30Iv_contains.2
    have hlt : 4 * alpha30Iv.hi < S := by decide +kernel
    have hdiv : ((4 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    rw [div_self S_ne_zero_real] at hdiv; push_cast at hdiv; rw [mul_div_assoc] at hdiv; linarith
  have hx_pos : 0 < x := by
    have ha_pos : 0 < Real.arcsin upperRadius := Real.arcsin_pos.mpr hu; linarith
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have h1mc_nn : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  have hbq_nn : 0 ≤ radialLogDeriv upperRadius t := by
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le
      (ht1.le.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
    nlinarith [Q0_gt_four, hs, hbq_ge]
  have ht_d : HasDerivAt (fun y => y / 2 - Real.arcsin upperRadius) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).div_const 2).sub_const (Real.arcsin upperRadius)
  have hrho_d := (hasDerivAt_radialRho hu.ne' hrad).comp x ht_d
  have hrho2_d := hrho_d.pow 2
  have hdbq_c := hdbq.comp x ht_d
  have hBase : HasDerivAt psi2Base (psi2BaseDeriv x) x := by
    have h := (hrho2_d.const_mul (1 / 2)).mul (Real.hasDerivAt_sin x)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold psi2BaseDeriv; dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_def, t]; ring
  have hZ : HasDerivAt psi2Z (psi2ZDeriv x) x := by
    have h1mc_d : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have h := (hrho2_d.const_mul (1 / 2)).mul h1mc_d
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    unfold psi2ZDeriv; dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_def, t]; ring
  have hzp_pos : 0 < psi2ZDeriv x := by
    unfold psi2ZDeriv; dsimp only [t]
    have h1 : 0 ≤ radialLogDeriv upperRadius t * (1 - Real.cos x) := mul_nonneg hbq_nn h1mc_nn
    have h2 : 0 < radialLogDeriv upperRadius t * (1 - Real.cos x) + Real.sin x := by linarith
    positivity
  set bqp := upperRadius ^ 2 * Real.cos t /
    ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))
  have hbqp_gt2 : 2 < bqp := by
    have hs_le : Real.sin t ≤ upperRadius := by
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (Real.arcsin_le_pi_div_two _) ht1.le
      rwa [Real.sin_arcsin (by linarith [upperRadius_lt_one]) upperRadius_lt_one.le] at h
    have hc_nn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], ht1.le.trans (Real.arcsin_le_pi_div_two _)⟩
    have hc_97 : 97 / 100 < Real.cos t := by
      have hsc := Real.sin_sq_add_cos_sq t
      have hu22 : upperRadius ≤ 22 / 100 := by unfold upperRadius upperRadiusQ; norm_num
      nlinarith
    have hq_ge : 458 / 100 < Q0 := by unfold Q0 upperRadius upperRadiusQ; norm_num
    nlinarith [hbqp_ge]
  have hB2 : ∃ b2, 0 < b2 ∧ HasDerivAt psi2BaseDeriv b2 x := by
    have hfac := (hdbq_c.mul (Real.hasDerivAt_sin x)).add (Real.hasDerivAt_cos x)
    have htot := (hrho2_d.const_mul (1 / 2)).mul hfac
    refine ⟨(1 / 2) * radialRho upperRadius t ^ 2 *
      (((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2 - 1) * Real.sin x +
        2 * radialLogDeriv upperRadius t * Real.cos x), ?_, ?_⟩
    · have hbr : 0 < ((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2 - 1) * Real.sin x +
          2 * radialLogDeriv upperRadius t * Real.cos x := by
        have h1 : 0 < ((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2 - 1) * Real.sin x :=
          mul_pos (by nlinarith [sq_nonneg (radialLogDeriv upperRadius t)]) hsin_pos
        have h2 : 0 ≤ 2 * radialLogDeriv upperRadius t * Real.cos x := by positivity
        linarith
      positivity
    · refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_def, t, bqp]; ring
  have hZ2 : ∃ z2, 0 < z2 ∧ HasDerivAt psi2ZDeriv z2 x := by
    have h1mc_d : HasDerivAt (fun y => 1 - Real.cos y) (Real.sin x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have hfac := (hdbq_c.mul h1mc_d).add (Real.hasDerivAt_sin x)
    have htot := (hrho2_d.const_mul (1 / 2)).mul hfac
    refine ⟨(1 / 2) * radialRho upperRadius t ^ 2 *
      (((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2) * (1 - Real.cos x) +
        2 * radialLogDeriv upperRadius t * Real.sin x + Real.cos x), ?_, ?_⟩
    · have hbr : 0 < ((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2) * (1 - Real.cos x) +
          2 * radialLogDeriv upperRadius t * Real.sin x + Real.cos x := by
        have h1 : 0 ≤ ((1 / 2) * bqp + radialLogDeriv upperRadius t ^ 2) * (1 - Real.cos x) :=
          mul_nonneg (by nlinarith [sq_nonneg (radialLogDeriv upperRadius t)]) h1mc_nn
        have h2 : 0 ≤ 2 * radialLogDeriv upperRadius t * Real.sin x := by positivity
        linarith
      positivity
    · refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_def, t, bqp]; ring
  exact ⟨hBase, hZ, hzp_pos, hB2, hZ2⟩

/-- **Global Convex Tangent Lower Bound for `psi2Env` Across ALL `d ∈ (0, 4 α_0)` with `psi2Z d < 4`**:
for ANY tangent point `d0 ∈ (2 α_0, 4 α_0)` with `2 < psi2Z d0 < 4` and `M_0² / 2 < psi2Deriv d0`:
- for `d ∈ (2 α_0, 4 α_0)` with `psi2Z d < 4`: `psi2Fn d0 + psi2Deriv d0 * (d - d0) ≤ psi2Env d`;
- for `d ∈ (0, 2 α_0]`: `psi2Fn d0 + psi2Deriv d0 * (d - d0) ≤ (1/2) M_0² sin d - 2`. -/
theorem psi2Env_global_tangent_le {d0 d : ℝ}
    (hd0_lo : 2 * Real.arcsin upperRadius < d0) (hd0_hi : d0 < 4 * Real.arcsin upperRadius)
    (hz0_lo : 2 < psi2Z d0) (hz0_hi : psi2Z d0 < 4)
    (hdp_gt : (1 / 2) * M0 ^ 2 < psi2Deriv d0)
    (_hd_pos : 0 < d) (hd_hi : d < 4 * Real.arcsin upperRadius)
    (hz_lt4 : 2 * Real.arcsin upperRadius < d → psi2Z d < 4) :
    psi2Fn d0 + psi2Deriv d0 * (d - d0) ≤
      if d ≤ 2 * Real.arcsin upperRadius then (1 / 2) * M0 ^ 2 * Real.sin d - 2 else psi2Env d := by
  have h2a_pos : 0 < 2 * Real.arcsin upperRadius := by
    have := Real.arcsin_pos.mpr upperRadius_pos; linarith
  -- Show `psi2Z` is strictly increasing on `[2 α_0, 4 α_0)` and `psi2Z (2 α_0) < 2`:
  have hrho0 : radialRho upperRadius 0 = (1 - upperRadius) / upperRadius := by
    rw [radialRho_eq_cos_sub_sqrt]
    simp [Real.sin_zero, Real.cos_zero, Real.sqrt_sq upperRadius_pos.le]
  have hz_at_2a : psi2Z (2 * Real.arcsin upperRadius) < 2 := by
    unfold psi2Z
    rw [show 2 * Real.arcsin upperRadius / 2 - Real.arcsin upperRadius = 0 by ring, hrho0]
    have h1mc : 1 - Real.cos (2 * Real.arcsin upperRadius) = 2 * upperRadius ^ 2 := by
      have hsin := Real.sin_arcsin (by linarith [upperRadius_pos, upperRadius_lt_one]) upperRadius_lt_one.le
      have hsc := Real.sin_sq_add_cos_sq (Real.arcsin upperRadius)
      rw [hsin] at hsc
      rw [Real.cos_two_mul]
      linarith only [hsc]
    rw [h1mc]
    have h1 : (1 / 2) * ((1 - upperRadius) / upperRadius) ^ 2 * (2 * upperRadius ^ 2) = (1 - upperRadius) ^ 2 := by
      field_simp [upperRadius_pos.ne']
    rw [h1]; nlinarith [upperRadius_pos, upperRadius_lt_one]
  -- Core: `psi2Env` is convex on `[2 α_0, b']` for any `b' < 4 α_0` with `psi2Z b' < 4`.
  have hconv_piece (b' : ℝ) (hb_lo : 2 * Real.arcsin upperRadius < b') (hb_hi : b' < 4 * Real.arcsin upperRadius)
      (hzb : psi2Z b' < 4) :
      ConvexOn ℝ (Set.Icc (2 * Real.arcsin upperRadius) b') psi2Env ∧
      ∀ x ∈ Set.Ioo (2 * Real.arcsin upperRadius) b', HasDerivAt psi2Env (psi2EnvDeriv x) x := by
    have hz_cont : ContinuousOn psi2Z (Set.Icc (2 * Real.arcsin upperRadius) b') := by
      unfold psi2Z
      have hrho_c : ContinuousOn (fun y => radialRho upperRadius (y / 2 - Real.arcsin upperRadius))
          (Set.Icc (2 * Real.arcsin upperRadius) b') :=
        continuousOn_radialRho_Icc.comp ((continuous_id.div_const 2).sub continuous_const).continuousOn
          (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      exact (continuousOn_const.mul (hrho_c.pow 2)).mul (continuousOn_const.sub Real.continuous_cos.continuousOn)
    have hbase_cont : ContinuousOn psi2Base (Set.Icc (2 * Real.arcsin upperRadius) b') := by
      unfold psi2Base
      have hrho_c : ContinuousOn (fun y => radialRho upperRadius (y / 2 - Real.arcsin upperRadius))
          (Set.Icc (2 * Real.arcsin upperRadius) b') :=
        continuousOn_radialRho_Icc.comp ((continuous_id.div_const 2).sub continuous_const).continuousOn
          (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      exact (continuousOn_const.mul (hrho_c.pow 2)).mul Real.continuous_sin.continuousOn
    have hz_strictMono : StrictMonoOn psi2Z (Set.Icc (2 * Real.arcsin upperRadius) b') := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hz_cont
      intro x hx; rw [interior_Icc] at hx
      obtain ⟨_, hZ, hzp_pos, _, _⟩ := psi2_base_z_derivs hx.1 (hx.2.trans hb_hi)
      rw [hZ.deriv]; exact hzp_pos
    have hz_lt4_all : ∀ x ∈ Set.Icc (2 * Real.arcsin upperRadius) b', psi2Z x < 4 := fun x hx => by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hzb
      · exact (hz_strictMono hx ⟨hb_lo.le, le_rfl⟩ hlt).trans hzb
    have hderiv_on : ∀ x ∈ Set.Ioo (2 * Real.arcsin upperRadius) b', HasDerivAt psi2Env (psi2EnvDeriv x) x := by
      intro x hx
      obtain ⟨hB, hZ, hzp_pos, _, _⟩ := psi2_base_z_derivs hx.1 (hx.2.trans hb_hi)
      have hzx4 : psi2Z x < 4 := hz_lt4_all x ⟨hx.1.le, hx.2.le⟩
      rcases lt_trichotomy (psi2Z x) 2 with hlt | heq | hgt
      · have hev : psi2Env =ᶠ[nhds x] (fun y => psi2Base y - 2) := by
          filter_upwards [(hZ.continuousAt.eventually (gt_mem_nhds hlt))] with y hy
          unfold psi2Env; simp only [hy.le, ite_true]
        have hd : HasDerivAt (fun y => psi2Base y - 2) (psi2BaseDeriv x) x := hB.sub_const 2
        unfold psi2EnvDeriv; simp only [hlt.le, ite_true]
        exact hd.congr_of_eventuallyEq hev
      · -- Smooth transition point `psi2Z x = 2`: `|√(z(4-z)) - 2| = (z-2)² / (2 + √(z(4-z))) = o(|y - x|)`.
        unfold psi2EnvDeriv; simp only [heq, le_refl, ite_true]
        have hrem : HasDerivAt (fun y => psi2Env y - (psi2Base y - 2)) 0 x := by
          rw [hasDerivAt_iff_isLittleO_nhds_zero]
          have hsub_ev : ∀ᶠ h in nhds (0 : ℝ),
              ‖(psi2Env (x + h) - (psi2Base (x + h) - 2)) - (psi2Env x - (psi2Base x - 2)) - h • (0 : ℝ)‖ ≤
                (psi2Z (x + h) - 2) ^ 2 / 2 := by
            have hcont_shift : ContinuousAt (fun h : ℝ => psi2Z (x + h)) 0 :=
              ContinuousAt.comp (g := psi2Z) (f := fun h : ℝ => x + h)
                (by simpa only [add_zero] using hZ.continuousAt)
                (continuousAt_const.add continuousAt_id)
            filter_upwards [hcont_shift.eventually
              (Ioo_mem_nhds (by simpa only [add_zero, heq] using (by norm_num : (0 : ℝ) < 2))
                (by simpa only [add_zero] using hzx4))] with h hh
            have h0 : psi2Env x - (psi2Base x - 2) = 0 := by unfold psi2Env; simp [heq]
            rw [h0, smul_zero, sub_zero, sub_zero]
            by_cases hzle : psi2Z (x + h) ≤ 2
            · have : psi2Env (x + h) - (psi2Base (x + h) - 2) = 0 := by unfold psi2Env; simp [hzle]
              rw [this, norm_zero]; positivity
            · push Not at hzle
              have heq_f : psi2Env (x + h) - (psi2Base (x + h) - 2) =
                  2 - Real.sqrt (psi2Z (x + h) * (4 - psi2Z (x + h))) := by
                unfold psi2Env psi2Fn; simp only [not_le.mpr hzle, ite_false]; ring
              rw [heq_f, Real.norm_eq_abs]
              have hrad_nn : 0 ≤ psi2Z (x + h) * (4 - psi2Z (x + h)) := by
                nlinarith [hh.1, hh.2]
              have hrt_le2 : Real.sqrt (psi2Z (x + h) * (4 - psi2Z (x + h))) ≤ 2 := by
                apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩
                nlinarith [sq_nonneg (psi2Z (x + h) - 2)]
              rw [abs_of_nonneg (by linarith)]
              have hprod : (2 - Real.sqrt (psi2Z (x + h) * (4 - psi2Z (x + h)))) *
                  (2 + Real.sqrt (psi2Z (x + h) * (4 - psi2Z (x + h)))) = (psi2Z (x + h) - 2) ^ 2 := by
                have hsq := Real.sq_sqrt hrad_nn
                nlinarith
              have hden : (2 : ℝ) ≤ 2 + Real.sqrt (psi2Z (x + h) * (4 - psi2Z (x + h))) := by
                linarith [Real.sqrt_nonneg (psi2Z (x + h) * (4 - psi2Z (x + h)))]
              nlinarith
          have hz_o : (fun h => psi2Z (x + h) - 2) =O[nhds 0] (fun h => h) := by
            have htend : Filter.Tendsto (fun h : ℝ => x + h) (nhds 0) (nhds x) := by
              have hc : ContinuousAt (fun h : ℝ => x + h) 0 := (continuous_const.add continuous_id).continuousAt
              simpa only [add_zero] using hc.tendsto
            have hcomp := hZ.isBigO_sub.comp_tendsto htend
            simpa only [Function.comp_def, heq, add_sub_cancel_left] using hcomp
          have hsq_o : (fun h => (psi2Z (x + h) - 2) ^ 2 / 2) =o[nhds 0] (fun h => h) := by
            have h1 : (fun h : ℝ => h ^ 2 / 2) =o[nhds 0] (fun h => h) := by
              rw [Asymptotics.isLittleO_iff]
              intro c hc
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
              rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
              rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                Real.norm_eq_abs, _root_.sq]
              nlinarith [abs_nonneg h, hh]
            have h2 : (fun h => (psi2Z (x + h) - 2) ^ 2 / 2) =O[nhds 0] (fun h => h ^ 2 / 2) := by
              have hsq := hz_o.pow 2
              simpa [div_eq_mul_inv] using hsq.mul (Asymptotics.isBigO_refl (fun _ : ℝ => (2 : ℝ)⁻¹) (nhds 0))
            exact h2.trans_isLittleO h1
          exact (Asymptotics.IsBigO.of_bound 1 (by
            filter_upwards [hsub_ev] with h hh
            rw [one_mul]
            exact hh.trans (le_of_eq (Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))).symm))).trans_isLittleO hsq_o
        have htot := hrem.add (hB.sub_const 2)
        refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
          dsimp only [Pi.add_apply]; ring)).congr_deriv (by ring)
      · have hev : psi2Env =ᶠ[nhds x] psi2Fn := by
          filter_upwards [(hZ.continuousAt.eventually (lt_mem_nhds hgt))] with y hy
          unfold psi2Env; simp only [not_le.mpr hy, ite_false]
        have hrad : 0 < psi2Z x * (4 - psi2Z x) := mul_pos (by linarith) (sub_pos.mpr hzx4)
        have hq : HasDerivAt (fun y => psi2Z y * (4 - psi2Z y)) ((4 - 2 * psi2Z x) * psi2ZDeriv x) x :=
          (hZ.mul ((hasDerivAt_const x (4 : ℝ)).sub hZ)).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
        have hrt := hq.sqrt hrad.ne'
        have hd : HasDerivAt psi2Fn (psi2Deriv x) x :=
          (hB.sub hrt).congr_deriv (by unfold psi2Deriv; field_simp [(Real.sqrt_pos.mpr hrad).ne']; ring)
        unfold psi2EnvDeriv; simp only [not_le.mpr hgt, ite_false]
        exact hd.congr_of_eventuallyEq hev
    have hmonoD : MonotoneOn psi2EnvDeriv (Set.Ioo (2 * Real.arcsin upperRadius) b') := by
      -- Continuous piecewise-increasing derivative: increasing on `z < 2`, continuous at `z = 2`, increasing on `z > 2`.
      have hB_mono : MonotoneOn psi2BaseDeriv (Set.Ioo (2 * Real.arcsin upperRadius) b') := by
        apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
          (fun x hx => (psi2_base_z_derivs hx.1 (hx.2.trans hb_hi)).2.2.2.1.choose_spec.2.continuousAt.continuousWithinAt)
          (fun x hx => (psi2_base_z_derivs (interior_subset hx).1 ((interior_subset hx).2.trans hb_hi)).2.2.2.1.choose_spec.2.differentiableAt.differentiableWithinAt)
        intro x hx; rw [interior_Ioo] at hx
        obtain ⟨b2, hb2, hd2⟩ := (psi2_base_z_derivs hx.1 (hx.2.trans hb_hi)).2.2.2.1
        rw [hd2.deriv]; exact hb2.le
      have hRem_mono : MonotoneOn (fun x => if psi2Z x ≤ 2 then (0 : ℝ) else
          (psi2Z x - 2) * psi2ZDeriv x / Real.sqrt (psi2Z x * (4 - psi2Z x)))
          (Set.Ioo (2 * Real.arcsin upperRadius) b') := by
        intro x hx y hy hxy
        by_cases hzx : psi2Z x ≤ 2
        · simp only [hzx, ite_true]
          by_cases hzy : psi2Z y ≤ 2
          · simp only [hzy, ite_true, le_refl]
          · push Not at hzy
            simp only [not_le.mpr hzy, ite_false]
            have hzp_y := (psi2_base_z_derivs hy.1 (hy.2.trans hb_hi)).2.2.1
            have hrad_y : 0 < psi2Z y * (4 - psi2Z y) := mul_pos (by linarith) (sub_pos.mpr (hz_lt4_all y ⟨hy.1.le, hy.2.le⟩))
            positivity
        · push Not at hzx
          have hzy : 2 < psi2Z y := by
            rcases eq_or_lt_of_le hxy with rfl | hlt
            · exact hzx
            · exact hzx.trans (hz_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hlt)
          simp only [not_le.mpr hzx, not_le.mpr hzy, ite_false]
          -- On `[x, y]`, `2 < psi2Z t < 4`, and the derivative of `(z - 2) z' / √(z(4-z))` is strictly positive.
          have hsub_xy : ∀ t ∈ Set.Icc x y, 2 < psi2Z t ∧ psi2Z t < 4 ∧
              2 * Real.arcsin upperRadius < t ∧ t < 4 * Real.arcsin upperRadius := fun t ht =>
            ⟨by rcases eq_or_lt_of_le ht.1 with rfl | hlt; exact hzx
                exact hzx.trans (hz_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨hx.1.le.trans ht.1, ht.2.trans hy.2.le⟩ hlt),
             hz_lt4_all t ⟨hx.1.le.trans ht.1, ht.2.trans hy.2.le⟩,
             hx.1.trans_le ht.1, (ht.2.trans_lt hy.2).trans hb_hi⟩
          have hd_pos (t : ℝ) (ht : t ∈ Set.Icc x y) : ∃ d2, 0 < d2 ∧
              HasDerivAt (fun u => (psi2Z u - 2) * psi2ZDeriv u / Real.sqrt (psi2Z u * (4 - psi2Z u))) d2 t := by
            obtain ⟨hzt2, hzt4, htlo, hthi⟩ := hsub_xy t ht
            obtain ⟨_, hZ, hzp_pos, _, ⟨z2, hz2_pos, hZ2⟩⟩ := psi2_base_z_derivs htlo hthi
            have hrad : 0 < psi2Z t * (4 - psi2Z t) := mul_pos (by linarith) (sub_pos.mpr hzt4)
            have hrt_pos : 0 < Real.sqrt (psi2Z t * (4 - psi2Z t)) := Real.sqrt_pos.mpr hrad
            have hq : HasDerivAt (fun u => psi2Z u * (4 - psi2Z u)) ((4 - 2 * psi2Z t) * psi2ZDeriv t) t :=
              (hZ.mul ((hasDerivAt_const t (4 : ℝ)).sub hZ)).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
            have hrt := hq.sqrt hrad.ne'
            have hnum := (hZ.sub_const 2).mul hZ2
            have hquot := hnum.div hrt hrt_pos.ne'
            refine ⟨(psi2Z t - 2) * z2 / Real.sqrt (psi2Z t * (4 - psi2Z t)) +
                4 * psi2ZDeriv t ^ 2 / Real.sqrt (psi2Z t * (4 - psi2Z t)) ^ 3, by positivity, ?_⟩
            refine hquot.congr_deriv ?_
            dsimp only [Pi.mul_apply, Pi.sub_apply]
            set z := psi2Z t; set zp := psi2ZDeriv t; set R := Real.sqrt (z * (4 - z))
            have hsq : R ^ 2 = z * (4 - z) := Real.sq_sqrt hrad.le
            have hR : R ≠ 0 := hrt_pos.ne'
            field_simp [hR]
            linear_combination 2 * zp ^ 2 * hsq
          have hm : MonotoneOn (fun u => (psi2Z u - 2) * psi2ZDeriv u / Real.sqrt (psi2Z u * (4 - psi2Z u)))
              (Set.Icc x y) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
              (fun t ht => (hd_pos t ht).choose_spec.2.continuousAt.continuousWithinAt)
              (fun t ht => (hd_pos t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
            intro t ht
            obtain ⟨d2, hd2_pos, hd2⟩ := hd_pos t (interior_subset ht)
            rw [hd2.deriv]; exact hd2_pos.le
          exact hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
      intro x hx y hy hxy
      have h1 := hB_mono hx hy hxy
      have h2 := hRem_mono hx hy hxy
      have heq (u : ℝ) : psi2EnvDeriv u = psi2BaseDeriv u +
          (if psi2Z u ≤ 2 then (0 : ℝ) else (psi2Z u - 2) * psi2ZDeriv u / Real.sqrt (psi2Z u * (4 - psi2Z u))) := by
        unfold psi2EnvDeriv psi2Deriv; split_ifs <;> ring
      rw [heq x, heq y]; linarith
    have hcont_env : ContinuousOn psi2Env (Set.Icc (2 * Real.arcsin upperRadius) b') := by
      have hrad_cont : ContinuousOn (fun y => Real.sqrt (psi2Z y * (4 - psi2Z y)))
          (Set.Icc (2 * Real.arcsin upperRadius) b') :=
        Real.continuous_sqrt.comp_continuousOn (hz_cont.mul (continuousOn_const.sub hz_cont))
      have heq_min : ∀ y ∈ Set.Icc (2 * Real.arcsin upperRadius) b',
          psi2Env y = psi2Base y - Real.sqrt ((max 2 (psi2Z y)) * (4 - max 2 (psi2Z y))) := by
        intro y _
        unfold psi2Env psi2Fn
        by_cases h : psi2Z y ≤ 2
        · simp only [h, ite_true, max_eq_left h]; norm_num
        · push Not at h; simp only [not_le.mpr h, ite_false, max_eq_right h.le]
      refine ContinuousOn.congr ?_ heq_min
      have hmaxC : ContinuousOn (fun y => max (2 : ℝ) (psi2Z y)) (Set.Icc (2 * Real.arcsin upperRadius) b') :=
        continuousOn_const.sup hz_cont
      exact hbase_cont.sub (Real.continuous_sqrt.comp_continuousOn
        (hmaxC.mul (continuousOn_const.sub hmaxC)))
    have hmon_d : MonotoneOn (deriv psi2Env) (interior (Set.Icc (2 * Real.arcsin upperRadius) b')) := by
      rw [interior_Icc]
      intro x hx y hy hxy
      rw [(hderiv_on x hx).deriv, (hderiv_on y hy).deriv]
      exact hmonoD hx hy hxy
    exact ⟨hmon_d.convexOn_of_deriv (convex_Icc _ _) hcont_env
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv_on x hx).differentiableAt.differentiableWithinAt),
      hderiv_on⟩
  -- Pick `b'` strictly above `max d0 d` with `psi2Z b' < 4` (by continuity of `psi2Z`):
  have hex_b : ∃ b', max d0 d < b' ∧ b' < 4 * Real.arcsin upperRadius ∧ psi2Z b' < 4 := by
    set m := max d0 d
    have hm_lo : 2 * Real.arcsin upperRadius < m := lt_of_lt_of_le hd0_lo (le_max_left _ _)
    have hm_hi : m < 4 * Real.arcsin upperRadius := max_lt hd0_hi hd_hi
    have hzm4 : psi2Z m < 4 := by
      dsimp only [m]
      rcases max_cases d0 d with ⟨heq, _⟩ | ⟨heq, hle⟩
      · rw [heq]; exact hz0_hi
      · rw [heq]; exact hz_lt4 (hd0_lo.trans hle)
    have hZm := (psi2_base_z_derivs hm_lo hm_hi).2.1.continuousAt
    have hev := (hZm.eventually (gt_mem_nhds hzm4)).and (Iio_mem_nhds hm_hi)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨m + δ / 2, by linarith, (hδ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).2,
      (hδ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).1⟩
  obtain ⟨b', hb'_gt, hb'_hi, hzb'4⟩ := hex_b
  obtain ⟨hconv, hderiv_on⟩ := hconv_piece b' (hd0_lo.trans (lt_of_le_of_lt (le_max_left _ _) hb'_gt)) hb'_hi hzb'4
  have hd0_in : d0 ∈ Set.Ioo (2 * Real.arcsin upperRadius) b' := ⟨hd0_lo, lt_of_le_of_lt (le_max_left _ _) hb'_gt⟩
  have hd0_env : psi2Env d0 = psi2Fn d0 ∧ psi2EnvDeriv d0 = psi2Deriv d0 := by
    unfold psi2Env psi2EnvDeriv; simp [not_le.mpr hz0_lo]
  have hd0_der : HasDerivAt psi2Env (psi2Deriv d0) d0 := hd0_env.2 ▸ hderiv_on d0 hd0_in
  split_ifs with hd_le
  · -- `d ≤ 2 α_0`: tangent at `d0` beats `psi2Env (2 α_0) = (1/2) M0² sin(2 α_0) - 2`, then slope `> M0² / 2`.
    have htan2a := convex_tangent_le hconv hd0_in hd0_der ⟨le_rfl, (hd0_lo.trans hd0_in.2).le⟩
    rw [hd0_env.1] at htan2a
    have hval2a : psi2Env (2 * Real.arcsin upperRadius) =
        (1 / 2) * M0 ^ 2 * Real.sin (2 * Real.arcsin upperRadius) - 2 := by
      unfold psi2Env psi2Base
      simp only [hz_at_2a.le, ite_true]
      rw [show 2 * Real.arcsin upperRadius / 2 - Real.arcsin upperRadius = 0 by ring, hrho0,
        show (1 - upperRadius) / upperRadius = M0 by
          unfold M0 Q0; field_simp [upperRadius_pos.ne']]
    rw [hval2a] at htan2a
    have hsin_lip : Real.sin (2 * Real.arcsin upperRadius) - Real.sin d ≤ 2 * Real.arcsin upperRadius - d := by
      have h := (abs_le.mp (Real.abs_sin_sub_sin_le (2 * Real.arcsin upperRadius) d)).2
      rwa [abs_of_nonneg (by linarith)] at h
    have hslope : (1 / 2) * M0 ^ 2 * (2 * Real.arcsin upperRadius - d) ≤
        psi2Deriv d0 * (2 * Real.arcsin upperRadius - d) :=
      mul_le_mul_of_nonneg_right hdp_gt.le (by linarith)
    nlinarith [sq_nonneg M0]
  · push Not at hd_le
    have htan := convex_tangent_le hconv hd0_in hd0_der ⟨hd_le.le, (lt_of_le_of_lt (le_max_right _ _) hb'_gt).le⟩
    rwa [hd0_env.1] at htan

/-- **Exact Geometric Lower Bound for a `span = 2` Attached Cap via `psi2Env` Directly on `D`**:
for ANY 2-face contiguous shell fan `(s, a, g = 2)` on `D` with `d = chainPolarSpan D 2 a < 2 arcsin(2/M0)`:
`psi2Fn d0 + psi2Deriv d0 * (d - d0) ≤ (cross p0 p2 / 2 - orient s p0 p2 / 2) / U²`. -/
theorem span2_cap_psi2_tangent_lower (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B}
    (hall : ∀ j : Fin 2, boundaryEdgeApex D (ownerStep D j.val a) = s)
    (_hshort : chainPolarSpan D 2 a < 2 * Real.arcsin (2 / M0))
    {d0 : ℝ} (hd0_lo : 2 * Real.arcsin upperRadius < d0) (hd0_hi : d0 < 4 * Real.arcsin upperRadius)
    (hz0_lo : 2 < psi2Z d0) (hz0_hi : psi2Z d0 < 4)
    (hdp_gt : (1 / 2) * M0 ^ 2 < psi2Deriv d0) :
    let d := chainPolarSpan D 2 a
    psi2Fn d0 + psi2Deriv d0 * (d - d0) ≤
      (cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 a))) / 2) / upperRadius ^ 2 := by
  intro d
  have hB7 := seven_le_boundary D
  have ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a) := by
    have hsp := boundaryEdgeApex_spec D a
    have h0 : boundaryEdgeApex D a = s := by simpa [ownerStep] using hall ⟨0, by decide⟩
    rw [h0] at hsp; exact adjacent_of_face D (boundaryEdgeFace D a) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D a)
  have hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D 2 a)) := by
    set k1 := ownerStep D 1 a
    have hstep : D.boundary.next k1 = ownerStep D 2 a := (Function.iterate_succ_apply' D.boundary.next 1 a).symm
    have hsp := boundaryEdgeApex_spec D k1
    have h1 : boundaryEdgeApex D k1 = s := hall ⟨1, by decide⟩
    rw [h1, hstep] at hsp
    have hmr := boundaryEdgeFace_mem_right D k1; rw [hstep] at hmr
    exact adjacent_of_face D (boundaryEdgeFace D k1) hsp.2.2 hsp.1 hmr
  set p0 := scaledCenter D (D.boundary.owner a)
  set p2 := scaledCenter D (D.boundary.owner (ownerStep D 2 a))
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D 2 a))
  have hr1 := lemma_B1_radial_band D hT.1 a
  have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D 2 a)
  have hd_pos : 0 < d := by
    unfold d chainPolarSpan
    exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have h4a_lt_pi : 4 * Real.arcsin upperRadius < Real.pi := by
    have ha := alpha30Iv_contains.2
    have hlt : 4 * alpha30Iv.hi < S := by decide +kernel
    have hdiv : ((4 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    rw [div_self S_ne_zero_real] at hdiv; push_cast at hdiv; rw [mul_div_assoc] at hdiv
    linarith [Real.pi_gt_three]
  have hd_le_4a : d ≤ 4 * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
    rw [alphaMax_Q0_eq] at hub
    have ht1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
    have ht2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)).2
    rw [alphaMax_Q0_eq] at ht1 ht2; norm_num at hub; linarith
  have hd_lt_4a : d < 4 * Real.arcsin upperRadius := by
    rcases lt_or_eq_of_le hd_le_4a with hlt | heq
    · exact hlt
    · exfalso
      have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
      rw [alphaMax_Q0_eq] at hub
      have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
      have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
      rw [alphaMax_Q0_eq] at ht1 ht2
      have ht1_eq : scaledFootprintHalfAngle D (D.boundary.owner a) = Real.arcsin upperRadius := by
        norm_num at hub; linarith [ht1.2, ht2.2, heq]
      have hr1_eq : r1 = S0 := by
        dsimp only [r1]
        rw [scaledNormRadius_eq_radialRho D hT.1 a, ht1_eq, radialRho_eq_cos_sub_sqrt]
        rw [Real.sin_arcsin (by linarith [upperRadius_pos, upperRadius_lt_one]) upperRadius_lt_one.le,
          sub_self, Real.sqrt_zero, sub_zero, Real.cos_arcsin]
        unfold S0 Q0
        have h1 : (1 / upperRadius) ^ 2 - 1 = (1 - upperRadius ^ 2) / upperRadius ^ 2 := by
          field_simp [upperRadius_pos.ne']
        rw [h1, Real.sqrt_div (by nlinarith [upperRadius_pos, upperRadius_lt_one]), Real.sqrt_sq upperRadius_pos.le]
      linarith [hr1.2]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := 2) (by omega)
  have hang_eq : angle p0 p2 = d := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
  have hcr_eq : cross p0 p2 / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin d := by
    rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
  have hheron := heron_two_edge_cap_bound upperRadius_pos
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
  set zAct := ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4
  have hz_eq : sqDist p0 p2 / (4 * upperRadius ^ 2) = zAct := by
    have h := sqDist_div_U_sq_eq_chordSq p0 p2
    rw [hang_eq, chordSq_eq_cos] at h
    have h4 : sqDist p0 p2 / (4 * upperRadius ^ 2) = (sqDist p0 p2 / upperRadius ^ 2) / 4 := by ring
    rw [h4, h]; dsimp only [zAct, r1, r2, p0, p2, scaledNormRadius]; ring
  have hzAct_lt4 : zAct < 4 := by
    have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
    rw [← hz_eq, div_lt_iff₀ hu4]; linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
  have hcap_ge : (1 / 2) * r1 * r2 * Real.sin d - Real.sqrt (zAct * (4 - zAct)) ≤
      (cross p0 p2 / 2 - orient (scaledCenter D s) p0 p2 / 2) / upperRadius ^ 2 := by
    rw [sub_div, hcr_eq, ← hz_eq]
    have habs := le_abs_self (orient (scaledCenter D s) p0 p2)
    have hdiv : orient (scaledCenter D s) p0 p2 / 2 / upperRadius ^ 2 ≤
        |orient (scaledCenter D s) p0 p2| / (2 * upperRadius ^ 2) := by
      have : orient (scaledCenter D s) p0 p2 / 2 / upperRadius ^ 2 =
          orient (scaledCenter D s) p0 p2 / (2 * upperRadius ^ 2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
    linarith [hheron]
  have hr1r2_ge_rho2 (hd2a : 2 * Real.arcsin upperRadius < d) :
      radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ r1 * r2 := by
    have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
    have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
    rw [alphaMax_Q0_eq] at ht1 ht2
    have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
    rw [alphaMax_Q0_eq] at hub
    have hprod := radial_variance_product_ge (d := d - 2 * Real.arcsin upperRadius) ht1 ht2
      (by linarith) (by norm_num at hub; linarith)
    rw [← scaledNormRadius_eq_radialRho D hT.1 a, ← scaledNormRadius_eq_radialRho D hT.1 (ownerStep D 2 a),
      show (d - 2 * Real.arcsin upperRadius) / 2 = d / 2 - Real.arcsin upperRadius by ring] at hprod
    linarith [sq_nonneg (r1 - r2)]
  have hz_lt4 : 2 * Real.arcsin upperRadius < d → psi2Z d < 4 := fun hd2a => by
    have hle : psi2Z d ≤ zAct := by
      unfold psi2Z; dsimp only [zAct]
      have h1 : (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 * (1 - Real.cos d) ≤
          (1 / 2) * (r1 * r2) * (1 - Real.cos d) :=
        mul_le_mul_of_nonneg_right (by linarith [hr1r2_ge_rho2 hd2a]) (by linarith [Real.cos_le_one d])
      linarith [sq_nonneg (r1 - r2)]
    exact hle.trans_lt hzAct_lt4
  have htan := psi2Env_global_tangent_le hd0_lo hd0_hi hz0_lo hz0_hi hdp_gt hd_pos hd_lt_4a hz_lt4
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (hd_lt_4a.le.trans h4a_lt_pi.le)
  have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith [sq_nonneg (zAct - 2)]
  by_cases hd2a : d ≤ 2 * Real.arcsin upperRadius
  · rw [ite_eq_left hd2a] at htan
    have hM2 : M0 ^ 2 ≤ r1 * r2 := by
      rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith [Q0_gt_four])
        (by unfold M0 at *; linarith [Q0_gt_four, hr1.1])
    have h1 : (1 / 2) * M0 ^ 2 * Real.sin d ≤ (1 / 2) * (r1 * r2) * Real.sin d :=
      mul_le_mul_of_nonneg_right (by linarith) hsin_nn
    linarith [h1, htan, hrt_le2, hcap_ge]
  · rw [ite_eq_right hd2a] at htan
    push Not at hd2a
    have hbase_le : psi2Base d ≤ (1 / 2) * r1 * r2 * Real.sin d := by
      unfold psi2Base
      have h := mul_le_mul_of_nonneg_right (by linarith [hr1r2_ge_rho2 hd2a] :
        (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
      linarith
    unfold psi2Env at htan
    by_cases hz2 : psi2Z d ≤ 2
    · rw [ite_eq_left hz2] at htan
      linarith only [htan, hbase_le, hrt_le2, hcap_ge]
    · rw [ite_eq_right hz2] at htan
      change _ ≤ psi2Base d - Real.sqrt (psi2Z d * (4 - psi2Z d)) at htan
      push Not at hz2
      have hle_z : psi2Z d ≤ zAct := by
        unfold psi2Z; dsimp only [zAct]
        have h1 : (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 * (1 - Real.cos d) ≤
            (1 / 2) * (r1 * r2) * (1 - Real.cos d) :=
          mul_le_mul_of_nonneg_right (by linarith [hr1r2_ge_rho2 hd2a]) (by linarith [Real.cos_le_one d])
        linarith [sq_nonneg (r1 - r2)]
      have hrt_mono : Real.sqrt (zAct * (4 - zAct)) ≤ Real.sqrt (psi2Z d * (4 - psi2Z d)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith only [htan, hbase_le, hrt_mono, hcap_ge]

/-- **Global `ellM` Tangent Lower Bound for Any Contiguous Shell Cap `(s, a, g)` on `D`**:
whenever `d0 ∈ [114/100, 2 arcsin(2/M0))` and `12 ≤ ellMDeriv d0`, the tangent at `d0`
beats `(cross p0 pG / 2 - orient s p0 pG / 2) / U²` globally across ALL `d ∈ (0, 2 arcsin(2/M0))`
(both `d ≥ 71/125` via `radial_descent_ellM + ellMFn_tangent_le` and `d < 71/125` via
`ellMFn d0 + ellMDeriv d0 * (71/125 - d0) < 0 < (1/2) M0² sin(71/125) - 2`). -/
theorem shell_cap_ellM_tangent_lower (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {g : ℕ}
    (hg1 : 1 ≤ g) (hgB : g < D.B)
    (hall : ∀ j : Fin g, boundaryEdgeApex D (ownerStep D j.val a) = s)
    (hshort : chainPolarSpan D g a < 2 * Real.arcsin (2 / M0))
    {d0 : ℝ} (hd0_ge : 114 / 100 ≤ d0) (hd0_lt : d0 < 2 * Real.arcsin (2 / M0))
    (hdp_ge12 : 12 ≤ ellMDeriv d0) :
    let d := chainPolarSpan D g a
    ellMFn d0 + ellMDeriv d0 * (d - d0) ≤
      (cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2 -
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2) / upperRadius ^ 2 := by
  intro d
  have ha_adj : VoronoiAdjacent D.center s (D.boundary.owner a) := by
    have hsp := boundaryEdgeApex_spec D a
    have h0 : boundaryEdgeApex D a = s := by simpa [ownerStep] using hall ⟨0, by omega⟩
    rw [h0] at hsp; exact adjacent_of_face D (boundaryEdgeFace D a) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D a)
  have hb_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D g a)) := by
    set kLast := ownerStep D (g - 1) a
    have hstep : D.boundary.next kLast = ownerStep D g a := by
      dsimp only [kLast]; rw [show g = (g - 1) + 1 by omega]
      exact (Function.iterate_succ_apply' D.boundary.next (g - 1) a).symm
    have hsp := boundaryEdgeApex_spec D kLast
    have hlast : boundaryEdgeApex D kLast = s := hall ⟨g - 1, by omega⟩
    rw [hlast, hstep] at hsp
    have hmr := boundaryEdgeFace_mem_right D kLast; rw [hstep] at hmr
    exact adjacent_of_face D (boundaryEdgeFace D kLast) hsp.2.2 hsp.1 hmr
  set p0 := scaledCenter D (D.boundary.owner a)
  set pG := scaledCenter D (D.boundary.owner (ownerStep D g a))
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D g a))
  have hr1 := lemma_B1_radial_band D hT.1 a
  have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D g a)
  have hd_pos : 0 < d := by
    unfold d chainPolarSpan
    exact Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
    linarith [Real.pi_gt_three]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := g) (by omega)
  have hang_eq : angle p0 pG = d := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
  have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin d := by
    rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
  have hheron := heron_two_edge_cap_bound upperRadius_pos
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 ha_adj).le
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 hb_adj).le
  set zAct := ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4
  have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) = zAct := by
    have h := sqDist_div_U_sq_eq_chordSq p0 pG
    rw [hang_eq, chordSq_eq_cos] at h
    have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
    rw [h4, h]; dsimp only [zAct, r1, r2, p0, pG, scaledNormRadius]; ring
  have hz_lt4 : zAct < 4 := by
    have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
    rw [← hz_eq, div_lt_iff₀ hu4]; linarith [scaled_two_step_sqDist_lt D hT.1 ha_adj.symm hb_adj]
  have hcap_ge : (1 / 2) * r1 * r2 * Real.sin d - Real.sqrt (zAct * (4 - zAct)) ≤
      (cross p0 pG / 2 - orient (scaledCenter D s) p0 pG / 2) / upperRadius ^ 2 := by
    rw [sub_div, hcr_eq, ← hz_eq]
    have habs := le_abs_self (orient (scaledCenter D s) p0 pG)
    have hdiv : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 ≤
        |orient (scaledCenter D s) p0 pG| / (2 * upperRadius ^ 2) := by
      have : orient (scaledCenter D s) p0 pG / 2 / upperRadius ^ 2 =
          orient (scaledCenter D s) p0 pG / (2 * upperRadius ^ 2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
    linarith [hheron]
  by_cases hd_ge : (71 / 125 : ℝ) ≤ d
  · have hdesc := radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hz_lt4
    have htan := ellMFn_tangent_le ⟨by linarith, hd0_lt⟩ ⟨hd_ge, hshort⟩
    linarith
  · push Not at hd_ge
    have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    have hM0_lt : M0 < 359 / 100 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    have hM2_le : M0 ^ 2 ≤ r1 * r2 := by rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by linarith) (by linarith)
    have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
    have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith [sq_nonneg (zAct - 2)]
    have hell0_le : ellMFn d0 ≤ (1 / 2) * M0 ^ 2 := by
      unfold ellMFn
      have hs1 : Real.sin d0 ≤ 1 := Real.sin_le_one d0
      have hrt0 : 0 ≤ Real.sqrt ((M0 ^ 2 * Real.sin (d0 / 2) ^ 2) * (4 - M0 ^ 2 * Real.sin (d0 / 2) ^ 2)) :=
        Real.sqrt_nonneg _
      nlinarith [sq_nonneg M0]
    have htan_at_cut : ellMFn d0 + ellMDeriv d0 * (71 / 125 - d0) ≤ 0 := by nlinarith
    have hsin_cut : (537 / 1000 : ℝ) < Real.sin (71 / 125) := by
      have h1 := (FixedIv.sin_contains (FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide))).1
      have hlt : 537 * S < 1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo := by decide +kernel
      have hdiv : ((537 * S : Int) : ℝ) / (S : ℝ) < ((1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith
    have hcut_pos : 0 < (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 := by nlinarith
    have hsin_lip : Real.sin (71 / 125) - Real.sin d ≤ 71 / 125 - d := by
      have h := (abs_le.mp (Real.abs_sin_sub_sin_le (71 / 125) d)).2
      rwa [abs_of_nonneg (by linarith)] at h
    have hdp_gtM : (1 / 2) * M0 ^ 2 ≤ ellMDeriv d0 := by nlinarith
    have hslope : (1 / 2) * M0 ^ 2 * (71 / 125 - d) ≤ ellMDeriv d0 * (71 / 125 - d) :=
      mul_le_mul_of_nonneg_right hdp_gtM (by linarith)
    have h1 : (1 / 2) * M0 ^ 2 * Real.sin d ≤ (1 / 2) * (r1 * r2) * Real.sin d :=
      mul_le_mul_of_nonneg_right (by linarith) hsin_nn
    nlinarith [sq_nonneg M0]

/-- Shared helper: distinct `ShellSites`-apexed boundary edges yield distinct `boundaryEdgeFace`s. -/
private theorem boundaryEdgeFace_ne_of_shell_apex {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {k₁ k₂ : Fin D.B} (hne : k₁ ≠ k₂)
    (hs₁ : boundaryEdgeApex D k₁ ∈ ShellSites D) :
    boundaryEdgeFace D k₁ ≠ boundaryEdgeFace D k₂ := by
  intro heq
  have hv1 := boundaryEdgeFace_val D k₁; rw [heq] at hv1
  have hv2 := boundaryEdgeFace_val D k₂
  have h1 : D.boundary.owner k₁ ∈ (boundaryEdgeFace D k₂).val := by rw [hv1]; simp
  have h2 : D.boundary.owner (D.boundary.next k₁) ∈ (boundaryEdgeFace D k₂).val := by rw [hv1]; simp
  rw [hv2] at h1 h2
  have hs1_nb : boundaryEdgeApex D k₁ ∉ BoundarySites D :=
    (mem_interiorSites_iff D _).mp (ShellSites_subset_interior D hs₁)
  -- Since `k₁ ≠ k₂` and `boundaryEdgeFace D k₁ = boundaryEdgeFace D k₂` has `apex(k₁) ∉ BoundarySites`,
  -- its boundary intersection has cardinality 2 (`{O_{k₁}, O_{next k₁}}`), forcing `O_{k₂} ∈ {O_{k₁}, O_{next k₁}}`
  -- AND `O_{next k₂} ∈ {O_{k₁}, O_{next k₁}}`.
  have hbd_eq : (boundaryEdgeFace D k₁).val ∩ BoundarySites D =
      {D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} := by
    rw [boundaryEdgeFace_val D k₁]
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hxb⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hs1_nb hxb).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, (D.boundary.owner_range _).mpr ⟨_, rfl⟩⟩
      · exact ⟨Or.inr (Or.inl rfl), (D.boundary.owner_range _).mpr ⟨_, rfl⟩⟩
  have hk2_in : D.boundary.owner k₂ ∈ ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) := by
    rw [← hbd_eq, heq, Finset.mem_inter]
    exact ⟨boundaryEdgeFace_mem_left D k₂, (D.boundary.owner_range _).mpr ⟨_, rfl⟩⟩
  have hk2n_in : D.boundary.owner (D.boundary.next k₂) ∈
      ({D.boundary.owner k₁, D.boundary.owner (D.boundary.next k₁)} : Finset (Fin D.m)) := by
    rw [← hbd_eq, heq, Finset.mem_inter]
    exact ⟨boundaryEdgeFace_mem_right D k₂, (D.boundary.owner_range _).mpr ⟨_, rfl⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk2_in hk2n_in
  have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
  rcases hk2_in with hL | hL
  · exact hne (D.owner_injective hL).symm
  · rcases hk2n_in with hR | hR
    · have ha := D.owner_injective hL; have hb := D.owner_injective hR; rw [ha] at hb
      exact D.boundary.next_next_ne_self (by omega) k₁ hb
    · exact D.boundary.neighbor_labels_ne (by omega) k₂ (hL.trans hR.symm)

/-- **Exact Two-Face Leaf-Cap Telescoping Directly on `D`**:
extending `fan_sector_face_telescope` for an attached leaf `s` (whose unique
interior neighbor is `p`, supporting the two flanking `SSO` faces
`fL = {s, p, O_a}` and `fR = {s, p, O_{a+g}}` with positive orientations
`orient(s, p, O_a) > 0` and `orient(s, O_{a+g}, p) > 0`) replaces apex `s`
by `p` while excising `g + 2` faces. -/
theorem leaf_cap_sector_face_telescope (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {s p : Fin D.m} {a : Fin D.B} {g : ℕ}
    (hg1 : 1 ≤ g) (hgB : g < D.B)
    (hall : ∀ j : Fin g, boundaryEdgeApex D (ownerStep D j.val a) = s)
    {fL fR : D.Face}
    (hfL : scaledFaceArea D fL = orient (scaledCenter D s) (scaledCenter D p)
      (scaledCenter D (D.boundary.owner a)) / 2)
    (hfR : scaledFaceArea D fR = orient (scaledCenter D s)
      (scaledCenter D (D.boundary.owner (ownerStep D g a))) (scaledCenter D p) / 2) :
    (∑ j : Fin g, scaledSectorArea D (ownerStep D j.val a)) -
      ((∑ j : Fin g, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a))) +
        scaledFaceArea D fL + scaledFaceArea D fR) =
      cross (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2 -
      orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) / 2 := by
  have htel := fan_sector_face_telescope D hU hg1 hgB hall
  rw [Finset.sum_sub_distrib] at htel
  have hor_id : orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) +
      orient (scaledCenter D s) (scaledCenter D p) (scaledCenter D (D.boundary.owner a)) +
      orient (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D g a))) (scaledCenter D p) =
      orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D g a))) := by
    dsimp only [orient, cross, vsub]; ring
  rw [hfL, hfR]
  linarith only [htel, hor_id]

/-- Helper: unified `psi2` (`sp = 2`) / `ellM` (`sp = 3`) tangent cap lower bound
for an attached leaf parent `p` adjacent to `O_a` and `O_{a+sp}`. -/
private theorem b16_leaf_cap_tangent_lower (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB16 : D.B = 16)
    (sp : ℕ) (tN : Int) (tIv vIv dIv : FixedIv) (p : Fin D.m) (a : Fin D.B)
    (hsp_or : (sp = 2 ∧ (tN = 789941815 ∨ tN = 793000000)) ∨
      (sp = 3 ∧ (tN = 1146304821 ∨ tN = 1148834294)))
    (htIv_eq : tIv = FixedIv.ofFrac tN 1000000000)
    (hev : (if sp == 2 then DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv tIv else DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv tIv) = some (vIv, dIv))
    (hpa : VoronoiAdjacent D.center p (D.boundary.owner a))
    (hpb : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D sp a)))
    (hshort : chainPolarSpan D sp a < 2 * Real.arcsin (2 / M0)) :
    ∃ val der : ℝ, vIv.Contains val ∧ dIv.Contains der ∧
      val + der * (chainPolarSpan D sp a - (tN : ℝ) / 1000000000) ≤
        (cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D sp a))) / 2 -
        orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D sp a))) / 2) / upperRadius ^ 2 := by
  have htC : tIv.Contains ((tN : ℝ) / 1000000000) := htIv_eq ▸ FixedIv.ofFrac_contains (by decide)
  set d := chainPolarSpan D sp a
  set p0 := scaledCenter D (D.boundary.owner a)
  set pG := scaledCenter D (D.boundary.owner (ownerStep D sp a))
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D sp a))
  have hr1 := lemma_B1_radial_band D hT.1 a
  have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D sp a)
  have hsp_pos : 1 ≤ sp ∧ sp < D.B := by rcases hsp_or with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
    have h1 := asin2MIv_contains.2
    have hlt : 20 * asin2MIv.hi < 12 * S := by decide +kernel
    have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
    linarith [Real.pi_gt_three]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := sp) (by omega)
  have hang_eq : angle p0 pG = d := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith)] at h; exact h
  have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin d := by
    rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
  have hheron := heron_two_edge_cap_bound upperRadius_pos
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 hpa).le
    (scaled_voronoiAdjacent_sqDist_lt D hT.1 hpb).le
  set zAct := ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos d)) / 4
  have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) = zAct := by
    have h := sqDist_div_U_sq_eq_chordSq p0 pG
    rw [hang_eq, chordSq_eq_cos] at h
    have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
    rw [h4, h]; dsimp only [zAct, r1, r2, p0, pG, scaledNormRadius]; ring
  have hzAct_lt4 : zAct < 4 := by
    have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
    rw [← hz_eq, div_lt_iff₀ hu4]; linarith [scaled_two_step_sqDist_lt D hT.1 hpa.symm hpb]
  have hcap_ge : (1 / 2) * r1 * r2 * Real.sin d - Real.sqrt (zAct * (4 - zAct)) ≤
      (cross p0 pG / 2 - orient (scaledCenter D p) p0 pG / 2) / upperRadius ^ 2 := by
    rw [sub_div, hcr_eq, ← hz_eq]
    have habs := le_abs_self (orient (scaledCenter D p) p0 pG)
    have hdiv : orient (scaledCenter D p) p0 pG / 2 / upperRadius ^ 2 ≤
        |orient (scaledCenter D p) p0 pG| / (2 * upperRadius ^ 2) := by
      have : orient (scaledCenter D p) p0 pG / 2 / upperRadius ^ 2 =
          orient (scaledCenter D p) p0 pG / (2 * upperRadius ^ 2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
    linarith [hheron]
  rcases hsp_or with ⟨rfl, htN⟩ | ⟨rfl, htN⟩
  · rw [ite_eq_left (by decide)] at hev
    obtain ⟨hvC, hdC, hlo, hhi, hz2, hz4, hdp⟩ := psi2ValDerIv_sound hev htC
    have hd_lt_4a : d < 4 * Real.arcsin upperRadius := by
      have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
      rw [alphaMax_Q0_eq] at hub
      have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
      have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
      rw [alphaMax_Q0_eq] at ht1 ht2
      rcases lt_or_eq_of_le (show d ≤ 4 * Real.arcsin upperRadius by norm_num at hub; linarith) with hlt | heq
      · exact hlt
      · exfalso
        have ht1_eq : scaledFootprintHalfAngle D (D.boundary.owner a) = Real.arcsin upperRadius := by
          norm_num at hub; linarith [ht1.2, ht2.2, heq]
        have hr1_eq : r1 = S0 := by
          dsimp only [r1]
          rw [scaledNormRadius_eq_radialRho D hT.1 a, ht1_eq, radialRho_eq_cos_sub_sqrt]
          rw [Real.sin_arcsin (by linarith [upperRadius_pos, upperRadius_lt_one]) upperRadius_lt_one.le,
            sub_self, Real.sqrt_zero, sub_zero, Real.cos_arcsin]
          unfold S0 Q0
          have h1 : (1 / upperRadius) ^ 2 - 1 = (1 - upperRadius ^ 2) / upperRadius ^ 2 := by
            field_simp [upperRadius_pos.ne']
          rw [h1, Real.sqrt_div (by nlinarith [upperRadius_pos, upperRadius_lt_one]), Real.sqrt_sq upperRadius_pos.le]
        linarith [hr1.2]
    have hr1r2 (hd2a : 2 * Real.arcsin upperRadius < d) :
        radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ r1 * r2 := by
      have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
      have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
      rw [alphaMax_Q0_eq] at ht1 ht2
      have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
      rw [alphaMax_Q0_eq] at hub
      have hprod := radial_variance_product_ge (d := d - 2 * Real.arcsin upperRadius) ht1 ht2
        (by linarith) (by norm_num at hub; linarith)
      rw [← scaledNormRadius_eq_radialRho D hT.1 a, ← scaledNormRadius_eq_radialRho D hT.1 (ownerStep D 2 a),
        show (d - 2 * Real.arcsin upperRadius) / 2 = d / 2 - Real.arcsin upperRadius by ring] at hprod
      linarith [sq_nonneg (r1 - r2)]
    have hz_lt4 : 2 * Real.arcsin upperRadius < d → psi2Z d < 4 := fun hd2a => by
      have hle : psi2Z d ≤ zAct := by
        unfold psi2Z; dsimp only [zAct]
        have h1 := mul_le_mul_of_nonneg_right (by linarith [hr1r2 hd2a] :
          (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ (1 / 2) * (r1 * r2))
          (by linarith [Real.cos_le_one d] : 0 ≤ 1 - Real.cos d)
        linarith [sq_nonneg (r1 - r2)]
      exact hle.trans_lt hzAct_lt4
    have htan := psi2Env_global_tangent_le hlo hhi hz2 hz4 hdp hd_pos hd_lt_4a hz_lt4
    have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (hshort.le.trans h2a2M_lt_pi.le)
    have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith [sq_nonneg (zAct - 2)]
    refine ⟨psi2Fn _, psi2Deriv _, hvC, hdC, ?_⟩
    by_cases hd2a : d ≤ 2 * Real.arcsin upperRadius
    · rw [ite_eq_left hd2a] at htan
      have hM2 : M0 ^ 2 ≤ r1 * r2 := by
        rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith [Q0_gt_four])
          (by unfold M0 at *; linarith [Q0_gt_four, hr1.1])
      have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2) * M0 ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
      linarith only [h1, htan, hrt_le2, hcap_ge]
    · rw [ite_eq_right hd2a] at htan
      push Not at hd2a
      have hbase_le : psi2Base d ≤ (1 / 2) * r1 * r2 * Real.sin d := by
        unfold psi2Base
        have h := mul_le_mul_of_nonneg_right (by linarith [hr1r2 hd2a] :
          (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
        linarith
      unfold psi2Env at htan
      by_cases hz2' : psi2Z d ≤ 2
      · rw [ite_eq_left hz2'] at htan; linarith only [htan, hbase_le, hrt_le2, hcap_ge]
      · rw [ite_eq_right hz2'] at htan
        change _ ≤ psi2Base d - Real.sqrt (psi2Z d * (4 - psi2Z d)) at htan
        push Not at hz2'
        have hle_z : psi2Z d ≤ zAct := by
          unfold psi2Z; dsimp only [zAct]
          have h1 := mul_le_mul_of_nonneg_right (by linarith [hr1r2 hd2a] :
            (1 / 2) * radialRho upperRadius (d / 2 - Real.arcsin upperRadius) ^ 2 ≤ (1 / 2) * (r1 * r2))
            (by linarith [Real.cos_le_one d] : 0 ≤ 1 - Real.cos d)
          linarith [sq_nonneg (r1 - r2)]
        have hrt_mono : Real.sqrt (zAct * (4 - zAct)) ≤ Real.sqrt (psi2Z d * (4 - psi2Z d)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        linarith only [htan, hbase_le, hrt_mono, hcap_ge]
  · rw [ite_eq_right (by decide)] at hev
    obtain ⟨hvC, hdC⟩ := ellMValDerIv_sound hev htC
    have ht_ge : (114 / 100 : ℝ) ≤ (tN : ℝ) / 1000000000 := by
      rcases htN with rfl | rfl <;> norm_num
    have ht_lt : (tN : ℝ) / 1000000000 < 2 * Real.arcsin (2 / M0) := by
      have h1 := asin2MIv_contains.1
      have hlt : 115 * S < 200 * asin2MIv.lo := by decide +kernel
      have hdiv : ((115 * S : Int) : ℝ) / (S : ℝ) < ((200 * asin2MIv.lo : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
      push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
      rcases htN with rfl | rfl <;> linarith
    have hdp12 : (12 : ℝ) ≤ ellMDeriv ((tN : ℝ) / 1000000000) := by
      rw [htIv_eq] at hev
      exact ellMDeriv_ge12_of_mem (by rcases htN with rfl | rfl <;> simp) hev hdC
    refine ⟨ellMFn _, ellMDeriv _, hvC, hdC, ?_⟩
    by_cases hd_ge : (71 / 125 : ℝ) ≤ d
    · have hdesc := radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hzAct_lt4
      have htan := ellMFn_tangent_le ⟨by linarith, ht_lt⟩ ⟨hd_ge, hshort⟩
      linarith only [hdesc, htan, hcap_ge]
    · push Not at hd_ge
      have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
      have hM0_lt : M0 < 359 / 100 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
      have hM2_le : M0 ^ 2 ≤ r1 * r2 := by rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by linarith) (by linarith)
      have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith [Real.pi_gt_three])
      have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
        apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith [sq_nonneg (zAct - 2)]
      have hell0_le : ellMFn ((tN : ℝ) / 1000000000) ≤ (1 / 2) * M0 ^ 2 := by
        unfold ellMFn
        have hsin1 := Real.sin_le_one ((tN : ℝ) / 1000000000)
        have hrt0 := Real.sqrt_nonneg ((M0 ^ 2 * Real.sin (((tN : ℝ) / 1000000000) / 2) ^ 2) *
            (4 - M0 ^ 2 * Real.sin (((tN : ℝ) / 1000000000) / 2) ^ 2))
        nlinarith only [hsin1, hrt0, sq_nonneg M0]
      have htan_cut : ellMFn ((tN : ℝ) / 1000000000) + ellMDeriv ((tN : ℝ) / 1000000000) * (71 / 125 - (tN : ℝ) / 1000000000) ≤ 0 := by
        nlinarith only [hell0_le, hdp12, ht_ge, hM0_gt, hM0_lt]
      have hsin_cut : (537 / 1000 : ℝ) < Real.sin (71 / 125) := sin_71_125_gt
      have hcut_pos : 0 < (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 := by
        nlinarith only [hsin_cut, hM0_gt]
      have hsin_lip : Real.sin (71 / 125) - Real.sin d ≤ 71 / 125 - d := by
        have h := (abs_le.mp (Real.abs_sin_sub_sin_le (71 / 125) d)).2
        rwa [abs_of_nonneg (by linarith only [hd_ge])] at h
      have hdp_gtM : (1 / 2) * M0 ^ 2 ≤ ellMDeriv ((tN : ℝ) / 1000000000) := by
        nlinarith only [hdp12, hM0_gt, hM0_lt]
      have hslope := mul_le_mul_of_nonneg_right hdp_gtM (by linarith only [hd_ge] : 0 ≤ 71 / 125 - d)
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hM2_le] : (1 / 2) * M0 ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
      have h2 := mul_le_mul_of_nonneg_left hsin_lip (by positivity : (0 : ℝ) ≤ (1 / 2) * M0 ^ 2)
      have hsp_eq : ellMFn ((tN : ℝ) / 1000000000) + ellMDeriv ((tN : ℝ) / 1000000000) * (d - (tN : ℝ) / 1000000000) =
          (ellMFn ((tN : ℝ) / 1000000000) + ellMDeriv ((tN : ℝ) / 1000000000) * (71 / 125 - (tN : ℝ) / 1000000000)) -
          ellMDeriv ((tN : ℝ) / 1000000000) * (71 / 125 - d) := by ring
      linarith only [hsp_eq, htan_cut, hcut_pos, hslope, h1, h2, hrt_le2, hcap_ge]

/-- **Direct `B = 16` Two-Leaf Exclusion on `D`** (`checkB16TwoLeavesAndB17_ok` Part 1):
two arc-disjoint attached leaves `s₁, s₂` (with unique interior neighbors `p₁, p₂`,
flanking `SSO` face pairs `(fL₁, fR₁)` and `(fL₂, fR₂)`, spans `(sp₁, sp₂) ∈ {(2,2), (2,3), (3,3)}`,
and short cap chords `< 2 arcsin(2/M0)`) yield `False` directly on `D`. -/
theorem b16_two_leaves_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    {s1 s2 p1 p2 : Fin D.m} (hs1 : s1 ∈ ShellSites D) (hs2 : s2 ∈ ShellSites D)
    {a1 a2 : Fin D.B} {sp1 sp2 : ℕ}
    (hPair : (sp1, sp2) ∈ ([(2, 2), (2, 3), (3, 3)] : List (ℕ × ℕ)))
    (hall1 : ∀ j : Fin sp1, boundaryEdgeApex D (ownerStep D j.val a1) = s1)
    (hall2 : ∀ j : Fin sp2, boundaryEdgeApex D (ownerStep D j.val a2) = s2)
    (hp1a : VoronoiAdjacent D.center p1 (D.boundary.owner a1))
    (hp1b : VoronoiAdjacent D.center p1 (D.boundary.owner (ownerStep D sp1 a1)))
    (hp2a : VoronoiAdjacent D.center p2 (D.boundary.owner a2))
    (hp2b : VoronoiAdjacent D.center p2 (D.boundary.owner (ownerStep D sp2 a2)))
    (hshort1 : chainPolarSpan D sp1 a1 < 2 * Real.arcsin (2 / M0))
    (hshort2 : chainPolarSpan D sp2 a2 < 2 * Real.arcsin (2 / M0))
    (hdisjE : Disjoint (Finset.univ.image (fun j : Fin sp1 => ownerStep D j.val a1))
      (Finset.univ.image (fun j : Fin sp2 => ownerStep D j.val a2)))
    {fL1 fR1 fL2 fR2 : D.Face}
    (hfL1 : scaledFaceArea D fL1 = orient (scaledCenter D s1) (scaledCenter D p1)
      (scaledCenter D (D.boundary.owner a1)) / 2)
    (hfR1 : scaledFaceArea D fR1 = orient (scaledCenter D s1)
      (scaledCenter D (D.boundary.owner (ownerStep D sp1 a1))) (scaledCenter D p1) / 2)
    (hfL2 : scaledFaceArea D fL2 = orient (scaledCenter D s2) (scaledCenter D p2)
      (scaledCenter D (D.boundary.owner a2)) / 2)
    (hfR2 : scaledFaceArea D fR2 = orient (scaledCenter D s2)
      (scaledCenter D (D.boundary.owner (ownerStep D sp2 a2))) (scaledCenter D p2) / 2)
    (hExtCard : ({fL1, fR1, fL2, fR2} : Finset D.Face).card = 4)
    (hDisj1 : Disjoint ({fL1, fR1, fL2, fR2} : Finset D.Face)
      (Finset.univ.image (fun j : Fin sp1 => boundaryEdgeFace D (ownerStep D j.val a1))))
    (hDisj2 : Disjoint ({fL1, fR1, fL2, fR2} : Finset D.Face)
      (Finset.univ.image (fun j : Fin sp2 => boundaryEdgeFace D (ownerStep D j.val a2)))) :
    False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hb16 := hchk.1.1
  clear hchk
  have hmemRow : ∃ t1N t2N gN gD : Int,
      (sp1, sp2, t1N, t2N, gN, gD) ∈
        ([(2, 2, 789941815, 789941815, 3, 10),
          (2, 3, 793000000, 1146304821, 9, 20),
          (3, 3, 1148834294, 1148834294, 3, 5)] : List (Nat × Nat × Int × Int × Int × Int)) ∧
      0 < gN ∧ 0 < gD := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hPair
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨789941815, 789941815, 3, 10, by simp, by decide, by decide⟩
    · exact ⟨793000000, 1146304821, 9, 20, by simp, by decide, by decide⟩
    · exact ⟨1148834294, 1148834294, 3, 5, by simp, by decide, by decide⟩
  obtain ⟨t1N, t2N, gN, gD, hRow, hgN, hgD⟩ := hmemRow
  have hrowOk := List.all_eq_true.mp hb16 (sp1, sp2, t1N, t2N, gN, gD) hRow
  clear hb16
  dsimp only at hrowOk
  set n := 16 - sp1 - sp2
  set fRem := 42 - sp1 - sp2 - 4
  set t1Iv := FixedIv.ofFrac t1N 1000000000
  set t2Iv := FixedIv.ofFrac t2N 1000000000
  set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.add t1Iv t2Iv)) (n : Int)
  cases hown : ownerFnIv q30Iv dlIv with
  | none => rw [hown] at hrowOk; simp only at hrowOk; cases hrowOk
  | some q4 =>
    rcases q4 with ⟨_, _, hvIv, hpIv⟩
    cases hc1 : (if sp1 == 2 then DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv t1Iv else DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv t1Iv) with
    | none => rw [hown, hc1] at hrowOk; simp only at hrowOk; cases hrowOk
    | some vd1 =>
      rcases vd1 with ⟨v1Iv, d1Iv⟩
      cases hc2 : (if sp2 == 2 then DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv t2Iv else DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv t2Iv) with
      | none => rw [hown, hc1, hc2] at hrowOk; simp only at hrowOk; cases hrowOk
      | some vd2 =>
        rcases vd2 with ⟨v2Iv, d2Iv⟩
        rw [hown, hc1, hc2] at hrowOk
        dsimp only at hrowOk
        set cLo := min hpIv.lo (min d1Iv.lo d2Iv.lo)
        by_cases hcbad : cLo ≤ 0
        · rw [ite_eq_left hcbad] at hrowOk; cases hrowOk
        rw [ite_eq_right hcbad] at hrowOk
        simp only [decide_eq_true_eq] at hrowOk
        have hsp_bounds : (sp1 = 2 ∨ sp1 = 3) ∧ (sp2 = 2 ∨ sp2 = 3) ∧ 10 ≤ n := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hPair
          rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [n] <;> omega
        have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
          induction t with
          | zero => simp [ownerStep, boundaryShift_zero]
          | succ m ih =>
            have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
              (Function.iterate_succ_apply' D.boundary.next m x).symm
            rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
        let fanE1 : Finset (Fin D.B) := Finset.univ.image (fun j : Fin sp1 => ownerStep D j.val a1)
        let fanE2 : Finset (Fin D.B) := Finset.univ.image (fun j : Fin sp2 => ownerStep D j.val a2)
        let remE : Finset (Fin D.B) := Finset.univ \ (fanE1 ∪ fanE2)
        let fanF1 : Finset D.Face := Finset.univ.image (fun j : Fin sp1 => boundaryEdgeFace D (ownerStep D j.val a1))
        let fanF2 : Finset D.Face := Finset.univ.image (fun j : Fin sp2 => boundaryEdgeFace D (ownerStep D j.val a2))
        let extF : Finset D.Face := {fL1, fR1, fL2, fR2}
        have hinjE (sp : ℕ) (a : Fin D.B) (hspB : sp ≤ D.B) :
            Set.InjOn (fun j : Fin sp => ownerStep D j.val a) ((Finset.univ : Finset (Fin sp)) : Set (Fin sp)) :=
          fun i _ j _ h => by
            dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
            exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
        have hinjE1 := hinjE sp1 a1 (by omega)
        have hinjE2 := hinjE sp2 a2 (by omega)
        have hinjF1 : Function.Injective (fun j : Fin sp1 => boundaryEdgeFace D (ownerStep D j.val a1)) := by
          intro i j hij; dsimp only at hij
          by_contra hne
          have hk_ne : ownerStep D i.val a1 ≠ ownerStep D j.val a1 :=
            fun h => hne (hinjE1 (Finset.mem_univ i) (Finset.mem_univ j) h)
          exact boundaryEdgeFace_ne_of_shell_apex D hk_ne (hall1 i ▸ hs1) hij
        have hinjF2 : Function.Injective (fun j : Fin sp2 => boundaryEdgeFace D (ownerStep D j.val a2)) := by
          intro i j hij; dsimp only at hij
          by_contra hne
          have hk_ne : ownerStep D i.val a2 ≠ ownerStep D j.val a2 :=
            fun h => hne (hinjE2 (Finset.mem_univ i) (Finset.mem_univ j) h)
          exact boundaryEdgeFace_ne_of_shell_apex D hk_ne (hall2 i ▸ hs2) hij
        have hdisjF12 : Disjoint fanF1 fanF2 := by
          rw [Finset.disjoint_left]; intro f hf1 hf2
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf1
          obtain ⟨j, _, hij⟩ := Finset.mem_image.mp hf2
          have hk_ne : ownerStep D i.val a1 ≠ ownerStep D j.val a2 := fun h =>
            Finset.disjoint_left.mp hdisjE (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
          exact boundaryEdgeFace_ne_of_shell_apex D hk_ne (hall1 i ▸ hs1) hij.symm
        let excF : Finset D.Face := fanF1 ∪ fanF2 ∪ extF
        have hremE_card : remE.card = n := by
          unfold remE fanE1 fanE2
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisjE,
            Finset.card_image_of_injOn hinjE1, Finset.card_image_of_injOn hinjE2, Finset.card_univ,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
        have hexcF_card : excF.card = sp1 + sp2 + 4 := by
          unfold excF extF
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj1.symm, hDisj2.symm⟩),
            Finset.card_union_of_disjoint hdisjF12,
            Finset.card_image_of_injective _ hinjF1, Finset.card_image_of_injective _ hinjF2,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hExtCard]
        have hF_rem_card : (Finset.univ \ excF : Finset D.Face).card = fRem := by
          have heul := face_count_euler D
          have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hexcF_card]; omega
        -- Exact leaf-cap telescoping (`(∑ remE sector + cap1(p1) + cap2(p2)) / U² ≤ fRem * A0`):
        set cap1Area := (cross (scaledCenter D (D.boundary.owner a1))
            (scaledCenter D (D.boundary.owner (ownerStep D sp1 a1))) / 2 -
          orient (scaledCenter D p1) (scaledCenter D (D.boundary.owner a1))
            (scaledCenter D (D.boundary.owner (ownerStep D sp1 a1))) / 2) / upperRadius ^ 2
        set cap2Area := (cross (scaledCenter D (D.boundary.owner a2))
            (scaledCenter D (D.boundary.owner (ownerStep D sp2 a2))) / 2 -
          orient (scaledCenter D p2) (scaledCenter D (D.boundary.owner a2))
            (scaledCenter D (D.boundary.owner (ownerStep D sp2 a2))) / 2) / upperRadius ^ 2
        have hext_sum : (∑ f ∈ extF, scaledFaceArea D f) =
            scaledFaceArea D fL1 + scaledFaceArea D fR1 + scaledFaceArea D fL2 + scaledFaceArea D fR2 :=
          finset_card4_sum fL1 fR1 fL2 fR2 (scaledFaceArea D) hExtCard
        have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + cap1Area + cap2Area ≤ (fRem : ℝ) * A0 := by
          have htel1 := leaf_cap_sector_face_telescope D hT.1 (by omega) (by omega) hall1 hfL1 hfR1
          have htel2 := leaf_cap_sector_face_telescope D hT.1 (by omega) (by omega) hall2 hfL2 hfR2
          have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE1 ∪ fanE2) := by
            ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ excF) ∪ excF := by
            ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have hB5 := lemma_B5_area_telescoping D
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
            Finset.sum_image (fun i hi j hj h => hinjE1 hi hj h),
            Finset.sum_image (fun i hi j hj h => hinjE2 hi hj h)] at hB5
          rw [hpartF, Finset.sum_union disjoint_sdiff_self_left] at hB5
          have hexc_sum : (∑ f ∈ excF, scaledFaceArea D f) =
              (∑ j : Fin sp1, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a1))) +
              (∑ j : Fin sp2, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a2))) +
              (scaledFaceArea D fL1 + scaledFaceArea D fR1 + scaledFaceArea D fL2 + scaledFaceArea D fR2) := by
            unfold excF
            rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hDisj1.symm, hDisj2.symm⟩),
              Finset.sum_union hdisjF12,
              Finset.sum_image (fun i _ j _ h => hinjF1 h),
              Finset.sum_image (fun i _ j _ h => hinjF2 h), hext_sum]
          rw [hexc_sum] at hB5
          have hremF_le : (∑ f ∈ Finset.univ \ excF, scaledFaceArea D f) / upperRadius ^ 2 ≤ (fRem : ℝ) * A0 := by
            rw [Finset.sum_div]
            calc _ ≤ ∑ _ ∈ Finset.univ \ excF, A0 := Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
              _ = (fRem : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul, hF_rem_card]
          have hsum_eq : (∑ j ∈ remE, scaledSectorArea D j) +
              (cross (scaledCenter D (D.boundary.owner a1)) (scaledCenter D (D.boundary.owner (ownerStep D sp1 a1))) / 2 -
                orient (scaledCenter D p1) (scaledCenter D (D.boundary.owner a1))
                  (scaledCenter D (D.boundary.owner (ownerStep D sp1 a1))) / 2) +
              (cross (scaledCenter D (D.boundary.owner a2)) (scaledCenter D (D.boundary.owner (ownerStep D sp2 a2))) / 2 -
                orient (scaledCenter D p2) (scaledCenter D (D.boundary.owner a2))
                  (scaledCenter D (D.boundary.owner (ownerStep D sp2 a2))) / 2) =
              ∑ f ∈ Finset.univ \ excF, scaledFaceArea D f := by linarith only [hB5, htel1, htel2]
          dsimp only [cap1Area, cap2Area]; rw [← add_div, ← add_div, hsum_eq]; exact hremF_le
        set t1V : ℝ := (t1N : ℝ) / 1000000000
        set t2V : ℝ := (t2N : ℝ) / 1000000000
        set dlV : ℝ := (2 * Real.pi - (t1V + t2V)) / (n : ℝ)
        have ht1C : t1Iv.Contains t1V := FixedIv.ofFrac_contains (by decide)
        have ht2C : t2Iv.Contains t2V := FixedIv.ofFrac_contains (by decide)
        have hdlC : dlIv.Contains dlV := by
          have h := FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
            (FixedIv.sub_contains FixedIv.twoPi_contains (FixedIv.add_contains ht1C ht2C))
          simpa only [Int.cast_natCast] using h
        have hdl_bounds : 0 < dlV ∧ dlV < 2 * Real.arcsin upperRadius := by
          have h2a := alpha30Iv_contains.1
          have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
          have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          have h2a_lo : (435 / 1000 : ℝ) < 2 * Real.arcsin upperRadius := by linarith
          have hpi_lo := Real.pi_gt_three
          have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
          rcases hRow with ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩
          · dsimp only [dlV, t1V, t2V, n]; constructor <;> linarith
          · dsimp only [dlV, t1V, t2V, n]; constructor <;> linarith
          · dsimp only [dlV, t1V, t2V, n]; constructor <;> linarith
        obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
        have hsp1_or : (sp1 = 2 ∧ (t1N = 789941815 ∨ t1N = 793000000)) ∨
            (sp1 = 3 ∧ (t1N = 1146304821 ∨ t1N = 1148834294)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
          rcases hRow with ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩ <;> simp
        have hsp2_or : (sp2 = 2 ∧ (t2N = 789941815 ∨ t2N = 793000000)) ∨
            (sp2 = 3 ∧ (t2N = 1146304821 ∨ t2N = 1148834294)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
          rcases hRow with ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, rfl, _, _⟩ <;> simp
        obtain ⟨v1, der1, hv1C, hd1C, hcap1_lb⟩ := b16_leaf_cap_tangent_lower D hT hB16 sp1 t1N t1Iv v1Iv d1Iv p1 a1 hsp1_or rfl hc1 hp1a hp1b hshort1
        obtain ⟨v2, der2, hv2C, hd2C, hcap2_lb⟩ := b16_leaf_cap_tangent_lower D hT hB16 sp2 t2N t2Iv v2Iv d2Iv p2 a2 hsp2_or rfl hc2 hp2a hp2b hshort2
        clear hown hc1 hc2
        set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
        have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) := by
          have h1 : (cLo : ℝ) / (S : ℝ) ≤ (hpIv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo (min d1Iv.lo d2Iv.lo))) S_pos_real.le
          have hring : (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
              (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) := by ring
          rw [hring]; exact h1.trans hhpC.1
        have hc_le_d1 : cVal ≤ der1 :=
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_left _ _))) S_pos_real.le).trans hd1C.1
        have hc_le_d2 : cVal ≤ der2 :=
          (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_trans (min_le_right _ _) (min_le_right _ _))) S_pos_real.le).trans hd2C.1
        have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + chainPolarSpan D sp1 a1 + chainPolarSpan D sp2 a2 = 2 * Real.pi := by
          have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE1 ∪ fanE2) := by
            ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
          have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
          rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
            Finset.sum_image (fun i hi j hj h => hinjE1 hi hj h),
            Finset.sum_image (fun i hi j hj h => hinjE2 hi hj h)] at h2pi
          unfold chainPolarSpan; linarith only [h2pi]
        have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            cVal * (∑ j ∈ remE, scaledPolarGap D j) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_div]
          have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV -
              ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) =
              ∑ _ ∈ remE, (threeEdgeH upperRadius dlV -
                ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
                  (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) := by
            rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
          rw [hconst, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdl_bounds.1 hdl_bounds.2 hc_le_hp D hT.1 j
        have hd1_nn : 0 ≤ chainPolarSpan D sp1 a1 := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
        have hd2_nn : 0 ≤ chainPolarSpan D sp2 a2 := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
        have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV -
            ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
              (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) * dlV) +
            (v1 - der1 * t1V) + (v2 - der2 * t2V) + 2 * Real.pi * cVal ≤ (fRem : ℝ) * A0 := by
          have hm1 := mul_le_mul_of_nonneg_right hc_le_d1 hd1_nn
          have hm2 := mul_le_mul_of_nonneg_right hc_le_d2 hd2_nn
          have hpi_sum : cVal * (∑ j ∈ remE, scaledPolarGap D j) + cVal * chainPolarSpan D sp1 a1 +
              cVal * chainPolarSpan D sp2 a2 = 2 * Real.pi * cVal := by linear_combination cVal * hgap_sum
          change v1 + der1 * (chainPolarSpan D sp1 a1 - t1V) ≤ cap1Area at hcap1_lb
          change v2 + der2 * (chainPolarSpan D sp2 a2 - t2V) ≤ cap2Area at hcap2_lb
          have hsub1 : v1 - der1 * t1V + der1 * chainPolarSpan D sp1 a1 = v1 + der1 * (chainPolarSpan D sp1 a1 - t1V) := by ring
          have hsub2 : v2 - der2 * t2V + der2 * chainPolarSpan D sp2 a2 = v2 + der2 * (chainPolarSpan D sp2 a2 - t2V) := by ring
          linarith only [hgeom, hrem_lb, hcap1_lb, hcap2_lb, hm1, hm2, hpi_sum, hsub1, hsub2]
        have hhpC' : hpIv.Contains ((1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))) := by
          rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
            (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
            (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
          exact hhpC
        have hscN := scaleNat_contains n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
        have hlowC := FixedIv.add_contains
          (FixedIv.add_contains
            (FixedIv.add_contains hscN (FixedIv.sub_contains hv1C (FixedIv.mul_contains hd1C ht1C)))
            (FixedIv.sub_contains hv2C (FixedIv.mul_contains hd2C ht2C)))
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo))
        have hgapC := FixedIv.sub_contains hlowC (scaleNat_contains fRem a0Iv_contains)
        have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) := FixedIv.ofFrac_contains hgD.ne'
        have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) := div_pos (Int.cast_pos.mpr hgN) (Int.cast_pos.mpr hgD)
        have hstrict := fixedIv_lt_of_hi_lt_lo hgC hgapC hrowOk
        linarith only [htot_le, hg_pos, hstrict]

/-- **Direct `B = 17` Two `span = 4` Caps Exclusion on `D`** (`checkB16TwoLeavesAndB17_ok` Part 2):
two arc-disjoint `span = 4` shell caps on `D.m = 30, D.B = 17` yield `False`. -/
theorem b17_two_span4_caps_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    {s1 s2 : Fin D.m} (hs1 : s1 ∈ ShellSites D) (hs2 : s2 ∈ ShellSites D)
    {a1 a2 : Fin D.B}
    (hall1 : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a1) = s1)
    (hall2 : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a2) = s2)
    (hshort1 : chainPolarSpan D 4 a1 < 2 * Real.arcsin (2 / M0))
    (hshort2 : chainPolarSpan D 4 a2 < 2 * Real.arcsin (2 / M0))
    (hdisjE : Disjoint (Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a1))
      (Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a2))) : False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hb17 := hchk.1.2
  clear hchk
  set v2Iv := FixedIv.ofFrac 1179091236 1000000000
  set dl2Iv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi (FixedIv.scaleInt 2 v2Iv)) 9
  cases hown : ownerFnIv q30Iv dl2Iv with
  | none => rw [hown] at hb17; simp only at hb17; cases hb17
  | some q4 =>
    rcases q4 with ⟨_, _, hv2Iv, hp2Iv⟩
    cases hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv v2Iv with
    | none => rw [hown, hell] at hb17; simp only at hb17; cases hb17
    | some evp =>
      rcases evp with ⟨ev2Iv, ep2Iv⟩
      rw [hown, hell] at hb17
      dsimp only at hb17
      set c2Lo := min hp2Iv.lo ep2Iv.lo
      by_cases hcbad : c2Lo ≤ 0
      · rw [ite_eq_left hcbad] at hb17; cases hb17
      rw [ite_eq_right hcbad] at hb17
      simp only [decide_eq_true_eq] at hb17
      have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
        induction t with
        | zero => simp [ownerStep, boundaryShift_zero]
        | succ m ih =>
          have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
            (Function.iterate_succ_apply' D.boundary.next m x).symm
          rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
      let fanE1 : Finset (Fin D.B) := Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a1)
      let fanE2 : Finset (Fin D.B) := Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a2)
      let remE : Finset (Fin D.B) := Finset.univ \ (fanE1 ∪ fanE2)
      let fanF1 : Finset D.Face := Finset.univ.image (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a1))
      let fanF2 : Finset D.Face := Finset.univ.image (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a2))
      have hinjE (a : Fin D.B) :
          Set.InjOn (fun j : Fin 4 => ownerStep D j.val a) ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
        fun i _ j _ h => by
          dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
          exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
      have hinjE1 := hinjE a1; have hinjE2 := hinjE a2
      have hinjF1 : Function.Injective (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a1)) := by
        intro i j hij; dsimp only at hij; by_contra hne
        exact boundaryEdgeFace_ne_of_shell_apex D (fun h => hne (hinjE1 (Finset.mem_univ i) (Finset.mem_univ j) h)) (hall1 i ▸ hs1) hij
      have hinjF2 : Function.Injective (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a2)) := by
        intro i j hij; dsimp only at hij; by_contra hne
        exact boundaryEdgeFace_ne_of_shell_apex D (fun h => hne (hinjE2 (Finset.mem_univ i) (Finset.mem_univ j) h)) (hall2 i ▸ hs2) hij
      have hdisjF12 : Disjoint fanF1 fanF2 := by
        rw [Finset.disjoint_left]; intro f hf1 hf2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf1
        obtain ⟨j, _, hij⟩ := Finset.mem_image.mp hf2
        have hk_ne : ownerStep D i.val a1 ≠ ownerStep D j.val a2 := fun h =>
          Finset.disjoint_left.mp hdisjE (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)
        exact boundaryEdgeFace_ne_of_shell_apex D hk_ne (hall1 i ▸ hs1) hij.symm
      have hremE_card : remE.card = 9 := by
        unfold remE fanE1 fanE2
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisjE,
          Finset.card_image_of_injOn hinjE1, Finset.card_image_of_injOn hinjE2]
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      have hF_rem_card : (Finset.univ \ (fanF1 ∪ fanF2) : Finset D.Face).card = 33 := by
        have heul := face_count_euler D
        have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisjF12,
          Finset.card_image_of_injective _ hinjF1, Finset.card_image_of_injective _ hinjF2]
        simp only [Finset.card_univ, Fintype.card_fin]; rw [hF]; omega
      set cap1Area := (cross (scaledCenter D (D.boundary.owner a1))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a1))) / 2 -
        orient (scaledCenter D s1) (scaledCenter D (D.boundary.owner a1))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a1))) / 2) / upperRadius ^ 2
      set cap2Area := (cross (scaledCenter D (D.boundary.owner a2))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a2))) / 2 -
        orient (scaledCenter D s2) (scaledCenter D (D.boundary.owner a2))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a2))) / 2) / upperRadius ^ 2
      have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + cap1Area + cap2Area ≤ 33 * A0 := by
        have htel1 := fan_sector_face_telescope D hT.1 (by decide) (by omega) hall1
        have htel2 := fan_sector_face_telescope D hT.1 (by decide) (by omega) hall2
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE1 ∪ fanE2) := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ (fanF1 ∪ fanF2)) ∪ (fanF1 ∪ fanF2) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hB5 := lemma_B5_area_telescoping D
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
          Finset.sum_image (fun i hi j hj h => hinjE1 hi hj h),
          Finset.sum_image (fun i hi j hj h => hinjE2 hi hj h)] at hB5
        rw [hpartF, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjF12,
          Finset.sum_image (fun i _ j _ h => hinjF1 h),
          Finset.sum_image (fun i _ j _ h => hinjF2 h)] at hB5
        rw [Finset.sum_sub_distrib] at htel1 htel2
        have hremF_le : (∑ f ∈ Finset.univ \ (fanF1 ∪ fanF2), scaledFaceArea D f) / upperRadius ^ 2 ≤ 33 * A0 := by
          rw [Finset.sum_div]
          calc _ ≤ ∑ _ ∈ Finset.univ \ (fanF1 ∪ fanF2), A0 :=
                Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
            _ = 33 * A0 := by rw [Finset.sum_const, nsmul_eq_mul, hF_rem_card]; norm_num
        have hsum_eq : (∑ j ∈ remE, scaledSectorArea D j) +
            (cross (scaledCenter D (D.boundary.owner a1)) (scaledCenter D (D.boundary.owner (ownerStep D 4 a1))) / 2 -
              orient (scaledCenter D s1) (scaledCenter D (D.boundary.owner a1))
                (scaledCenter D (D.boundary.owner (ownerStep D 4 a1))) / 2) +
            (cross (scaledCenter D (D.boundary.owner a2)) (scaledCenter D (D.boundary.owner (ownerStep D 4 a2))) / 2 -
              orient (scaledCenter D s2) (scaledCenter D (D.boundary.owner a2))
                (scaledCenter D (D.boundary.owner (ownerStep D 4 a2))) / 2) =
            ∑ f ∈ Finset.univ \ (fanF1 ∪ fanF2), scaledFaceArea D f := by linarith
        dsimp only [cap1Area, cap2Area]; rw [← add_div, ← add_div, hsum_eq]; exact hremF_le
      set v2V : ℝ := 1179091236 / 1000000000
      set dl2V : ℝ := (2 * Real.pi - 2 * v2V) / 9
      have hv2C : v2Iv.Contains v2V := FixedIv.ofFrac_contains (by decide)
      have hdl2C : dl2Iv.Contains dl2V := by
        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 9)
          (FixedIv.sub_contains FixedIv.twoPi_contains
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hv2C))
        convert h using 1
      have hdl2_bounds : 0 < dl2V ∧ dl2V < 2 * Real.arcsin upperRadius := by
        have h2a := alpha30Iv_contains.1
        have hlt : 439 * S < 2000 * alpha30Iv.lo := by decide +kernel
        have hdiv : ((439 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        have hpi_lo := Real.pi_gt_three
        have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
        dsimp only [dl2V, v2V]; constructor <;> linarith only [h2a, hdiv, hpi_lo, hpi_hi]
      obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdl2C
      obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell hv2C
      have hv2_lt : v2V < 2 * Real.arcsin (2 / M0) := by
        have h1 := asin2MIv_contains.1
        have hlt : 118 * S < 200 * asin2MIv.lo := by decide +kernel
        have hdiv : ((118 * S : Int) : ℝ) / (S : ℝ) < ((200 * asin2MIv.lo : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        dsimp only [v2V]; linarith only [h1, hdiv]
      have hdp12 : 12 ≤ ellMDeriv v2V :=
        ellMDeriv_ge12_of_mem (num := 1179091236) (by simp) hell (by simpa only [Int.cast_ofNat] using hepC)
      clear hown hell
      have hcap1_lb := shell_cap_ellM_tangent_lower D hT (by decide) (by omega) hall1 hshort1 (by dsimp [v2V]; norm_num) hv2_lt hdp12
      have hcap2_lb := shell_cap_ellM_tangent_lower D hT (by decide) (by omega) hall2 hshort2 (by dsimp [v2V]; norm_num) hv2_lt hdp12
      set cVal : ℝ := (c2Lo : ℝ) / (S : ℝ)
      have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
          (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2)) := by
        have h1 : (c2Lo : ℝ) / (S : ℝ) ≤ (hp2Iv.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hp2Iv.lo ep2Iv.lo)) S_pos_real.le
        have hring : (1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
            (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2)) =
            (1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
            (radialLogDeriv upperRadius (dl2V / 2) * Real.sin dl2V + Real.cos dl2V) := by ring
        rw [hring]; exact h1.trans hhpC.1
      have hc_le_ep : cVal ≤ ellMDeriv v2V := by
        have h1 : (c2Lo : ℝ) / (S : ℝ) ≤ (ep2Iv.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hp2Iv.lo ep2Iv.lo)) S_pos_real.le
        exact h1.trans hepC.1
      have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + chainPolarSpan D 4 a1 + chainPolarSpan D 4 a2 = 2 * Real.pi := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE1 ∪ fanE2) := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
          Finset.sum_image (fun i hi j hj h => hinjE1 hi hj h),
          Finset.sum_image (fun i hi j hj h => hinjE2 hi hj h)] at h2pi
        unfold chainPolarSpan; linarith
      have hrem_lb : 9 * (threeEdgeH upperRadius dl2V -
          ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
            (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) * dl2V) +
          cVal * (∑ j ∈ remE, scaledPolarGap D j) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        have hconst : (9 : ℝ) * (threeEdgeH upperRadius dl2V -
            ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
              (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) * dl2V) =
            ∑ _ ∈ remE, (threeEdgeH upperRadius dl2V -
              ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
                (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) * dl2V) := by
          rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num
        rw [hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdl2_bounds.1 hdl2_bounds.2 hc_le_hp D hT.1 j
      have hd1_nn : 0 ≤ chainPolarSpan D 4 a1 := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
      have hd2_nn : 0 ≤ chainPolarSpan D 4 a2 := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
      have htot_le : 9 * (threeEdgeH upperRadius dl2V -
          ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
            (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) * dl2V) +
          2 * (ellMFn v2V - ellMDeriv v2V * v2V) + 2 * Real.pi * cVal ≤ 33 * A0 := by
        have hm1 := mul_le_mul_of_nonneg_right hc_le_ep hd1_nn
        have hm2 := mul_le_mul_of_nonneg_right hc_le_ep hd2_nn
        have hpi_sum : cVal * (∑ j ∈ remE, scaledPolarGap D j) + cVal * chainPolarSpan D 4 a1 +
            cVal * chainPolarSpan D 4 a2 = 2 * Real.pi * cVal := by linear_combination cVal * hgap_sum
        change ellMFn v2V + ellMDeriv v2V * (chainPolarSpan D 4 a1 - v2V) ≤ cap1Area at hcap1_lb
        change ellMFn v2V + ellMDeriv v2V * (chainPolarSpan D 4 a2 - v2V) ≤ cap2Area at hcap2_lb
        have hsub1 : ellMFn v2V - ellMDeriv v2V * v2V + ellMDeriv v2V * chainPolarSpan D 4 a1 =
            ellMFn v2V + ellMDeriv v2V * (chainPolarSpan D 4 a1 - v2V) := by ring
        have hsub2 : ellMFn v2V - ellMDeriv v2V * v2V + ellMDeriv v2V * chainPolarSpan D 4 a2 =
            ellMFn v2V + ellMDeriv v2V * (chainPolarSpan D 4 a2 - v2V) := by ring
        have h1 : ellMFn v2V - ellMDeriv v2V * v2V + cVal * chainPolarSpan D 4 a1 ≤ cap1Area := by
          rw [← hsub1] at hcap1_lb; exact (add_le_add le_rfl hm1).trans hcap1_lb
        have h2 : ellMFn v2V - ellMDeriv v2V * v2V + cVal * chainPolarSpan D 4 a2 ≤ cap2Area := by
          rw [← hsub2] at hcap2_lb; exact (add_le_add le_rfl hm2).trans hcap2_lb
        calc
          _ = (9 * (threeEdgeH upperRadius dl2V -
                ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
                  (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) * dl2V) +
                cVal * (∑ j ∈ remE, scaledPolarGap D j)) +
              (ellMFn v2V - ellMDeriv v2V * v2V + cVal * chainPolarSpan D 4 a1) +
              (ellMFn v2V - ellMDeriv v2V * v2V + cVal * chainPolarSpan D 4 a2) := by
            linear_combination -hpi_sum
          _ ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + cap1Area + cap2Area :=
            add_le_add (add_le_add hrem_lb h1) h2
          _ ≤ 33 * A0 := hgeom
      have hhpC' : hp2Iv.Contains ((1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
          (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2))) := by
        rw [show (1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
          (Real.cos dl2V + Real.sin dl2V * radialLogDeriv upperRadius (dl2V / 2)) =
          (1 / 2) * radialRho upperRadius (dl2V / 2) ^ 2 *
          (radialLogDeriv upperRadius (dl2V / 2) * Real.sin dl2V + Real.cos dl2V) by ring]
        exact hhpC
      have hsc9 := scaleNat_contains 9 (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdl2C))
      have hsc2 := scaleNat_contains 2 (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC hv2C))
      have hsc33 := scaleNat_contains 33 a0Iv_contains
      have hgapC := FixedIv.sub_contains
        (FixedIv.add_contains (FixedIv.add_contains hsc9 hsc2)
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains c2Lo))) hsc33
      have h4C : (FixedIv.ofInt 4).Contains (4 : ℝ) := by
        simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 4
      have hstrict := fixedIv_lt_of_hi_lt_lo h4C hgapC hb17
      norm_num at hstrict
      linarith only [htot_le, hstrict]

/-- **Direct `B = 17` `span = 4` Cap + Disjoint `OOO` Ear Exclusion on `D`**
(`checkB16TwoLeavesAndB17_ok` Part 3): yields `False` directly on `D`. -/
theorem b17_span4_plus_ooo_ear_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    {s : Fin D.m} (hs : s ∈ ShellSites D) {a kEar : Fin D.B}
    (hall : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a) = s)
    (hshort : chainPolarSpan D 4 a < 2 * Real.arcsin (2 / M0))
    (hkEar : isRawOOOEars D kEar)
    (hdisjE : Disjoint (Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a))
      ({boundaryPrev D kEar, kEar} : Finset (Fin D.B))) : False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkB16TwoLeavesAndB17 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hb17e := hchk.2
  clear hchk
  set deIv := FixedIv.ofFrac 1160390639 1000000000
  set dleIv := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi beta30Iv) deIv) 11
  set m2 := FixedIv.sq m30Iv
  cases hown : ownerFnIv q30Iv dleIv with
  | none => rw [hown] at hb17e; simp only at hb17e; cases hb17e
  | some q4 =>
    rcases q4 with ⟨_, _, hveIv, hpeIv⟩
    cases hell : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv deIv with
    | none => rw [hown, hell] at hb17e; simp only at hb17e; cases hb17e
    | some evp =>
      rcases evp with ⟨eveIv, epeIv⟩
      rw [hown, hell] at hb17e
      dsimp only at hb17e
      set ceLo := min hpeIv.lo epeIv.lo
      by_cases hcbad : ceLo ≤ (FixedIv.divPosInt m2 2).hi
      · rw [ite_eq_left hcbad] at hb17e; cases hb17e
      rw [ite_eq_right hcbad] at hb17e
      simp only [decide_eq_true_eq] at hb17e
      have hownerStep_eq (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
        induction t with
        | zero => simp [ownerStep, boundaryShift_zero]
        | succ m ih =>
          have hstep : D.boundary.next (ownerStep D m x) = ownerStep D (m + 1) x :=
            (Function.iterate_succ_apply' D.boundary.next m x).symm
          rw [← hstep, ih, ← boundaryShift_add, boundaryShift_one]
      let fanE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin 4 => ownerStep D j.val a)
      let earE : Finset (Fin D.B) := {boundaryPrev D kEar, kEar}
      let remE : Finset (Fin D.B) := Finset.univ \ (fanE ∪ earE)
      let fanF : Finset D.Face := Finset.univ.image (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a))
      let earF : D.Face := boundaryEdgeFace D kEar
      have hinjE : Set.InjOn (fun j : Fin 4 => ownerStep D j.val a) ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
        fun i _ j _ h => by
          dsimp only at h; rw [hownerStep_eq, hownerStep_eq] at h
          exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
      have hinjF : Function.Injective (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a)) := by
        intro i j hij; dsimp only at hij; by_contra hne
        exact boundaryEdgeFace_ne_of_shell_apex D (fun h => hne (hinjE (Finset.mem_univ i) (Finset.mem_univ j) h)) (hall i ▸ hs) hij
      have hear_not_fan : earF ∉ fanF := by
        intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        have hk_ne : ownerStep D i.val a ≠ kEar := fun h =>
          Finset.disjoint_left.mp hdisjE (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (by rw [h]; simp)
        exact boundaryEdgeFace_ne_of_shell_apex D hk_ne (hall i ▸ hs) hi
      have hprev_ne_k : boundaryPrev D kEar ≠ kEar := by
        intro h; have := congrArg D.boundary.next h; rw [boundaryNext_prev] at this
        have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
        exact D.boundary.neighbor_labels_ne (by omega) kEar (congrArg D.boundary.owner this)
      have hremE_card : remE.card = 11 := by
        unfold remE fanE earE
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisjE,
          Finset.card_image_of_injOn hinjE, Finset.card_pair hprev_ne_k]
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      have hF_rem_card : (Finset.univ \ insert earF fanF : Finset D.Face).card = 36 := by
        have heul := face_count_euler D
        have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hear_not_fan,
          Finset.card_image_of_injective _ hinjF]
        simp only [Finset.card_univ, Fintype.card_fin]; rw [hF]; omega
      -- Ear chord telescoping `sector(prev kEar) + sector(kEar) - face(earF) = cross(p_prev, p_next)/2`:
      set pPrev := scaledCenter D (D.boundary.owner (boundaryPrev D kEar))
      set pNext := scaledCenter D (D.boundary.owner (D.boundary.next kEar))
      have hear_tel : scaledSectorArea D (boundaryPrev D kEar) + scaledSectorArea D kEar -
          scaledFaceArea D earF = cross pPrev pNext / 2 :=
        raw_ear_sector_telescope D hT.1 hkEar
      set dEar := scaledPolarGap D (boundaryPrev D kEar) + scaledPolarGap D kEar
      have hchain2 := chain_polar_span_eq D hT.1 (boundaryPrev D kEar) (r := 2) (by decide) (by decide)
      have hstep2 : ownerStep D 2 (boundaryPrev D kEar) = D.boundary.next kEar := by
        change D.boundary.next (D.boundary.next (boundaryPrev D kEar)) = D.boundary.next kEar; rw [boundaryNext_prev]
      have hspan2 : chainPolarSpan D 2 (boundaryPrev D kEar) = dEar := by
        unfold chainPolarSpan dEar; rw [Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, ownerStep, Function.iterate_zero, id_eq,
          Function.iterate_one, boundaryNext_prev]
      have hdEar_pos : 0 < dEar := by simpa only [hspan2] using hchain2.2.2.2.1
      have hdEar_lt_pi : dEar < Real.pi := by simpa only [hspan2] using hchain2.2.2.2.2.1
      have hang_ear : angle pPrev pNext = dEar := by simpa only [hstep2, hspan2] using hchain2.2.2.1
      have hcr_ear : 0 < cross pPrev pNext := by simpa only [hstep2] using hchain2.1
      have hdEar_le_b0 : dEar ≤ 2 * Real.arcsin (1 / M0) := by
        have hfv := rawOOOEars_face_val D hkEar
        have hne : D.boundary.owner (boundaryPrev D kEar) ≠ D.boundary.owner (D.boundary.next kEar) := by
          intro h
          have he := D.owner_injective h
          have h2 : boundaryShift D (boundaryPrev D kEar) 2 = boundaryShift D (boundaryPrev D kEar) 0 := by
            rw [boundaryShift_two, boundaryNext_prev, ← he, boundaryShift_zero]
          exact (by decide : 2 ≠ 0) ((boundaryShift_eq_iff D (boundaryPrev D kEar) (by omega) (by omega)).mp h2)
        have hadj := adjacent_of_face D earF hne (by rw [hfv]; simp) (by rw [hfv]; simp)
        have hlt := oo_chord_angle_lt_beta0 D hT.1 hadj
        rw [hang_ear] at hlt; exact hlt.le
      have hear_area_ge : (1 / 2) * M0 ^ 2 * Real.sin dEar ≤ cross pPrev pNext / 2 / upperRadius ^ 2 := by
        have hcr := cross_eq_length_mul_sin_of_pos hcr_ear
        rw [hang_ear] at hcr; rw [hcr]
        have hr1 := (lemma_B1_radial_band D hT.1 (boundaryPrev D kEar)).1
        have hr2 := (lemma_B1_radial_band D hT.1 (D.boundary.next kEar)).1
        have hM2 : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner (boundaryPrev D kEar)) *
            scaledNormRadius D (D.boundary.owner (D.boundary.next kEar)) := by
          rw [_root_.sq]; exact mul_le_mul hr1.le hr2.le (by unfold M0; linarith [Q0_gt_four])
            (by unfold M0 at *; linarith [Q0_gt_four, hr1])
        have hsin_nn : 0 ≤ Real.sin dEar := Real.sin_nonneg_of_nonneg_of_le_pi hdEar_pos.le hdEar_lt_pi.le
        have h1 : (1 / 2) * M0 ^ 2 * Real.sin dEar ≤
            (1 / 2) * (scaledNormRadius D (D.boundary.owner (boundaryPrev D kEar)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next kEar))) * Real.sin dEar :=
          mul_le_mul_of_nonneg_right (by linarith) hsin_nn
        have h2 : length pPrev * length pNext * Real.sin dEar / 2 / upperRadius ^ 2 =
            (1 / 2) * (scaledNormRadius D (D.boundary.owner (boundaryPrev D kEar)) *
              scaledNormRadius D (D.boundary.owner (D.boundary.next kEar))) * Real.sin dEar := by
          dsimp only [scaledNormRadius, pPrev, pNext]; field_simp [upperRadius_pos.ne']
        linarith only [h1, h2]
      -- Assemble `hgeom`:
      set capArea := (cross (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 -
        orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2) / upperRadius ^ 2
      have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea +
          (1 / 2) * M0 ^ 2 * Real.sin dEar ≤ 36 * A0 := by
        have htel := fan_sector_face_telescope D hT.1 (by decide) (by omega) hall
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE ∪ earE) := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ insert earF fanF) ∪ insert earF fanF := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have hB5 := lemma_B5_area_telescoping D
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
          Finset.sum_image (fun i hi j hj h => hinjE hi hj h), Finset.sum_pair hprev_ne_k] at hB5
        rw [hpartF, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_insert hear_not_fan,
          Finset.sum_image (fun i _ j _ h => hinjF h)] at hB5
        rw [Finset.sum_sub_distrib] at htel
        have hremF_le : (∑ f ∈ Finset.univ \ insert earF fanF, scaledFaceArea D f) / upperRadius ^ 2 ≤ 36 * A0 := by
          rw [Finset.sum_div]
          calc _ ≤ ∑ _ ∈ Finset.univ \ insert earF fanF, A0 :=
                Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
            _ = 36 * A0 := by rw [Finset.sum_const, nsmul_eq_mul, hF_rem_card]; norm_num
        have hsum_eq : (∑ j ∈ remE, scaledSectorArea D j) +
            (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 -
              orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
                (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2) +
            cross pPrev pNext / 2 =
            ∑ f ∈ Finset.univ \ insert earF fanF, scaledFaceArea D f := by linarith [hear_tel]
        dsimp only [capArea]
        have h1 : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
            (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 -
              orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
                (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2) / upperRadius ^ 2 +
            cross pPrev pNext / 2 / upperRadius ^ 2 ≤ 36 * A0 := by
          rw [← add_div, ← add_div, hsum_eq]; exact hremF_le
        linarith
      -- Connect `deV`, `dleV`, `ceVal > M0^2 / 2`, and Lipschitz `earTerm`.
      set deV : ℝ := 1160390639 / 1000000000
      set b0V : ℝ := 2 * Real.arcsin (1 / M0)
      set dleV : ℝ := (2 * Real.pi - b0V - deV) / 11
      have hdeC : deIv.Contains deV := FixedIv.ofFrac_contains (by decide)
      have hdleC : dleIv.Contains dleV := by
        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 11)
          (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains beta30Iv_contains) hdeC)
        convert h using 1
      have hdle_bounds : 0 < dleV ∧ dleV < 2 * Real.arcsin upperRadius := by
        have h2a := alpha30Iv_contains.1
        have hltA : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
        have hdivA : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hltA) S_pos_real
        push_cast at hdivA; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdivA
        have hb0_lo : 56 / 100 < b0V := by
          have hb := beta30Iv_contains.1
          have hlt : 56 * S < 100 * beta30Iv.lo := by decide +kernel
          have hdiv : ((56 * S : Int) : ℝ) / (S : ℝ) < ((100 * beta30Iv.lo : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith only [hb, hdiv]
        have hb0_hi : b0V < 6 / 10 := by
          have hb := beta30Iv_contains.2
          have hlt : 10 * beta30Iv.hi < 6 * S := by decide +kernel
          have hdiv : ((10 * beta30Iv.hi : Int) : ℝ) / (S : ℝ) < ((6 * S : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv; linarith only [hb, hdiv]
        have hpi_lo := Real.pi_gt_three
        have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
        dsimp only [dleV, deV]; constructor <;> linarith only [h2a, hdivA, hb0_lo, hb0_hi, hpi_lo, hpi_hi]
      obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdleC
      obtain ⟨hevC, hepC⟩ := ellMValDerIv_sound hell hdeC
      have hde_lt : deV < 2 * Real.arcsin (2 / M0) := by
        have h1 := asin2MIv_contains.1
        have hlt : 117 * S < 200 * asin2MIv.lo := by decide +kernel
        have hdiv : ((117 * S : Int) : ℝ) / (S : ℝ) < ((200 * asin2MIv.lo : Int) : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
        push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
        dsimp only [deV]; linarith only [h1, hdiv]
      have hdp12 : 12 ≤ ellMDeriv deV :=
        ellMDeriv_ge12_of_mem (num := 1160390639) (by simp) hell (by simpa only [Int.cast_ofNat] using hepC)
      clear hown hell
      have hcap_lb := shell_cap_ellM_tangent_lower D hT (by decide) (by omega) hall hshort (by dsimp [deV]; norm_num) hde_lt hdp12
      set ceVal : ℝ := (ceLo : ℝ) / (S : ℝ)
      have hce_gt_halfM2 : (1 / 2) * M0 ^ 2 < ceVal := by
        have hhm2 : (FixedIv.divPosInt m2 2).Contains ((1 / 2) * M0 ^ 2) := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sq_contains m30Iv_contains)
          convert h using 1; norm_num; ring
        have hlt : ((FixedIv.divPosInt m2 2).hi : ℝ) / (S : ℝ) < (ceLo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr (lt_of_not_ge hcbad)) S_pos_real
        exact lt_of_le_of_lt hhm2.2 hlt
      have hear_lip : (1 / 2) * M0 ^ 2 * Real.sin b0V - ceVal * b0V + ceVal * dEar ≤
          (1 / 2) * M0 ^ 2 * Real.sin dEar := by
        have hsin_lip : Real.sin b0V - Real.sin dEar ≤ b0V - dEar := by
          have h := (abs_le.mp (Real.abs_sin_sub_sin_le b0V dEar)).2
          rwa [abs_of_nonneg (by linarith only [hdEar_le_b0])] at h
        have h1 : (1 / 2) * M0 ^ 2 * (b0V - dEar) ≤ ceVal * (b0V - dEar) :=
          mul_le_mul_of_nonneg_right hce_gt_halfM2.le (by linarith only [hdEar_le_b0])
        have h2 : (1 / 2) * M0 ^ 2 * (Real.sin b0V - Real.sin dEar) ≤ (1 / 2) * M0 ^ 2 * (b0V - dEar) :=
          mul_le_mul_of_nonneg_left hsin_lip (by positivity)
        linarith only [h1, h2]
      have hce_le_hp : ceVal ≤ (1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
          (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2)) := by
        have h1 : (ceLo : ℝ) / (S : ℝ) ≤ (hpeIv.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpeIv.lo epeIv.lo)) S_pos_real.le
        have hring : (1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
            (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2)) =
            (1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
            (radialLogDeriv upperRadius (dleV / 2) * Real.sin dleV + Real.cos dleV) := by ring
        rw [hring]; exact h1.trans hhpC.1
      have hce_le_ep : ceVal ≤ ellMDeriv deV := by
        have h1 : (ceLo : ℝ) / (S : ℝ) ≤ (epeIv.lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpeIv.lo epeIv.lo)) S_pos_real.le
        exact h1.trans hepC.1
      have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + chainPolarSpan D 4 a + dEar = 2 * Real.pi := by
        have hpartB : (Finset.univ : Finset (Fin D.B)) = remE ∪ (fanE ∪ earE) := by
          ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
        have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
        rw [hpartB, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
          Finset.sum_image (fun i hi j hj h => hinjE hi hj h), Finset.sum_pair hprev_ne_k] at h2pi
        unfold chainPolarSpan dEar; linarith only [h2pi]
      have hrem_lb : 11 * (threeEdgeH upperRadius dleV -
          ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
            (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) +
          ceVal * (∑ j ∈ remE, scaledPolarGap D j) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        have hconst : (11 : ℝ) * (threeEdgeH upperRadius dleV -
            ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
              (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) =
            ∑ _ ∈ remE, (threeEdgeH upperRadius dleV -
              ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
                (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) := by
          rw [Finset.sum_const, nsmul_eq_mul, hremE_card]; norm_num
        rw [hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdle_bounds.1 hdle_bounds.2 hce_le_hp D hT.1 j
      have hd_nn : 0 ≤ chainPolarSpan D 4 a := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
      have htot_le : 11 * (threeEdgeH upperRadius dleV -
          ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
            (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) +
          (ellMFn deV - ellMDeriv deV * deV) +
          ((1 / 2) * M0 ^ 2 * Real.sin b0V - ceVal * b0V) + 2 * Real.pi * ceVal ≤ 36 * A0 := by
        have hm := mul_le_mul_of_nonneg_right hce_le_ep hd_nn
        have hpi_sum : ceVal * (∑ j ∈ remE, scaledPolarGap D j) + ceVal * chainPolarSpan D 4 a +
            ceVal * dEar = 2 * Real.pi * ceVal := by linear_combination ceVal * hgap_sum
        change ellMFn deV + ellMDeriv deV * (chainPolarSpan D 4 a - deV) ≤ capArea at hcap_lb
        have hsub1 : ellMFn deV - ellMDeriv deV * deV + ellMDeriv deV * chainPolarSpan D 4 a =
            ellMFn deV + ellMDeriv deV * (chainPolarSpan D 4 a - deV) := by ring
        have h1 : ellMFn deV - ellMDeriv deV * deV + ceVal * chainPolarSpan D 4 a ≤ capArea := by
          rw [← hsub1] at hcap_lb; exact (add_le_add le_rfl hm).trans hcap_lb
        calc
          _ = (11 * (threeEdgeH upperRadius dleV -
                ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
                  (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) +
                ceVal * (∑ j ∈ remE, scaledPolarGap D j)) +
              (ellMFn deV - ellMDeriv deV * deV + ceVal * chainPolarSpan D 4 a) +
              ((1 / 2) * M0 ^ 2 * Real.sin b0V - ceVal * b0V + ceVal * dEar) := by
            linear_combination -hpi_sum
          _ ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea + (1 / 2) * M0 ^ 2 * Real.sin dEar :=
            add_le_add (add_le_add hrem_lb h1) hear_lip
          _ ≤ 36 * A0 := hgeom
      have hhpC' : hpeIv.Contains ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
          (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) := by
        rw [show (1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
          (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2)) =
          (1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
          (radialLogDeriv upperRadius (dleV / 2) * Real.sin dleV + Real.cos dleV) by ring]
        exact hhpC
      have hsc11 := scaleNat_contains 11 (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdleC))
      have hsc36 := scaleNat_contains 36 a0Iv_contains
      have hmSinB : (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.sin beta30Iv)) 2).Contains
          ((1 / 2) * M0 ^ 2 * Real.sin b0V) := by
        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains beta30Iv_contains))
        rw [show (1 / 2 : ℝ) * M0 ^ 2 * Real.sin b0V = M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) / (2 : Int) by
          dsimp only [b0V]; norm_num; ring]
        exact h
      have hearTermC := FixedIv.sub_contains hmSinB (FixedIv.mul_contains (FixedIv.point_contains ceLo) beta30Iv_contains)
      have hgapC := FixedIv.sub_contains
        (FixedIv.add_contains
          (FixedIv.add_contains
            (FixedIv.add_contains hsc11 (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC hdeC)))
            hearTermC)
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains ceLo)))
        hsc36
      have hgC : (FixedIv.ofFrac 9 100).Contains ((9 : ℝ) / 100) := by
        simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 9) (den := 100) (by decide)
      have hstrict := fixedIv_lt_of_hi_lt_lo hgC hgapC hb17e
      have hstrict' : (9 / 100 : ℝ) <
          11 * (threeEdgeH upperRadius dleV -
            ((1 / 2) * radialRho upperRadius (dleV / 2) ^ 2 *
              (Real.cos dleV + Real.sin dleV * radialLogDeriv upperRadius (dleV / 2))) * dleV) +
          (ellMFn deV - ellMDeriv deV * deV) +
          ((1 / 2) * M0 ^ 2 * Real.sin b0V - ceVal * b0V) + 2 * Real.pi * ceVal - 36 * A0 := by
        dsimp only [ceVal, b0V] at hstrict ⊢; rw [one_div] at hstrict ⊢; norm_num at hstrict ⊢; exact hstrict
      linarith only [htot_le, hstrict']

/-- **Direct `three_span16` Certified Margin Theorem (`checkThreeSpan16_ok` → Real Inequality)**:
extracts the certified exact lower-bound inequality at `zr = 265/100, b = 15/32, t0 = 109764507/10^9`
from `Frontend.IntervalChecks.checkThreeSpan16_ok` and connects it to any `B = 16, e = 0` span-3
two-edge cap budget on `D`. -/
theorem three_span16_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) (_hm30 : D.m = 30) (_hB16 : D.B = 16)
    (hBudget : let bo := capDeriv (265 / 100)
      let ao := capFn (265 / 100) - bo * (265 / 100)
      let ordJ := fun d => taxedOrdFn bo d + A0 - ao
      let t0 : ℝ := 109764507 / 1000000000
      let d0 : ℝ := 2 * t0 + 4 * Real.arcsin upperRadius
      let ta : ℝ := t0 + Real.arcsin upperRadius
      let toV : ℝ := (2 * Real.pi - d0 - 2 * ta) / 11
      let b : ℝ := 15 / 32
      let kappa : ℝ := 2 * (A0 - 1) - 1 / 9
      let p0 := radialRho upperRadius t0 ^ 2
      let w0 := Real.sin d0 / 2 + 2 * b * (1 - Real.cos d0)
      let wp0 := Real.cos d0 / 2 + 2 * b * Real.sin d0
      let res := (-2 * taxedOrdDeriv bo toV + 2 * taxedOrdDeriv bo ta +
        2 * p0 * radialLogDeriv upperRadius t0 * w0) + 2 * (-taxedOrdDeriv bo toV + p0 * wp0)
      11 * ordJ toV + 2 * ordJ ta + p0 * w0 - 8 + kappa - Real.arcsin upperRadius * |res| ≤ 37 * A0) :
    False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeSpan16_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeSpan16 at hchk
  dsimp only at hchk
  set zr := FixedIv.ofFrac 265 100
  cases hcv : capValDerIv zr with
  | none => rw [hcv] at hchk; simp only at hchk; cases hchk
  | some vrbo =>
    rcases vrbo with ⟨vrIv, boIv⟩
    rw [hcv] at hchk
    dsimp only at hchk
    set aoIv := FixedIv.sub vrIv (FixedIv.mul boIv zr)
    set bIv := FixedIv.ofFrac 15 32
    set kappaIv := FixedIv.sub (FixedIv.scaleInt 2 (FixedIv.sub a0Iv FixedIv.one)) (FixedIv.ofFrac 1 9)
    set t0Iv := FixedIv.ofFrac 109764507 1000000000
    set d0Iv := FixedIv.add (FixedIv.scaleInt 2 t0Iv) (FixedIv.scaleInt 4 alpha30Iv)
    set taIv := FixedIv.add t0Iv alpha30Iv
    set toIv := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi d0Iv) (FixedIv.scaleInt 2 taIv)) 11
    cases ho1 : ownerFnIv q30Iv toIv with
    | none => rw [ho1] at hchk; simp only at hchk; cases hchk
    | some q1 =>
      rcases q1 with ⟨f1Iv, lp1Iv, _, _⟩
      cases ho2 : ownerFnIv q30Iv taIv with
      | none => rw [ho1, ho2] at hchk; simp only at hchk; cases hchk
      | some q2 =>
        rcases q2 with ⟨f2Iv, lp2Iv, _, _⟩
        cases ho3 : ownerFnIv q30Iv (FixedIv.scaleInt 2 t0Iv) with
        | none => rw [ho1, ho2, ho3] at hchk; simp only at hchk; cases hchk
        | some q4 =>
          rcases q4 with ⟨fIv, lpIv, _, _⟩
          rw [ho1, ho2, ho3] at hchk
          dsimp only at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨hvrC, hboC, _, _⟩ := capValDerIv_sound hcv (FixedIv.ofFrac_contains (by decide))
          have haoC : aoIv.Contains (capFn (265 / 100) - capDeriv (265 / 100) * (265 / 100)) :=
            FixedIv.sub_contains hvrC (FixedIv.mul_contains hboC (FixedIv.ofFrac_contains (by decide)))
          have ordEval_sound : ∀ {dIv f' lp' h' hp' : FixedIv} {d : ℝ},
              ownerFnIv q30Iv dIv = some (f', lp', h', hp') → dIv.Contains d →
              let w := FixedIv.sub (FixedIv.sin dIv)
                (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sub FixedIv.one (FixedIv.cos dIv))))
              let wp := FixedIv.sub (FixedIv.cos dIv)
                (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sin dIv)))
              (FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq f') w) 2) a0Iv) aoIv).Contains
                (taxedOrdFn (capDeriv (265 / 100)) d + A0 -
                  (capFn (265 / 100) - capDeriv (265 / 100) * (265 / 100))) ∧
              (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq f') (FixedIv.add (FixedIv.mul lp' w) wp)) 2).Contains
                (taxedOrdDeriv (capDeriv (265 / 100)) d) := by
            intro dIv f' lp' h' hp' d ho hd
            obtain ⟨hf', hlp', _, _, _⟩ := ownerFnIv_sound ho hd
            have hw4 := FixedIv.scaleInt_contains 4
              (FixedIv.mul_contains hboC (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd)))
            simp only [Int.cast_ofNat] at hw4
            have hwp4 := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hboC (FixedIv.sin_contains hd))
            simp only [Int.cast_ofNat] at hwp4
            have hwC := FixedIv.sub_contains (FixedIv.sin_contains hd) hw4
            have hwpC := FixedIv.sub_contains (FixedIv.cos_contains hd) hwp4
            have hf2C := FixedIv.sq_contains hf'
            constructor
            · have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2C hwC)
              have h2 := FixedIv.sub_contains (FixedIv.add_contains h1 a0Iv_contains) haoC
              unfold taxedOrdFn; convert h2 using 1; norm_num; ring
            · have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains hf2C (FixedIv.add_contains (FixedIv.mul_contains hlp' hwC) hwpC))
              unfold taxedOrdDeriv; convert h1 using 1; norm_num; ring
          set t0 : ℝ := 109764507 / 1000000000
          set d0 : ℝ := 2 * t0 + 4 * Real.arcsin upperRadius
          set ta : ℝ := t0 + Real.arcsin upperRadius
          set toV : ℝ := (2 * Real.pi - d0 - 2 * ta) / 11
          have ht0C : t0Iv.Contains t0 := FixedIv.ofFrac_contains (by decide)
          have hd0C : d0Iv.Contains d0 := FixedIv.add_contains
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 ht0C)
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 alpha30Iv_contains)
          have htaC : taIv.Contains ta := FixedIv.add_contains ht0C alpha30Iv_contains
          have htoC : toIv.Contains toV := by
            have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 11)
              (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains hd0C)
                (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 htaC))
            convert h using 1
          obtain ⟨hjoC, hjopC⟩ := ordEval_sound ho1 htoC
          obtain ⟨hjaC, hjapC⟩ := ordEval_sound ho2 htaC
          obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound ho3
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 ht0C)
          rw [show 2 * t0 / 2 = t0 by ring] at hfC hlpC
          have hp0C := FixedIv.sq_contains hfC
          have hbC : bIv.Contains (15 / 32 : ℝ) := FixedIv.ofFrac_contains (num := 15) (den := 32) (by decide)
          have hkapC : kappaIv.Contains (2 * (A0 - 1) - 1 / 9) :=
            FixedIv.sub_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 (FixedIv.sub_contains a0Iv_contains FixedIv.one_contains))
              (by simpa only [Int.cast_one, Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 1) (den := 9) (by decide))
          have hw0s := FixedIv.scaleInt_contains 2
            (FixedIv.mul_contains hbC (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd0C)))
          simp only [Int.cast_ofNat, ← mul_assoc] at hw0s
          have hw0C : (FixedIv.add (FixedIv.divPosInt (FixedIv.sin d0Iv) 2)
              (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.sub FixedIv.one (FixedIv.cos d0Iv))))).Contains
              (Real.sin d0 / 2 + 2 * (15 / 32) * (1 - Real.cos d0)) :=
            FixedIv.add_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sin_contains hd0C))
              hw0s
          have hwp0s := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hbC (FixedIv.sin_contains hd0C))
          simp only [Int.cast_ofNat, ← mul_assoc] at hwp0s
          have hwp0C : (FixedIv.add (FixedIv.divPosInt (FixedIv.cos d0Iv) 2)
              (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.sin d0Iv)))).Contains
              (Real.cos d0 / 2 + 2 * (15 / 32) * Real.sin d0) :=
            FixedIv.add_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.cos_contains hd0C))
              hwp0s
          set bo := capDeriv (265 / 100)
          set ao := capFn (265 / 100) - bo * (265 / 100)
          set p0 := radialRho upperRadius t0 ^ 2
          set w0 := Real.sin d0 / 2 + 2 * (15 / 32 : ℝ) * (1 - Real.cos d0)
          set wp0 := Real.cos d0 / 2 + 2 * (15 / 32 : ℝ) * Real.sin d0
          set cdV := -taxedOrdDeriv bo toV + p0 * wp0
          set ctV := (-2) * taxedOrdDeriv bo toV + 2 * taxedOrdDeriv bo ta + 2 * (p0 * (radialLogDeriv upperRadius t0 * w0))
          set resV := ctV + 2 * cdV
          have hcdC := FixedIv.add_contains (FixedIv.neg_contains hjopC) (FixedIv.mul_contains hp0C hwp0C)
          have hct2p := FixedIv.scaleInt_contains 2 (FixedIv.mul_contains hp0C (FixedIv.mul_contains hlpC hw0C))
          simp only [Int.cast_ofNat] at hct2p
          have hctC := FixedIv.add_contains
            (FixedIv.add_contains
              (by simpa only [Int.cast_neg, Int.cast_ofNat] using FixedIv.scaleInt_contains (-2) hjopC)
              (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hjapC))
            hct2p
          have hresC := FixedIv.add_contains hctC
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hcdC)
          set jopIv := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq f1Iv)
            (FixedIv.add (FixedIv.mul lp1Iv (FixedIv.sub (FixedIv.sin toIv)
              (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sub FixedIv.one (FixedIv.cos toIv))))))
              (FixedIv.sub (FixedIv.cos toIv) (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sin toIv)))))) 2
          set japIv := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq f2Iv)
            (FixedIv.add (FixedIv.mul lp2Iv (FixedIv.sub (FixedIv.sin taIv)
              (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sub FixedIv.one (FixedIv.cos taIv))))))
              (FixedIv.sub (FixedIv.cos taIv) (FixedIv.scaleInt 4 (FixedIv.mul boIv (FixedIv.sin taIv)))))) 2
          set resIv := FixedIv.add
            (FixedIv.add (FixedIv.add (FixedIv.scaleInt (-2) jopIv) (FixedIv.scaleInt 2 japIv))
              (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq fIv) (FixedIv.mul lpIv
                (FixedIv.add (FixedIv.divPosInt (FixedIv.sin d0Iv) 2)
                  (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.sub FixedIv.one (FixedIv.cos d0Iv)))))))))
            (FixedIv.scaleInt 2 (FixedIv.add (FixedIv.neg jopIv) (FixedIv.mul (FixedIv.sq fIv)
              (FixedIv.add (FixedIv.divPosInt (FixedIv.cos d0Iv) 2)
                (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.sin d0Iv)))))))
          have habs_le : |resV| ≤ (resIv.absMax : ℝ) / (S : ℝ) := by
            have h1 : (resIv.lo : ℝ) / (S : ℝ) ≤ resV := by dsimp only [resV, ctV, cdV]; exact hresC.1
            have h2 : resV ≤ (resIv.hi : ℝ) / (S : ℝ) := by dsimp only [resV, ctV, cdV]; exact hresC.2
            have habs : max (-resIv.lo) resIv.hi ≤ resIv.absMax := by
              unfold FixedIv.absMax; omega
            rw [abs_le]; constructor
            · have hlo : -(resIv.absMax : ℝ) / (S : ℝ) ≤ (resIv.lo : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast (show -resIv.absMax ≤ resIv.lo by omega)) S_pos_real.le
              rw [neg_div] at hlo
              linarith only [h1, hlo]
            · have hhi : (resIv.hi : ℝ) / (S : ℝ) ≤ (resIv.absMax : ℝ) / (S : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast (show resIv.hi ≤ resIv.absMax by omega)) S_pos_real.le
              linarith only [h2, hhi]
          have hvalC := FixedIv.add_contains
            (FixedIv.sub_contains
              (FixedIv.add_contains
                (FixedIv.add_contains
                  (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 11 hjoC)
                  (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hjaC))
                (FixedIv.mul_contains hp0C hw0C))
              (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 8))
            hkapC
          have herrC := FixedIv.mul_contains alpha30Iv_contains (FixedIv.point_contains resIv.absMax)
          have hgapC := FixedIv.sub_contains (FixedIv.sub_contains hvalC herrC)
            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 37 a0Iv_contains)
          have h10C : (FixedIv.ofFrac 1 10).Contains (1 / 10 : ℝ) := by
            simpa only [Int.cast_one, Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 1) (den := 10) (by decide)
          have ha0_nn : 0 ≤ Real.arcsin upperRadius := (Real.arcsin_pos.mpr upperRadius_pos).le
          have hmul_le : Real.arcsin upperRadius * |resV| ≤ Real.arcsin upperRadius * ((resIv.absMax : ℝ) / (S : ℝ)) :=
            mul_le_mul_of_nonneg_left habs_le ha0_nn
          have hres_eq : resV = (-2 * taxedOrdDeriv bo toV + 2 * taxedOrdDeriv bo ta +
              2 * p0 * radialLogDeriv upperRadius t0 * w0) + 2 * (-taxedOrdDeriv bo toV + p0 * wp0) := by
            dsimp only [resV, ctV, cdV]; ring
          have hBudget' : 11 * (taxedOrdFn bo toV + A0 - ao) + 2 * (taxedOrdFn bo ta + A0 - ao) +
              p0 * w0 - 8 + (2 * (A0 - 1) - 1 / 9) - Real.arcsin upperRadius * |resV| ≤ 37 * A0 := by
            rw [hres_eq]; exact hBudget
          have hstrict := fixedIv_lt_of_hi_lt_lo h10C hgapC hchk.2
          linarith only [hBudget', hstrict, hmul_le]

/-- **Direct `gap2` (`B = 16, K = 12, d = 2`) `deg_D = 4` Exclusion Realization on `D`**:
1. **Branch 1 (`e_1 = 1, a = 0`, ALL `K, d`)**: unconditionally excludes EVERY `deg_D = 4` deep
   vertex directly on `D` via Stage A's `coupled_b16_e1_innerAreaDeficit_le` (`≤ 5/4 < 8 A_0 - 4 C_1`).
2. **Branch 3 (`e = 0, a = 0, K = 12, d = 2`)**: unpacks `Frontend.IntervalChecks.checkGap2Branch3_ok`
   directly into `DeepGraphClassification.gap2_b16_k12_d2_deg4_exclusion`, certifying the exact
   real margin `> 1 / 125` at `p = 83 / 125, charge = 337 / 500`. -/
theorem gap2_b16_e1_branch1_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB16 : D.B = 16)
    (hClean : CleanSingleEarLayout D) (he1 : singleEarCount D = 1)
    {v : Fin D.m} (hv : v ∈ DeepSites D) : siteDegree D v ≠ 4 :=
  deep_star_no_deg4_for_tight_ear_rows D hT hm30 hClean (Or.inl ⟨hB16, he1⟩) v hv

theorem gap2_b16_branch3_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) (_hm30 : D.m = 30) (_hB16 : D.B = 16)
    (hPhys : let p : ℝ := 83 / 125
      let zr : ℝ := 272 / 100
      let tau : ℝ := 395 / 1000
      let b : ℝ := 1 / (4 * Real.sqrt zr) + (2 - zr + 2 * p) / (4 * Real.sqrt (4 * zr - zr ^ 2))
      let a : ℝ := Real.sqrt zr / 2 + Real.sqrt (4 * zr - zr ^ 2) / 4 + p * Real.arcsin (Real.sqrt zr / 2) - b * zr
      let vt : ℝ := taxedOrdFn b tau + A0 - a
      let sl : ℝ := taxedOrdDeriv b tau
      let outerLo : ℝ := 16 * (vt - sl * tau) + 2 * Real.pi * sl
      let cosA : ℝ := (Real.sqrt (9 + 8 * p) - 1) / 4
      let sinA : ℝ := Real.sqrt (1 - cosA ^ 2)
      let jp : ℝ := sinA * (1 + cosA) - p * Real.arcsin sinA
      let charge : ℝ := 337 / 500
      outerLo + 2 * Real.pi * p + (6 * A0 - 2 * C1 - 2 * charge) ≤ 30 * A0 + 12 * jp) :
    False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkGap2Branch3_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkGap2Branch3 at hchk
  dsimp only at hchk
  set pIv := FixedIv.ofFrac 83 125
  set zrIv := FixedIv.ofFrac 272 100
  set tauIv := FixedIv.ofFrac 395 1000
  set radZ := FixedIv.sub (FixedIv.scaleInt 4 zrIv) (FixedIv.sq zrIv)
  cases hsz : fastSqrt zrIv with
  | none => rw [hsz] at hchk; simp only at hchk; cases hchk
  | some srtZ =>
    cases hsr : fastSqrt radZ with
    | none => rw [hsz, hsr] at hchk; simp only at hchk; cases hchk
    | some srtR =>
      rw [hsz, hsr] at hchk; dsimp only at hchk
      cases hb1 : FixedIv.div FixedIv.one (FixedIv.scaleInt 4 srtZ) with
      | none => rw [hb1] at hchk; simp only at hchk; cases hchk
      | some b1Iv =>
        cases hb2 : FixedIv.div (FixedIv.add (FixedIv.sub (FixedIv.ofInt 2) zrIv) (FixedIv.scaleInt 2 pIv))
            (FixedIv.scaleInt 4 srtR) with
        | none => rw [hb1, hb2] at hchk; simp only at hchk; cases hchk
        | some b2Iv =>
          cases hasz : FixedIv.asin (FixedIv.divPosInt srtZ 2) with
          | none => rw [hb1, hb2, hasz] at hchk; simp only at hchk; cases hchk
          | some asZ =>
            rw [hb1, hb2, hasz] at hchk; dsimp only at hchk
            set bIv := FixedIv.add b1Iv b2Iv
            set aIv := FixedIv.sub
              (FixedIv.add (FixedIv.add (FixedIv.divPosInt srtZ 2) (FixedIv.divPosInt srtR 4))
                (FixedIv.mul pIv asZ))
              (FixedIv.mul bIv zrIv)
            cases hown : ownerFnIv q30Iv tauIv with
            | none => rw [hown] at hchk; simp only at hchk; cases hchk
            | some q4 =>
              rcases q4 with ⟨fIv, lpIv, _, _⟩
              rw [hown] at hchk; dsimp only at hchk
              set wIv := FixedIv.sub (FixedIv.sin tauIv)
                (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one (FixedIv.cos tauIv))))
              set wpIv := FixedIv.sub (FixedIv.cos tauIv)
                (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sin tauIv)))
              set f2Iv := FixedIv.sq fIv
              set vtIv := FixedIv.sub (FixedIv.add (FixedIv.divPosInt (FixedIv.mul f2Iv wIv) 2) a0Iv) aIv
              set slIv := FixedIv.divPosInt (FixedIv.mul f2Iv (FixedIv.add (FixedIv.mul lpIv wIv) wpIv)) 2
              set interIv := FixedIv.sub vtIv (FixedIv.mul slIv tauIv)
              by_cases hsl : slIv.lo ≤ 0
              · rw [ite_eq_left hsl] at hchk; cases hchk
              rw [ite_eq_right hsl] at hchk
              cases hrt98 : fastSqrt (FixedIv.add (FixedIv.ofInt 9) (FixedIv.scaleInt 8 pIv)) with
              | none => rw [hrt98] at hchk; simp only at hchk; cases hchk
              | some rt98 =>
                rw [hrt98] at hchk; dsimp only at hchk
                set cosAIv := FixedIv.divPosInt (FixedIv.sub rt98 FixedIv.one) 4
                cases hsinA : fastSqrt (FixedIv.sub FixedIv.one (FixedIv.sq cosAIv)) with
                | none => rw [hsinA] at hchk; simp only at hchk; cases hchk
                | some sinAIv =>
                  rw [hsinA] at hchk; dsimp only at hchk
                  cases hasSin : FixedIv.asin sinAIv with
                  | none => rw [hasSin] at hchk; simp only at hchk; cases hchk
                  | some asSinA =>
                    rw [hasSin] at hchk; dsimp only at hchk
                    simp only [decide_eq_true_eq] at hchk
                    -- Interval containments for all real expressions:
                    set p : ℝ := 83 / 125; set zr : ℝ := 272 / 100; set tau : ℝ := 395 / 1000
                    have hpC : pIv.Contains p := FixedIv.ofFrac_contains (by decide)
                    have hzrC : zrIv.Contains zr := FixedIv.ofFrac_contains (by decide)
                    have htauC : tauIv.Contains tau := FixedIv.ofFrac_contains (by decide)
                    have hradC : radZ.Contains (4 * zr - zr ^ 2) :=
                      FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hzrC) (FixedIv.sq_contains hzrC)
                    have hszC := (fastSqrt_contains hsz hzrC).1
                    have hsrC := (fastSqrt_contains hsr hradC).1
                    have hb1C := (FixedIv.div_contains hb1 FixedIv.one_contains
                      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hszC)).1
                    have hb2C := (FixedIv.div_contains hb2
                      (FixedIv.add_contains
                        (FixedIv.sub_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2) hzrC)
                        (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 hpC))
                      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 hsrC)).1
                    have hbC : bIv.Contains (1 / (4 * Real.sqrt zr) + (2 - zr + 2 * p) / (4 * Real.sqrt (4 * zr - zr ^ 2))) :=
                      FixedIv.add_contains hb1C hb2C
                    have haszC := (FixedIv.asin_contains hasz
                      (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hszC)).1
                    set b := 1 / (4 * Real.sqrt zr) + (2 - zr + 2 * p) / (4 * Real.sqrt (4 * zr - zr ^ 2))
                    set a := Real.sqrt zr / 2 + Real.sqrt (4 * zr - zr ^ 2) / 4 + p * Real.arcsin (Real.sqrt zr / 2) - b * zr
                    have haC : aIv.Contains a :=
                      FixedIv.sub_contains
                        (FixedIv.add_contains
                          (FixedIv.add_contains
                            (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hszC)
                            (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hsrC))
                          (FixedIv.mul_contains hpC haszC))
                        (FixedIv.mul_contains hbC hzrC)
                    obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound hown htauC
                    have hw4 := FixedIv.scaleInt_contains 4
                      (FixedIv.mul_contains hbC (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains htauC)))
                    simp only [Int.cast_ofNat, ← mul_assoc] at hw4
                    have hwp4 := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC (FixedIv.sin_contains htauC))
                    simp only [Int.cast_ofNat, ← mul_assoc] at hwp4
                    have hwC : wIv.Contains (Real.sin tau - 4 * b * (1 - Real.cos tau)) :=
                      FixedIv.sub_contains (FixedIv.sin_contains htauC) hw4
                    have hwpC : wpIv.Contains (Real.cos tau - 4 * b * Real.sin tau) :=
                      FixedIv.sub_contains (FixedIv.cos_contains htauC) hwp4
                    have hf2C := FixedIv.sq_contains hfC
                    have hvtC : vtIv.Contains (taxedOrdFn b tau + A0 - a) := by
                      have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2C hwC)
                      have h2 := FixedIv.sub_contains (FixedIv.add_contains h1 a0Iv_contains) haC
                      unfold taxedOrdFn; convert h2 using 1; norm_num; ring
                    have hslC : slIv.Contains (taxedOrdDeriv b tau) := by
                      have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                        (FixedIv.mul_contains hf2C (FixedIv.add_contains (FixedIv.mul_contains hlpC hwC) hwpC))
                      unfold taxedOrdDeriv; convert h1 using 1; norm_num; ring
                    have hinterC := FixedIv.sub_contains hvtC (FixedIv.mul_contains hslC htauC)
                    have houterC := FixedIv.add_contains
                      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 16 hinterC)
                      (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains slIv.lo))
                    have hrt98C := (fastSqrt_contains hrt98
                      (FixedIv.add_contains (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 9)
                        (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 8 hpC))).1
                    set cosA := (Real.sqrt (9 + 8 * p) - 1) / 4
                    have hcosAC : cosAIv.Contains cosA := by
                      simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4)
                        (FixedIv.sub_contains hrt98C FixedIv.one_contains)
                    set sinA := Real.sqrt (1 - cosA ^ 2)
                    have hsinAC := (fastSqrt_contains hsinA
                      (FixedIv.sub_contains FixedIv.one_contains (FixedIv.sq_contains hcosAC))).1
                    have hasSinC := (FixedIv.asin_contains hasSin hsinAC).1
                    set jp := sinA * (1 + cosA) - p * Real.arcsin sinA
                    have hjpC : (FixedIv.sub (FixedIv.mul sinAIv (FixedIv.add FixedIv.one cosAIv))
                        (FixedIv.mul pIv asSinA)).Contains jp :=
                      FixedIv.sub_contains (FixedIv.mul_contains hsinAC (FixedIv.add_contains FixedIv.one_contains hcosAC))
                        (FixedIv.mul_contains hpC hasSinC)
                    have hch2 := FixedIv.scaleInt_contains 2 (FixedIv.ofFrac_contains (num := 337) (den := 500) (by decide))
                    simp only [Int.cast_ofNat] at hch2
                    have hlossC : (FixedIv.sub (FixedIv.sub (FixedIv.scaleInt 6 a0Iv)
                        (FixedIv.scaleInt 2 c1Iv)) (FixedIv.scaleInt 2 (FixedIv.ofFrac 337 500))).Contains
                        (6 * A0 - 2 * C1 - 2 * (337 / 500 : ℝ)) :=
                      FixedIv.sub_contains
                        (FixedIv.sub_contains
                          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 6 a0Iv_contains)
                          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 c1Iv_contains))
                        hch2
                    have hgapC := FixedIv.add_contains
                      (FixedIv.add_contains
                        (FixedIv.sub_contains
                          (FixedIv.sub_contains houterC
                            (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 30 a0Iv_contains))
                          (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 12 hjpC))
                        (FixedIv.mul_contains FixedIv.twoPi_contains hpC))
                      hlossC
                    have h125C : (FixedIv.ofFrac 1 125).Contains (1 / 125 : ℝ) := by
                      simpa only [Int.cast_one, Int.cast_ofNat] using
                        FixedIv.ofFrac_contains (num := 1) (den := 125) (by decide)
                    have hstrict := fixedIv_lt_of_hi_lt_lo h125C hgapC hchk
                    have hsl_mono : (slIv.lo : ℝ) / (S : ℝ) ≤ taxedOrdDeriv b tau := hslC.1
                    have h2pi_sl : 2 * Real.pi * ((slIv.lo : ℝ) / (S : ℝ)) ≤ 2 * Real.pi * taxedOrdDeriv b tau :=
                      mul_le_mul_of_nonneg_left hsl_mono (by positivity)
                    have hPhys' : 16 * (taxedOrdFn b tau + A0 - a - taxedOrdDeriv b tau * tau) +
                        2 * Real.pi * taxedOrdDeriv b tau + 2 * Real.pi * p + (6 * A0 - 2 * C1 - 2 * (337 / 500)) ≤
                        30 * A0 + 12 * jp := hPhys
                    exact DiskCovering.N30.Lower.Geometry.DeepGraphClassification.gap2_b16_k12_d2_deg4_exclusion hPhys' (by linarith only [hstrict, h2pi_sl])

end

/-! ### Section 8: Doubled Deep-Star Degree Caps, Planar `DDD` Face Bound,
`three_edge_cap` (`35` Rows), `b18E21A1D13`, and Complete Frontend Realizations -/

/-! #### Pure-Kernel Computable Checkers for Sections 8–9 -/

/-- Exact `B = 18, e_2 = 1, a = 1` leaf-span rows `(sp, dLeafN, minGapNum, minGapDen)`
covering all three feasible leaf spans `sp ∈ {2, 3, 4}` (`sp ≤ 4` is forced by
`unconditional_maxFanDegree_le_gReqByB`, while `sp ≥ 2` is forced by `deg ≥ 4` and
at most one interior neighbor). -/
def b18E2A1Rows : List (Nat × Int × Int × Int) :=
  [(2, 779015043, 1, 1),
   (3, 1137236302, 1, 1),
   (4, 1160502267, 5, 1)]

/-- Pure-kernel `FixedIv` verification of all three `B = 18, e_2 = 1, a = 1` leaf spans
(`sp ∈ {2, 3, 4}`), domain bounds (`14 α_0 < π`, `ellM' ≥ 12` at `sp = 3, 4`), and
positive area margins (`+1.22`, `+1.33`, `+5.24`). -/
def checkB18E2A1Bool : Bool :=
  let m2 := FixedIv.sq m30Iv
  let halfM2 := FixedIv.divPosInt m2 2
  let cutIv := FixedIv.ofFrac 71 125
  let twoAsin2M := FixedIv.scaleInt 2 asin2MIv
  let domAux := decide (14 * alpha30Iv.hi < piLo) &&
    decide (4 * alpha30Iv.hi < S) &&
    decide (20 * asin2MIv.hi < 12 * S) &&
    decide (537 * S < 1000 * (FixedIv.sin cutIv).lo)
  let rowsOk := b18E2A1Rows.all fun (sp, dN, gN, gD) =>
    let n : Nat := 18 - 3 - sp
    let fRem : Nat := 40 - 2 - (sp + 2)
    let dIv := FixedIv.ofFrac dN 1000000000
    let dlIv := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi beta30Iv) dIv) (n : Int)
    let evalCap := if sp == 2 then DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv dIv
      else DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv dIv
    let spDom := if sp == 2 then true
      else decide (cutIv.hi < dIv.lo) && decide (dIv.hi < twoAsin2M.lo)
    let dlDom := decide (0 < dlIv.lo) && decide (dlIv.hi < (FixedIv.scaleInt 2 alpha30Iv).lo)
    match ownerFnIv q30Iv dlIv, evalCap with
    | some (_, _, hv, hp), some (ev, ep) =>
      let cLo := min hp.lo ep.lo
      let derivOk := if sp == 2 then true else decide (12 * S < ep.lo)
      let earTerm := FixedIv.sub
        (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.sin beta30Iv)) 2)
        (FixedIv.mul (FixedIv.point cLo) beta30Iv)
      let lb := FixedIv.add
        (FixedIv.add
          (FixedIv.add (FixedIv.scaleInt (n : Int) (FixedIv.sub hv (FixedIv.mul hp dlIv)))
            (FixedIv.sub ev (FixedIv.mul ep dIv)))
          earTerm)
        (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))
      let gap := FixedIv.sub lb (FixedIv.scaleInt (fRem : Int) a0Iv)
      dlDom && spDom && derivOk && decide (halfM2.hi < cLo) &&
        decide ((FixedIv.ofFrac gN gD).hi < gap.lo)
    | _, _ => false
  domAux && rowsOk

private theorem checkB18E2A1_ok : checkB18E2A1Bool = true := by
  decide +kernel

/-- Pure-kernel check of the doubled deep-star degree caps and zero-`deg4` exclusions
on `m = 29, e = 0` (`B ∈ {16, 17, 18}`):
- `B = 16, e = 0`: `98/25 - 2 A_0 < 2 * starDeficit 8` (`deg ≤ 7`) and `< 8 A_0 - 4 C_1` (`deg ≠ 4`),
- `B = 17, e = 0`: `92/25 - 2 A_0 < 2 * starDeficit 8` (`deg ≤ 7`) and `< 8 A_0 - 4 C_1` (`deg ≠ 4`),
- `B = 18, e = 0`: `281/100 - 2 A_0 < 2 * starDeficit 7` (`deg ≤ 6`) and `< 8 A_0 - 4 C_1` (`deg ≠ 4`). -/
def checkM29DoubledCapsBool : Bool :=
  let d4Lo := (FixedIv.sub (FixedIv.scaleInt 8 a0Iv) (FixedIv.scaleInt 4 c1Iv)).lo
  let twoA0 := FixedIv.scaleInt 2 a0Iv
  let d16 := FixedIv.sub (FixedIv.ofFrac 98 25) twoA0
  let d17 := FixedIv.sub (FixedIv.ofFrac 92 25) twoA0
  let d18 := FixedIv.sub (FixedIv.ofFrac 281 100) twoA0
  decide (d16.hi < 2 * starDeficitLo 8) && decide (d16.hi < d4Lo) &&
  decide (d17.hi < 2 * starDeficitLo 8) && decide (d17.hi < d4Lo) &&
  decide (d18.hi < 2 * starDeficitLo 7) && decide (d18.hi < d4Lo)

private theorem checkM29DoubledCaps_ok : checkM29DoubledCapsBool = true := by
  decide +kernel

/-- Computable membership test in `CoveragePartition.multiDeepFamilyTable`:
returns `true` iff `(B, d, e1, e2, a, c2, c1)` falls inside one of the `73` families
expanding to the `175` cells of `CoveragePartition.multiDeepCellSpecs`. -/
def inMultiDeepFamilyTable (B d e1 e2 a c2 c1 : Nat) : Bool :=
  DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepFamilyTable.any fun (B', d', e1', e2', a', c2', c1Max) =>
    B' == B && d' == d && e1' == e1 && e2' == e2 && a' == a && c2' == c2 && decide (c1 ≤ c1Max)

/-- The unique multi-deep cell specification (`B = 17, d = 2, e_1 = 2, e_2 = 0, a = 0,
c_2 = 0, c_1 = 0`) dispatched directly to the frontend (`deep_star_deg_cap`) in
`ActivePartitionTable.actualMultiDeepPartitionSpecs`. -/
def specB17D2E2C10 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec :=
  ⟨17, 2, 2, 0, 0, 0, .zero, 5⟩

theorem specB17D2E2C10_mem_multiDeepCellSpecs :
    specB17D2E2C10 ∈ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs := by
  decide +kernel

noncomputable section

/-! #### Section 8A: Unscaled Face-Cap, Doubled Deep-Star Deficit (`2 * starDeficit k`),
All `8` `deepStarRowsU30` Degree Caps, and Spec `(17, 2, 2, 0, 0, 0, 0)` -/

/-- Exact unscaled single-edge face-area cap directly on any `D.Face`:
for any distinct `x, y ∈ g.val`, letting `u:= sqDist (D.center x) (D.center y) / D.rho²`,
we have `0 < u ≤ 4` and `VoronoiStarArea.area g ≤ capFn u * D.rho²`. -/
theorem face_area_le_capFn_mul_rho_sq (D : RadialStrictVoronoiCover 30 radius)
    (g : D.Face) {x y : Fin D.m} (hxy : x ≠ y) (hx : x ∈ g.val) (hy : y ∈ g.val) :
    let u := sqDist (D.center x) (D.center y) / D.rho ^ 2
    0 < u ∧ u ≤ 4 ∧ VoronoiStarArea.area g ≤ capFn u * D.rho ^ 2 := by
  have hr : 0 < D.rho := rho_pos D
  have hr2 : 0 < D.rho ^ 2 := sq_pos_of_pos hr
  obtain ⟨c, hc, hcx, hcy⟩ := face_exists_third_label g x y
  have harea : VoronoiStarArea.area g = |orient (D.center x) (D.center y) (D.center c)| / 2 := by
    let t := positiveTriangle g
    have ht := positiveTriangle_valid D.normalizedCover g
    have hAB : (t.a, t.b) ≠ (t.b, t.c) := fun h' => ht.1.1 (congrArg Prod.fst h')
    have hAC : (t.a, t.b) ≠ (t.c, t.a) := fun h' => ht.2.2.1 (congrArg Prod.fst h').symm
    have hBC : (t.b, t.c) ≠ (t.c, t.a) := fun h' => ht.2.1.1 (congrArg Prod.fst h')
    have ha_eq : VoronoiStarArea.area g = orient (D.center t.a) (D.center t.b) (D.center t.c) / 2 := by
      change (∑ e ∈ directedEdges t, cross (D.center e.1) (D.center e.2)) / 2 = _
      simp only [directedEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        hAB, hAC, hBC, or_self, not_false_eq_true, Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    have hpos := positiveTriangle_positive D.normalizedCover g
    have hv : t.vertices = {x, y, c} :=
      (positiveTriangle_vertices g).trans (face_vertices_of_three D.normalizedCover g hxy hcx.symm hcy.symm hx hy hc)
    have hmem (w : Fin D.m) (hw : w ∈ t.vertices) : w = x ∨ w = y ∨ w = c := by rw [hv] at hw; simpa using hw
    have hta := hmem t.a (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have htb := hmem t.b (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have htc := hmem t.c (by simp [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hne1 : t.a ≠ t.b := ht.1.1; have hne2 : t.b ≠ t.c := ht.2.1.1; have hne3 : t.c ≠ t.a := ht.2.2.1
    have hpos' : 0 < orient (D.center t.a) (D.center t.b) (D.center t.c) := hpos
    have hperm (a' b' c' : Point) (hp : 0 < orient a' b' c')
        (he : orient a' b' c' = orient (D.center x) (D.center y) (D.center c) ∨
          orient a' b' c' = -orient (D.center x) (D.center y) (D.center c)) :
        orient a' b' c' = |orient (D.center x) (D.center y) (D.center c)| := by
      rcases he with h' | h'
      · rw [h', abs_of_pos (h' ▸ hp)]
      · rw [h', abs_of_neg (by linarith)]
    rw [ha_eq]; congr 1
    rcases hta with hta | hta | hta <;> rcases htb with htb | htb | htb <;> rcases htc with htc | htc | htc
    all_goals simp only [hta, htb, htc] at hne1 hne2 hne3 hpos' ⊢
    all_goals try exact (hne1 rfl).elim
    all_goals try exact (hne2 rfl).elim
    all_goals try exact (hne3 rfl).elim
    all_goals exact hperm _ _ _ hpos' (by dsimp [orient, cross, vsub]; first | (left; ring1) | (right; ring1))
  let a := D.center x
  let b := D.center y
  let w := D.center c
  let o := D.witness g
  let mid : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let uv : Point := vsub b a
  let uperp : Point := (-uv.2, uv.1)
  have ha : sqDist o a = sqDist o b := D.witness_equal_distance g hx hy
  have hcw : sqDist o w = sqDist o a := D.witness_equal_distance g hc hx
  have hrod : sqDist o a ≤ D.rho ^ 2 := D.witness_rods g hx
  have hsq_u : sqNorm uv = sqDist a b := by dsimp [uv, sqNorm, vsub, sqDist]; ring
  have hsq_up : sqNorm uperp = sqDist a b := by dsimp [uperp, uv, sqNorm, vsub, sqDist]; ring
  have hlen_up : length uperp = length uv := by unfold length; rw [hsq_up, hsq_u]
  have hpyth : sqNorm (vsub o mid) + sqDist a b / 4 = sqDist o a := by
    have hid : 2 * (sqNorm (vsub o mid) + sqDist a b / 4) = sqDist o a + sqDist o b := by
      dsimp [mid, sqNorm, vsub, sqDist]; ring
    rw [ha] at hid; linarith
  have hsd_pos : 0 < sqDist a b := by
    have hne : a ≠ b := D.distinct.ne hxy
    have hnn1 : 0 ≤ (a.1 - b.1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (a.2 - b.2) ^ 2 := sq_nonneg _
    by_contra hle
    have h0 : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (add_nonneg hnn1 hnn2)
    have h1 : a.1 = b.1 := by nlinarith
    have h2 : a.2 = b.2 := by nlinarith
    exact hne (Prod.ext h1 h2)
  have hsd_le4 : sqDist a b ≤ 4 * D.rho ^ 2 := by nlinarith [sqNorm_nonneg (vsub o mid), hpyth, hrod]
  have hom_le : length (vsub o mid) ≤ Real.sqrt (D.rho ^ 2 - sqDist a b / 4) := by
    unfold length; exact Real.sqrt_le_sqrt (by linarith [hpyth, hrod])
  have hco_le : length (vsub w o) ≤ D.rho := by
    have hsq : length (vsub w o) ^ 2 = sqDist o w := by rw [length_sq]; dsimp [sqNorm, vsub, sqDist]; ring
    nlinarith [length_nonneg (vsub w o), hsq, hcw, hrod]
  have horient_eq : orient a b w = dot uperp (vsub w o) + dot uperp (vsub o mid) := by
    dsimp [orient, cross, uperp, uv, mid, dot, vsub]; ring
  have habs1 : |dot uperp (vsub w o)| ≤ length uv * D.rho := by
    have h1 := dot_le_length_mul uperp (vsub w o)
    have h2 := dot_le_length_mul uperp (vsub o w)
    have hneg : dot uperp (vsub o w) = -dot uperp (vsub w o) := by dsimp [dot, vsub]; ring
    rw [hlen_up] at h1 h2; rw [hneg, length_vsub_swap o w] at h2
    have h3 : length uv * length (vsub w o) ≤ length uv * D.rho :=
      mul_le_mul_of_nonneg_left hco_le (length_nonneg uv)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have habs2 : |dot uperp (vsub o mid)| ≤ length uv * Real.sqrt (D.rho ^ 2 - sqDist a b / 4) := by
    have h1 := dot_le_length_mul uperp (vsub o mid)
    have h2 := dot_le_length_mul uperp (vsub mid o)
    have hneg : dot uperp (vsub mid o) = -dot uperp (vsub o mid) := by dsimp [dot, vsub]; ring
    rw [hlen_up] at h1 h2; rw [hneg, length_vsub_swap mid o] at h2
    have h3 : length uv * length (vsub o mid) ≤ length uv * Real.sqrt (D.rho ^ 2 - sqDist a b / 4) :=
      mul_le_mul_of_nonneg_left hom_le (length_nonneg uv)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have horient_le : |orient a b w| ≤ length uv * D.rho + length uv * Real.sqrt (D.rho ^ 2 - sqDist a b / 4) := by
    rw [horient_eq]; exact (abs_add_le _ _).trans (add_le_add habs1 habs2)
  set u := sqDist a b / D.rho ^ 2
  have hu0 : 0 < u := div_pos hsd_pos hr2
  have hu4 : u ≤ 4 := (div_le_iff₀ hr2).mpr hsd_le4
  have hsd_eq : sqDist a b = u * D.rho ^ 2 := by dsimp only [u]; field_simp [hr2.ne']
  have hlen_eq : length uv = D.rho * Real.sqrt u := by
    unfold length; rw [hsq_u, hsd_eq, mul_comm u (D.rho ^ 2), Real.sqrt_mul (sq_nonneg D.rho), Real.sqrt_sq hr.le]
  have hrt_eq : Real.sqrt (D.rho ^ 2 - sqDist a b / 4) = D.rho * Real.sqrt (4 - u) / 2 := by
    have harg : D.rho ^ 2 - sqDist a b / 4 = (D.rho / 2) ^ 2 * (4 - u) := by rw [hsd_eq]; ring
    rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  have hmul_rt : Real.sqrt u * Real.sqrt (4 - u) = Real.sqrt (4 * u - u ^ 2) := by
    rw [← Real.sqrt_mul hu0.le]; congr 1; ring
  refine ⟨hu0, hu4, ?_⟩
  rw [harea]
  unfold capFn capAngleFn
  rw [hlen_eq, hrt_eq] at horient_le
  have halg : (D.rho * Real.sqrt u * D.rho + D.rho * Real.sqrt u * (D.rho * Real.sqrt (4 - u) / 2)) / 2 =
      (Real.sqrt u / 2 + Real.sqrt (4 * u - u ^ 2) / 4) * D.rho ^ 2 := by
    rw [← hmul_rt]; ring
  simp only [zero_mul, add_zero]
  linarith only [horient_le, halg]

/-- Exact trigonometric identity `capFn (4 sin² t) = VoronoiStarArea.height t` for `t ∈ [0, π/3]`. -/
theorem capFn_four_sin_sq_eq_height {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ Real.pi / 3) :
    capFn (4 * Real.sin t ^ 2) = VoronoiStarArea.height t := by
  have hsin_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (ht3.trans (by linarith [Real.pi_pos]))
  have hcos_nn : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht3.trans (by linarith [Real.pi_pos])⟩
  have hrt1 : Real.sqrt (4 * Real.sin t ^ 2) = 2 * Real.sin t := by
    rw [show 4 * Real.sin t ^ 2 = (2 * Real.sin t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hrt2 : Real.sqrt (4 * (4 * Real.sin t ^ 2) - (4 * Real.sin t ^ 2) ^ 2) =
      4 * Real.sin t * Real.cos t := by
    have hid : 4 * (4 * Real.sin t ^ 2) - (4 * Real.sin t ^ 2) ^ 2 = (4 * Real.sin t * Real.cos t) ^ 2 := by
      linear_combination -(16 * Real.sin t ^ 2) * (Real.sin_sq_add_cos_sq t)
    rw [hid, Real.sqrt_sq (by nlinarith)]
  unfold capFn capAngleFn VoronoiStarArea.height
  rw [hrt1, hrt2]; ring

/-- **Unconditional Doubled Deep-Star Deficit Theorem Directly on `D`**:
for ANY deep site `z ∈ DeepSites D` of degree `siteDegree D z ≥ k ≥ 6`, the `m`
incident faces `F i` around `z` AND the `m` pairwise-distinct opposite faces `G i`
across the `m` link edges of `z` are `2m` pairwise-distinct faces ALL lying in
`innerFaces D`, contributing a combined deficit of at least `2 * starDeficit k * D.rho²`. -/
theorem two_mul_deep_star_deficit_le_innerAreaDeficit (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ DeepSites D) {k : ℕ} (hk6 : 6 ≤ k) (hdeg : k ≤ siteDegree D z) :
    2 * starDeficit k * D.rho ^ 2 ≤ innerAreaDeficit D := by
  have hz_int : z ∈ D.interiorSites := deep_mem_interior D hz
  have hz_nb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz_int
  let m := siteDegree D z
  have hm6 : 6 ≤ m := hk6.trans hdeg
  obtain ⟨v, F, hcyc⟩ := VoronoiFullStar.exists_cycle D.normalizedCover hz_nb (k := m) rfl
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hij]
    exact F.injective hF
  have hF_verts (i : Fin m) : (F i).val.val = {z, (v i).val, (v (finRotate m i)).val} := by
    rw [(hcyc i).2, (VoronoiPositiveStar.step D.normalizedCover hz_nb (v i)).complete_faces, (hcyc i).1]
  have hvi_ne_next (i : Fin m) : (v i).val ≠ (v (finRotate m i)).val := by
    intro h
    have hi : i = finRotate m i := hv_inj (Subtype.ext h)
    have hval := congrArg Fin.val hi
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hval
    have hilt := i.isLt
    by_cases hlast : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : i.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hvi_int (i : Fin m) : (v i).val ∈ D.interiorSites :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.deep_neighbor_mem_interior D hz (v i).property
  -- Build the opposite face `G i` across each link edge `{(v i).val, (v (finRotate m i)).val}`:
  have hexG (i : Fin m) : ∃ g : D.Face, g ≠ (F i).val ∧
      (v i).val ∈ g.val ∧ (v (finRotate m i)).val ∈ g.val :=
    DiskCovering.N30.Lower.Geometry.GraphTopology.interior_edge_second_face_of_mem D (hvi_int i) (F i).val
      (by rw [hF_verts i]; simp) (by rw [hF_verts i]; simp) (hvi_ne_next i)
  choose G hG_ne hG_v1 hG_v2 using hexG
  have hz_not_G (i : Fin m) : z ∉ (G i).val := by
    intro hzg
    have hsub : (F i).val.val ⊆ (G i).val := by
      rw [hF_verts i]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hzg
      · exact hG_v1 i
      · exact hG_v2 i
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [(F i).val.card, (G i).card])
    exact hG_ne i (Subtype.ext heq.symm)
  have hG_inner (i : Fin m) : G i ∈ innerFaces D := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpair_sub : ({(v i).val, (v (finRotate m i)).val} : Finset (Fin D.m)) ⊆ (G i).val \ BoundarySites D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply Finset.mem_sdiff.mpr
      rcases hx with rfl | rfl
      · exact ⟨hG_v1 i, fun hb => ((mem_interiorSites_iff D _).mp (hvi_int i)) hb⟩
      · exact ⟨hG_v2 i, fun hb => ((mem_interiorSites_iff D _).mp (hvi_int (finRotate m i))) hb⟩
    have hcard_sd : 2 ≤ ((G i).val \ BoundarySites D).card := by
      calc 2 = ({(v i).val, (v (finRotate m i)).val} : Finset (Fin D.m)).card := (Finset.card_pair (hvi_ne_next i)).symm
        _ ≤ _ := Finset.card_le_card hpair_sub
    have hsplit := Finset.card_sdiff_add_card_inter (G i).val (BoundarySites D)
    have hg3 : (G i).val.card = 3 := (G i).card
    omega
  have hF_inner (i : Fin m) : (F i).val ∈ innerFaces D :=
    mem_innerFaces_of_deep D hz (F i).val (F i).property
  -- Helper: `finRotate m` shift arithmetic on `Fin m` (`m ≥ 6`).
  have hrot_ne2 (i : Fin m) : finRotate m (finRotate m i) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_add_mod] at hv
    have hilt := i.isLt
    by_cases hlt : i.val + 2 < m
    · rw [show i.val + 1 + 1 = i.val + 2 by omega, Nat.mod_eq_of_lt hlt] at hv; omega
    · have hm2 : (i.val + 1 + 1) % m = i.val + 2 - m := by
        have hq : i.val + 1 + 1 = (i.val + 2 - m) + m := by omega
        calc (i.val + 1 + 1) % m = ((i.val + 2 - m) + m) % m := congrArg (· % m) hq
          _ = (i.val + 2 - m) % m := Nat.add_mod_right _ m
          _ = i.val + 2 - m := Nat.mod_eq_of_lt (by omega)
      rw [hm2] at hv; omega
  have hrot_ne3 (i : Fin m) : finRotate m (finRotate m (finRotate m i)) ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at hv
    have hilt := i.isLt
    by_cases hlt : i.val + 3 < m
    · have hm3 : (i.val + 1 + (1 + 1)) % m = i.val + 3 := by
        have hq : i.val + 1 + (1 + 1) = i.val + 3 := by omega
        rw [hq, Nat.mod_eq_of_lt hlt]
      rw [hm3] at hv; omega
    · have hm3 : (i.val + 1 + (1 + 1)) % m = i.val + 3 - m := by
        have hq : i.val + 1 + (1 + 1) = (i.val + 3 - m) + m := by omega
        calc (i.val + 1 + (1 + 1)) % m = ((i.val + 3 - m) + m) % m := congrArg (· % m) hq
          _ = (i.val + 3 - m) % m := Nat.add_mod_right _ m
          _ = i.val + 3 - m := Nat.mod_eq_of_lt (by omega)
      rw [hm3] at hv; omega
  -- `G: Fin m → D.Face` is injective (using `three_cycle_is_face` + `m ≥ 6`).
  have hG_inj : Function.Injective G := by
    have hstep_contra (i : Fin m) (heq : G i = G (finRotate m i)) : False := by
      have h1 : (v i).val ∈ (G i).val := hG_v1 i
      have h2 : (v (finRotate m (finRotate m i))).val ∈ (G i).val := heq ▸ hG_v2 (finRotate m i)
      have hne_ad : (v i).val ≠ (v (finRotate m (finRotate m i))).val := fun h =>
        hrot_ne2 i (hv_inj (Subtype.ext h)).symm
      have hadj_ad : VoronoiAdjacent D.center (v i).val (v (finRotate m (finRotate m i))).val :=
        DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (G i) hne_ad h1 h2
      obtain ⟨f', hf'_val⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D
        (v i).property hadj_ad (v (finRotate m (finRotate m i))).property.symm
      let l : Fin m := F.symm ⟨f', by rw [hf'_val]; simp⟩
      have hFl : (F l).val = f' := congrArg Subtype.val (F.apply_symm_apply ⟨f', by rw [hf'_val]; simp⟩)
      have hpair : ({(v l).val, (v (finRotate m l)).val} : Finset (Fin D.m)) =
          {(v i).val, (v (finRotate m (finRotate m i))).val} := by
        have htri : ({z, (v l).val, (v (finRotate m l)).val} : Finset (Fin D.m)) =
            {z, (v i).val, (v (finRotate m (finRotate m i))).val} := by
          rw [← hF_verts l, hFl, hf'_val]
        have hmem_l := congrArg (fun S => Finset.erase S z) htri
        have hz_n1 : z ∉ ({(v l).val, (v (finRotate m l)).val} : Finset (Fin D.m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(v l).property.1, (v (finRotate m l)).property.1⟩
        have hz_n2 : z ∉ ({(v i).val, (v (finRotate m (finRotate m i))).val} : Finset (Fin D.m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(v i).property.1, (v (finRotate m (finRotate m i))).property.1⟩
        rw [Finset.erase_insert hz_n1, Finset.erase_insert hz_n2] at hmem_l
        exact hmem_l
      have hvl_mem : (v l).val ∈ ({(v i).val, (v (finRotate m (finRotate m i))).val} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      have hvl1_mem : (v (finRotate m l)).val ∈ ({(v i).val, (v (finRotate m (finRotate m i))).val} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvl_mem hvl1_mem
      rcases hvl_mem with h1 | h1
      · have hli : l = i := hv_inj (Subtype.ext h1)
        rw [hli] at hvl1_mem
        rcases hvl1_mem with h2 | h2
        · exact hvi_ne_next i h2.symm
        · have hrot := hv_inj (Subtype.ext h2)
          have := (finRotate m).injective hrot
          exact hvi_ne_next i (congrArg Subtype.val (congrArg v this))
      · have hl2 : l = finRotate m (finRotate m i) := hv_inj (Subtype.ext h1)
        rw [hl2] at hvl1_mem
        rcases hvl1_mem with h2 | h2
        · exact hrot_ne3 i (hv_inj (Subtype.ext h2))
        · exact hvi_ne_next (finRotate m (finRotate m i)) h2.symm
    intro i j hij
    by_contra hne
    have ha_ne_c : (v i).val ≠ (v j).val := fun h => hne (hv_inj (Subtype.ext h))
    have hb_ne_d : (v (finRotate m i)).val ≠ (v (finRotate m j)).val := fun h =>
      hne ((finRotate m).injective (hv_inj (Subtype.ext h)))
    have ha_in : (v i).val ∈ (G i).val := hG_v1 i
    have hb_in : (v (finRotate m i)).val ∈ (G i).val := hG_v2 i
    have hc_in : (v j).val ∈ (G i).val := hij ▸ hG_v1 j
    have hd_in : (v (finRotate m j)).val ∈ (G i).val := hij ▸ hG_v2 j
    by_cases hbc : (v (finRotate m i)).val = (v j).val
    · have hj : j = finRotate m i := (hv_inj (Subtype.ext hbc)).symm
      exact hstep_contra i (hj ▸ hij)
    · by_cases had : (v i).val = (v (finRotate m j)).val
      · have hi : i = finRotate m j := hv_inj (Subtype.ext had)
        exact hstep_contra j (hi ▸ hij.symm)
      · have hsub4 : ({(v i).val, (v (finRotate m i)).val, (v j).val, (v (finRotate m j)).val} : Finset (Fin D.m)) ⊆ (G i).val := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({(v i).val, (v (finRotate m i)).val, (v j).val, (v (finRotate m j)).val} : Finset (Fin D.m)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (hvi_ne_next j)]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc, hb_ne_d⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hvi_ne_next i, ha_ne_c, had⟩
        have hle := Finset.card_le_card hsub4
        rw [hcard4, (G i).card] at hle; omega
  -- Supporting affine line at `a = 2π / k ≤ π/3`:
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let a : ℝ := 2 * Real.pi / (k : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha3 : a ≤ Real.pi / 3 := by
    dsimp [a]; rw [div_le_div_iff₀ hk0 (by norm_num : (0 : ℝ) < 3)]
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    nlinarith [Real.pi_pos]
  let p : ℝ := VoronoiStarArea.slope a
  let b : ℝ := VoronoiStarArea.height a - p * a
  have hp_nn : 0 ≤ p := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.slope_nonneg_of_mem_Icc_pi_div_three ⟨ha0, ha3⟩
  have hsup_pi3 : A0 ≤ b + p * (Real.pi / 3) := by
    have hsup := VoronoiStarArea.supporting (a := a) (x := Real.pi / 3) ⟨ha0, ha3⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hh3 : VoronoiStarArea.height (Real.pi / 3) = A0 := by
      unfold VoronoiStarArea.height A0 VoronoiStarArea.A
      rw [Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
    rw [hh3] at hsup; dsimp only [b, p]; linarith only [hsup]
  -- Bound EACH opposite face `G i` by `(b + p * faceAngle (F i)) * D.rho²`:
  have hG_bound (i : Fin m) :
      VoronoiStarArea.area (G i) ≤ (b + p * VoronoiStarBudget.faceAngle (F i)) * D.rho ^ 2 := by
    set t := VoronoiStarBudget.faceAngle (F i)
    have htIcc : t ∈ Set.Icc (0 : ℝ) Real.pi := angle_mem_Icc _ _
    by_cases ht3 : t ≤ Real.pi / 3
    · have hcap := face_area_le_capFn_mul_rho_sq D (G i) (hvi_ne_next i) (hG_v1 i) (hG_v2 i)
      -- Show `sqDist (v i) (v (finRotate m i)) = (oppositeLength (F i))² ≤ 4 D.rho² sin² t`:
      have hpair_eq : ({(v i).val, (v (finRotate m i)).val} : Finset (Fin D.m)) =
          {VoronoiStarBudget.other (F i) 0, VoronoiStarBudget.other (F i) 1} := by
        have h1 : ({z, (v i).val, (v (finRotate m i)).val} : Finset (Fin D.m)) =
            {z, VoronoiStarBudget.other (F i) 0, VoronoiStarBudget.other (F i) 1} :=
          (hF_verts i).symm.trans (VoronoiStarBudget.face_eq (F i))
        have hz1 : z ∉ ({(v i).val, (v (finRotate m i)).val} : Finset (Fin D.m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(v i).property.1, (v (finRotate m i)).property.1⟩
        have hz2 : z ∉ ({VoronoiStarBudget.other (F i) 0, VoronoiStarBudget.other (F i) 1} : Finset (Fin D.m)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(VoronoiStarBudget.other_ne (F i) 0).symm, (VoronoiStarBudget.other_ne (F i) 1).symm⟩
        have he := congrArg (fun S => Finset.erase S z) h1
        rw [Finset.erase_insert hz1, Finset.erase_insert hz2] at he
        exact he
      have hsq_opp : sqDist (D.center (v i).val) (D.center (v (finRotate m i)).val) =
          (VoronoiStarBudget.oppositeLength (F i)) ^ 2 := by
        have hlen_sq : (VoronoiStarBudget.oppositeLength (F i)) ^ 2 =
            sqDist (D.center (VoronoiStarBudget.other (F i) 0)) (D.center (VoronoiStarBudget.other (F i) 1)) := by
          unfold VoronoiStarBudget.oppositeLength; rw [length_sq]; dsimp [sqNorm, vsub, sqDist]
        rw [hlen_sq]
        have hm0 : (v i).val ∈ ({VoronoiStarBudget.other (F i) 0, VoronoiStarBudget.other (F i) 1} : Finset (Fin D.m)) := by
          rw [← hpair_eq]; simp
        have hm1 : (v (finRotate m i)).val ∈ ({VoronoiStarBudget.other (F i) 0, VoronoiStarBudget.other (F i) 1} : Finset (Fin D.m)) := by
          rw [← hpair_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
        rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
        · exact (hvi_ne_next i (h0.trans h1.symm)).elim
        · rw [h0, h1]
        · rw [h0, h1, sqDist_swap]
        · exact (hvi_ne_next i (h0.trans h1.symm)).elim
      have hrad := VoronoiStarBudget.radius_bound D.normalizedCover (F i)
      have hsin_eq := VoronoiStarBudget.opposite_sine D.normalizedCover (F i)
      have hu_le_sin : sqDist (D.center (v i).val) (D.center (v (finRotate m i)).val) / D.rho ^ 2 ≤
          4 * Real.sin t ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos (rho_pos D)), hsq_opp, hsin_eq]
        have hrr : VoronoiStarBudget.faceRadius (F i) ^ 2 ≤ D.rho ^ 2 := by
          simpa only [_root_.sq] using mul_self_le_mul_self hrad.1 hrad.2
        have : (2 * VoronoiStarBudget.faceRadius (F i) * Real.sin t) ^ 2 =
            4 * VoronoiStarBudget.faceRadius (F i) ^ 2 * Real.sin t ^ 2 := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_right hrr (sq_nonneg (Real.sin t))]
      have hsin_le3 : 4 * Real.sin t ^ 2 ≤ 3 := by
        have hsm : Real.sin t ≤ Real.sin (Real.pi / 3) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, htIcc.1])
            (by linarith [Real.pi_pos]) ht3
        rw [Real.sin_pi_div_three] at hsm
        have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi htIcc.1 htIcc.2
        have hsq : Real.sin t ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
          simpa only [_root_.sq] using mul_self_le_mul_self hsn hsm
        rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
      have hcap_mono : capFn (sqDist (D.center (v i).val) (D.center (v (finRotate m i)).val) / D.rho ^ 2) ≤
          capFn (4 * Real.sin t ^ 2) :=
        capFn_monotoneOn_Icc_zero_three ⟨hcap.1.le, hu_le_sin.trans hsin_le3⟩
          ⟨by positivity, hsin_le3⟩ hu_le_sin
      rw [capFn_four_sin_sq_eq_height htIcc.1 ht3] at hcap_mono
      have hsup := VoronoiStarArea.supporting (a := a) (x := t) ⟨ha0, ha3⟩ htIcc
      have hlin : VoronoiStarArea.height t ≤ b + p * t := by dsimp only [b, p]; linarith only [hsup]
      exact hcap.2.2.trans (mul_le_mul_of_nonneg_right (hcap_mono.trans hlin) (sq_nonneg D.rho))
    · have ht_gt : Real.pi / 3 < t := not_le.mp ht3
      have hA0 := face_area_le_A0 D.normalizedCover (G i)
      have hlin : A0 ≤ b + p * t := hsup_pi3.trans (by nlinarith [hp_nn, ht_gt])
      exact hA0.trans (mul_le_mul_of_nonneg_right hlin (sq_nonneg D.rho))
  -- Sum over `F` (`starDeficit k * D.rho²`) and over `G` (`starDeficit k * D.rho²`):
  have hsum_F : starDeficit k * D.rho ^ 2 ≤
      ∑ i : Fin m, (A0 * D.rho ^ 2 - VoronoiStarArea.area (F i).val) := by
    rw [F.sum_comp (fun f : IncidentFace D.center z => A0 * D.rho ^ 2 - VoronoiStarArea.area f.val)]
    exact DiskCovering.N30.Lower.Geometry.DeepGraphClassification.interior_star_deficit_lower D hz_int hk6 hdeg
  have hsum_G : starDeficit k * D.rho ^ 2 ≤
      ∑ i : Fin m, (A0 * D.rho ^ 2 - VoronoiStarArea.area (G i)) := by
    have hang_sum : (∑ i : Fin m, VoronoiStarBudget.faceAngle (F i)) = 2 * Real.pi := by
      rw [F.sum_comp (fun f : IncidentFace D.center z => VoronoiStarBudget.faceAngle f)]
      exact VoronoiPositiveStar.angle_sum_eq_two_pi D.normalizedCover hz_nb
    have hG_sum_le : (∑ i : Fin m, VoronoiStarArea.area (G i)) ≤
        ((m : ℝ) * b + p * (2 * Real.pi)) * D.rho ^ 2 := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hG_bound i)
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hang_sum] at h1
      exact h1
    have hcoeff : starDeficit k ≤ (m : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
      have hAb : 0 ≤ A0 - b := by
        have hhA := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.height_le_A0 a ⟨ha0, ha3.trans (by linarith [Real.pi_pos])⟩
        dsimp only [b]; nlinarith [hp_nn, ha0]
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdeg
      have hturn : (k : ℝ) * a = 2 * Real.pi := by dsimp [a]; field_simp [hk0.ne']
      unfold starDeficit
      have hEq : (k : ℝ) * (A0 - VoronoiStarArea.height a) = (k : ℝ) * (A0 - b) - p * (2 * Real.pi) := by
        rw [← hturn]; dsimp only [b]; ring
      rw [show 2 * Real.pi / (k : ℝ) = a from rfl, hEq]
      nlinarith [mul_le_mul_of_nonneg_right hkm hAb]
    have hsub_sum : (∑ i : Fin m, (A0 * D.rho ^ 2 - VoronoiStarArea.area (G i))) =
        (m : ℝ) * (A0 * D.rho ^ 2) - ∑ i : Fin m, VoronoiStarArea.area (G i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsub_sum]
    have hm1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho)
    linarith only [hm1, hG_sum_le]
  -- Combine `Finset.univ.image (fun i => (F i).val)` and `Finset.univ.image G` inside `innerFaces D`:
  let SF : Finset D.Face := Finset.univ.image (fun i : Fin m => (F i).val)
  let SG : Finset D.Face := Finset.univ.image G
  have hdisj_FG : Disjoint SF SG := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf2
    exact hz_not_G j (hj.symm ▸ (F i).property)
  have hsub_in : SF ∪ SG ⊆ innerFaces D := Finset.union_subset
    (fun f hf => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact hF_inner i)
    (fun f hf => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact hG_inner i)
  have hSF_sum : (∑ f ∈ SF, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) =
      ∑ i : Fin m, (A0 * D.rho ^ 2 - VoronoiStarArea.area (F i).val) :=
    Finset.sum_image (fun i _ j _ h => F.injective (Subtype.ext h))
  have hSG_sum : (∑ f ∈ SG, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) =
      ∑ i : Fin m, (A0 * D.rho ^ 2 - VoronoiStarArea.area (G i)) :=
    Finset.sum_image (fun i _ j _ h => hG_inj h)
  have hle_in : (∑ f ∈ SF ∪ SG, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)) ≤ innerAreaDeficit D :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun f _ _ => face_deficit_nonneg D.normalizedCover f
  rw [Finset.sum_union hdisj_FG, hSF_sum, hSG_sum] at hle_in
  linarith only [hsum_F, hsum_G, hle_in]

/-- **Generic `deep_star_deg_cap` Exclusion Theorem Directly on `D`**:
whenever `innerAreaDeficit D ≤ ((duN: ℝ) / duD) * D.rho²` for any certified row
`(B, e, duN, duD, exDeg) ∈ Frontend.IntervalChecks.deepStarRowsU30` (`6 ≤ exDeg`),
every deep site `z ∈ DeepSites D` satisfies `siteDegree D z < exDeg`. -/
theorem deep_star_deg_cap_of_innerAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    {B e : Nat} {duN duD : Int} {exDeg : Nat}
    (hRow : (B, e, duN, duD, exDeg) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.deepStarRowsU30)
    (hduD : 0 < duD) (hk6 : 6 ≤ exDeg)
    (hdef : innerAreaDeficit D ≤ ((duN : ℝ) / (duD : ℝ)) * D.rho ^ 2) :
    ∀ z ∈ DeepSites D, siteDegree D z < exDeg := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkDeepStarBudgetU30_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkDeepStarBudgetU30 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hrowOk := hchk.2 (B, e, duN, duD, exDeg) hRow
  simp only [decide_eq_true_eq] at hrowOk
  have hduC := FixedIv.ofFrac_contains (num := duN) (den := duD) hduD.ne'
  have hsdLo := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.starDeficitLo_sound (k := exDeg) (by omega)
  have hlt : ((FixedIv.ofFrac duN duD).hi : ℝ) / (S : ℝ) <
      ((2 * starDeficitLo exDeg : Int) : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hrowOk.1) S_pos_real
  push_cast at hlt
  rw [mul_div_assoc] at hlt
  have hstrict : (duN : ℝ) / (duD : ℝ) < 2 * starDeficit exDeg := by
    linarith only [hduC.2, hlt, hsdLo]
  intro z hz
  by_contra hge
  push Not at hge
  have hlb := two_mul_deep_star_deficit_le_innerAreaDeficit D hz hk6 hge
  have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
  nlinarith only [hdef, hlb, hstrict, hρ2]

/-- **All `8` `deepStarRowsU30` Sharp Deep-Star Degree Caps Directly on `D`**:
connects all `8` certified rows of `Frontend.IntervalChecks.deepStarRowsU30` directly
to `unconditional_b15_totalAreaDeficit_le`, `unconditional_e0_innerAreaDeficit_le`,
`coupled_b16_e1_innerAreaDeficit_le`, `coupled_b17_e1_innerAreaDeficit_le`, and
`innerAreaDeficit_le_of_singleTangentRow`. -/
theorem deep_star_deg_cap_all8_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    (D.B = 15 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 16 → oooBoundaryEdges D = ∅ → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) ∧
    (D.B = 16 → CleanSingleEarLayout D → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
    (D.B = 17 → oooBoundaryEdges D = ∅ → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) ∧
    (D.B = 17 → CleanSingleEarLayout D → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 17 → CleanSingleEarLayout D → singleEarCount D = 2 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
    (D.B = 18 → oooBoundaryEdges D = ∅ → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 18 → CleanSingleEarLayout D → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hB15 z hz
    have htot := unconditional_b15_totalAreaDeficit_le D hT hm30 hB15
    have hin : innerAreaDeficit D ≤ totalAreaDeficit D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun f _ _ => face_deficit_nonneg D.normalizedCover f
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 15) (e := 0) (duN := 61) (duD := 25)
      (exDeg := 9) (by decide) (by decide) (by decide) (hin.trans htot) z hz
    omega
  · intro hB16 hemp z hz
    have hdef := (unconditional_e0_innerAreaDeficit_le D hT hemp).1 hm30 hB16
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 16) (e := 0) (duN := 98) (duD := 25)
      (exDeg := 10) (by decide) (by decide) (by decide) hdef z hz
    omega
  · intro hB16 hClean he1 z hz
    have hdef := coupled_b16_e1_innerAreaDeficit_le D hT hm30 hB16 hClean he1
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 16) (e := 1) (duN := 5) (duD := 4)
      (exDeg := 8) (by decide) (by decide) (by decide) hdef z hz
    omega
  · intro hB17 hemp z hz
    have hdef := (unconditional_e0_innerAreaDeficit_le D hT hemp).2.1 hm30 hB17
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 17) (e := 0) (duN := 92) (duD := 25)
      (exDeg := 10) (by decide) (by decide) (by decide) hdef z hz
    omega
  · intro hB17 hClean he1 z hz
    have hdef := coupled_b17_e1_innerAreaDeficit_le D hT hm30 hB17 hClean he1
    have hdef' : innerAreaDeficit D ≤ ((277 : ℝ) / (100 : ℝ)) * D.rho ^ 2 :=
      hdef.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg D.rho))
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 17) (e := 1) (duN := 277) (duD := 100)
      (exDeg := 9) (by decide) (by decide) (by decide) hdef' z hz
    omega
  · intro hB17 hClean he2 z hz
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 17) (e := 2) (zrN := 260) (zrD := 100) (zcN := 385) (zcD := 100)
      (d0N := 402) (d0D := 1000) (d1N := 557) (d1D := 1000) (duN := 73) (duD := 50)
      (by decide) hB17 he2
    simp only [show D.m ≠ 29 by omega, ↓reduceIte, sub_zero] at hdef
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 17) (e := 2) (duN := 73) (duD := 50)
      (exDeg := 8) (by decide) (by decide) (by decide) hdef z hz
    omega
  · intro hB18 hemp z hz
    have hdef := (unconditional_e0_innerAreaDeficit_le D hT hemp).2.2.1 hm30 hB18
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 18) (e := 0) (duN := 281) (duD := 100)
      (exDeg := 9) (by decide) (by decide) (by decide) hdef z hz
    omega
  · intro hB18 hClean he1 z hz
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT hClean
      (B := 18) (e := 1) (zrN := 214) (zrD := 100) (zcN := 365) (zcD := 100)
      (d0N := 358) (d0D := 1000) (d1N := 494) (d1D := 1000) (duN := 47) (duD := 20)
      (by decide) hB18 he1
    simp only [show D.m ≠ 29 by omega, ↓reduceIte, sub_zero] at hdef
    have hlt := deep_star_deg_cap_of_innerAreaDeficit_le D (B := 18) (e := 1) (duN := 47) (duD := 20)
      (exDeg := 9) (by decide) (by decide) (by decide) hdef z hz
    omega

/-- **Spec `(17, 2, 2, 0, 0, 0, 0)` Adjacent-Pair Exclusion via `deep_star_deg_cap`**:
at `(B = 17, d = 2, e_1 = 2, K = 11)` under `CleanSingleEarLayout D`, every deep site
has `siteDegree D z ≤ 7`; hence whenever `pureShellSites D = ∅` (so every shell site is
adjacent to one of the two deep sites `z₁, z₂`) and either `VoronoiAdjacent D.center z₁ z₂`
(which shares `≥ 2` common shell neighbors, giving `11 ≤ 6 + 6 - 2 = 10`) OR
`|(neighbors z₁ ∩ neighbors z₂) ∩ ShellSites D| ≥ 4` (giving `11 ≤ 7 + 7 - 4 = 10`),
we get `False`. -/
theorem b17_d2_e2_c10_c20_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB17 : D.B = 17)
    (hd2 : deepCount D = 2) (hClean : CleanSingleEarLayout D) (he2 : singleEarCount D = 2)
    (hpure : pureShellSites D = ∅)
    (hOverlap : ∀ z₁ z₂ : Fin D.m, z₁ ∈ DeepSites D → z₂ ∈ DeepSites D → z₁ ≠ z₂ →
      VoronoiAdjacent D.center z₁ z₂ ∨
      4 ≤ (neighbors D.center z₁ ∩ neighbors D.center z₂ ∩ ShellSites D).card) : False := by
  have hcons := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.residual_graph_conservation D hT
  have hK11 : shellCount D = 11 := by omega
  have hd2' : (DeepSites D).card = 2 := hd2
  obtain ⟨z₁, z₂, hz12_ne, hdeep_eq⟩ := Finset.card_eq_two.mp hd2'
  have hz1 : z₁ ∈ DeepSites D := by rw [hdeep_eq]; simp
  have hz2 : z₂ ∈ DeepSites D := by rw [hdeep_eq]; simp
  have hdeg1 : siteDegree D z₁ ≤ 7 := (deep_star_deg_cap_all8_on_cover D hT hm30).2.2.2.2.2.1 hB17 hClean he2 z₁ hz1
  have hdeg2 : siteDegree D z₂ ≤ 7 := (deep_star_deg_cap_all8_on_cover D hT hm30).2.2.2.2.2.1 hB17 hClean he2 z₂ hz2
  let N1 := neighbors D.center z₁ ∩ ShellSites D
  let N2 := neighbors D.center z₂ ∩ ShellSites D
  have hcov : ShellSites D ⊆ N1 ∪ N2 := by
    intro s hs
    have hnotp : s ∉ pureShellSites D := by rw [hpure]; simp
    simp only [pureShellSites, Finset.mem_filter, not_and, not_forall, not_not] at hnotp
    obtain ⟨v, hv, hsv⟩ := hnotp hs
    rw [hdeep_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hsv.symm, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hsv.symm, hs⟩)
  have hunion_card : 11 ≤ N1.card + N2.card - (N1 ∩ N2).card := by
    have hle := Finset.card_le_card hcov
    have hu := Finset.card_union_add_card_inter N1 N2
    change shellCount D ≤ _ at hle
    omega
  have hinter_eq : N1 ∩ N2 = neighbors D.center z₁ ∩ neighbors D.center z₂ ∩ ShellSites D := by
    ext x; simp only [N1, N2, Finset.mem_inter]; tauto
  rcases hOverlap z₁ z₂ hz1 hz2 hz12_ne with hadj | h4
  · -- Adjacent `z₁, z₂`: `z₂ ∈ neighbors z₁ \ ShellSites`, `z₁ ∈ neighbors z₂ \ ShellSites`,
    -- and the interior edge `{z₁, z₂}` lies in 2 faces whose third vertices are distinct shell sites in `N1 ∩ N2`.
    have hz2_nsh : z₂ ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_shell_deep D).symm hz2
    have hz1_nsh : z₁ ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_shell_deep D).symm hz1
    have hN1_le6 : N1.card ≤ 6 := by
      have hsub : insert z₂ N1 ⊆ neighbors D.center z₁ :=
        Finset.insert_subset (mem_neighbors.mpr hadj) Finset.inter_subset_left
      have hnot : z₂ ∉ N1 := fun h => hz2_nsh (Finset.mem_inter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      change _ ≤ siteDegree D z₁ at hc; omega
    have hN2_le6 : N2.card ≤ 6 := by
      have hsub : insert z₁ N2 ⊆ neighbors D.center z₂ :=
        Finset.insert_subset (mem_neighbors.mpr hadj.symm) Finset.inter_subset_left
      have hnot : z₁ ∉ N2 := fun h => hz1_nsh (Finset.mem_inter.mp h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      change _ ≤ siteDegree D z₂ at hc; omega
    have hz1_nb : z₁ ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z₁).mp (deep_mem_interior D hz1)
    have hpair_card : (Finset.univ.filter (fun f : D.Face => z₁ ∈ f.val ∧ z₂ ∈ f.val)).card = 2 :=
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
        D.normalizedCover hz1_nb hadj
    obtain ⟨f1, f2, hf12_ne, hf12_eq⟩ := Finset.card_eq_two.mp hpair_card
    have hf1_m : z₁ ∈ f1.val ∧ z₂ ∈ f1.val := (Finset.mem_filter.mp (by rw [hf12_eq]; simp : f1 ∈ _)).2
    have hf2_m : z₁ ∈ f2.val ∧ z₂ ∈ f2.val := (Finset.mem_filter.mp (by rw [hf12_eq]; simp : f2 ∈ _)).2
    obtain ⟨u1, hu1_f, hu1z1, hu1z2⟩ := face_exists_third_label f1 z₁ z₂
    obtain ⟨u2, hu2_f, hu2z1, hu2z2⟩ := face_exists_third_label f2 z₁ z₂
    have hu12_ne : u1 ≠ u2 := by
      intro h
      have hv1 := face_vertices_of_three D.normalizedCover f1 hz12_ne hu1z1.symm hu1z2.symm hf1_m.1 hf1_m.2 hu1_f
      have hv2 := face_vertices_of_three D.normalizedCover f2 hz12_ne hu2z1.symm hu2z2.symm hf2_m.1 hf2_m.2 hu2_f
      exact hf12_ne (Subtype.ext (hv1.trans (h ▸ hv2.symm)))
    have hu_in_inter (u : Fin D.m) (f : D.Face) (h1 : z₁ ∈ f.val) (h2 : z₂ ∈ f.val)
        (hu : u ∈ f.val) (huz1 : u ≠ z₁) (huz2 : u ≠ z₂) : u ∈ N1 ∩ N2 := by
      have ha1 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f huz1.symm h1 hu
      have ha2 := DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f huz2.symm h2 hu
      have hush : u ∈ ShellSites D := by
        rcases site_trichotomy D u with hb | hs | hd
        · exact ((mem_DeepSites_iff D z₁).mp hz1).2 u hb ha1 |>.elim
        · exact hs
        · rw [hdeep_eq] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> contradiction
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨mem_neighbors.mpr ha1, hush⟩,
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr ha2, hush⟩⟩
    have h2_le : 2 ≤ (N1 ∩ N2).card := by
      calc 2 = ({u1, u2} : Finset (Fin D.m)).card := (Finset.card_pair hu12_ne).symm
        _ ≤ (N1 ∩ N2).card := Finset.card_le_card (Finset.insert_subset
            (hu_in_inter u1 f1 hf1_m.1 hf1_m.2 hu1_f hu1z1 hu1z2)
            (Finset.singleton_subset_iff.mpr (hu_in_inter u2 f2 hf2_m.1 hf2_m.2 hu2_f hu2z1 hu2z2)))
    omega
  · have hN1_le7 : N1.card ≤ 7 := (Finset.card_le_card Finset.inter_subset_left).trans hdeg1
    have hN2_le7 : N2.card ≤ 7 := (Finset.card_le_card Finset.inter_subset_left).trans hdeg2
    rw [← hinter_eq] at h4
    omega

/-! #### Section 8B: Unconditional Planar `dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D)` -/

/-- **Unconditional Planar `DDD` Face Cap Directly on `D`** (no extra hypotheses!):
for EVERY prepared strict competitor `D: RadialStrictVoronoiCover 30 radius` satisfying
`ResidualTarget D`, the number of `DDD` interior deep faces satisfies
`dddFaceCount D ≤ fMaxPlanarNonOuterplanar (deepCount D)` (i.e. `0` for `d ≤ 2`, `≤ 1`
for `d = 3`, `≤ 2` for `d = 4`, and `≤ 2d - 6` for `d ≥ 5`), proved directly via
`ZMod 2` cycle-space rank on the connected complement `V_other = BoundarySites D ∪ ShellSites D`,
`VoronoiCycleFilling.actual_euler_card`, `VoronoiCycleFilling.faceBoundary_linearIndependent`,
and `GraphTopology.three_cycle_is_face`. -/
private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option maxHeartbeats 400000 in
theorem dddFaceCount_le_fMaxPlanarNonOuterplanar (D : RadialStrictVoronoiCover 30 radius) :
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D ≤
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar (deepCount D) := by
  by_cases hd2 : deepCount D ≤ 2
  · rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_eq_zero_of_deepCount_le_two D hd2]; exact Nat.zero_le _
  by_cases hd3 : deepCount D = 3
  · have h1 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount_le_one_of_deepCount_eq_three D hd3
    simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar, hd3]
    exact h1
  have hd4 : 4 ≤ deepCount D := by omega
  have hfMax_ge : 2 * deepCount D - 6 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar (deepCount D) := by
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar
    split_ifs with hle4
    · omega
    · exact le_max_right _ _
  by_cases hf1 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D ≤ 1
  · omega
  have hf2 : 2 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D := by omega
  -- Helper: every Voronoi edge with at least one endpoint in `DeepSites D` touches exactly 2 faces of `D`.
  have hedge_card2 (e : VoronoiCycleFilling.Edge D.center)
      (hdeep : e.src ∈ DeepSites D ∨ e.dst ∈ DeepSites D) :
      (Finset.univ.filter (fun f : D.Face => VoronoiCycleFilling.touch f e)).card = 2 := by
    have hfilt_eq : Finset.univ.filter (fun f : D.Face => VoronoiCycleFilling.touch f e) =
        Finset.univ.filter (fun f : D.Face => e.src ∈ f.val ∧ e.dst ∈ f.val) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, VoronoiCycleFilling.touch_iff]
    rw [hfilt_eq]
    rcases hdeep with hs | ht
    · exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
        D.normalizedCover ((mem_interiorSites_iff D e.src).mp (deep_mem_interior D hs)) e.adjacent
    · have hswap : Finset.univ.filter (fun f : D.Face => e.src ∈ f.val ∧ e.dst ∈ f.val) =
          Finset.univ.filter (fun f : D.Face => e.dst ∈ f.val ∧ e.src ∈ f.val) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
      rw [hswap]
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card
        D.normalizedCover ((mem_interiorSites_iff D e.dst).mp (deep_mem_interior D ht)) e.adjacent.symm
  -- Partition vertices into `S = DeepSites D` (`d`) and `Vother = univ \ S` (`BoundarySites ∪ ShellSites`).
  let S := DeepSites D
  let Vother : Finset (Fin D.m) := Finset.univ \ S
  let F_D : Finset D.Face := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces D
  let F_out : Finset D.Face := Finset.univ.filter (fun f : D.Face => f.val ⊆ Vother)
  let F_deep : Finset D.Face := Finset.univ \ F_out
  let F_mix : Finset D.Face := F_deep \ F_D
  let E_D : Finset (VoronoiCycleFilling.Edge D.center) :=
    Finset.univ.filter (fun e => e.src ∈ S ∧ e.dst ∈ S)
  let E_out : Finset (VoronoiCycleFilling.Edge D.center) :=
    Finset.univ.filter (fun e => e.src ∈ Vother ∧ e.dst ∈ Vother)
  let E_cross : Finset (VoronoiCycleFilling.Edge D.center) :=
    Finset.univ.filter (fun e => (e.src ∈ S ∧ e.dst ∈ Vother) ∨ (e.src ∈ Vother ∧ e.dst ∈ S))
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hB_pos : 0 < D.boundary.count := by change 0 < D.B; omega
  let v0 : Fin D.m := D.boundary.owner ⟨0, hB_pos⟩
  have hv0_mem : v0 ∈ Vother := by
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_univ _, Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _)⟩
  let _ : Nonempty ↥Vother := ⟨⟨v0, hv0_mem⟩⟩
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  -- Step 1: `G[Vother, E_out]` is `LabelConnected`, so `finrank (ker incidence_out) + |Vother| = |E_out| + 1`.
  let srcOut : ↥E_out → ↥Vother := fun e => ⟨e.val.src, (Finset.mem_filter.mp e.property).2.1⟩
  let dstOut : ↥E_out → ↥Vother := fun e => ⟨e.val.dst, (Finset.mem_filter.mp e.property).2.2⟩
  have hneOut : ∀ e : ↥E_out, srcOut e ≠ dstOut e := by
    intro e h
    have hval : (srcOut e).val = (dstOut e).val := congrArg Subtype.val h
    exact e.val.src_ne_dst hval
  have hconnOut : DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.LabelConnected srcOut dstOut := by
    intro x hx
    have hstep {a b : Fin D.m} (ha : a ∈ Vother) (hb : b ∈ Vother) (hab : VoronoiAdjacent D.center a b) :
        x ⟨a, ha⟩ = x ⟨b, hb⟩ := by
      let e : VoronoiCycleFilling.Edge D.center := VoronoiCycleFilling.edgeOfAdjacent hab
      have hae : a ∈ e.val := by simp [e, VoronoiCycleFilling.edgeOfAdjacent]
      have hbe : b ∈ e.val := by simp [e, VoronoiCycleFilling.edgeOfAdjacent]
      have he_out : e ∈ E_out := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · have hmem : e.src ∈ ({a, b} : Finset (Fin D.m)) := e.labels_mem 0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> rwa [h]
        · have hmem : e.dst ∈ ({a, b} : Finset (Fin D.m)) := e.labels_mem 1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> rwa [h]
      have hxe := hx ⟨e, he_out⟩
      rcases (e.mem_iff a).mp hae with ha1 | ha1 <;> rcases (e.mem_iff b).mp hbe with hb1 | hb1
      · exact (hab.1 (ha1.trans hb1.symm)).elim
      · simpa [srcOut, dstOut, ha1, hb1] using hxe
      · simpa [srcOut, dstOut, ha1, hb1] using hxe.symm
      · exact (hab.1 (ha1.trans hb1.symm)).elim
    have howner_mem (k : Fin D.B) : D.boundary.owner k ∈ Vother :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary k)⟩
    have hbnd_eq (k : Fin D.B) : x ⟨D.boundary.owner k, howner_mem k⟩ = x ⟨v0, hv0_mem⟩ := by
      have hB7' : 7 ≤ D.boundary.count := hB7
      have hiter : ∀ t : ℕ, (ht : t < D.boundary.count) →
          x ⟨D.boundary.owner ⟨t, ht⟩, howner_mem ⟨t, ht⟩⟩ = x ⟨v0, hv0_mem⟩ := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ m ih =>
          intro hlt
          have hmlt : m < D.boundary.count := by omega
          have hprev : D.boundary.next ⟨m, hmlt⟩ = ⟨m + 1, hlt⟩ := by
            apply Fin.ext; change (m + 1) % D.boundary.count = m + 1; exact Nat.mod_eq_of_lt hlt
          have hadj : VoronoiAdjacent D.center (D.boundary.owner ⟨m, hmlt⟩)
              (D.boundary.owner (D.boundary.next ⟨m, hmlt⟩)) :=
            DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D (boundaryEdgeFace D ⟨m, hmlt⟩)
              (D.boundary.neighbor_labels_ne (by omega) _)
              (boundaryEdgeFace_mem_left D _) (boundaryEdgeFace_mem_right D _)
          rw [hprev] at hadj
          exact (hstep (howner_mem ⟨m, hmlt⟩) (howner_mem ⟨m + 1, hlt⟩) hadj).symm.trans (ih hmlt)
      exact hiter k.val k.isLt
    have hall_eq (u : ↥Vother) : x u = x ⟨v0, hv0_mem⟩ := by
      have hu_nd : u.val ∉ DeepSites D := (Finset.mem_sdiff.mp u.property).2
      rcases site_trichotomy D u.val with hb | hs | hd
      · obtain ⟨k, hk⟩ := (D.boundary.owner_range u.val).mp hb
        have : u = ⟨D.boundary.owner k, howner_mem k⟩ := Subtype.ext hk.symm
        rw [this]; exact hbnd_eq k
      · obtain ⟨b, hb_mem, hab⟩ := (mem_ShellSites_iff D u.val).mp hs |>.2
        obtain ⟨k, hk⟩ := (D.boundary.owner_range b).mp hb_mem
        rw [← hk] at hab
        exact (hstep u.property (howner_mem k) hab).trans (hbnd_eq k)
      · exact (hu_nd hd).elim
    intro u v
    exact (hall_eq u).trans (hall_eq v).symm
  -- Step 2: `{faceBoundary g | g ∈ F_out} ∪ {∑ f ∈ F_deep, faceBoundary f}` is linearly independent in `ker incidence_out`,
  -- yielding `F_out.card + Vother.card ≤ E_out.card`.
  have hF_deep_ne : F_deep.Nonempty := by
    have hFD_pos : 0 < F_D.card := by change 0 < DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D; omega
    obtain ⟨f0, hf0⟩ := Finset.card_pos.mp hFD_pos
    refine ⟨f0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hfo
    have hsub1 : f0.val ⊆ S := (Finset.mem_filter.mp hf0).2
    have hsub2 : f0.val ⊆ Vother := (Finset.mem_filter.mp hfo).2
    have hx : f0.labels 0 ∈ f0.val := f0.labels_mem 0
    exact (Finset.mem_sdiff.mp (hsub2 hx)).2 (hsub1 hx)
  have hhole_zero_outside (e : VoronoiCycleFilling.Edge D.center) (he : e ∉ E_out) :
      (∑ f ∈ F_deep, VoronoiCycleFilling.faceBoundary f) e = 0 := by
    have hdeep_end : e.src ∈ S ∨ e.dst ∈ S := by
      by_contra hnone
      push Not at hnone
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone.1⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone.2⟩⟩)
    have hcard2 := hedge_card2 e hdeep_end
    have htouch_sub : Finset.univ.filter (fun f : D.Face => VoronoiCycleFilling.touch f e) ⊆ F_deep := by
      intro f hf
      have ht : e.src ∈ f.val ∧ e.dst ∈ f.val :=
        (VoronoiCycleFilling.touch_iff f e).mp (Finset.mem_filter.mp hf).2
      apply Finset.mem_sdiff.mpr; refine ⟨Finset.mem_univ _, fun hfo => ?_⟩
      have hsub := (Finset.mem_filter.mp hfo).2
      rcases hdeep_end with h1 | h2
      · exact (Finset.mem_sdiff.mp (hsub ht.1)).2 h1
      · exact (Finset.mem_sdiff.mp (hsub ht.2)).2 h2
    rw [Finset.sum_apply]
    simp only [VoronoiCycleFilling.faceBoundary]
    rw [← Finset.sum_filter,
      show F_deep.filter (fun f => VoronoiCycleFilling.touch f e) =
        Finset.univ.filter (fun f => VoronoiCycleFilling.touch f e) by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨htouch_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩,
      Finset.sum_const, hcard2]
    decide
  have hFout_zero_outside (g : D.Face) (hg : g ∈ F_out) (e : VoronoiCycleFilling.Edge D.center) (he : e ∉ E_out) :
      VoronoiCycleFilling.faceBoundary g e = 0 := by
    have hsub : g.val ⊆ Vother := (Finset.mem_filter.mp hg).2
    have hnt : ¬ VoronoiCycleFilling.touch g e := fun ht => by
      have h2 := (VoronoiCycleFilling.touch_iff g e).mp ht
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub h2.1, hsub h2.2⟩)
    simp [VoronoiCycleFilling.faceBoundary, hnt]
  let fam : Option ↥F_out → (↥E_out → ZMod 2) := fun x e =>
    match x with
    | none => (∑ f ∈ F_deep, VoronoiCycleFilling.faceBoundary f) e.val
    | some g => VoronoiCycleFilling.faceBoundary g.val e.val
  have hfam_closed (x : Option ↥F_out) :
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence srcOut dstOut).mulVecLin (fam x) = 0 := by
    funext v
    have hfull_closed (c : VoronoiCycleFilling.Edge D.center → ZMod 2)
        (hc0 : ∀ e, e ∉ E_out → c e = 0)
        (hfull : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
          VoronoiCycleFilling.Edge.dst).mulVecLin c = 0) :
        ((DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence srcOut dstOut).mulVecLin (fun e => c e.val)) v = 0 := by
      have hv0 := congrFun hfull v.val
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hv0 ⊢
      rw [← hv0]
      have hterm (e : ↥E_out) :
          DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence srcOut dstOut v e * c e.val =
          DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
            VoronoiCycleFilling.Edge.dst v.val e.val * c e.val := by
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence, srcOut, dstOut, Subtype.ext_iff]
      calc
        ∑ e : ↥E_out, DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence srcOut dstOut v e * c e.val
            = ∑ e : ↥E_out, DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
                VoronoiCycleFilling.Edge.dst v.val e.val * c e.val :=
              Finset.sum_congr rfl fun e _ => hterm e
        _ = ∑ e ∈ E_out, DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
              VoronoiCycleFilling.Edge.dst v.val e * c e :=
              Finset.sum_coe_sort E_out (fun e =>
                DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
                  VoronoiCycleFilling.Edge.dst v.val e * c e)
        _ = ∑ e : VoronoiCycleFilling.Edge D.center,
              DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
                VoronoiCycleFilling.Edge.dst v.val e * c e := by
              refine Finset.sum_subset (Finset.subset_univ E_out) ?_
              intro e _ he; rw [hc0 e he, mul_zero]
    cases x with
    | none =>
      apply hfull_closed _ hhole_zero_outside
      rw [map_sum]
      exact Finset.sum_eq_zero fun f _ => VoronoiCycleFilling.faceBoundary_closed D.normalizedCover f
    | some g =>
      exact hfull_closed _ (hFout_zero_outside g.val g.property)
        (VoronoiCycleFilling.faceBoundary_closed D.normalizedCover g.val)
  have hfam_indep : LinearIndependent (ZMod 2) fam := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    let fullCoeff : D.Face → ZMod 2 := fun f =>
      if h : f ∈ F_out then coeff (some ⟨f, h⟩) else coeff none
    have hfull_sum : (∑ f : D.Face, fullCoeff f • VoronoiCycleFilling.faceBoundary f) = 0 := by
      funext e
      by_cases he : e ∈ E_out
      · have h1 := congrFun hsum ⟨e, he⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_option] at h1 ⊢
        rw [← h1]
        have hpart : (Finset.univ : Finset D.Face) = F_out ∪ F_deep := by
          ext f; simp only [F_deep, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em _
        rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
        have hA : (∑ f ∈ F_out, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) =
            ∑ g : ↥F_out, coeff (some g) * fam (some g) ⟨e, he⟩ := by
          rw [← Finset.sum_coe_sort F_out]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [fullCoeff, g.property, ↓reduceDIte, fam]
        have hB : (∑ f ∈ F_deep, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) =
            coeff none * fam none ⟨e, he⟩ := by
          have h2 : (∑ f ∈ F_deep, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) =
              ∑ f ∈ F_deep, coeff none * VoronoiCycleFilling.faceBoundary f e := by
            refine Finset.sum_congr rfl fun f hf => ?_
            have hnf : f ∉ F_out := (Finset.mem_sdiff.mp hf).2
            simp only [fullCoeff, hnf, ↓reduceDIte]
          rw [h2, ← Finset.mul_sum]; dsimp only [fam]; rw [Finset.sum_apply]
        rw [hA, hB, add_comm]
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hpart : (Finset.univ : Finset D.Face) = F_out ∪ F_deep := by
          ext f; simp only [F_deep, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em _
        rw [hpart, Finset.sum_union disjoint_sdiff_self_right]
        have hA : (∑ f ∈ F_out, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) = 0 :=
          Finset.sum_eq_zero fun f hf => by rw [hFout_zero_outside f hf e he, mul_zero]
        have hB : (∑ f ∈ F_deep, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) = 0 := by
          have h2 : (∑ f ∈ F_deep, fullCoeff f * VoronoiCycleFilling.faceBoundary f e) =
              coeff none * (∑ f ∈ F_deep, VoronoiCycleFilling.faceBoundary f) e := by
            rw [Finset.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f hf => ?_
            have hnf : f ∉ F_out := (Finset.mem_sdiff.mp hf).2
            simp only [fullCoeff, hnf, ↓reduceDIte]
          rw [h2, hhole_zero_outside e he, mul_zero]
        rw [hA, hB, add_zero]
    have hzero := (Fintype.linearIndependent_iff.mp
      (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)) fullCoeff hfull_sum
    intro x
    cases x with
    | none =>
      obtain ⟨f0, hf0⟩ := hF_deep_ne
      have hnf : f0 ∉ F_out := (Finset.mem_sdiff.mp hf0).2
      have h := hzero f0; simp only [fullCoeff, hnf, ↓reduceDIte] at h; exact h
    | some g =>
      have h := hzero g.val; simp only [fullCoeff, g.property, ↓reduceDIte] at h; exact h
  have hFout_le : F_out.card + Vother.card ≤ E_out.card := by
    have hker := DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence_cycle_finrank srcOut dstOut hneOut hconnOut
    have hle_sub : Submodule.span (ZMod 2) (Set.range fam) ≤
        LinearMap.ker (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence srcOut dstOut).mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hfam_closed x)
    have hdim_le := Submodule.finrank_mono hle_sub
    rw [finrank_span_eq_card hfam_indep, Fintype.card_option] at hdim_le
    simp only [Fintype.card_coe] at hdim_le hker
    omega
  -- Step 3: Double-count `(f, e) ∈ F_mix × E_cross` with `touch f e` ⇒ `F_mix.card = E_cross.card`.
  have hFmix_eq_Ecross : F_mix.card = E_cross.card := by
    have hleft : (∑ f ∈ F_mix, (E_cross.filter (fun e => VoronoiCycleFilling.touch f e)).card) = 2 * F_mix.card := by
      calc _ = ∑ _f ∈ F_mix, 2 := by
            refine Finset.sum_congr rfl fun f hf => ?_
            have hnf_out : ¬ f.val ⊆ Vother := by
              intro hsub; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hf).1).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
            have hnf_D : ¬ f.val ⊆ S := by
              intro hsub; exact (Finset.mem_sdiff.mp hf).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
            have hinj := VoronoiCycleFilling.faceEdge_injective D.normalizedCover f
            have hfe_img : E_cross.filter (fun e => VoronoiCycleFilling.touch f e) =
                (Finset.univ.filter (fun i : Fin 3 => VoronoiCycleFilling.faceEdge D.normalizedCover f i ∈ E_cross)).image
                  (VoronoiCycleFilling.faceEdge D.normalizedCover f) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨he, ht⟩
                obtain ⟨i, hi⟩ := (VoronoiCycleFilling.touch_iff_faceEdge D.normalizedCover f e).mp ht
                exact ⟨i, hi ▸ he, hi⟩
              · rintro ⟨i, hi, rfl⟩
                exact ⟨hi, VoronoiCycleFilling.faceEdge_touch D.normalizedCover f i⟩
            rw [hfe_img, Finset.card_image_of_injective _ hinj]
            -- Evaluate membership of `f.labels 0, 1, 2` in `S`: not all 3 in `S` and not all 3 outside `S` ⇒ exactly 2 crossing edges.
            have hcross_iff (a b : Fin D.m) (hab : VoronoiAdjacent D.center a b) :
                VoronoiCycleFilling.edgeOfAdjacent hab ∈ E_cross ↔ ((a ∈ S) ≠ (b ∈ S)) := by
              let e := VoronoiCycleFilling.edgeOfAdjacent hab
              have hae : a ∈ e.val := by simp [e, VoronoiCycleFilling.edgeOfAdjacent]
              have hbe : b ∈ e.val := by simp [e, VoronoiCycleFilling.edgeOfAdjacent]
              simp only [E_cross, Vother, Finset.mem_filter, Finset.mem_univ, Finset.mem_sdiff, true_and]
              rcases (e.mem_iff a).mp hae with h1 | h1 <;> rcases (e.mem_iff b).mp hbe with h2 | h2
              · exact (hab.1 (h1.trans h2.symm)).elim
              · rw [← h1, ← h2]; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
              · rw [← h1, ← h2]; by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb]
              · exact (hab.1 (h1.trans h2.symm)).elim
            have hnot_all_S : ¬ (f.labels 0 ∈ S ∧ f.labels 1 ∈ S ∧ f.labels 2 ∈ S) := by
              rintro ⟨h0, h1, h2⟩; apply hnf_D; intro x hx
              rcases (f.mem_iff_labels x).mp hx with rfl | rfl | rfl <;> assumption
            have hnot_none_S : ¬ (f.labels 0 ∉ S ∧ f.labels 1 ∉ S ∧ f.labels 2 ∉ S) := by
              rintro ⟨h0, h1, h2⟩; apply hnf_out; intro x hx
              apply Finset.mem_sdiff.mpr; refine ⟨Finset.mem_univ _, ?_⟩
              rcases (f.mem_iff_labels x).mp hx with rfl | rfl | rfl <;> assumption
            have hcard3 (p0 p1 p2 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] :
                (Finset.univ.filter (fun i : Fin 3 =>
                  match i with | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p1 | ⟨2, _⟩ => p2)).card =
                (if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0) := by
              rw [Finset.card_filter, Fin.sum_univ_three]
              by_cases h0 : p0 <;> by_cases h1 : p1 <;> by_cases h2 : p2 <;> simp [h0, h1, h2]
            have hf_match : Finset.univ.filter (fun i : Fin 3 => VoronoiCycleFilling.faceEdge D.normalizedCover f i ∈ E_cross) =
                Finset.univ.filter (fun i : Fin 3 =>
                  match i with
                  | ⟨0, _⟩ => (f.labels 0 ∈ S) ≠ (f.labels 1 ∈ S)
                  | ⟨1, _⟩ => (f.labels 1 ∈ S) ≠ (f.labels 2 ∈ S)
                  | ⟨2, _⟩ => (f.labels 2 ∈ S) ≠ (f.labels 0 ∈ S)) := by
              ext i; fin_cases i
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp [VoronoiCycleFilling.faceEdge]
                exact hcross_iff _ _ _
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp [VoronoiCycleFilling.faceEdge]
                exact hcross_iff _ _ _
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp [VoronoiCycleFilling.faceEdge]
                exact hcross_iff _ _ _
            rw [hf_match, hcard3]
            by_cases h0 : f.labels 0 ∈ S <;> by_cases h1 : f.labels 1 ∈ S <;> by_cases h2 : f.labels 2 ∈ S
            all_goals simp [h0, h1, h2] at hnot_all_S hnot_none_S ⊢
        _ = 2 * F_mix.card := by simp [Nat.mul_comm]
    have hright : (∑ e ∈ E_cross, (F_mix.filter (fun f => VoronoiCycleFilling.touch f e)).card) = 2 * E_cross.card := by
      calc _ = ∑ _e ∈ E_cross, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hcr := (Finset.mem_filter.mp he).2
            have hdeep : e.src ∈ S ∨ e.dst ∈ S := by rcases hcr with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
            have hfilt_eq : F_mix.filter (fun f => VoronoiCycleFilling.touch f e) =
                Finset.univ.filter (fun f : D.Face => VoronoiCycleFilling.touch f e) := by
              ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · exact fun h => h.2
              · intro ht; refine ⟨?_, ht⟩
                have h2 := (VoronoiCycleFilling.touch_iff f e).mp ht
                apply Finset.mem_sdiff.mpr; refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hfo => ?_⟩, fun hfD => ?_⟩
                · have hsub := (Finset.mem_filter.mp hfo).2
                  rcases hcr with ⟨hs, _⟩ | ⟨_, ht'⟩
                  · exact (Finset.mem_sdiff.mp (hsub h2.1)).2 hs
                  · exact (Finset.mem_sdiff.mp (hsub h2.2)).2 ht'
                · have hsub := (Finset.mem_filter.mp hfD).2
                  rcases hcr with ⟨_, ht'⟩ | ⟨hs, _⟩
                  · exact (Finset.mem_sdiff.mp ht').2 (hsub h2.2)
                  · exact (Finset.mem_sdiff.mp hs).2 (hsub h2.1)
            rw [hfilt_eq]
            exact hedge_card2 e hdeep
        _ = 2 * E_cross.card := by simp [Nat.mul_comm]
    have hswap : (∑ f ∈ F_mix, (E_cross.filter (fun e => VoronoiCycleFilling.touch f e)).card) =
        ∑ e ∈ E_cross, (F_mix.filter (fun f => VoronoiCycleFilling.touch f e)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    omega
  -- Step 4: Euler partition `F_all = F_D ⊔ F_mix ⊔ F_out`, `E_all = E_D ⊔ E_cross ⊔ E_out`, `V_all = S ⊔ Vother`
  -- yields `E_D.card + 1 ≤ F_D.card + deepCount D`.
  have hED_le : E_D.card + 1 ≤ F_D.card + deepCount D := by
    have heul := VoronoiCycleFilling.actual_euler_card D.normalizedCover
    have hF_sub : F_D ⊆ F_deep := fun f hf => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hfo => by
      have h1 := (Finset.mem_filter.mp hf).2 (f.labels_mem 0)
      have h2 := (Finset.mem_filter.mp hfo).2 (f.labels_mem 0)
      exact (Finset.mem_sdiff.mp h2).2 h1⟩
    have hF_card : Fintype.card D.Face = F_D.card + F_mix.card + F_out.card := by
      have h1 : F_D.card + F_mix.card = F_deep.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hF_sub
      have h2 : F_deep.card + F_out.card = (Finset.univ : Finset D.Face).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F_out)
      rw [Finset.card_univ] at h2; omega
    have hV_card : Fintype.card (Fin D.m) = deepCount D + Vother.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have hS : S.card = deepCount D := rfl
      change Vother.card + S.card = Finset.univ.card at h
      rw [Finset.card_univ, hS] at h; omega
    have hE_card : Fintype.card (VoronoiCycleFilling.Edge D.center) = E_D.card + E_cross.card + E_out.card := by
      have hdisj1 : Disjoint E_D E_cross := Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp h1
        rcases (Finset.mem_filter.mp h2).2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact (Finset.mem_sdiff.mp h).2 ht
        · exact (Finset.mem_sdiff.mp h).2 hs
      have hdisj2 : Disjoint (E_D ∪ E_cross) E_out := Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, hs, ht⟩ := Finset.mem_filter.mp h2
        rcases Finset.mem_union.mp h1 with hD | hC
        · exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mp hD).2.1
        · rcases (Finset.mem_filter.mp hC).2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact (Finset.mem_sdiff.mp hs).2 h
          · exact (Finset.mem_sdiff.mp ht).2 h
      have hunion : E_D ∪ E_cross ∪ E_out = Finset.univ := by
        ext e; simp only [E_D, E_cross, E_out, Vother, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, Finset.mem_sdiff, true_and, iff_true]
        by_cases h1 : e.src ∈ S <;> by_cases h2 : e.dst ∈ S <;> simp [h1, h2]
      rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj2,
        Finset.card_union_of_disjoint hdisj1]
    rw [hF_card, hV_card, hE_card] at heul
    omega
  -- Step 5: Let `B_D:= {e ∈ E_D | (∑ f ∈ F_D, faceBoundary f) e = 1}`. Double-count `(f, e) ∈ F_D × E_D` ⇒
  -- `3 * F_D.card + B_D.card ≤ 2 * E_D.card`, AND `2 ≤ F_D.card ⇒ 4 ≤ B_D.card`.
  let bdChain : VoronoiCycleFilling.Edge D.center → ZMod 2 := ∑ f ∈ F_D, VoronoiCycleFilling.faceBoundary f
  let B_D : Finset (VoronoiCycleFilling.Edge D.center) := E_D.filter (fun e => bdChain e = 1)
  have hbd_zero_outside (e : VoronoiCycleFilling.Edge D.center) (he : e ∉ E_D) : bdChain e = 0 := by
    simp only [bdChain, Finset.sum_apply]
    refine Finset.sum_eq_zero fun f hf => ?_
    have hnt : ¬ VoronoiCycleFilling.touch f e := fun ht => by
      have h2 := (VoronoiCycleFilling.touch_iff f e).mp ht
      have hsub := (Finset.mem_filter.mp hf).2
      exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub h2.1, hsub h2.2⟩)
    simp [VoronoiCycleFilling.faceBoundary, hnt]
  have hdeg_le_two (e : VoronoiCycleFilling.Edge D.center) (he : e ∈ E_D) :
      (F_D.filter (fun f => VoronoiCycleFilling.touch f e)).card ≤ 2 := by
    calc _ ≤ (Finset.univ.filter (fun f : D.Face => VoronoiCycleFilling.touch f e)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 2 := hedge_card2 e (Or.inl (Finset.mem_filter.mp he).2.1)
  have hbd_eq_card (e : VoronoiCycleFilling.Edge D.center) :
      bdChain e = ((F_D.filter (fun f => VoronoiCycleFilling.touch f e)).card : ZMod 2) := by
    simp only [bdChain, Finset.sum_apply, VoronoiCycleFilling.faceBoundary]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h3f_add_BD : 3 * F_D.card + B_D.card ≤ 2 * E_D.card := by
    have hleft : (∑ f ∈ F_D, (E_D.filter (fun e => VoronoiCycleFilling.touch f e)).card) = 3 * F_D.card := by
      calc _ = ∑ _f ∈ F_D, 3 := by
            refine Finset.sum_congr rfl fun f hf => ?_
            have hsub := (Finset.mem_filter.mp hf).2
            have heq : E_D.filter (fun e => VoronoiCycleFilling.touch f e) =
                Finset.univ.image (VoronoiCycleFilling.faceEdge D.normalizedCover f) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · exact fun ⟨_, ht⟩ => (VoronoiCycleFilling.touch_iff_faceEdge D.normalizedCover f e).mp ht
              · rintro ⟨i, rfl⟩
                have ht := VoronoiCycleFilling.faceEdge_touch D.normalizedCover f i
                have h2 := (VoronoiCycleFilling.touch_iff f _).mp ht
                exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub h2.1, hsub h2.2⟩, ht⟩
            rw [heq, Finset.card_image_of_injective _ (VoronoiCycleFilling.faceEdge_injective D.normalizedCover f),
              Finset.card_univ, Fintype.card_fin]
        _ = 3 * F_D.card := by simp [Nat.mul_comm]
    have hswap : (∑ f ∈ F_D, (E_D.filter (fun e => VoronoiCycleFilling.touch f e)).card) =
        ∑ e ∈ E_D, (F_D.filter (fun f => VoronoiCycleFilling.touch f e)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum_le : (∑ e ∈ E_D, (F_D.filter (fun f => VoronoiCycleFilling.touch f e)).card) + B_D.card ≤
        2 * E_D.card := by
      have h1 : B_D.card = ∑ e ∈ E_D, if bdChain e = 1 then 1 else 0 := by
        dsimp only [B_D]; rw [Finset.card_filter]
      rw [h1, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _e ∈ E_D, 2 := by
            refine Finset.sum_le_sum fun e he => ?_
            have hle2 := hdeg_le_two e he
            by_cases h1e : bdChain e = 1
            · rw [ite_eq_left h1e]
              have hc := hbd_eq_card e; rw [h1e] at hc
              have hne2 : (F_D.filter (fun f => VoronoiCycleFilling.touch f e)).card ≠ 2 := by
                intro h2; rw [h2] at hc; exact (by decide : (1 : ZMod 2) ≠ (2 : ZMod 2)) hc
              omega
            · rw [ite_eq_right h1e]; omega
        _ = 2 * E_D.card := by simp [Nat.mul_comm]
    omega
  -- Show `4 ≤ B_D.card` (since `2 ≤ F_D.card` rules out `B_D = ∅` and `|B_D| = 3` by `three_cycle_is_face` + `faceBoundary_linearIndependent`).
  have hBD_ge4 : 4 ≤ B_D.card := by
    have hBD_closed : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence VoronoiCycleFilling.Edge.src
        VoronoiCycleFilling.Edge.dst).mulVecLin bdChain = 0 := by
      dsimp only [bdChain]; rw [map_sum]
      exact Finset.sum_eq_zero fun f _ => VoronoiCycleFilling.faceBoundary_closed D.normalizedCover f
    have hbd_ne0 : bdChain ≠ 0 := by
      intro h0
      have hlin := (Fintype.linearIndependent_iff.mp
        (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover))
        (fun f => if f ∈ F_D then (1 : ZMod 2) else 0)
        (by
          have h1 : (∑ f : D.Face, (if f ∈ F_D then (1 : ZMod 2) else 0) • VoronoiCycleFilling.faceBoundary f) = bdChain := by
            dsimp only [bdChain]; simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, h0])
      have hFD_pos : 0 < F_D.card := by change 0 < DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D; omega
      obtain ⟨f0, hf0⟩ := Finset.card_pos.mp hFD_pos
      have := hlin f0; simp [hf0] at this
    have hBD_ne : B_D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hbd_ne0; funext e
      by_cases he : e ∈ E_D
      · have hnot1 : bdChain e ≠ 1 := fun h1 => by
          have : e ∈ B_D := Finset.mem_filter.mpr ⟨he, h1⟩
          rw [hemp] at this; exact Finset.notMem_empty e this
        rcases zmod2_eq_zero_or_one (bdChain e) with h | h
        · exact h
        · exact (hnot1 h).elim
      · exact hbd_zero_outside e he
    -- Every vertex `v` has EVEN degree in `B_D`:
    have heven (v : Fin D.m) : ((B_D.filter (fun e => v ∈ e.val)).card : ZMod 2) = 0 := by
      have hv := congrFun hBD_closed v
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        VoronoiCycleFilling.incidence_entry] at hv
      have hfilt : (∑ e : VoronoiCycleFilling.Edge D.center, (if v ∈ e.val then (1 : ZMod 2) else 0) * bdChain e) =
          ∑ e ∈ B_D.filter (fun e => v ∈ e.val), (1 : ZMod 2) := by
        rw [Finset.sum_filter]
        symm
        calc (∑ e ∈ B_D, if v ∈ e.val then (1 : ZMod 2) else 0)
            = ∑ e ∈ B_D, (if v ∈ e.val then (1 : ZMod 2) else 0) * bdChain e := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [(Finset.mem_filter.mp he).2, mul_one]
          _ = ∑ e : VoronoiCycleFilling.Edge D.center, (if v ∈ e.val then (1 : ZMod 2) else 0) * bdChain e := by
              apply Finset.sum_subset (Finset.subset_univ B_D)
              intro e _ hne
              have hz : bdChain e = 0 := by
                by_cases heD : e ∈ E_D
                · have hnot1 : bdChain e ≠ 1 := fun h1 => hne (Finset.mem_filter.mpr ⟨heD, h1⟩)
                  rcases zmod2_eq_zero_or_one (bdChain e) with h | h
                  · exact h
                  · exact (hnot1 h).elim
                · exact hbd_zero_outside e heD
              rw [hz, mul_zero]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
      exact hv
    have hdeg_ge2 (e0 : VoronoiCycleFilling.Edge D.center) (he0 : e0 ∈ B_D) (v : Fin D.m) (hv : v ∈ e0.val) :
        2 ≤ (B_D.filter (fun e => v ∈ e.val)).card := by
      have hpos : 0 < (B_D.filter (fun e => v ∈ e.val)).card :=
        Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, hv⟩⟩
      have hne1 : (B_D.filter (fun e => v ∈ e.val)).card ≠ 1 := by
        intro h1; have hev := heven v; rw [h1] at hev; exact (by decide : (1 : ZMod 2) ≠ 0) hev
      omega
    obtain ⟨e0, he0⟩ := hBD_ne
    let a := e0.src; let b := e0.dst
    have hab_ne : a ≠ b := e0.src_ne_dst
    have ha_ge2 := hdeg_ge2 e0 he0 a (e0.labels_mem 0)
    have hb_ge2 := hdeg_ge2 e0 he0 b (e0.labels_mem 1)
    obtain ⟨e1, he1_f, he1_ne⟩ := Finset.exists_mem_ne (show 1 < (B_D.filter (fun e => a ∈ e.val)).card by omega) e0
    obtain ⟨he1_B, ha_e1⟩ := Finset.mem_filter.mp he1_f
    obtain ⟨e2, he2_f, he2_ne⟩ := Finset.exists_mem_ne (show 1 < (B_D.filter (fun e => b ∈ e.val)).card by omega) e0
    obtain ⟨he2_B, hb_e2⟩ := Finset.mem_filter.mp he2_f
    have he1_ne_e2 : e1 ≠ e2 := by
      intro h; subst h
      have hsub : ({a, b} : Finset (Fin D.m)) ⊆ e1.val := Finset.insert_subset ha_e1 (Finset.singleton_subset_iff.mpr hb_e2)
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [e1.card, Finset.card_pair hab_ne])
      exact he1_ne (Subtype.ext (heq.symm.trans e0.val_eq.symm))
    have hBD_ge3 : 3 ≤ B_D.card := by
      calc 3 = ({e0, e1, e2} : Finset _).card := by simp [he1_ne.symm, he2_ne.symm, he1_ne_e2]
        _ ≤ B_D.card := Finset.card_le_card (Finset.insert_subset he0 (Finset.insert_subset he1_B (Finset.singleton_subset_iff.mpr he2_B)))
    by_contra hlt4
    have hBD_eq3 : B_D = {e0, e1, e2} := by
      symm
      apply Finset.eq_of_subset_of_card_le
        (Finset.insert_subset he0 (Finset.insert_subset he1_B (Finset.singleton_subset_iff.mpr he2_B)))
      rw [show ({e0, e1, e2} : Finset _).card = 3 by simp [he1_ne.symm, he2_ne.symm, he1_ne_e2]]
      omega
    -- `e1` contains `a` and some third vertex `c ≠ a, b`; by even degree at `c`, `c` must also lie in `e2`.
    obtain ⟨c, hc_e1, hca⟩ : ∃ c ∈ e1.val, c ≠ a := by
      rcases (e1.mem_iff a).mp ha_e1 with h | h
      · exact ⟨e1.dst, e1.labels_mem 1, h ▸ e1.src_ne_dst.symm⟩
      · exact ⟨e1.src, e1.labels_mem 0, h ▸ e1.src_ne_dst⟩
    have hcb : c ≠ b := by
      intro h
      have hsub : ({a, b} : Finset (Fin D.m)) ⊆ e1.val := Finset.insert_subset ha_e1 (Finset.singleton_subset_iff.mpr (h ▸ hc_e1))
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [e1.card, Finset.card_pair hab_ne])
      exact he1_ne (Subtype.ext (heq.symm.trans e0.val_eq.symm))
    have hc_not_e0 : c ∉ e0.val := by
      rw [e0.val_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hca, hcb⟩
    have hc_ge2 := hdeg_ge2 e1 he1_B c hc_e1
    obtain ⟨e3, he3_f, he3_ne1⟩ := Finset.exists_mem_ne (show 1 < (B_D.filter (fun e => c ∈ e.val)).card by omega) e1
    obtain ⟨he3_B, hc_e3⟩ := Finset.mem_filter.mp he3_f
    rw [hBD_eq3] at he3_B; simp only [Finset.mem_insert, Finset.mem_singleton] at he3_B
    have hc_e2 : c ∈ e2.val := by
      rcases he3_B with rfl | rfl | rfl
      · exact (hc_not_e0 hc_e3).elim
      · exact (he3_ne1 rfl).elim
      · exact hc_e3
    have he1_val : e1.val = {a, c} :=
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha_e1 (Finset.singleton_subset_iff.mpr hc_e1))
        (by rw [e1.card, Finset.card_pair hca.symm])).symm
    have he2_val : e2.val = {b, c} :=
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset hb_e2 (Finset.singleton_subset_iff.mpr hc_e2))
        (by rw [e2.card, Finset.card_pair hcb.symm])).symm
    have hadj_ab : VoronoiAdjacent D.center a b := e0.adjacent
    have hadj_bc : VoronoiAdjacent D.center b c :=
      (pair_mem_voronoiEdges_iff D.center b c).mp (he2_val ▸ e2.property)
    have hadj_ca : VoronoiAdjacent D.center c a :=
      ((pair_mem_voronoiEdges_iff D.center a c).mp (he1_val ▸ e1.property)).symm
    obtain ⟨g, hg_val⟩ := DiskCovering.N30.Lower.Geometry.GraphTopology.three_cycle_is_face D hadj_ab hadj_bc hadj_ca
    -- `bdChain = faceBoundary g`, so by `faceBoundary_linearIndependent`, `F_D = {g}`, contradicting `2 ≤ F_D.card`.
    have hbd_eq_g : bdChain = VoronoiCycleFilling.faceBoundary g := by
      funext e
      by_cases heB : e ∈ B_D
      · rw [(Finset.mem_filter.mp heB).2]
        rw [hBD_eq3] at heB; simp only [Finset.mem_insert, Finset.mem_singleton] at heB
        have ht : VoronoiCycleFilling.touch g e := by
          unfold VoronoiCycleFilling.touch; rw [hg_val]
          rcases heB with he | he | he
          · rw [he, e0.val_eq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [a, b]
          · rw [he, he1_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [a, b]
          · rw [he, he2_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [a, b]
        simp [VoronoiCycleFilling.faceBoundary, ht]
      · have hbd0 : bdChain e = 0 := by
          by_cases heD : e ∈ E_D
          · have hnot1 : bdChain e ≠ 1 := fun h1 => heB (Finset.mem_filter.mpr ⟨heD, h1⟩)
            rcases zmod2_eq_zero_or_one (bdChain e) with h | h; exact h; exact (hnot1 h).elim
          · exact hbd_zero_outside e heD
        have hnt : ¬ VoronoiCycleFilling.touch g e := by
          intro ht
          have h2 := (VoronoiCycleFilling.touch_iff g e).mp ht
          rw [hg_val] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          have hne := e.src_ne_dst
          have hmemB : e ∈ B_D := by
            rw [hBD_eq3]; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases h2.1 with h1 | h1 | h1 <;> rcases h2.2 with h2' | h2' | h2'
            · exact (hne (h1.trans h2'.symm)).elim
            · left; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', e0.val_eq]))
            · right; left; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', he1_val]))
            · left; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', Finset.pair_comm, e0.val_eq]))
            · exact (hne (h1.trans h2'.symm)).elim
            · right; right; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', he2_val]))
            · right; left; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', Finset.pair_comm, he1_val]))
            · right; right; exact Subtype.ext (e.val_eq.trans (by rw [h1, h2', Finset.pair_comm, he2_val]))
            · exact (hne (h1.trans h2'.symm)).elim
          exact heB hmemB
        rw [hbd0]; simp [VoronoiCycleFilling.faceBoundary, hnt]
    have hcoeff0 := (Fintype.linearIndependent_iff.mp
      (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover))
      (fun f => (if f ∈ F_D then (1 : ZMod 2) else 0) + (if f = g then (1 : ZMod 2) else 0))
      (by
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [show (Finset.univ.filter (fun f : D.Face => f = g)) = {g} by ext x; simp, Finset.sum_singleton]
        change bdChain + VoronoiCycleFilling.faceBoundary g = 0
        rw [hbd_eq_g]
        funext e; exact CharTwo.add_self_eq_zero _)
    have hFD_gt1 : 1 < F_D.card := by change 1 < DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D; omega
    obtain ⟨f1, hf1_FD, hf1_ne_g⟩ := Finset.exists_mem_ne hFD_gt1 g
    have h := hcoeff0 f1
    simp [hf1_FD, hf1_ne_g] at h
  change F_D.card ≤ _
  omega

/-! #### Section 8C: `three_edge_cap` (`35` Rows, `B = 15..19`) & `p3_excl` (`pureShell` Pocket Size `≤ 2`) -/

/-- Exact `three_edge_cap` domain inequalities at `U_30` unpacked from
`Frontend.IntervalChecks.checkThreeEdgeDomainU30_ok`:
`M_0² > 12`, `Q_0 > 8/3`, `0 < π - 9 α_0 < π/2`, and `3 / M_0 < sin(π - 9 α_0)`. -/
theorem threeEdgeCap_domain_u30 :
    12 < M0 ^ 2 ∧ (8 / 3 : ℝ) < Q0 ∧
    0 < Real.pi - 9 * Real.arcsin upperRadius ∧
    Real.pi - 9 * Real.arcsin upperRadius < Real.pi / 2 ∧
    3 / M0 < Real.sin (Real.pi - 9 * Real.arcsin upperRadius) := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeDomainU30_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeDomainU30 at hchk
  set angIv := FixedIv.sub FixedIv.pi (FixedIv.scaleInt 9 alpha30Iv)
  cases hdiv : FixedIv.div (FixedIv.ofInt 3) m30Iv with
  | none => rw [hdiv] at hchk; simp at hchk
  | some threeMIv =>
    rw [hdiv] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hm12, hq83⟩, hang0⟩, hangH⟩, hsin3M⟩
    have hm12C := FixedIv.sub_contains (FixedIv.sq_contains m30Iv_contains)
      (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 12)
    have hq83C := FixedIv.sub_contains q30Iv_contains
      (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 8) (den := 3) (by decide))
    have hangC : angIv.Contains (Real.pi - 9 * Real.arcsin upperRadius) :=
      FixedIv.sub_contains FixedIv.pi_contains (scaleNat_contains 9 alpha30Iv_contains)
    have h3MC : threeMIv.Contains (3 / M0) :=
      (FixedIv.div_contains hdiv (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 3) m30Iv_contains).1
    have hsubC := FixedIv.sub_contains (FixedIv.sin_contains hangC) h3MC
    have h1 : (0 : ℝ) < M0 ^ 2 - 12 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hm12) S_pos_real) hm12C.1
    have h2 : (0 : ℝ) < Q0 - 8 / 3 := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hq83) S_pos_real) hq83C.1
    have h3 : (0 : ℝ) < Real.pi - 9 * Real.arcsin upperRadius :=
      lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hang0) S_pos_real) hangC.1
    have h4 : Real.pi - 9 * Real.arcsin upperRadius < Real.pi / 2 :=
      fixedIv_lt_of_hi_lt_lo hangC FixedIv.halfPi_contains hangH
    have h5 : (0 : ℝ) < Real.sin (Real.pi - 9 * Real.arcsin upperRadius) - 3 / M0 :=
      lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hsin3M) S_pos_real) hsubC.1
    exact ⟨by linarith, by linarith, h3, h4, by linarith⟩

/-- Cyclic-trapezoid `3`-edge cap upper-bound function `F_3(x) = √((x+2)³(6-x)) / 4` (`x ∈ [4, 6]`)
and its derivative `F_3'(x) = (4 - x) √((x+2)/(6-x)) / 2`. -/
def threeEdgeCapF3 (x : ℝ) : ℝ :=
  Real.sqrt ((x + 2) ^ 3 * (6 - x)) / 4

def threeEdgeCapF3Deriv (x : ℝ) : ℝ :=
  (4 - x) * Real.sqrt ((x + 2) / (6 - x)) / 2

/-- **Direct 3-Edge Cap Exact Area-Tax Exclusion Across all `35` Rows (`B = 15..19`)**:
unpacks `Frontend.IntervalChecks.checkThreeEdgeCapAll35_ok` directly on `D`: for EVERY row
`(B, m, sMax, tauN, tauD) ∈ Frontend.IntervalChecks.threeEdgeRowsU30` (with `sMax ≤ 1` on `B = 15`
and `sMax ≤ 2` on `B = 16..19`), any `m`-edge cap on `D` (`remE.card = B - m`, `s ≥ sMax + 1`
enclosed interior sites leaving `≤ 60 - B - m - 3 - 2*(sMax + 1)` external faces, and cap-area
lower bound `val - der * d_0 + c * d_cap + 7/20 ≤ capArea`) is IMPOSSIBLE. -/
theorem three_edge_cap_row_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    {B m : ℕ} {sMax tauN tauD : ℤ}
    (hRow : (B, m, sMax, tauN, tauD) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.threeEdgeRowsU30)
    {remE : Finset (Fin D.B)} (hrem_card : remE.card = B - m)
    {capArea dCap : ℝ}
    (hdCap_nn : 0 ≤ dCap)
    (hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + dCap = 2 * Real.pi)
    (hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
      ((60 - (B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0)
    (hCapLB :
      let dV : ℝ := (tauN : ℝ) / (tauD : ℝ)
      let tV : ℝ := dV / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius
      let pV : ℝ := if tV ≤ 0 then M0 ^ 2 else radialRho upperRadius tV ^ 2
      let bV : ℝ := if tV ≤ 0 then 0 else radialLogDeriv upperRadius tV
      let zV : ℝ := pV * (1 - Real.cos dV) / 2
      let zpV : ℝ := pV * (bV * (1 - Real.cos dV) + Real.sin dV) / 2
      let val0 : ℝ := pV * Real.sin dV / 2
      let der0 : ℝ := pV * (bV * Real.sin dV + Real.cos dV) / 2
      let val : ℝ := if zV ≤ 4 then val0 - 3 * Real.sqrt 3 else val0 - threeEdgeCapF3 (2 * Real.sqrt zV)
      let der : ℝ := if zV ≤ 4 then der0
        else der0 - threeEdgeCapF3Deriv (2 * Real.sqrt zV) * (zpV / Real.sqrt zV)
      let dlV : ℝ := (2 * Real.pi - dV) / ((B - m : ℕ) : ℝ)
      let hpV : ℝ := (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
        (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))
      val - der * dV + min hpV der * dCap + (7 / 20 : ℝ) ≤ capArea) : False := by
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeCapAll35_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeCapAll35 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have h1d := (hchk.2 (B, m, sMax, tauN, tauD) hRow).2
  clear hchk
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdge1DRow at h1d
  dsimp only at h1d
  split at h1d
  · cases h1d
  rename_i hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  rcases hbad with ⟨⟨hm_lt_B, htauN_pos⟩, htauD_pos⟩
  set n : ℕ := B - m
  set dIv := FixedIv.ofFrac tauN tauD
  set dV : ℝ := (tauN : ℝ) / (tauD : ℝ)
  have hdC : dIv.Contains dV := FixedIv.ofFrac_contains htauD_pos.ne'
  set tIv := FixedIv.sub (FixedIv.divPosInt dIv 2) (FixedIv.scaleInt ((m - 1 : ℕ) : Int) alpha30Iv)
  set tV : ℝ := dV / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius
  have htC : tIv.Contains tV := FixedIv.sub_contains
    (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hdC)
    (scaleNat_contains (m - 1) alpha30Iv_contains)
  split at h1d
  · cases h1d
  rename_i _hcd
  -- Extract `pIv, bIv, active` with real containments matching `pV, bV`:
  set pV : ℝ := if tV ≤ 0 then M0 ^ 2 else radialRho upperRadius tV ^ 2
  set bV : ℝ := if tV ≤ 0 then 0 else radialLogDeriv upperRadius tV
  split at h1d
  · cases h1d
  rename_i _x_pb pIv bIv active hpb
  have hpbC : pIv.Contains pV ∧ bIv.Contains bV := by
    split at hpb
    · rename_i hth
      simp only [Option.some.injEq, Prod.mk.injEq] at hpb
      rcases hpb with ⟨rfl, rfl, rfl⟩
      have htV_le0 : tV ≤ 0 := htC.2.trans (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hth) S_pos_real.le)
      simp only [pV, bV, htV_le0, ↓reduceIte]
      exact ⟨FixedIv.sq_contains m30Iv_contains, FixedIv.zero_contains⟩
    · rename_i _hth
      split at hpb
      · rename_i htl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htl
        have htV_pos : 0 < tV := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr htl.1) S_pos_real) htC.1
        split at hpb
        · rename_i _x_o fIv lpIv _ _ hown
          simp only [Option.some.injEq, Prod.mk.injEq] at hpb
          rcases hpb with ⟨rfl, rfl, rfl⟩
          have h2tC : (FixedIv.scaleInt 2 tIv).Contains (2 * tV) := scaleNat_contains 2 htC
          obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound hown h2tC
          rw [show 2 * tV / 2 = tV by ring] at hfC hlpC
          simp only [pV, bV, not_le.mpr htV_pos, ↓reduceIte]
          exact ⟨FixedIv.sq_contains hfC, hlpC⟩
        · cases hpb
      · cases hpb
  clear hpb
  set co := FixedIv.cos dIv
  set si := FixedIv.sin dIv
  set zIv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sub FixedIv.one co)) 2
  set zpIv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv (FixedIv.sub FixedIv.one co)) si)) 2
  set val0Iv := FixedIv.divPosInt (FixedIv.mul pIv si) 2
  set der0Iv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv si) co)) 2
  set zV : ℝ := pV * (1 - Real.cos dV) / 2
  set zpV : ℝ := pV * (bV * (1 - Real.cos dV) + Real.sin dV) / 2
  set val0 : ℝ := pV * Real.sin dV / 2
  set der0 : ℝ := pV * (bV * Real.sin dV + Real.cos dV) / 2
  have hcoC : co.Contains (Real.cos dV) := FixedIv.cos_contains hdC
  have hsiC : si.Contains (Real.sin dV) := FixedIv.sin_contains hdC
  have hzC : zIv.Contains zV := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.sub_contains FixedIv.one_contains hcoC))
  have hzpC : zpIv.Contains zpV := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.add_contains
        (FixedIv.mul_contains hpbC.2 (FixedIv.sub_contains FixedIv.one_contains hcoC)) hsiC))
  have hval0C : val0Iv.Contains val0 := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 hsiC)
  have hder0C : der0Iv.Contains der0 := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.add_contains (FixedIv.mul_contains hpbC.2 hsiC) hcoC))
  set val : ℝ := if zV ≤ 4 then val0 - 3 * Real.sqrt 3 else val0 - threeEdgeCapF3 (2 * Real.sqrt zV)
  set der : ℝ := if zV ≤ 4 then der0
    else der0 - threeEdgeCapF3Deriv (2 * Real.sqrt zV) * (zpV / Real.sqrt zV)
  split at h1d
  · cases h1d
  rename_i _x_vd valIv derIv hvd
  have hvdC : valIv.Contains val ∧ derIv.Contains der := by
    split at hvd
    · rename_i hzh
      split at hvd
      · rename_i _hact
        simp only [Option.some.injEq, Prod.mk.injEq] at hvd
        rcases hvd with ⟨rfl, rfl⟩
        have hzV4 : zV ≤ 4 := hzC.2.trans (by
          have h1 : (zIv.hi : ℝ) / (S : ℝ) ≤ ((4 * S : Int) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hzh) S_pos_real.le
          push_cast at h1; rwa [mul_div_cancel_right₀ _ S_ne_zero_real] at h1)
        simp only [val, der, hzV4, ↓reduceIte]
        exact ⟨FixedIv.sub_contains hval0C (scaleNat_contains 3 sqrt3Iv_contains), hder0C⟩
      · cases hvd
    · rename_i _hzh
      split at hvd
      · rename_i hzm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzm
        have hzV_gt4 : 4 < zV := lt_of_lt_of_le (by
          have h1 : ((4 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hzm.1) S_pos_real
          push_cast at h1; rwa [mul_div_cancel_right₀ _ S_ne_zero_real] at h1) hzC.1
        split at hvd
        · cases hvd
        · rename_i _x_sz sz hsz
          split at hvd
          · rename_i _x1 _x2 _x3 f3rt ratioRt zpSz hf3 hrat hzs
            simp only [Option.some.injEq, Prod.mk.injEq] at hvd
            rcases hvd with ⟨rfl, rfl⟩
            set xIv := FixedIv.scaleInt 2 sz
            set xp2 := FixedIv.add xIv (FixedIv.ofInt 2)
            set sixMx := FixedIv.sub (FixedIv.ofInt 6) xIv
            set xp2Cub := FixedIv.mul (FixedIv.sq xp2) xp2
            have hszC := (fastSqrt_contains hsz hzC).1
            set xV : ℝ := 2 * Real.sqrt zV
            have hxC : xIv.Contains xV := scaleNat_contains 2 hszC
            have hxp2C : xp2.Contains (xV + 2) := FixedIv.add_contains hxC
              (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2)
            have h6mxC : sixMx.Contains (6 - xV) := FixedIv.sub_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 6) hxC
            have hcubC : xp2Cub.Contains ((xV + 2) ^ 3) := by
              have h := FixedIv.mul_contains (FixedIv.sq_contains hxp2C) hxp2C
              rwa [show (xV + 2) ^ 2 * (xV + 2) = (xV + 2) ^ 3 by ring] at h
            have hf3rtC := (fastSqrt_contains hf3 (FixedIv.mul_contains hcubC h6mxC)).1
            have hf3C : (FixedIv.divPosInt f3rt 4).Contains (threeEdgeCapF3 xV) := by
              unfold threeEdgeCapF3
              simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) hf3rtC
            have hratC : ratioRt.Contains (Real.sqrt ((xV + 2) / (6 - xV))) := by
              cases hdivR : FixedIv.div xp2 sixMx with
              | none => rw [hdivR] at hrat; cases hrat
              | some qR =>
                rw [hdivR] at hrat
                exact (fastSqrt_contains hrat (FixedIv.div_contains hdivR hxp2C h6mxC).1).1
            have hf3pC : (FixedIv.divPosInt (FixedIv.mul (FixedIv.sub (FixedIv.ofInt 4) xIv) ratioRt) 2).Contains
                (threeEdgeCapF3Deriv xV) := by
              unfold threeEdgeCapF3Deriv
              simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains (FixedIv.sub_contains
                  (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 4) hxC) hratC)
            have hzsC := (FixedIv.div_contains hzs hzpC hszC).1
            simp only [val, der, not_le.mpr hzV_gt4, ↓reduceIte]
            exact ⟨FixedIv.sub_contains hval0C hf3C,
              FixedIv.sub_contains hder0C (FixedIv.mul_contains hf3pC hzsC)⟩
          · cases hvd
      · cases hvd
  clear hvd
  split at h1d
  · cases h1d
  rename_i _hderOk
  set dlIv := FixedIv.divPosInt (FixedIv.sub FixedIv.twoPi dIv) (n : Int)
  set dlV : ℝ := (2 * Real.pi - dV) / (n : ℝ)
  have hdlC : dlIv.Contains dlV := by
    simpa only [Int.cast_natCast] using FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
      (FixedIv.sub_contains FixedIv.twoPi_contains hdC)
  split at h1d
  · cases h1d
  rename_i hdlNotBad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdlNotBad
  have hdl_pos : 0 < dlV := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hdlNotBad.1) S_pos_real) hdlC.1
  have hdl_lt : dlV < 2 * Real.arcsin upperRadius := by
    have hsubC := FixedIv.sub_contains (scaleNat_contains 2 alpha30Iv_contains) hdlC
    have hpos : (0 : ℝ) < 2 * Real.arcsin upperRadius - dlV :=
      lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hdlNotBad.2) S_pos_real) hsubC.1
    linarith only [hpos]
  split at h1d
  · cases h1d
  rename_i _x_own _ _ hvIv hpIv hown
  obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
  clear hown
  set cLo : Int := min hpIv.lo derIv.lo
  split at h1d
  · cases h1d
  rename_i _hcOk
  have hgapPos : 0 < (FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.add
      (FixedIv.scaleInt (n : Int) (FixedIv.sub hvIv (FixedIv.mul hpIv dlIv)))
      (FixedIv.sub valIv (FixedIv.mul derIv dIv)))
      (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))) (FixedIv.ofFrac 7 20))
      (FixedIv.scaleInt (60 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv)).lo := by
    simp only [decide_eq_true_eq] at h1d; exact h1d
  set hpV : ℝ := (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
    (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))
  have hhpC' : hpIv.Contains hpV := by
    dsimp only [hpV]
    rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
      (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
      (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
      (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
    exact hhpC
  set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
  have hc_le_hp : cVal ≤ hpV :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo derIv.lo)) S_pos_real.le).trans hhpC'.1
  have hc_le_der : cVal ≤ der :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpIv.lo derIv.lo)) S_pos_real.le).trans hvdC.2.1
  have hc_le_min : cVal ≤ min hpV der := le_min hc_le_hp hc_le_der
  have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) +
      cVal * (∑ j ∈ remE, scaledPolarGap D j) ≤
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) =
        ∑ _ ∈ remE, (threeEdgeH upperRadius dlV - hpV * dlV) := by
      rw [Finset.sum_const, nsmul_eq_mul, hrem_card]
    rw [hconst, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdl_pos hdl_lt hc_le_hp D hT.1 j
  have hCapLB' : val - der * dV + cVal * dCap + 7 / 20 ≤ capArea := by
    have hm := mul_le_mul_of_nonneg_right hc_le_min hdCap_nn
    have hlb : val - der * dV + min hpV der * dCap + 7 / 20 ≤ capArea := hCapLB
    linarith only [hm, hlb]
  have hpi_sum : cVal * (∑ j ∈ remE, scaledPolarGap D j) + cVal * dCap = 2 * Real.pi * cVal := by
    linear_combination cVal * hgap_sum
  have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) +
      (val - der * dV) + 2 * Real.pi * cVal + 7 / 20 ≤
      ((60 - (B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0 := by
    calc
      _ = ((n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) + cVal * (∑ j ∈ remE, scaledPolarGap D j)) +
            (val - der * dV + cVal * dCap + 7 / 20) := by linear_combination -hpi_sum
      _ ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea := add_le_add hrem_lb hCapLB'
      _ ≤ _ := hgeom
  have hscOut := scaleNat_contains n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
  have hscCap := FixedIv.sub_contains hvdC.1 (FixedIv.mul_contains hvdC.2 hdC)
  have h720C : (FixedIv.ofFrac 7 20).Contains ((7 : ℝ) / 20) := by
    simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 7) (den := 20) (by decide)
  have hscFaces := FixedIv.scaleInt_contains (60 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv_contains
  have hgapC := FixedIv.sub_contains
    (FixedIv.add_contains
      (FixedIv.add_contains (FixedIv.add_contains hscOut hscCap)
        (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo)))
      h720C)
    hscFaces
  have hstrict : (0 : ℝ) <
      (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) + (val - der * dV) +
      2 * Real.pi * cVal + 7 / 20 -
      ((60 - (B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0 := by
    have hpos : (0 : ℝ) < ((FixedIv.sub (FixedIv.add (FixedIv.add (FixedIv.add
        (FixedIv.scaleInt (n : Int) (FixedIv.sub hvIv (FixedIv.mul hpIv dlIv)))
        (FixedIv.sub valIv (FixedIv.mul derIv dIv)))
        (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))) (FixedIv.ofFrac 7 20))
        (FixedIv.scaleInt (60 - (B : Int) - (m : Int) - 3 - 2 * (sMax + 1)) a0Iv)).lo : ℝ) / (S : ℝ) :=
      div_pos (Int.cast_pos.mpr hgapPos) S_pos_real
    have hlb := hgapC.1
    dsimp only [cVal]
    push_cast at hlb ⊢
    linarith only [hpos, hlb]
  linarith only [htot_le, hstrict]

/-- **Unconditional `p3_excl` / No-Deep-Site-In-3-Edge-Cut Theorem Directly on `D`**:
any finite interior pocket `P ⊆ D.interiorSites` separated from `Fin D.m \ P` by a
`2`-vertex interior separator `{s₁, s₂}` (i.e., every neighbor of every `z ∈ P` lies in
`P ∪ {s₁, s₂} ∪ BoundarySites D`) with `P.card ≤ 2` CANNOT contain any deep site `z ∈ DeepSites D`.
(Since `z ∈ DeepSites D` has no boundary neighbors, `neighbors z ⊆ (P.erase z) ∪ {s₁, s₂}`
has cardinality `≤ 1 + 2 = 3`, contradicting `4 ≤ siteDegree D z`!) -/
theorem no_deep_site_in_three_edge_short_cap (D : RadialStrictVoronoiCover 30 radius)
    {P : Finset (Fin D.m)} {s₁ s₂ : Fin D.m}
    (hP_card : P.card ≤ 2)
    (hSep : ∀ z ∈ P, ∀ w : Fin D.m, VoronoiAdjacent D.center z w →
      w ∈ P ∨ w = s₁ ∨ w = s₂ ∨ w ∈ BoundarySites D) :
    ∀ z ∈ P, z ∉ DeepSites D := by
  intro z hzP hzD
  have hsub : neighbors D.center z ⊆ (P.erase z) ∪ {s₁, s₂} := by
    intro w hw
    have hadj : VoronoiAdjacent D.center z w := mem_neighbors.mp hw
    have hne : w ≠ z := hadj.1.symm
    rcases hSep z hzP w hadj with h1 | rfl | rfl | hb
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, h1⟩)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
    · exact (((mem_DeepSites_iff D z).mp hzD).2 w hb hadj).elim
  have hcard_le : (neighbors D.center z).card ≤ 3 := by
    calc (neighbors D.center z).card
        ≤ ((P.erase z) ∪ {s₁, s₂}).card := Finset.card_le_card hsub
      _ ≤ (P.erase z).card + ({s₁, s₂} : Finset (Fin D.m)).card := Finset.card_union_le _ _
      _ ≤ (P.card - 1) + 2 := by
            have h1 : (P.erase z).card = P.card - 1 := Finset.card_erase_of_mem hzP
            have h2 : ({s₁, s₂} : Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
            omega
      _ ≤ 3 := by omega
  have h4 := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (deep_mem_interior D hzD)
  omega

/-- **Unconditional `P_3` Exclusion Corollary**: if every `3`-edge separating cap
encloses at most `2` interior sites (`P.card ≤ 2`), then any connected component `C`
of `pureShellSites D` separated by `{s₁, s₂}` has `C.card ≤ 2` (so every pure-shell
site lies in a single pocket `c_1` or a paired pocket `c_2`, giving
`singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`). -/
theorem pureShell_pocket_conservation_of_no_P3 (D : RadialStrictVoronoiCover 30 radius)
    (hNoP3 : ∀ s ∈ pureShellSites D,
      (neighbors D.center s ∩ pureShellSites D).card ≤ 1 ∧
      (∀ t ∈ neighbors D.center s ∩ pureShellSites D,
        neighbors D.center t ∩ pureShellSites D = {s})) :
    singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card := by
  have hle := (pocket_counts_le_shell D).1
  -- Show `pureShellSites D ⊆ singlePocketSites D ∪ (doublePocketEdges D).biUnion id`:
  let dblVerts : Finset (Fin D.m) := (doublePocketEdges D).biUnion id
  have hsub : pureShellSites D ⊆ singlePocketSites D ∪ dblVerts := by
    intro s hs
    by_cases h0 : (neighbors D.center s ∩ pureShellSites D).card = 0
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hs, fun t ht hadj => ?_⟩
      have hmem : t ∈ neighbors D.center s ∩ pureShellSites D :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, ht⟩
      rw [Finset.card_eq_zero] at h0; rw [h0] at hmem; exact Finset.notMem_empty t hmem
    · apply Finset.mem_union_right
      have h1 : (neighbors D.center s ∩ pureShellSites D).card = 1 := by
        have := (hNoP3 s hs).1; omega
      obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp h1
      have ht_mem : t ∈ neighbors D.center s ∩ pureShellSites D := by rw [ht_eq]; simp
      obtain ⟨hst_n, ht_p⟩ := Finset.mem_inter.mp ht_mem
      have hadj : VoronoiAdjacent D.center s t := mem_neighbors.mp hst_n
      have ht_only := (hNoP3 s hs).2 t ht_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨{s, t}, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      exact ⟨(pair_mem_voronoiEdges_iff D.center s t).mpr hadj, s, t, hs, ht_p, hadj.1, rfl, ht_eq, ht_only⟩
  have hdisj : Disjoint (singlePocketSites D) dblVerts := by
    rw [Finset.disjoint_left]
    intro x hxs hxd
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hxd
    obtain ⟨heEdge, s₁, s₂, hs₁, hs₂, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj := (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp heEdge
    have hno := (Finset.mem_filter.mp hxs).2
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact hno s₂ hs₂ hadj
    · exact hno s₁ hs₁ hadj.symm
  have hdbl_card : dblVerts.card ≤ 2 * doublePocketCount D := by
    calc dblVerts.card ≤ ∑ e ∈ doublePocketEdges D, e.card := Finset.card_biUnion_le
      _ = ∑ _e ∈ doublePocketEdges D, 2 := Finset.sum_congr rfl fun e he =>
          ((mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1
      _ = 2 * doublePocketCount D := by simp [doublePocketCount, Nat.mul_comm]
  have hge := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hge
  change _ ≤ singlePocketCount D + dblVerts.card at hge
  omega

/-! #### Section 8D: Universal Short-Chord Lemma, Quad-Cap Telescope, `b18E21A1D13`,
`open_chain` `Lemma 2A`, `singlePocket` Fan Positivity, `d = 1` Nonclean, and `m = 29` Unified Export -/

/-- **Universal Short-Chord Bound on `D`**: any 2-edge boundary cap `O_a - s - O_{a+L}`
with `1 ≤ L ≤ 7` AUTOMATICALLY satisfies `chainPolarSpan D L a < 2 * arcsin (2 / M_0)`. -/
theorem chainPolarSpan_lt_two_arcsin_two_div_M0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} {a : Fin D.B} {L : ℕ}
    (hL1 : 1 ≤ L) (hL7 : L ≤ 7)
    (hsa : VoronoiAdjacent D.center s (D.boundary.owner a))
    (hsb : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D L a))) :
    chainPolarSpan D L a < 2 * Real.arcsin (2 / M0) := by
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hLB : L < D.B := by
    have h15 : 15 ≤ D.B := by
      rcases hT.2.2.1 with hm | hm
      · have hB := hT.2.2.2.1 hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with h | h | h <;> omega
      · have hB := hT.2.2.2.2 hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with h | h | h | h | h <;> omega
    omega
  set d := chainPolarSpan D L a
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_lt_pi : d < Real.pi := by
    have hub : d ≤ (L : ℝ) * (2 * Real.arcsin upperRadius) := by
      calc d = ∑ j : Fin L, scaledPolarGap D (ownerStep D j.val a) := rfl
        _ ≤ ∑ _j : Fin L, (2 * Real.arcsin upperRadius) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hb3 := (lemma_B3_scaled D hT.1 (ownerStep D j.val a)).2
              have h1 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D j.val a)).2
              have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next (ownerStep D j.val a))).2
              rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
        _ = (L : ℝ) * (2 * Real.arcsin upperRadius) := by simp
    have h14 : 14 * alpha30Iv.hi < piLo := by
      have hchk := checkB18E2A1_ok
      unfold checkB18E2A1Bool at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk.1.1.1.1
    have h14R : 14 * Real.arcsin upperRadius < Real.pi := by
      have hlt : ((14 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (piLo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr h14) S_pos_real
      push_cast at hlt; rw [mul_div_assoc] at hlt
      have h14a : 14 * Real.arcsin upperRadius ≤ 14 * ((alpha30Iv.hi : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left alpha30Iv_contains.2 (by norm_num)
      have hpiLo : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
      linarith only [h14a, hlt, hpiLo]
    have hL7R : (L : ℝ) ≤ 7 := by exact_mod_cast hL7
    have ha_pos : 0 < Real.arcsin upperRadius := Real.arcsin_pos.mpr upperRadius_pos
    have hLmul : (L : ℝ) * (2 * Real.arcsin upperRadius) ≤ 7 * (2 * Real.arcsin upperRadius) :=
      mul_le_mul_of_nonneg_right hL7R (by linarith only [ha_pos])
    linarith only [hub, hLmul, h14R]
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := L) hLB.le
  set p := scaledCenter D (D.boundary.owner a)
  set q := scaledCenter D (D.boundary.owner (ownerStep D L a))
  have hang : angle p q = d := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith only [hd_lt_pi])] at h; exact h
  have hsq_lt : sqDist p q < 16 * upperRadius ^ 2 :=
    scaled_two_step_sqDist_lt D hT.1 hsa.symm hsb
  have hsq_eq := sqDist_div_U_sq_eq_chordSq p q
  rw [hang] at hsq_eq; unfold chordSq at hsq_eq
  have hi := (lemma_B1_radial_band D hT.1 a).1
  have hj := (lemma_B1_radial_band D hT.1 (ownerStep D L a)).1
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hM2 : M0 ^ 2 < scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (ownerStep D L a)) := by
    rw [_root_.sq]; exact mul_lt_mul hi hj.le hM0_pos (by linarith)
  have hdiv16 : sqDist p q / upperRadius ^ 2 < 16 :=
    (div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)).mpr hsq_lt
  have hsin_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (d / 2) < 2 / M0 := by
    rw [lt_div_iff₀ hM0_pos]
    have hsq4 : (Real.sin (d / 2) * M0) ^ 2 < 2 ^ 2 := by
      have h1 : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤
          4 * (scaledNormRadius D (D.boundary.owner a) * scaledNormRadius D (D.boundary.owner (ownerStep D L a))) *
            Real.sin (d / 2) ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hM2]) (sq_nonneg _)
      have h2 : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 < 16 := by
        rw [hsq_eq] at hdiv16
        have h1' : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤
            4 * (length p / upperRadius) * (length q / upperRadius) * Real.sin (d / 2) ^ 2 := by
          unfold scaledNormRadius at h1; dsimp only [p, q]; linarith only [h1]
        have hsqnn := sq_nonneg (length p / upperRadius - length q / upperRadius)
        linarith only [h1', hdiv16, hsqnn]
      have h3 : (Real.sin (d / 2) * M0) ^ 2 = M0 ^ 2 * Real.sin (d / 2) ^ 2 := by ring
      linarith
    have hnn : 0 ≤ Real.sin (d / 2) * M0 := mul_nonneg hsin_nn hM0_pos.le
    nlinarith
  have h2M_le1 : 2 / M0 ≤ 1 := by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]
  have has := Real.arcsin_lt_arcsin (by linarith) hsin_lt h2M_le1
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at has
  linarith

/-- Exact sector-minus-2-faces telescope and chord-span bound for ANY quadrilateral `OOO`
cap `k` (`isQuadCap D k`): yields the start boundary index `qStart: Fin D.B` and the
`2` distinct `OOO` faces `qF1, qF2` whose `3` owned edges `{qStart, next qStart, step 2 qStart}`
lie inside `oooBoundaryEdges D`, whose vertices lie inside `BoundarySites D`, whose
polar span satisfies `dQuad ≤ 2 * arcsin (1 / M_0)`, and whose net cross area satisfies
`(1/2) M_0² sin dQuad ≤ (∑ j: Fin 3, scaledSectorArea - scaledFaceArea qF1 - scaledFaceArea qF2) / U²`. -/
theorem quadCap_sector_telescope_and_bound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : isQuadCap D k) :
    ∃ (qStart : Fin D.B) (qF1 qF2 : D.Face),
      qF1 ≠ qF2 ∧
      qF1.val ⊆ BoundarySites D ∧ qF2.val ⊆ BoundarySites D ∧
      (∀ j : Fin 3, ownerStep D j.val qStart ∈ oooBoundaryEdges D) ∧
      chainPolarSpan D 3 qStart ≤ 2 * Real.arcsin (1 / M0) ∧
      (1 / 2) * M0 ^ 2 * Real.sin (chainPolarSpan D 3 qStart) ≤
        ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
          scaledFaceArea D qF1 - scaledFaceArea D qF2) / upperRadius ^ 2 := by
  have hU := hT.1
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have howner_step (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
    induction t with
    | zero => simp [ownerStep, boundaryShift_zero]
    | succ m ih =>
      unfold ownerStep; rw [Function.iterate_succ_apply']
      change D.boundary.next (ownerStep D m x) = _; rw [ih, ← boundaryShift_one, boundaryShift_add]
  have h_core (qStart : Fin D.B) (qF1 qF2 : D.Face)
      (hne : qF1 ≠ qF2) (hsub1 : qF1.val ⊆ BoundarySites D) (hsub2 : qF2.val ⊆ BoundarySites D)
      (hooo : ∀ j : Fin 3, ownerStep D j.val qStart ∈ oooBoundaryEdges D)
      (htel : (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
          scaledFaceArea D qF1 - scaledFaceArea D qF2 =
          cross (scaledCenter D (D.boundary.owner qStart))
            (scaledCenter D (D.boundary.owner (ownerStep D 3 qStart))) / 2)
      (hadj : VoronoiAdjacent D.center (D.boundary.owner qStart)
        (D.boundary.owner (ownerStep D 3 qStart))) :
      ∃ (qS : Fin D.B) (f1 f2 : D.Face),
        f1 ≠ f2 ∧ f1.val ⊆ BoundarySites D ∧ f2.val ⊆ BoundarySites D ∧
        (∀ j : Fin 3, ownerStep D j.val qS ∈ oooBoundaryEdges D) ∧
        chainPolarSpan D 3 qS ≤ 2 * Real.arcsin (1 / M0) ∧
        (1 / 2) * M0 ^ 2 * Real.sin (chainPolarSpan D 3 qS) ≤
          ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qS)) -
            scaledFaceArea D f1 - scaledFaceArea D f2) / upperRadius ^ 2 := by
    refine ⟨qStart, qF1, qF2, hne, hsub1, hsub2, hooo, ?_, ?_⟩
    · have hch := chainPolarSpan_angle_identity D hU qStart (r := 3) (by omega)
      have hd_lt_pi : chainPolarSpan D 3 qStart < Real.pi := by
        have hub : chainPolarSpan D 3 qStart ≤ 3 * (2 * Real.arcsin upperRadius) := by
          calc chainPolarSpan D 3 qStart = ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val qStart) := rfl
            _ ≤ ∑ _j : Fin 3, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                have hb3 := (lemma_B3_scaled D hU (ownerStep D j.val qStart)).2
                have h1 := (scaledFootprintHalfAngle_mem D hU (ownerStep D j.val qStart)).2
                have h2 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next (ownerStep D j.val qStart))).2
                rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
            _ = 3 * (2 * Real.arcsin upperRadius) := by simp
        have ha_lt : Real.arcsin upperRadius < 1 / 4 := by
          have hlt : 4 * alpha30Iv.hi < S := by
            have hchk := checkB18E2A1_ok; unfold checkB18E2A1Bool at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.1.2
          have hdiv : ((4 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
          push_cast at hdiv; rw [div_self S_ne_zero_real, mul_div_assoc] at hdiv
          linarith only [alpha30Iv_contains.2, hdiv]
        linarith only [hub, ha_lt, Real.pi_gt_three]
      have hang := hch.2.2.2.2
      rw [min_eq_left (by linarith only [hd_lt_pi])] at hang
      rw [← hang]
      exact (oo_chord_angle_lt_beta0 D hU hadj).le
    · rw [htel]
      have hch := chainPolarSpan_angle_identity D hU qStart (r := 3) (by omega)
      have hcr := hch.2.2.2.1
      have hr1 := (lemma_B1_radial_band D hU qStart).1
      have hr2 := (lemma_B1_radial_band D hU (ownerStep D 3 qStart)).1
      have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
      have hsin_nn : 0 ≤ Real.sin (chainPolarSpan D 3 qStart) := by
        have hd_pos : 0 < chainPolarSpan D 3 qStart := Finset.sum_pos
          (fun _ _ => (lemma_B4_ccw_order D hU).2.2.1 _) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
        have hd_lt_pi : chainPolarSpan D 3 qStart < Real.pi := by
          have hub : chainPolarSpan D 3 qStart ≤ 3 * (2 * Real.arcsin upperRadius) := by
            calc chainPolarSpan D 3 qStart = ∑ j : Fin 3, scaledPolarGap D (ownerStep D j.val qStart) := rfl
              _ ≤ ∑ _j : Fin 3, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => by
                  have hb3 := (lemma_B3_scaled D hU (ownerStep D j.val qStart)).2
                  have h1 := (scaledFootprintHalfAngle_mem D hU (ownerStep D j.val qStart)).2
                  have h2 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next (ownerStep D j.val qStart))).2
                  rw [alphaMax_Q0_eq] at h1 h2; linarith only [hb3, h1, h2]
              _ = 3 * (2 * Real.arcsin upperRadius) := by simp
          have ha_lt : Real.arcsin upperRadius < 1 / 4 := by
            have hlt : 4 * alpha30Iv.hi < S := by
              have hchk := checkB18E2A1_ok; unfold checkB18E2A1Bool at hchk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.1.2
            have hdiv : ((4 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
            push_cast at hdiv; rw [div_self S_ne_zero_real, mul_div_assoc] at hdiv
            linarith only [alpha30Iv_contains.2, hdiv]
          linarith only [hub, ha_lt, Real.pi_gt_three]
        exact Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le hd_lt_pi.le
      have hcr_div : cross (scaledCenter D (D.boundary.owner qStart))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 qStart))) / 2 / upperRadius ^ 2 =
          (1 / 2) * scaledNormRadius D (D.boundary.owner qStart) *
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 qStart)) *
          Real.sin (chainPolarSpan D 3 qStart) := by
        rw [hcr]; unfold scaledNormRadius; field_simp [upperRadius_pos.ne']
      rw [hcr_div]
      have hM2 : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner qStart) *
          scaledNormRadius D (D.boundary.owner (ownerStep D 3 qStart)) := by
        nlinarith only [hr1, hr2, hM0_pos]
      nlinarith only [hM2, hsin_nn]
  have hfive_distinct (x : Fin D.B) :
      boundaryPrev D (boundaryPrev D x) ≠ boundaryPrev D x ∧
      boundaryPrev D (boundaryPrev D x) ≠ x ∧
      boundaryPrev D (boundaryPrev D x) ≠ D.boundary.next x ∧
      boundaryPrev D x ≠ x ∧
      boundaryPrev D x ≠ D.boundary.next x ∧
      boundaryPrev D x ≠ boundaryShift D x 2 ∧
      x ≠ D.boundary.next x ∧
      x ≠ boundaryShift D x 2 ∧
      D.boundary.next x ≠ boundaryShift D x 2 := by
    let p2 := boundaryPrev D (boundaryPrev D x)
    have heq0 : boundaryPrev D (boundaryPrev D x) = boundaryShift D p2 0 := (boundaryShift_zero D p2).symm
    have heq1 : boundaryPrev D x = boundaryShift D p2 1 := by rw [boundaryShift_one, boundaryNext_prev]
    have heq2 : x = boundaryShift D p2 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add, boundaryShift_one, boundaryShift_one, boundaryNext_prev, boundaryNext_prev]
    have heq3 : D.boundary.next x = boundaryShift D p2 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, ← boundaryShift_add, ← heq2, boundaryShift_one]
    have heq4 : boundaryShift D x 2 = boundaryShift D p2 4 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, ← boundaryShift_add, ← heq2]
    have hne (i j : ℕ) (hi : i < D.B) (hj : j < D.B) (hij : i ≠ j) :
        boundaryShift D p2 i ≠ boundaryShift D p2 j := fun h => hij ((boundaryShift_eq_iff D p2 hi hj).mp h)
    rw [heq0, heq1, heq4, heq3, heq2]
    exact ⟨hne 0 1 (by omega) (by omega) (by decide),
      hne 0 2 (by omega) (by omega) (by decide),
      hne 0 3 (by omega) (by omega) (by decide),
      hne 1 2 (by omega) (by omega) (by decide),
      hne 1 3 (by omega) (by omega) (by decide),
      hne 1 4 (by omega) (by omega) (by decide),
      hne 2 3 (by omega) (by omega) (by decide),
      hne 2 4 (by omega) (by omega) (by decide),
      hne 3 4 (by omega) (by omega) (by decide)⟩
  -- Helper: positive-oriented cross area of any boundary face `{O_a, O_b, O_c}` containing directed edge `(O_a, O_b)`.
  have hface_cross_of_dir (f : D.Face) (a b c : Fin D.B)
      (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
      (hv : f.val = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c})
      (hdir : (D.boundary.owner a, D.boundary.owner b) ∈ directedEdges (positiveTriangle f)) :
      scaledFaceArea D f =
        (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) +
         cross (scaledCenter D (D.boundary.owner b)) (scaledCenter D (D.boundary.owner c)) +
         cross (scaledCenter D (D.boundary.owner c)) (scaledCenter D (D.boundary.owner a))) / 2 := by
    have harea := scaledFaceArea_eq_half_abs_orient D hU f
      (D.owner_injective.ne hab) (D.owner_injective.ne hca) (D.owner_injective.ne hcb)
      (by rw [hv]; simp) (by rw [hv]; simp) (by rw [hv]; simp)
    have hpos_or : 0 < orient (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner b)) (scaledCenter D (D.boundary.owner c)) := by
      let t := positiveTriangle f
      have htp := positiveTriangle_positive D.normalizedCover f
      have htv : t.vertices = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} :=
        (positiveTriangle_vertices f).trans hv
      have hsc_or : orient (scaledCenter D (D.boundary.owner a))
          (scaledCenter D (D.boundary.owner b)) (scaledCenter D (D.boundary.owner c)) =
          scaleFactor D.rho ^ 2 * orient (D.center (D.boundary.owner a))
            (D.center (D.boundary.owner b)) (D.center (D.boundary.owner c)) := by
        simp only [scaledCenter, orient, cross, vsub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsc_or]
      apply mul_pos (sq_pos_of_pos (scaleFactor_pos_lt_one D.radius_nonneg hU).1)
      simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
      have hmemc : D.boundary.owner c ∈ t.vertices := by rw [htv]; simp
      simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices, Finset.mem_insert,
        Finset.mem_singleton] at hmemc
      rcases hdir with ⟨ha, hb'⟩ | ⟨hb', hc⟩ | ⟨hc, ha⟩
      · rcases hmemc with h | h | h
        · exact (D.owner_injective.ne hca (h.trans ha.symm)).elim
        · exact (D.owner_injective.ne hcb (h.trans hb'.symm)).elim
        · rw [ha, hb', h]; exact htp
      · rcases hmemc with h | h | h
        · have heq : orient (D.center t.a) (D.center t.b) (D.center t.c) =
              orient (D.center t.b) (D.center t.c) (D.center t.a) := by dsimp [orient, cross, vsub]; ring
          rw [heq] at htp; rw [hb', hc, h]; exact htp
        · exact (D.owner_injective.ne hca (h.trans hb'.symm)).elim
        · exact (D.owner_injective.ne hcb (h.trans hc.symm)).elim
      · rcases hmemc with h | h | h
        · exact (D.owner_injective.ne hcb (h.trans ha.symm)).elim
        · have heq : orient (D.center t.a) (D.center t.b) (D.center t.c) =
              orient (D.center t.c) (D.center t.a) (D.center t.b) := by dsimp [orient, cross, vsub]; ring
          rw [heq] at htp; rw [hc, ha, h]; exact htp
        · exact (D.owner_injective.ne hca (h.trans hc.symm)).elim
    rw [harea, abs_of_pos hpos_or]; dsimp [orient, cross, vsub]; ring
  rcases hk with hf | hb
  · -- Forward quad cap: `qStart = prev k`, edges `{prev k, k, next k}`, faces `boundaryEdgeFace k` and `boundaryEdgeFace (next k)`.
    let qStart := boundaryPrev D k
    let f1 := boundaryEdgeFace D k
    let f2 := boundaryEdgeFace D (D.boundary.next k)
    have hs0 : ownerStep D 0 qStart = boundaryPrev D k := rfl
    have hs1 : ownerStep D 1 qStart = k := by simp [ownerStep, qStart, boundaryNext_prev]
    have hs2 : ownerStep D 2 qStart = D.boundary.next k := by
      change D.boundary.next (ownerStep D 1 qStart) = D.boundary.next k
      exact congrArg D.boundary.next hs1
    have hs3 : ownerStep D 3 qStart = boundaryShift D k 2 := by
      rw [howner_step, show (3 : ℕ) = 1 + 2 from rfl, ← boundaryShift_add, boundaryShift_one, boundaryNext_prev]
    have hd := hfive_distinct k
    have hf1_val := rawOOOEars_face_val D hf.1
    have hf2_val := forwardQuadCap_face_val D hf
    have hne : f1 ≠ f2 := by
      intro h
      have hmem : D.boundary.owner (boundaryShift D k 2) ∈ f1.val := by rw [h, hf2_val]; simp
      rw [hf1_val] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1
      · exact hd.2.2.2.2.2.1 (D.owner_injective h1).symm
      · exact hd.2.2.2.2.2.2.2.1 (D.owner_injective h1).symm
      · exact hd.2.2.2.2.2.2.2.2 (D.owner_injective h1).symm
    have hsub1 : f1.val ⊆ BoundarySites D := by
      rw [hf1_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hsub2 : f2.val ⊆ BoundarySites D := by
      rw [hf2_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hooo : ∀ j : Fin 3, ownerStep D j.val qStart ∈ oooBoundaryEdges D := by
      intro j
      apply earOwnedEdges_subset_ooo D hf.1
      unfold earOwnedEdges; rw [ite_eq_left hf]
      fin_cases j
      · simp [hs0]
      · simp [hs1]
      · simp [hs2]
    have htel_ear := raw_ear_sector_telescope D hU hf.1
    have hnk2 : D.boundary.next (D.boundary.next k) = boundaryShift D k 2 := by
      rw [← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
    have hdir_f2 : (D.boundary.owner (D.boundary.next k), D.boundary.owner (boundaryShift D k 2)) ∈
        directedEdges (positiveTriangle f2) := by
      have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
        D.boundary D.normalizedCover D.rho_half (D.boundary.next k) f2
        (by rw [hf2_val]; simp) (by rw [hnk2, hf2_val]; simp)
      rwa [hnk2] at h
    have hf2_val' : f2.val = {D.boundary.owner (D.boundary.next k), D.boundary.owner (boundaryShift D k 2),
        D.boundary.owner (boundaryPrev D k)} := by
      rw [hf2_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hf2_area := hface_cross_of_dir f2 (D.boundary.next k) (boundaryShift D k 2) (boundaryPrev D k)
      hd.2.2.2.2.2.2.2.2 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hf2_val' hdir_f2
    have htel : (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
        scaledFaceArea D f1 - scaledFaceArea D f2 =
        cross (scaledCenter D (D.boundary.owner qStart))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 qStart))) / 2 := by
      rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hs0, hs1, hs2, hs3]
      have hsec2 : scaledSectorArea D (D.boundary.next k) =
          cross (scaledCenter D (D.boundary.owner (D.boundary.next k)))
            (scaledCenter D (D.boundary.owner (boundaryShift D k 2))) / 2 := by
        rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross, hnk2]
      have hswap_cr : cross (scaledCenter D (D.boundary.owner (boundaryShift D k 2)))
          (scaledCenter D (D.boundary.owner (boundaryPrev D k))) =
          -cross (scaledCenter D (D.boundary.owner (boundaryPrev D k)))
            (scaledCenter D (D.boundary.owner (boundaryShift D k 2))) := by dsimp [cross]; ring
      dsimp only [qStart, f1, f2] at htel_ear hf2_area ⊢
      linarith only [htel_ear, hf2_area, hsec2, hswap_cr]
    have hadj : VoronoiAdjacent D.center (D.boundary.owner qStart) (D.boundary.owner (ownerStep D 3 qStart)) := by
      rw [hs3]
      exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f2 (D.owner_injective.ne hd.2.2.2.2.2.1)
        (by dsimp only [qStart]; rw [hf2_val]; simp) (by rw [hf2_val]; simp)
    exact h_core qStart f1 f2 hne hsub1 hsub2 hooo htel hadj
  · -- Backward quad cap: `qStart = prev (prev k)`, edges `{prev(prev k), prev k, k}`, faces `boundaryEdgeFace (prev(prev k))` and `boundaryEdgeFace k`.
    let qStart := boundaryPrev D (boundaryPrev D k)
    let f1 := boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))
    let f2 := boundaryEdgeFace D k
    have hs0 : ownerStep D 0 qStart = boundaryPrev D (boundaryPrev D k) := rfl
    have hs1 : ownerStep D 1 qStart = boundaryPrev D k := by simp [ownerStep, qStart, boundaryNext_prev]
    have hs2 : ownerStep D 2 qStart = k := by
      change D.boundary.next (ownerStep D 1 qStart) = k
      rw [hs1, boundaryNext_prev]
    have hs3 : ownerStep D 3 qStart = D.boundary.next k := by
      change D.boundary.next (ownerStep D 2 qStart) = D.boundary.next k
      exact congrArg D.boundary.next hs2
    have hd := hfive_distinct k
    have hf1_val := backwardQuadCap_face_val D hb
    have hf2_val := rawOOOEars_face_val D hb.1
    have hne : f1 ≠ f2 := by
      intro h
      have hmem : D.boundary.owner (boundaryPrev D (boundaryPrev D k)) ∈ f2.val := by rw [← h, hf1_val]; simp
      rw [hf2_val] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1
      · exact hd.1 (D.owner_injective h1)
      · exact hd.2.1 (D.owner_injective h1)
      · exact hd.2.2.1 (D.owner_injective h1)
    have hsub1 : f1.val ⊆ BoundarySites D := by
      rw [hf1_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hsub2 : f2.val ⊆ BoundarySites D := by
      rw [hf2_val]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
    have hooo : ∀ j : Fin 3, ownerStep D j.val qStart ∈ oooBoundaryEdges D := by
      intro j
      fin_cases j
      · rw [hs0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub1 (boundaryEdgeApex_spec D _).1⟩
      · rw [hs1]; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        have hmem := (boundaryEdgeApex_spec D (boundaryPrev D k)).1
        rw [hb.1] at hmem; exact hsub2 hmem
      · rw [hs2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub2 (boundaryEdgeApex_spec D _).1⟩
    have htel_ear := raw_ear_sector_telescope D hU hb.1
    have hdir_f1 : (D.boundary.owner (boundaryPrev D (boundaryPrev D k)),
        D.boundary.owner (boundaryPrev D k)) ∈ directedEdges (positiveTriangle f1) := by
      have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed
        D.boundary D.normalizedCover D.rho_half (boundaryPrev D (boundaryPrev D k)) f1
        (by rw [hf1_val]; simp) (by rw [boundaryNext_prev, hf1_val]; simp)
      rwa [boundaryNext_prev] at h
    have hf1_area := hface_cross_of_dir f1 (boundaryPrev D (boundaryPrev D k)) (boundaryPrev D k)
      (D.boundary.next k) hd.1 hd.2.2.1.symm hd.2.2.2.2.1.symm hf1_val hdir_f1
    have htel : (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
        scaledFaceArea D f1 - scaledFaceArea D f2 =
        cross (scaledCenter D (D.boundary.owner qStart))
          (scaledCenter D (D.boundary.owner (ownerStep D 3 qStart))) / 2 := by
      rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hs0, hs1, hs2, hs3]
      have hsec0 : scaledSectorArea D (boundaryPrev D (boundaryPrev D k)) =
          cross (scaledCenter D (D.boundary.owner (boundaryPrev D (boundaryPrev D k))))
            (scaledCenter D (D.boundary.owner (boundaryPrev D k))) / 2 := by
        rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross, boundaryNext_prev]
      have hswap_cr : cross (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner (boundaryPrev D (boundaryPrev D k)))) =
          -cross (scaledCenter D (D.boundary.owner (boundaryPrev D (boundaryPrev D k))))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by dsimp [cross]; ring
      dsimp only [qStart, f1, f2] at htel_ear hf1_area ⊢
      linarith only [htel_ear, hf1_area, hsec0, hswap_cr]
    have hadj : VoronoiAdjacent D.center (D.boundary.owner qStart) (D.boundary.owner (ownerStep D 3 qStart)) := by
      rw [hs3]
      exact DiskCovering.N30.Lower.Geometry.GraphTopology.adjacent_of_face D f1 (D.owner_injective.ne hd.2.2.1)
        (by dsimp only [qStart]; rw [hf1_val]; simp) (by rw [hf1_val]; simp)
    exact h_core qStart f1 f2 hne hsub1 hsub2 hooo htel hadj

/-- Clean geometric characterization of a contiguous attached-leaf fan on `D`:
a shell leaf `s ∈ attachedLeafSites D` with `sp = fanDegree D s` (`2 ≤ sp ≤ 4`) whose
`sp` `SOO` boundary edges form a single contiguous arc `ownerStep D j a` (`j: Fin sp`),
flanked by two distinct `SSO` faces `fL, fR` meeting its unique interior neighbor `p`
(which is adjacent to both endpoints `O_a` and `O_{a+sp}`!). -/
def HasContiguousAttachedLeaf (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  ∃ (s p : Fin D.m) (a : Fin D.B) (sp : ℕ) (fL fR : D.Face),
    s ∈ attachedLeafSites D ∧
    2 ≤ sp ∧ sp ≤ fanDegree D s ∧
    (∀ j : Fin sp, boundaryEdgeApex D (ownerStep D j.val a) = s) ∧
    VoronoiAdjacent D.center p (D.boundary.owner a) ∧
    VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D sp a)) ∧
    fL ≠ fR ∧ s ∈ fL.val ∧ s ∈ fR.val ∧
    (∀ j : Fin sp, fL ≠ boundaryEdgeFace D (ownerStep D j.val a)) ∧
    (∀ j : Fin sp, fR ≠ boundaryEdgeFace D (ownerStep D j.val a)) ∧
    scaledFaceArea D fL = orient (scaledCenter D s) (scaledCenter D p)
      (scaledCenter D (D.boundary.owner a)) / 2 ∧
    scaledFaceArea D fR = orient (scaledCenter D s)
      (scaledCenter D (D.boundary.owner (ownerStep D sp a))) (scaledCenter D p) / 2

/-- **Direct `B = 18, e_2 = 1, a = 1` (`b18E21A1D13`) Exclusion Directly on `D`**:
discharges ALL feasible leaf spans `sp ∈ {2, 3, 4}` (`sp ≤ 4` is AUTOMATIC from
`unconditional_maxFanDegree_le_gReqByB`, short chord `d_leaf < 2 arcsin(2/M_0)` is
AUTOMATIC from `chainPolarSpan_lt_two_arcsin_two_div_M0`, and disjointness of the
quad cap's `3` `OOO` edges / `2` `OOO` faces from the leaf's `sp` `SOO` edges / `sp + 2`
incident faces is 100% AUTOMATIC!) via `checkB18E2A1_ok`. -/
theorem b18_e2_1_a_1_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18)
    (he2 : 1 ≤ quadCapCount D) (hLeaf : HasContiguousAttachedLeaf D) : False := by
  obtain ⟨kQuad, hkQuad_mem⟩ := Finset.card_pos.mp (show 0 < (quadCapIndices D).card from he2)
  have hkQuad : isQuadCap D kQuad := (Finset.mem_filter.mp hkQuad_mem).2
  obtain ⟨qStart, qF1, qF2, hqF_ne, hqF1_sub, hqF2_sub, hq_ooo, hq_le_b0, hq_area_lb⟩ :=
    quadCap_sector_telescope_and_bound D hT hkQuad
  obtain ⟨s, p, a, sp, fL, fR, hs_leaf, hsp2, hsp_le_fan, hall, hpa, hpb,
    hfLR_ne, hs_fL, hs_fR, hfL_ne_fan, hfR_ne_fan, hfL_area, hfR_area⟩ := hLeaf
  have hs_shell : s ∈ ShellSites D := (Finset.mem_filter.mp hs_leaf).1
  have hsp_le4 : sp ≤ 4 := by
    have hmax := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
    have hfan := fanDegree_le_maxFanDegree D hs_shell
    rw [hB18] at hmax; simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB] at hmax
    omega
  have hshort : chainPolarSpan D sp a < 2 * Real.arcsin (2 / M0) :=
    chainPolarSpan_lt_two_arcsin_two_div_M0 D hT (by omega) (by omega) hpa hpb
  have howner_step (t : ℕ) (x : Fin D.B) : ownerStep D t x = boundaryShift D x t := by
    induction t with
    | zero => simp [ownerStep, boundaryShift_zero]
    | succ m ih =>
      unfold ownerStep; rw [Function.iterate_succ_apply']
      change D.boundary.next (ownerStep D m x) = _; rw [ih, ← boundaryShift_one, boundaryShift_add]
  have hinjE (r : ℕ) (hr : r < D.B) (x : Fin D.B) :
      Set.InjOn (fun j : Fin r => ownerStep D j.val x) (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) := by
    intro i _ j _ h; simp only [howner_step] at h
    exact Fin.ext ((boundaryShift_eq_iff D x (i.isLt.trans hr) (j.isLt.trans hr)).mp h)
  let quadE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin 3 => ownerStep D j.val qStart)
  let fanE : Finset (Fin D.B) := Finset.univ.image (fun j : Fin sp => ownerStep D j.val a)
  let remE : Finset (Fin D.B) := Finset.univ \ (quadE ∪ fanE)
  -- Automatic disjointness of `quadE` (`OOO` edges) and `fanE` (`SOO` edges with apex `s ∈ ShellSites`).
  have hdisjE : Disjoint quadE fanE := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨j2, _, h2⟩ := Finset.mem_image.mp he2
    have hooo := (Finset.mem_filter.mp (hq_ooo j1)).2
    have hapex : boundaryEdgeApex D (ownerStep D j1.val qStart) = s := by rw [← h2]; exact hall j2
    exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hapex ▸ hooo) hs_shell
  have hquadE_card : quadE.card = 3 := by
    rw [Finset.card_image_of_injOn (hinjE 3 (by omega) qStart), Finset.card_univ, Fintype.card_fin]
  have hfanE_card : fanE.card = sp := by
    rw [Finset.card_image_of_injOn (hinjE sp (by omega) a), Finset.card_univ, Fintype.card_fin]
  have hremE_card : remE.card = 18 - 3 - sp := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (quadE ∪ fanE))
    rw [Finset.card_union_of_disjoint hdisjE, hquadE_card, hfanE_card, Finset.card_univ, Fintype.card_fin] at h
    change remE.card + (3 + sp) = D.B at h
    omega
  -- Automatic disjointness of the `2` `OOO` quad faces and `sp + 2` leaf faces (`s ∈ f.val`).
  let fanF : Finset D.Face := Finset.univ.image (fun j : Fin sp => boundaryEdgeFace D (ownerStep D j.val a))
  have hinjF : Function.Injective (fun j : Fin sp => boundaryEdgeFace D (ownerStep D j.val a)) := by
    intro i j h
    dsimp only at h
    have h1 : (boundaryEdgeFace D (ownerStep D i.val a)).val ∩ BoundarySites D =
        {D.boundary.owner (ownerStep D i.val a), D.boundary.owner (D.boundary.next (ownerStep D i.val a))} := by
      rw [boundaryEdgeFace_val D, hall i]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hs_shell).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
        · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
    have h2 : (boundaryEdgeFace D (ownerStep D j.val a)).val ∩ BoundarySites D =
        {D.boundary.owner (ownerStep D j.val a), D.boundary.owner (D.boundary.next (ownerStep D j.val a))} := by
      rw [boundaryEdgeFace_val D, hall j]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hb hs_shell).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
        · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
    have hpair : ({D.boundary.owner (ownerStep D i.val a), D.boundary.owner (D.boundary.next (ownerStep D i.val a))} : Finset (Fin D.m)) =
        {D.boundary.owner (ownerStep D j.val a), D.boundary.owner (D.boundary.next (ownerStep D j.val a))} := by
      rw [← h1, ← h2, h]
    have hmem : D.boundary.owner (ownerStep D i.val a) ∈
        ({D.boundary.owner (ownerStep D j.val a), D.boundary.owner (D.boundary.next (ownerStep D j.val a))} : Finset (Fin D.m)) := by
      rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm | hm
    · exact hinjE sp (by omega) a (Finset.mem_univ _) (Finset.mem_univ _) (D.owner_injective hm)
    · exfalso
      have hi1 := D.owner_injective hm
      have hmem2 : D.boundary.owner (D.boundary.next (ownerStep D i.val a)) ∈
          ({D.boundary.owner (ownerStep D j.val a), D.boundary.owner (D.boundary.next (ownerStep D j.val a))} : Finset (Fin D.m)) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with hm2 | hm2
      · have h2s : boundaryShift D (ownerStep D j.val a) 2 = boundaryShift D (ownerStep D j.val a) 0 := by
          rw [boundaryShift_two, ← hi1, D.owner_injective hm2, boundaryShift_zero]
        exact (by decide : 2 ≠ 0) ((boundaryShift_eq_iff D _ (by omega) (by omega)).mp h2s)
      · exact D.boundary.neighbor_labels_ne (show 2 ≤ D.boundary.count by change 2 ≤ D.B; omega)
          (ownerStep D i.val a) (by rw [hm2, ← hi1])
  let leafF : Finset D.Face := insert fL (insert fR fanF)
  let quadF : Finset D.Face := {qF1, qF2}
  have hfL_nmem : fL ∉ insert fR fanF := by
    simp only [Finset.mem_insert, fanF, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hfLR_ne, fun j h => hfL_ne_fan j h.symm⟩
  have hfR_nmem : fR ∉ fanF := by
    simp only [fanF, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j h => hfR_ne_fan j h.symm
  have hleafF_card : leafF.card = sp + 2 := by
    rw [Finset.card_insert_of_notMem hfL_nmem, Finset.card_insert_of_notMem hfR_nmem,
      Finset.card_image_of_injective _ hinjF, Finset.card_univ, Fintype.card_fin]
  have hquadF_card : quadF.card = 2 := Finset.card_pair hqF_ne
  have hdisjF : Disjoint quadF leafF := by
    rw [Finset.disjoint_left]
    intro f hfq hfl
    have hsb : f.val ⊆ BoundarySites D := by
      simp only [quadF, Finset.mem_insert, Finset.mem_singleton] at hfq
      rcases hfq with rfl | rfl; exact hqF1_sub; exact hqF2_sub
    have hsf : s ∈ f.val := by
      simp only [leafF, fanF, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hfl
      rcases hfl with rfl | rfl | ⟨j, rfl⟩
      · exact hs_fL
      · exact hs_fR
      · rw [← hall j]; exact (boundaryEdgeApex_spec D _).1
    exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hsb hsf) hs_shell
  have hF_rem_card : (Finset.univ \ (quadF ∪ leafF) : Finset D.Face).card = 40 - 2 - (sp + 2) := by
    have hF_tot : Fintype.card D.Face = 40 := by
      have hf : (voronoiFaces D.base.center).card + D.B + 2 = 2 * D.m := face_count_euler D
      rw [Fintype.card_coe]; omega
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (quadF ∪ leafF))
    rw [Finset.card_union_of_disjoint hdisjF, hquadF_card, hleafF_card, Finset.card_univ, hF_tot] at h
    omega
  -- Global area conservation inequality on `D`:
  set dQuad : ℝ := chainPolarSpan D 3 qStart
  set dLeaf : ℝ := chainPolarSpan D sp a
  set capArea : ℝ := (cross (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D sp a))) / 2 -
    orient (scaledCenter D p) (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D sp a))) / 2) / upperRadius ^ 2
  have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea +
      (1 / 2) * M0 ^ 2 * Real.sin dQuad ≤ ((40 - 2 - (sp + 2) : ℕ) : ℝ) * A0 := by
    have htot : (∑ j : Fin D.B, scaledSectorArea D j) = ∑ f : D.Face, scaledFaceArea D f :=
      (lemma_B5_area_telescoping D).symm
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (quadE ∪ fanE) := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ (quadF ∪ leafF)) ∪ (quadF ∪ leafF) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have hsec_split : (∑ j : Fin D.B, scaledSectorArea D j) =
        (∑ j ∈ remE, scaledSectorArea D j) +
        (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) +
        (∑ j : Fin sp, scaledSectorArea D (ownerStep D j.val a)) := by
      conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE]
      rw [Finset.sum_image (fun x hx y hy h => hinjE 3 (by omega) qStart hx hy h),
        Finset.sum_image (fun x hx y hy h => hinjE sp (by omega) a hx hy h), add_assoc]
    have hface_split : (∑ f : D.Face, scaledFaceArea D f) =
        (∑ f ∈ Finset.univ \ (quadF ∪ leafF), scaledFaceArea D f) +
        (scaledFaceArea D qF1 + scaledFaceArea D qF2) +
        ((∑ j : Fin sp, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a))) +
          scaledFaceArea D fL + scaledFaceArea D fR) := by
      conv_lhs => rw [hpartF, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjF]
      rw [Finset.sum_pair hqF_ne, Finset.sum_insert hfL_nmem, Finset.sum_insert hfR_nmem,
        Finset.sum_image (fun x _ y _ h => hinjF h)]
      ring
    have hleaf_tel := leaf_cap_sector_face_telescope D hT.1 (by omega) (by omega) hall hfL_area hfR_area
    have hrem_A0 : (∑ f ∈ Finset.univ \ (quadF ∪ leafF), scaledFaceArea D f) / upperRadius ^ 2 ≤
        ((40 - 2 - (sp + 2) : ℕ) : ℝ) * A0 := by
      rw [Finset.sum_div]
      calc _ ≤ ∑ _f ∈ Finset.univ \ (quadF ∪ leafF), A0 :=
            Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hF_rem_card]
    have hdiv_eq : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea +
        ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
          scaledFaceArea D qF1 - scaledFaceArea D qF2) / upperRadius ^ 2 =
        (∑ f ∈ Finset.univ \ (quadF ∪ leafF), scaledFaceArea D f) / upperRadius ^ 2 := by
      dsimp only [capArea]; rw [← hleaf_tel]; rw [hsec_split, hface_split] at htot
      have hnum : (∑ j ∈ remE, scaledSectorArea D j) +
          ((∑ j : Fin sp, scaledSectorArea D (ownerStep D j.val a)) -
            ((∑ j : Fin sp, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a))) +
              scaledFaceArea D fL + scaledFaceArea D fR)) +
          ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
            scaledFaceArea D qF1 - scaledFaceArea D qF2) =
          ∑ f ∈ Finset.univ \ (quadF ∪ leafF), scaledFaceArea D f := by linarith only [htot]
      rw [← add_div, ← add_div, hnum]
    linarith only [hdiv_eq, hrem_A0, hq_area_lb]
  have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + dLeaf + dQuad = 2 * Real.pi := by
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (quadE ∪ fanE) := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    rw [hpartE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjE,
      Finset.sum_image (fun x hx y hy h => hinjE 3 (by omega) qStart hx hy h),
      Finset.sum_image (fun x hx y hy h => hinjE sp (by omega) a hx hy h)] at h2pi
    unfold dLeaf dQuad chainPolarSpan; linarith only [h2pi]
  -- Extract the matching certified row `(sp, dN, gN, gD) ∈ b18E2A1Rows` from `checkB18E2A1_ok`.
  have hrow_ex : ∃ (dN gN gD : Int), (sp, dN, gN, gD) ∈ b18E2A1Rows := by
    have : sp = 2 ∨ sp = 3 ∨ sp = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨779015043, 1, 1, by simp [b18E2A1Rows]⟩
    · exact ⟨1137236302, 1, 1, by simp [b18E2A1Rows]⟩
    · exact ⟨1160502267, 5, 1, by simp [b18E2A1Rows]⟩
  obtain ⟨dN, gN, gD, hrow_mem⟩ := hrow_ex
  have hrowOk := (by
    have hchk := checkB18E2A1_ok
    unfold checkB18E2A1Bool at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    exact hchk.2 (sp, dN, gN, gD) hrow_mem)
  dsimp only at hrowOk
  have hgD_pos : 0 < gD ∧ 0 < gN := by
    simp only [b18E2A1Rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow_mem
    rcases hrow_mem with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> omega
  set n : Nat := 18 - 3 - sp
  set fRem : Nat := 40 - 2 - (sp + 2)
  set dIv := FixedIv.ofFrac dN 1000000000
  set dlIv := FixedIv.divPosInt (FixedIv.sub (FixedIv.sub FixedIv.twoPi beta30Iv) dIv) (n : Int)
  set m2 := FixedIv.sq m30Iv
  cases hown : ownerFnIv q30Iv dlIv with
  | none => rw [hown] at hrowOk; simp only at hrowOk; cases hrowOk
  | some q4 =>
    rcases q4 with ⟨_, _, hvIv, hpIv⟩
    cases hev : (if sp == 2 then DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.psi2ValDerIv dIv else DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ellMValDerIv dIv) with
    | none => rw [hown, hev] at hrowOk; simp only at hrowOk; cases hrowOk
    | some vp =>
      rcases vp with ⟨evIv, epIv⟩
      rw [hown, hev] at hrowOk
      dsimp only at hrowOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrowOk
      rcases hrowOk with ⟨⟨⟨⟨⟨hdlLo, hdlHi⟩, hspDom⟩, hderivOk⟩, hceHalf⟩, hgapGt⟩
      set cLo : Int := min hpIv.lo epIv.lo
      set dV : ℝ := (dN : ℝ) / 1000000000
      set b0V : ℝ := 2 * Real.arcsin (1 / M0)
      set dlV : ℝ := (2 * Real.pi - b0V - dV) / (n : ℝ)
      have hdC : dIv.Contains dV := FixedIv.ofFrac_contains (by decide)
      have hdlC : dlIv.Contains dlV := by
        simpa only [Int.cast_natCast] using FixedIv.divPosInt_contains (by omega : (0 : Int) < (n : Int))
          (FixedIv.sub_contains (FixedIv.sub_contains FixedIv.twoPi_contains beta30Iv_contains) hdC)
      obtain ⟨_, _, hhvC, hhpC, _⟩ := ownerFnIv_sound hown hdlC
      have hdl_bounds : 0 < dlV ∧ dlV < 2 * Real.arcsin upperRadius :=
        ⟨lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hdlLo) S_pos_real) hdlC.1,
          fixedIv_lt_of_hi_lt_lo hdlC (scaleNat_contains 2 alpha30Iv_contains) hdlHi⟩
      clear hown
      -- Extract tangent lower bound `(capV, capD)` for the leaf cap (`sp = 2` via `psi2`, `sp ∈ {3, 4}` via `ellM`):
      have hcap_tan : ∃ capV capD : ℝ, evIv.Contains capV ∧ epIv.Contains capD ∧
          capV + capD * (dLeaf - dV) ≤ capArea := by
        -- Common Heron cap-area lower bound on `p` with `O_a, O_{a+sp}`:
        have hr1 := lemma_B1_radial_band D hT.1 a
        have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D sp a)
        set p0 := scaledCenter D (D.boundary.owner a)
        set pG := scaledCenter D (D.boundary.owner (ownerStep D sp a))
        set r1 := scaledNormRadius D (D.boundary.owner a)
        set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D sp a))
        have hd_pos : 0 < dLeaf := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have h2a2M_lt_pi : 2 * Real.arcsin (2 / M0) < Real.pi := by
          have hlt : 20 * asin2MIv.hi < 12 * S := by
            have hchk := checkB18E2A1_ok; unfold checkB18E2A1Bool at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.2
          have hdiv : ((20 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) < ((12 * S : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
          push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
          linarith only [asin2MIv_contains.2, hdiv, Real.pi_gt_three]
        have hid := chainPolarSpan_angle_identity D hT.1 a (r := sp) (by omega)
        have hang_eq : angle p0 pG = dLeaf := by
          have h := hid.2.2.2.2; rw [min_eq_left (by linarith only [hshort, h2a2M_lt_pi])] at h; exact h
        have hcr_eq : cross p0 pG / 2 / upperRadius ^ 2 = (1 / 2) * r1 * r2 * Real.sin dLeaf := by
          rw [hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [upperRadius_pos.ne']; ring
        have hheron := heron_two_edge_cap_bound upperRadius_pos
          (scaled_voronoiAdjacent_sqDist_lt D hT.1 hpa).le
          (scaled_voronoiAdjacent_sqDist_lt D hT.1 hpb).le
        set zAct := ((r1 - r2) ^ 2 + 2 * r1 * r2 * (1 - Real.cos dLeaf)) / 4
        have hz_eq : sqDist p0 pG / (4 * upperRadius ^ 2) = zAct := by
          have h := sqDist_div_U_sq_eq_chordSq p0 pG
          rw [hang_eq, chordSq_eq_cos] at h
          have h4 : sqDist p0 pG / (4 * upperRadius ^ 2) = (sqDist p0 pG / upperRadius ^ 2) / 4 := by ring
          rw [h4, h]; dsimp only [zAct, r1, r2, p0, pG, scaledNormRadius]; ring
        have hzAct_lt4 : zAct < 4 := by
          have hu4 : 0 < 4 * upperRadius ^ 2 := by have := upperRadius_pos; positivity
          rw [← hz_eq, div_lt_iff₀ hu4]
          have h2s := scaled_two_step_sqDist_lt D hT.1 hpa.symm hpb
          linarith only [h2s]
        have hcap_ge : (1 / 2) * r1 * r2 * Real.sin dLeaf - Real.sqrt (zAct * (4 - zAct)) ≤ capArea := by
          dsimp only [capArea]; rw [sub_div, hcr_eq, ← hz_eq]
          have habs := le_abs_self (orient (scaledCenter D p) p0 pG)
          have hdiv : orient (scaledCenter D p) p0 pG / 2 / upperRadius ^ 2 ≤
              |orient (scaledCenter D p) p0 pG| / (2 * upperRadius ^ 2) := by
            have : orient (scaledCenter D p) p0 pG / 2 / upperRadius ^ 2 =
                orient (scaledCenter D p) p0 pG / (2 * upperRadius ^ 2) := by ring
            rw [this]; exact div_le_div_of_nonneg_right habs (by positivity)
          linarith only [hheron, hdiv]
        by_cases hsp2_eq : sp = 2
        · subst hsp2_eq
          rw [ite_eq_left (by decide)] at hev
          obtain ⟨hvC, hdC', hlo, hhi, hz2, hz4, hdp⟩ := psi2ValDerIv_sound hev hdC
          have h4a_lt_pi : 4 * Real.arcsin upperRadius < Real.pi := by
            have hlt : 4 * alpha30Iv.hi < S := by
              have hchk := checkB18E2A1_ok; unfold checkB18E2A1Bool at hchk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.1.1.2
            have hdiv : ((4 * alpha30Iv.hi : Int) : ℝ) / (S : ℝ) < (S : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
            rw [div_self S_ne_zero_real] at hdiv; push_cast at hdiv; rw [mul_div_assoc] at hdiv
            linarith only [alpha30Iv_contains.2, hdiv, Real.pi_gt_three]
          have hd_le_4a : dLeaf ≤ 4 * Real.arcsin upperRadius := by
            have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
            rw [alphaMax_Q0_eq] at hub
            have ht1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
            have ht2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)).2
            rw [alphaMax_Q0_eq] at ht1 ht2; norm_num at hub; linarith only [hub, ht1, ht2]
          have hd_lt_4a : dLeaf < 4 * Real.arcsin upperRadius := by
            rcases lt_or_eq_of_le hd_le_4a with hlt | heq
            · exact hlt
            · exfalso
              have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
              rw [alphaMax_Q0_eq] at hub
              have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
              have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
              rw [alphaMax_Q0_eq] at ht1 ht2
              have ht1_eq : scaledFootprintHalfAngle D (D.boundary.owner a) = Real.arcsin upperRadius := by
                norm_num at hub; linarith only [hub, ht1.2, ht2.2, heq]
              have hr1_eq : r1 = S0 := by
                dsimp only [r1]
                rw [scaledNormRadius_eq_radialRho D hT.1 a, ht1_eq, radialRho_eq_cos_sub_sqrt]
                rw [Real.sin_arcsin (by linarith only [upperRadius_pos, upperRadius_lt_one]) upperRadius_lt_one.le,
                  sub_self, Real.sqrt_zero, sub_zero, Real.cos_arcsin]
                unfold S0 Q0
                have h1 : (1 / upperRadius) ^ 2 - 1 = (1 - upperRadius ^ 2) / upperRadius ^ 2 := by
                  field_simp [upperRadius_pos.ne']
                rw [h1, Real.sqrt_div (by nlinarith only [upperRadius_pos, upperRadius_lt_one]),
                  Real.sqrt_sq upperRadius_pos.le]
              linarith only [hr1.2, hr1_eq]
          have hr1r2_ge_rho2 (hd2a : 2 * Real.arcsin upperRadius < dLeaf) :
              radialRho upperRadius (dLeaf / 2 - Real.arcsin upperRadius) ^ 2 ≤ r1 * r2 := by
            have ht1 := scaledFootprintHalfAngle_mem D hT.1 a
            have ht2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
            rw [alphaMax_Q0_eq] at ht1 ht2
            have hub := chainPolarSpan_upper D hT.1 a 2 (by decide)
            rw [alphaMax_Q0_eq] at hub
            have hprod := radial_variance_product_ge (d := dLeaf - 2 * Real.arcsin upperRadius) ht1 ht2
              (by linarith only [hd2a]) (by norm_num at hub; linarith only [hub])
            rw [← scaledNormRadius_eq_radialRho D hT.1 a, ← scaledNormRadius_eq_radialRho D hT.1 (ownerStep D 2 a),
              show (dLeaf - 2 * Real.arcsin upperRadius) / 2 = dLeaf / 2 - Real.arcsin upperRadius by ring] at hprod
            linarith only [hprod, sq_nonneg (r1 - r2)]
          have hz_lt4 : 2 * Real.arcsin upperRadius < dLeaf → psi2Z dLeaf < 4 := fun hd2a => by
            have hle : psi2Z dLeaf ≤ zAct := by
              unfold psi2Z; dsimp only [zAct]
              have h1 : (1 / 2) * radialRho upperRadius (dLeaf / 2 - Real.arcsin upperRadius) ^ 2 * (1 - Real.cos dLeaf) ≤
                  (1 / 2) * (r1 * r2) * (1 - Real.cos dLeaf) :=
                mul_le_mul_of_nonneg_right (by linarith only [hr1r2_ge_rho2 hd2a])
                  (by linarith only [Real.cos_le_one dLeaf])
              linarith only [h1, sq_nonneg (r1 - r2)]
            exact hle.trans_lt hzAct_lt4
          have htan := psi2Env_global_tangent_le hlo hhi hz2 hz4 hdp hd_pos hd_lt_4a hz_lt4
          have hsin_nn : 0 ≤ Real.sin dLeaf :=
            Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (hd_lt_4a.le.trans h4a_lt_pi.le)
          have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
            apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith only [sq_nonneg (zAct - 2)]
          refine ⟨psi2Fn dV, psi2Deriv dV, hvC, hdC', ?_⟩
          by_cases hd2a : dLeaf ≤ 2 * Real.arcsin upperRadius
          · rw [ite_eq_left hd2a] at htan
            have hM2 : M0 ^ 2 ≤ r1 * r2 := by
              rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by unfold M0; linarith only [Q0_gt_four])
                (by unfold M0 at *; linarith only [Q0_gt_four, hr1.1])
            have h1 : (1 / 2) * M0 ^ 2 * Real.sin dLeaf ≤ (1 / 2) * (r1 * r2) * Real.sin dLeaf :=
              mul_le_mul_of_nonneg_right (by linarith only [hM2]) hsin_nn
            linarith only [h1, htan, hrt_le2, hcap_ge]
          · rw [ite_eq_right hd2a] at htan
            push Not at hd2a
            have hbase_le : psi2Base dLeaf ≤ (1 / 2) * r1 * r2 * Real.sin dLeaf := by
              unfold psi2Base
              have h := mul_le_mul_of_nonneg_right (by linarith only [hr1r2_ge_rho2 hd2a] :
                (1 / 2) * radialRho upperRadius (dLeaf / 2 - Real.arcsin upperRadius) ^ 2 ≤ (1 / 2) * (r1 * r2)) hsin_nn
              linarith only [h]
            unfold psi2Env at htan
            by_cases hz2' : psi2Z dLeaf ≤ 2
            · rw [ite_eq_left hz2'] at htan
              linarith only [htan, hbase_le, hrt_le2, hcap_ge]
            · rw [ite_eq_right hz2'] at htan
              change _ ≤ psi2Base dLeaf - Real.sqrt (psi2Z dLeaf * (4 - psi2Z dLeaf)) at htan
              push Not at hz2'
              have hle_z : psi2Z dLeaf ≤ zAct := by
                unfold psi2Z; dsimp only [zAct]
                have h1 : (1 / 2) * radialRho upperRadius (dLeaf / 2 - Real.arcsin upperRadius) ^ 2 * (1 - Real.cos dLeaf) ≤
                    (1 / 2) * (r1 * r2) * (1 - Real.cos dLeaf) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hr1r2_ge_rho2 hd2a])
                    (by linarith only [Real.cos_le_one dLeaf])
                linarith only [h1, sq_nonneg (r1 - r2)]
              have hrt_mono : Real.sqrt (zAct * (4 - zAct)) ≤ Real.sqrt (psi2Z dLeaf * (4 - psi2Z dLeaf)) :=
                Real.sqrt_le_sqrt (by nlinarith only [hz2', hle_z, hzAct_lt4])
              linarith only [htan, hbase_le, hrt_mono, hcap_ge]
        · have hsp_ne2 : (sp == 2) = false := beq_false_of_ne hsp2_eq
          simp only [hsp_ne2, Bool.false_eq_true, ↓reduceIte] at hev hspDom hderivOk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hspDom
          have hcutC : (FixedIv.ofFrac 71 125).Contains ((71 : ℝ) / 125) := by
            simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 71) (den := 125) (by decide)
          have hdV_lo : 71 / 125 < dV := fixedIv_lt_of_hi_lt_lo hcutC hdC hspDom.1
          have hdV_hi : dV < 2 * Real.arcsin (2 / M0) :=
            fixedIv_lt_of_hi_lt_lo hdC (scaleNat_contains 2 asin2MIv_contains) hspDom.2
          obtain ⟨hvC, hdC'⟩ := ellMValDerIv_sound hev hdC
          have hdp12 : 12 ≤ ellMDeriv dV := by
            have h1 : ((12 * S : Int) : ℝ) / (S : ℝ) < (epIv.lo : ℝ) / (S : ℝ) :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr (of_decide_eq_true hderivOk)) S_pos_real
            push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_real] at h1
            linarith only [h1, hdC'.1]
          refine ⟨ellMFn dV, ellMDeriv dV, hvC, hdC', ?_⟩
          by_cases hd_ge : (71 / 125 : ℝ) ≤ dLeaf
          · have hrdesc := radial_descent_ellM hr1.1.le hr1.2.le hr2.1.le hr2.2.le hd_ge hshort hzAct_lt4
            have htan := ellMFn_tangent_le ⟨hdV_lo, hdV_hi⟩ ⟨hd_ge, hshort⟩
            linarith only [htan, hrdesc, hcap_ge]
          · push Not at hd_ge
            have hdV_ge113 : (113 / 100 : ℝ) ≤ dV := by
              simp only [b18E2A1Rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow_mem
              rcases hrow_mem with ⟨h2, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
              · exact (hsp2_eq h2).elim
              · dsimp only [dV]; norm_num
              · dsimp only [dV]; norm_num
            have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
            have hM0_lt : M0 < 359 / 100 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
            have hM2_le : M0 ^ 2 ≤ r1 * r2 := by
              rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le (by linarith only [hM0_gt])
                (by linarith only [hM0_gt, hr1.1])
            have hsin_nn : 0 ≤ Real.sin dLeaf :=
              Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le (by linarith only [hd_ge, Real.pi_gt_three])
            have hrt_le2 : Real.sqrt (zAct * (4 - zAct)) ≤ 2 := by
              apply Real.sqrt_le_iff.mpr; refine ⟨by norm_num, ?_⟩; nlinarith only [sq_nonneg (zAct - 2)]
            have hell0_le : ellMFn dV ≤ (1 / 2) * M0 ^ 2 := by
              unfold ellMFn
              have hs1 : Real.sin dV ≤ 1 := Real.sin_le_one dV
              have hrt0 : 0 ≤ Real.sqrt ((M0 ^ 2 * Real.sin (dV / 2) ^ 2) * (4 - M0 ^ 2 * Real.sin (dV / 2) ^ 2)) :=
                Real.sqrt_nonneg _
              nlinarith only [hs1, hrt0, sq_nonneg M0]
            have htan_at_cut : ellMFn dV + ellMDeriv dV * (71 / 125 - dV) ≤ 0 := by
              nlinarith only [hell0_le, hM0_gt, hM0_lt, hdp12, hdV_ge113]
            have hsin_cut : (537 / 1000 : ℝ) < Real.sin (71 / 125) := by
              have h1 := (FixedIv.sin_contains hcutC).1
              have hlt : 537 * S < 1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo := by
                have hchk := checkB18E2A1_ok; unfold checkB18E2A1Bool at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1.2
              have hdiv : ((537 * S : Int) : ℝ) / (S : ℝ) <
                  ((1000 * (FixedIv.sin (FixedIv.ofFrac 71 125)).lo : Int) : ℝ) / (S : ℝ) :=
                div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
              push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_real, mul_div_assoc] at hdiv
              linarith only [h1, hdiv]
            have hcut_pos : 0 < (1 / 2) * M0 ^ 2 * Real.sin (71 / 125) - 2 := by nlinarith only [hM0_gt, hsin_cut]
            have hsin_lip : Real.sin (71 / 125) - Real.sin dLeaf ≤ 71 / 125 - dLeaf := by
              have h := (abs_le.mp (Real.abs_sin_sub_sin_le (71 / 125) dLeaf)).2
              rwa [abs_of_nonneg (by linarith only [hd_ge])] at h
            have hdp_gtM : (1 / 2) * M0 ^ 2 ≤ ellMDeriv dV := by nlinarith only [hM0_gt, hM0_lt, hdp12]
            have hslope : (1 / 2) * M0 ^ 2 * (71 / 125 - dLeaf) ≤ ellMDeriv dV * (71 / 125 - dLeaf) :=
              mul_le_mul_of_nonneg_right hdp_gtM (by linarith only [hd_ge])
            have h1 : (1 / 2) * M0 ^ 2 * Real.sin dLeaf ≤ (1 / 2) * (r1 * r2) * Real.sin dLeaf :=
              mul_le_mul_of_nonneg_right (by linarith only [hM2_le]) hsin_nn
            have hlipM : (1 / 2) * M0 ^ 2 * (Real.sin (71 / 125) - Real.sin dLeaf) ≤
                (1 / 2) * M0 ^ 2 * (71 / 125 - dLeaf) :=
              mul_le_mul_of_nonneg_left hsin_lip (by positivity)
            linarith only [htan_at_cut, hcut_pos, hlipM, hslope, h1, hrt_le2, hcap_ge]
      obtain ⟨capV, capD, hevC, hepC, hcap_lb⟩ := hcap_tan
      clear hev
      set hpV : ℝ := (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
        (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2))
      have hhpC' : hpIv.Contains hpV := by
        dsimp only [hpV]
        rw [show (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
          (Real.cos dlV + Real.sin dlV * radialLogDeriv upperRadius (dlV / 2)) =
          (1 / 2) * radialRho upperRadius (dlV / 2) ^ 2 *
          (radialLogDeriv upperRadius (dlV / 2) * Real.sin dlV + Real.cos dlV) by ring]
        exact hhpC
      set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
      have hc_le_hp : cVal ≤ hpV :=
        (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpIv.lo epIv.lo)) S_pos_real.le).trans hhpC'.1
      have hc_le_ep : cVal ≤ capD :=
        (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpIv.lo epIv.lo)) S_pos_real.le).trans hepC.1
      have hc_gt_halfM2 : (1 / 2) * M0 ^ 2 < cVal := by
        have hm2C : (FixedIv.divPosInt m2 2).Contains ((1 / 2) * M0 ^ 2) := by
          have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.sq_contains m30Iv_contains)
          rwa [show M0 ^ 2 / ((2 : Int) : ℝ) = (1 / 2) * M0 ^ 2 by norm_num; ring] at h
        have hlt : ((FixedIv.divPosInt m2 2).hi : ℝ) / (S : ℝ) < (cLo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (Int.cast_lt.mpr hceHalf) S_pos_real
        exact lt_of_le_of_lt hm2C.2 hlt
      have hquad_lip : (1 / 2) * M0 ^ 2 * Real.sin b0V - cVal * b0V + cVal * dQuad ≤
          (1 / 2) * M0 ^ 2 * Real.sin dQuad := by
        have hsin_lip : Real.sin b0V - Real.sin dQuad ≤ b0V - dQuad := by
          have h := (abs_le.mp (Real.abs_sin_sub_sin_le b0V dQuad)).2
          rwa [abs_of_nonneg (by linarith only [hq_le_b0])] at h
        have h1 : (1 / 2) * M0 ^ 2 * (b0V - dQuad) ≤ cVal * (b0V - dQuad) :=
          mul_le_mul_of_nonneg_right hc_gt_halfM2.le (by linarith only [hq_le_b0])
        have h2 : (1 / 2) * M0 ^ 2 * (Real.sin b0V - Real.sin dQuad) ≤ (1 / 2) * M0 ^ 2 * (b0V - dQuad) :=
          mul_le_mul_of_nonneg_left hsin_lip (by positivity)
        linarith only [h1, h2]
      have hrem_lb : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) +
          cVal * (∑ j ∈ remE, scaledPolarGap D j) ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
        have hconst : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) =
            ∑ _ ∈ remE, (threeEdgeH upperRadius dlV - hpV * dlV) := by
          rw [Finset.sum_const, nsmul_eq_mul, hremE_card]
        rw [hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => threeEdgeH_tangent_at_gap hdl_bounds.1 hdl_bounds.2 hc_le_hp D hT.1 j
      have hdLeaf_nn : 0 ≤ dLeaf := Finset.sum_nonneg fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _ |>.le
      have htot_le : (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) + (capV - capD * dV) +
          ((1 / 2) * M0 ^ 2 * Real.sin b0V - cVal * b0V) + 2 * Real.pi * cVal ≤ (fRem : ℝ) * A0 := by
        have hm := mul_le_mul_of_nonneg_right hc_le_ep hdLeaf_nn
        have hpi_sum : cVal * (∑ j ∈ remE, scaledPolarGap D j) + cVal * dLeaf + cVal * dQuad =
            2 * Real.pi * cVal := by linear_combination cVal * hgap_sum
        have hsub1 : capV - capD * dV + capD * dLeaf = capV + capD * (dLeaf - dV) := by ring
        have h1 : capV - capD * dV + cVal * dLeaf ≤ capArea := by
          rw [← hsub1] at hcap_lb; exact (add_le_add le_rfl hm).trans hcap_lb
        calc
          _ = ((n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) + cVal * (∑ j ∈ remE, scaledPolarGap D j)) +
                (capV - capD * dV + cVal * dLeaf) +
                ((1 / 2) * M0 ^ 2 * Real.sin b0V - cVal * b0V + cVal * dQuad) := by
            linear_combination -hpi_sum
          _ ≤ (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea +
              (1 / 2) * M0 ^ 2 * Real.sin dQuad := add_le_add (add_le_add hrem_lb h1) hquad_lip
          _ ≤ (fRem : ℝ) * A0 := hgeom
      have hscN := scaleNat_contains n (FixedIv.sub_contains hhvC (FixedIv.mul_contains hhpC' hdlC))
      have hscF := scaleNat_contains fRem a0Iv_contains
      have hmSinB : (FixedIv.divPosInt (FixedIv.mul m2 (FixedIv.sin beta30Iv)) 2).Contains
          ((1 / 2) * M0 ^ 2 * Real.sin b0V) := by
        have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains beta30Iv_contains))
        rw [show (1 / 2 : ℝ) * M0 ^ 2 * Real.sin b0V = M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) / (2 : Int) by
          dsimp only [b0V]; norm_num; ring]
        exact h
      have hearTermC := FixedIv.sub_contains hmSinB (FixedIv.mul_contains (FixedIv.point_contains cLo) beta30Iv_contains)
      have hgapC := FixedIv.sub_contains
        (FixedIv.add_contains
          (FixedIv.add_contains
            (FixedIv.add_contains hscN (FixedIv.sub_contains hevC (FixedIv.mul_contains hepC hdC)))
            hearTermC)
          (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo)))
        hscF
      have hgC : (FixedIv.ofFrac gN gD).Contains ((gN : ℝ) / (gD : ℝ)) := FixedIv.ofFrac_contains hgD_pos.1.ne'
      have hstrict := fixedIv_lt_of_hi_lt_lo hgC hgapC hgapGt
      have hg_pos : (0 : ℝ) < (gN : ℝ) / (gD : ℝ) := div_pos (Int.cast_pos.mpr hgD_pos.2) (Int.cast_pos.mpr hgD_pos.1)
      have hstrict' : (0 : ℝ) < (n : ℝ) * (threeEdgeH upperRadius dlV - hpV * dlV) + (capV - capD * dV) +
          ((1 / 2) * M0 ^ 2 * Real.sin b0V - cVal * b0V) + 2 * Real.pi * cVal - (fRem : ℝ) * A0 := by
        dsimp only [cVal, b0V] at hstrict ⊢; rw [one_div] at hstrict ⊢; linarith only [hstrict, hg_pos]
      linarith only [htot_le, hstrict']

/-- **Direct `open_chain` `Lemma 2A` (`s ≥ 2`) Exclusion Across All Five `N = 30` Layers**:
connects `Frontend.IntervalChecks.checkOpenChainLemma2A_ok` and
`StarAreaReduction.lemma_2A_ge_two_excess` directly to any attached cap with `s ≥ 2`
enclosed interior sites on `D` (`B ∈ {15, 16, 17, 18, 19}`). -/
theorem open_chain_lemma2A_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (_hT : ResidualTarget D) {B : ℕ} {bgM costM : ℤ}
    (hRow : (B, bgM, costM) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.openChainLemma2ARows)
    (_hB : D.B = B) {baseCost bHi : ℝ} {h s : ℕ} (hs : 2 ≤ s)
    (hbg : bHi ≤ (bgM : ℝ) / 1000)
    (hcost : (costM : ℝ) / 1000 ≤ DiskCovering.N30.Lower.Geometry.StarAreaReduction.capCharge baseCost h 1)
    (hphys : DiskCovering.N30.Lower.Geometry.StarAreaReduction.capCharge baseCost h s ≤ bHi) : False :=
  DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.openChainLemma2A_sound hRow hs hbg hcost hphys

/-- **Single-Pocket Tip Fan-Degree Positivity in `BH` Regime (`zeroFanCount D = 0`)**:
unconditionally, whenever `zeroFanCount D = 0`, EVERY single pure-shell pocket site
`s ∈ singlePocketSites D` has `1 ≤ fanDegree D s`, and hence
`0 < singlePocketCount D → 1 ≤ maxTipFanDegree D`. -/
theorem maxTipFanDegree_pos_of_zeroFanCount_eq_zero (D : RadialStrictVoronoiCover 30 radius)
    (hz0 : zeroFanCount D = 0) (hc1 : 0 < singlePocketCount D) :
    1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D := by
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hc1
  have hs_shell : s ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have hfan_ne0 : fanDegree D s ≠ 0 := by
    intro h0
    have hmem : s ∈ zeroFanSites D := Finset.mem_filter.mpr ⟨hs_shell, h0⟩
    have hemp : zeroFanSites D = ∅ := Finset.card_eq_zero.mp hz0
    rw [hemp] at hmem; exact Finset.notMem_empty s hmem
  have h1 : 1 ≤ fanDegree D s := by omega
  exact h1.trans (Finset.le_sup (f := fanDegree D) hs)

/-- **Exact Characterization of Zero-Fan Single-Pocket Degeneracy**:
if `0 < singlePocketCount D` yet `maxTipFanDegree D = 0`, then EVERY `s ∈ singlePocketSites D`
is a zero-fan shell site (`s ∈ zeroFanSites D`, so `extractFanRegime D = .z` and
`singlePocketCount D ≤ zeroFanCount D`) whose interior neighbors ALL belong to `deepShellSites D`. -/
theorem zeroFan_singlePocket_characterization (D : RadialStrictVoronoiCover 30 radius)
    (hc1 : 0 < singlePocketCount D) (hgt0 : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D = 0) :
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D = .z ∧
    singlePocketSites D ⊆ zeroFanSites D ∧
    ∀ s ∈ singlePocketSites D, ∀ u ∈ neighbors D.center s ∩ D.interiorSites, u ∈ deepShellSites D := by
  have hsub : singlePocketSites D ⊆ zeroFanSites D := by
    intro s hs
    have hs_shell : s ∈ ShellSites D := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
    have hle : fanDegree D s ≤ 0 := hgt0 ▸ Finset.le_sup (f := fanDegree D) hs
    exact Finset.mem_filter.mpr ⟨hs_shell, by omega⟩
  have hz_pos : 0 < zeroFanCount D := lt_of_lt_of_le hc1 (Finset.card_le_card hsub)
  refine ⟨by unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime; simp [show zeroFanCount D ≠ 0 by omega], hsub, ?_⟩
  intro s hs u hu
  obtain ⟨hun, hu_int⟩ := Finset.mem_inter.mp hu
  have hadj : VoronoiAdjacent D.center s u := mem_neighbors.mp hun
  have hs_pure : s ∈ pureShellSites D := (Finset.mem_filter.mp hs).1
  have hno_deep := (Finset.mem_filter.mp hs_pure).2
  have hno_pure := (Finset.mem_filter.mp hs).2
  have hu_sh : u ∈ ShellSites D := by
    rcases site_trichotomy D u with hb | hsh | hd
    · exact (((mem_interiorSites_iff D u).mp hu_int) hb).elim
    · exact hsh
    · exact (hno_deep u hd hadj).elim
  apply Finset.mem_filter.mpr
  refine ⟨hu_sh, ?_⟩
  by_contra hnd
  push Not at hnd
  exact hno_pure u (Finset.mem_filter.mpr ⟨hu_sh, hnd⟩) hadj

/-- **Unconditional `d = 1` Nonclean Frontend Reduction at `B ∈ {15, 16}`**:
- at `B = 15`: `singleEarCount D = 0 ∧ quadCapCount D = 0 ∧ 1 ≤ attachedLeafCount D ∧ (∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8)`.
- at `B = 16`: `(∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀) ∧ (oooBoundaryEdges D = ∅ → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 9) ∧ (CleanSingleEarLayout D → singleEarCount D = 1 → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 7)`. -/
theorem d1_nonclean_b15_b16_reduction (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hNonclean : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Nonclean D) :
    (D.B = 15 → singleEarCount D = 0 ∧ quadCapCount D = 0 ∧ 1 ≤ attachedLeafCount D ∧
      ∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8) ∧
    (D.B = 16 →
      (∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀) ∧
      (oooBoundaryEdges D = ∅ → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 9) ∧
      (CleanSingleEarLayout D → singleEarCount D = 1 → ∀ v₀ ∈ DeepSites D, siteDegree D v₀ ≤ 7)) := by
  have hm30 : D.m = 30 := hNonclean.1
  refine ⟨fun hB15 => ?_, fun hB16 => ?_⟩
  · have hooo := unconditional_b15_ooo_empty D hT hB15
    have ha1 : 1 ≤ attachedLeafCount D := by
      rcases hNonclean.2.2.1 with h | h | h <;> omega
    refine ⟨hooo.2.1, hooo.2.2, ha1, fun v₀ hv₀ => ⟨(hNonclean.2.2.2 v₀ hv₀).1, ?_⟩⟩
    exact (deep_star_deg_cap_all8_on_cover D hT hm30).1 hB15 v₀ hv₀
  · refine ⟨fun v₀ hv₀ => (hNonclean.2.2.2 v₀ hv₀).1,
      fun hemp v₀ hv₀ => (deep_star_deg_cap_all8_on_cover D hT hm30).2.1 hB16 hemp v₀ hv₀,
      fun hCl he1 v₀ hv₀ => (deep_star_deg_cap_all8_on_cover D hT hm30).2.2.1 hB16 hCl he1 v₀ hv₀⟩

/-- **Unified `m = 29` Frontend Theorem (`201..203` + Sharp Doubled Degree & Zero-`deg4` Caps)**:
bundles ALL `m = 29` frontend results directly on `D`:
1. `B = 16, e = 0`: `innerAreaDeficit D ≤ (98/25 - 2 A_0) * D.rho²`, EVERY deep site has
   `5 ≤ siteDegree D z ≤ 7` (sharpened from `≤ 8` via `two_mul_deep_star_deficit_le_innerAreaDeficit`
   and `single_deg4_deep_star_deficit_lower`!), and `98/25 - 2 A_0` beats all five quad thresholds;
2. `B = 17, e = 0`: EVERY deep site has `5 ≤ siteDegree D z ≤ 7`;
3. `B = 18, e = 0`: EVERY deep site has `5 ≤ siteDegree D z ≤ 6`;
4. `B = 16, e_1 = 1` (`CleanSingleEarLayout D`): `False`;
5. `B = 17, e_1 = 1` (`CleanSingleEarLayout D`): `False` (discharging BOTH Cor 201 and Cor 203!);
6. `B = 17, e_1 = 2` (`CleanSingleEarLayout D`): `False`;
7. `B = 18, e_1 ∈ {1, 2, 3}` (`CleanSingleEarLayout D`): `False`. -/
theorem m29_polish_201_202_203_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    (D.B = 16 → oooBoundaryEdges D = ∅ →
      innerAreaDeficit D ≤ ((98 / 25 : ℝ) - 2 * A0) * D.rho ^ 2 ∧
      (∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 7)) ∧
    (D.B = 17 → oooBoundaryEdges D = ∅ →
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 7) ∧
    (D.B = 18 → oooBoundaryEdges D = ∅ →
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6) ∧
    (D.B = 16 → CleanSingleEarLayout D → singleEarCount D = 1 → False) ∧
    (D.B = 17 → CleanSingleEarLayout D → (singleEarCount D = 1 ∨ singleEarCount D = 2) → False) ∧
    (D.B = 18 → CleanSingleEarLayout D →
      (singleEarCount D = 1 ∨ singleEarCount D = 2 ∨ singleEarCount D = 3) → False) := by
  have hchk := checkM29DoubledCaps_ok
  unfold checkM29DoubledCapsBool at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h16d8, h16d4⟩, h17d8⟩, h17d4⟩, h18d7⟩, h18d4⟩
  have hd4C : (FixedIv.sub (FixedIv.scaleInt 8 a0Iv) (FixedIv.scaleInt 4 c1Iv)).Contains (8 * A0 - 4 * C1) :=
    FixedIv.sub_contains (scaleNat_contains 8 a0Iv_contains) (scaleNat_contains 4 c1Iv_contains)
  have h2a0C : (FixedIv.scaleInt 2 a0Iv).Contains (2 * A0) := scaleNat_contains 2 a0Iv_contains
  have h_deg_bounds (duN duD : Int) (hduD : 0 < duD) (exDeg : Nat) (hk6 : 6 ≤ exDeg)
      (hdef : innerAreaDeficit D ≤ ((duN : ℝ) / (duD : ℝ) - 2 * A0) * D.rho ^ 2)
      (hltDeg : (FixedIv.sub (FixedIv.ofFrac duN duD) (FixedIv.scaleInt 2 a0Iv)).hi < 2 * starDeficitLo exDeg)
      (hlt4 : (FixedIv.sub (FixedIv.ofFrac duN duD) (FixedIv.scaleInt 2 a0Iv)).hi <
        (FixedIv.sub (FixedIv.scaleInt 8 a0Iv) (FixedIv.scaleInt 4 c1Iv)).lo) :
      ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z < exDeg := by
    have hsubC : (FixedIv.sub (FixedIv.ofFrac duN duD) (FixedIv.scaleInt 2 a0Iv)).Contains
        ((duN : ℝ) / (duD : ℝ) - 2 * A0) := FixedIv.sub_contains (FixedIv.ofFrac_contains hduD.ne') h2a0C
    have hstrictDeg : (duN : ℝ) / (duD : ℝ) - 2 * A0 < 2 * starDeficit exDeg := by
      have h1 : ((FixedIv.sub (FixedIv.ofFrac duN duD) (FixedIv.scaleInt 2 a0Iv)).hi : ℝ) / (S : ℝ) <
          ((2 * starDeficitLo exDeg : Int) : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (Int.cast_lt.mpr hltDeg) S_pos_real
      push_cast at h1; rw [mul_div_assoc] at h1
      linarith only [hsubC.2, h1, DiskCovering.N30.Lower.Geometry.DeepGraphClassification.starDeficitLo_sound (k := exDeg) (by omega)]
    have hstrict4 : (duN : ℝ) / (duD : ℝ) - 2 * A0 < 8 * A0 - 4 * C1 :=
      fixedIv_lt_of_hi_lt_lo hsubC hd4C hlt4
    have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
    intro z hz
    have h4 : 4 ≤ siteDegree D z := DiskCovering.N30.Lower.Geometry.GraphTopology.interior_degree_ge_four D (deep_mem_interior D hz)
    have hne4 : siteDegree D z ≠ 4 := by
      intro hdeg4
      have hlb := single_deg4_deep_star_deficit_lower D hz hdeg4
      nlinarith only [hdef, hlb, hstrict4, hρ2]
    have hlt : siteDegree D z < exDeg := by
      by_contra hge; push Not at hge
      have hlb := two_mul_deep_star_deficit_le_innerAreaDeficit D hz hk6 hge
      nlinarith only [hdef, hlb, hstrictDeg, hρ2]
    exact ⟨by omega, hlt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hB16 hemp
    have hdef := (unconditional_e0_innerAreaDeficit_le D hT hemp).2.2.2.2 hm29 hB16
    refine ⟨hdef, fun z hz => ?_⟩
    have hb := h_deg_bounds 98 25 (by decide) 8 (by decide) hdef h16d8 h16d4 z hz
    omega
  · intro hB17 hemp z hz
    obtain ⟨hcl, he0⟩ := cleanSingleEarLayout_of_ooo_empty D hemp
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 17) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 369) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 92) (duD := 25)
      (by decide) hB17 he0
    simp only [hm29, ↓reduceIte] at hdef
    have hb := h_deg_bounds 92 25 (by decide) 8 (by decide) hdef h17d8 h17d4 z hz
    omega
  · intro hB18 hemp z hz
    obtain ⟨hcl, he0⟩ := cleanSingleEarLayout_of_ooo_empty D hemp
    have hdef := innerAreaDeficit_le_of_singleTangentRow D hT hcl
      (B := 18) (e := 0) (zrN := 214) (zrD := 100) (zcN := 0) (zcD := 1)
      (d0N := 349) (d0D := 1000) (d1N := 0) (d1D := 1) (duN := 281) (duD := 100)
      (by decide) hB18 he0
    simp only [hm29, ↓reduceIte] at hdef
    have hb := h_deg_bounds 281 100 (by decide) 7 (by decide) hdef h18d7 h18d4 z hz
    omega
  · intro hB16 hCl he1
    exact m29_b16_b18_single_ear_impossible D hT hm29 hCl (Or.inl ⟨hB16, he1⟩)
  · intro hB17 hCl he
    rcases he with he1 | he2
    · exact m29_b17_e1_impossible D hT hm29 hB17 hCl he1
    · exact (m29_b17_e1_cor201_on_cover D hT hm29 hB17 hCl).1 he2
  · intro hB18 hCl he
    exact m29_b16_b18_single_ear_impossible D hT hm29 hCl (Or.inr ⟨hB18, he⟩)

/-! ### Section 9: Exact `OutsideMultiDeepCells` Characterization & Frontend Summary Closures -/

/-- **Exact Membership Equivalence for the `175`-Cell `multiDeepCellSpecs` Table**:
a prepared competitor `D` (`D.m = 30`, `2 ≤ deepCount D`) belongs to one of the `175`
multi-deep cells iff `(D.B, d, e_1, e_2, a, c_2, c_1)` lies in `multiDeepFamilyTable`
AND `(gCore, gTip, f)` satisfies the fan-degree, positive-tip, and planar `DDD` bounds. -/
theorem not_outsideMultiDeepCells_iff (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    (¬ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.OutsideMultiDeepCells D) ↔
      (inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
          (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = true ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxCoreFanDegree D ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB D.B ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB D.B ∧
        (0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D) ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaceCount D ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.fMaxPlanarNonOuterplanar (deepCount D)) := by
  have hcons := DiskCovering.N30.Lower.Geometry.DeepGraphClassification.residual_graph_conservation D hT
  have hK_eq : shellCount D = 30 - D.B - deepCount D := by omega
  unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.OutsideMultiDeepCells
  push Not
  constructor
  · rintro ⟨s, hs, hmem⟩
    rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hmem
    simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
      DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.gReq] at hmem
    rcases hmem with ⟨_, hB, _, hd, he1, he2, ha, hc1, hc2, hgCore, hgTip, hf, _⟩
    have hBeq : D.B = s.B := by omega
    have hdeq : deepCount D = s.d := by omega
    have he1eq : singleEarCount D = s.e1 := by omega
    have he2eq : quadCapCount D = s.e2 := by omega
    have haeq : attachedLeafCount D = s.a := by omega
    have hc2eq : doublePocketCount D = s.c2 := by omega
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs at hs
    rw [List.mem_flatMap] at hs
    obtain ⟨⟨B', d', e1', e2', a', c2', c1Max'⟩, hfam, hsexp⟩ := hs
    unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.expandMultiDeepFamily at hsexp
    have hfields : s.B = B' ∧ s.d = d' ∧ s.e1 = e1' ∧ s.e2 = e2' ∧ s.a = a' ∧
        s.c2 = c2' ∧ s.c1Max = c1Max' ∧ singlePocketCount D ≤ c1Max' ∧
        (0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D) ∧
        DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.gReqByB s.B := by
      simp only [List.mem_append, List.mem_singleton] at hsexp
      rcases hsexp with (rfl | h1) | h2
      · simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval] at hc1 hgTip
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
      · split_ifs at h1 with hc1m
        · simp only [List.mem_singleton] at h1; subst h1
          simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval] at hc1 hgTip
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, by dsimp only at hgTip ⊢; omega⟩
        · simp at h1
      · split_ifs at h2 with hc2m
        · simp only [List.mem_singleton] at h2; subst h2
          simp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval] at hc1 hgTip
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, by dsimp only at hgTip ⊢; omega⟩
        · simp at h2
    refine ⟨?_, ?_, ?_, hfields.2.2.2.2.2.2.2.2.1, ?_⟩
    · unfold inMultiDeepFamilyTable
      rw [List.any_eq_true]
      refine ⟨(B', d', e1', e2', a', c2', c1Max'), hfam, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨hfields.1.symm.trans hBeq.symm, hfields.2.1.symm.trans hdeq.symm⟩,
        hfields.2.2.1.symm.trans he1eq.symm⟩, hfields.2.2.2.1.symm.trans he2eq.symm⟩,
        hfields.2.2.2.2.1.symm.trans haeq.symm⟩, hfields.2.2.2.2.2.1.symm.trans hc2eq.symm⟩,
        hfields.2.2.2.2.2.2.2.1⟩
    · rw [hBeq]; omega
    · rw [hBeq]; exact hfields.2.2.2.2.2.2.2.2.2
    · rw [hdeq]; omega
  · rintro ⟨hfam, hgCore, hgTip, htipPos, hfPlanar⟩
    unfold inMultiDeepFamilyTable at hfam
    rw [List.any_eq_true] at hfam
    obtain ⟨⟨B', d', e1', e2', a', c2', c1Max'⟩, hrow, hmatch⟩ := hfam
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
    rcases hmatch with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hc1_le⟩
    have hallReg : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.RegimeSet.all.mem (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D) = true := by
      cases DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractFanRegime D <;> rfl
    by_cases hc0 : singlePocketCount D = 0
    · let s : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec :=
        ⟨D.B, deepCount D, singleEarCount D, quadCapCount D, attachedLeafCount D, doublePocketCount D, .zero, c1Max'⟩
      refine ⟨s, ?_, ?_⟩
      · unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs
        rw [List.mem_flatMap]
        exact ⟨(_, _, _, _, _, _, c1Max'), hrow, by simp [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.expandMultiDeepFamily]⟩
      · have hgt0 := DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree_eq_zero_of_c1_zero D hc0
        rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
        simp only [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.shellK, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.gReq,
          DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval]
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, hallReg⟩
    · by_cases hc1 : singlePocketCount D = 1
      · let s : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec :=
          ⟨D.B, deepCount D, singleEarCount D, quadCapCount D, attachedLeafCount D, doublePocketCount D, .one, c1Max'⟩
        refine ⟨s, ?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs
          rw [List.mem_flatMap]
          refine ⟨(_, _, _, _, _, _, c1Max'), hrow, ?_⟩
          simp [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.expandMultiDeepFamily, show 1 ≤ c1Max' by omega]
        · have htp1 := htipPos (by omega)
          rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
          simp only [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.shellK, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.gReq,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, hallReg⟩
      · let s : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec :=
          ⟨D.B, deepCount D, singleEarCount D, quadCapCount D, attachedLeafCount D, doublePocketCount D, .geTwo, c1Max'⟩
        refine ⟨s, ?_, ?_⟩
        · unfold DiskCovering.N30.Lower.Combinatorics.CoveragePartition.multiDeepCellSpecs
          rw [List.mem_flatMap]
          refine ⟨(_, _, _, _, _, _, c1Max'), hrow, ?_⟩
          simp [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.expandMultiDeepFamily, show 2 ≤ c1Max' by omega]
        · have htp1 := htipPos (by omega)
          rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff]
          simp only [s, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.shellK, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.gReq,
            DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval]
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, hallReg⟩

/-- **Exact Unconditional Characterization of `OutsideMultiDeepCells D`**:
since `unconditional_maxFanDegree_le_gReqByB` and `dddFaceCount_le_fMaxPlanarNonOuterplanar`
are BOTH proved unconditionally on every `ResidualTarget D`, a multi-deep cover `D`
(`D.m = 30`, `2 ≤ deepCount D`) satisfies `OutsideMultiDeepCells D` IF AND ONLY IF:
- EITHER `0 < singlePocketCount D ∧ maxTipFanDegree D = 0` (every single pure-shell pocket
  site is a zero-fan site, impossible in `BH` regime),
- OR `(D.B, d, e_1, e_2, a, c_2, c_1)` falls outside `CoveragePartition.multiDeepFamilyTable`. -/
theorem outsideMultiDeepCells_iff_exact (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.OutsideMultiDeepCells D ↔
      (0 < singlePocketCount D ∧ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D = 0) ∨
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false := by
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hf := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  have hiff := not_outsideMultiDeepCells_iff D hT hm30
  constructor
  · intro hout
    by_contra hneither
    push Not at hneither
    have hfam : inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = true := by
      cases h : inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
          (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D)
      · exact (hneither.2 h).elim
      · rfl
    have htip : 0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D :=
      fun hc1 => Nat.pos_of_ne_zero (hneither.1 hc1)
    exact (hiff.mpr ⟨hfam, hg.2.1, hg.2.2, htip, hf⟩) hout
  · rintro (⟨hc1, hgt0⟩ | hfamF)
    · by_contra hnot
      have htip := (hiff.mp hnot).2.2.2.1 hc1
      omega
    · by_contra hnot
      have hfamT := (hiff.mp hnot).1
      rw [hfamF] at hfamT; cases hfamT

/-- **Unconditional Exclusion of Summary Cell `.topoWrittenConsolidation`**:
no extra hypotheses beyond `ResidualTarget D`! Directly combines
`unconditional_maxFanDegree_le_gReqByB` and `dddFaceCount_le_fMaxPlanarNonOuterplanar`. -/
theorem topoWrittenConsolidation_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoWrittenConsolidation)) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  rcases hApp with ⟨hm30, _, _, _, hnot⟩
  have hg := unconditional_maxFanDegree_le_gReqByB D hT hm30
  have hf := dddFaceCount_le_fMaxPlanarNonOuterplanar D
  exact hnot ⟨hg.2.1, hg.2.2, hf⟩

/-- **Exclusion of Summary Cell `.b18E21A1D13` Directly on `D`**:
discharges `CellApplies D (.summary .b18E21A1D13)` using `b18_e2_1_a_1_excluded_on_cover`
whenever the attached leaf has a contiguous `SOO` fan (`HasContiguousAttachedLeaf D`). -/
theorem b18E21A1D13_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .b18E21A1D13))
    (hLeaf : HasContiguousAttachedLeaf D) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  exact b18_e2_1_a_1_excluded_on_cover D hT hApp.1 hApp.2.1 (by omega) hLeaf

/-- **Exclusion of the Unique Frontend Multi-Deep Sub-Box `specB17D2E2C10` (`B=17, d=2, e1=2, c1=c2=0`)**:
discharges `extractDomainPoint D ∈ specB17D2E2C10.toDomainBox` directly via
`b17_d2_e2_c10_c20_excluded_on_cover`. -/
theorem specB17D2E2C10_frontend_subbox_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hIn : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint D ∈ specB17D2E2C10.toDomainBox)
    (hClean : CleanSingleEarLayout D)
    (hpure : pureShellSites D = ∅)
    (hOverlap : ∀ z₁ z₂ : Fin D.m, z₁ ∈ DeepSites D → z₂ ∈ DeepSites D → z₁ ≠ z₂ →
      VoronoiAdjacent D.center z₁ z₂ ∨
      4 ≤ (neighbors D.center z₁ ∩ neighbors D.center z₂ ∩ ShellSites D).card) : False := by
  rw [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff] at hIn
  simp only [specB17D2E2C10, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox,
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff,
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint] at hIn
  exact b17_d2_e2_c10_c20_excluded_on_cover D hT (by omega) (by omega) (by omega)
    hClean (by omega) hpure hOverlap

/-- **Closure of `OutsideMultiDeepCells D`** with Exact Explicit Overflow Boundary:
every `D` (`D.m = 30, 2 ≤ deepCount D`) in `OutsideMultiDeepCells D` is ruled out
directly from:
1. `hTipPos`: no zero-fan-only single-pocket degeneracy (`0 < singlePocketCount D → 1 ≤ maxTipFanDegree D`,
   automatically discharged in `BH` regime by `maxTipFanDegree_pos_of_zeroFanCount_eq_zero`), AND
2. `hOverflow`: refutation of parameter tuples `(B, d, e_1, e_2, a, c_2, c_1)` outside
   `multiDeepFamilyTable` (note `B = 15, e_1 + e_2 > 0` is already unconditionally excluded
   by `unconditional_b15_ooo_empty`, and `B = 18, e_2 = 1, a = 1, d ≤ 3` is excluded by
   `b18_e2_1_a_1_excluded_on_cover`!). -/
theorem outsideMultiDeepCells_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hOut : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.OutsideMultiDeepCells D)
    (hTipPos : 0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D)
    (hOverflow :
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      (D.B = 15 → singleEarCount D = 0 ∧ quadCapCount D = 0) →
      False) : False := by
  rcases (outsideMultiDeepCells_iff_exact D hT hm30).mp hOut with ⟨hc1, hgt0⟩ | hfamF
  · have h1 := hTipPos hc1; omega
  · exact hOverflow hfamF fun hB15 =>
      let h := unconditional_b15_ooo_empty D hT hB15; ⟨h.2.1, h.2.2⟩

/-- **Exclusion of Summary Cell `.topoB151719HConn` Directly on `D`**:
reduces `CellApplies D (.summary .topoB151719HConn)` directly to:
- `d = 1` nonclean at `B ∈ {15, 16}` (already reduced by `d1_nonclean_b15_b16_reduction`), OR
- `OutsideMultiDeepCells D` at `B ∈ {15, 16, 17, 19}` (reduced by `outsideMultiDeepCells_excluded_on_cover`). -/
theorem topoB151719HConn_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB151719HConn))
    (hD1B15 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Nonclean D → D.B = 15 → singleEarCount D = 0 → quadCapCount D = 0 →
      1 ≤ attachedLeafCount D → (∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ 8) → False)
    (hD1B16 : DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.RegimeD1Nonclean D → D.B = 16 → False)
    (hTipPos : 0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D)
    (hOverflow : D.m = 30 → 2 ≤ deepCount D → D.B ≠ 18 →
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      (D.B = 15 → singleEarCount D = 0 ∧ quadCapCount D = 0) → False) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  rcases hApp with ⟨hNonclean, hB15 | hB16⟩ | ⟨hm30, hd2, hBne18, hOut, _, _, _⟩
  · have hr := (d1_nonclean_b15_b16_reduction D hT hNonclean).1 hB15
    exact hD1B15 hNonclean hB15 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  · exact hD1B16 hNonclean hB16
  · exact outsideMultiDeepCells_excluded_on_cover D hT hm30 hOut hTipPos
      (fun hfam h15 => hOverflow hm30 hd2 hBne18 hfam h15)

/-- **Exclusion of Summary Cell `.topoB18M3SGe1HConn` Directly on `D`**:
reduces `CellApplies D (.summary .topoB18M3SGe1HConn)` directly via
`outsideMultiDeepCells_excluded_on_cover` to `hTipPos` and `B = 18` overflow tuples. -/
theorem topoB18M3SGe1HConn_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB18M3SGe1HConn))
    (hTipPos : 0 < singlePocketCount D → 1 ≤ DiskCovering.N30.Lower.Combinatorics.CoveragePartition.maxTipFanDegree D)
    (hOverflowB18 : D.m = 30 → D.B = 18 → 2 ≤ deepCount D →
      ¬ (quadCapCount D = 1 ∧ attachedLeafCount D = 1 ∧ deepCount D ≤ 3) →
      inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false → False) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  rcases hApp with ⟨hm30, hd2, hB18, hOut, hnotCorner⟩
  exact outsideMultiDeepCells_excluded_on_cover D hT hm30 hOut hTipPos
    (fun hfam _ => hOverflowB18 hm30 hB18 hd2 hnotCorner (hB18 ▸ hfam))

end
end DiskCovering.N30.Lower.Residual.Frontend.Realization
