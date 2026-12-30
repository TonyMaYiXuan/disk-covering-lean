module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
import Mathlib.Tactic

@[expose] public section

/-!
Forward physical realization bridge for clean single-deep strict 30-disk covers
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`, `RegimeD1Clean D`)
into `RealizationBridge.D1PhysicalRing` and `OneDeepRing.d1_slab_partition_excluded`:

1. **Deep-Site Radial Tightening, Shell Radial Band & Eq. `(M)` Diamond Geometry**:
   Proves unconditionally on any `d = 1` residual cover `D` that the unique deep
   site `v_0` satisfies `|c_{v_0}| ≤ 5 D.rho - 1` and `0 ≤ s'_0 < 5 - Q_0 < 1 < M_0`,
   every shell site satisfies `Q_0 - 3 < s'_s`, every deep-adjacent shell site
   satisfies `s'_u < 7 - Q_0`, radial half-edges exceed `Q_0 - 4` (and
   `(lo - (7 - Q_0)) / 2` in upper radial bins), and every `2c0` diamond
   `(v_0, u_j, u_{j+1}, o)` satisfies `s'_o < (7 - Q_0) + 2 √(1 - ℓ²)`,
   discharging `OneDeepRing.eqM_diamond_ineq` and `ℓ² ≤ 1 - q_l²`.

2. **CCW Inner-Ring Extraction, Chordless Cycle & Boundary-Fan Decomposition**:
   Extracts the exact CCW cyclic ring `ring: Fin k → Fin D.m` (`k = deg(v_0) ≥ 5`)
   of deep-adjacent shell sites via `VoronoiFullStar.exists_cycle`, proves that
   the inner ring is chordless via `GraphTopology.three_cycle_is_face`, classifies
   every outer ring face as either a direct boundary `SSO` face (`c0`) or a
   pure-shell pocket entry (`SSS`), and builds `D1PocketDecomposition D`
   (including automatic construction `D1PocketDecomposition.ofPureRing` when
   `pureShellSites D = ∅`).

3. **Shifted Face/Boundary Oracle Certification & Dual-Weight Telescoping**:
   Bridges every Delaunay face (`ZSS`, `SSS`, `SSO`, `SOO`) and every boundary
   edge `(O_a, O_{a+1})` to `Oracles.PhysicalBridge` bounds with exact Lagrange
   (`lm`, `nu`, `kp`) and radial-cut (`gil`, `gih`, `gjl`, `gjh`) shifts,
   constructs `Oracles.PhysicalBridge.GlobalDualWeights D` from the ring dual
   parameters, and proves exact telescoping of `H_cyc`, `mu_B`, `Pi*`, `PiS*`,
   `PiTi*`, `PiTo*` and dual multiplier balances.

4. **Forward Constructor (`d1PhysicalRing_of_cover`) & Slab-Partition Exclusion**:
   Constructs `RealizationBridge.D1PhysicalRing D q30Num q30Den cert` directly
   from `D` and concludes `d1_clean_cover_excluded_of_partition` unconditionally.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.Realization

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one
   Q0_gt_four Q0_lt_five rho_lt_upperRadius rho_ge_lower rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem site_decomposition face_count_euler
   deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_sq scaleFactor_pos_lt_one scaledCenter scaledWitness
   scaledNormRadius scaledFootprintHalfAngle scaledPolarGap scaledFaceArea
   scaledSectorArea length_smul_of_pos sqNorm_smul sqDist_smul cross_smul
   angle_smul_of_pos lemma_B1_radial_band lemma_B1_face_circumradius
   lemma_B4_ccw_order starAngleLeft starAngleRight)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS alphaMax
   checkBoundaryTree autoCheckBoundary)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj checkFaceTree autoCheckFace)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (RadialSlab GTMode C2Mode R0Mode C2Side D1Transition D1RingLeafCert
   checkRoleCuts evalScaledFracs evalScaledPiFracs evalEqmFactor
   evalD1TransitionReal evalD1ObjectiveReal D1OracleValid
   checkD1RingLeaf checkD1SlabPartition eqM_diamond_ineq r0ModeCoeff)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy site_partition_card
   deep_site_degree_split deepDegree_lt_deepCount
   boundaryPrev boundaryNext_prev boundaryPrev_next seven_le_boundary
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec
   boundaryEdgeFace_val boundaryEdgeApex_mem_boundary_or_shell
   isOOOBoundaryEdge oooBoundaryEdges shellBoundaryEdges fanDegree
   zeroFanSites zeroFanCount fanDegree_sum_add_ooo_eq_B
   singleEarCount quadCapCount attachedLeafCount
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount
   deepFaces nonDeepFaces deepCoreBoundary deepCoreBoundary_edges_are_SS
   actualDirectedBoundary_eq_boundaryEdges one_deep_degree_bounds
   RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 Q0_eq_u30_frac ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext
   scaled_voronoiAdjacent_sqDist_lt scaled_voronoiAdjacent_length_lt
   physicalBoundaryWeight boundaryEdgeWeight
   ordinary_boundary_le_of_checkTree ordinary_boundary_le_of_autoCheck
   physicalTriangleWeight physicalFaceWeight IsSymmetricFaceSpec
   scaled_face_equidistance scaled_face_normRadius_mem
   physicalTriangleWeight_le_of_checkTree physicalTriangleWeight_le_of_autoCheck
   faceVertexAngle sum_faceVertexAngle_over_vertices
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   dualFaceWeight_eq_physicalFaceWeight
   dualBoundaryWeight_eq_boundaryEdgeWeight
   global_telescoping_zero_of_balanced)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (unique_deep_serves_origin unique_deep_scaledNormRadius_bounds
   cyclic_potential_telescoping D1PhysicalRing
   d1_physical_ring_excluded d1_deep_radius_slab_excluded)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outerEdges outer_edge_face)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (boundary_center_far)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (deepSites shell_far)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq length_vsub_swap
   sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_symm)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   positiveTriangle_positive directedEdges directed_or_swap_iff
   directed_edge_owners directed_edge_unique face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (step)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open scoped BigOperators Classical

/-- Exact numerator of the fixed scale `Q_0 = 1 / upperRadius = 10^9 / 218039432`. -/
def q30Num : Int := 1000000000

/-- Exact denominator of the fixed scale `Q_0 = 1 / upperRadius = 10^9 / 218039432`. -/
def q30Den : Int := 218039432

noncomputable section

theorem q30_div_eq_Q0 : (q30Num : ℝ) / (q30Den : ℝ) = Q0 := by
  unfold q30Num q30Den
  rw [Q0_eq_u30_frac]
  norm_num

/-! ## Section 1: Deep-Site Radial Tightening, Shell Radial Band & Eq. `(M)` Diamond Geometry -/

/-- Elementary Euclidean triangle inequality for `length` on `Point`. -/
theorem length_sub_le_add (p q r : Point) :
    length (vsub p r) ≤ length (vsub p q) + length (vsub q r) := by
  have hsq : sqNorm (vsub p r) ≤ (length (vsub p q) + length (vsub q r)) ^ 2 := by
    have ha := length_sq (vsub p q)
    have hb := length_sq (vsub q r)
    have hdot : dot (vsub p q) (vsub q r) ≤ length (vsub p q) * length (vsub q r) :=
      DiskCovering.Geometry.Basic.dot_le_length_mul _ _
    have hid : sqNorm (vsub p r) =
        sqNorm (vsub p q) + sqNorm (vsub q r) + 2 * dot (vsub p q) (vsub q r) := by
      dsimp [sqNorm, dot, vsub]; ring
    nlinarith
  have hnn : 0 ≤ length (vsub p q) + length (vsub q r) :=
    add_nonneg (length_nonneg _) (length_nonneg _)
  have hpr := length_sq (vsub p r)
  nlinarith [length_nonneg (vsub p r)]

theorem length_le_length_add_dist (p q : Point) :
    length p ≤ length q + length (vsub p q) := by
  have h := length_sub_le_add p q (0, 0)
  have hp : vsub p (0, 0) = p := by ext <;> simp [vsub]
  have hq : vsub q (0, 0) = q := by ext <;> simp [vsub]
  rw [hp, hq] at h
  linarith

theorem length_sub_ge_sub (p q : Point) :
    length p - length q ≤ length (vsub p q) := by
  linarith [length_le_length_add_dist p q]

theorem length_vsub_eq_sqrt_sqDist (p q : Point) :
    length (vsub p q) = Real.sqrt (sqDist p q) := rfl

/-- When `deepCount D = 1`, the unique deep site `v_0` satisfies `DeepSites D = {v_0}`,
lies in `D.interiorSites`, and serves the origin `(0, 0)`. -/
theorem unique_deep_singleton (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1) :
    ∃ v0 : Fin D.m,
      DeepSites D = {v0} ∧
      v0 ∈ D.interiorSites ∧
      VoronoiCell D.center v0 (0, 0) := by
  obtain ⟨v0, hv0_eq, hv0_int, hv0_orig, _, _⟩ :=
    unique_deep_serves_origin D (hT.1.trans upperRadius_lt_quarter) hd1
  exact ⟨v0, hv0_eq, hv0_int, hv0_orig⟩

/-- **Tight Unscaled Deep-Site Origin Bound (`|c_{v_0}| ≤ 5 D.rho - 1`)**:
every point `x` inside the open disk `B(0, 1 - 4 D.rho)` is strictly closer than
`1 - 3 D.rho` to any site covering `x`, so neither boundary owners (`≥ 1 - D.rho`)
nor shell sites (`≥ 1 - 3 D.rho`) can cover `x`; hence the unique deep site `v_0`
covers the entire ball `B̄(0, 1 - 4 D.rho)`, forcing `|c_{v_0}| ≤ 5 D.rho - 1`. -/
theorem unique_deep_origin_dist_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 : Fin D.m} (hv0 : v0 ∈ DeepSites D) :
    length (D.center v0) ≤ 5 * D.rho - 1 := by
  have hdeep_eq : DeepSites D = {v0} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hvw : v0 = w := Finset.mem_singleton.mp (hw ▸ hv0)
    unfold DeepSites; rw [hw, hvw]
  have hq : D.rho < 1 / 4 := hT.1.trans upperRadius_lt_quarter
  have hρpos : 0 < D.rho := rho_pos D
  have h14 : 0 < 1 - 4 * D.rho := by linarith
  have h51 : 0 < 5 * D.rho - 1 := by linarith [hT.2.1]
  by_contra! hgt
  have hlen_pos : 0 < length (D.center v0) := lt_trans h51 hgt
  let ε : ℝ := min ((1 - 4 * D.rho) / 2) ((length (D.center v0) - (5 * D.rho - 1)) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt1 : ε < 1 - 4 * D.rho := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt2 : ε < length (D.center v0) - (5 * D.rho - 1) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let rX : ℝ := 1 - 4 * D.rho - ε
  have hrX_pos : 0 < rX := by dsimp [rX]; linarith
  have hrX_lt1 : rX < 1 := by dsimp [rX]; linarith
  let t : ℝ := rX / length (D.center v0)
  have ht_pos : 0 < t := div_pos hrX_pos hlen_pos
  let x : Point := (-t) • D.center v0
  have hx_len : length x = rX := by
    have hsq : sqNorm x = t ^ 2 * sqNorm (D.center v0) := by
      dsimp [x, sqNorm, Prod.smul_mk]; ring
    unfold length
    rw [hsq, ← length_sq (D.center v0), ← mul_pow,
      Real.sqrt_sq (mul_nonneg ht_pos.le (length_nonneg _))]
    dsimp [t]
    exact div_mul_cancel₀ rX hlen_pos.ne'
  have hx_unit : sqNorm x ≤ 1 := by
    rw [← length_sq x, hx_len]
    nlinarith
  obtain ⟨w, hw_cov⟩ := D.covering.2 x (by simpa [inUnitDisk, sqDist, sqNorm] using hx_unit)
  have hw_dist : length (vsub (D.center w) x) ≤ D.rho := by
    rw [length_vsub_eq_sqrt_sqDist, sqDist_swap]
    have := Real.sqrt_le_sqrt hw_cov
    rwa [Real.sqrt_sq hρpos.le] at this
  have hw_len : length (D.center w) < 1 - 3 * D.rho := by
    have htri := length_le_length_add_dist (D.center w) x
    rw [hx_len] at htri
    dsimp [rX] at htri
    linarith
  have hw_eq : w = v0 := by
    rcases site_trichotomy D w with hb | hs | hd
    · linarith [boundary_center_far D.covering hb]
    · linarith [shell_far D.covering hs]
    · exact Finset.mem_singleton.mp (hdeep_eq ▸ hd)
  subst hw_eq
  have hvsub : vsub (D.center w) x = (1 + t) • D.center w := by
    ext <;> dsimp [x, vsub, Prod.smul_mk] <;> ring
  have hdist_eq : length (vsub (D.center w) x) = length (D.center w) + rX := by
    rw [hvsub, length_smul_of_pos (by linarith)]
    dsimp [t]
    field_simp [hlen_pos.ne']
  rw [hdist_eq] at hw_dist
  dsimp [rX] at hw_dist
  linarith

/-- **Tight Scaled Deep-Site Radial Band (`0 ≤ s'_0 < 5 - Q_0 < 1 < M_0`)**:
directly from `unique_deep_origin_dist_le` and `scaleFactor D.rho < 1`. -/
theorem unique_deep_scaledNormRadius_lt_five_sub_Q0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 : Fin D.m} (hv0 : v0 ∈ DeepSites D) :
    0 ≤ scaledNormRadius D v0 ∧
    scaledNormRadius D v0 < 5 - Q0 ∧
    scaledNormRadius D v0 < 1 ∧
    (1 : ℝ) < M0 ∧
    scaledNormRadius D v0 < M0 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hT.1
  have hu : 0 < upperRadius := upperRadius_pos
  have hlen := unique_deep_origin_dist_le D hT hd1 hv0
  have h51 : 0 < 5 * D.rho - 1 := by linarith [hT.2.1]
  have hsc_len : length (scaledCenter D v0) = scaleFactor D.rho * length (D.center v0) :=
    length_smul_of_pos hlam.1 (D.center v0)
  have hsc_lt : length (scaledCenter D v0) < 5 * upperRadius - 1 := by
    rw [hsc_len]
    have h1 : scaleFactor D.rho * length (D.center v0) ≤ scaleFactor D.rho * (5 * D.rho - 1) :=
      mul_le_mul_of_nonneg_left hlen hlam.1.le
    have h2 : scaleFactor D.rho * (5 * D.rho - 1) < 1 * (5 * D.rho - 1) :=
      mul_lt_mul_of_pos_right hlam.2 h51
    linarith [hT.1]
  have hsr_lt : scaledNormRadius D v0 < 5 - Q0 := by
    unfold scaledNormRadius Q0
    rw [show 5 - 1 / upperRadius = (5 * upperRadius - 1) / upperRadius by field_simp [hu.ne']]
    exact div_lt_div_of_pos_right hsc_lt hu
  have hQ4 := Q0_gt_four
  have hM0 : (1 : ℝ) < M0 := by unfold M0; linarith
  exact ⟨div_nonneg (length_nonneg _) hu.le, hsr_lt, by linarith, hM0, by linarith⟩

/-- **Scaled Shell Radial Lower Bound (`Q_0 - 3 < s'_s`)**:
every shell site `s ∈ ShellSites D` satisfies `1 - 3 U < |c'_s|`, i.e., `Q_0 - 3 < s'_s`,
proved via the exact algebraic identity
`(1 - U²)(1 - 3ρ)² - (1 - 3U)²(1 - ρ²) = 2(U - ρ)(3 - 5(U + ρ) + 3ρU) > 0`. -/
theorem scaled_shell_normRadius_gt_Q0_sub_three (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    1 - 3 * upperRadius < length (scaledCenter D s) ∧
    Q0 - 3 < scaledNormRadius D s := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hT.1
  have hsq := scaleFactor_sq D.radius_nonneg hT.1
  have hu : 0 < upperRadius := upperRadius_pos
  have huq : upperRadius < 1 / 4 := upperRadius_lt_quarter
  have hρq : D.rho < 1 / 4 := hT.1.trans huq
  have hfar : 1 - 3 * D.rho ≤ length (D.center s) := shell_far D.covering hs
  have hden : 0 < 1 - D.rho ^ 2 := by nlinarith [D.radius_nonneg]
  have h13u : 0 < 1 - 3 * upperRadius := by linarith
  have h13r : 0 < 1 - 3 * D.rho := by linarith
  have hmul : 1 - 3 * upperRadius < scaleFactor D.rho * (1 - 3 * D.rho) := by
    have hsq_lt : (1 - 3 * upperRadius) ^ 2 < (scaleFactor D.rho * (1 - 3 * D.rho)) ^ 2 := by
      rw [mul_pow, hsq, div_mul_eq_mul_div, lt_div_iff₀ hden]
      have hid : (1 - upperRadius ^ 2) * (1 - 3 * D.rho) ^ 2 -
          (1 - 3 * upperRadius) ^ 2 * (1 - D.rho ^ 2) =
          2 * (upperRadius - D.rho) * (3 - 5 * (upperRadius + D.rho) + 3 * D.rho * upperRadius) := by
        ring
      have hfac1 : 0 < upperRadius - D.rho := sub_pos.mpr hT.1
      have hfac2 : 0 < 3 - 5 * (upperRadius + D.rho) + 3 * D.rho * upperRadius := by
        nlinarith [D.radius_nonneg]
      have hpos : 0 < 2 * (upperRadius - D.rho) *
          (3 - 5 * (upperRadius + D.rho) + 3 * D.rho * upperRadius) := by positivity
      linarith
    nlinarith [mul_pos hlam.1 h13r]
  have hsc : 1 - 3 * upperRadius < length (scaledCenter D s) := by
    rw [scaledCenter, length_smul_of_pos hlam.1]
    exact hmul.trans_le (mul_le_mul_of_nonneg_left hfar hlam.1.le)
  refine ⟨hsc, ?_⟩
  unfold scaledNormRadius Q0
  rw [show 1 / upperRadius - 3 = (1 - 3 * upperRadius) / upperRadius by field_simp [hu.ne']]
  exact div_lt_div_of_pos_right hsc hu

/-- **Scaled Inner-Ring Upper Radial Bound (`s'_u < 7 - Q_0`)**:
every shell site `u` adjacent to the unique deep site `v_0` satisfies
`|c'_u| ≤ |c'_{v_0}| + |c'_u - c'_{v_0}| < (5 - Q_0) U + 2 U = (7 - Q_0) U`. -/
theorem scaled_deepShell_normRadius_lt_seven_sub_Q0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 u : Fin D.m} (hv0 : v0 ∈ DeepSites D) (hadj : VoronoiAdjacent D.center v0 u) :
    length (scaledCenter D u) < (7 - Q0) * upperRadius ∧
    scaledNormRadius D u < 7 - Q0 := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hv0_lt := (unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hd1 hv0).2.1
  have hv0_len : length (scaledCenter D v0) < (5 - Q0) * upperRadius := by
    unfold scaledNormRadius at hv0_lt
    exact (div_lt_iff₀ hu).mp hv0_lt
  have hdist : length (vsub (scaledCenter D u) (scaledCenter D v0)) < 2 * upperRadius :=
    scaled_voronoiAdjacent_length_lt D hT.1 hadj
  have htri := length_le_length_add_dist (scaledCenter D u) (scaledCenter D v0)
  have hlen_lt : length (scaledCenter D u) < (7 - Q0) * upperRadius := by linarith
  exact ⟨hlen_lt, (div_lt_iff₀ hu).mpr hlen_lt⟩

/-- **Exact `q_4 = Q_0 - 4` Radial Spoke Lower Bound (`|c'_u - c'_{v_0}| / (2 U) > Q_0 - 4`)**:
for every shell site `u` adjacent to `v_0`. -/
theorem scaled_Z_to_R_halfEdge_gt_q4 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 u : Fin D.m} (hv0 : v0 ∈ DeepSites D) (hu_sh : u ∈ ShellSites D) :
    Q0 - 4 < length (vsub (scaledCenter D u) (scaledCenter D v0)) / (2 * upperRadius) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hv0_lt := (unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hd1 hv0).2.1
  have hu_gt := (scaled_shell_normRadius_gt_Q0_sub_three D hT hu_sh).2
  have hv0_len : length (scaledCenter D v0) < (5 - Q0) * upperRadius := (div_lt_iff₀ hu).mp hv0_lt
  have hu_len : (Q0 - 3) * upperRadius < length (scaledCenter D u) := (lt_div_iff₀ hu).mp hu_gt
  have hsub := length_sub_ge_sub (scaledCenter D u) (scaledCenter D v0)
  rw [lt_div_iff₀ (by positivity : 0 < 2 * upperRadius)]
  linarith

/-- **Exact `O-R` Spoke Lower Bound**:
for every boundary owner `o` and every inner-ring shell site `u ~ v_0`:
1. If `lo ≤ scaledNormRadius D o`, then `(lo - (7 - Q_0)) / 2 < |c'_o - c'_u| / (2 U)`.
2. Unconditionally (taking `lo = Q_0 - 1`), `Q_0 - 4 < |c'_o - c'_u| / (2 U)`. -/
theorem scaled_O_to_R_halfEdge_gt (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 u : Fin D.m} (hv0 : v0 ∈ DeepSites D) (hadj : VoronoiAdjacent D.center v0 u)
    (k : Fin D.B) :
    let o := D.boundary.owner k
    (∀ lo : ℝ, lo ≤ scaledNormRadius D o →
      (lo - (7 - Q0)) / 2 <
        length (vsub (scaledCenter D o) (scaledCenter D u)) / (2 * upperRadius)) ∧
    Q0 - 4 < length (vsub (scaledCenter D o) (scaledCenter D u)) / (2 * upperRadius) := by
  intro o
  have hu : 0 < upperRadius := upperRadius_pos
  have hu_lt := (scaled_deepShell_normRadius_lt_seven_sub_Q0 D hT hd1 hv0 hadj).1
  have hgen : ∀ lo : ℝ, lo ≤ scaledNormRadius D o →
      (lo - (7 - Q0)) / 2 <
        length (vsub (scaledCenter D o) (scaledCenter D u)) / (2 * upperRadius) := by
    intro lo hlo
    have ho_ge : lo * upperRadius ≤ length (scaledCenter D o) := (le_div_iff₀ hu).mp hlo
    have hsub := length_sub_ge_sub (scaledCenter D o) (scaledCenter D u)
    rw [lt_div_iff₀ (by positivity : 0 < 2 * upperRadius)]
    linarith
  refine ⟨hgen, ?_⟩
  have hM0 : M0 < scaledNormRadius D o := (lemma_B1_radial_band D hT.1 k).1
  have hq := hgen M0 hM0.le
  have heq : (M0 - (7 - Q0)) / 2 = Q0 - 4 := by unfold M0; ring
  rwa [heq] at hq

/-- Circumcenter-to-midpoint perpendicular distance identity: if `|w - p| = |w - q| < U`,
then letting `M = ((p.1 + q.1)/2, (p.2 + q.2)/2)` and `ℓ = |p - q| / (2 U)`, we have
`|w - M| < U √(1 - ℓ²)`. -/
private theorem circumcenter_to_midpoint_lt {w p q : Point} {U : ℝ}
    (hU : 0 < U) (hp : sqDist p w = sqDist q w) (hR : sqDist p w < U ^ 2) :
    let M : Point := ((p.1 + q.1) / 2, (p.2 + q.2) / 2)
    let ell : ℝ := length (vsub p q) / (2 * U)
    0 ≤ ell ∧ ell < 1 ∧ length (vsub w M) < U * Real.sqrt (1 - ell ^ 2) := by
  intro M ell
  have h2U : 0 < 2 * U := by positivity
  have hell_nn : 0 ≤ ell := div_nonneg (length_nonneg _) h2U.le
  have hpar : sqDist w M + (length (vsub p q) / 2) ^ 2 = (sqDist p w + sqDist q w) / 2 := by
    rw [div_pow, length_sq]
    dsimp [M, sqDist, sqNorm, vsub]
    ring
  have hpar' : sqDist w M + (ell * U) ^ 2 = sqDist p w := by
    have h1 : ell * U = length (vsub p q) / 2 := by dsimp [ell]; field_simp [hU.ne']
    rw [h1, ← hp] at *
    linarith
  have hwm_nn : 0 ≤ sqDist w M := by dsimp [sqDist]; positivity
  have hell_sq_lt : ell ^ 2 < 1 := by
    have h1 : (ell * U) ^ 2 < U ^ 2 := by linarith
    rw [mul_pow] at h1
    nlinarith [sq_pos_of_pos hU]
  have hell_lt1 : ell < 1 := by nlinarith
  have hrad_pos : 0 < 1 - ell ^ 2 := by linarith
  have hwm_sq : sqDist w M < (U * Real.sqrt (1 - ell ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    have : U ^ 2 * (1 - ell ^ 2) = U ^ 2 - (ell * U) ^ 2 := by ring
    linarith
  have hwm_lt : length (vsub w M) < U * Real.sqrt (1 - ell ^ 2) := by
    rw [length_vsub_eq_sqrt_sqDist]
    have h1 := Real.sqrt_lt_sqrt hwm_nn hwm_sq
    rwa [Real.sqrt_sq (mul_nonneg hU.le (Real.sqrt_nonneg _))] at h1
  exact ⟨hell_nn, hell_lt1, hwm_lt⟩

/-- **Exact Geometric `2c0` Eq. `(M)` Diamond & `e0_ub` Chord-Cap Theorem on `D'`**:
whenever a `c0` link edge `{u₁, u₂}` separates an inner `ZSS` face `fZ = {v_0, u₁, u₂}`
from an outer `SSO` face `fO = {O_k, u₁, u₂}`, the five-segment circumcenter chain
`0 → c'_{v_0} → w_{fZ} → M_e → w_{fO} → c'_{O_k}` yields unconditionally:
1. `0 ≤ ℓ < 1` (`ℓ = |c'_{u₁} - c'_{u₂}| / (2 U)`),
2. `s'_{O_k} < (7 - Q_0) + 2 √(1 - ℓ²)`,
3. `0 ≤ (1 - (7 - Q_0)² / 4) - ℓ² - (s'_{O_k}² / 4 - (7 - Q_0) s'_{O_k} / 2)`,
4. For every `0 ≤ ql ≤ (s'_{O_k} - (7 - Q_0)) / 2`, `ℓ² ≤ 1 - ql²`. -/
theorem scaled_c0_diamond_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v0 u1 u2 : Fin D.m} (hv0 : v0 ∈ DeepSites D)
    (k : Fin D.B) (fZ fO : D.Face)
    (hZv0 : v0 ∈ fZ.val) (hZu1 : u1 ∈ fZ.val) (hZu2 : u2 ∈ fZ.val)
    (hOo : D.boundary.owner k ∈ fO.val) (hOu1 : u1 ∈ fO.val) (hOu2 : u2 ∈ fO.val) :
    let o := D.boundary.owner k
    let ell := length (vsub (scaledCenter D u1) (scaledCenter D u2)) / (2 * upperRadius)
    0 ≤ ell ∧ ell < 1 ∧
    scaledNormRadius D o < (7 - Q0) + 2 * Real.sqrt (1 - ell ^ 2) ∧
    0 ≤ (1 - (7 - Q0) ^ 2 / 4) - ell ^ 2 -
        (scaledNormRadius D o ^ 2 / 4 - (7 - Q0) * scaledNormRadius D o / 2) ∧
    (∀ ql : ℝ, 0 ≤ ql → ql ≤ (scaledNormRadius D o - (7 - Q0)) / 2 →
      ell ^ 2 ≤ 1 - ql ^ 2) := by
  intro o ell
  have hu : 0 < upperRadius := upperRadius_pos
  let p0 := scaledCenter D v0
  let p1 := scaledCenter D u1
  let p2 := scaledCenter D u2
  let po := scaledCenter D o
  let wZ := scaledWitness D fZ
  let wO := scaledWitness D fO
  let M : Point := ((p1.1 + p2.1) / 2, (p1.2 + p2.2) / 2)
  have hRZ_lt : length (vsub wZ (scaledCenter D (fZ.labels 0))) < upperRadius :=
    (div_lt_one hu).mp (lemma_B1_face_circumradius D hT.1 fZ (fZ.labels_mem 0))
  have hRO_lt : length (vsub wO (scaledCenter D (fO.labels 0))) < upperRadius :=
    (div_lt_one hu).mp (lemma_B1_face_circumradius D hT.1 fO (fO.labels_mem 0))
  have hRZ_sq : (length (vsub wZ (scaledCenter D (fZ.labels 0)))) ^ 2 < upperRadius ^ 2 := by
    nlinarith [length_nonneg (vsub wZ (scaledCenter D (fZ.labels 0)))]
  have hRO_sq : (length (vsub wO (scaledCenter D (fO.labels 0)))) ^ 2 < upperRadius ^ 2 := by
    nlinarith [length_nonneg (vsub wO (scaledCenter D (fO.labels 0)))]
  have hZ1 : sqDist p1 wZ = (length (vsub wZ (scaledCenter D (fZ.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fZ hZu1
  have hZ2 : sqDist p2 wZ = (length (vsub wZ (scaledCenter D (fZ.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fZ hZu2
  have hZ0 : sqDist p0 wZ = (length (vsub wZ (scaledCenter D (fZ.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fZ hZv0
  have hO1 : sqDist p1 wO = (length (vsub wO (scaledCenter D (fO.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fO hOu1
  have hO2 : sqDist p2 wO = (length (vsub wO (scaledCenter D (fO.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fO hOu2
  have hOo_eq : sqDist po wO = (length (vsub wO (scaledCenter D (fO.labels 0)))) ^ 2 :=
    scaled_face_equidistance D fO hOo
  have hmidZ := circumcenter_to_midpoint_lt hu (hZ1.trans hZ2.symm) (hZ1 ▸ hRZ_sq)
  have hmidO := circumcenter_to_midpoint_lt hu (hO1.trans hO2.symm) (hO1 ▸ hRO_sq)
  have hlen_p0_wZ : length (vsub wZ p0) < upperRadius := by
    rw [length_vsub_eq_sqrt_sqDist, sqDist_swap, hZ0,
      Real.sqrt_sq (length_nonneg _)]
    exact hRZ_lt
  have hlen_po_wO : length (vsub po wO) < upperRadius := by
    rw [length_vsub_eq_sqrt_sqDist, hOo_eq,
      Real.sqrt_sq (length_nonneg _)]
    exact hRO_lt
  have hlen_p0 : length p0 < (5 - Q0) * upperRadius :=
    (div_lt_iff₀ hu).mp (unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hd1 hv0).2.1
  have hchain : length po ≤ length p0 + length (vsub wZ p0) + length (vsub wZ M) +
      length (vsub wO M) + length (vsub po wO) := by
    have h1 := length_le_length_add_dist po wO
    have h2 := length_le_length_add_dist wO M
    have h3 := length_le_length_add_dist M wZ
    have h4 := length_le_length_add_dist wZ p0
    rw [length_vsub_swap M wZ] at h3
    linarith
  have hpo_lt : length po < ((7 - Q0) + 2 * Real.sqrt (1 - ell ^ 2)) * upperRadius := by
    have hz := hmidZ.2.2
    have ho := hmidO.2.2
    change length (vsub wZ M) < upperRadius * Real.sqrt (1 - ell ^ 2) at hz
    change length (vsub wO M) < upperRadius * Real.sqrt (1 - ell ^ 2) at ho
    linarith
  have hdiam : scaledNormRadius D o < (7 - Q0) + 2 * Real.sqrt (1 - ell ^ 2) :=
    (div_lt_iff₀ hu).mpr hpo_lt
  have hM0 : Q0 - 1 ≤ scaledNormRadius D o := (lemma_B1_radial_band D hT.1 k).1.le
  have heqm := eqM_diamond_ineq Q0_gt_four hM0 hmidZ.1 hmidZ.2.1.le hdiam.le
  refine ⟨hmidZ.1, hmidZ.2.1, hdiam, heqm, ?_⟩
  intro ql hql0 hql_le
  have h1 : ql ≤ Real.sqrt (1 - ell ^ 2) := by linarith
  have hsq : ql ^ 2 ≤ (Real.sqrt (1 - ell ^ 2)) ^ 2 := by nlinarith
  have hrad : 0 ≤ 1 - ell ^ 2 := by nlinarith [hmidZ.1, hmidZ.2.1]
  rw [Real.sq_sqrt hrad] at hsq
  linarith

/-! ### Exact Per-Role Rational Radial Cut-Point Classifier -/

/-- Rational lower cut-point of bin `b` in a cut list `cuts` (`none` for `b = 0`). -/
def roleLoCut (cuts : List (Int × Int)) (b : Nat) : Option (Int × Int) :=
  match b with
  | 0 => none
  | m + 1 => cuts[m]?

/-- Rational upper cut-point of bin `b` in a cut list `cuts` (`none` for `b ≥ cuts.length`). -/
def roleHiCut (cuts : List (Int × Int)) (b : Nat) : Option (Int × Int) :=
  cuts[b]?

/-- Classify a real radius `s` into its unique radial cut-point bin `b ≤ cuts.length`:
the first index `b` whose upper cut satisfies `s ≤ c_b`, or `cuts.length` if `s`
exceeds all cut points. -/
noncomputable def binOfRadius : List (Int × Int) → ℝ → Nat
  | [], _ => 0
  | (cn, cd) :: rest, s =>
      if s ≤ (cn : ℝ) / (cd : ℝ) then 0 else 1 + binOfRadius rest s

/-- Exact enclosure theorem for `binOfRadius`: for any cut list `cuts` and real `s`,
`b:= binOfRadius cuts s` satisfies `b ≤ cuts.length`, `lo ≤ s` whenever `roleLoCut cuts b = some lo`,
and `s ≤ hi` whenever `roleHiCut cuts b = some hi`. -/
theorem binOfRadius_bounds (cuts : List (Int × Int)) (s : ℝ) :
    let b := binOfRadius cuts s
    b ≤ cuts.length ∧
    (∀ cn cd : Int, roleLoCut cuts b = some (cn, cd) → (cn : ℝ) / (cd : ℝ) ≤ s) ∧
    (∀ cn cd : Int, roleHiCut cuts b = some (cn, cd) → s ≤ (cn : ℝ) / (cd : ℝ)) := by
  induction cuts with
  | nil =>
    simp [binOfRadius, roleLoCut, roleHiCut]
  | cons hd rest ih =>
    rcases hd with ⟨n0, d0⟩
    by_cases hle : s ≤ (n0 : ℝ) / (d0 : ℝ)
    · simp only [binOfRadius, hle, ↓reduceIte, List.length_cons, Nat.zero_le, true_and,
        roleLoCut, roleHiCut, reduceCtorEq, false_implies, implies_true]
      intro cn cd hsome
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact hle
    · have hgt : (n0 : ℝ) / (d0 : ℝ) < s := lt_of_not_ge hle
      simp only [binOfRadius, hle, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro cn cd hlo
        unfold roleLoCut at hlo
        cases hb : binOfRadius rest s with
        | zero =>
          rw [hb] at hlo
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hlo
          rcases hlo with ⟨rfl, rfl⟩
          exact hgt.le
        | succ m =>
          rw [hb] at hlo
          have hlo' : roleLoCut rest (m + 1) = some (cn, cd) := by
            simpa [roleLoCut, Nat.add_comm] using hlo
          exact ih.2.1 cn cd (hb.symm ▸ hlo')
      · intro cn cd hhi
        unfold roleHiCut at hhi
        rw [Nat.add_comm] at hhi
        have hhi' : roleHiCut rest (binOfRadius rest s) = some (cn, cd) := by
          simpa [roleHiCut] using hhi
        exact ih.2.2 cn cd hhi'

/-! ## Section 2: Unconditional Inner-Ring Extraction, Chordless Cycle & Boundary-Fan Structure -/

/-- Exact equality `deepShellSites D = neighbors D.center v0` when `DeepSites D = {v0}`. -/
theorem deepShellSites_eq_neighbors_v0 {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v0 : Fin D.m} (hdeep : DeepSites D = {v0}) :
    deepShellSites D = neighbors D.center v0 := by
  have hv0 : v0 ∈ DeepSites D := by rw [hdeep]; simp
  ext s
  simp only [deepShellSites, Finset.mem_filter, hdeep, Finset.mem_singleton,
    exists_eq_left, mem_neighbors]
  constructor
  · rintro ⟨_, hadj⟩; exact hadj.symm
  · intro hadj
    have hsub := (deep_site_degree_split D hv0).1 (mem_neighbors.mpr hadj)
    have hns : s ∉ DeepSites D := by
      rw [hdeep, Finset.mem_singleton]; exact hadj.1.symm
    exact ⟨(Finset.mem_union.mp hsub).resolve_right hns, hadj.symm⟩

theorem deepShellSites_union_pureShellSites {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) :
    deepShellSites D ∪ pureShellSites D = ShellSites D ∧
    Disjoint (deepShellSites D) (pureShellSites D) := by
  constructor
  · ext s
    simp only [deepShellSites, pureShellSites, Finset.mem_union, Finset.mem_filter]
    by_cases hs : s ∈ ShellSites D
    · simp only [hs, true_and, iff_true]
      by_cases hex : ∃ v ∈ DeepSites D, VoronoiAdjacent D.center s v
      · exact Or.inl hex
      · push Not at hex; exact Or.inr hex
    · simp [hs]
  · rw [Finset.disjoint_left]
    intro s hd hp
    obtain ⟨_, v, hv, hadj⟩ := Finset.mem_filter.mp hd
    exact (Finset.mem_filter.mp hp).2 v hv hadj

theorem pureShellSites_card_eq (D : RadialStrictVoronoiCover 30 radius)
    (hR : RegimeD1Clean D) {v0 : Fin D.m} (hv0 : v0 ∈ DeepSites D) :
    (deepShellSites D).card = siteDegree D v0 ∧
    (pureShellSites D).card = 29 - D.B - siteDegree D v0 := by
  have hdeep : DeepSites D = {v0} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hR.2.1
    have hvw : v0 = w := Finset.mem_singleton.mp (hw ▸ hv0)
    unfold DeepSites; rw [hw, hvw]
  have hds : (deepShellSites D).card = siteDegree D v0 := by
    rw [deepShellSites_eq_neighbors_v0 D hdeep]; rfl
  have hun := deepShellSites_union_pureShellSites D
  have hsum : (deepShellSites D).card + (pureShellSites D).card = shellCount D := by
    rw [← Finset.card_union_of_disjoint hun.2, hun.1]; rfl
  have hsd := site_decomposition D
  have hm := hR.1
  have hd1 := hR.2.1
  exact ⟨hds, by omega⟩

/-- Helper on `Fin k` (`k ≥ 5`): predecessor index `(j + k - 1) % k`. -/
def ringPrev {k : ℕ} (hk : 0 < k) (j : Fin k) : Fin k :=
  ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk⟩

theorem finRotate_ringPrev {k : ℕ} (hk : 0 < k) (j : Fin k) :
    finRotate k (ringPrev hk j) = j := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  dsimp [ringPrev]
  have hj := j.isLt
  rw [Nat.mod_add_mod, show j.val + k - 1 + 1 = j.val + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem ringPrev_finRotate {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ringPrev hk (finRotate k j) = j :=
  (finRotate k).injective (by rw [finRotate_ringPrev hk])

theorem finRotate_ne_self_of_two_le {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    finRotate k j ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  have hj := j.isLt
  by_cases hlt : j.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : j.val + 1 = k := by omega
    rw [this, Nat.mod_self] at hv; omega

theorem finRotate_two_ne_self_of_three_le {k : ℕ} (hk : 3 ≤ k) (j : Fin k) :
    finRotate k (finRotate k j) ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    Nat.mod_add_mod] at hv
  have hj := j.isLt
  by_cases hlt : j.val + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (j.val + 2) % k = j.val + 2 - k := by
      rw [← Nat.mod_eq_of_lt (show j.val + 2 - k < k by omega),
        ← Nat.add_mod_right (j.val + 2 - k) k,
        show j.val + 2 - k + k = j.val + 2 by omega]
    rw [hsub] at hv; omega

theorem finRotate_three_ne_self_of_four_le {k : ℕ} (hk : 4 ≤ k) (j : Fin k) :
    finRotate k (finRotate k (finRotate k j)) ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc] at hv
  have hj := j.isLt
  by_cases hlt : j.val + 3 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (j.val + 3) % k = j.val + 3 - k := by
      rw [← Nat.mod_eq_of_lt (show j.val + 3 - k < k by omega),
        ← Nat.add_mod_right (j.val + 3 - k) k,
        show j.val + 3 - k + k = j.val + 3 by omega]
    rw [hsub] at hv; omega

/-- Complete unconditionally extracted inner-ring structure around the unique deep
site `v_0` of any clean single-deep residual cover `D`. -/
structure D1InnerRing (D : RadialStrictVoronoiCover 30 radius) where
  v0 : Fin D.m
  v0_deep : DeepSites D = {v0}
  v0_int : v0 ∈ D.interiorSites
  k : ℕ
  hk_eq : k = siteDegree D v0
  hk5 : 5 ≤ k
  hk_le : k ≤ shellCount D
  ring : Fin k → Fin D.m
  ringFaces : Fin k ≃ IncidentFace D.center v0
  ring_inj : Function.Injective ring
  ring_surj : Finset.univ.image ring = deepShellSites D
  ring_adj_v0 : ∀ j : Fin k, VoronoiAdjacent D.center v0 (ring j)
  ringFace_val : ∀ j : Fin k, (ringFaces j).val.val = {v0, ring j, ring (finRotate k j)}
  ringFace_edges : ∀ j : Fin k,
    directedEdges (positiveTriangle (ringFaces j).val) =
      {(v0, ring j), (ring j, ring (finRotate k j)), (ring (finRotate k j), v0)}

/-- Unconditional construction of `D1InnerRing D` from `ResidualTarget D` and `RegimeD1Clean D`. -/
def D1InnerRing.ofCover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) : D1InnerRing D := by
  have huniq := unique_deep_singleton D hT hR.2.1
  let v0 : Fin D.m := huniq.choose
  have hv0_spec := huniq.choose_spec
  have hv0_mem : v0 ∈ DeepSites D := hv0_spec.1.symm ▸ Finset.mem_singleton_self v0
  have hdeg := hR.2.2.2.2.2 v0 hv0_mem
  let k : ℕ := siteDegree D v0
  have hv0_nb : v0 ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v0).mp hv0_spec.2.1
  have hcyc_ex := exists_cycle (k := k) D.normalizedCover hv0_nb rfl
  let u : Fin k → Neighbor D.center v0 := hcyc_ex.choose
  let F : Fin k ≃ IncidentFace D.center v0 := hcyc_ex.choose_spec.choose
  have hcyc := hcyc_ex.choose_spec.choose_spec
  have hu_inj : Function.Injective (fun j : Fin k => (u j).val) := by
    intro a b hab
    have hu_eq : hcyc_ex.choose a = hcyc_ex.choose b := Subtype.ext hab
    have hF : F a = F b := by
      dsimp only [F]
      rw [(hcyc a).2, (hcyc b).2, hu_eq]
    exact F.injective hF
  have hu_surj : Finset.univ.image (fun j : Fin k => (u j).val) = deepShellSites D := by
    rw [deepShellSites_eq_neighbors_v0 D hv0_spec.1]
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_neighbors.mpr (u j).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  exact
    { v0 := v0
      v0_deep := hv0_spec.1
      v0_int := hv0_spec.2.1
      k := k
      hk_eq := rfl
      hk5 := hdeg.1
      hk_le := hdeg.2
      ring := fun j => (u j).val
      ringFaces := F
      ring_inj := hu_inj
      ring_surj := hu_surj
      ring_adj_v0 := fun j => (u j).property
      ringFace_val := fun j => by
        rw [(hcyc j).2, (step D.normalizedCover hv0_nb (u j)).complete_faces, (hcyc j).1]
      ringFace_edges := fun j => by
        rw [(hcyc j).2, step_edges D.normalizedCover hv0_nb (u j), (hcyc j).1] }

namespace D1InnerRing

variable {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D)

theorem v0_mem_deep : R.v0 ∈ DeepSites D := by
  rw [R.v0_deep]; simp

theorem k_pos : 0 < R.k := by have := R.hk5; omega

theorem ring_mem_deepShell (j : Fin R.k) : R.ring j ∈ deepShellSites D := by
  rw [← R.ring_surj]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem ring_mem_shell (j : Fin R.k) : R.ring j ∈ ShellSites D :=
  (Finset.mem_filter.mp (R.ring_mem_deepShell j)).1

theorem ring_ne_v0 (j : Fin R.k) : R.ring j ≠ R.v0 :=
  (R.ring_adj_v0 j).1.symm

theorem ring_adj_next (j : Fin R.k) :
    VoronoiAdjacent D.center (R.ring j) (R.ring (finRotate R.k j)) := by
  have hne : R.ring j ≠ R.ring (finRotate R.k j) :=
    R.ring_inj.ne (finRotate_ne_self_of_two_le (by have := R.hk5; omega) j).symm
  exact adjacent_of_face D (R.ringFaces j).val hne
    (by rw [R.ringFace_val j]; simp) (by rw [R.ringFace_val j]; simp)

/-- `deepFaces D` is exactly the image of `R.ringFaces` (cardinality `k`). -/
theorem deepFaces_eq_ringFaces :
    deepFaces D = Finset.univ.image (fun j : Fin R.k => (R.ringFaces j).val) := by
  ext f
  simp only [deepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    R.v0_deep, Finset.disjoint_singleton_right, not_not, Finset.mem_image]
  constructor
  · intro hv
    refine ⟨R.ringFaces.symm ⟨f, hv⟩, ?_⟩
    exact congrArg Subtype.val (R.ringFaces.apply_symm_apply ⟨f, hv⟩)
  · rintro ⟨j, rfl⟩
    exact (R.ringFaces j).property

theorem deepFaces_card : (deepFaces D).card = R.k := by
  rw [R.deepFaces_eq_ringFaces, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact R.ringFaces.injective (Subtype.ext hab)

/-- `deepCoreBoundary D` is the exact directed CCW `k`-cycle `{(ring j, ring (j+1))}`. -/
theorem deepCoreBoundary_eq_ringEdges :
    deepCoreBoundary D =
      Finset.univ.image (fun j : Fin R.k => (R.ring j, R.ring (finRotate R.k j))) := by
  have h5 := R.hk5
  ext e
  rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D]
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges,
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges,
    Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, hf, hef⟩, hnotrev⟩
    rw [R.deepFaces_eq_ringFaces] at hf
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
    rw [R.ringFace_edges j] at hef
    simp only [Finset.mem_insert, Finset.mem_singleton] at hef
    rcases hef with rfl | rfl | rfl
    · exfalso
      apply hnotrev
      refine ⟨(R.ringFaces (ringPrev R.k_pos j)).val, ?_, ?_⟩
      · rw [R.deepFaces_eq_ringFaces]
        exact Finset.mem_image.mpr ⟨ringPrev R.k_pos j, Finset.mem_univ _, rfl⟩
      · rw [R.ringFace_edges (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]
        simp [Prod.swap]
    · exact ⟨j, rfl⟩
    · exfalso
      apply hnotrev
      refine ⟨(R.ringFaces (finRotate R.k j)).val, ?_, ?_⟩
      · rw [R.deepFaces_eq_ringFaces]
        exact Finset.mem_image.mpr ⟨finRotate R.k j, Finset.mem_univ _, rfl⟩
      · rw [R.ringFace_edges (finRotate R.k j)]
        simp [Prod.swap]
  · rintro ⟨j, rfl⟩
    refine ⟨⟨(R.ringFaces j).val, ?_, ?_⟩, ?_⟩
    · rw [R.deepFaces_eq_ringFaces]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    · rw [R.ringFace_edges j]; simp
    · rintro ⟨f, hf, hrev⟩
      rw [R.deepFaces_eq_ringFaces] at hf
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
      rw [R.ringFace_edges i] at hrev
      simp only [Prod.swap, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hrev
      rcases hrev with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact R.ring_ne_v0 (finRotate R.k j) h1
      · have hi1 : finRotate R.k j = i := R.ring_inj h1
        have hi2 : j = finRotate R.k i := R.ring_inj h2
        rw [← hi1] at hi2
        exact finRotate_two_ne_self_of_three_le (by omega) j hi2.symm
      · exact R.ring_ne_v0 j h2

/-- **Chordless Inner-Ring Theorem**: via `GraphTopology.three_cycle_is_face` and `k ≥ 5`,
two inner-ring shell sites `ring a, ring b` are Voronoi-adjacent iff they are consecutive
along the CCW `k`-cycle around `v_0`. -/
theorem ring_chordless (a b : Fin R.k) :
    VoronoiAdjacent D.center (R.ring a) (R.ring b) ↔
      b = finRotate R.k a ∨ a = finRotate R.k b := by
  constructor
  · intro hab
    obtain ⟨f, hf⟩ := three_cycle_is_face D (R.ring_adj_v0 a) hab (R.ring_adj_v0 b).symm
    have hvf : R.v0 ∈ f.val := by rw [hf]; simp
    let i : Fin R.k := R.ringFaces.symm ⟨f, hvf⟩
    have hFi : (R.ringFaces i).val = f := congrArg Subtype.val (R.ringFaces.apply_symm_apply ⟨f, hvf⟩)
    have hset : ({R.v0, R.ring i, R.ring (finRotate R.k i)} : Finset (Fin D.m)) =
        {R.v0, R.ring a, R.ring b} := by
      rw [← R.ringFace_val i, hFi, hf]
    have ha_mem : R.ring a ∈ ({R.v0, R.ring i, R.ring (finRotate R.k i)} : Finset (Fin D.m)) := by
      rw [hset]; simp
    have hb_mem : R.ring b ∈ ({R.v0, R.ring i, R.ring (finRotate R.k i)} : Finset (Fin D.m)) := by
      rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have ha' := ha_mem.resolve_left (R.ring_ne_v0 a)
    have hb' := hb_mem.resolve_left (R.ring_ne_v0 b)
    rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
    · exfalso; exact hab.1 (ha1.trans hb1.symm)
    · left; rw [R.ring_inj ha1, R.ring_inj hb2]
    · right; rw [R.ring_inj ha2, R.ring_inj hb1]
    · exfalso; exact hab.1 (ha2.trans hb2.symm)
  · rintro (rfl | rfl)
    · exact R.ring_adj_next a
    · exact (R.ring_adj_next b).symm

/-- Every inner-ring edge `(ring j, ring (j+1))` has a unique outer adjacent face
in `nonDeepFaces D` carrying the reverse directed edge `(ring (j+1), ring j)`. -/
theorem exists_unique_outerRingFace (j : Fin R.k) :
    ∃! f : D.Face,
      f ∈ nonDeepFaces D ∧
      (R.ring (finRotate R.k j), R.ring j) ∈ directedEdges (positiveTriangle f) := by
  have he : (R.ring j, R.ring (finRotate R.k j)) ∈ deepCoreBoundary D := by
    rw [R.deepCoreBoundary_eq_ringEdges]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hrev := (deepCoreBoundary_edges_are_SS D he).2.2.2
  obtain ⟨f, hf_nd, hfed⟩ := Finset.mem_biUnion.mp hrev
  refine ⟨f, ⟨hf_nd, hfed⟩, ?_⟩
  intro g ⟨_, hged⟩
  exact directed_edge_unique D.normalizedCover g f _ hged hfed

/-- The unique outer face across inner-ring edge `j: Fin R.k`. -/
def outerRingFace (j : Fin R.k) : D.Face :=
  (R.exists_unique_outerRingFace j).choose

theorem outerRingFace_nonDeep (j : Fin R.k) :
    R.outerRingFace j ∈ nonDeepFaces D :=
  (R.exists_unique_outerRingFace j).choose_spec.1.1

theorem outerRingFace_edge (j : Fin R.k) :
    (R.ring (finRotate R.k j), R.ring j) ∈ directedEdges (positiveTriangle (R.outerRingFace j)) :=
  (R.exists_unique_outerRingFace j).choose_spec.1.2

theorem outerRingFace_unique (j : Fin R.k) {f : D.Face}
    (hf : (R.ring (finRotate R.k j), R.ring j) ∈ directedEdges (positiveTriangle f)) :
    f = R.outerRingFace j :=
  directed_edge_unique D.normalizedCover f (R.outerRingFace j) _ hf (R.outerRingFace_edge j)

/-- The canonical third (outer apex) vertex of `R.outerRingFace j`. -/
def outerRingApex (j : Fin R.k) : Fin D.m :=
  (directed_edge_owners D.normalizedCover (R.outerRingFace j) (R.outerRingFace_edge j)).choose

theorem outerRingApex_spec (j : Fin R.k) :
    R.outerRingApex j ∈ (R.outerRingFace j).val ∧
    R.ring (finRotate R.k j) ∈ (R.outerRingFace j).val ∧
    R.ring j ∈ (R.outerRingFace j).val ∧
    R.ring (finRotate R.k j) ≠ R.ring j ∧
    R.ring j ≠ R.outerRingApex j ∧
    R.ring (finRotate R.k j) ≠ R.outerRingApex j ∧
    0 < orient (D.center (R.ring (finRotate R.k j))) (D.center (R.ring j))
      (D.center (R.outerRingApex j)) :=
  (directed_edge_owners D.normalizedCover (R.outerRingFace j) (R.outerRingFace_edge j)).choose_spec

theorem outerRingFace_val (j : Fin R.k) :
    (R.outerRingFace j).val = {R.outerRingApex j, R.ring (finRotate R.k j), R.ring j} := by
  have hs := R.outerRingApex_spec j
  exact face_vertices_of_three D.normalizedCover (R.outerRingFace j)
    hs.2.2.2.2.2.1.symm hs.2.2.2.2.1.symm hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.1

theorem outerRingFace_edges (j : Fin R.k) :
    directedEdges (positiveTriangle (R.outerRingFace j)) =
      {(R.ring (finRotate R.k j), R.ring j),
       (R.ring j, R.outerRingApex j),
       (R.outerRingApex j, R.ring (finRotate R.k j))} := by
  let f := R.outerRingFace j
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hval := R.outerRingFace_val j
  have hmem (x : Fin D.m) (hx : x ∈ t.vertices) :
      x = R.outerRingApex j ∨ x = R.ring (finRotate R.k j) ∨ x = R.ring j := by
    rw [positiveTriangle_vertices f, hval] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hed : (R.ring (finRotate R.k j), R.ring j) ∈ directedEdges t := R.outerRingFace_edge j
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hed
  change directedEdges t = _
  rcases hed with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc := hmem t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hc' : t.c = R.outerRingApex j := by
      rcases hc with h | h | h
      · exact h
      · exact (ht.2.2.1 (h.trans h1)).elim
      · exact (ht.2.1.1 (h.trans h2).symm).elim
    rw [directedEdges, ← h1, ← h2, hc']
  · have ha := hmem t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have ha' : t.a = R.outerRingApex j := by
      rcases ha with h | h | h
      · exact h
      · exact (ht.1.1 (h.trans h1)).elim
      · exact (ht.2.2.1 (h.trans h2).symm).elim
    rw [directedEdges, ← h1, ← h2, ha']
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have hb := hmem t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hb' : t.b = R.outerRingApex j := by
      rcases hb with h | h | h
      · exact h
      · exact (ht.2.1.1 (h.trans h1)).elim
      · exact (ht.1.1 (h.trans h2).symm).elim
    rw [directedEdges, ← h1, ← h2, hb']
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **Exact Outer-Apex Trichotomy**: for every inner-ring edge `(ring j, ring (j+1))`,
`outerRingApex j` is NEVER `v_0` and NEVER another inner-ring vertex (by `ring_chordless`
and `k ≥ 5`), so it is ALWAYS either a boundary owner (`c0` transition) or a pure-shell
pocket vertex (`SSS` pocket entry). -/
theorem outerRingApex_mem_boundary_or_pureShell (j : Fin R.k) :
    R.outerRingApex j ∈ BoundarySites D ∨ R.outerRingApex j ∈ pureShellSites D := by
  have hs := R.outerRingApex_spec j
  have h5 := R.hk5
  rcases site_trichotomy D (R.outerRingApex j) with hb | hsh | hd
  · exact Or.inl hb
  · have hun := deepShellSites_union_pureShellSites D
    rw [← hun.1, Finset.mem_union] at hsh
    rcases hsh with hds | hps
    · exfalso
      rw [← R.ring_surj] at hds
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hds
      have hadj1 : VoronoiAdjacent D.center (R.ring j) (R.ring i) := by
        rw [hi]; exact adjacent_of_face D (R.outerRingFace j) hs.2.2.2.2.1 hs.2.2.1 hs.1
      have hadj2 : VoronoiAdjacent D.center (R.ring (finRotate R.k j)) (R.ring i) := by
        rw [hi]; exact adjacent_of_face D (R.outerRingFace j) hs.2.2.2.2.2.1 hs.2.1 hs.1
      have h1 := (R.ring_chordless j i).mp hadj1
      have h2 := (R.ring_chordless (finRotate R.k j) i).mp hadj2
      rcases h1 with h1a | hj_eq
      · exact hs.2.2.2.2.2.1 (by rw [← h1a]; exact hi)
      · rcases h2 with h2a | h2b
        · exact finRotate_three_ne_self_of_four_le (by omega) i (by rw [← hj_eq, ← h2a])
        · have hij : j = i := (finRotate R.k).injective h2b
          exact hs.2.2.2.2.1 ((congrArg R.ring hij).trans hi)
    · exact Or.inr hps
  · exfalso
    have hdisj := (Finset.mem_filter.mp (R.outerRingFace_nonDeep j)).2
    exact Finset.disjoint_left.mp hdisj hs.1 hd

end D1InnerRing

/-! ### Four-Class Non-Deep Face Partition & Clean Outer-Boundary Structure -/

/-- Actual non-deep Delaunay faces with `0` boundary owners (`SSS` faces). -/
def sssFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (nonDeepFaces D).filter (fun f => (f.val ∩ BoundarySites D).card = 0)

/-- Actual non-deep Delaunay faces with `1` boundary owner (`SSO` faces). -/
def ssoFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (nonDeepFaces D).filter (fun f => (f.val ∩ BoundarySites D).card = 1)

/-- Actual non-deep Delaunay faces with `2` boundary owners (`SOO` faces). -/
def sooFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (nonDeepFaces D).filter (fun f => (f.val ∩ BoundarySites D).card = 2)

/-- Actual non-deep Delaunay faces with `3` boundary owners (`OOO` faces). -/
def oooFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (nonDeepFaces D).filter (fun f => (f.val ∩ BoundarySites D).card = 3)

/-- Predicate stating that `D` has no internal `OO` chords: every Voronoi edge
between two boundary owners is an outer boundary edge `(O_a, O_{a+1})`. -/
def NoBoundaryChords {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Prop :=
  ∀ a b : Fin D.B,
    VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b) →
    b = D.boundary.next a ∨ a = D.boundary.next b

/-- Every boundary edge `a: Fin D.B` on a clean outer boundary (`oooBoundaryEdges D = ∅`)
has CCW directed edges `{(O_a, O_{a+1}), (O_{a+1}, s), (s, O_a)}` with `s ∈ ShellSites D`. -/
theorem boundaryEdgeFace_edges_of_clean {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hClean : oooBoundaryEdges D = ∅) (a : Fin D.B) :
    boundaryEdgeApex D a ∈ ShellSites D ∧
    directedEdges (positiveTriangle (boundaryEdgeFace D a)) =
      {(D.boundary.owner a, D.boundary.owner (D.boundary.next a)),
       (D.boundary.owner (D.boundary.next a), boundaryEdgeApex D a),
       (boundaryEdgeApex D a, D.boundary.owner a)} := by
  have hs : boundaryEdgeApex D a ∈ ShellSites D := by
    rcases boundaryEdgeApex_mem_boundary_or_shell D a with hb | hs
    · exfalso
      have hmem : a ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb⟩
      rw [hClean] at hmem
      exact Finset.notMem_empty a hmem
    · exact hs
  refine ⟨hs, ?_⟩
  obtain ⟨f, hf⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half a
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hf
  have hfeq : f = boundaryEdgeFace D a := boundaryEdgeFace_unique D a ha hb
  rw [hfeq] at hf
  let t := positiveTriangle (boundaryEdgeFace D a)
  have ht := positiveTriangle_valid D.normalizedCover (boundaryEdgeFace D a)
  have hval := boundaryEdgeFace_val D a
  have hmem (x : Fin D.m) (hx : x ∈ t.vertices) :
      x = D.boundary.owner a ∨ x = D.boundary.owner (D.boundary.next a) ∨
        x = boundaryEdgeApex D a := by
    rw [positiveTriangle_vertices, hval] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  change (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈ directedEdges t at hf
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
  change directedEdges t = _
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc := hmem t.c (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hc' : t.c = boundaryEdgeApex D a := by
      rcases hc with h | h | h
      · exact (ht.2.2.1 (h.trans h1)).elim
      · exact (ht.2.1.1 (h.trans h2).symm).elim
      · exact h
    rw [directedEdges, ← h1, ← h2, hc']
  · have ha' := hmem t.a (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have ha'' : t.a = boundaryEdgeApex D a := by
      rcases ha' with h | h | h
      · exact (ht.1.1 (h.trans h1)).elim
      · exact (ht.2.2.1 (h.trans h2).symm).elim
      · exact h
    rw [directedEdges, ← h1, ← h2, ha'']
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · have hb' := hmem t.b (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])
    have hb'' : t.b = boundaryEdgeApex D a := by
      rcases hb' with h | h | h
      · exact (ht.2.1.1 (h.trans h1)).elim
      · exact (ht.1.1 (h.trans h2).symm).elim
      · exact h
    rw [directedEdges, ← h1, ← h2, hb'']
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- No three distinct vertices of a cycle of length `≥ 4` can be pairwise adjacent. -/
theorem cycle_no_triangle {α : Type*} (next : α → α)
    (hinj : Function.Injective next)
    (h3 : ∀ x, next (next (next x)) ≠ x)
    {x y z : α} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (a01 : y = next x ∨ x = next y)
    (a12 : z = next y ∨ y = next z)
    (a02 : z = next x ∨ x = next z) : False := by
  rcases a01 with h1 | h1 <;> rcases a12 with h2 | h2 <;> rcases a02 with h3' | h3'
  · exact hyz (h1.trans h3'.symm)
  · exact h3 x (by rw [← h1, ← h2, ← h3'])
  · exact hxz (hinj (h1.symm.trans h2))
  · exact hxz (hinj (h1.symm.trans h2))
  · exact hxz (h1.trans h2.symm)
  · exact hxz (h1.trans h2.symm)
  · exact h3 z (by rw [← h2, ← h1, ← h3'])
  · exact hxy (h3'.trans h2.symm)

/-- A single oriented face cannot contain both `(a, b)` and `(b, a)`. -/
theorem not_both_directed_edges {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b : Fin D.m}
    (h1 : (a, b) ∈ directedEdges (positiveTriangle f))
    (h2 : (b, a) ∈ directedEdges (positiveTriangle f)) : False := by
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (positiveTriangle f).a ≠ (positiveTriangle f).b := ht.1.1
  have hbc : (positiveTriangle f).b ≠ (positiveTriangle f).c := ht.2.1.1
  have hca : (positiveTriangle f).c ≠ (positiveTriangle f).a := ht.2.2.1
  simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  all_goals first | exact hab h3 | exact hab h3.symm | exact hab h4.symm
                  | exact hbc h3 | exact hbc h3.symm | exact hbc h4.symm
                  | exact hca h3 | exact hca h3.symm | exact hca h4.symm

/-- Clean outer-boundary face partition: when `oooBoundaryEdges D = ∅` and
`NoBoundaryChords D`, `oooFaces D = ∅`, `sooFaces D = image (boundaryEdgeFace D)`
has exact cardinality `D.B`, and `actualDelaunayFaces D` partitions into
`deepFaces D ∪ sssFaces D ∪ ssoFaces D ∪ sooFaces D`. -/
theorem clean_boundary_face_partition {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (hClean : oooBoundaryEdges D = ∅) (hNoChord : NoBoundaryChords D) :
    oooFaces D = ∅ ∧
    sooFaces D = Finset.univ.image (boundaryEdgeFace D) ∧
    Function.Injective (boundaryEdgeFace D) ∧
    (sooFaces D).card = D.B ∧
    (actualDelaunayFaces D = deepFaces D ∪ sssFaces D ∪ ssoFaces D ∪ sooFaces D) := by
  have h7 := seven_le_boundary D
  have h_ooo : oooFaces D = ∅ := by
    ext f
    simp only [oooFaces, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hcard⟩
    have hsub : f.val ⊆ BoundarySites D := by
      have heq : f.val ∩ BoundarySites D = f.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard, f.card])
      rw [← heq]; exact Finset.inter_subset_right
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hta : t.a ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have htb : t.b ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have htc : t.c ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    obtain ⟨k0, hk0⟩ := (mem_BoundarySites_iff D t.a).mp (hsub hta)
    obtain ⟨k1, hk1⟩ := (mem_BoundarySites_iff D t.b).mp (hsub htb)
    obtain ⟨k2, hk2⟩ := (mem_BoundarySites_iff D t.c).mp (hsub htc)
    have hne01 : t.a ≠ t.b := ht.1.1
    have hne12 : t.b ≠ t.c := ht.2.1.1
    have hne02 : t.a ≠ t.c := ht.2.2.1.symm
    have ha01 := hNoChord k0 k1 (hk0.symm ▸ hk1.symm ▸ adjacent_of_face D f hne01 hta htb)
    have ha12 := hNoChord k1 k2 (hk1.symm ▸ hk2.symm ▸ adjacent_of_face D f hne12 htb htc)
    have ha02 := hNoChord k0 k2 (hk0.symm ▸ hk2.symm ▸ adjacent_of_face D f hne02 hta htc)
    have hnext3 (x : Fin D.B) : D.boundary.next (D.boundary.next (D.boundary.next x)) ≠ x := by
      intro h
      have hv := congrArg Fin.val h
      change (((x.val + 1) % D.B + 1) % D.B + 1) % D.B = x.val at hv
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc] at hv
      have hx := x.isLt
      by_cases hlt : x.val + 3 < D.B
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hsub' : (x.val + 3) % D.B = x.val + 3 - D.B := by
          rw [← Nat.mod_eq_of_lt (show x.val + 3 - D.B < D.B by omega),
            ← Nat.add_mod_right (x.val + 3 - D.B) D.B,
            show x.val + 3 - D.B + D.B = x.val + 3 by omega]
        rw [hsub'] at hv; omega
    exact cycle_no_triangle D.boundary.next D.boundary.next_injective hnext3
      (fun h => hne01 (hk0.symm.trans (by rw [h]; exact hk1)))
      (fun h => hne12 (hk1.symm.trans (by rw [h]; exact hk2)))
      (fun h => hne02 (hk0.symm.trans (by rw [h]; exact hk2)))
      ha01 ha12 ha02
  have hinj : Function.Injective (boundaryEdgeFace D) := by
    intro a b hab
    have ha := (boundaryEdgeFace_edges_of_clean D hClean a).2
    have hb := (boundaryEdgeFace_edges_of_clean D hClean b).2
    have hmem : (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈
        directedEdges (positiveTriangle (boundaryEdgeFace D b)) := by
      rw [← hab, ha]; simp
    rw [hb] at hmem
    have hsh := (boundaryEdgeFace_edges_of_clean D hClean b).1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact D.owner_injective h1
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (D.boundary.owner_boundary (D.boundary.next a)) (h2 ▸ hsh)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (D.boundary.owner_boundary a) (h1 ▸ hsh)
  have h_soo : sooFaces D = Finset.univ.image (boundaryEdgeFace D) := by
    ext f
    simp only [sooFaces, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
      have hx_mem : x ∈ f.val ∧ x ∈ BoundarySites D :=
        Finset.mem_inter.mp (by rw [hpair]; simp)
      have hy_mem : y ∈ f.val ∧ y ∈ BoundarySites D :=
        Finset.mem_inter.mp (by rw [hpair]; simp)
      obtain ⟨a, rfl⟩ := (mem_BoundarySites_iff D x).mp hx_mem.2
      obtain ⟨b, rfl⟩ := (mem_BoundarySites_iff D y).mp hy_mem.2
      rcases hNoChord a b (adjacent_of_face D f hxy hx_mem.1 hy_mem.1) with rfl | rfl
      · exact ⟨a, (boundaryEdgeFace_unique D a hx_mem.1 hy_mem.1).symm⟩
      · exact ⟨b, (boundaryEdgeFace_unique D b hy_mem.1 hx_mem.1).symm⟩
    · rintro ⟨a, rfl⟩
      have hsh := (boundaryEdgeFace_edges_of_clean D hClean a).1
      have hval := boundaryEdgeFace_val D a
      have hne : D.boundary.owner a ≠ D.boundary.owner (D.boundary.next a) :=
        D.boundary.neighbor_labels_ne (by have : 7 ≤ D.boundary.count := seven_le_boundary D; omega) a
      refine ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hval, Finset.disjoint_left]
        intro v hv hvd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary a) hvd
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hvd
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsh hvd
      · have hinter : (boundaryEdgeFace D a).val ∩ BoundarySites D =
            {D.boundary.owner a, D.boundary.owner (D.boundary.next a)} := by
          rw [hval]
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hv⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hv hsh).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, D.boundary.owner_boundary a⟩
            · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
        rw [hinter, Finset.card_pair hne]
  have hcard_soo : (sooFaces D).card = D.B := by
    rw [h_soo, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hpart : actualDelaunayFaces D = deepFaces D ∪ sssFaces D ∪ ssoFaces D ∪ sooFaces D := by
    ext f
    have hle : (f.val ∩ BoundarySites D).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq f.card)
    have hnot3 : (f.val ∩ BoundarySites D).card ≠ 3 := by
      intro h3
      by_cases hnd : f ∈ nonDeepFaces D
      · have hmem : f ∈ oooFaces D := Finset.mem_filter.mpr ⟨hnd, h3⟩
        rw [h_ooo] at hmem; exact Finset.notMem_empty f hmem
      · have hd : ¬ Disjoint f.val (DeepSites D) := by
          simpa [nonDeepFaces, actualDelaunayFaces] using hnd
        rw [Finset.not_disjoint_iff] at hd
        obtain ⟨z, hzf, hzd⟩ := hd
        have hsub : f.val ⊆ BoundarySites D := by
          have heq : f.val ∩ BoundarySites D = f.val :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, f.card])
          rw [← heq]; exact Finset.inter_subset_right
        exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (hsub hzf) hzd
    simp only [actualDelaunayFaces, deepFaces, nonDeepFaces, sssFaces, ssoFaces, sooFaces,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    by_cases hdisj : Disjoint f.val (DeepSites D)
    · rcases (show (f.val ∩ BoundarySites D).card = 0 ∨ (f.val ∩ BoundarySites D).card = 1 ∨
          (f.val ∩ BoundarySites D).card = 2 by omega) with h0 | h1 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨hdisj, h0⟩))
      · exact Or.inl (Or.inr ⟨hdisj, h1⟩)
      · exact Or.inr ⟨hdisj, h2⟩
    · exact Or.inl (Or.inl (Or.inl hdisj))
  exact ⟨h_ooo, h_soo, hinj, hcard_soo, hpart⟩

/-! ### Exact Pocket Decomposition (`c0`, `c1`, `c2L`, `c2R`) & Contiguous Boundary Fans -/

/-- Classification of the pocket across inner-ring edge `(uL, uR) = (ring j, ring (j+1))`:
- `c0 o`: direct outer `SSO` face `(O_o, uR, uL)`.
- `c1 t oL oR fL fR`: single pure-shell pocket `t` (`SSS` face `(t, uR, uL)`,
  flanking `SSO` faces `fL = (O_{oL}, t, uL)` and `fR = (O_{oR}, uR, t)`).
- `c2L a b oL oM oR fSSS2 fL fM fR`: left-chiral double pocket `{a, b}` with `b`
  adjacent to `uL, uR, a` and `a` adjacent to `uL, b`.
- `c2R a b oL oM oR fSSS2 fL fM fR`: right-chiral double pocket `{a, b}` with `b`
  adjacent to `uL, uR, a` and `a` adjacent to `uR, b`. -/
inductive D1StepKind (D : RadialStrictVoronoiCover 30 radius) where
  | c0 (o : Fin D.B)
  | c1 (t : Fin D.m) (oL oR : Fin D.B) (fL fR : D.Face)
  | c2L (a b : Fin D.m) (oL oM oR : Fin D.B) (fSSS2 fL fM fR : D.Face)
  | c2R (a b : Fin D.m) (oL oM oR : Fin D.B) (fSSS2 fL fM fR : D.Face)

/-- Entry boundary owner of step `j` (right endpoint of `u_j`'s boundary fan). -/
def D1StepKind.entryOwner {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Fin D.B
  | .c0 o => o
  | .c1 _ oL _ _ _ => oL
  | .c2L _ _ oL _ _ _ _ _ _ => oL
  | .c2R _ _ oL _ _ _ _ _ _ => oL

/-- Exit boundary owner of step `j` (left endpoint of `u_{j+1}`'s boundary fan). -/
def D1StepKind.exitOwner {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Fin D.B
  | .c0 o => o
  | .c1 _ _ oR _ _ => oR
  | .c2L _ _ _ _ oR _ _ _ _ => oR
  | .c2R _ _ _ _ oR _ _ _ _ => oR

/-- Pure-shell vertices belonging to step `j`. -/
def D1StepKind.pocketSites {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Finset (Fin D.m)
  | .c0 _ => ∅
  | .c1 t _ _ _ _ => {t}
  | .c2L a b _ _ _ _ _ _ _ => {a, b}
  | .c2R a b _ _ _ _ _ _ _ => {a, b}

/-- `SSS` faces belonging to step `j` (given `outerFace = outerRingFace j`). -/
def D1StepKind.sssSet {D : RadialStrictVoronoiCover 30 radius}
    (outerFace : D.Face) : D1StepKind D → Finset D.Face
  | .c0 _ => ∅
  | .c1 _ _ _ _ _ => {outerFace}
  | .c2L _ _ _ _ _ fSSS2 _ _ _ => {outerFace, fSSS2}
  | .c2R _ _ _ _ _ fSSS2 _ _ _ => {outerFace, fSSS2}

/-- `SSO` faces belonging to step `j` (given `outerFace = outerRingFace j`). -/
def D1StepKind.ssoSet {D : RadialStrictVoronoiCover 30 radius}
    (outerFace : D.Face) : D1StepKind D → Finset D.Face
  | .c0 _ => {outerFace}
  | .c1 _ _ _ fL fR => {fL, fR}
  | .c2L _ _ _ _ _ _ fL fM fR => {fL, fM, fR}
  | .c2R _ _ _ _ _ _ fL fM fR => {fL, fM, fR}

/-- Exact geometric validity of pocket `step` on inner-ring edge `(uL, uR)` with
outer ring face `fOut` and apex `apex`. -/
def D1StepKind.Valid {D : RadialStrictVoronoiCover 30 radius}
    (uL uR : Fin D.m) (fOut : D.Face) (apex : Fin D.m) : D1StepKind D → Prop
  | .c0 o => apex = D.boundary.owner o
  | .c1 t oL oR fL fR =>
      t ∈ pureShellSites D ∧ apex = t ∧
      1 ≤ fanDegree D t ∧
      directedEdges (positiveTriangle fL) =
        {(t, uL), (uL, D.boundary.owner oL), (D.boundary.owner oL, t)} ∧
      directedEdges (positiveTriangle fR) =
        {(uR, t), (t, D.boundary.owner oR), (D.boundary.owner oR, uR)} ∧
      fOut ∈ sssFaces D ∧ fL ∈ ssoFaces D ∧ fR ∈ ssoFaces D ∧ fL ≠ fR
  | .c2L a b oL oM oR fSSS2 fL fM fR =>
      a ∈ pureShellSites D ∧ b ∈ pureShellSites D ∧ a ≠ b ∧ apex = b ∧
      1 ≤ fanDegree D a ∧
      directedEdges (positiveTriangle fSSS2) = {(b, uL), (uL, a), (a, b)} ∧
      directedEdges (positiveTriangle fL) =
        {(a, uL), (uL, D.boundary.owner oL), (D.boundary.owner oL, a)} ∧
      directedEdges (positiveTriangle fM) =
        {(b, a), (a, D.boundary.owner oM), (D.boundary.owner oM, b)} ∧
      directedEdges (positiveTriangle fR) =
        {(uR, b), (b, D.boundary.owner oR), (D.boundary.owner oR, uR)} ∧
      fOut ∈ sssFaces D ∧ fSSS2 ∈ sssFaces D ∧ fOut ≠ fSSS2 ∧
      fL ∈ ssoFaces D ∧ fM ∈ ssoFaces D ∧ fR ∈ ssoFaces D ∧
      fL ≠ fM ∧ fM ≠ fR ∧ fL ≠ fR
  | .c2R a b oL oM oR fSSS2 fL fM fR =>
      a ∈ pureShellSites D ∧ b ∈ pureShellSites D ∧ a ≠ b ∧ apex = b ∧
      1 ≤ fanDegree D a ∧
      directedEdges (positiveTriangle fSSS2) = {(uR, b), (b, a), (a, uR)} ∧
      directedEdges (positiveTriangle fL) =
        {(b, uL), (uL, D.boundary.owner oL), (D.boundary.owner oL, b)} ∧
      directedEdges (positiveTriangle fM) =
        {(a, b), (b, D.boundary.owner oM), (D.boundary.owner oM, a)} ∧
      directedEdges (positiveTriangle fR) =
        {(uR, a), (a, D.boundary.owner oR), (D.boundary.owner oR, uR)} ∧
      fOut ∈ sssFaces D ∧ fSSS2 ∈ sssFaces D ∧ fOut ≠ fSSS2 ∧
      fL ∈ ssoFaces D ∧ fM ∈ ssoFaces D ∧ fR ∈ ssoFaces D ∧
      fL ≠ fM ∧ fM ≠ fR ∧ fL ≠ fR

/-- Complete cyclic pocket & boundary-fan decomposition of a clean `d = 1` cover `D`:
packs the unconditionally extracted `D1InnerRing D`, clean outer boundary, the
per-step pocket classification across every inner-ring edge `(ring j, ring (j+1))`,
and the contiguous CCW boundary-edge arc `[fanStart s, fanEnd s)` of length
`fanDegree D s` for every shell site `s ∈ ShellSites D`. -/
structure D1PocketDecomposition (D : RadialStrictVoronoiCover 30 radius) where
  ring : D1InnerRing D
  hClean : oooBoundaryEdges D = ∅
  hNoChord : NoBoundaryChords D
  stepKind : Fin ring.k → D1StepKind D
  step_valid : ∀ j : Fin ring.k,
    (stepKind j).Valid (ring.ring j) (ring.ring (finRotate ring.k j))
      (ring.outerRingFace j) (ring.outerRingApex j)
  pocket_disj : ∀ j₁ j₂ : Fin ring.k, j₁ ≠ j₂ →
    Disjoint (stepKind j₁).pocketSites (stepKind j₂).pocketSites
  pocket_cover : (Finset.univ.biUnion fun j => (stepKind j).pocketSites) = pureShellSites D
  sss_disj : ∀ j₁ j₂ : Fin ring.k, j₁ ≠ j₂ →
    Disjoint ((stepKind j₁).sssSet (ring.outerRingFace j₁))
      ((stepKind j₂).sssSet (ring.outerRingFace j₂))
  sss_cover : (Finset.univ.biUnion fun j => (stepKind j).sssSet (ring.outerRingFace j)) =
    sssFaces D
  sso_disj : ∀ j₁ j₂ : Fin ring.k, j₁ ≠ j₂ →
    Disjoint ((stepKind j₁).ssoSet (ring.outerRingFace j₁))
      ((stepKind j₂).ssoSet (ring.outerRingFace j₂))
  sso_cover : (Finset.univ.biUnion fun j => (stepKind j).ssoSet (ring.outerRingFace j)) =
    ssoFaces D
  fanStart : Fin D.m → Fin D.B
  fan_edges : ∀ s ∈ ShellSites D,
    shellBoundaryEdges D s =
      (Finset.range (fanDegree D s)).image (fun r => ownerStep D r (fanStart s))
  ring_fan_start : ∀ j : Fin ring.k,
    fanStart (ring.ring j) = (stepKind (ringPrev ring.k_pos j)).exitOwner
  ring_fan_end : ∀ j : Fin ring.k,
    ownerStep D (fanDegree D (ring.ring j)) (fanStart (ring.ring j)) =
      (stepKind j).entryOwner
  pocket_fans : ∀ j : Fin ring.k,
    match stepKind j with
    | .c0 _ => True
    | .c1 t oL oR _ _ =>
        fanStart t = oL ∧ ownerStep D (fanDegree D t) oL = oR
    | .c2L a b oL oM oR _ _ _ _ =>
        fanStart a = oL ∧ ownerStep D (fanDegree D a) oL = oM ∧
        fanStart b = oM ∧ ownerStep D (fanDegree D b) oM = oR
    | .c2R a b oL oM oR _ _ _ _ =>
        fanStart b = oL ∧ ownerStep D (fanDegree D b) oL = oM ∧
        fanStart a = oM ∧ ownerStep D (fanDegree D a) oM = oR

/-! ### Automatic Construction of `D1PocketDecomposition` in the Pure-Ring Case (`pureShellSites = ∅`) -/

theorem ownerStep_zero_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : ownerStep D 0 k = k := rfl

theorem ownerStep_succ_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r : ℕ) (k : Fin D.B) :
    ownerStep D (r + 1) k = D.boundary.next (ownerStep D r k) :=
  Function.iterate_succ_apply' D.boundary.next r k

theorem ownerStep_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r : ℕ) (k : Fin D.B) :
    (ownerStep D r k).val = (k.val + r) % D.B := by
  induction r with
  | zero => simp [ownerStep, Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [ownerStep_succ_eq]
    change ((ownerStep D m k).val + 1) % D.B = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem ownerStep_inj_lt_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) {r₁ r₂ : ℕ} (h1 : r₁ < D.B) (h2 : r₂ < D.B)
    (heq : ownerStep D r₁ k = ownerStep D r₂ k) : r₁ = r₂ := by
  have hv := congrArg Fin.val heq
  rw [ownerStep_val, ownerStep_val] at hv
  have hk := k.isLt
  by_cases ha : k.val + r₁ < D.B <;> by_cases hb : k.val + r₂ < D.B
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · rw [Nat.mod_eq_of_lt ha,
      show (k.val + r₂) % D.B = k.val + r₂ - D.B by
        rw [← Nat.mod_eq_of_lt (show k.val + r₂ - D.B < D.B by omega),
          ← Nat.add_mod_right (k.val + r₂ - D.B) D.B,
          show k.val + r₂ - D.B + D.B = k.val + r₂ by omega]] at hv
    omega
  · rw [Nat.mod_eq_of_lt hb,
      show (k.val + r₁) % D.B = k.val + r₁ - D.B by
        rw [← Nat.mod_eq_of_lt (show k.val + r₁ - D.B < D.B by omega),
          ← Nat.add_mod_right (k.val + r₁ - D.B) D.B,
          show k.val + r₁ - D.B + D.B = k.val + r₁ by omega]] at hv
    omega
  · rw [show (k.val + r₁) % D.B = k.val + r₁ - D.B by
          rw [← Nat.mod_eq_of_lt (show k.val + r₁ - D.B < D.B by omega),
            ← Nat.add_mod_right (k.val + r₁ - D.B) D.B,
            show k.val + r₁ - D.B + D.B = k.val + r₁ by omega],
        show (k.val + r₂) % D.B = k.val + r₂ - D.B by
          rw [← Nat.mod_eq_of_lt (show k.val + r₂ - D.B < D.B by omega),
            ← Nat.add_mod_right (k.val + r₂ - D.B) D.B,
            show k.val + r₂ - D.B + D.B = k.val + r₂ by omega]] at hv
    omega

/-- **Unconditional Pure-Ring Extraction (`pureShellSites D = ∅`)**:
when every shell site is adjacent to `v_0` (`k = shellCount D`), `oooBoundaryEdges D = ∅`,
and `NoBoundaryChords D`, proves directly via `VoronoiFullStar.exists_cycle` and
`ring_chordless` that `sssFaces D = ∅`, `ssoFaces D = image outerRingFace`, and every
inner-ring shell site `ring j` owns the exact contiguous CCW boundary arc
`[o_{j-1}, o_j)` of length `fanDegree D (ring j)`. -/
def D1PocketDecomposition.ofPureRing (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hPure : pureShellSites D = ∅)
    (hClean : oooBoundaryEdges D = ∅) (hNoChord : NoBoundaryChords D) :
    D1PocketDecomposition D := by
  let R := D1InnerRing.ofCover D hT hR
  have h5 := R.hk5
  have hsh_eq : ShellSites D = deepShellSites D := by
    have hun := deepShellSites_union_pureShellSites D
    rw [hPure, Finset.union_empty] at hun
    exact hun.1.symm
  have hapex_bnd (j : Fin R.k) : R.outerRingApex j ∈ BoundarySites D := by
    rcases R.outerRingApex_mem_boundary_or_pureShell j with hb | hp
    · exact hb
    · rw [hPure] at hp; exact (Finset.notMem_empty _ hp).elim
  let apexIdx (j : Fin R.k) : Fin D.B :=
    ((mem_BoundarySites_iff D (R.outerRingApex j)).mp (hapex_bnd j)).choose
  have hapex_eq (j : Fin R.k) : D.boundary.owner (apexIdx j) = R.outerRingApex j :=
    ((mem_BoundarySites_iff D (R.outerRingApex j)).mp (hapex_bnd j)).choose_spec
  have hsss_empty : sssFaces D = ∅ := by
    ext f
    simp only [sssFaces, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hnd, h0⟩
    have hdisjD : Disjoint f.val (DeepSites D) := (Finset.mem_filter.mp hnd).2
    have hdisjB : Disjoint f.val (BoundarySites D) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hsub (v : Fin D.m) (hv : v ∈ f.val) : v ∈ deepShellSites D := by
      rw [← hsh_eq]
      rcases site_trichotomy D v with hb | hs | hd
      · exact (Finset.disjoint_left.mp hdisjB hv hb).elim
      · exact hs
      · exact (Finset.disjoint_left.mp hdisjD hv hd).elim
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hta : t.a ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have htb : t.b ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have htc : t.c ∈ f.val := by rw [← positiveTriangle_vertices f]; simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hsub t.a hta)
    obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hsub t.b htb)
    obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hsub t.c htc)
    have h01 := (R.ring_chordless i0 i1).mp
      (hi0.symm ▸ hi1.symm ▸ adjacent_of_face D f ht.1.1 hta htb)
    have h12 := (R.ring_chordless i1 i2).mp
      (hi1.symm ▸ hi2.symm ▸ adjacent_of_face D f ht.2.1.1 htb htc)
    have h02 := (R.ring_chordless i0 i2).mp
      (hi0.symm ▸ hi2.symm ▸ adjacent_of_face D f ht.2.2.1.symm hta htc)
    exact cycle_no_triangle (finRotate R.k) (finRotate R.k).injective
      (fun x => finRotate_three_ne_self_of_four_le (by omega) x)
      (fun h => ht.1.1 (hi0.symm.trans (by rw [h]; exact hi1)))
      (fun h => ht.2.1.1 (hi1.symm.trans (by rw [h]; exact hi2)))
      (fun h => ht.2.2.1.symm (hi0.symm.trans (by rw [h]; exact hi2)))
      h01 h12 h02
  have hsso_inj : Function.Injective R.outerRingFace := by
    intro j₁ j₂ hEq
    have he1 := R.outerRingFace_edge j₁
    rw [hEq, R.outerRingFace_edges j₂] at he1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he1
    rcases he1 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact R.ring_inj h2
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (hapex_bnd j₂) (h2 ▸ R.ring_mem_shell j₁)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
        (hapex_bnd j₂) (h1 ▸ R.ring_mem_shell (finRotate R.k j₁))
  have hsso_eq : ssoFaces D = Finset.univ.image R.outerRingFace := by
    ext f
    simp only [ssoFaces, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnd, h1⟩
      have hdisjD : Disjoint f.val (DeepSites D) := (Finset.mem_filter.mp hnd).2
      obtain ⟨o, ho_eq⟩ := Finset.card_eq_one.mp h1
      have ho_in : o ∈ f.val ∧ o ∈ BoundarySites D :=
        Finset.mem_inter.mp (by rw [ho_eq]; simp)
      have hrem_card : (f.val.erase o).card = 2 := by
        rw [Finset.card_erase_of_mem ho_in.1, f.card]
      obtain ⟨s1, s2, hs12, hrem⟩ := Finset.card_eq_two.mp hrem_card
      have hs_deep (s : Fin D.m) (hs : s ∈ ({s1, s2} : Finset (Fin D.m))) : s ∈ deepShellSites D := by
        rw [← hsh_eq]
        have hsf : s ∈ f.val.erase o := hrem.symm ▸ hs
        have hne_o : s ≠ o := (Finset.mem_erase.mp hsf).1
        have hsf' : s ∈ f.val := (Finset.mem_erase.mp hsf).2
        rcases site_trichotomy D s with hb | hsh | hd
        · exfalso
          have hmem : s ∈ f.val ∩ BoundarySites D := Finset.mem_inter.mpr ⟨hsf', hb⟩
          rw [ho_eq, Finset.mem_singleton] at hmem
          exact hne_o hmem
        · exact hsh
        · exact (Finset.disjoint_left.mp hdisjD hsf' hd).elim
      obtain ⟨i1, _, hi1⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hs_deep s1 (by simp))
      obtain ⟨i2, _, hi2⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hs_deep s2 (by simp))
      have hs1f : s1 ∈ f.val := (Finset.mem_erase.mp (hrem.symm ▸ (by simp : s1 ∈ ({s1, s2} : Finset _)))).2
      have hs2f : s2 ∈ f.val := (Finset.mem_erase.mp (hrem.symm ▸ (by simp : s2 ∈ ({s1, s2} : Finset _)))).2
      have hadj := (R.ring_chordless i1 i2).mp
        (hi1.symm ▸ hi2.symm ▸ adjacent_of_face D f hs12 hs1f hs2f)
      have hcheck (j : Fin R.k) (hja : R.ring j ∈ f.val) (hjb : R.ring (finRotate R.k j) ∈ f.val) :
          f = R.outerRingFace j := by
        have hne : R.ring (finRotate R.k j) ≠ R.ring j :=
          R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j)
        have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
          (positiveTriangle_valid D.normalizedCover f) (R.ring (finRotate R.k j)) (R.ring j)).mpr
          ⟨hne, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
        rcases hor with hfor | hrev
        · exact R.outerRingFace_unique j hfor
        · exfalso
          have hrf : (R.ring j, R.ring (finRotate R.k j)) ∈
              directedEdges (positiveTriangle (R.ringFaces j).val) := by
            rw [R.ringFace_edges j]; simp
          have hfeq := directed_edge_unique D.normalizedCover f (R.ringFaces j).val _ hrev hrf
          rw [hfeq] at hdisjD
          exact Finset.disjoint_left.mp hdisjD (R.ringFaces j).property R.v0_mem_deep
      rcases hadj with rfl | rfl
      · exact ⟨i1, (hcheck i1 (hi1 ▸ hs1f) (hi2 ▸ hs2f)).symm⟩
      · exact ⟨i2, (hcheck i2 (hi2 ▸ hs2f) (hi1 ▸ hs1f)).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨R.outerRingFace_nonDeep j, ?_⟩
      have hinter : (R.outerRingFace j).val ∩ BoundarySites D = {R.outerRingApex j} := by
        rw [R.outerRingFace_val j]
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hv⟩
          · rfl
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hv (R.ring_mem_shell _)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hv (R.ring_mem_shell _)).elim
        · rintro rfl; exact ⟨Or.inl rfl, hapex_bnd j⟩
      rw [hinter, Finset.card_singleton]
  -- Extract exact contiguous boundary fan `[apexIdx (prev j), apexIdx j)` around every `ring j`
  have hfan_arc (j : Fin R.k) :
      let s := R.ring j
      let oL := apexIdx (ringPrev R.k_pos j)
      let oR := apexIdx j
      shellBoundaryEdges D s =
        (Finset.range (fanDegree D s)).image (fun r => ownerStep D r oL) ∧
      ownerStep D (fanDegree D s) oL = oR := by
    intro s oL oR
    have hs_sh : s ∈ ShellSites D := R.ring_mem_shell j
    have hs_int : s ∈ D.interiorSites := ShellSites_subset_interior D hs_sh
    have hs_nb : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hs_int
    let d := siteDegree D s
    obtain ⟨w, G, hcyc⟩ := exists_cycle (k := d) D.normalizedCover hs_nb rfl
    have hw_inj : Function.Injective (fun t : Fin d => (w t).val) := by
      intro a b hab
      exact G.injective (by rw [(hcyc a).2, (hcyc b).2, Subtype.ext hab])
    have hd4 : 4 ≤ d := interior_degree_ge_four D hs_int
    have hd_pos : 0 < d := by omega
    -- Locate the four special faces around `s` in its CCW link cycle:
    -- `ringFaces j` = (s, u_{j+1}, v_0), `ringFaces (prev j)` = (s, v_0, u_{j-1}),
    -- `outerRingFace (prev j)` = (s, u_{j-1}, O_{oL}), `outerRingFace j` = (s, O_{oR}, u_{j+1}).
    have hmem_fj : s ∈ (R.ringFaces j).val.val := by dsimp only [s]; rw [R.ringFace_val j]; simp
    have hmem_fp : s ∈ (R.ringFaces (ringPrev R.k_pos j)).val.val := by
      dsimp only [s]; rw [R.ringFace_val (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp
    have hmem_op : s ∈ (R.outerRingFace (ringPrev R.k_pos j)).val := by
      dsimp only [s]; rw [R.outerRingFace_val (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp
    have hmem_oj : s ∈ (R.outerRingFace j).val := by dsimp only [s]; rw [R.outerRingFace_val j]; simp
    let i_fp : Fin d := G.symm ⟨(R.ringFaces (ringPrev R.k_pos j)).val, hmem_fp⟩
    let i_op : Fin d := G.symm ⟨R.outerRingFace (ringPrev R.k_pos j), hmem_op⟩
    let i_oj : Fin d := G.symm ⟨R.outerRingFace j, hmem_oj⟩
    let i_fj : Fin d := G.symm ⟨(R.ringFaces j).val, hmem_fj⟩
    have hG_edges (t : Fin d) :
        directedEdges (positiveTriangle (G t).val) =
          {(s, (w t).val), ((w t).val, (w (finRotate d t)).val), ((w (finRotate d t)).val, s)} := by
      rw [(hcyc t).2, step_edges D.normalizedCover hs_nb (w t), (hcyc t).1]
    have hmatch_edge (t : Fin d) (a b : Fin D.m) (hab : (s, a) ∈ directedEdges (positiveTriangle (G t).val))
        (hba : (b, s) ∈ directedEdges (positiveTriangle (G t).val)) :
        (w t).val = a ∧ (w (finRotate d t)).val = b := by
      rw [hG_edges t] at hab hba
      have hne1 : s ≠ (w t).val := (w t).property.1
      have hne2 : s ≠ (w (finRotate d t)).val := (w (finRotate d t)).property.1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hba
      have ha : (w t).val = a := by
        rcases hab with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h.symm
        · exact (hne1 h).elim
        · exact (hne2 h).elim
      have hb : (w (finRotate d t)).val = b := by
        rcases hba with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact (hne1 h).elim
        · exact (hne2 h).elim
        · exact h.symm
      exact ⟨ha, hb⟩
    have hG_fp : (G i_fp).val = (R.ringFaces (ringPrev R.k_pos j)).val :=
      congrArg Subtype.val (G.apply_symm_apply _)
    have hG_op : (G i_op).val = R.outerRingFace (ringPrev R.k_pos j) :=
      congrArg Subtype.val (G.apply_symm_apply _)
    have hG_oj : (G i_oj).val = R.outerRingFace j :=
      congrArg Subtype.val (G.apply_symm_apply _)
    have hG_fj : (G i_fj).val = (R.ringFaces j).val :=
      congrArg Subtype.val (G.apply_symm_apply _)
    have hfp_w : (w i_fp).val = R.v0 ∧ (w (finRotate d i_fp)).val = R.ring (ringPrev R.k_pos j) := by
      apply hmatch_edge i_fp
      · dsimp only [s]; rw [hG_fp, R.ringFace_edges (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp
      · dsimp only [s]; rw [hG_fp, R.ringFace_edges (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp
    have hop_w : (w i_op).val = R.ring (ringPrev R.k_pos j) ∧
        (w (finRotate d i_op)).val = D.boundary.owner oL := by
      apply hmatch_edge i_op
      · dsimp only [s]; rw [hG_op, R.outerRingFace_edges (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp
      · dsimp only [s, oL]; rw [hG_op, R.outerRingFace_edges (ringPrev R.k_pos j),
          finRotate_ringPrev R.k_pos j, hapex_eq (ringPrev R.k_pos j)]; simp
    have hoj_w : (w i_oj).val = D.boundary.owner oR ∧
        (w (finRotate d i_oj)).val = R.ring (finRotate R.k j) := by
      apply hmatch_edge i_oj
      · dsimp only [s, oR]; rw [hG_oj, R.outerRingFace_edges j, hapex_eq j]; simp
      · dsimp only [s]; rw [hG_oj, R.outerRingFace_edges j]; simp
    have hfj_w : (w i_fj).val = R.ring (finRotate R.k j) ∧ (w (finRotate d i_fj)).val = R.v0 := by
      apply hmatch_edge i_fj
      · dsimp only [s]; rw [hG_fj, R.ringFace_edges j]; simp
      · dsimp only [s]; rw [hG_fj, R.ringFace_edges j]; simp
    -- Exact cyclic link positions starting from `i_fp`:
    -- step 0: v0, step 1: u_{j-1}, step 2: O_{oL}..., step (d-2): O_{oR}, step (d-1): u_{j+1}
    have hi_op : i_op = finRotate d i_fp := hw_inj (hop_w.1.trans hfp_w.2.symm)
    have hi_fp_next : i_fp = finRotate d i_fj := hw_inj (hfp_w.1.trans hfj_w.2.symm)
    have hi_fj : i_fj = finRotate d i_oj := hw_inj (hfj_w.1.trans hoj_w.2.symm)
    let rotPos (m : ℕ) : Fin d := (finRotate d)^[m] i_fp
    have hrot_val (m : ℕ) : (rotPos m).val = (i_fp.val + m) % d := by
      induction m with
      | zero => simp [rotPos, Nat.mod_eq_of_lt i_fp.isLt]
      | succ m ih =>
        rw [show rotPos (m + 1) = finRotate d (rotPos m) from Function.iterate_succ_apply' _ m i_fp,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, ih,
          Nat.mod_add_mod, Nat.add_assoc]
    have hrot_inj {m₁ m₂ : ℕ} (h1 : m₁ < d) (h2 : m₂ < d) (heq : rotPos m₁ = rotPos m₂) : m₁ = m₂ := by
      have hv := congrArg Fin.val heq
      rw [hrot_val, hrot_val] at hv
      have h0 := i_fp.isLt
      by_cases ha : i_fp.val + m₁ < d <;> by_cases hb : i_fp.val + m₂ < d
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_of_lt ha,
          show (i_fp.val + m₂) % d = i_fp.val + m₂ - d by
            rw [← Nat.mod_eq_of_lt (show i_fp.val + m₂ - d < d by omega),
              ← Nat.add_mod_right (i_fp.val + m₂ - d) d,
              show i_fp.val + m₂ - d + d = i_fp.val + m₂ by omega]] at hv
        omega
      · rw [Nat.mod_eq_of_lt hb,
          show (i_fp.val + m₁) % d = i_fp.val + m₁ - d by
            rw [← Nat.mod_eq_of_lt (show i_fp.val + m₁ - d < d by omega),
              ← Nat.add_mod_right (i_fp.val + m₁ - d) d,
              show i_fp.val + m₁ - d + d = i_fp.val + m₁ by omega]] at hv
        omega
      · rw [show (i_fp.val + m₁) % d = i_fp.val + m₁ - d by
              rw [← Nat.mod_eq_of_lt (show i_fp.val + m₁ - d < d by omega),
                ← Nat.add_mod_right (i_fp.val + m₁ - d) d,
                show i_fp.val + m₁ - d + d = i_fp.val + m₁ by omega],
            show (i_fp.val + m₂) % d = i_fp.val + m₂ - d by
              rw [← Nat.mod_eq_of_lt (show i_fp.val + m₂ - d < d by omega),
                ← Nat.add_mod_right (i_fp.val + m₂ - d) d,
                show i_fp.val + m₂ - d + d = i_fp.val + m₂ by omega]] at hv
        omega
    have hrot_d : rotPos d = i_fp := by
      apply Fin.ext; rw [hrot_val, Nat.add_mod_right, Nat.mod_eq_of_lt i_fp.isLt]
    have hrot_succ (m : ℕ) : rotPos (m + 1) = finRotate d (rotPos m) :=
      Function.iterate_succ_apply' _ m i_fp
    have hrot_0 : rotPos 0 = i_fp := rfl
    have hrot_1 : rotPos 1 = i_op := by rw [hrot_succ 0, hrot_0, ← hi_op]
    have hrot_dm1 : rotPos (d - 1) = i_fj := by
      apply (finRotate d).injective
      rw [← hrot_succ (d - 1), show d - 1 + 1 = d by omega, hrot_d, hi_fp_next]
    have hrot_dm2 : rotPos (d - 2) = i_oj := by
      apply (finRotate d).injective
      rw [← hrot_succ (d - 2), show d - 2 + 1 = d - 1 by omega, hrot_dm1, hi_fj]
    -- Every neighbor `w (rotPos m)` for `2 ≤ m ≤ d - 2` is a boundary owner.
    have hrot_bnd (m : ℕ) (hm2 : 2 ≤ m) (hmd : m ≤ d - 2) : (w (rotPos m)).val ∈ BoundarySites D := by
      rcases site_trichotomy D (w (rotPos m)).val with hb | hsh | hd
      · exact hb
      · exfalso
        rw [hsh_eq, ← R.ring_surj] at hsh
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hsh
        have hadj : VoronoiAdjacent D.center (R.ring j) (R.ring i) := by
          rw [hi]; exact (w (rotPos m)).property
        rcases (R.ring_chordless j i).mp hadj with rfl | hj_eq
        · have heq : rotPos m = rotPos (d - 1) := by
            rw [hrot_dm1]; exact hw_inj (hi.symm.trans hfj_w.1.symm)
          have := hrot_inj (by omega) (by omega) heq; omega
        · have hi_prev : i = ringPrev R.k_pos j := by
            rw [hj_eq, ringPrev_finRotate R.k_pos]
          have heq : rotPos m = rotPos 1 := by
            rw [hrot_1]; exact hw_inj (hi.symm.trans (by rw [hi_prev]; exact hop_w.1.symm))
          have := hrot_inj (by omega) (by omega) heq; omega
      · exfalso
        have hv0_eq : (w (rotPos m)).val = R.v0 := Finset.mem_singleton.mp (R.v0_deep ▸ hd)
        have heq : rotPos m = rotPos 0 := hw_inj (hv0_eq.trans hfp_w.1.symm)
        have := hrot_inj (by omega) (by omega) heq; omega
    -- Induction on `r ≤ d - 4`: `w (rotPos (2 + r)) = owner (ownerStep D r oL)` AND
    -- for `r < d - 4`, `G (rotPos (2 + r)) = boundaryEdgeFace D (ownerStep D r oL)`.
    have hstep_walk : ∀ r : ℕ, r ≤ d - 4 →
        (w (rotPos (2 + r))).val = D.boundary.owner (ownerStep D r oL) ∧
        (r < d - 4 →
          (G (rotPos (2 + r))).val = boundaryEdgeFace D (ownerStep D r oL) ∧
          boundaryEdgeApex D (ownerStep D r oL) = s) := by
      intro r
      induction r with
      | zero =>
        intro _
        have h0 : (w (rotPos 2)).val = D.boundary.owner oL := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, hrot_succ 1, hrot_1]; exact hop_w.2
        refine ⟨h0, fun hlt => ?_⟩
        have hb1 := hrot_bnd 3 (by omega) (by omega)
        obtain ⟨b, hb_eq⟩ := (mem_BoundarySites_iff D (w (rotPos 3)).val).mp hb1
        have hf_e := hG_edges (rotPos 2)
        have he_in : (D.boundary.owner oL, D.boundary.owner b) ∈
            directedEdges (positiveTriangle (G (rotPos 2)).val) := by
          rw [hf_e, ← hrot_succ 2, h0, ← hb_eq]; simp
        obtain ⟨_, _, ha_f, hb_f, hab_ne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ he_in
        have hadj := adjacent_of_face D (G (rotPos 2)).val hab_ne ha_f hb_f
        have hstep_b : b = D.boundary.next oL := by
          rcases hNoChord oL b hadj with h | h
          · exact h
          · exfalso
            have hface_eq := boundaryEdgeFace_unique D b hb_f (h.symm ▸ ha_f)
            have hrev : (D.boundary.owner b, D.boundary.owner oL) ∈
                directedEdges (positiveTriangle (G (rotPos 2)).val) := by
              rw [hface_eq, (boundaryEdgeFace_edges_of_clean D hClean b).2, ← h]; simp
            exact not_both_directed_edges D (G (rotPos 2)).val he_in hrev
        have hfeq : (G (rotPos 2)).val = boundaryEdgeFace D oL :=
          boundaryEdgeFace_unique D oL ha_f (hstep_b ▸ hb_f)
        have hap : boundaryEdgeApex D oL = s := by
          have hs_mem : s ∈ (boundaryEdgeFace D oL).val := hfeq ▸ (G (rotPos 2)).property
          rw [boundaryEdgeFace_val D oL] at hs_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with h | h | h
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary oL) (h ▸ hs_sh)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h ▸ hs_sh)).elim
          · exact h.symm
        exact ⟨hfeq, hap⟩
      | succ m ih =>
        intro hle
        obtain ⟨hm_w, hm_f⟩ := ih (by omega)
        obtain ⟨hm_face, _⟩ := hm_f (by omega)
        have hmw1 : (w (rotPos (2 + (m + 1)))).val = D.boundary.owner (ownerStep D (m + 1) oL) := by
          have he := hG_edges (rotPos (2 + m))
          rw [hm_face, (boundaryEdgeFace_edges_of_clean D hClean _).2] at he
          have hmem : ((w (rotPos (2 + m))).val, (w (finRotate d (rotPos (2 + m)))).val) ∈
              ({(D.boundary.owner (ownerStep D m oL), D.boundary.owner (D.boundary.next (ownerStep D m oL))),
                (D.boundary.owner (D.boundary.next (ownerStep D m oL)), boundaryEdgeApex D (ownerStep D m oL)),
                (boundaryEdgeApex D (ownerStep D m oL), D.boundary.owner (ownerStep D m oL))} :
                Finset (Fin D.m × Fin D.m)) := by
            rw [he]; simp
          rw [hm_w, ← hrot_succ (2 + m), show 2 + m + 1 = 2 + (m + 1) by omega] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          have hsh := (boundaryEdgeFace_edges_of_clean D hClean (ownerStep D m oL)).1
          have hne_b : D.boundary.owner (ownerStep D m oL) ≠
              D.boundary.owner (D.boundary.next (ownerStep D m oL)) :=
            D.boundary.neighbor_labels_ne (by have : 7 ≤ D.boundary.count := seven_le_boundary D; omega) _
          rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h2, ownerStep_succ_eq]
          · exact (hne_b h1).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h1 ▸ hsh)).elim
        refine ⟨hmw1, fun hlt => ?_⟩
        have hb1 := hrot_bnd (2 + (m + 1) + 1) (by omega) (by omega)
        obtain ⟨b, hb_eq⟩ := (mem_BoundarySites_iff D (w (rotPos (2 + (m + 1) + 1))).val).mp hb1
        have hf_e := hG_edges (rotPos (2 + (m + 1)))
        have he_in : (D.boundary.owner (ownerStep D (m + 1) oL), D.boundary.owner b) ∈
            directedEdges (positiveTriangle (G (rotPos (2 + (m + 1)))).val) := by
          rw [hf_e, ← hrot_succ (2 + (m + 1)), hmw1, ← hb_eq]; simp
        obtain ⟨_, _, ha_f, hb_f, hab_ne, _, _, _⟩ := directed_edge_owners D.normalizedCover _ he_in
        have hadj := adjacent_of_face D (G (rotPos (2 + (m + 1)))).val hab_ne ha_f hb_f
        have hstep_b : b = D.boundary.next (ownerStep D (m + 1) oL) := by
          rcases hNoChord (ownerStep D (m + 1) oL) b hadj with h | h
          · exact h
          · exfalso
            have hface_eq := boundaryEdgeFace_unique D b hb_f (h.symm ▸ ha_f)
            have hrev : (D.boundary.owner b, D.boundary.owner (ownerStep D (m + 1) oL)) ∈
                directedEdges (positiveTriangle (G (rotPos (2 + (m + 1)))).val) := by
              rw [hface_eq, (boundaryEdgeFace_edges_of_clean D hClean b).2, ← h]; simp
            exact not_both_directed_edges D (G (rotPos (2 + (m + 1)))).val he_in hrev
        have hfeq : (G (rotPos (2 + (m + 1)))).val = boundaryEdgeFace D (ownerStep D (m + 1) oL) :=
          boundaryEdgeFace_unique D (ownerStep D (m + 1) oL) ha_f (hstep_b ▸ hb_f)
        have hap : boundaryEdgeApex D (ownerStep D (m + 1) oL) = s := by
          have hs_mem : s ∈ (boundaryEdgeFace D (ownerStep D (m + 1) oL)).val :=
            hfeq ▸ (G (rotPos (2 + (m + 1)))).property
          rw [boundaryEdgeFace_val D (ownerStep D (m + 1) oL)] at hs_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with h | h | h
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h ▸ hs_sh)).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
              (D.boundary.owner_boundary _) (h ▸ hs_sh)).elim
          · exact h.symm
        exact ⟨hfeq, hap⟩
    -- Identify `shellBoundaryEdges D s` exactly with `{ownerStep D r oL | r < d - 4}`
    have hset_eq : shellBoundaryEdges D s =
        (Finset.range (d - 4)).image (fun r => ownerStep D r oL) := by
      ext a
      simp only [shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_range]
      constructor
      · intro hap
        have hs_in : s ∈ (boundaryEdgeFace D a).val := hap ▸ (boundaryEdgeApex_spec D a).1
        let t : Fin d := G.symm ⟨boundaryEdgeFace D a, hs_in⟩
        have hGt : (G t).val = boundaryEdgeFace D a := congrArg Subtype.val (G.apply_symm_apply _)
        let m : ℕ := (t.val + d - i_fp.val) % d
        have hm_lt : m < d := Nat.mod_lt _ hd_pos
        have hrot_m : rotPos m = t := by
          apply Fin.ext
          rw [hrot_val]
          dsimp [m]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have htlt := t.isLt; have hflt := i_fp.isLt
          rw [show i_fp.val + (t.val + d - i_fp.val) = t.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt htlt]
        have h_soo_a : boundaryEdgeFace D a ∈ sooFaces D := by
          rw [(clean_boundary_face_partition D hClean hNoChord).2.1]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        have hnot_deep : (boundaryEdgeFace D a) ∉ deepFaces D := by
          have hnd := (Finset.mem_filter.mp h_soo_a).1
          simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_filter,
            Finset.mem_univ, true_and] at hnd ⊢
          exact not_not.mpr hnd
        have hnot_sso : (boundaryEdgeFace D a) ∉ ssoFaces D := by
          intro hmem
          have c1 := (Finset.mem_filter.mp hmem).2
          have c2 := (Finset.mem_filter.mp h_soo_a).2
          omega
        have hm_ne0 : m ≠ 0 := by
          intro h0; rw [h0, hrot_0] at hrot_m; rw [← hrot_m, hG_fp] at hGt
          exact hnot_deep (hGt ▸ (by rw [R.deepFaces_eq_ringFaces]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        have hm_ne1 : m ≠ 1 := by
          intro h1; rw [h1, hrot_1] at hrot_m; rw [← hrot_m, hG_op] at hGt
          exact hnot_sso (hGt ▸ (by rw [hsso_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        have hm_nedm2 : m ≠ d - 2 := by
          intro h2; rw [h2, hrot_dm2] at hrot_m; rw [← hrot_m, hG_oj] at hGt
          exact hnot_sso (hGt ▸ (by rw [hsso_eq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        have hm_nedm1 : m ≠ d - 1 := by
          intro h3; rw [h3, hrot_dm1] at hrot_m; rw [← hrot_m, hG_fj] at hGt
          exact hnot_deep (hGt ▸ (by rw [R.deepFaces_eq_ringFaces]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        have hr_lt : m - 2 < d - 4 := by omega
        refine ⟨m - 2, hr_lt, ?_⟩
        have hface_r := ((hstep_walk (m - 2) (by omega)).2 hr_lt).1
        rw [show 2 + (m - 2) = m by omega, hrot_m, hGt] at hface_r
        exact (clean_boundary_face_partition D hClean hNoChord).2.2.1 hface_r.symm
      · rintro ⟨r, hr, rfl⟩
        exact ((hstep_walk r (by omega)).2 hr).2
    -- Show `fanDegree D s = d - 4` (using injectivity of `G ∘ rotPos` and `boundaryEdgeFace`)
    have hdeg_eq : fanDegree D s = d - 4 := by
      unfold fanDegree
      rw [hset_eq, Finset.card_image_of_injOn]
      · simp
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        dsimp only at heq
        have hf1 := ((hstep_walk r₁ (by omega)).2 hr₁).1
        have hf2 := ((hstep_walk r₂ (by omega)).2 hr₂).1
        rw [heq] at hf1
        have hGeq : G (rotPos (2 + r₁)) = G (rotPos (2 + r₂)) := Subtype.ext (hf1.trans hf2.symm)
        have hrot := hrot_inj (by omega) (by omega) (G.injective hGeq)
        omega
    have hend : ownerStep D (fanDegree D s) oL = oR := by
      rw [hdeg_eq]
      have hlast := (hstep_walk (d - 4) le_rfl).1
      rw [show 2 + (d - 4) = d - 2 by omega, hrot_dm2, hoj_w.1] at hlast
      exact D.owner_injective hlast.symm
    exact ⟨hdeg_eq ▸ hset_eq, hend⟩
  let fStart : Fin D.m → Fin D.B := fun s =>
    if hs : s ∈ deepShellSites D then
      let j := (Finset.mem_image.mp (R.ring_surj.symm ▸ hs)).choose
      apexIdx (ringPrev R.k_pos j)
    else ⟨0, D.boundary.count_pos⟩
  have hfStart_ring (j : Fin R.k) : fStart (R.ring j) = apexIdx (ringPrev R.k_pos j) := by
    have hs : R.ring j ∈ deepShellSites D := R.ring_mem_deepShell j
    simp only [fStart, hs, ↓reduceDIte]
    have hspec := (Finset.mem_image.mp (R.ring_surj.symm ▸ hs)).choose_spec.2
    rw [R.ring_inj hspec]
  exact
    { ring := R
      hClean := hClean
      hNoChord := hNoChord
      stepKind := fun j => .c0 (apexIdx j)
      step_valid := fun j => (hapex_eq j).symm
      pocket_disj := fun _ _ _ => Finset.disjoint_empty_left _
      pocket_cover := by rw [hPure]; ext x; simp [D1StepKind.pocketSites]
      sss_disj := fun _ _ _ => Finset.disjoint_empty_left _
      sss_cover := by rw [hsss_empty]; ext f; simp [D1StepKind.sssSet]
      sso_disj := fun j₁ j₂ hne => by
        simp only [D1StepKind.ssoSet, Finset.disjoint_singleton]
        exact hsso_inj.ne hne
      sso_cover := by
        rw [hsso_eq]
        ext f
        simp [D1StepKind.ssoSet, eq_comm]
      fanStart := fStart
      fan_edges := fun s hs => by
        rw [hsh_eq, ← R.ring_surj] at hs
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
        rw [hfStart_ring j]
        exact (hfan_arc j).1
      ring_fan_start := fun j => hfStart_ring j
      ring_fan_end := fun j => by
        rw [hfStart_ring j]
        exact (hfan_arc j).2
      pocket_fans := fun _ => trivial }

/-! ## Section 3: Shifted Face & Boundary Oracle Bridges and Bucket Realizers -/

/-- Exact rational fixed scale `Q_0 = q30Num / q30Den`, `q_4 = Q_0 - 4`, `s_0 = 7 - Q_0`. -/
def q0Rat : ℚ := (q30Num : ℚ) / (q30Den : ℚ)
def q4Rat : ℚ := q0Rat - 4
def s0Rat : ℚ := 7 - q0Rat

theorem q0Rat_cast : (q0Rat : ℝ) = Q0 := by
  unfold q0Rat
  push_cast
  exact q30_div_eq_Q0

theorem q4Rat_cast : (q4Rat : ℝ) = Q0 - 4 := by
  unfold q4Rat
  push_cast
  rw [q0Rat_cast]

theorem s0Rat_cast : (s0Rat : ℝ) = 7 - Q0 := by
  unfold s0Rat
  push_cast
  rw [q0Rat_cast]

theorem q4Rat_pos : 0 < (q4Rat : ℝ) := by
  rw [q4Rat_cast]; linarith [Q0_gt_four]

/-- Cast an `Option (Int × Int)` rational cut point into `Option ℚ`. -/
def cutToRat : Option (Int × Int) → Option ℚ
  | none => none
  | some (cn, cd) => some ((cn : ℚ) / (cd : ℚ))

/-- Cyclic vertex rotation invariance of `physicalTriangleWeight`. -/
theorem physicalTriangleWeight_rotate (p0 p1 p2 l0 l1 l2 m0 m1 m2 : ℚ) (ord1 ord2 : Bool)
    (a b c : Point) :
    physicalTriangleWeight ⟨p0, p1, p2, l0, l1, l2, m0, m1, m2, ord1⟩ a b c =
    physicalTriangleWeight ⟨p1, p2, p0, l1, l2, l0, m1, m2, m0, ord2⟩ b c a := by
  unfold physicalTriangleWeight
  have hor : orient b c a = orient a b c := by
    dsimp [orient, cross, vsub]; ring
  rw [hor]
  ring

/-- Orientation-reversing vertex swap `(b ↔ c)` invariance of `physicalTriangleWeight`. -/
theorem physicalTriangleWeight_swap12 (p0 p1 p2 l0 l1 l2 m0 m1 m2 : ℚ) (ord1 ord2 : Bool)
    (a b c : Point) :
    physicalTriangleWeight ⟨p0, p1, p2, l0, l1, l2, m0, m1, m2, ord1⟩ a b c =
    physicalTriangleWeight ⟨p0, p2, p1, l0, l2, l1, m0, m2, m1, ord2⟩ a c b := by
  unfold physicalTriangleWeight
  have hor : orient a c b = -orient a b c := by
    dsimp [orient, cross, vsub]; ring
  rw [hor, abs_neg, angle_symm (vsub c a) (vsub b a), angle_symm (vsub b c) (vsub a c),
    angle_symm (vsub a b) (vsub c b), sqDist_swap c b, sqDist_swap b a, sqDist_swap a c,
    length_vsub_swap c b, length_vsub_swap b a, length_vsub_swap a c]
  ring

/-- Identify `positiveTriangle f` up to cyclic rotation from its directed edge set. -/
theorem positiveTriangle_of_directedEdges_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hEdges : directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)}) :
    v0 ∈ f.val ∧ v1 ∈ f.val ∧ v2 ∈ f.val ∧
    let t := positiveTriangle f
    ((t.a = v0 ∧ t.b = v1 ∧ t.c = v2) ∨
     (t.a = v1 ∧ t.b = v2 ∧ t.c = v0) ∨
     (t.a = v2 ∧ t.b = v0 ∧ t.c = v1)) := by
  let t := positiveTriangle f
  have hmem (x y : Fin D.m) (h : (x, y) ∈ directedEdges t) : x ∈ f.val ∧ y ∈ f.val := by
    obtain ⟨_, _, hx, hy, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f h
    exact ⟨hx, hy⟩
  have hv0 : v0 ∈ f.val := (hmem v0 v1 (by rw [hEdges]; simp)).1
  have hv1 : v1 ∈ f.val := (hmem v0 v1 (by rw [hEdges]; simp)).2
  have hv2 : v2 ∈ f.val := (hmem v1 v2 (by rw [hEdges]; simp)).2
  have hfval : f.val = {v0, v1, v2} :=
    face_vertices_of_three D.normalizedCover f h01 h02 h12 hv0 hv1 hv2
  have ht := positiveTriangle_valid D.normalizedCover f
  have htc_mem : t.c ∈ f.val := by
    rw [← positiveTriangle_vertices f]
    simp [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  rw [hfval] at htc_mem
  have hab_in : (t.a, t.b) ∈ ({(v0, v1), (v1, v2), (v2, v0)} : Finset (Fin D.m × Fin D.m)) := by
    rw [← hEdges]; simp [directedEdges, t]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab_in htc_mem
  refine ⟨hv0, hv1, hv2, ?_⟩
  rcases hab_in with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    refine ⟨ha, hb, ?_⟩
    rcases htc_mem with h | h | h
    · exact (ht.2.2.1 (h.trans ha.symm)).elim
    · exact (ht.2.1.1 (hb.trans h.symm)).elim
    · exact h
  · right; left
    refine ⟨ha, hb, ?_⟩
    rcases htc_mem with h | h | h
    · exact h
    · exact (ht.2.2.1 (h.trans ha.symm)).elim
    · exact (ht.2.1.1 (hb.trans h.symm)).elim
  · right; right
    refine ⟨ha, hb, ?_⟩
    rcases htc_mem with h | h | h
    · exact (ht.2.1.1 (hb.trans h.symm)).elim
    · exact h
    · exact (ht.2.2.1 (h.trans ha.symm)).elim

/-- **CCW Face Weight Identification**: whenever `directedEdges (positiveTriangle f) =
{(v0, v1), (v1, v2), (v2, v0)}`, `dualFaceWeight W f = physicalTriangleWeight sp (c' v0) (c' v1) (c' v2)`. -/
theorem dualFaceWeight_eq_physicalTriangleWeight_ccw {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hEdges : directedEdges (positiveTriangle f) = {(v0, v1), (v1, v2), (v2, v0)})
    (hp0 : (sp.p0 : ℝ) = W.p v0) (hp1 : (sp.p1 : ℝ) = W.p v1) (hp2 : (sp.p2 : ℝ) = W.p v2)
    (hl0 : (sp.l0 : ℝ) = W.lx (v1, v2)) (hl1 : (sp.l1 : ℝ) = W.lx (v2, v0))
    (hl2 : (sp.l2 : ℝ) = W.lx (v0, v1))
    (hm0 : (sp.m0 : ℝ) = W.le (v1, v2)) (hm1 : (sp.m1 : ℝ) = W.le (v2, v0))
    (hm2 : (sp.m2 : ℝ) = W.le (v0, v1)) :
    dualFaceWeight W f =
      physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) := by
  obtain ⟨_, _, _, hrot⟩ := positiveTriangle_of_directedEdges_eq D f h01 h12 h02 hEdges
  rcases hrot with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · have h := dualFaceWeight_eq_physicalFaceWeight hU W f sp
      (by rw [ha, hp0]) (by rw [hb, hp1]) (by rw [hc, hp2])
      (by rw [hb, hc, hl0]) (by rw [hc, ha, hl1]) (by rw [ha, hb, hl2])
      (by rw [hb, hc, hm0]) (by rw [hc, ha, hm1]) (by rw [ha, hb, hm2])
    rw [h]; unfold physicalFaceWeight; dsimp only; rw [ha, hb, hc]
  · let sp1 : FaceSpec := ⟨sp.p1, sp.p2, sp.p0, sp.l1, sp.l2, sp.l0, sp.m1, sp.m2, sp.m0, false⟩
    have h := dualFaceWeight_eq_physicalFaceWeight hU W f sp1
      (by rw [ha, hp1]) (by rw [hb, hp2]) (by rw [hc, hp0])
      (by rw [hb, hc, hl1]) (by rw [hc, ha, hl2]) (by rw [ha, hb, hl0])
      (by rw [hb, hc, hm1]) (by rw [hc, ha, hm2]) (by rw [ha, hb, hm0])
    rw [h]; unfold physicalFaceWeight; dsimp only; rw [ha, hb, hc]
    exact (physicalTriangleWeight_rotate sp.p0 sp.p1 sp.p2 sp.l0 sp.l1 sp.l2 sp.m0 sp.m1 sp.m2
      sp.ordered false _ _ _).symm
  · let sp2 : FaceSpec := ⟨sp.p2, sp.p0, sp.p1, sp.l2, sp.l0, sp.l1, sp.m2, sp.m0, sp.m1, false⟩
    have h := dualFaceWeight_eq_physicalFaceWeight hU W f sp2
      (by rw [ha, hp2]) (by rw [hb, hp0]) (by rw [hc, hp1])
      (by rw [hb, hc, hl2]) (by rw [hc, ha, hl0]) (by rw [ha, hb, hl1])
      (by rw [hb, hc, hm2]) (by rw [hc, ha, hm0]) (by rw [ha, hb, hm1])
    rw [h]; unfold physicalFaceWeight; dsimp only; rw [ha, hb, hc]
    calc
      physicalTriangleWeight sp2 (scaledCenter D v2) (scaledCenter D v0) (scaledCenter D v1)
          = physicalTriangleWeight ⟨sp.p0, sp.p1, sp.p2, sp.l0, sp.l1, sp.l2,
              sp.m0, sp.m1, sp.m2, sp.ordered⟩ (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) :=
            physicalTriangleWeight_rotate sp.p2 sp.p0 sp.p1 sp.l2 sp.l0 sp.l1 sp.m2 sp.m0 sp.m1
              false sp.ordered _ _ _
      _ = physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) := rfl

/-- **CW Face Weight Identification**: whenever `directedEdges (positiveTriangle f) =
{(v2, v1), (v1, v0), (v0, v2)}` (i.e. `(v0, v1, v2)` is CW and `(v0, v2, v1)` is CCW),
`dualFaceWeight W f = physicalTriangleWeight sp (c' v0) (c' v1) (c' v2)`. -/
theorem dualFaceWeight_eq_physicalTriangleWeight_cw {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R} (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hEdges : directedEdges (positiveTriangle f) = {(v2, v1), (v1, v0), (v0, v2)})
    (hp0 : (sp.p0 : ℝ) = W.p v0) (hp1 : (sp.p1 : ℝ) = W.p v1) (hp2 : (sp.p2 : ℝ) = W.p v2)
    (hl0 : (sp.l0 : ℝ) = W.lx (v2, v1)) (hl1 : (sp.l1 : ℝ) = W.lx (v0, v2))
    (hl2 : (sp.l2 : ℝ) = W.lx (v1, v0))
    (hm0 : (sp.m0 : ℝ) = W.le (v2, v1)) (hm1 : (sp.m1 : ℝ) = W.le (v0, v2))
    (hm2 : (sp.m2 : ℝ) = W.le (v1, v0)) :
    dualFaceWeight W f =
      physicalTriangleWeight sp (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) := by
  have hEdges' : directedEdges (positiveTriangle f) = {(v0, v2), (v2, v1), (v1, v0)} := by
    rw [hEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let sp' : FaceSpec := ⟨sp.p0, sp.p2, sp.p1, sp.l0, sp.l2, sp.l1, sp.m0, sp.m2, sp.m1, false⟩
  have h := dualFaceWeight_eq_physicalTriangleWeight_ccw hU W f sp' h02 h12.symm h01 hEdges'
    hp0 hp2 hp1 hl0 hl2 hl1 hm0 hm2 hm1
  rw [h]
  exact (physicalTriangleWeight_swap12 sp.p0 sp.p1 sp.p2 sp.l0 sp.l1 sp.l2 sp.m0 sp.m1 sp.m2
    sp.ordered false _ _ _).symm

theorem opt_edge_lower_le (lm nu : ℚ) (q : Option ℚ) (e : ℝ)
    (hlm : 0 ≤ lm) (hnu : 0 ≤ nu) (hgate : q = none → lm = 0 ∧ nu = 0)
    (hlo : ∀ qr : ℚ, q = some qr → 0 ≤ (qr : ℝ) ∧ (qr : ℝ) ≤ e) :
    (lm : ℝ) * ((q.getD 0 : ℚ) : ℝ) ^ 2 + (nu : ℝ) * ((q.getD 0 : ℚ) : ℝ) ≤
      (lm : ℝ) * e ^ 2 + (nu : ℝ) * e := by
  cases q with
  | none => obtain ⟨h1, h2⟩ := hgate rfl; simp [h1, h2]
  | some qr =>
    obtain ⟨hnn, hle⟩ := hlo qr rfl
    have h1 : (0 : ℝ) ≤ (lm : ℝ) := by exact_mod_cast hlm
    have h2 : (0 : ℝ) ≤ (nu : ℝ) := by exact_mod_cast hnu
    have hsq : (qr : ℝ) ^ 2 ≤ e ^ 2 := by nlinarith
    simp only [Option.getD_some]; nlinarith

theorem opt_kp_upper_le (kp e0Ub : ℚ) (cap : Option ℚ) (e0 : ℝ)
    (hkp : 0 ≤ kp) (hgate : cap = none → kp = 0)
    (hcap : ∀ c : ℚ, cap = some c → c ≤ e0Ub ^ 2)
    (hhi : ∀ c : ℚ, cap = some c → e0 ^ 2 ≤ (c : ℝ)) :
    (kp : ℝ) * e0 ^ 2 ≤ (kp : ℝ) * (e0Ub : ℝ) ^ 2 := by
  cases cap with
  | none => simp [hgate rfl]
  | some c =>
    have h1 : e0 ^ 2 ≤ (c : ℝ) := hhi c rfl
    have h2 : (c : ℝ) ≤ (e0Ub : ℝ) ^ 2 := by exact_mod_cast hcap c rfl
    have h3 : (0 : ℝ) ≤ (kp : ℝ) := by exact_mod_cast hkp
    nlinarith

theorem opt_bnd_lower_le (g : ℚ) (b : Option ℚ) (s : ℝ)
    (hg : 0 ≤ g) (hgate : b = none → g = 0)
    (hlo : ∀ c : ℚ, b = some c → (c : ℝ) ≤ s) :
    (g : ℝ) * ((b.getD 0 : ℚ) : ℝ) ≤ (g : ℝ) * s := by
  cases b with
  | none => simp [hgate rfl]
  | some c =>
    have h1 := hlo c rfl
    have h2 : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    simp only [Option.getD_some]; nlinarith

theorem opt_bnd_upper_le (g : ℚ) (b : Option ℚ) (s : ℝ)
    (hg : 0 ≤ g) (hgate : b = none → g = 0)
    (hhi : ∀ c : ℚ, b = some c → s ≤ (c : ℝ)) :
    (g : ℝ) * s ≤ (g : ℝ) * ((b.getD 0 : ℚ) : ℝ) := by
  cases b with
  | none => simp [hgate rfl]
  | some c =>
    have h1 := hhi c rfl
    have h2 : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    simp only [Option.getD_some]; nlinarith

/-- Certified shifted face oracle entry wrapping `FaceAndRadialOracle.checkFaceTree` or
`autoCheckFace` together with non-negative Lagrange multipliers (`lm_q, nu_q, kp`) and
optional Eq. `(M)` edge-0 shift `muM`. -/
structure ShiftedFaceOracleCert (spBase : FaceSpec) (isEqm : Bool) (muM : ℚ)
    (q0 q1 q2 : Option ℚ) (e0CapSq : Option ℚ) (boundRaw : Int) where
  lm0 : ℚ
  lm1 : ℚ
  lm2 : ℚ
  nu0 : ℚ
  nu1 : ℚ
  nu2 : ℚ
  kp : ℚ
  e0Ub : ℚ
  baseBoundRaw : Int
  spOrdered : Bool
  lm0_nonneg : 0 ≤ lm0
  lm1_nonneg : 0 ≤ lm1
  lm2_nonneg : 0 ≤ lm2
  nu0_nonneg : 0 ≤ nu0
  nu1_nonneg : 0 ≤ nu1
  nu2_nonneg : 0 ≤ nu2
  kp_nonneg : 0 ≤ kp
  e0Ub_nonneg : 0 ≤ e0Ub
  q0_gate : q0 = none → lm0 = 0 ∧ nu0 = 0
  q1_gate : q1 = none → lm1 = 0 ∧ nu1 = 0
  q2_gate : q2 = none → lm2 = 0 ∧ nu2 = 0
  kp_gate : e0CapSq = none → kp = 0
  kp_cap : ∀ c : ℚ, e0CapSq = some c → c ≤ e0Ub ^ 2
  cert :
    let spShift : FaceSpec :=
      ⟨spBase.p0, spBase.p1, spBase.p2,
       spBase.l0 + lm0 - kp - (if isEqm then muM else 0),
       spBase.l1 + lm1,
       spBase.l2 + lm2,
       spBase.m0 + nu0,
       spBase.m1 + nu1,
       spBase.m2 + nu2,
       spOrdered⟩
    (spShift.ordered = false ∨ IsSymmetricFaceSpec spShift) ∧
    ((∃ t : BoxTree 2, checkFaceTree spShift baseBoundRaw t = true) ∨
     (∃ depth : Nat, autoCheckFace spShift baseBoundRaw depth = true))
  bound_le :
    (baseBoundRaw : ℝ) / (S : ℝ)
      - (lm0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ) ^ 2 - (nu0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ)
      - (lm1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ) ^ 2 - (nu1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ)
      - (lm2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ) ^ 2 - (nu2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ)
      + (kp : ℝ) * (e0Ub : ℝ) ^ 2
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Soundness of `ShiftedFaceOracleCert`: transfers the certified shifted K2 face bound
directly to `physicalTriangleWeight spBase - (if isEqm then muM * e0² else 0) ≤ boundRaw / S`. -/
theorem ShiftedFaceOracleCert.sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {spBase : FaceSpec} {isEqm : Bool} {muM : ℚ}
    {q0 q1 q2 e0CapSq : Option ℚ} {boundRaw : Int}
    (C : ShiftedFaceOracleCert spBase isEqm muM q0 q1 q2 e0CapSq boundRaw)
    (f : D.Face) {v0 v1 v2 : Fin D.m}
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val)
    (he0Lo : ∀ qr : ℚ, q0 = some qr → 0 ≤ (qr : ℝ) ∧
      (qr : ℝ) ≤ length (vsub (scaledCenter D v1) (scaledCenter D v2)) / (2 * upperRadius))
    (he1Lo : ∀ qr : ℚ, q1 = some qr → 0 ≤ (qr : ℝ) ∧
      (qr : ℝ) ≤ length (vsub (scaledCenter D v2) (scaledCenter D v0)) / (2 * upperRadius))
    (he2Lo : ∀ qr : ℚ, q2 = some qr → 0 ≤ (qr : ℝ) ∧
      (qr : ℝ) ≤ length (vsub (scaledCenter D v0) (scaledCenter D v1)) / (2 * upperRadius))
    (he0Hi : ∀ c : ℚ, e0CapSq = some c →
      (length (vsub (scaledCenter D v1) (scaledCenter D v2)) / (2 * upperRadius)) ^ 2 ≤ (c : ℝ)) :
    physicalTriangleWeight spBase (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2) -
      (if isEqm then (muM : ℝ) * (sqDist (scaledCenter D v1) (scaledCenter D v2) / (4 * upperRadius ^ 2)) else 0) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  let p0 := scaledCenter D v0
  let p1 := scaledCenter D v1
  let p2 := scaledCenter D v2
  let e0 := length (vsub p1 p2) / (2 * upperRadius)
  let e1 := length (vsub p2 p0) / (2 * upperRadius)
  let e2 := length (vsub p0 p1) / (2 * upperRadius)
  have hsq (a b : Point) : sqDist a b / (4 * upperRadius ^ 2) =
      (length (vsub a b) / (2 * upperRadius)) ^ 2 := by
    rw [div_pow, length_sq, show sqNorm (vsub a b) = sqDist a b from rfl]; ring
  let spShift : FaceSpec :=
    ⟨spBase.p0, spBase.p1, spBase.p2,
     spBase.l0 + C.lm0 - C.kp - (if isEqm then muM else 0),
     spBase.l1 + C.lm1, spBase.l2 + C.lm2,
     spBase.m0 + C.nu0, spBase.m1 + C.nu1, spBase.m2 + C.nu2, C.spOrdered⟩
  have hbase : physicalTriangleWeight spShift p0 p1 p2 ≤ (C.baseBoundRaw : ℝ) / (S : ℝ) := by
    rcases C.cert.2 with ⟨t, ht⟩ | ⟨depth, hd⟩
    · exact physicalTriangleWeight_le_of_checkTree D hU C.cert.1 ht f h01 h12 h02 hv0 hv1 hv2
    · exact physicalTriangleWeight_le_of_autoCheck D hU C.cert.1 hd f h01 h12 h02 hv0 hv1 hv2
  have hident : physicalTriangleWeight spBase p0 p1 p2 -
      (if isEqm then (muM : ℝ) * e0 ^ 2 else 0) =
      physicalTriangleWeight spShift p0 p1 p2
      - (C.lm0 : ℝ) * e0 ^ 2 - (C.nu0 : ℝ) * e0
      - (C.lm1 : ℝ) * e1 ^ 2 - (C.nu1 : ℝ) * e1
      - (C.lm2 : ℝ) * e2 ^ 2 - (C.nu2 : ℝ) * e2
      + (C.kp : ℝ) * e0 ^ 2 := by
    unfold physicalTriangleWeight spShift
    dsimp only [e0, e1, e2]
    rw [hsq p1 p2, hsq p2 p0, hsq p0 p1]
    cases isEqm <;> simp <;> ring
  have hq0_le := opt_edge_lower_le C.lm0 C.nu0 q0 e0 C.lm0_nonneg C.nu0_nonneg C.q0_gate he0Lo
  have hq1_le := opt_edge_lower_le C.lm1 C.nu1 q1 e1 C.lm1_nonneg C.nu1_nonneg C.q1_gate he1Lo
  have hq2_le := opt_edge_lower_le C.lm2 C.nu2 q2 e2 C.lm2_nonneg C.nu2_nonneg C.q2_gate he2Lo
  have hkp_le := opt_kp_upper_le C.kp C.e0Ub e0CapSq e0 C.kp_nonneg C.kp_gate C.kp_cap he0Hi
  rw [hsq p1 p2]
  change physicalTriangleWeight spBase p0 p1 p2 - (if isEqm then (muM : ℝ) * e0 ^ 2 else 0) ≤ _
  rw [hident]
  linarith [hbase, C.bound_le, hq0_le, hq1_le, hq2_le, hkp_le]

/-- Certified shifted boundary oracle entry wrapping `BoundaryOracle.checkBoundaryTree`
or `autoCheckBoundary` together with non-negative radial-cut Lagrange multipliers
`(gil, gih, gjl, gjh)` and optional Eq. `(M)` right-endpoint shift `muM`. -/
structure ShiftedBndOracleCert (spBase : BoundarySpec) (isEqm : Bool) (muM : ℚ)
    (li hi lj hj : Option ℚ) (boundRaw : Int) where
  gil : ℚ
  gih : ℚ
  gjl : ℚ
  gjh : ℚ
  baseBoundRaw : Int
  gil_nonneg : 0 ≤ gil
  gih_nonneg : 0 ≤ gih
  gjl_nonneg : 0 ≤ gjl
  gjh_nonneg : 0 ≤ gjh
  li_gate : li = none → gil = 0
  hi_gate : hi = none → gih = 0
  lj_gate : lj = none → gjl = 0
  hj_gate : hj = none → gjh = 0
  cert :
    let spShift : BoundarySpec :=
      ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
       spBase.p1i + gil - gih,
       spBase.p1j - gjl + gjh - (if isEqm then muM * s0Rat / 2 else 0),
       spBase.p2i,
       spBase.p2j + (if isEqm then muM / 4 else 0),
       spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
    AtScaleU30 spShift ∧ (4 : ℝ) ≤ (spShift.lMaxSq : ℝ) ∧
    ((∃ t : BoxTree 3, checkBoundaryTree spShift baseBoundRaw t = true) ∨
     (∃ depth : Nat, autoCheckBoundary spShift baseBoundRaw depth = true))
  bound_le :
    (baseBoundRaw : ℝ) / (S : ℝ)
      - (gil : ℝ) * ((li.getD 0 : ℚ) : ℝ) + (gih : ℝ) * ((hi.getD 0 : ℚ) : ℝ)
      - (gjl : ℝ) * ((lj.getD 0 : ℚ) : ℝ) + (gjh : ℝ) * ((hj.getD 0 : ℚ) : ℝ)
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Soundness of `ShiftedBndOracleCert`: transfers the certified shifted K2 boundary bound
directly to `boundaryEdgeWeight spBase - (if isEqm then muM * (sj²/4 - (7 - Q0) sj / 2) else 0) ≤ boundRaw / S`. -/
theorem ShiftedBndOracleCert.sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {spBase : BoundarySpec} {isEqm : Bool} {muM : ℚ}
    {li hi lj hj : Option ℚ} {boundRaw : Int}
    (C : ShiftedBndOracleCert spBase isEqm muM li hi lj hj boundRaw)
    (k : Fin D.B)
    (hli : ∀ c : ℚ, li = some c → (c : ℝ) ≤ scaledNormRadius D (D.boundary.owner k))
    (hhi : ∀ c : ℚ, hi = some c → scaledNormRadius D (D.boundary.owner k) ≤ (c : ℝ))
    (hlj : ∀ c : ℚ, lj = some c → (c : ℝ) ≤ scaledNormRadius D (D.boundary.owner (D.boundary.next k)))
    (hhj : ∀ c : ℚ, hj = some c → scaledNormRadius D (D.boundary.owner (D.boundary.next k)) ≤ (c : ℝ)) :
    boundaryEdgeWeight spBase D k (D.boundary.next k) -
      (if isEqm then (muM : ℝ) * (scaledNormRadius D (D.boundary.owner (D.boundary.next k)) ^ 2 / 4 -
        (7 - Q0) * scaledNormRadius D (D.boundary.owner (D.boundary.next k)) / 2) else 0) ≤
      (boundRaw : ℝ) / (S : ℝ) := by
  let si := scaledNormRadius D (D.boundary.owner k)
  let sj := scaledNormRadius D (D.boundary.owner (D.boundary.next k))
  let spShift : BoundarySpec :=
    ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
     spBase.p1i + C.gil - C.gih,
     spBase.p1j - C.gjl + C.gjh - (if isEqm then muM * s0Rat / 2 else 0),
     spBase.p2i,
     spBase.p2j + (if isEqm then muM / 4 else 0),
     spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
  have hbase : boundaryEdgeWeight spShift D k (D.boundary.next k) ≤ (C.baseBoundRaw : ℝ) / (S : ℝ) := by
    rcases C.cert.2.2 with ⟨t, ht⟩ | ⟨depth, hd⟩
    · exact ordinary_boundary_le_of_checkTree D hU C.cert.1 C.cert.2.1 ht k
    · exact ordinary_boundary_le_of_autoCheck D hU C.cert.1 C.cert.2.1 hd k
  have hident : boundaryEdgeWeight spBase D k (D.boundary.next k) -
      (if isEqm then (muM : ℝ) * (sj ^ 2 / 4 - (7 - Q0) * sj / 2) else 0) =
      boundaryEdgeWeight spShift D k (D.boundary.next k)
      - (C.gil : ℝ) * si + (C.gih : ℝ) * si
      - (C.gjl : ℝ) * sj + (C.gjh : ℝ) * sj := by
    unfold boundaryEdgeWeight physicalBoundaryWeight spShift
    dsimp only [si, sj, scaledNormRadius]
    cases isEqm
    · simp; ring
    · simp only [↓reduceIte]
      push_cast
      rw [s0Rat_cast]
      ring
  have hgil := opt_bnd_lower_le C.gil li si C.gil_nonneg C.li_gate hli
  have hgih := opt_bnd_upper_le C.gih hi si C.gih_nonneg C.hi_gate hhi
  have hgjl := opt_bnd_lower_le C.gjl lj sj C.gjl_nonneg C.lj_gate hlj
  have hgjh := opt_bnd_upper_le C.gjh hj sj C.gjh_nonneg C.hj_gate hhj
  change boundaryEdgeWeight spBase D k (D.boundary.next k) -
      (if isEqm then (muM : ℝ) * (sj ^ 2 / 4 - (7 - Q0) * sj / 2) else 0) ≤ _
  rw [hident]
  linarith [hbase, C.bound_le, hgil, hgih, hgjl, hgjh]

/-- Maximum of `f` over a finite bucket `s`, defaulting to `dflt` when `s = ∅`. -/
def finsetSupOr {α : Type*} (s : Finset α) (f : α → ℝ) (dflt : ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h f else dflt

theorem le_finsetSupOr {α : Type*} {s : Finset α} {f : α → ℝ} {dflt : ℝ}
    {x : α} (hx : x ∈ s) : f x ≤ finsetSupOr s f dflt := by
  have hne : s.Nonempty := ⟨x, hx⟩
  simp only [finsetSupOr, hne, ↓reduceDIte]
  exact Finset.le_sup' f hx

theorem finsetSupOr_le {α : Type*} {s : Finset α} {f : α → ℝ} {dflt b : ℝ}
    (hs : ∀ x ∈ s, f x ≤ b) (hd : dflt ≤ b) : finsetSupOr s f dflt ≤ b := by
  by_cases hne : s.Nonempty
  · simp only [finsetSupOr, hne, ↓reduceDIte]
    exact Finset.sup'_le hne f hs
  · simp only [finsetSupOr, hne, ↓reduceDIte]
    exact hd

theorem evalScaledFracs_eq_sum_div (den : Int) (l : List (Int × Int)) :
    evalScaledFracs den l = (((l.map fun p => p.1 * p.2).sum : Int) : ℝ) / (den : ℝ) := by
  induction l with
  | nil => simp [evalScaledFracs]
  | cons hd rest ih =>
    rcases hd with ⟨cf, num⟩
    simp only [evalScaledFracs, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul]
    ring

theorem evalScaledPiFracs_eq_sum_div (den : Int) (l : List (Int × Int)) :
    evalScaledPiFracs den l =
      Real.pi * ((((l.map fun p => p.1 * p.2).sum : Int) : ℝ) / (den : ℝ)) := by
  induction l with
  | nil => simp [evalScaledPiFracs]
  | cons hd rest ih =>
    rcases hd with ⟨cf, num⟩
    simp only [evalScaledPiFracs, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul]
    ring

/-! ## Section 4: Unified Ring Dual Parameters, Role Classification & Global Dual Weights -/

/-- Base boundary-owner role class in the single-deep ring dual program. -/
inductive D1BaseOwnerRole where
  | r1R | r1T1 | r1A | r1B | r2c0 | r2 | r2AB | r3R | r3B
  deriving DecidableEq, Repr

/-- Radial-bin-refined boundary-owner role `(baseRole, binIdx)`. -/
abbrev D1OwnerRole := D1BaseOwnerRole × Nat

/-- Shell site structural class (`R` inner ring, `T1` single pocket, `A`/`B` double pocket). -/
inductive D1ShellKind where
  | R | T1 | A | B
  deriving DecidableEq, Repr

/-- Fan-capped shell label `(shellKind, cappedFanDegree)`. -/
abbrev D1ShellLabel := D1ShellKind × Nat

/-- Directed shell-shell edge class in the pocket decomposition. -/
inductive D1SSEdgeKind where
  | c0 | c1 | c2 | e1 | RA | RB | RBo | AB
  deriving DecidableEq, Repr

/-- Symbolic face class indexing the certified face bounds of a `d = 1` ring leaf. -/
inductive D1FaceKey where
  | zss (ek : D1SSEdgeKind) (gL gR : Nat)
  | sss1 (gL gR gT : Nat)
  | sss2aL (gL gR gB : Nat)
  | sss2bL (gL gB gA : Nat)
  | sss2aR (gL gR gB : Nat)
  | sss2bR (gR gA gB : Nat)
  | sso (o : D1OwnerRole) (ek : D1SSEdgeKind) (eqm : Bool) (sL sR : D1ShellLabel)
  | soo (oL oR : D1OwnerRole) (s : D1ShellLabel)
  deriving DecidableEq, Repr

/-- Symbolic boundary-edge class `(leftOwnerRole, rightOwnerRole)`. -/
abbrev D1BndKey := D1OwnerRole × D1OwnerRole

/-- Lower half-edge radial cut `max(Q_0 - 4, (lo - (7 - Q_0)) / 2)` for an owner role. -/
def ownerHalfEdgeCut (cuts : D1BaseOwnerRole → List (Int × Int)) (o : D1OwnerRole) : ℚ :=
  match cutToRat (roleLoCut (cuts o.1) o.2) with
  | none => q4Rat
  | some lo => max q4Rat ((lo - s0Rat) / 2)

/-- Permitted lower half-edge cut on edge `q ∈ {0, 1, 2}` of face key `fk`. -/
def faceEdgeLowerCut (cuts : D1BaseOwnerRole → List (Int × Int)) (fk : D1FaceKey) :
    Fin 3 → Option ℚ
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ =>
      match fk with
      | .zss _ _ _ => some q4Rat
      | .sso o _ _ _ sR => if sR.1 = .R then some (ownerHalfEdgeCut cuts o) else none
      | .soo _ oR s => if s.1 = .R then some (ownerHalfEdgeCut cuts oR) else none
      | _ => none
  | ⟨2, _⟩ =>
      match fk with
      | .zss _ _ _ => some q4Rat
      | .sso o _ _ sL _ => if sL.1 = .R then some (ownerHalfEdgeCut cuts o) else none
      | .soo oL _ s => if s.1 = .R then some (ownerHalfEdgeCut cuts oL) else none
      | _ => none

/-- Permitted upper squared half-edge cap `1 - q_l²` on edge `0` of `c0` faces. -/
def faceE0CapSq (cuts : D1BaseOwnerRole → List (Int × Int)) : D1FaceKey → Option ℚ
  | .zss .c0 _ _ => some (1 - q4Rat ^ 2)
  | .sso o .c0 _ _ _ => some (1 - ownerHalfEdgeCut cuts o ^ 2)
  | _ => none

/-- Indicator of active Eq. `(M)` `2c0` `SSO` faces. -/
def faceIsEqm : D1FaceKey → Bool
  | .sso _ .c0 true _ _ => true
  | _ => false

/-- Complete integer dual parameter table underlying a `D1RingLeafCert`. -/
structure D1DualParams (cert : D1RingLeafCert) where
  roleCuts : D1BaseOwnerRole → List (Int × Int)
  roleCuts_valid : ∀ r : D1BaseOwnerRole, checkRoleCuts q30Num q30Den (roleCuts r) = true
  pO : D1OwnerRole → Int
  ph1 : D1OwnerRole → Int
  ph2 : D1OwnerRole → Int
  pS : D1ShellLabel → Int
  lOO : D1OwnerRole → D1OwnerRole → Int
  mOO : D1OwnerRole → D1OwnerRole → Int
  lOS : D1OwnerRole → D1ShellLabel → Int
  mOS : D1OwnerRole → D1ShellLabel → Int
  lZR : Int
  mZR : Int
  lSS : D1SSEdgeKind → Int
  mSS : D1SSEdgeKind → Int
  piState : D1OwnerRole → Nat → Int
  piS : D1OwnerRole → D1ShellKind → Int
  piTi : D1OwnerRole → Int
  piTo : D1OwnerRole → Int
  faceIdx : D1FaceKey → Nat
  bndIdx : D1BndKey → Nat

/-- Rational `FaceSpec` induced by `P: D1DualParams cert` on symbolic face `fk`. -/
def D1DualParams.baseFaceSpec {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fk : D1FaceKey) : FaceSpec :=
  let q : Int → ℚ := fun x => (x : ℚ) / (cert.den : ℚ)
  match fk with
  | .zss ek gL gR =>
      ⟨q cert.pZ, q (P.pS (.R, gL)), q (P.pS (.R, gR)),
       q (P.lSS ek), -q P.lZR, q P.lZR,
       q (P.mSS ek), -q P.mZR, q P.mZR, false⟩
  | .sss1 gL gR gT =>
      ⟨q (P.pS (.R, gL)), q (P.pS (.R, gR)), q (P.pS (.T1, gT)),
       q (P.lSS .e1), q (P.lSS .e1), -q (P.lSS .c1),
       q (P.mSS .e1), q (P.mSS .e1), -q (P.mSS .c1), false⟩
  | .sss2aL gL gR gB =>
      ⟨q (P.pS (.R, gL)), q (P.pS (.R, gR)), q (P.pS (.B, gB)),
       q (P.lSS .RBo), q (P.lSS .RB), -q (P.lSS .c2),
       q (P.mSS .RBo), q (P.mSS .RB), -q (P.mSS .c2), false⟩
  | .sss2bL gL gB gA =>
      ⟨q (P.pS (.R, gL)), q (P.pS (.B, gB)), q (P.pS (.A, gA)),
       q (P.lSS .AB), q (P.lSS .RA), -q (P.lSS .RB),
       q (P.mSS .AB), q (P.mSS .RA), -q (P.mSS .RB), false⟩
  | .sss2aR gL gR gB =>
      ⟨q (P.pS (.R, gL)), q (P.pS (.R, gR)), q (P.pS (.B, gB)),
       q (P.lSS .RB), q (P.lSS .RBo), -q (P.lSS .c2),
       q (P.mSS .RB), q (P.mSS .RBo), -q (P.mSS .c2), false⟩
  | .sss2bR gR gA gB =>
      ⟨q (P.pS (.R, gR)), q (P.pS (.A, gA)), q (P.pS (.B, gB)),
       q (P.lSS .AB), -q (P.lSS .RB), q (P.lSS .RA),
       q (P.mSS .AB), -q (P.mSS .RB), q (P.mSS .RA), false⟩
  | .sso o ek _ sL sR =>
      ⟨q (P.pO o), q (P.pS sL), q (P.pS sR),
       -q (P.lSS ek), q (P.lOS o sR), -q (P.lOS o sL),
       -q (P.mSS ek), q (P.mOS o sR), -q (P.mOS o sL), false⟩
  | .soo oL oR s =>
      ⟨q (P.pS s), q (P.pO oL), q (P.pO oR),
       q (P.lOO oL oR), q (P.lOS oR s), -q (P.lOS oL s),
       q (P.mOO oL oR), q (P.mOS oR s), -q (P.mOS oL s), false⟩

/-- Rational `BoundarySpec` induced by `P: D1DualParams cert` on boundary pair `(oL, oR)`. -/
def D1DualParams.baseBndSpec {cert : D1RingLeafCert} (P : D1DualParams cert)
    (bk : D1BndKey) : BoundarySpec :=
  let q : Int → ℚ := fun x => (x : ℚ) / (cert.den : ℚ)
  ⟨q30Num, q30Den, q cert.L, q (P.pO bk.1), q (P.pO bk.2),
   q (P.lOO bk.1 bk.2), q (P.mOO bk.1 bk.2),
   q (P.ph1 bk.1), q (P.ph1 bk.2), q (P.ph2 bk.1), q (P.ph2 bk.2),
   0, 0, true, 0, 4⟩

/-! ### Shell Classification, Cyclic Shell Order & Boundary-Owner Role Assignment -/

/-- Structural shell class of any site `s: Fin D.m` in a pocket decomposition `decomp`. -/
def shellKindOf {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (s : Fin D.m) : D1ShellKind :=
  if s ∈ deepShellSites D then .R
  else if ∃ j : Fin decomp.ring.k,
    match decomp.stepKind j with | .c1 t _ _ _ _ => s = t | _ => False then .T1
  else if ∃ j : Fin decomp.ring.k,
    match decomp.stepKind j with
    | .c2L a _ _ _ _ _ _ _ _ => s = a
    | .c2R a _ _ _ _ _ _ _ _ => s = a
    | _ => False then .A
  else .B

/-- Fan-capped shell label `(shellKindOf decomp s, gCap)` matching `cert.gTMode`. -/
def shellLabelOf {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert) (s : Fin D.m) : D1ShellLabel :=
  match shellKindOf decomp s with
  | .R => (.R, min (fanDegree D s) 2)
  | .T1 => (.T1, if cert.gTMode == .tge3 then min (fanDegree D s) 3 else min (fanDegree D s) 2)
  | .A => (.A, min (fanDegree D s) 2)
  | .B => (.B, min (fanDegree D s) 2)

theorem shellKindOf_ring {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k) :
    shellKindOf decomp (decomp.ring.ring j) = .R := by
  simp [shellKindOf, decomp.ring.ring_mem_deepShell j]

theorem shellKindOf_c1 {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {j : Fin decomp.ring.k} {t : Fin D.m}
    {oL oR : Fin D.B} {fL fR : D.Face} (hj : decomp.stepKind j = .c1 t oL oR fL fR) :
    shellKindOf decomp t = .T1 := by
  have hv := decomp.step_valid j
  rw [hj] at hv
  have hnd : t ∉ deepShellSites D :=
    Finset.disjoint_right.mp (deepShellSites_union_pureShellSites D).2 hv.1
  unfold shellKindOf
  split_ifs with h1
  · rfl
  · exact (h1 ⟨j, by rw [hj]⟩).elim
  · exact (h1 ⟨j, by rw [hj]⟩).elim

theorem shellKindOf_c2L {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {j : Fin decomp.ring.k} {a b : Fin D.m}
    {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2L a b oL oM oR fSSS2 fL fM fR) :
    shellKindOf decomp a = .A ∧ shellKindOf decomp b = .B := by
  have hv := decomp.step_valid j
  rw [hj] at hv
  have hna : a ∉ deepShellSites D :=
    Finset.disjoint_right.mp (deepShellSites_union_pureShellSites D).2 hv.1
  have hnb : b ∉ deepShellSites D :=
    Finset.disjoint_right.mp (deepShellSites_union_pureShellSites D).2 hv.2.1
  have hnotT1 (x : Fin D.m) (hx : x ∈ (decomp.stepKind j).pocketSites) :
      ¬ ∃ j : Fin decomp.ring.k,
        match decomp.stepKind j with | .c1 t _ _ _ _ => x = t | _ => False := by
    rintro ⟨i, hi⟩
    cases hsi : decomp.stepKind i with
    | c1 t _ _ _ _ =>
      rw [hsi] at hi
      by_cases hij : i = j
      · subst hij; rw [hj] at hsi; cases hsi
      · have hdisj := decomp.pocket_disj j i (Ne.symm hij)
        exact Finset.disjoint_left.mp hdisj hx (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
    | _ => rw [hsi] at hi; exact hi
  have ha_in : a ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hb_in : b ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hnotA_b : ¬ ∃ j : Fin decomp.ring.k,
      match decomp.stepKind j with
      | .c2L a' _ _ _ _ _ _ _ _ => b = a' | .c2R a' _ _ _ _ _ _ _ _ => b = a' | _ => False := by
    rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; rw [hj] at hi; exact hv.2.2.1 hi.symm
    · have hdisj := decomp.pocket_disj j i (Ne.symm hij)
      cases hsi : decomp.stepKind i with
      | c2L a' _ _ _ _ _ _ _ _ =>
        rw [hsi] at hi
        exact Finset.disjoint_left.mp hdisj hb_in (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
      | c2R a' _ _ _ _ _ _ _ _ =>
        rw [hsi] at hi
        exact Finset.disjoint_left.mp hdisj hb_in (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
      | _ => rw [hsi] at hi; exact hi
  constructor
  · unfold shellKindOf
    split_ifs with h1 h2
    · exact (hnotT1 a ha_in h1).elim
    · rfl
    · exact (h2 ⟨j, by rw [hj]⟩).elim
  · unfold shellKindOf
    split_ifs with h1 h2
    · exact (hnotT1 b hb_in h1).elim
    · exact (hnotA_b h2).elim
    · rfl

theorem shellKindOf_c2R {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {j : Fin decomp.ring.k} {a b : Fin D.m}
    {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2R a b oL oM oR fSSS2 fL fM fR) :
    shellKindOf decomp a = .A ∧ shellKindOf decomp b = .B := by
  have hv := decomp.step_valid j
  rw [hj] at hv
  have hna : a ∉ deepShellSites D :=
    Finset.disjoint_right.mp (deepShellSites_union_pureShellSites D).2 hv.1
  have hnb : b ∉ deepShellSites D :=
    Finset.disjoint_right.mp (deepShellSites_union_pureShellSites D).2 hv.2.1
  have hnotT1 (x : Fin D.m) (hx : x ∈ (decomp.stepKind j).pocketSites) :
      ¬ ∃ j : Fin decomp.ring.k,
        match decomp.stepKind j with | .c1 t _ _ _ _ => x = t | _ => False := by
    rintro ⟨i, hi⟩
    cases hsi : decomp.stepKind i with
    | c1 t _ _ _ _ =>
      rw [hsi] at hi
      by_cases hij : i = j
      · subst hij; rw [hj] at hsi; cases hsi
      · have hdisj := decomp.pocket_disj j i (Ne.symm hij)
        exact Finset.disjoint_left.mp hdisj hx (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
    | _ => rw [hsi] at hi; exact hi
  have ha_in : a ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hb_in : b ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hnotA_b : ¬ ∃ j : Fin decomp.ring.k,
      match decomp.stepKind j with
      | .c2L a' _ _ _ _ _ _ _ _ => b = a' | .c2R a' _ _ _ _ _ _ _ _ => b = a' | _ => False := by
    rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; rw [hj] at hi; exact hv.2.2.1 hi.symm
    · have hdisj := decomp.pocket_disj j i (Ne.symm hij)
      cases hsi : decomp.stepKind i with
      | c2L a' _ _ _ _ _ _ _ _ =>
        rw [hsi] at hi
        exact Finset.disjoint_left.mp hdisj hb_in (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
      | c2R a' _ _ _ _ _ _ _ _ =>
        rw [hsi] at hi
        exact Finset.disjoint_left.mp hdisj hb_in (by rw [hsi, hi]; simp [D1StepKind.pocketSites])
      | _ => rw [hsi] at hi; exact hi
  constructor
  · unfold shellKindOf
    split_ifs with h1 h2
    · exact (hnotT1 a ha_in h1).elim
    · rfl
    · exact (h2 ⟨j, by rw [hj]⟩).elim
  · unfold shellKindOf
    split_ifs with h1 h2
    · exact (hnotT1 b hb_in h1).elim
    · exact (hnotA_b h2).elim
    · rfl

/-- Shell sites belonging to step `j` in exact CCW boundary-fan order. -/
def stepShellList {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k) : List (Fin D.m) :=
  decomp.ring.ring j ::
    match decomp.stepKind j with
    | .c0 _ => []
    | .c1 t _ _ _ _ => [t]
    | .c2L a b _ _ _ _ _ _ _ => [a, b]
    | .c2R a b _ _ _ _ _ _ _ => [b, a]

/-- Full CCW cyclic ordering of all `ShellSites D` induced by `decomp`. -/
def shellOrder {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) : List (Fin D.m) :=
  (List.finRange decomp.ring.k).flatMap (stepShellList decomp)

theorem ownerStep_add {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r₁ r₂ : ℕ) (k : Fin D.B) :
    ownerStep D (r₁ + r₂) k = ownerStep D r₂ (ownerStep D r₁ k) := by
  induction r₂ with
  | zero => rfl
  | succ m ih =>
    rw [show r₁ + (m + 1) = (r₁ + m) + 1 by omega, ownerStep_succ_eq, ownerStep_succ_eq, ih]

theorem ownerStep_B_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    ownerStep D D.B k = k := by
  apply Fin.ext
  rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem ownerPrev_ownerStep_succ {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (r : ℕ) (k : Fin D.B) :
    ownerPrev D (ownerStep D (r + 1) k) = ownerStep D r k := by
  rw [ownerStep_succ_eq, ownerPrev_ownerNext]

theorem stepShellList_mem_iff {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k) (s : Fin D.m) :
    s ∈ stepShellList decomp j ↔
      s = decomp.ring.ring j ∨ s ∈ (decomp.stepKind j).pocketSites := by
  unfold stepShellList
  cases h : decomp.stepKind j <;> simp [D1StepKind.pocketSites, or_comm]

theorem stepShellList_nodup {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k) :
    (stepShellList decomp j).Nodup := by
  have hv := decomp.step_valid j
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have hu := decomp.ring.ring_mem_deepShell j
  unfold stepShellList
  cases h : decomp.stepKind j with
  | c0 _ => simp
  | c1 t _ _ _ _ =>
    rw [h] at hv
    have hne : decomp.ring.ring j ≠ t := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hv.1)
    simp [hne]
  | c2L a b _ _ _ _ _ _ _ =>
    rw [h] at hv
    have hna : decomp.ring.ring j ≠ a := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hv.1)
    have hnb : decomp.ring.ring j ≠ b := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hv.2.1)
    simp [hna, hnb, hv.2.2.1]
  | c2R a b _ _ _ _ _ _ _ =>
    rw [h] at hv
    have hna : decomp.ring.ring j ≠ a := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hv.1)
    have hnb : decomp.ring.ring j ≠ b := fun he => Finset.disjoint_left.mp hdisj hu (he ▸ hv.2.1)
    simp [hna, hnb, hv.2.2.1.symm]

theorem shellOrder_nodup_and_mem {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) :
    (shellOrder decomp).Nodup ∧
    (∀ s : Fin D.m, s ∈ shellOrder decomp ↔ s ∈ ShellSites D) ∧
    ((shellOrder decomp).map (fanDegree D)).sum = D.B ∧
    0 < (shellOrder decomp).length := by
  have hdisj_dp := (deepShellSites_union_pureShellSites D).2
  have hnodup : (shellOrder decomp).Nodup := by
    unfold shellOrder
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => stepShellList_nodup decomp j, ?_⟩
    exact (List.nodup_finRange decomp.ring.k).imp fun {j₁ j₂} hne => by
      intro s hs₁ hs₂
      rw [stepShellList_mem_iff] at hs₁ hs₂
      rcases hs₁ with rfl | hp₁ <;> rcases hs₂ with h | hp₂
      · exact hne (decomp.ring.ring_inj h)
      · exact Finset.disjoint_left.mp hdisj_dp (decomp.ring.ring_mem_deepShell j₁)
          (decomp.pocket_cover ▸ Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hp₂⟩)
      · exact Finset.disjoint_left.mp hdisj_dp (decomp.ring.ring_mem_deepShell j₂)
          (decomp.pocket_cover ▸ Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, h ▸ hp₁⟩)
      · exact Finset.disjoint_left.mp (decomp.pocket_disj j₁ j₂ hne) hp₁ hp₂
  have hmem : ∀ s : Fin D.m, s ∈ shellOrder decomp ↔ s ∈ ShellSites D := by
    intro s
    rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union,
      ← decomp.ring.ring_surj, ← decomp.pocket_cover]
    simp only [shellOrder, List.mem_flatMap, List.mem_finRange, true_and,
      stepShellList_mem_iff, Finset.mem_image, Finset.mem_univ, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, rfl | hp⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, hp⟩
    · rintro (⟨j, rfl⟩ | ⟨j, hp⟩)
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr hp⟩
  have htoFin : (shellOrder decomp).toFinset = ShellSites D := by
    ext s; simp [hmem s]
  have hsum : ((shellOrder decomp).map (fanDegree D)).sum = D.B := by
    have h1 : (∑ x ∈ (shellOrder decomp).toFinset, fanDegree D x) =
        ((shellOrder decomp).map (fanDegree D)).sum := List.sum_toFinset (fanDegree D) hnodup
    rw [htoFin] at h1
    rw [← h1]
    have hB := fanDegree_sum_add_ooo_eq_B D
    rw [decomp.hClean, Finset.card_empty, add_zero] at hB
    exact hB
  have hpos : 0 < (shellOrder decomp).length := by
    have h0 : decomp.ring.ring ⟨0, decomp.ring.k_pos⟩ ∈ shellOrder decomp :=
      (hmem _).mpr (decomp.ring.ring_mem_shell ⟨0, decomp.ring.k_pos⟩)
    exact List.length_pos_of_mem h0
  exact ⟨hnodup, hmem, hsum, hpos⟩

/-- Every pair of cyclically consecutive elements in `shellOrder decomp` chains
`ownerStep D (fanDegree D s_i) (fanStart s_i) = fanStart s_{i+1}` cleanly. -/
theorem shellOrder_chain {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) :
    let L := shellOrder decomp
    ∀ (i : ℕ) (hi : i < L.length),
      ownerStep D (fanDegree D L[i]) (decomp.fanStart L[i]) =
        decomp.fanStart (L[(i + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi))) := by
  intro L
  have hstep_chain (j : Fin decomp.ring.k) :
      let sl := stepShellList decomp j
      (∀ t (ht : t + 1 < sl.length),
        ownerStep D (fanDegree D sl[t]) (decomp.fanStart sl[t]) = decomp.fanStart sl[t + 1]) ∧
      (∀ (hne : sl ≠ []),
        ownerStep D (fanDegree D (sl.getLast hne)) (decomp.fanStart (sl.getLast hne)) =
          decomp.fanStart (decomp.ring.ring (finRotate decomp.ring.k j))) := by
    cases h : decomp.stepKind j with
    | c0 o =>
      have hre := decomp.ring_fan_end j
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j, h] at hrs
      rw [h] at hre
      simp only [stepShellList, h]
      refine ⟨fun t ht => by simp at ht, fun _ => ?_⟩
      simpa [D1StepKind.entryOwner, D1StepKind.exitOwner] using hre.trans hrs.symm
    | c1 t oL oR _ _ =>
      have hpf := decomp.pocket_fans j
      have hre := decomp.ring_fan_end j
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j, h] at hrs
      rw [h] at hpf hre
      simp only [stepShellList, h]
      refine ⟨fun m hm => ?_, fun _ => ?_⟩
      · have hm0 : m = 0 := by simp at hm; omega
        subst hm0; simpa [D1StepKind.entryOwner, hpf.1] using hre
      · rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, hpf.1, hrs]
        exact hpf.2
    | c2L a b oL oM oR _ _ _ _ =>
      have hpf := decomp.pocket_fans j
      have hre := decomp.ring_fan_end j
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j, h] at hrs
      rw [h] at hpf hre
      simp only [stepShellList, h]
      refine ⟨fun m hm => ?_, fun _ => ?_⟩
      · have hcases : m = 0 ∨ m = 1 := by simp at hm; omega
        rcases hcases with rfl | rfl
        · simpa [D1StepKind.entryOwner, hpf.1] using hre
        · simpa [hpf.1, hpf.2.2.1] using hpf.2.1
      · rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
          List.getLast_singleton, hpf.2.2.1, hrs]
        exact hpf.2.2.2
    | c2R a b oL oM oR _ _ _ _ =>
      have hpf := decomp.pocket_fans j
      have hre := decomp.ring_fan_end j
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j, h] at hrs
      rw [h] at hpf hre
      simp only [stepShellList, h]
      refine ⟨fun m hm => ?_, fun _ => ?_⟩
      · have hcases : m = 0 ∨ m = 1 := by simp at hm; omega
        rcases hcases with rfl | rfl
        · simpa [D1StepKind.entryOwner, hpf.1] using hre
        · simpa [hpf.1, hpf.2.2.1] using hpf.2.1
      · rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _),
          List.getLast_singleton, hpf.2.2.1, hrs]
        exact hpf.2.2.2
  -- Prove chaining on any contiguous sublist of `List.finRange k`
  have hflat : ∀ (js : List (Fin decomp.ring.k)),
      (∀ (a : ℕ) (ha : a + 1 < js.length), js[a + 1] = finRotate decomp.ring.k js[a]) →
      let M := js.flatMap (stepShellList decomp)
      (∀ (i : ℕ) (hi : i + 1 < M.length),
        ownerStep D (fanDegree D M[i]) (decomp.fanStart M[i]) = decomp.fanStart M[i + 1]) ∧
      (∀ (hjs : js ≠ []) (hM : M ≠ []),
        M[0]'(List.length_pos_iff_ne_nil.mpr hM) = decomp.ring.ring (js[0]'(List.length_pos_iff_ne_nil.mpr hjs)) ∧
        ownerStep D (fanDegree D (M.getLast hM)) (decomp.fanStart (M.getLast hM)) =
          decomp.fanStart (decomp.ring.ring (finRotate decomp.ring.k (js.getLast hjs)))) := by
    intro js
    induction js with
    | nil =>
      intro _
      exact ⟨fun _ hi => by simp at hi, fun h => (h rfl).elim⟩
    | cons j rest ih =>
      intro hrot
      have hrot_rest : ∀ (a : ℕ) (ha : a + 1 < rest.length),
          rest[a + 1] = finRotate decomp.ring.k rest[a] := fun a ha =>
        hrot (a + 1) (by simp; omega)
      obtain ⟨ih_in, ih_ends⟩ := ih hrot_rest
      let sl := stepShellList decomp j
      let Mr := rest.flatMap (stepShellList decomp)
      have hsl_ne : sl ≠ [] := by simp [sl, stepShellList]
      have hsl_pos : 0 < sl.length := List.length_pos_iff_ne_nil.mpr hsl_ne
      have hsc := hstep_chain j
      have hM_eq : (j :: rest).flatMap (stepShellList decomp) = sl ++ Mr := List.flatMap_cons
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [hM_eq] at hi ⊢
        by_cases hlt : i + 1 < sl.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hsc.1 i hlt
        · by_cases heq : i + 1 = sl.length
          · have hi_last : sl[i]'(by omega) = sl.getLast hsl_ne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hMr_pos : 0 < Mr.length := by rw [List.length_append] at hi; omega
            have hrest_ne : rest ≠ [] := by
              intro hnil; simp [Mr, hnil] at hMr_pos
            have h0_eq : rest[0]'(List.length_pos_iff_ne_nil.mpr hrest_ne) =
                finRotate decomp.ring.k j := hrot 0 (by simp; exact List.length_pos_iff_ne_nil.mpr hrest_ne)
            have hMr0 : (sl ++ Mr)[i + 1]'hi = Mr[0]'hMr_pos := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [List.getElem_append_left (by omega), hMr0, hi_last,
              (ih_ends hrest_ne (List.length_pos_iff_ne_nil.mp hMr_pos)).1, h0_eq]
            exact hsc.2 hsl_ne
          · have hge : sl.length ≤ i := by omega
            have hMr1 : (sl ++ Mr)[i + 1]'hi = Mr[(i - sl.length) + 1]'(by rw [List.length_append] at hi; omega) := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [List.getElem_append_right hge, hMr1]
            exact ih_in (i - sl.length) (by rw [List.length_append] at hi; dsimp only [Mr] at hi; omega)
      · intro _ hM
        simp only [hM_eq] at hM ⊢
        refine ⟨by rw [List.getElem_append_left hsl_pos]; rfl, ?_⟩
        cases rest with
        | nil =>
          simp only [Mr, List.flatMap_nil, List.append_nil, List.getLast_singleton]
          exact hsc.2 hsl_ne
        | cons j' rest' =>
          have hMr_ne : (j' :: rest').flatMap (stepShellList decomp) ≠ [] := by
            simp [List.flatMap_cons, stepShellList]
          have hlast_eq : (sl ++ (j' :: rest').flatMap (stepShellList decomp)).getLast hM =
              ((j' :: rest').flatMap (stepShellList decomp)).getLast hMr_ne :=
            List.getLast_append_of_ne_nil hM hMr_ne
          rw [hlast_eq, List.getLast_cons (List.cons_ne_nil j' rest')]
          exact (ih_ends (List.cons_ne_nil j' rest') hMr_ne).2
  have hfin_rot : ∀ (a : ℕ) (ha : a + 1 < (List.finRange decomp.ring.k).length),
      (List.finRange decomp.ring.k)[a + 1] =
        finRotate decomp.ring.k (List.finRange decomp.ring.k)[a] := by
    intro a ha
    rw [List.length_finRange] at ha
    apply Fin.ext
    simp only [List.getElem_finRange,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact (Nat.mod_eq_of_lt ha).symm
  obtain ⟨hIn, hEnds⟩ := hflat (List.finRange decomp.ring.k) hfin_rot
  intro i hi
  by_cases hlt : i + 1 < L.length
  · have hidx : L[(i + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi)) = L[i + 1]'hlt := by
      congr 1; exact Nat.mod_eq_of_lt hlt
    rw [hidx]
    exact hIn i hlt
  · have hi_last : i = L.length - 1 := by omega
    have hmod : (i + 1) % L.length = 0 := by rw [hi_last, show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    have hL_ne : L ≠ [] := List.length_pos_iff_ne_nil.mp (lt_of_le_of_lt (Nat.zero_le i) hi)
    have hfr_ne : List.finRange decomp.ring.k ≠ [] :=
      List.length_pos_iff_ne_nil.mp (by rw [List.length_finRange]; exact decomp.ring.k_pos)
    have hlast_fr : finRotate decomp.ring.k ((List.finRange decomp.ring.k).getLast hfr_ne) =
        (List.finRange decomp.ring.k)[0]'(List.length_pos_iff_ne_nil.mpr hfr_ne) := by
      apply Fin.ext
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_finRange, List.length_finRange, Fin.val_cast,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      rw [show decomp.ring.k - 1 + 1 = decomp.ring.k by have := decomp.ring.k_pos; omega, Nat.mod_self]
    have hgetLast : L[i] = L.getLast hL_ne := by
      rw [List.getLast_eq_getElem]; congr 1
    have h0idx : L[(i + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi)) =
        L[0]'(List.length_pos_iff_ne_nil.mpr hL_ne) := by
      congr 1
    obtain ⟨hE0, hElast⟩ := hEnds hfr_ne hL_ne
    change L[0]'(List.length_pos_iff_ne_nil.mpr hL_ne) = _ at hE0
    change ownerStep D (fanDegree D (L.getLast hL_ne)) (decomp.fanStart (L.getLast hL_ne)) = _ at hElast
    rw [hgetLast, hElast, hlast_fr, ← hE0, h0idx]

/-- Cumulative boundary-edge offset of index `i` in `shellOrder decomp`. -/
def shellOffset {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (i : ℕ) : ℕ :=
  (((shellOrder decomp).take i).map (fanDegree D)).sum

theorem shellOffset_zero {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) : shellOffset decomp 0 = 0 := rfl

theorem shellOffset_succ {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i : ℕ} (hi : i < (shellOrder decomp).length) :
    shellOffset decomp (i + 1) = shellOffset decomp i + fanDegree D (shellOrder decomp)[i] := by
  unfold shellOffset
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

theorem shellOffset_mono {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂)
    (hi₂ : i₂ ≤ (shellOrder decomp).length) :
    shellOffset decomp i₁ ≤ shellOffset decomp i₂ := by
  induction i₂ with
  | zero =>
    have h0 : i₁ = 0 := by omega
    rw [h0]
  | succ m ih =>
    by_cases h : i₁ = m + 1
    · subst h; exact le_rfl
    · have := ih (by omega) (by omega)
      rw [shellOffset_succ decomp (by omega)]
      omega

theorem shellOffset_length {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) :
    shellOffset decomp (shellOrder decomp).length = D.B := by
  unfold shellOffset
  rw [List.take_length]
  exact (shellOrder_nodup_and_mem decomp).2.2.1

theorem shellOffset_le_B {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i : ℕ} (hi : i ≤ (shellOrder decomp).length) :
    shellOffset decomp i ≤ D.B := by
  rw [← shellOffset_length decomp]
  exact shellOffset_mono decomp hi le_rfl

/-- Exact offset identification for `fanStart` and `boundaryEdgeApex` along `shellOrder decomp`. -/
theorem shellOrder_fanStart_eq_offset {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) :
    let L := shellOrder decomp
    let o0 := decomp.fanStart (L[0]'(shellOrder_nodup_and_mem decomp).2.2.2)
    (∀ (i : ℕ) (hi : i < L.length), decomp.fanStart L[i] = ownerStep D (shellOffset decomp i) o0) ∧
    (∀ (i : ℕ) (hi : i < L.length) (r : ℕ), r < fanDegree D L[i] →
      shellOffset decomp i + r < D.B ∧
      boundaryEdgeApex D (ownerStep D (shellOffset decomp i + r) o0) = L[i]) := by
  intro L o0
  have hfs : ∀ (i : ℕ) (hi : i < L.length),
      decomp.fanStart L[i] = ownerStep D (shellOffset decomp i) o0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < L.length := by omega
      have hch := shellOrder_chain decomp m hm'
      have hidx : L[(m + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le m) hm')) = L[m + 1]'hm := by
        congr 1; exact Nat.mod_eq_of_lt hm
      rw [hidx] at hch
      rw [← hch, ih hm', shellOffset_succ decomp hm', ownerStep_add]
  refine ⟨hfs, fun i hi r hr => ?_⟩
  have hlt_B : shellOffset decomp i + r < D.B := by
    have h1 := shellOffset_le_B decomp (show i + 1 ≤ L.length by omega)
    rw [shellOffset_succ decomp hi] at h1
    dsimp only [L] at hr
    omega
  refine ⟨hlt_B, ?_⟩
  have hs_sh : L[i] ∈ ShellSites D :=
    (shellOrder_nodup_and_mem decomp).2.1 L[i] |>.mp (List.getElem_mem hi)
  have hmem : ownerStep D (shellOffset decomp i + r) o0 ∈ shellBoundaryEdges D L[i] := by
    rw [decomp.fan_edges L[i] hs_sh, hfs i hi]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, (ownerStep_add D _ _ _).symm⟩
  exact (Finset.mem_filter.mp hmem).2

/-- Exact boundary-owner base-role classification on `decomp`:
1. If any zero-fan `R` site sits at `o`, role is `.r3R`.
2. Else if any zero-fan pure-shell (`B`) site sits at `o`, role is `.r3B`.
3. Else `o` sits between `sL = boundaryEdgeApex (ownerPrev o)` and `sR = boundaryEdgeApex o`:
   - `sL = sR` → interior fan role `.r1R / .r1T1 / .r1A / .r1B`,
   - `sL, sR` both `.R` → `.r2c0`,
   - `{sL, sR} = {.A.B}` → `.r2AB`,
   - otherwise → `.r2`. -/
def ownerBaseRole {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (o : Fin D.B) : D1BaseOwnerRole :=
  if ∃ j : Fin decomp.ring.k, fanDegree D (decomp.ring.ring j) = 0 ∧
      decomp.fanStart (decomp.ring.ring j) = o then .r3R
  else if ∃ s ∈ pureShellSites D, fanDegree D s = 0 ∧ decomp.fanStart s = o then .r3B
  else
    let sL := boundaryEdgeApex D (ownerPrev D o)
    let sR := boundaryEdgeApex D o
    if sL = sR then
      match shellKindOf decomp sL with
      | .R => .r1R
      | .T1 => .r1T1
      | .A => .r1A
      | .B => .r1B
    else if shellKindOf decomp sL = .R ∧ shellKindOf decomp sR = .R then .r2c0
    else if (shellKindOf decomp sL = .A ∧ shellKindOf decomp sR = .B) ∨
            (shellKindOf decomp sL = .B ∧ shellKindOf decomp sR = .A) then .r2AB
    else .r2

/-- Bin-refined role `(ownerBaseRole decomp o, binOfRadius ...)` of boundary owner `o`. -/
def ownerRoleOf {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (o : Fin D.B) : D1OwnerRole :=
  let r := ownerBaseRole decomp o
  (r, binOfRadius (P.roleCuts r) (scaledNormRadius D (D.boundary.owner o)))

/-- Auxiliary: if `0 < fanDegree D L[i]` and `o = ownerStep D r (fanStart L[i])` with `1 ≤ r < g`,
then NO zero-fan shell site has `fanStart = o` and both adjacent boundary edges belong to `L[i]`. -/
theorem shellOrder_interior_owner_props {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i : ℕ} (hi : i < (shellOrder decomp).length)
    {r : ℕ} (hr1 : 1 ≤ r) (hrg : r < fanDegree D (shellOrder decomp)[i]) :
    let s := (shellOrder decomp)[i]
    let o := ownerStep D r (decomp.fanStart s)
    (∀ u ∈ ShellSites D, fanDegree D u = 0 → decomp.fanStart u ≠ o) ∧
    boundaryEdgeApex D (ownerPrev D o) = s ∧
    boundaryEdgeApex D o = s := by
  intro s o
  let L := shellOrder decomp
  have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
  let o0 := decomp.fanStart (L[0]'hpos)
  obtain ⟨hfs, hapex⟩ := shellOrder_fanStart_eq_offset decomp
  have ho_eq : o = ownerStep D (shellOffset decomp i + r) o0 := by
    dsimp [o]; rw [hfs i hi, ← ownerStep_add]
  have hlt_B : shellOffset decomp i + r < D.B := (hapex i hi r hrg).1
  refine ⟨?_, ?_, ?_⟩
  · intro u hu hg0 hfu
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ((shellOrder_nodup_and_mem decomp).2.1 u |>.mpr hu)
    rw [hfs i' hi', ho_eq] at hfu
    have hi'_le := shellOffset_le_B decomp (le_of_lt hi')
    by_cases hB : shellOffset decomp i' = D.B
    · rw [hB, ownerStep_B_eq] at hfu
      have h0 : (0 : ℕ) = shellOffset decomp i + r :=
        ownerStep_inj_lt_B D o0 D.boundary.count_pos hlt_B hfu
      omega
    · have heq := ownerStep_inj_lt_B D o0 (by omega) hlt_B hfu
      by_cases hcmp : i' ≤ i
      · have := shellOffset_mono decomp hcmp (le_of_lt hi); omega
      · have h1 := shellOffset_mono decomp (show i + 1 ≤ i' by omega) (le_of_lt hi')
        rw [shellOffset_succ decomp hi] at h1
        omega
  · rw [ho_eq, show shellOffset decomp i + r = (shellOffset decomp i + (r - 1)) + 1 by omega,
      ownerPrev_ownerStep_succ]
    exact (hapex i hi (r - 1) (by omega)).2
  · rw [ho_eq]
    exact (hapex i hi r hrg).2

/-- Auxiliary: if `i₁, i₂` are cyclically consecutive in `shellOrder decomp` with BOTH
`1 ≤ fanDegree D L[i₁]` and `1 ≤ fanDegree D L[i₂]`, then at their shared junction
`o = fanStart L[i₂]`, NO zero-fan site sits at `o`, `boundaryEdgeApex (ownerPrev o) = L[i₁]`,
`boundaryEdgeApex o = L[i₂]`, and `L[i₁] ≠ L[i₂]`. -/
theorem shellOrder_pos_junction_props {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i₁ : ℕ} (hi₁ : i₁ < (shellOrder decomp).length)
    (hg₁ : 1 ≤ fanDegree D (shellOrder decomp)[i₁])
    (hg₂ : 1 ≤ fanDegree D ((shellOrder decomp)[(i₁ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i₁) hi₁)))) :
    let L := shellOrder decomp
    let i₂ := (i₁ + 1) % L.length
    let s₁ := L[i₁]
    let s₂ := L[i₂]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i₁) hi₁))
    let o := decomp.fanStart s₂
    (∀ u ∈ ShellSites D, fanDegree D u = 0 → decomp.fanStart u ≠ o) ∧
    boundaryEdgeApex D (ownerPrev D o) = s₁ ∧
    boundaryEdgeApex D o = s₂ ∧
    s₁ ≠ s₂ := by
  intro L i₂ s₁ s₂ o
  have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
  have hnodup := (shellOrder_nodup_and_mem decomp).1
  let o0 := decomp.fanStart (L[0]'hpos)
  obtain ⟨hfs, hapex⟩ := shellOrder_fanStart_eq_offset decomp
  have hi₂_lt : i₂ < L.length := Nat.mod_lt _ hpos
  have hg₁' : 1 ≤ fanDegree D s₁ := hg₁
  have hg₂' : 1 ≤ fanDegree D s₂ := hg₂
  have hL_ge2 : 2 ≤ L.length := by
    have hk5 := decomp.ring.hk5
    have hcard : decomp.ring.k ≤ L.length := by
      have h1 : (deepShellSites D).card ≤ (ShellSites D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (ShellSites D).card = L.length := by
        rw [← (by ext x; simp [L, (shellOrder_nodup_and_mem decomp).2.1 x] : L.toFinset = ShellSites D),
          List.toFinset_card_of_nodup hnodup]
      have h3 : (deepShellSites D).card = decomp.ring.k := by
        rw [← decomp.ring.ring_surj, Finset.card_image_of_injective _ decomp.ring.ring_inj,
          Finset.card_univ, Fintype.card_fin]
      omega
    omega
  have hi₁_ne_i₂ : i₁ ≠ i₂ := by
    dsimp only [i₂, L] at *
    by_cases hlt : i₁ + 1 < (shellOrder decomp).length
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hlast : i₁ = (shellOrder decomp).length - 1 := by omega
      rw [hlast, show (shellOrder decomp).length - 1 + 1 = (shellOrder decomp).length by omega, Nat.mod_self]; omega
  have hs_ne : s₁ ≠ s₂ := fun he => hi₁_ne_i₂ ((List.Nodup.getElem_inj_iff hnodup).mp he)
  have ho_eq : o = ownerStep D (shellOffset decomp i₂) o0 := hfs i₂ hi₂_lt
  have hfg1 : 1 ≤ fanDegree D (shellOrder decomp)[i₁] := hg₁
  have hfg2 : 1 ≤ fanDegree D (shellOrder decomp)[i₂] := hg₂
  have hoff2_lt : shellOffset decomp i₂ < D.B := by
    have := (hapex i₂ hi₂_lt 0 (by omega)).1; omega
  have hprev_eq : ownerPrev D o =
      ownerStep D (shellOffset decomp i₁ + (fanDegree D s₁ - 1)) o0 := by
    have hch := shellOrder_chain decomp i₁ hi₁
    have hstep : o = ownerStep D (fanDegree D s₁) (decomp.fanStart s₁) := hch.symm
    rw [hstep, hfs i₁ hi₁, ← ownerStep_add,
      show shellOffset decomp i₁ + fanDegree D s₁ =
        (shellOffset decomp i₁ + (fanDegree D s₁ - 1)) + 1 by omega,
      ownerPrev_ownerStep_succ]
  refine ⟨?_, ?_, ?_, hs_ne⟩
  · intro u hu hg0 hfu
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ((shellOrder_nodup_and_mem decomp).2.1 u |>.mpr hu)
    rw [hfs i' hi', ho_eq] at hfu
    have hi'_le := shellOffset_le_B decomp (le_of_lt hi')
    have hi'_ne1 : i' ≠ i₁ := fun h => by subst h; omega
    have hi'_ne2 : i' ≠ i₂ := fun h => by subst h; omega
    dsimp only [L] at *
    by_cases hwrap : i₁ + 1 < (shellOrder decomp).length
    · have hi₂_eq : i₂ = i₁ + 1 := Nat.mod_eq_of_lt hwrap
      by_cases hB : shellOffset decomp i' = D.B
      · rw [hB, ownerStep_B_eq] at hfu
        have h0 := ownerStep_inj_lt_B D o0 D.boundary.count_pos hoff2_lt hfu
        have h1 : shellOffset decomp i₁ + fanDegree D (shellOrder decomp)[i₁] = shellOffset decomp i₂ := by
          rw [hi₂_eq, shellOffset_succ decomp hi₁]
        omega
      · have heq := ownerStep_inj_lt_B D o0 (by omega) hoff2_lt hfu
        by_cases hcmp : i' ≤ i₁
        · have h1 := shellOffset_mono decomp hcmp (le_of_lt hi₁)
          have h2 : shellOffset decomp i₂ = shellOffset decomp i₁ + fanDegree D (shellOrder decomp)[i₁] := by
            rw [hi₂_eq, shellOffset_succ decomp hi₁]
          omega
        · have h1 := shellOffset_mono decomp (show i₂ + 1 ≤ i' by omega) (le_of_lt hi')
          rw [shellOffset_succ decomp hi₂_lt] at h1
          omega
    · have hi₁_last : i₁ = (shellOrder decomp).length - 1 := by omega
      have hi₂_zero : i₂ = 0 := by
        dsimp [i₂]; rw [hi₁_last, show (shellOrder decomp).length - 1 + 1 = (shellOrder decomp).length by omega, Nat.mod_self]
      have hoff2_zero : shellOffset decomp i₂ = 0 := by rw [hi₂_zero]; rfl
      by_cases hB : shellOffset decomp i' = D.B
      · have h1 := shellOffset_mono decomp (show i' ≤ i₁ by omega) (le_of_lt hi₁)
        have h2 := shellOffset_length decomp
        rw [show (shellOrder decomp).length = i₁ + 1 by omega, shellOffset_succ decomp hi₁] at h2
        omega
      · have heq := ownerStep_inj_lt_B D o0 (by omega) hoff2_lt hfu
        have h1 := shellOffset_mono decomp (show 1 ≤ i' by omega) (le_of_lt hi')
        rw [show (1 : ℕ) = i₂ + 1 by omega, shellOffset_succ decomp hi₂_lt, hoff2_zero] at h1
        omega
  · rw [hprev_eq]
    have hlt1 : fanDegree D s₁ - 1 < fanDegree D (shellOrder decomp)[i₁] := by
      change fanDegree D (shellOrder decomp)[i₁] - 1 < _; omega
    exact (hapex i₁ hi₁ (fanDegree D s₁ - 1) hlt1).2
  · rw [ho_eq]
    have hlt2 : 0 < fanDegree D (shellOrder decomp)[i₂] := by omega
    simpa using (hapex i₂ hi₂_lt 0 hlt2).2

/-- Auxiliary: if `i₁, iM, i₂` are cyclically consecutive in `shellOrder decomp` with
`1 ≤ fanDegree D L[i₁]`, `fanDegree D L[iM] = 0`, `1 ≤ fanDegree D L[i₂]`, then `L[iM]`
is the UNIQUE zero-fan shell site sitting at `o = fanStart L[iM]`. -/
theorem shellOrder_isolated_zero_fan {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {i₁ : ℕ} (hi₁ : i₁ < (shellOrder decomp).length)
    (hg₁ : 1 ≤ fanDegree D (shellOrder decomp)[i₁])
    (hgM : fanDegree D ((shellOrder decomp)[(i₁ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i₁) hi₁))) = 0)
    (hg₂ : 1 ≤ fanDegree D ((shellOrder decomp)[(i₁ + 2) % (shellOrder decomp).length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i₁) hi₁)))) :
    let L := shellOrder decomp
    let iM := (i₁ + 1) % L.length
    let sM := L[iM]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i₁) hi₁))
    ∀ u ∈ ShellSites D, fanDegree D u = 0 → decomp.fanStart u = decomp.fanStart sM → u = sM := by
  intro L iM sM u hu hg0 hfu
  have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
  let o0 := decomp.fanStart (L[0]'hpos)
  obtain ⟨hfs, hapex⟩ := shellOrder_fanStart_eq_offset decomp
  let i₂ := (i₁ + 2) % L.length
  have hiM_lt : iM < L.length := Nat.mod_lt _ hpos
  have hi₂_lt : i₂ < L.length := Nat.mod_lt _ hpos
  have hL_ge3 : 3 ≤ L.length := by
    have hk5 := decomp.ring.hk5
    have hnodup := (shellOrder_nodup_and_mem decomp).1
    have h1 : (deepShellSites D).card ≤ (ShellSites D).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (ShellSites D).card = L.length := by
      rw [← (by ext x; simp [L, (shellOrder_nodup_and_mem decomp).2.1 x] : L.toFinset = ShellSites D),
        List.toFinset_card_of_nodup hnodup]
    have h3 : (deepShellSites D).card = decomp.ring.k := by
      rw [← decomp.ring.ring_surj, Finset.card_image_of_injective _ decomp.ring.ring_inj,
        Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem ((shellOrder_nodup_and_mem decomp).2.1 u |>.mpr hu)
  by_contra hne
  have hfg2 : 1 ≤ fanDegree D (shellOrder decomp)[i₂] := hg₂
  have hfgM : fanDegree D (shellOrder decomp)[iM] = 0 := hgM
  have hi'_neM : i' ≠ iM := fun h => hne (by subst h; rfl)
  have hi'_ne1 : i' ≠ i₁ := fun h => by subst h; omega
  have hi'_ne2 : i' ≠ i₂ := fun h => by subst h; omega
  have hf_eq : decomp.fanStart sM = decomp.fanStart L[i₂] := by
    have hch := shellOrder_chain decomp iM hiM_lt
    have hget : L[(iM + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le iM) hiM_lt)) = L[i₂]'hi₂_lt := by
      congr 1; dsimp [iM, i₂]; rw [Nat.mod_add_mod, Nat.add_assoc]
    rw [hget] at hch
    change decomp.fanStart L[iM] = decomp.fanStart L[i₂]
    have h0 : ownerStep D (fanDegree D L[iM]) (decomp.fanStart L[iM]) = decomp.fanStart L[iM] := by
      change ownerStep D (fanDegree D (shellOrder decomp)[iM]) _ = _
      rw [hfgM]; rfl
    exact h0.symm.trans hch
  rw [hf_eq, hfs i' hi', hfs i₂ hi₂_lt] at hfu
  have hi'_le := shellOffset_le_B decomp (le_of_lt hi')
  have hoff2_lt : shellOffset decomp i₂ < D.B := by
    have := (hapex i₂ hi₂_lt 0 (by omega)).1; omega
  dsimp only [L] at *
  by_cases h1 : i₁ + 2 < (shellOrder decomp).length
  · have hiM_eq : iM = i₁ + 1 := by dsimp only [iM, L]; exact Nat.mod_eq_of_lt (by omega)
    have hi₂_eq : i₂ = i₁ + 2 := by dsimp only [i₂, L]; exact Nat.mod_eq_of_lt h1
    have hstep12 : shellOffset decomp i₂ = shellOffset decomp i₁ + fanDegree D (shellOrder decomp)[i₁] := by
      rw [hi₂_eq, show i₁ + 2 = (i₁ + 1) + 1 by omega, shellOffset_succ decomp (by omega),
        shellOffset_succ decomp hi₁]
      have hgm0 : fanDegree D ((shellOrder decomp)[i₁ + 1]'(by omega)) = 0 := by
        have he : ((shellOrder decomp)[i₁ + 1]'(by omega)) = ((shellOrder decomp)[iM]'hiM_lt) := by
          congr 1; exact hiM_eq.symm
        rw [he]; exact hgM
      rw [hgm0, add_zero]
    by_cases hB : shellOffset decomp i' = D.B
    · rw [hB, ownerStep_B_eq] at hfu
      have h0 := ownerStep_inj_lt_B D o0 D.boundary.count_pos hoff2_lt hfu
      omega
    · have heq := ownerStep_inj_lt_B D o0 (by omega) hoff2_lt hfu
      by_cases hcmp : i' ≤ i₁
      · have := shellOffset_mono decomp hcmp (le_of_lt hi₁); omega
      · have := shellOffset_mono decomp (show i₂ + 1 ≤ i' by omega) (le_of_lt hi')
        rw [shellOffset_succ decomp hi₂_lt] at this; omega
  · by_cases h2 : i₁ + 1 < (shellOrder decomp).length
    · have hi₁_eq : i₁ = (shellOrder decomp).length - 2 := by omega
      have hiM_eq : iM = (shellOrder decomp).length - 1 := by dsimp [iM]; rw [Nat.mod_eq_of_lt h2]; omega
      have hi₂_eq : i₂ = 0 := by
        dsimp [i₂]; rw [hi₁_eq, show (shellOrder decomp).length - 2 + 2 = (shellOrder decomp).length by omega, Nat.mod_self]
      have hoff2_zero : shellOffset decomp i₂ = 0 := by rw [hi₂_eq]; rfl
      by_cases hB : shellOffset decomp i' = D.B
      · have hle := shellOffset_mono decomp (show i' ≤ i₁ by omega) (le_of_lt hi₁)
        have htot := shellOffset_length decomp
        rw [show (shellOrder decomp).length = (i₁ + 1) + 1 by omega, shellOffset_succ decomp (by omega),
          shellOffset_succ decomp hi₁] at htot
        have hgm : fanDegree D ((shellOrder decomp)[i₁ + 1]'(by omega)) = 0 := by
          have he : ((shellOrder decomp)[i₁ + 1]'(by omega)) = ((shellOrder decomp)[iM]'hiM_lt) := by
            congr 1; omega
          rw [he]; exact hgM
        omega
      · have heq := ownerStep_inj_lt_B D o0 (by omega) hoff2_lt hfu
        have hle := shellOffset_mono decomp (show 1 ≤ i' by omega) (le_of_lt hi')
        rw [show (1 : ℕ) = i₂ + 1 by omega, shellOffset_succ decomp hi₂_lt, hoff2_zero] at hle
        omega
    · have hi₁_eq : i₁ = (shellOrder decomp).length - 1 := by omega
      have hiM_eq : iM = 0 := by
        dsimp [iM]; rw [hi₁_eq, show (shellOrder decomp).length - 1 + 1 = (shellOrder decomp).length by omega, Nat.mod_self]
      have hi₂_eq : i₂ = 1 := by
        dsimp [i₂]; rw [hi₁_eq, show (shellOrder decomp).length - 1 + 2 = (shellOrder decomp).length + 1 by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hoff2_zero : shellOffset decomp i₂ = 0 := by
        rw [hi₂_eq, show (1 : ℕ) = 0 + 1 from rfl, shellOffset_succ decomp hpos, shellOffset_zero, zero_add]
        have he : ((shellOrder decomp)[0]'hpos) = ((shellOrder decomp)[iM]'hiM_lt) := by
          congr 1; exact hiM_eq.symm
        rw [he]; exact hgM
      by_cases hB : shellOffset decomp i' = D.B
      · have hle := shellOffset_mono decomp (show i' ≤ i₁ by omega) (le_of_lt hi₁)
        have htot := shellOffset_length decomp
        rw [show (shellOrder decomp).length = i₁ + 1 by omega, shellOffset_succ decomp hi₁] at htot
        omega
      · have heq := ownerStep_inj_lt_B D o0 (by omega) hoff2_lt hfu
        have hle := shellOffset_mono decomp (show 2 ≤ i' by omega) (le_of_lt hi')
        rw [show (2 : ℕ) = i₂ + 1 by omega, shellOffset_succ decomp hi₂_lt, hoff2_zero] at hle
        omega

/-- Exact interior fan owner base role: every strictly interior owner of `s`'s boundary fan
receives `.r1R / .r1T1 / .r1A / .r1B` according to `shellKindOf decomp s`. -/
theorem ownerBaseRole_interior_fan {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {s : Fin D.m} (hs : s ∈ ShellSites D)
    {r : ℕ} (hr1 : 1 ≤ r) (hrg : r < fanDegree D s) :
    ownerBaseRole decomp (ownerStep D r (decomp.fanStart s)) =
      match shellKindOf decomp s with
      | .R => .r1R | .T1 => .r1T1 | .A => .r1A | .B => .r1B := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((shellOrder_nodup_and_mem decomp).2.1 s |>.mpr hs)
  obtain ⟨hno0, hprev, hcur⟩ := shellOrder_interior_owner_props decomp hi hr1 hrg
  have h1 : ¬ ∃ j : Fin decomp.ring.k, fanDegree D (decomp.ring.ring j) = 0 ∧
      decomp.fanStart (decomp.ring.ring j) = ownerStep D r (decomp.fanStart (shellOrder decomp)[i]) := by
    rintro ⟨j, hg, hf⟩
    exact hno0 _ (decomp.ring.ring_mem_shell j) hg hf
  have h2 : ¬ ∃ u ∈ pureShellSites D, fanDegree D u = 0 ∧
      decomp.fanStart u = ownerStep D r (decomp.fanStart (shellOrder decomp)[i]) := by
    rintro ⟨u, hu, hg, hf⟩
    exact hno0 u ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hu) hg hf
  unfold ownerBaseRole
  simp [h1, h2, hprev, hcur]

/-- Exact characterization of `.r2c0` owners: `ownerBaseRole decomp o = .r2c0` IF AND ONLY IF
`o` is the apex of a `c0` step `j` whose flanking inner-ring sites both have positive fan degree. -/
theorem ownerBaseRole_eq_r2c0_iff {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (o : Fin D.B) :
    ownerBaseRole decomp o = .r2c0 ↔
      ∃ j : Fin decomp.ring.k,
        decomp.stepKind j = .c0 o ∧
        1 ≤ fanDegree D (decomp.ring.ring j) ∧
        1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) := by
  let L := shellOrder decomp
  have hnodup := (shellOrder_nodup_and_mem decomp).1
  have hmem := (shellOrder_nodup_and_mem decomp).2.1
  have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
  -- Locate consecutive `stepShellList` entries inside `shellOrder decomp`
  have hsucc_c0 (j : Fin decomp.ring.k) (hc0 : decomp.stepKind j = .c0 o) :
      ∃ (i₁ : ℕ) (hi₁ : i₁ < L.length),
        L[i₁] = decomp.ring.ring j ∧
        L[(i₁ + 1) % L.length]'(Nat.mod_lt _ hpos) = decomp.ring.ring (finRotate decomp.ring.k j) := by
    have hrec : ∀ (js : List (Fin decomp.ring.k)),
        (∀ a (ha : a + 1 < js.length), js[a + 1] = finRotate decomp.ring.k js[a]) →
        ∀ j₀ ∈ js, decomp.stepKind j₀ = .c0 o →
          let M := js.flatMap (stepShellList decomp)
          ∃ (i₁ : ℕ) (hi₁ : i₁ < M.length),
            M[i₁] = decomp.ring.ring j₀ ∧
            ((∃ hlt : i₁ + 1 < M.length, M[i₁ + 1]'hlt = decomp.ring.ring (finRotate decomp.ring.k j₀)) ∨
             (i₁ + 1 = M.length ∧ ∃ hjs : js ≠ [], j₀ = js.getLast hjs)) := by
      intro js
      induction js with
      | nil => intro _ _ h; simp at h
      | cons a rest ih =>
        intro hrot j₀ hj₀ hc0'
        have hrot_r : ∀ m (hm : m + 1 < rest.length), rest[m + 1] = finRotate decomp.ring.k rest[m] :=
          fun m hm => hrot (m + 1) (by simp; omega)
        simp only [List.mem_cons] at hj₀
        rcases hj₀ with rfl | hrest
        · refine ⟨0, by simp [List.flatMap_cons, stepShellList, hc0'],
            by simp [List.flatMap_cons, stepShellList, hc0'], ?_⟩
          cases rest with
          | nil =>
            right
            exact ⟨by simp [List.flatMap_cons, stepShellList, hc0'], List.cons_ne_nil _ _, by simp⟩
          | cons b rest' =>
            left
            have hb : b = finRotate decomp.ring.k j₀ := hrot 0 (by simp)
            refine ⟨by simp [List.flatMap_cons, stepShellList, hc0'], ?_⟩
            simp [List.flatMap_cons, stepShellList, hc0', hb]
        · obtain ⟨i₁, hi₁, hget, hnext⟩ := ih hrot_r j₀ hrest hc0'
          let sl := stepShellList decomp a
          refine ⟨sl.length + i₁, by simp only [List.flatMap_cons, List.length_append, sl]; omega, ?_, ?_⟩
          · simp only [List.flatMap_cons]
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa [sl] using hget
          · rcases hnext with ⟨hlt, hget2⟩ | ⟨heq, hne, hlast⟩
            · left
              refine ⟨by simp only [List.flatMap_cons, List.length_append, sl]; omega, ?_⟩
              simp only [List.flatMap_cons]
              rw [List.getElem_append_right (by dsimp only [sl]; omega)]
              have hidx : (rest.flatMap (stepShellList decomp))[sl.length + i₁ + 1 - (stepShellList decomp a).length]'(by dsimp only [sl]; omega) =
                  (rest.flatMap (stepShellList decomp))[i₁ + 1]'hlt := by congr 1; dsimp only [sl]; omega
              rw [hidx]; exact hget2
            · right
              refine ⟨by simp only [List.flatMap_cons, List.length_append, sl]; omega, List.cons_ne_nil _ _, ?_⟩
              rw [List.getLast_cons hne]
              exact hlast
    have hfin_rot : ∀ a (ha : a + 1 < (List.finRange decomp.ring.k).length),
        (List.finRange decomp.ring.k)[a + 1] =
          finRotate decomp.ring.k (List.finRange decomp.ring.k)[a] := by
      intro a ha
      rw [List.length_finRange] at ha
      apply Fin.ext
      simp only [List.getElem_finRange,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact (Nat.mod_eq_of_lt ha).symm
    obtain ⟨i₁, hi₁, h1, h2⟩ := hrec (List.finRange decomp.ring.k) hfin_rot j (List.mem_finRange j) hc0
    refine ⟨i₁, hi₁, h1, ?_⟩
    rcases h2 with ⟨hlt, hget2⟩ | ⟨heq, hne, hlast⟩
    · have hget : L[(i₁ + 1) % L.length]'(Nat.mod_lt _ hpos) = L[i₁ + 1]'hlt := by
        congr 1; exact Nat.mod_eq_of_lt hlt
      rw [hget]; exact hget2
    · have hmod : (i₁ + 1) % L.length = 0 := by
        change (i₁ + 1) % ((List.finRange decomp.ring.k).flatMap (stepShellList decomp)).length = 0
        rw [heq, Nat.mod_self]
      have h0 : L[0]'hpos = decomp.ring.ring ⟨0, decomp.ring.k_pos⟩ := by
        have hfr0 : (List.finRange decomp.ring.k)[0]'(by rw [List.length_finRange]; exact decomp.ring.k_pos) =
            ⟨0, decomp.ring.k_pos⟩ := by simp [List.getElem_finRange]
        cases hfr : List.finRange decomp.ring.k with
        | nil => exact (hne hfr).elim
        | cons x xs =>
          have hx : x = ⟨0, decomp.ring.k_pos⟩ := by simpa [hfr] using hfr0
          simp [L, shellOrder, hfr, List.flatMap_cons, stepShellList, hx]
      have hj_last : finRotate decomp.ring.k j = ⟨0, decomp.ring.k_pos⟩ := by
        rw [hlast, List.getLast_eq_getElem]
        apply Fin.ext
        simp only [List.getElem_finRange, List.length_finRange, Fin.val_cast,
          DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        rw [show decomp.ring.k - 1 + 1 = decomp.ring.k by have := decomp.ring.k_pos; omega, Nat.mod_self]
      have hget0 : L[(i₁ + 1) % L.length]'(Nat.mod_lt _ hpos) = L[0]'hpos := by congr 1
      rw [hget0, h0, hj_last]
  constructor
  · intro hrole
    unfold ownerBaseRole at hrole
    by_cases h3R : ∃ j : Fin decomp.ring.k, fanDegree D (decomp.ring.ring j) = 0 ∧
        decomp.fanStart (decomp.ring.ring j) = o
    · rw [ite_eq_left h3R] at hrole; cases hrole
    rw [ite_eq_right h3R] at hrole
    by_cases h3B : ∃ s ∈ pureShellSites D, fanDegree D s = 0 ∧ decomp.fanStart s = o
    · rw [ite_eq_left h3B] at hrole; cases hrole
    rw [ite_eq_right h3B] at hrole
    dsimp only at hrole
    set sL := boundaryEdgeApex D (ownerPrev D o)
    set sR := boundaryEdgeApex D o
    by_cases hEq : sL = sR
    · rw [ite_eq_left hEq] at hrole
      cases hsk : shellKindOf decomp sL <;> rw [hsk] at hrole <;> cases hrole
    rw [ite_eq_right hEq] at hrole
    by_cases h2c0 : shellKindOf decomp sL = .R ∧ shellKindOf decomp sR = .R
    · clear hrole
      have hno0 : ∀ u ∈ ShellSites D, fanDegree D u = 0 → decomp.fanStart u ≠ o := by
        intro u hu hg0 hfu
        rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union] at hu
        rcases hu with hds | hps
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (decomp.ring.ring_surj.symm ▸ hds)
          exact h3R ⟨j, hg0, hfu⟩
        · exact h3B ⟨u, hps, hg0, hfu⟩
      have hsL_sh : sL ∈ ShellSites D := (boundaryEdgeFace_edges_of_clean D decomp.hClean _).1
      have hsR_sh : sR ∈ ShellSites D := (boundaryEdgeFace_edges_of_clean D decomp.hClean _).1
      have hkind_R {s : Fin D.m} (hs : s ∈ ShellSites D) (hk : shellKindOf decomp s = .R) :
          s ∈ deepShellSites D := by
        by_contra hnd
        have hps : s ∈ pureShellSites D :=
          (Finset.mem_union.mp ((deepShellSites_union_pureShellSites D).1.symm ▸ hs)).resolve_left hnd
        rw [← decomp.pocket_cover] at hps
        obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
        cases h : decomp.stepKind j with
        | c0 _ => rw [h] at hjp; simp [D1StepKind.pocketSites] at hjp
        | c1 t _ _ _ _ =>
          rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
          subst hjp; rw [shellKindOf_c1 decomp h] at hk; cases hk
        | c2L a b _ _ _ _ _ _ _ =>
          rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
          rcases hjp with rfl | rfl
          · rw [(shellKindOf_c2L decomp h).1] at hk; cases hk
          · rw [(shellKindOf_c2L decomp h).2] at hk; cases hk
        | c2R a b _ _ _ _ _ _ _ =>
          rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
          rcases hjp with rfl | rfl
          · rw [(shellKindOf_c2R decomp h).1] at hk; cases hk
          · rw [(shellKindOf_c2R decomp h).2] at hk; cases hk
      have hsL_ds : sL ∈ deepShellSites D := hkind_R hsL_sh h2c0.1
      have hsR_ds : sR ∈ deepShellSites D := hkind_R hsR_sh h2c0.2
      obtain ⟨jL, _, hjL⟩ := Finset.mem_image.mp (decomp.ring.ring_surj.symm ▸ hsL_ds)
      obtain ⟨jR, _, hjR⟩ := Finset.mem_image.mp (decomp.ring.ring_surj.symm ▸ hsR_ds)
      have hgL : 1 ≤ fanDegree D (decomp.ring.ring jL) := by
        have hm : ownerPrev D o ∈ shellBoundaryEdges D (decomp.ring.ring jL) := by
          simp [shellBoundaryEdges, sL, hjL]
        exact Finset.card_pos.mpr ⟨_, hm⟩
      have hgR : 1 ≤ fanDegree D (decomp.ring.ring jR) := by
        have hm : o ∈ shellBoundaryEdges D (decomp.ring.ring jR) := by
          simp [shellBoundaryEdges, sR, hjR]
        exact Finset.card_pos.mpr ⟨_, hm⟩
      have ho_endL : ownerStep D (fanDegree D (decomp.ring.ring jL)) (decomp.fanStart (decomp.ring.ring jL)) = o := by
        have hm : ownerPrev D o ∈ shellBoundaryEdges D (decomp.ring.ring jL) := by
          simp [shellBoundaryEdges, sL, hjL]
        rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell jL)] at hm
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range] at hr
        have hr_last : r + 1 = fanDegree D (decomp.ring.ring jL) := by
          by_contra hne
          have hlt : r + 1 < fanDegree D (decomp.ring.ring jL) := by omega
          have hm2 : ownerStep D (r + 1) (decomp.fanStart (decomp.ring.ring jL)) ∈
              shellBoundaryEdges D (decomp.ring.ring jL) := by
            rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell jL)]
            exact Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr hlt, rfl⟩
          have hnext_eq : ownerStep D (r + 1) (decomp.fanStart (decomp.ring.ring jL)) = o := by
            rw [ownerStep_succ_eq, hreq, ownerNext_ownerPrev]
          rw [hnext_eq] at hm2
          have : sR = sL := ((Finset.mem_filter.mp hm2).2).trans hjL
          exact hEq this.symm
        rw [← hr_last, ownerStep_succ_eq, hreq, ownerNext_ownerPrev]
      have hre := decomp.ring_fan_end jL
      rw [ho_endL] at hre
      cases hsk : decomp.stepKind jL with
      | c0 o' =>
        rw [hsk] at hre
        have hoo : o' = o := hre.symm
        subst hoo
        have hjR_eq : finRotate decomp.ring.k jL = jR := by
          have hst := decomp.ring_fan_start (finRotate decomp.ring.k jL)
          rw [ringPrev_finRotate decomp.ring.k_pos jL, hsk] at hst
          change decomp.fanStart (decomp.ring.ring (finRotate decomp.ring.k jL)) = o' at hst
          have hpos_next : 1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k jL)) := by
            by_contra h0
            exact hno0 _ (decomp.ring.ring_mem_shell _) (by omega) hst
          have hmem_next : o' ∈ shellBoundaryEdges D (decomp.ring.ring (finRotate decomp.ring.k jL)) := by
            rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell _), hst]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          have hapeq : decomp.ring.ring (finRotate decomp.ring.k jL) = decomp.ring.ring jR :=
            ((Finset.mem_filter.mp hmem_next).2).symm.trans hjR.symm
          exact decomp.ring.ring_inj hapeq
        exact ⟨jL, hsk, hgL, hjR_eq ▸ hgR⟩
      | c1 t oL oR fL fR =>
        exfalso
        have hv := decomp.step_valid jL; have hpf := decomp.pocket_fans jL
        rw [hsk] at hre hv hpf
        have hoL : oL = o := hre.symm
        have hgt1 : 1 ≤ fanDegree D t := hv.2.2.1
        have hm_t : o ∈ shellBoundaryEdges D t := by
          rw [decomp.fan_edges t ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1),
            hpf.1, hoL]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        have : sR = t := (Finset.mem_filter.mp hm_t).2
        exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hsR_ds (this ▸ hv.1)
      | c2L a b oL oM oR fSSS2 fL fM fR =>
        exfalso
        have hv := decomp.step_valid jL; have hpf := decomp.pocket_fans jL
        rw [hsk] at hre hv hpf
        have hoL : oL = o := hre.symm
        have hga1 : 1 ≤ fanDegree D a := hv.2.2.2.2.1
        have hm_a : o ∈ shellBoundaryEdges D a := by
          rw [decomp.fan_edges a ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1),
            hpf.1, hoL]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        have : sR = a := (Finset.mem_filter.mp hm_a).2
        exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hsR_ds (this ▸ hv.1)
      | c2R a b oL oM oR fSSS2 fL fM fR =>
        exfalso
        have hv := decomp.step_valid jL; have hpf := decomp.pocket_fans jL
        rw [hsk] at hre hv hpf
        have hoL : oL = o := hre.symm
        by_cases hgb : fanDegree D b = 0
        · exact hno0 b ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1) hgb (hpf.1.trans hoL)
        · have hm_b : o ∈ shellBoundaryEdges D b := by
            rw [decomp.fan_edges b ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1),
              hpf.1, hoL]
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          have : sR = b := (Finset.mem_filter.mp hm_b).2
          exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hsR_ds (this ▸ hv.2.1)
    · rw [ite_eq_right h2c0] at hrole
      split_ifs at hrole
  · rintro ⟨j, hc0, hgL, hgR⟩
    obtain ⟨i₁, hi₁, h1, h2⟩ := hsucc_c0 j hc0
    have hprops := shellOrder_pos_junction_props decomp hi₁ (h1 ▸ hgL) (h2 ▸ hgR)
    have ho_eq : decomp.fanStart (L[(i₁ + 1) % L.length]'(Nat.mod_lt _ hpos)) = o := by
      rw [h2]
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j, hc0] at hrs
      exact hrs
    dsimp only at hprops
    rw [ho_eq, h1, h2] at hprops
    have h3R : ¬ ∃ i : Fin decomp.ring.k, fanDegree D (decomp.ring.ring i) = 0 ∧
        decomp.fanStart (decomp.ring.ring i) = o := by
      rintro ⟨i, hg, hf⟩; exact hprops.1 _ (decomp.ring.ring_mem_shell i) hg hf
    have h3B : ¬ ∃ u ∈ pureShellSites D, fanDegree D u = 0 ∧ decomp.fanStart u = o := by
      rintro ⟨u, hu, hg, hf⟩
      exact hprops.1 u ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hu) hg hf
    unfold ownerBaseRole
    simp only [h3R, h3B, hprops.2.1, hprops.2.2.1, hprops.2.2.2,
      shellKindOf_ring decomp j, shellKindOf_ring decomp (finRotate decomp.ring.k j),
      ↓reduceIte, and_self]

/-- Exact boundary-owner base-role theorems for every junction owner of `c0`, `c1`, `c2L`, `c2R`
steps. -/
theorem ownerBaseRole_junction_of_pos_step {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {s₁ s₂ : Fin D.m} {o : Fin D.B}
    (h1 : ∃ (i₁ : ℕ) (hi₁ : i₁ < (shellOrder decomp).length),
      (shellOrder decomp)[i₁] = s₁ ∧
      (shellOrder decomp)[(i₁ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ (shellOrder_nodup_and_mem decomp).2.2.2) = s₂)
    (hg₁ : 1 ≤ fanDegree D s₁) (hg₂ : 1 ≤ fanDegree D s₂)
    (ho : decomp.fanStart s₂ = o) :
    ownerBaseRole decomp o =
      if shellKindOf decomp s₁ = .R ∧ shellKindOf decomp s₂ = .R then .r2c0
      else if (shellKindOf decomp s₁ = .A ∧ shellKindOf decomp s₂ = .B) ∨
              (shellKindOf decomp s₁ = .B ∧ shellKindOf decomp s₂ = .A) then .r2AB
      else .r2 := by
  obtain ⟨i₁, hi₁, hs₁, hs₂⟩ := h1
  have hp := shellOrder_pos_junction_props decomp hi₁ (hs₁ ▸ hg₁) (hs₂ ▸ hg₂)
  dsimp only at hp
  rw [hs₁, hs₂, ho] at hp
  have h3R : ¬ ∃ j : Fin decomp.ring.k, fanDegree D (decomp.ring.ring j) = 0 ∧
      decomp.fanStart (decomp.ring.ring j) = o := by
    rintro ⟨j, hg, hf⟩; exact hp.1 _ (decomp.ring.ring_mem_shell j) hg hf
  have h3B : ¬ ∃ u ∈ pureShellSites D, fanDegree D u = 0 ∧ decomp.fanStart u = o := by
    rintro ⟨u, hu, hg, hf⟩
    exact hp.1 u ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hu) hg hf
  unfold ownerBaseRole
  simp [h3R, h3B, hp.2.1, hp.2.2.1, hp.2.2.2]

theorem ownerBaseRole_zero_ring {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k)
    (hg0 : fanDegree D (decomp.ring.ring j) = 0) :
    ownerBaseRole decomp (decomp.fanStart (decomp.ring.ring j)) = .r3R := by
  unfold ownerBaseRole
  have hex : ∃ i : Fin decomp.ring.k, fanDegree D (decomp.ring.ring i) = 0 ∧
      decomp.fanStart (decomp.ring.ring i) = decomp.fanStart (decomp.ring.ring j) := ⟨j, hg0, rfl⟩
  simp [hex]

/-! ### Antisymmetric Edge Indicators & Global Dual Weight Construction -/

/-- Unconditionally antisymmetric directed edge indicator:
`edgeInd a b c e.swap = -edgeInd a b c e` for all `a, b, c, e`. -/
def edgeInd {α : Type*} [DecidableEq α] (a b : α) (c : ℝ) (e : α × α) : ℝ :=
  (if e = (a, b) then c else 0) - (if e = (b, a) then c else 0)

theorem edgeInd_antisymm {α : Type*} [DecidableEq α] (a b : α) (c : ℝ) (e : α × α) :
    edgeInd a b c e.swap = -edgeInd a b c e := by
  rcases e with ⟨x, y⟩
  unfold edgeInd
  simp only [Prod.swap, Prod.mk.injEq]
  by_cases h1 : x = a ∧ y = b <;> by_cases h2 : x = b ∧ y = a <;>
    simp [and_comm, h1, h2]

theorem edgeInd_self {α : Type*} [DecidableEq α] {a b : α} (hne : a ≠ b) (c : ℝ) :
    edgeInd a b c (a, b) = c := by
  unfold edgeInd
  simp [hne]

theorem edgeInd_rev {α : Type*} [DecidableEq α] {a b : α} (hne : a ≠ b) (c : ℝ) :
    edgeInd a b c (b, a) = -c := by
  unfold edgeInd
  simp [hne.symm]

theorem edgeInd_zero_of_ne {α : Type*} [DecidableEq α] {a b x y : α} (c : ℝ)
    (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    edgeInd a b c (x, y) = 0 := by
  unfold edgeInd
  simp [h1, h2]

/-- Per-step `SS` edge flux contribution for step `j: Fin decomp.ring.k`. -/
def stepSSFlux {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (f : D1SSEdgeKind → ℝ)
    (j : Fin decomp.ring.k) (e : Fin D.m × Fin D.m) : ℝ :=
  let uL := decomp.ring.ring j
  let uR := decomp.ring.ring (finRotate decomp.ring.k j)
  match decomp.stepKind j with
  | .c0 _ => edgeInd uL uR (f .c0) e
  | .c1 t _ _ _ _ =>
      edgeInd uL uR (f .c1) e + edgeInd uL t (f .e1) e + edgeInd t uR (f .e1) e
  | .c2L a b _ _ _ _ _ _ _ =>
      edgeInd uL uR (f .c2) e + edgeInd uL a (f .RA) e + edgeInd a b (f .AB) e +
      edgeInd uL b (f .RB) e + edgeInd b uR (f .RBo) e
  | .c2R a b _ _ _ _ _ _ _ =>
      edgeInd uL uR (f .c2) e + edgeInd uL b (f .RBo) e + edgeInd b a (f .AB) e +
      edgeInd b uR (f .RB) e + edgeInd a uR (f .RA) e

theorem stepSSFlux_antisymm {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (f : D1SSEdgeKind → ℝ)
    (j : Fin decomp.ring.k) (e : Fin D.m × Fin D.m) :
    stepSSFlux decomp f j e.swap = -stepSSFlux decomp f j e := by
  unfold stepSSFlux
  cases decomp.stepKind j <;> simp only [edgeInd_antisymm] <;> ring

/-- Unique boundary index of a boundary site `x ∈ BoundarySites D`. -/
def ownerIdxOf {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {x : Fin D.m} (hx : x ∈ BoundarySites D) : Fin D.B :=
  ((mem_BoundarySites_iff D x).mp hx).choose

theorem ownerIdxOf_spec {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {x : Fin D.m} (hx : x ∈ BoundarySites D) :
    D.boundary.owner (ownerIdxOf D hx) = x :=
  ((mem_BoundarySites_iff D x).mp hx).choose_spec

theorem ownerIdxOf_owner {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (a : Fin D.B) :
    ownerIdxOf D (D.boundary.owner_boundary a) = a :=
  D.owner_injective (ownerIdxOf_spec D (D.boundary.owner_boundary a))

/-- Four-layer antisymmetric directed edge weight on `D` induced by `D1DualParams`. -/
def buildEdgeFlux {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ)
    (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) (e : Fin D.m × Fin D.m) : ℝ :=
  let (x, y) := e
  let tOO : ℝ := ∑ a : Fin D.B,
    edgeInd (D.boundary.owner a) (D.boundary.owner (D.boundary.next a))
      (fOO (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a))) e
  let tOS : ℝ :=
    (if hx : x ∈ BoundarySites D then
      if y ∈ ShellSites D then fOS (ownerRoleOf decomp P (ownerIdxOf D hx)) (shellLabelOf decomp cert y) else 0
    else 0) -
    (if hy : y ∈ BoundarySites D then
      if x ∈ ShellSites D then fOS (ownerRoleOf decomp P (ownerIdxOf D hy)) (shellLabelOf decomp cert x) else 0
    else 0)
  let tZR : ℝ :=
    (if x = decomp.ring.v0 ∧ y ∈ ShellSites D then fZR else 0) -
    (if y = decomp.ring.v0 ∧ x ∈ ShellSites D then fZR else 0)
  let tSS : ℝ := ∑ j : Fin decomp.ring.k, stepSSFlux decomp fSS j e
  tOO + tOS + tZR + tSS

theorem buildEdgeFlux_antisymm {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ) (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) (e : Fin D.m × Fin D.m) :
    buildEdgeFlux decomp P fOO fOS fZR fSS e.swap =
      -buildEdgeFlux decomp P fOO fOS fZR fSS e := by
  rcases e with ⟨x, y⟩
  unfold buildEdgeFlux
  have h1 : ∀ a : Fin D.B,
      edgeInd (D.boundary.owner a) (D.boundary.owner (D.boundary.next a))
        (fOO (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a))) (x, y).swap =
      -edgeInd (D.boundary.owner a) (D.boundary.owner (D.boundary.next a))
        (fOO (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a))) (x, y) :=
    fun a => edgeInd_antisymm _ _ _ (x, y)
  have h2 : ∀ j : Fin decomp.ring.k,
      stepSSFlux decomp fSS j (x, y).swap = -stepSSFlux decomp fSS j (x, y) :=
    fun j => stepSSFlux_antisymm decomp fSS j (x, y)
  dsimp only [Prod.swap] at h1 h2 ⊢
  simp only [h1, h2, Finset.sum_neg_distrib]
  ring

/-- Global balanced dual weight assignment `Oracles.PhysicalBridge.GlobalDualWeights D` constructed
directly from `decomp: D1PocketDecomposition D` and `P: D1DualParams cert`. -/
def buildGlobalDualWeights {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert) :
    GlobalDualWeights D :=
  let q : Int → ℝ := fun z => (z : ℝ) / (cert.den : ℝ)
  { L := q cert.L
    p := fun v =>
      if v = decomp.ring.v0 then q cert.pZ
      else if v ∈ ShellSites D then q (P.pS (shellLabelOf decomp cert v))
      else if hv : v ∈ BoundarySites D then q (P.pO (ownerRoleOf decomp P (ownerIdxOf D hv)))
      else 0
    lx := buildEdgeFlux decomp P
      (fun r1 r2 => q (P.lOO r1 r2)) (fun r sl => q (P.lOS r sl)) (q P.lZR) (fun ek => q (P.lSS ek))
    lx_antisymm := buildEdgeFlux_antisymm decomp P _ _ _ _
    le := buildEdgeFlux decomp P
      (fun r1 r2 => q (P.mOO r1 r2)) (fun r sl => q (P.mOS r sl)) (q P.mZR) (fun ek => q (P.mSS ek))
    le_antisymm := buildEdgeFlux_antisymm decomp P _ _ _ _
    phi1 := fun v =>
      if hv : v ∈ BoundarySites D then q (P.ph1 (ownerRoleOf decomp P (ownerIdxOf D hv))) else 0
    phi2 := fun v =>
      if hv : v ∈ BoundarySites D then q (P.ph2 (ownerRoleOf decomp P (ownerIdxOf D hv))) else 0
    wL := fun _ => 0
    wR := fun _ => 0 }

/-! ### Exact Pointwise Evaluation of `buildGlobalDualWeights` on Every Vertex & Edge -/

theorem buildGlobalDualWeights_p_v0 {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert) :
    (buildGlobalDualWeights decomp P).p decomp.ring.v0 = (cert.pZ : ℝ) / (cert.den : ℝ) := by
  simp [buildGlobalDualWeights]

theorem buildGlobalDualWeights_p_shell {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    {s : Fin D.m} (hs : s ∈ ShellSites D) :
    (buildGlobalDualWeights decomp P).p s =
      (P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ) := by
  have hne : s ≠ decomp.ring.v0 := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ decomp.ring.v0_mem_deep)
  simp [buildGlobalDualWeights, hne, hs]

theorem buildGlobalDualWeights_p_owner {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (a : Fin D.B) :
    (buildGlobalDualWeights decomp P).p (D.boundary.owner a) =
      (P.pO (ownerRoleOf decomp P a) : ℝ) / (cert.den : ℝ) := by
  have hb : D.boundary.owner a ∈ BoundarySites D := D.boundary.owner_boundary a
  have hne : D.boundary.owner a ≠ decomp.ring.v0 := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) hb (h ▸ decomp.ring.v0_mem_deep)
  have hns : D.boundary.owner a ∉ ShellSites D :=
    Finset.disjoint_left.mp (disjoint_boundary_shell D) hb
  simp [buildGlobalDualWeights, hne, hns, hb, ownerIdxOf_owner]

theorem buildEdgeFlux_OO {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ) (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) (a : Fin D.B) :
    buildEdgeFlux decomp P fOO fOS fZR fSS
      (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) =
      fOO (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a)) := by
  have h7 : 7 ≤ D.B := seven_le_boundary D
  have h7c : 7 ≤ D.boundary.count := h7
  have hb1 : D.boundary.owner a ∈ BoundarySites D := D.boundary.owner_boundary a
  have hb2 : D.boundary.owner (D.boundary.next a) ∈ BoundarySites D := D.boundary.owner_boundary _
  have hns1 : D.boundary.owner a ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_boundary_shell D) hb1
  have hns2 : D.boundary.owner (D.boundary.next a) ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_boundary_shell D) hb2
  have hne_a : D.boundary.owner a ≠ D.boundary.owner (D.boundary.next a) :=
    D.boundary.neighbor_labels_ne (by omega) a
  have hSS_zero (j : Fin decomp.ring.k) :
      stepSSFlux decomp fSS j (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) = 0 := by
    have hnot (u v : Fin D.m) (c : ℝ) (hu : u ∈ ShellSites D) :
        edgeInd u v c (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) = 0 :=
      edgeInd_zero_of_ne _ (fun h => hns1 (h.1 ▸ hu)) (fun h => hns2 (h.2 ▸ hu))
    have hv := decomp.step_valid j
    have huL := decomp.ring.ring_mem_shell j
    have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
    cases h : decomp.stepKind j with
    | c0 _ => simp only [stepSSFlux, h]; exact hnot _ _ _ huL
    | c1 t _ _ _ _ =>
      rw [h] at hv
      have ht : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL, hnot _ _ _ huL, hnot _ _ _ ht]; ring
    | c2L x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL, hnot _ _ _ huL, hnot _ _ _ hx, hnot _ _ _ huL, hnot _ _ _ hy]; ring
    | c2R x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL, hnot _ _ _ huL, hnot _ _ _ hy, hnot _ _ _ hy, hnot _ _ _ hx]; ring
  have hOO_sum : (∑ a' : Fin D.B,
      edgeInd (D.boundary.owner a') (D.boundary.owner (D.boundary.next a'))
        (fOO (ownerRoleOf decomp P a') (ownerRoleOf decomp P (D.boundary.next a')))
        (D.boundary.owner a, D.boundary.owner (D.boundary.next a))) =
      fOO (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a)) := by
    rw [Finset.sum_eq_single a]
    · exact edgeInd_self hne_a _
    · intro a' _ hne'
      apply edgeInd_zero_of_ne
      · intro h; exact hne' (D.owner_injective h.1.symm)
      · intro h
        have h1 : D.boundary.next a' = a := D.owner_injective h.1.symm
        have h2 : a' = D.boundary.next a := D.owner_injective h.2.symm
        have h2step : finRotate D.B (finRotate D.B a) = a := by
          rw [← DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_eq_finRotate D,
            ← DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.ownerNext_eq_finRotate D, ← h2, h1]
        have hval := congrArg Fin.val h2step
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
          Nat.mod_add_mod, Nat.add_assoc] at hval
        have hlt := a.isLt
        by_cases hlt2 : a.val + 2 < D.B
        · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
        · rw [show (a.val + 2) % D.B = a.val + 2 - D.B by
              rw [← Nat.mod_eq_of_lt (show a.val + 2 - D.B < D.B by omega),
                ← Nat.add_mod_right (a.val + 2 - D.B) D.B,
                show a.val + 2 - D.B + D.B = a.val + 2 by omega]] at hval
          omega
    · intro h; exact (h (Finset.mem_univ a)).elim
  unfold buildEdgeFlux
  simp only [hns1, hns2, ↓reduceIte, dite_eq_ite, ite_self, and_false, sub_self, add_zero, hOO_sum,
    Finset.sum_eq_zero fun j _ => hSS_zero j]

theorem buildEdgeFlux_OS {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ) (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) (a : Fin D.B) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    buildEdgeFlux decomp P fOO fOS fZR fSS (D.boundary.owner a, s) =
      fOS (ownerRoleOf decomp P a) (shellLabelOf decomp cert s) := by
  have hb : D.boundary.owner a ∈ BoundarySites D := D.boundary.owner_boundary a
  have hns : D.boundary.owner a ∉ ShellSites D := Finset.disjoint_left.mp (disjoint_boundary_shell D) hb
  have hnb : s ∉ BoundarySites D := Finset.disjoint_right.mp (disjoint_boundary_shell D) hs
  have hne_v0 : D.boundary.owner a ≠ decomp.ring.v0 := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_deep D) hb (h ▸ decomp.ring.v0_mem_deep)
  have hs_ne_v0 : s ≠ decomp.ring.v0 := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ decomp.ring.v0_mem_deep)
  have hOO_zero (a' : Fin D.B) :
      edgeInd (D.boundary.owner a') (D.boundary.owner (D.boundary.next a'))
        (fOO (ownerRoleOf decomp P a') (ownerRoleOf decomp P (D.boundary.next a')))
        (D.boundary.owner a, s) = 0 :=
    edgeInd_zero_of_ne _ (fun h => hnb (h.2 ▸ D.boundary.owner_boundary _))
      (fun h => hnb (h.2 ▸ D.boundary.owner_boundary _))
  have hSS_zero (j : Fin decomp.ring.k) : stepSSFlux decomp fSS j (D.boundary.owner a, s) = 0 := by
    have hnot (u v : Fin D.m) (c : ℝ) (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D) :
        edgeInd u v c (D.boundary.owner a, s) = 0 :=
      edgeInd_zero_of_ne _ (fun h => hns (h.1 ▸ hu)) (fun h => hns (h.1 ▸ hv))
    have hv := decomp.step_valid j
    have huL := decomp.ring.ring_mem_shell j
    have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
    cases h : decomp.stepKind j with
    | c0 _ => simp only [stepSSFlux, h]; exact hnot _ _ _ huL huR
    | c1 t _ _ _ _ =>
      rw [h] at hv
      have ht : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL ht, hnot _ _ _ ht huR]; ring
    | c2L x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL hx, hnot _ _ _ hx hy, hnot _ _ _ huL hy, hnot _ _ _ hy huR]; ring
    | c2R x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL hy, hnot _ _ _ hy hx, hnot _ _ _ hy huR, hnot _ _ _ hx huR]; ring
  unfold buildEdgeFlux
  simp only [hb, hs, hnb, hns, hne_v0, hs_ne_v0, ↓reduceDIte, ↓reduceIte, false_and,
    ownerIdxOf_owner, Finset.sum_eq_zero fun a' _ => hOO_zero a',
    Finset.sum_eq_zero fun j _ => hSS_zero j]
  ring

theorem buildEdgeFlux_ZR {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ) (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    buildEdgeFlux decomp P fOO fOS fZR fSS (decomp.ring.v0, s) = fZR := by
  have hv0_d : decomp.ring.v0 ∈ DeepSites D := decomp.ring.v0_mem_deep
  have hv0_nb : decomp.ring.v0 ∉ BoundarySites D := Finset.disjoint_right.mp (disjoint_boundary_deep D) hv0_d
  have hv0_ns : decomp.ring.v0 ∉ ShellSites D := Finset.disjoint_right.mp (disjoint_shell_deep D) hv0_d
  have hs_nb : s ∉ BoundarySites D := Finset.disjoint_right.mp (disjoint_boundary_shell D) hs
  have hs_ne : s ≠ decomp.ring.v0 := fun h => hv0_ns (h ▸ hs)
  have hOO_zero (a' : Fin D.B) :
      edgeInd (D.boundary.owner a') (D.boundary.owner (D.boundary.next a'))
        (fOO (ownerRoleOf decomp P a') (ownerRoleOf decomp P (D.boundary.next a')))
        (decomp.ring.v0, s) = 0 :=
    edgeInd_zero_of_ne _ (fun h => hv0_nb (h.1 ▸ D.boundary.owner_boundary _))
      (fun h => hv0_nb (h.1 ▸ D.boundary.owner_boundary _))
  have hSS_zero (j : Fin decomp.ring.k) : stepSSFlux decomp fSS j (decomp.ring.v0, s) = 0 := by
    have hnot (u v : Fin D.m) (c : ℝ) (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D) :
        edgeInd u v c (decomp.ring.v0, s) = 0 :=
      edgeInd_zero_of_ne _ (fun h => hv0_ns (h.1 ▸ hu)) (fun h => hv0_ns (h.1 ▸ hv))
    have hv := decomp.step_valid j
    have huL := decomp.ring.ring_mem_shell j
    have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
    cases h : decomp.stepKind j with
    | c0 _ => simp only [stepSSFlux, h]; exact hnot _ _ _ huL huR
    | c1 t _ _ _ _ =>
      rw [h] at hv
      have ht : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL ht, hnot _ _ _ ht huR]; ring
    | c2L x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL hx, hnot _ _ _ hx hy, hnot _ _ _ huL hy, hnot _ _ _ hy huR]; ring
    | c2R x y _ _ _ _ _ _ _ =>
      rw [h] at hv
      have hx : x ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
      have hy : y ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
      simp only [stepSSFlux, h]
      rw [hnot _ _ _ huL huR, hnot _ _ _ huL hy, hnot _ _ _ hy hx, hnot _ _ _ hy huR, hnot _ _ _ hx huR]; ring
  unfold buildEdgeFlux
  simp only [hv0_nb, hs_nb, hs, hs_ne, ↓reduceDIte, ↓reduceIte, true_and, false_and,
    Finset.sum_eq_zero fun a' _ => hOO_zero a',
    Finset.sum_eq_zero fun j _ => hSS_zero j]
  ring

/-- On any `SS` edge `(x, y)` with `x, y ∈ ShellSites D`, `buildEdgeFlux` collapses to
the pure `SS` sum `∑ j, stepSSFlux decomp fSS j (x, y)`. -/
theorem buildEdgeFlux_SS_eq_sum {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (fOO : D1OwnerRole → D1OwnerRole → ℝ) (fOS : D1OwnerRole → D1ShellLabel → ℝ)
    (fZR : ℝ) (fSS : D1SSEdgeKind → ℝ) {x y : Fin D.m}
    (hx : x ∈ ShellSites D) (hy : y ∈ ShellSites D) :
    buildEdgeFlux decomp P fOO fOS fZR fSS (x, y) =
      ∑ j : Fin decomp.ring.k, stepSSFlux decomp fSS j (x, y) := by
  have hx_nb : x ∉ BoundarySites D := Finset.disjoint_right.mp (disjoint_boundary_shell D) hx
  have hy_nb : y ∉ BoundarySites D := Finset.disjoint_right.mp (disjoint_boundary_shell D) hy
  have hx_ne : x ≠ decomp.ring.v0 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hx (h ▸ decomp.ring.v0_mem_deep)
  have hy_ne : y ≠ decomp.ring.v0 := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hy (h ▸ decomp.ring.v0_mem_deep)
  have hOO_zero (a' : Fin D.B) :
      edgeInd (D.boundary.owner a') (D.boundary.owner (D.boundary.next a'))
        (fOO (ownerRoleOf decomp P a') (ownerRoleOf decomp P (D.boundary.next a'))) (x, y) = 0 :=
    edgeInd_zero_of_ne _ (fun h => hx_nb (h.1 ▸ D.boundary.owner_boundary _))
      (fun h => hx_nb (h.1 ▸ D.boundary.owner_boundary _))
  unfold buildEdgeFlux
  simp only [hx_nb, hy_nb, hx_ne, hy_ne, ↓reduceDIte, ↓reduceIte, false_and,
    Finset.sum_eq_zero fun a' _ => hOO_zero a']
  ring

/-- Inner-ring `SS` edge evaluation: on `(ring j, ring (j+1))`, only step `j` contributes. -/
theorem stepSSFlux_sum_ringEdge {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (fSS : D1SSEdgeKind → ℝ) (j : Fin decomp.ring.k) :
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i
      (decomp.ring.ring j, decomp.ring.ring (finRotate decomp.ring.k j))) =
      match decomp.stepKind j with
      | .c0 _ => fSS .c0
      | .c1 _ _ _ _ _ => fSS .c1
      | .c2L _ _ _ _ _ _ _ _ _ => fSS .c2
      | .c2R _ _ _ _ _ _ _ _ _ => fSS .c2 := by
  have hk5 := decomp.ring.hk5
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have huL_ds := decomp.ring.ring_mem_deepShell j
  have huR_ds := decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)
  have hne_u : decomp.ring.ring j ≠ decomp.ring.ring (finRotate decomp.ring.k j) :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
  have hpure_zero (u v : Fin D.m) (c : ℝ) (hp : u ∈ pureShellSites D ∨ v ∈ pureShellSites D) :
      edgeInd u v c (decomp.ring.ring j, decomp.ring.ring (finRotate decomp.ring.k j)) = 0 := by
    apply edgeInd_zero_of_ne
    · rintro ⟨h1, h2⟩
      rcases hp with hu | hv
      · exact Finset.disjoint_left.mp hdisj huL_ds (h1 ▸ hu)
      · exact Finset.disjoint_left.mp hdisj huR_ds (h2 ▸ hv)
    · rintro ⟨h1, h2⟩
      rcases hp with hu | hv
      · exact Finset.disjoint_left.mp hdisj huR_ds (h2 ▸ hu)
      · exact Finset.disjoint_left.mp hdisj huL_ds (h1 ▸ hv)
  have hother (i : Fin decomp.ring.k) (c : ℝ) (hne : i ≠ j) :
      edgeInd (decomp.ring.ring i) (decomp.ring.ring (finRotate decomp.ring.k i)) c
        (decomp.ring.ring j, decomp.ring.ring (finRotate decomp.ring.k j)) = 0 := by
    apply edgeInd_zero_of_ne
    · rintro ⟨h1, _⟩; exact hne (decomp.ring.ring_inj h1.symm)
    · rintro ⟨h1, h2⟩
      have ha : finRotate decomp.ring.k i = j := decomp.ring.ring_inj h1.symm
      have hb : i = finRotate decomp.ring.k j := decomp.ring.ring_inj h2.symm
      have h2s : finRotate decomp.ring.k (finRotate decomp.ring.k j) = j := by rw [← hb, ha]
      have hv := congrArg Fin.val h2s
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
        Nat.mod_add_mod, Nat.add_assoc] at hv
      have hjlt := j.isLt
      by_cases hlt2 : j.val + 2 < decomp.ring.k
      · rw [Nat.mod_eq_of_lt hlt2] at hv; omega
      · rw [show (j.val + 2) % decomp.ring.k = j.val + 2 - decomp.ring.k by
            rw [← Nat.mod_eq_of_lt (show j.val + 2 - decomp.ring.k < decomp.ring.k by omega),
              ← Nat.add_mod_right (j.val + 2 - decomp.ring.k) decomp.ring.k,
              show j.val + 2 - decomp.ring.k + decomp.ring.k = j.val + 2 by omega]] at hv
        omega
  rw [Finset.sum_eq_single j]
  · have hv := decomp.step_valid j
    cases h : decomp.stepKind j with
    | c0 _ => simp only [stepSSFlux, h]; exact edgeInd_self hne_u _
    | c1 t _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [edgeInd_self hne_u, hpure_zero _ _ _ (Or.inr hv.1), hpure_zero _ _ _ (Or.inl hv.1)]; ring
    | c2L a b _ _ _ _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [edgeInd_self hne_u, hpure_zero _ _ _ (Or.inr hv.1), hpure_zero _ _ _ (Or.inl hv.1),
        hpure_zero _ _ _ (Or.inr hv.2.1), hpure_zero _ _ _ (Or.inl hv.2.1)]; ring
    | c2R a b _ _ _ _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [edgeInd_self hne_u, hpure_zero _ _ _ (Or.inr hv.2.1), hpure_zero _ _ _ (Or.inl hv.2.1),
        hpure_zero _ _ _ (Or.inl hv.2.1), hpure_zero _ _ _ (Or.inl hv.1)]; ring
  · intro i _ hne
    have hv := decomp.step_valid i
    cases h : decomp.stepKind i with
    | c0 _ => simp only [stepSSFlux, h]; exact hother i _ hne
    | c1 t _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [hother i _ hne, hpure_zero _ _ _ (Or.inr hv.1), hpure_zero _ _ _ (Or.inl hv.1)]; ring
    | c2L a b _ _ _ _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [hother i _ hne, hpure_zero _ _ _ (Or.inr hv.1), hpure_zero _ _ _ (Or.inl hv.1),
        hpure_zero _ _ _ (Or.inr hv.2.1), hpure_zero _ _ _ (Or.inl hv.2.1)]; ring
    | c2R a b _ _ _ _ _ _ _ =>
      rw [h] at hv; simp only [stepSSFlux, h]
      rw [hother i _ hne, hpure_zero _ _ _ (Or.inr hv.2.1), hpure_zero _ _ _ (Or.inl hv.2.1),
        hpure_zero _ _ _ (Or.inl hv.2.1), hpure_zero _ _ _ (Or.inl hv.1)]; ring
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Pocket `SS` edge evaluation: on any edge touching a pure-shell vertex of step `j`,
only step `j` contributes, and all 3 (or 5) pocket edges evaluate to their exact `fSS` weights. -/
theorem stepSSFlux_sum_pocket_other_zero {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (fSS : D1SSEdgeKind → ℝ)
    {j i : Fin decomp.ring.k} (hne : i ≠ j) {x y : Fin D.m}
    (hp : x ∈ (decomp.stepKind j).pocketSites ∨ y ∈ (decomp.stepKind j).pocketSites) :
    stepSSFlux decomp fSS i (x, y) = 0 := by
  have hdisj_dp := (deepShellSites_union_pureShellSites D).2
  have hdisj_ij := decomp.pocket_disj j i (Ne.symm hne)
  have hsub_pure : (decomp.stepKind j).pocketSites ⊆ pureShellSites D := fun z hz =>
    decomp.pocket_cover ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩
  have hnot (u v : Fin D.m) (c : ℝ)
      (hu : u ∈ deepShellSites D ∨ u ∈ (decomp.stepKind i).pocketSites)
      (hv : v ∈ deepShellSites D ∨ v ∈ (decomp.stepKind i).pocketSites) :
      edgeInd u v c (x, y) = 0 := by
    have hneq (p q : Fin D.m) (hp' : p ∈ (decomp.stepKind j).pocketSites)
        (hq' : q ∈ deepShellSites D ∨ q ∈ (decomp.stepKind i).pocketSites) : p ≠ q := by
      rintro rfl
      rcases hq' with hd | hi
      · exact Finset.disjoint_left.mp hdisj_dp hd (hsub_pure hp')
      · exact Finset.disjoint_left.mp hdisj_ij hp' hi
    apply edgeInd_zero_of_ne
    · rintro ⟨rfl, rfl⟩; rcases hp with hx | hy
      · exact hneq x x hx hu rfl
      · exact hneq y y hy hv rfl
    · rintro ⟨rfl, rfl⟩; rcases hp with hx | hy
      · exact hneq x x hx hv rfl
      · exact hneq y y hy hu rfl
  have huL : decomp.ring.ring i ∈ deepShellSites D := decomp.ring.ring_mem_deepShell i
  have huR : decomp.ring.ring (finRotate decomp.ring.k i) ∈ deepShellSites D :=
    decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k i)
  cases h : decomp.stepKind i with
  | c0 _ => simp only [stepSSFlux, h]; exact hnot _ _ _ (Or.inl huL) (Or.inl huR)
  | c1 t _ _ _ _ =>
    have ht : t ∈ (decomp.stepKind i).pocketSites := by rw [h]; simp [D1StepKind.pocketSites]
    simp only [stepSSFlux, h]
    rw [hnot _ _ _ (Or.inl huL) (Or.inl huR), hnot _ _ _ (Or.inl huL) (Or.inr ht),
      hnot _ _ _ (Or.inr ht) (Or.inl huR)]; ring
  | c2L a b _ _ _ _ _ _ _ =>
    have ha : a ∈ (decomp.stepKind i).pocketSites := by rw [h]; simp [D1StepKind.pocketSites]
    have hb : b ∈ (decomp.stepKind i).pocketSites := by rw [h]; simp [D1StepKind.pocketSites]
    simp only [stepSSFlux, h]
    rw [hnot _ _ _ (Or.inl huL) (Or.inl huR), hnot _ _ _ (Or.inl huL) (Or.inr ha),
      hnot _ _ _ (Or.inr ha) (Or.inr hb), hnot _ _ _ (Or.inl huL) (Or.inr hb),
      hnot _ _ _ (Or.inr hb) (Or.inl huR)]; ring
  | c2R a b _ _ _ _ _ _ _ =>
    have ha : a ∈ (decomp.stepKind i).pocketSites := by rw [h]; simp [D1StepKind.pocketSites]
    have hb : b ∈ (decomp.stepKind i).pocketSites := by rw [h]; simp [D1StepKind.pocketSites]
    simp only [stepSSFlux, h]
    rw [hnot _ _ _ (Or.inl huL) (Or.inl huR), hnot _ _ _ (Or.inl huL) (Or.inr hb),
      hnot _ _ _ (Or.inr hb) (Or.inr ha), hnot _ _ _ (Or.inr hb) (Or.inl huR),
      hnot _ _ _ (Or.inr ha) (Or.inl huR)]; ring

theorem stepSSFlux_sum_c1_edges {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (fSS : D1SSEdgeKind → ℝ) {j : Fin decomp.ring.k}
    {t : Fin D.m} {oL oR : Fin D.B} {fL fR : D.Face}
    (hj : decomp.stepKind j = .c1 t oL oR fL fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (uL, t)) = fSS .e1 ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (t, uR)) = fSS .e1 := by
  intro uL uR
  have hv := decomp.step_valid j; rw [hj] at hv
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have huL_ne_uR : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have huL_ne_t : uL ≠ t := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.1)
  have huR_ne_t : uR ≠ t := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.1)
  have ht_mem : t ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  constructor
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huR_ne_t h.2.symm) (fun h => huL_ne_t h.2.symm),
        edgeInd_self huL_ne_t,
        edgeInd_zero_of_ne _ (fun h => huL_ne_t h.1) (fun h => huL_ne_uR h.1)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inr ht_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_t h.1.symm) (fun h => huR_ne_t h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_t h.1.symm) (fun h => huL_ne_uR h.2.symm),
        edgeInd_self huR_ne_t.symm]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl ht_mem)

theorem stepSSFlux_sum_c2L_edges {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (fSS : D1SSEdgeKind → ℝ) {j : Fin decomp.ring.k}
    {a b : Fin D.m} {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2L a b oL oM oR fSSS2 fL fM fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (uL, a)) = fSS .RA ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (a, b)) = fSS .AB ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (uL, b)) = fSS .RB ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (b, uR)) = fSS .RBo := by
  intro uL uR
  have hv := decomp.step_valid j; rw [hj] at hv
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have huL_ne_uR : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have huL_ne_a : uL ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.1)
  have huR_ne_a : uR ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.1)
  have huL_ne_b : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
  have huR_ne_b : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
  have hab : a ≠ b := hv.2.2.1
  have ha_mem : a ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hb_mem : b ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huR_ne_a h.2.symm) (fun h => huL_ne_a h.2.symm),
        edgeInd_self huL_ne_a,
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1) (fun h => huL_ne_b h.1),
        edgeInd_zero_of_ne _ (fun h => hab h.2) (fun h => huL_ne_b h.1),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1) (fun h => huL_ne_uR h.1)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inr ha_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1.symm) (fun h => huR_ne_a h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1.symm) (fun h => huL_ne_b h.2.symm),
        edgeInd_self hab,
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1.symm) (fun h => hab h.1),
        edgeInd_zero_of_ne _ (fun h => hab h.1) (fun h => huR_ne_a h.1.symm)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl ha_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huR_ne_b h.2.symm) (fun h => huL_ne_b h.2.symm),
        edgeInd_zero_of_ne _ (fun h => hab h.2.symm) (fun h => huL_ne_a h.1),
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1) (fun h => huL_ne_b h.1),
        edgeInd_self huL_ne_b,
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1) (fun h => huL_ne_uR h.1)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inr hb_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huR_ne_b h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => hab h.1.symm),
        edgeInd_zero_of_ne _ (fun h => hab h.1.symm) (fun h => huR_ne_a h.2),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huL_ne_uR h.2.symm),
        edgeInd_self huR_ne_b.symm]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl hb_mem)

theorem stepSSFlux_sum_c2R_edges {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (fSS : D1SSEdgeKind → ℝ) {j : Fin decomp.ring.k}
    {a b : Fin D.m} {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2R a b oL oM oR fSSS2 fL fM fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (uL, b)) = fSS .RBo ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (b, a)) = fSS .AB ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (b, uR)) = fSS .RB ∧
    (∑ i : Fin decomp.ring.k, stepSSFlux decomp fSS i (a, uR)) = fSS .RA := by
  intro uL uR
  have hv := decomp.step_valid j; rw [hj] at hv
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have huL_ne_uR : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have huL_ne_a : uL ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.1)
  have huR_ne_a : uR ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.1)
  have huL_ne_b : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
  have huR_ne_b : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
  have hab : a ≠ b := hv.2.2.1
  have ha_mem : a ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  have hb_mem : b ∈ (decomp.stepKind j).pocketSites := by rw [hj]; simp [D1StepKind.pocketSites]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huR_ne_b h.2.symm) (fun h => huL_ne_b h.2.symm),
        edgeInd_self huL_ne_b,
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1) (fun h => huL_ne_a h.1),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1) (fun h => huL_ne_uR h.1),
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1) (fun h => huL_ne_uR h.1)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inr hb_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huR_ne_b h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huL_ne_a h.2.symm),
        edgeInd_self hab.symm,
        edgeInd_zero_of_ne _ (fun h => huR_ne_a h.2.symm) (fun h => huR_ne_b h.1.symm),
        edgeInd_zero_of_ne _ (fun h => hab h.1.symm) (fun h => huR_ne_b h.1.symm)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl hb_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huR_ne_b h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_b h.1.symm) (fun h => huL_ne_uR h.2.symm),
        edgeInd_zero_of_ne _ (fun h => huR_ne_a h.2) (fun h => hab h.1.symm),
        edgeInd_self huR_ne_b.symm,
        edgeInd_zero_of_ne _ (fun h => hab h.1.symm) (fun h => huR_ne_b h.1.symm)]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl hb_mem)
  · rw [Finset.sum_eq_single j _ (fun h => (h (Finset.mem_univ j)).elim)]
    · unfold stepSSFlux; rw [hj]; dsimp only
      rw [edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1.symm) (fun h => huR_ne_a h.1.symm),
        edgeInd_zero_of_ne _ (fun h => huL_ne_a h.1.symm) (fun h => hab h.1),
        edgeInd_zero_of_ne _ (fun h => hab h.1) (fun h => huR_ne_b h.2),
        edgeInd_zero_of_ne _ (fun h => hab h.1) (fun h => huR_ne_a h.1.symm),
        edgeInd_self huR_ne_a.symm]; ring
    · intro i _ hne; exact stepSSFlux_sum_pocket_other_zero decomp fSS hne (Or.inl ha_mem)

/-- Exact identification of `dualBoundaryWeight (buildGlobalDualWeights decomp P) a`
with `boundaryEdgeWeight (P.baseBndSpec (role a, role (next a))) D a (next a)`. -/
theorem buildGlobalDualWeights_boundaryWeight {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (a : Fin D.B) :
    dualBoundaryWeight (buildGlobalDualWeights decomp P) a =
      boundaryEdgeWeight (P.baseBndSpec (ownerRoleOf decomp P a,
        ownerRoleOf decomp P (D.boundary.next a))) D a (D.boundary.next a) := by
  have hba : D.boundary.owner a ∈ BoundarySites D := D.boundary.owner_boundary a
  have hbn : D.boundary.owner (D.boundary.next a) ∈ BoundarySites D := D.boundary.owner_boundary _
  apply dualBoundaryWeight_eq_boundaryEdgeWeight
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights_p_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights_p_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, buildEdgeFlux_OO]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, buildEdgeFlux_OO]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, hba, ownerIdxOf_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, hbn, ownerIdxOf_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, hba, ownerIdxOf_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights, hbn, ownerIdxOf_owner]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights]
  · simp [D1DualParams.baseBndSpec, buildGlobalDualWeights]

/-- Exact identification of `dualFaceWeight` on every `SOO` face `boundaryEdgeFace D a`. -/
theorem buildGlobalDualWeights_sooFaceWeight {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) (a : Fin D.B) :
    let s := boundaryEdgeApex D a
    let fk := D1FaceKey.soo (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a))
      (shellLabelOf decomp cert s)
    dualFaceWeight (buildGlobalDualWeights decomp P) (boundaryEdgeFace D a) =
      physicalTriangleWeight (P.baseFaceSpec fk)
        (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (D.boundary.next a))) := by
  intro s fk
  have hclean := boundaryEdgeFace_edges_of_clean D decomp.hClean a
  have hs : s ∈ ShellSites D := hclean.1
  have hne1 : s ≠ D.boundary.owner a := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary a) (h ▸ hs)
  have hne2 : D.boundary.owner a ≠ D.boundary.owner (D.boundary.next a) :=
    D.boundary.neighbor_labels_ne (by have : 7 ≤ D.boundary.count := seven_le_boundary D; omega) a
  have hne3 : s ≠ D.boundary.owner (D.boundary.next a) := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary (D.boundary.next a)) (h ▸ hs)
  have hEdges : directedEdges (positiveTriangle (boundaryEdgeFace D a)) =
      {(s, D.boundary.owner a), (D.boundary.owner a, D.boundary.owner (D.boundary.next a)),
       (D.boundary.owner (D.boundary.next a), s)} := by
    rw [hclean.2]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hrev_lx : (buildGlobalDualWeights decomp P).lx (s, D.boundary.owner a) =
      -((P.lOS (ownerRoleOf decomp P a) (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (D.boundary.owner a, s)
    simpa [Prod.swap, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ a hs] using h1
  have hrev_le : (buildGlobalDualWeights decomp P).le (s, D.boundary.owner a) =
      -((P.mOS (ownerRoleOf decomp P a) (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (D.boundary.owner a, s)
    simpa [Prod.swap, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ a hs] using h1
  apply dualFaceWeight_eq_physicalTriangleWeight_ccw hT.1 _ _ _ hne1 hne2 hne3 hEdges
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_shell decomp P hs]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_owner]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_owner]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OO]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ (D.boundary.next a) hs]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_lx]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OO]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ (D.boundary.next a) hs]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_le]

/-- Exact identification of `dualFaceWeight` on every `ZSS` face `ringFaces j`. -/
theorem buildGlobalDualWeights_zssFaceWeight {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) (j : Fin decomp.ring.k) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    let ek : D1SSEdgeKind :=
      match decomp.stepKind j with
      | .c0 _ => .c0 | .c1 _ _ _ _ _ => .c1 | .c2L _ _ _ _ _ _ _ _ _ => .c2 | .c2R _ _ _ _ _ _ _ _ _ => .c2
    let fk := D1FaceKey.zss ek (min (fanDegree D uL) 2) (min (fanDegree D uR) 2)
    dualFaceWeight (buildGlobalDualWeights decomp P) (decomp.ring.ringFaces j).val =
      physicalTriangleWeight (P.baseFaceSpec fk)
        (scaledCenter D decomp.ring.v0) (scaledCenter D uL) (scaledCenter D uR) := by
  intro uL uR ek fk
  have huL := decomp.ring.ring_mem_shell j
  have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have hne1 : decomp.ring.v0 ≠ uL := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huL (by dsimp only [uL] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hne2 : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hne3 : decomp.ring.v0 ≠ uR := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huR (by dsimp only [uR] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hslL : shellLabelOf decomp cert uL = (.R, min (fanDegree D uL) 2) := by
    unfold shellLabelOf; dsimp only [uL]; rw [shellKindOf_ring decomp j]
  have hslR : shellLabelOf decomp cert uR = (.R, min (fanDegree D uR) 2) := by
    unfold shellLabelOf; dsimp only [uR]; rw [shellKindOf_ring decomp (finRotate decomp.ring.k j)]
  have hrev_lx : (buildGlobalDualWeights decomp P).lx (uR, decomp.ring.v0) =
      -((P.lZR : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (decomp.ring.v0, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_ZR decomp P _ _ _ _ huR]
  have hrev_le : (buildGlobalDualWeights decomp P).le (uR, decomp.ring.v0) =
      -((P.mZR : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (decomp.ring.v0, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_ZR decomp P _ _ _ _ huR]
  have hl0 : (buildGlobalDualWeights decomp P).lx (uL, uR) = (P.lSS ek : ℝ) / (cert.den : ℝ) := by
    dsimp only [buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge]
    dsimp only [ek]; cases decomp.stepKind j <;> rfl
  have hm0 : (buildGlobalDualWeights decomp P).le (uL, uR) = (P.mSS ek : ℝ) / (cert.den : ℝ) := by
    dsimp only [buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge]
    dsimp only [ek]; cases decomp.stepKind j <;> rfl
  apply dualFaceWeight_eq_physicalTriangleWeight_ccw hT.1 _ _ _ hne1 hne2 hne3
    (decomp.ring.ringFace_edges j)
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_v0]
  · rw [buildGlobalDualWeights_p_shell decomp P huL]
    dsimp only [D1DualParams.baseFaceSpec, fk]
    rw [show shellLabelOf decomp cert (decomp.ring.ring j) = (.R, min (fanDegree D uL) 2) from hslL]
    push_cast; rfl
  · rw [buildGlobalDualWeights_p_shell decomp P huR]
    dsimp only [D1DualParams.baseFaceSpec, fk]
    rw [show shellLabelOf decomp cert (decomp.ring.ring (finRotate decomp.ring.k j)) = (.R, min (fanDegree D uR) 2) from hslR]
    push_cast; rfl
  · simp [D1DualParams.baseFaceSpec, fk, hl0]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_lx]
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_ZR decomp P _ _ _ _ huL]; push_cast; rfl
  · simp [D1DualParams.baseFaceSpec, fk, hm0]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_le]
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_ZR decomp P _ _ _ _ huL]; push_cast; rfl

/-- Generic `SSO` face weight identification: for any `SSO` face `f` whose CCW directed
edges are `{(sR, sL), (sL, O_o), (O_o, sR)}` and whose `(sL, sR)` flux equals `(lSS ek, mSS ek)`. -/
theorem buildGlobalDualWeights_ssoFaceWeight {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) (f : D.Face)
    (o : Fin D.B) {sL sR : Fin D.m} (hsL : sL ∈ ShellSites D) (hsR : sR ∈ ShellSites D)
    (hne_s : sL ≠ sR) (ek : D1SSEdgeKind) (eqm : Bool)
    (hEdges : directedEdges (positiveTriangle f) =
      {(sR, sL), (sL, D.boundary.owner o), (D.boundary.owner o, sR)})
    (hlx_ss : (buildGlobalDualWeights decomp P).lx (sL, sR) = (P.lSS ek : ℝ) / (cert.den : ℝ))
    (hle_ss : (buildGlobalDualWeights decomp P).le (sL, sR) = (P.mSS ek : ℝ) / (cert.den : ℝ)) :
    let fk := D1FaceKey.sso (ownerRoleOf decomp P o) ek eqm
      (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR)
    dualFaceWeight (buildGlobalDualWeights decomp P) f =
      physicalTriangleWeight (P.baseFaceSpec fk)
        (scaledCenter D (D.boundary.owner o)) (scaledCenter D sL) (scaledCenter D sR) := by
  intro fk
  have hne1 : D.boundary.owner o ≠ sL := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ hsL)
  have hne3 : D.boundary.owner o ≠ sR := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ hsR)
  have hrev_ss_lx : (buildGlobalDualWeights decomp P).lx (sR, sL) = -((P.lSS ek : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (sL, sR)
    simpa [hlx_ss] using h1
  have hrev_ss_le : (buildGlobalDualWeights decomp P).le (sR, sL) = -((P.mSS ek : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (sL, sR)
    simpa [hle_ss] using h1
  have hrev_os_lx : (buildGlobalDualWeights decomp P).lx (sL, D.boundary.owner o) =
      -((P.lOS (ownerRoleOf decomp P o) (shellLabelOf decomp cert sL) : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (D.boundary.owner o, sL)
    simpa [buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ o hsL] using h1
  have hrev_os_le : (buildGlobalDualWeights decomp P).le (sL, D.boundary.owner o) =
      -((P.mOS (ownerRoleOf decomp P o) (shellLabelOf decomp cert sL) : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (D.boundary.owner o, sL)
    simpa [buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ o hsL] using h1
  apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne1 hne_s hne3 hEdges
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_owner]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_shell decomp P hsL]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights_p_shell decomp P hsR]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_ss_lx]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ o hsR]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_os_lx]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_ss_le]
  · simp [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights, buildEdgeFlux_OS decomp P _ _ _ _ o hsR]
  · simp [D1DualParams.baseFaceSpec, fk, hrev_os_le]

/-- Exact identification of `dualFaceWeight` on a `c1` `SSS` face `outerRingFace j`. -/
theorem buildGlobalDualWeights_sss1FaceWeight {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) {j : Fin decomp.ring.k}
    {t : Fin D.m} {oL oR : Fin D.B} {fL fR : D.Face}
    (hj : decomp.stepKind j = .c1 t oL oR fL fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    let gT := (shellLabelOf decomp cert t).2
    let fk := D1FaceKey.sss1 (min (fanDegree D uL) 2) (min (fanDegree D uR) 2) gT
    dualFaceWeight (buildGlobalDualWeights decomp P) (decomp.ring.outerRingFace j) =
      physicalTriangleWeight (P.baseFaceSpec fk)
        (scaledCenter D uL) (scaledCenter D uR) (scaledCenter D t) := by
  intro uL uR gT fk
  have hv := decomp.step_valid j; rw [hj] at hv
  have huL := decomp.ring.ring_mem_shell j
  have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have ht : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have hne1 : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hne2 : uR ≠ t := fun h => Finset.disjoint_left.mp hdisj
    (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.1)
  have hne3 : uL ≠ t := fun h => Finset.disjoint_left.mp hdisj
    (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.1)
  have hEdges : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
      {(t, uR), (uR, uL), (uL, t)} := by
    rw [decomp.ring.outerRingFace_edges j, hv.2.1]
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hslL : shellLabelOf decomp cert uL = (.R, min (fanDegree D uL) 2) := by
    unfold shellLabelOf; dsimp only [uL]; rw [shellKindOf_ring decomp j]
  have hslR : shellLabelOf decomp cert uR = (.R, min (fanDegree D uR) 2) := by
    unfold shellLabelOf; dsimp only [uR]; rw [shellKindOf_ring decomp (finRotate decomp.ring.k j)]
  have hslT : shellLabelOf decomp cert t = (.T1, gT) := by
    dsimp only [gT]; unfold shellLabelOf; rw [shellKindOf_c1 decomp hj]
  have hrev_c1_lx : (buildGlobalDualWeights decomp P).lx (uR, uL) = -((P.lSS .c1 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  have hrev_c1_le : (buildGlobalDualWeights decomp P).le (uR, uL) = -((P.mSS .c1 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne1 hne2 hne3 hEdges
  · rw [buildGlobalDualWeights_p_shell decomp P huL]
    dsimp only [D1DualParams.baseFaceSpec, fk]; rw [show shellLabelOf decomp cert (decomp.ring.ring j) = _ from hslL]; push_cast; rfl
  · rw [buildGlobalDualWeights_p_shell decomp P huR]
    dsimp only [D1DualParams.baseFaceSpec, fk]; rw [show shellLabelOf decomp cert (decomp.ring.ring (finRotate decomp.ring.k j)) = _ from hslR]; push_cast; rfl
  · rw [buildGlobalDualWeights_p_shell decomp P ht, hslT]; simp [D1DualParams.baseFaceSpec, fk]
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ht huR, (stepSSFlux_sum_c1_edges decomp _ hj).2]; push_cast; rfl
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL ht, (stepSSFlux_sum_c1_edges decomp _ hj).1]; push_cast; rfl
  · simp [D1DualParams.baseFaceSpec, fk, hrev_c1_lx]
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ht huR, (stepSSFlux_sum_c1_edges decomp _ hj).2]; push_cast; rfl
  · dsimp only [D1DualParams.baseFaceSpec, fk, buildGlobalDualWeights]
    rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL ht, (stepSSFlux_sum_c1_edges decomp _ hj).1]; push_cast; rfl
  · simp [D1DualParams.baseFaceSpec, fk, hrev_c1_le]

/-- Exact identification of `dualFaceWeight` on both `SSS` faces of a `c2L` pocket. -/
theorem buildGlobalDualWeights_sss2LFaceWeights {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) {j : Fin decomp.ring.k}
    {a b : Fin D.m} {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2L a b oL oM oR fSSS2 fL fM fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    let gL := min (fanDegree D uL) 2
    let gR := min (fanDegree D uR) 2
    let gA := min (fanDegree D a) 2
    let gB := min (fanDegree D b) 2
    dualFaceWeight (buildGlobalDualWeights decomp P) (decomp.ring.outerRingFace j) =
      physicalTriangleWeight (P.baseFaceSpec (.sss2aL gL gR gB))
        (scaledCenter D uL) (scaledCenter D uR) (scaledCenter D b) ∧
    dualFaceWeight (buildGlobalDualWeights decomp P) fSSS2 =
      physicalTriangleWeight (P.baseFaceSpec (.sss2bL gL gB gA))
        (scaledCenter D uL) (scaledCenter D b) (scaledCenter D a) := by
  intro uL uR gL gR gA gB
  have hv := decomp.step_valid j; rw [hj] at hv
  have huL := decomp.ring.ring_mem_shell j
  have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have ha : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
  have hb : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have hne_u : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hne_uLa : uL ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.1)
  have hne_uLb : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
  have hne_uRb : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
  have hab : a ≠ b := hv.2.2.1
  have hslL : shellLabelOf decomp cert uL = (.R, gL) := by unfold shellLabelOf; dsimp only [uL, gL]; rw [shellKindOf_ring decomp j]
  have hslR : shellLabelOf decomp cert uR = (.R, gR) := by unfold shellLabelOf; dsimp only [uR, gR]; rw [shellKindOf_ring decomp (finRotate decomp.ring.k j)]
  have hslA : shellLabelOf decomp cert a = (.A, gA) := by unfold shellLabelOf; dsimp only [gA]; rw [(shellKindOf_c2L decomp hj).1]
  have hslB : shellLabelOf decomp cert b = (.B, gB) := by unfold shellLabelOf; dsimp only [gB]; rw [(shellKindOf_c2L decomp hj).2]
  have hrev_c2_lx : (buildGlobalDualWeights decomp P).lx (uR, uL) = -((P.lSS .c2 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  have hrev_c2_le : (buildGlobalDualWeights decomp P).le (uR, uL) = -((P.mSS .c2 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  have hrev_RB_lx : (buildGlobalDualWeights decomp P).lx (b, uL) = -((P.lSS .RB : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (uL, b)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.1]
  have hrev_RB_le : (buildGlobalDualWeights decomp P).le (b, uL) = -((P.mSS .RB : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (uL, b)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.1]
  constructor
  · have hE : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
        {(b, uR), (uR, uL), (uL, b)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne_u hne_uRb hne_uLb hE
    · rw [buildGlobalDualWeights_p_shell decomp P huL]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring j) = _ from hslL]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P huR]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring (finRotate decomp.ring.k j)) = _ from hslR]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P hb, hslB]; simp [D1DualParams.baseFaceSpec]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.2]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_c2_lx]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.2]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.2.1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_c2_le]
  · have hE : directedEdges (positiveTriangle fSSS2) = {(a, b), (b, uL), (uL, a)} := by
      rw [hv.2.2.2.2.2.1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne_uLb hab.symm hne_uLa hE
    · rw [buildGlobalDualWeights_p_shell decomp P huL]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring j) = _ from hslL]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P hb, hslB]; simp [D1DualParams.baseFaceSpec]
    · rw [buildGlobalDualWeights_p_shell decomp P ha, hslA]; simp [D1DualParams.baseFaceSpec]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.1]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL ha, (stepSSFlux_sum_c2L_edges decomp _ hj).1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_RB_lx]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha hb, (stepSSFlux_sum_c2L_edges decomp _ hj).2.1]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL ha, (stepSSFlux_sum_c2L_edges decomp _ hj).1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_RB_le]

/-- Exact identification of `dualFaceWeight` on both `SSS` faces of a `c2R` pocket. -/
theorem buildGlobalDualWeights_sss2RFaceWeights {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) {j : Fin decomp.ring.k}
    {a b : Fin D.m} {oL oM oR : Fin D.B} {fSSS2 fL fM fR : D.Face}
    (hj : decomp.stepKind j = .c2R a b oL oM oR fSSS2 fL fM fR) :
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    let gL := min (fanDegree D uL) 2
    let gR := min (fanDegree D uR) 2
    let gA := min (fanDegree D a) 2
    let gB := min (fanDegree D b) 2
    dualFaceWeight (buildGlobalDualWeights decomp P) (decomp.ring.outerRingFace j) =
      physicalTriangleWeight (P.baseFaceSpec (.sss2aR gL gR gB))
        (scaledCenter D uL) (scaledCenter D uR) (scaledCenter D b) ∧
    dualFaceWeight (buildGlobalDualWeights decomp P) fSSS2 =
      physicalTriangleWeight (P.baseFaceSpec (.sss2bR gR gA gB))
        (scaledCenter D uR) (scaledCenter D a) (scaledCenter D b) := by
  intro uL uR gL gR gA gB
  have hv := decomp.step_valid j; rw [hj] at hv
  have huL := decomp.ring.ring_mem_shell j
  have huR := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have ha : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
  have hb : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have hne_u : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hne_uRa : uR ≠ a := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.1)
  have hne_uLb : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell j) (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
  have hne_uRb : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj (decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)) (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
  have hab : a ≠ b := hv.2.2.1
  have hslL : shellLabelOf decomp cert uL = (.R, gL) := by unfold shellLabelOf; dsimp only [uL, gL]; rw [shellKindOf_ring decomp j]
  have hslR : shellLabelOf decomp cert uR = (.R, gR) := by unfold shellLabelOf; dsimp only [uR, gR]; rw [shellKindOf_ring decomp (finRotate decomp.ring.k j)]
  have hslA : shellLabelOf decomp cert a = (.A, gA) := by unfold shellLabelOf; dsimp only [gA]; rw [(shellKindOf_c2R decomp hj).1]
  have hslB : shellLabelOf decomp cert b = (.B, gB) := by unfold shellLabelOf; dsimp only [gB]; rw [(shellKindOf_c2R decomp hj).2]
  have hrev_c2_lx : (buildGlobalDualWeights decomp P).lx (uR, uL) = -((P.lSS .c2 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  have hrev_c2_le : (buildGlobalDualWeights decomp P).le (uR, uL) = -((P.mSS .c2 : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (uL, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL huR, stepSSFlux_sum_ringEdge, hj]
  have hrev_RB_lx : (buildGlobalDualWeights decomp P).lx (uR, b) = -((P.lSS .RB : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).lx_antisymm (b, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.1]
  have hrev_RB_le : (buildGlobalDualWeights decomp P).le (uR, b) = -((P.mSS .RB : ℝ) / (cert.den : ℝ)) := by
    have h1 := (buildGlobalDualWeights decomp P).le_antisymm (b, uR)
    dsimp only [Prod.swap, buildGlobalDualWeights] at h1 ⊢
    rw [h1, buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.1]
  constructor
  · have hE : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
        {(b, uR), (uR, uL), (uL, b)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne_u hne_uRb hne_uLb hE
    · rw [buildGlobalDualWeights_p_shell decomp P huL]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring j) = _ from hslL]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P huR]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring (finRotate decomp.ring.k j)) = _ from hslR]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P hb, hslB]; simp [D1DualParams.baseFaceSpec]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.1]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2R_edges decomp _ hj).1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_c2_lx]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.1]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL hb, (stepSSFlux_sum_c2R_edges decomp _ hj).1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_c2_le]
  · have hE : directedEdges (positiveTriangle fSSS2) = {(b, a), (a, uR), (uR, b)} := by
      rw [hv.2.2.2.2.2.1]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    apply dualFaceWeight_eq_physicalTriangleWeight_cw hT.1 _ _ _ hne_uRa hab hne_uRb hE
    · rw [buildGlobalDualWeights_p_shell decomp P huR]
      dsimp only [D1DualParams.baseFaceSpec]; rw [show shellLabelOf decomp cert (decomp.ring.ring (finRotate decomp.ring.k j)) = _ from hslR]; push_cast; rfl
    · rw [buildGlobalDualWeights_p_shell decomp P ha, hslA]; simp [D1DualParams.baseFaceSpec]
    · rw [buildGlobalDualWeights_p_shell decomp P hb, hslB]; simp [D1DualParams.baseFaceSpec]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb ha, (stepSSFlux_sum_c2R_edges decomp _ hj).2.1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_RB_lx]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.2]; push_cast; rfl
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb ha, (stepSSFlux_sum_c2R_edges decomp _ hj).2.1]; push_cast; rfl
    · simp [D1DualParams.baseFaceSpec, hrev_RB_le]
    · dsimp only [D1DualParams.baseFaceSpec, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha huR, (stepSSFlux_sum_c2R_edges decomp _ hj).2.2.2]; push_cast; rfl

/-! ## Section 5: Unified Ring Transition Specification, `OracleCertified` & Conservation -/

/-- Exact equivalence between a serialized transition `tr` and a canonical transition
`spec`, invariant under duplicate merging and term permutation. -/
def MatchesTransition (cert : D1RingLeafCert) (tr spec : D1Transition) : Prop :=
  (∀ faceVal : Nat → ℝ,
    (tr.faceTerms.toList.map fun p => (p.2 : ℝ) * faceVal p.1).sum =
    (spec.faceTerms.toList.map fun p => (p.2 : ℝ) * faceVal p.1).sum) ∧
  (∀ bndVal : Nat → ℝ,
    (tr.bndTerms.toList.map fun p => (p.2 : ℝ) * bndVal p.1).sum =
    (spec.bndTerms.toList.map fun p => (p.2 : ℝ) * bndVal p.1).sum) ∧
  evalScaledFracs cert.den tr.dualTerms.toList = evalScaledFracs cert.den spec.dualTerms.toList ∧
  evalScaledFracs cert.denPi tr.piTerms.toList = evalScaledFracs cert.denPi spec.piTerms.toList ∧
  evalScaledPiFracs cert.den tr.piAngleTerms.toList = evalScaledPiFracs cert.den spec.piAngleTerms.toList ∧
  tr.nEq = spec.nEq

theorem MatchesTransition.refl (cert : D1RingLeafCert) (tr : D1Transition) :
    MatchesTransition cert tr tr :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Discrete boundary-fan end-role selection for one shell site's absorbed fan edges. -/
inductive D1FanChoice where
  | zero
  | one
  | twoSplit (m1 m2 : D1OwnerRole)
  deriving DecidableEq, Repr

/-- Symbolic transition specification in the single-deep cyclic ring automaton. -/
inductive D1SpecStep where
  | midFan (sl : D1ShellLabel) (m1 m2 : D1OwnerRole)
  | midT3First (m1 m2 : D1OwnerRole)
  | midT3Rest (m1 m2 : D1OwnerRole)
  | mainC0 (oIn ox : D1OwnerRole) (gL gR : Nat) (fanL : D1FanChoice) (eqm : Bool)
  | mainC1 (oIn ox rn : D1OwnerRole) (gL gR gT : Nat) (fanL fanT : D1FanChoice)
  | mainC2L (oIn ox om rn : D1OwnerRole) (gL gR gA gB : Nat) (fanL fanA fanB : D1FanChoice)
  | mainC2R (oIn ox om rn : D1OwnerRole) (gL gR gA gB : Nat) (fanL fanB fanA : D1FanChoice)
  deriving DecidableEq, Repr

/-- `SOO` face keys absorbed by a fan choice `(oL, oR, sl)`. -/
def fanChoiceFaceKeys (oL oR : D1OwnerRole) (sl : D1ShellLabel) : D1FanChoice → List D1FaceKey
  | .zero => []
  | .one => [.soo oL oR sl]
  | .twoSplit m1 m2 => [.soo oL m1 sl, .soo m2 oR sl]

/-- Boundary keys absorbed by a fan choice `(oL, oR)`. -/
def fanChoiceBndKeys (oL oR : D1OwnerRole) : D1FanChoice → List D1BndKey
  | .zero => []
  | .one => [(oL, oR)]
  | .twoSplit m1 m2 => [(oL, m1), (m2, oR)]

/-- Number of boundary edges absorbed into the main transition by a fan choice (`0`, `1`, or `2`). -/
def fanChoiceEdgeCount : D1FanChoice → Int
  | .zero => 0
  | .one => 1
  | .twoSplit _ _ => 2

/-- Fan-potential terms `(coeff, num)` over `cert.denPi` emitted for a fan choice. -/
def fanChoicePiTerms {cert : D1RingLeafCert} (P : D1DualParams cert)
    (sl : D1ShellLabel) : D1FanChoice → List (Int × Int)
  | .zero => []
  | .one => []
  | .twoSplit m1 m2 =>
      if sl.1 = .T1 ∧ cert.gTMode = .tge3 ∧ sl.2 = 3 then
        [(1, P.piTi m1), (-1, P.piTo m2)]
      else if sl.1 = .T1 ∧ cert.gTMode ≠ .all then
        []
      else
        [(1, P.piS m1 sl.1), (-1, P.piS m2 sl.1)]

/-- All symbolic face keys appearing in `st: D1SpecStep`. -/
def D1SpecStep.faceKeys : D1SpecStep → List D1FaceKey
  | .midFan sl m1 m2 => [.soo m1 m2 sl]
  | .midT3First m1 m2 => [.soo m1 m2 (.T1, 3)]
  | .midT3Rest m1 m2 => [.soo m1 m2 (.T1, 3)]
  | .mainC0 oIn ox gL gR fanL eqm =>
      [.zss .c0 gL gR, .sso ox .c0 eqm (.R, gL) (.R, gR)] ++
        fanChoiceFaceKeys oIn ox (.R, gL) fanL
  | .mainC1 oIn ox rn gL gR gT fanL fanT =>
      [.zss .c1 gL gR, .sss1 gL gR gT,
       .sso ox .e1 false (.R, gL) (.T1, gT),
       .sso rn .e1 false (.T1, gT) (.R, gR)] ++
        fanChoiceFaceKeys oIn ox (.R, gL) fanL ++
        fanChoiceFaceKeys ox rn (.T1, gT) fanT
  | .mainC2L oIn ox om rn gL gR gA gB fanL fanA fanB =>
      [.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
       .sso ox .RA false (.R, gL) (.A, gA),
       .sso om .AB false (.A, gA) (.B, gB),
       .sso rn .RBo false (.B, gB) (.R, gR)] ++
        fanChoiceFaceKeys oIn ox (.R, gL) fanL ++
        fanChoiceFaceKeys ox om (.A, gA) fanA ++
        fanChoiceFaceKeys om rn (.B, gB) fanB
  | .mainC2R oIn ox om rn gL gR gA gB fanL fanB fanA =>
      [.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
       .sso ox .RBo false (.R, gL) (.B, gB),
       .sso om .AB false (.B, gB) (.A, gA),
       .sso rn .RA false (.A, gA) (.R, gR)] ++
        fanChoiceFaceKeys oIn ox (.R, gL) fanL ++
        fanChoiceFaceKeys ox om (.B, gB) fanB ++
        fanChoiceFaceKeys om rn (.A, gA) fanA

/-- All symbolic boundary keys appearing in `st: D1SpecStep`. -/
def D1SpecStep.bndKeys : D1SpecStep → List D1BndKey
  | .midFan _ m1 m2 => [(m1, m2)]
  | .midT3First m1 m2 => [(m1, m2)]
  | .midT3Rest m1 m2 => [(m1, m2)]
  | .mainC0 oIn ox _ _ fanL _ => fanChoiceBndKeys oIn ox fanL
  | .mainC1 oIn ox rn _ _ _ fanL fanT =>
      fanChoiceBndKeys oIn ox fanL ++ fanChoiceBndKeys ox rn fanT
  | .mainC2L oIn ox om rn _ _ _ _ fanL fanA fanB =>
      fanChoiceBndKeys oIn ox fanL ++ fanChoiceBndKeys ox om fanA ++ fanChoiceBndKeys om rn fanB
  | .mainC2R oIn ox om rn _ _ _ _ fanL fanB fanA =>
      fanChoiceBndKeys oIn ox fanL ++ fanChoiceBndKeys ox om fanB ++ fanChoiceBndKeys om rn fanA

/-- Canonical `D1Transition` produced from `st: D1SpecStep`, `cert`, and `P`. -/
def D1SpecStep.toTransition (cert : D1RingLeafCert) (P : D1DualParams cert)
    (st : D1SpecStep) : D1Transition :=
  let fTerms : Array (Nat × Nat) := (st.faceKeys.map fun fk => (P.faceIdx fk, 1)).toArray
  let bTerms : Array (Nat × Nat) := (st.bndKeys.map fun bk => (P.bndIdx bk, 1)).toArray
  match st with
  | .midFan sl m1 m2 =>
      ⟨fTerms, bTerms, #[],
       #[(-1, cert.muB), (-1, P.piS m1 sl.1), (1, P.piS m2 sl.1)], #[], 0⟩
  | .midT3First m1 m2 =>
      ⟨fTerms, bTerms, #[],
       #[(-1, cert.muB), (-1, P.piTi m1), (1, P.piTo m2)], #[], 0⟩
  | .midT3Rest m1 m2 =>
      ⟨fTerms, bTerms, #[],
       #[(-1, cert.muB), (-1, P.piTo m1), (1, P.piTo m2)], #[], 0⟩
  | .mainC0 oIn ox gL gR fanL eqm =>
      let dList : List (Int × Int) :=
        (if cert.hasZeroFan && gL == 0 then [(1, cert.mu0)] else []) ++
        (if cert.r0Mode != .all && gL == 0 then [(1, cert.muR0)] else [])
      let piList : List (Int × Int) :=
        [(-1, cert.hCyc), (-fanChoiceEdgeCount fanL, cert.muB),
         (-1, P.piState oIn gL), (1, P.piState ox gR)] ++
        fanChoicePiTerms P (.R, gL) fanL
      ⟨fTerms, bTerms, dList.toArray, piList.toArray,
       #[(-2, P.pS (.R, gL))], if eqm then 1 else 0⟩
  | .mainC1 oIn _ox rn gL gR gT fanL fanT =>
      let dList : List (Int × Int) :=
        [(-1, cert.mu1)] ++
        (if cert.hasZeroFan && gL == 0 then [(1, cert.mu0)] else []) ++
        (if cert.r0Mode != .all && gL == 0 then [(1, cert.muR0)] else []) ++
        (if cert.gTMode == .tge3 && gT == 3 then [(1, cert.muT3)] else [])
      let piList : List (Int × Int) :=
        [(-1, cert.hCyc), (-(fanChoiceEdgeCount fanL + fanChoiceEdgeCount fanT), cert.muB),
         (-1, P.piState oIn gL), (1, P.piState rn gR)] ++
        fanChoicePiTerms P (.R, gL) fanL ++ fanChoicePiTerms P (.T1, gT) fanT
      ⟨fTerms, bTerms, dList.toArray, piList.toArray,
       #[(-2, P.pS (.R, gL)), (-2, P.pS (.T1, gT))], 0⟩
  | .mainC2L oIn _ox _om rn gL gR gA gB fanL fanA fanB =>
      let dList : List (Int × Int) :=
        [(-1, cert.mu2)] ++
        (if cert.hasZeroFan && gL == 0 then [(1, cert.mu0)] else []) ++
        (if cert.hasZeroFan && gB == 0 then [(1, cert.mu0)] else [])
      let piList : List (Int × Int) :=
        [(-1, cert.hCyc),
         (-(fanChoiceEdgeCount fanL + fanChoiceEdgeCount fanA + fanChoiceEdgeCount fanB), cert.muB),
         (-1, P.piState oIn gL), (1, P.piState rn gR)] ++
        fanChoicePiTerms P (.R, gL) fanL ++ fanChoicePiTerms P (.A, gA) fanA ++
        fanChoicePiTerms P (.B, gB) fanB
      ⟨fTerms, bTerms, dList.toArray, piList.toArray,
       #[(-2, P.pS (.R, gL)), (-2, P.pS (.A, gA)), (-2, P.pS (.B, gB))], 0⟩
  | .mainC2R oIn _ox _om rn gL gR gA gB fanL fanB fanA =>
      let dList : List (Int × Int) :=
        [(-1, cert.mu2)] ++
        (if cert.hasZeroFan && gL == 0 then [(1, cert.mu0)] else []) ++
        (if cert.hasZeroFan && gB == 0 then [(1, cert.mu0)] else [])
      let piList : List (Int × Int) :=
        [(-1, cert.hCyc),
         (-(fanChoiceEdgeCount fanL + fanChoiceEdgeCount fanB + fanChoiceEdgeCount fanA), cert.muB),
         (-1, P.piState oIn gL), (1, P.piState rn gR)] ++
        fanChoicePiTerms P (.R, gL) fanL ++ fanChoicePiTerms P (.B, gB) fanB ++
        fanChoicePiTerms P (.A, gA) fanA
      ⟨fTerms, bTerms, dList.toArray, piList.toArray,
       #[(-2, P.pS (.R, gL)), (-2, P.pS (.A, gA)), (-2, P.pS (.B, gB))], 0⟩

/-- Interior fan base role for shell kind `sk`. -/
def interiorBaseRole : D1ShellKind → D1BaseOwnerRole
  | .R => .r1R | .T1 => .r1T1 | .A => .r1A | .B => .r1B

/-- Valid bin index for owner role `o` against `P.roleCuts`. -/
def ValidRoleBin {cert : D1RingLeafCert} (P : D1DualParams cert) (o : D1OwnerRole) : Prop :=
  o.2 ≤ (P.roleCuts o.1).length

/-- Legality of a fan choice `fc` for a shell site with label `sl = (sk, g)` and endpoints `(oL, oR)`. -/
def LegalFanChoice {cert : D1RingLeafCert} (P : D1DualParams cert)
    (sl : D1ShellLabel) (oL oR : D1OwnerRole) : D1FanChoice → Prop
  | .zero => sl.2 = 0 ∧ oL = oR
  | .one => sl.2 = 1
  | .twoSplit m1 m2 =>
      (sl.2 = 2 ∨ (sl.1 = .T1 ∧ cert.gTMode = .tge3 ∧ sl.2 = 3)) ∧
      m1.1 = interiorBaseRole sl.1 ∧ m2.1 = interiorBaseRole sl.1 ∧
      ValidRoleBin P m1 ∧ ValidRoleBin P m2 ∧
      (sl.1 = .T1 ∧ cert.gTMode ≠ .all ∧ sl.2 = 2 → m1 = m2)

/-- Legality predicate matching the exact transition generator of `cert` (`B, k, h, hasZeroFan,
gTMode, c2Mode, r0Mode, c2Side`): restricts to only the roles, fan labels, and step types
present in `cert`. -/
def D1SpecStep.Legal (cert : D1RingLeafCert) (P : D1DualParams cert) : D1SpecStep → Prop
  | .midFan sl m1 m2 =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c1 := 2 * cert.h - so
      let c2 := so - cert.h
      sl.2 = 2 ∧ ¬ (sl.1 = .T1 ∧ cert.gTMode ≠ .all) ∧
      (sl.1 = .R ∨ (sl.1 = .T1 ∧ 0 < c1) ∨ ((sl.1 = .A ∨ sl.1 = .B) ∧ 0 < c2)) ∧
      m1.1 = interiorBaseRole sl.1 ∧ m2.1 = interiorBaseRole sl.1 ∧
      ValidRoleBin P m1 ∧ ValidRoleBin P m2
  | .midT3First m1 m2 =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c1 := 2 * cert.h - so
      cert.gTMode = .tge3 ∧ 0 < c1 ∧
      m1.1 = .r1T1 ∧ m2.1 = .r1T1 ∧ ValidRoleBin P m1 ∧ ValidRoleBin P m2
  | .midT3Rest m1 m2 =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c1 := 2 * cert.h - so
      cert.gTMode = .tge3 ∧ 0 < c1 ∧
      m1.1 = .r1T1 ∧ m2.1 = .r1T1 ∧ ValidRoleBin P m1 ∧ ValidRoleBin P m2
  | .mainC0 oIn ox gL gR fanL eqm =>
      let hM := cert.k - cert.h
      0 < hM ∧
      ValidRoleBin P oIn ∧ ValidRoleBin P ox ∧
      (gL = 1 ∨ gL = 2 ∨ (gL = 0 ∧ cert.hasZeroFan = true)) ∧
      (gR = 1 ∨ gR = 2 ∨ (gR = 0 ∧ cert.hasZeroFan = true)) ∧
      (gL = 0 → oIn.1 = .r3R) ∧
      (oIn.1 = .r2c0 ∨ oIn.1 = .r2 ∨ (oIn.1 = .r3R ∧ cert.hasZeroFan = true) ∨
        (oIn.1 = .r3B ∧ cert.hasZeroFan = true)) ∧
      eqm = decide (1 ≤ gL ∧ 1 ≤ gR) ∧
      ¬ (cert.r0Mode = .eq2 ∧ gL = 0 ∧ gR = 0) ∧
      (if gL = 0 then ox = oIn
       else if eqm then ox.1 = .r2c0 else ox.1 = .r3R) ∧
      LegalFanChoice P (.R, gL) oIn ox fanL
  | .mainC1 oIn ox rn gL gR gT fanL fanT =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c1 := 2 * cert.h - so
      0 < c1 ∧
      ValidRoleBin P oIn ∧ ValidRoleBin P ox ∧ ValidRoleBin P rn ∧
      (gL = 1 ∨ gL = 2 ∨ (gL = 0 ∧ cert.hasZeroFan = true)) ∧
      (gR = 1 ∨ gR = 2 ∨ (gR = 0 ∧ cert.hasZeroFan = true)) ∧
      (gT = 1 ∨ gT = 2 ∨ (gT = 3 ∧ cert.gTMode = .tge3)) ∧
      (gL = 0 → oIn.1 = .r3R) ∧
      (oIn.1 = .r2c0 ∨ oIn.1 = .r2 ∨ (oIn.1 = .r3R ∧ cert.hasZeroFan = true) ∨
        (oIn.1 = .r3B ∧ cert.hasZeroFan = true)) ∧
      ¬ (cert.r0Mode = .eq2 ∧ gL = 0 ∧ gR = 0) ∧
      (if gL = 0 then ox = oIn else ox.1 = .r2) ∧
      (if 1 ≤ gR then rn.1 = .r2 else rn.1 = .r3R) ∧
      LegalFanChoice P (.R, gL) oIn ox fanL ∧
      LegalFanChoice P (.T1, gT) ox rn fanT
  | .mainC2L oIn ox om rn gL gR gA gB fanL fanA fanB =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c2 := so - cert.h
      0 < c2 ∧ cert.c2Side ≠ .side2R ∧
      ValidRoleBin P oIn ∧ ValidRoleBin P ox ∧ ValidRoleBin P om ∧ ValidRoleBin P rn ∧
      (gL = 1 ∨ gL = 2 ∨ (gL = 0 ∧ cert.hasZeroFan = true)) ∧
      (gR = 1 ∨ gR = 2 ∨ (gR = 0 ∧ cert.hasZeroFan = true)) ∧
      (gA = 1 ∨ gA = 2) ∧
      (gB = 1 ∨ gB = 2 ∨ (gB = 0 ∧ cert.hasZeroFan = true)) ∧
      (match cert.c2Mode with
       | .all => True
       | .m00 => gL = 0 ∧ gR = 0
       | .m0p => gL = 0 ∧ 1 ≤ gR
       | .mp0 => 1 ≤ gL ∧ gR = 0
       | .mpp => 1 ≤ gL ∧ 1 ≤ gR) ∧
      (gL = 0 → oIn.1 = .r3R) ∧
      (oIn.1 = .r2c0 ∨ oIn.1 = .r2 ∨ (oIn.1 = .r3R ∧ cert.hasZeroFan = true) ∨
        (oIn.1 = .r3B ∧ cert.hasZeroFan = true)) ∧
      (if gL = 0 then ox = oIn else ox.1 = .r2) ∧
      (if 1 ≤ gB then om.1 = .r2AB else if 1 ≤ gR then om.1 = .r3B else om.1 = .r3R) ∧
      (if gB = 0 then rn = om else if 1 ≤ gR then rn.1 = .r2 else rn.1 = .r3R) ∧
      LegalFanChoice P (.R, gL) oIn ox fanL ∧
      LegalFanChoice P (.A, gA) ox om fanA ∧
      LegalFanChoice P (.B, gB) om rn fanB
  | .mainC2R oIn ox om rn gL gR gA gB fanL fanB fanA =>
      let so := cert.nTarget - 1 - cert.B - cert.k
      let c2 := so - cert.h
      0 < c2 ∧ cert.c2Side ≠ .side2L ∧
      ValidRoleBin P oIn ∧ ValidRoleBin P ox ∧ ValidRoleBin P om ∧ ValidRoleBin P rn ∧
      (gL = 1 ∨ gL = 2 ∨ (gL = 0 ∧ cert.hasZeroFan = true)) ∧
      (gR = 1 ∨ gR = 2 ∨ (gR = 0 ∧ cert.hasZeroFan = true)) ∧
      (gA = 1 ∨ gA = 2) ∧
      (gB = 1 ∨ gB = 2 ∨ (gB = 0 ∧ cert.hasZeroFan = true)) ∧
      (match cert.c2Mode with
       | .all => True
       | .m00 => gL = 0 ∧ gR = 0
       | .m0p => gL = 0 ∧ 1 ≤ gR
       | .mp0 => 1 ≤ gL ∧ gR = 0
       | .mpp => 1 ≤ gL ∧ 1 ≤ gR) ∧
      (gL = 0 → oIn.1 = .r3R) ∧
      (oIn.1 = .r2c0 ∨ oIn.1 = .r2 ∨ (oIn.1 = .r3R ∧ cert.hasZeroFan = true) ∨
        (oIn.1 = .r3B ∧ cert.hasZeroFan = true)) ∧
      (if gL = 0 then ox = oIn else if 1 ≤ gB then ox.1 = .r2 else ox.1 = .r3B) ∧
      (if gB = 0 then om = ox else om.1 = .r2AB) ∧
      (if 1 ≤ gR then rn.1 = .r2 else rn.1 = .r3R) ∧
      LegalFanChoice P (.R, gL) oIn ox fanL ∧
      LegalFanChoice P (.B, gB) ox om fanB ∧
      LegalFanChoice P (.A, gA) om rn fanA

/-- **Complete Oracle-Certification Witness for a Single-Deep Leaf Certificate**:
binds `cert: D1RingLeafCert` (purely independent of any cover `D`) to:
1. its dual parameter table `params: D1DualParams cert`,
2. certified shifted `FaceAndRadialOracle` bounds (`ShiftedFaceOracleCert`) for every
   face key appearing in every legal transition of `cert`,
3. certified shifted `BoundaryOracle` bounds (`ShiftedBndOracleCert`) for every
   boundary key appearing in every legal transition of `cert`,
4. transition-table completeness verifying that every legal transition matches an
   entry in `cert.transitions.toList`. -/
structure OracleCertified (cert : D1RingLeafCert) where
  den_pos : 0 < cert.den
  denPi_pos : 0 < cert.denPi
  muM_nonneg : 0 ≤ cert.muM
  mu0_nonneg : cert.hasZeroFan = true → 0 ≤ cert.mu0
  muT3_nonneg : cert.gTMode = .tge3 → 0 ≤ cert.muT3
  muR0_nonneg : cert.r0Mode = .ge3 → 0 ≤ cert.muR0
  params : D1DualParams cert
  faceCert : ∀ st : D1SpecStep, st.Legal cert params → ∀ fk ∈ st.faceKeys,
    ShiftedFaceOracleCert (params.baseFaceSpec fk) (faceIsEqm fk)
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (faceEdgeLowerCut params.roleCuts fk 0)
      (faceEdgeLowerCut params.roleCuts fk 1)
      (faceEdgeLowerCut params.roleCuts fk 2)
      (faceE0CapSq params.roleCuts fk)
      (cert.faceBounds.getD (params.faceIdx fk) 0)
  bndCert : ∀ st : D1SpecStep, st.Legal cert params → ∀ bk ∈ st.bndKeys,
    ShiftedBndOracleCert (params.baseBndSpec bk) (decide (bk.2.1 = .r2c0))
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (cutToRat (roleLoCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleHiCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleLoCut (params.roleCuts bk.2.1) bk.2.2))
      (cutToRat (roleHiCut (params.roleCuts bk.2.1) bk.2.2))
      (cert.bndBounds.getD (params.bndIdx bk) 0)
  transComplete : ∀ st : D1SpecStep, st.Legal cert params →
    ∃ tr ∈ cert.transitions.toList, MatchesTransition cert tr (st.toTransition cert params)

/-! ### Row-Matching Predicate (`MatchesD1Row`) & Step-Count Conservation -/

/-- Step classification indicators on `D1StepKind`. -/
def D1StepKind.isC0 {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Bool
  | .c0 _ => true | _ => false

def D1StepKind.isC1 {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Bool
  | .c1 _ _ _ _ _ => true | _ => false

def D1StepKind.isC2 {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Bool
  | .c2L _ _ _ _ _ _ _ _ _ => true | .c2R _ _ _ _ _ _ _ _ _ => true | _ => false

def D1StepKind.isC2L {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Bool
  | .c2L _ _ _ _ _ _ _ _ _ => true | _ => false

def D1StepKind.isC2R {D : RadialStrictVoronoiCover 30 radius} : D1StepKind D → Bool
  | .c2R _ _ _ _ _ _ _ _ _ => true | _ => false

/-- Number of `c1` single-pocket steps in `decomp`. -/
def c1StepCount {D : RadialStrictVoronoiCover 30 radius} (decomp : D1PocketDecomposition D) : Nat :=
  (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC1 = true).card

/-- Number of `c2` double-pocket steps (`c2L` or `c2R`) in `decomp`. -/
def c2StepCount {D : RadialStrictVoronoiCover 30 radius} (decomp : D1PocketDecomposition D) : Nat :=
  (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true).card

/-- Number of `c0` direct-boundary steps in `decomp`. -/
def c0StepCount {D : RadialStrictVoronoiCover 30 radius} (decomp : D1PocketDecomposition D) : Nat :=
  (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC0 = true).card

/-- Number of zero-fan inner-ring `R` sites in `decomp`. -/
def ringZeroFanCount {D : RadialStrictVoronoiCover 30 radius} (decomp : D1PocketDecomposition D) : Nat :=
  (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0).card

/-- Exact conservation of step counts and pure-shell sites on `decomp`:
`c0 + c1 + c2 = k` and `c1 + 2 c2 = |pureShellSites D| = 29 - D.B - k`. -/
theorem stepCount_conservation {D : RadialStrictVoronoiCover 30 radius}
    (hR : RegimeD1Clean D) (decomp : D1PocketDecomposition D) :
    c0StepCount decomp + c1StepCount decomp + c2StepCount decomp = decomp.ring.k ∧
    c1StepCount decomp + 2 * c2StepCount decomp = 29 - D.B - decomp.ring.k ∧
    decomp.ring.k + D.B + 1 ≤ 30 := by
  have hpure := (pureShellSites_card_eq D hR decomp.ring.v0_mem_deep).2
  have hdeg_eq : siteDegree D decomp.ring.v0 = decomp.ring.k := decomp.ring.hk_eq.symm
  have hle30 : decomp.ring.k + D.B + 1 ≤ 30 := by
    have hsd := site_decomposition D
    have hm := hR.1
    have hd1 := hR.2.1
    have h2 : decomp.ring.k ≤ shellCount D := decomp.ring.hk_le
    omega
  have hsum_k : c0StepCount decomp + c1StepCount decomp + c2StepCount decomp = decomp.ring.k := by
    have h1 : ∀ j : Fin decomp.ring.k,
        (if (decomp.stepKind j).isC0 then 1 else 0) +
        (if (decomp.stepKind j).isC1 then 1 else 0) +
        (if (decomp.stepKind j).isC2 then 1 else 0) = 1 := fun j => by
      cases decomp.stepKind j <;> rfl
    have htot := Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin decomp.ring.k))) => h1 j
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_id] at htot
    simpa [c0StepCount, c1StepCount, c2StepCount] using htot
  have hsum_pure : c1StepCount decomp + 2 * c2StepCount decomp = (pureShellSites D).card := by
    rw [← decomp.pocket_cover, Finset.card_biUnion (fun j₁ _ j₂ _ hne => decomp.pocket_disj j₁ j₂ hne)]
    have hcard (j : Fin decomp.ring.k) :
        ((decomp.stepKind j).pocketSites).card =
        (if (decomp.stepKind j).isC1 then 1 else 0) +
        2 * (if (decomp.stepKind j).isC2 then 1 else 0) := by
      have hv := decomp.step_valid j
      cases h : decomp.stepKind j with
      | c0 _ => simp [D1StepKind.pocketSites, D1StepKind.isC1, D1StepKind.isC2]
      | c1 t _ _ _ _ => simp [D1StepKind.pocketSites, D1StepKind.isC1, D1StepKind.isC2]
      | c2L a b _ _ _ _ _ _ _ =>
        rw [h] at hv
        simp [D1StepKind.pocketSites, D1StepKind.isC1, D1StepKind.isC2, Finset.card_pair hv.2.2.1]
      | c2R a b _ _ _ _ _ _ _ =>
        rw [h] at hv
        simp [D1StepKind.pocketSites, D1StepKind.isC1, D1StepKind.isC2, Finset.card_pair hv.2.2.1]
    rw [Finset.sum_congr rfl fun j _ => hcard j, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [c1StepCount, c2StepCount, Finset.sum_boole]
  rw [hdeg_eq] at hpure
  exact ⟨hsum_k, hsum_pure.trans hpure, hle30⟩

/-- Exact structural matching predicate between `decomp: D1PocketDecomposition D` and a
leaf certificate `cert: D1RingLeafCert`. -/
structure MatchesD1Row {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert) : Prop where
  nTarget_eq : cert.nTarget = 30
  B_eq : cert.B = D.B
  k_eq : cert.k = decomp.ring.k
  h_eq : cert.h = c1StepCount decomp + c2StepCount decomp
  zeroFan_iff : cert.hasZeroFan = true ↔ 1 ≤ zeroFanCount D
  gT_match :
    match cert.gTMode with
    | .all => True
    | .tle2 => ∀ j : Fin decomp.ring.k, ∀ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR → fanDegree D t ≤ 2
    | .tge3 => ∃ j : Fin decomp.ring.k, ∃ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR ∧ 3 ≤ fanDegree D t
  c2Mode_match :
    match cert.c2Mode with
    | .all => True
    | .m00 => c2StepCount decomp = 1 ∧
        ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
          fanDegree D (decomp.ring.ring j) = 0 ∧
          fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) = 0
    | .m0p => c2StepCount decomp = 1 ∧
        ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
          fanDegree D (decomp.ring.ring j) = 0 ∧
          1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))
    | .mp0 => c2StepCount decomp = 1 ∧
        ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
          1 ≤ fanDegree D (decomp.ring.ring j) ∧
          fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) = 0
    | .mpp => c2StepCount decomp = 1 ∧
        ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
          1 ≤ fanDegree D (decomp.ring.ring j) ∧
          1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))
  r0Mode_match :
    match cert.r0Mode with
    | .all => True
    | .eq2 => cert.c2Mode = .m00 ∧ ringZeroFanCount decomp = 2
    | .ge3 => cert.c2Mode = .m00 ∧ 3 ≤ ringZeroFanCount decomp
  c2Side_match :
    match cert.c2Side with
    | .all => True
    | .side2L => ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2R = false
    | .side2R => ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2L = false

/-! ### Step-Position Location & Complete Role-Legality Proofs on `decomp` -/

/-- General contiguous location of `stepShellList decomp j` and `ring (finRotate k j)`
inside `shellOrder decomp`. -/
theorem shellOrder_locate_step {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (j : Fin decomp.ring.k) :
    let L := shellOrder decomp
    let sl := stepShellList decomp j
    have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
    ∃ (i₀ : ℕ) (hle : i₀ + sl.length ≤ L.length),
      (∀ t (ht : t < sl.length), L[i₀ + t]'(by omega) = sl[t]) ∧
      L[(i₀ + sl.length) % L.length]'(Nat.mod_lt _ hpos) =
        decomp.ring.ring (finRotate decomp.ring.k j) := by
  intro L sl hpos
  have hrec : ∀ (js : List (Fin decomp.ring.k)),
      (∀ a (ha : a + 1 < js.length), js[a + 1] = finRotate decomp.ring.k js[a]) →
      ∀ j₀ ∈ js,
        let M := js.flatMap (stepShellList decomp)
        let s0 := stepShellList decomp j₀
        ∃ (i₀ : ℕ) (hle : i₀ + s0.length ≤ M.length),
          (∀ t (ht : t < s0.length), M[i₀ + t]'(by omega) = s0[t]) ∧
          ((∃ hlt : i₀ + s0.length < M.length,
              M[i₀ + s0.length]'hlt = decomp.ring.ring (finRotate decomp.ring.k j₀)) ∨
           (i₀ + s0.length = M.length ∧ ∃ hjs : js ≠ [], j₀ = js.getLast hjs)) := by
    intro js
    induction js with
    | nil => intro _ _ h; simp at h
    | cons a rest ih =>
      intro hrot j₀ hj₀
      have hrot_r : ∀ m (hm : m + 1 < rest.length), rest[m + 1] = finRotate decomp.ring.k rest[m] :=
        fun m hm => hrot (m + 1) (by simp; omega)
      simp only [List.mem_cons] at hj₀
      rcases hj₀ with rfl | hrest
      · refine ⟨0, by simp [List.flatMap_cons], fun t ht => ?_, ?_⟩
        · simp only [Nat.zero_add, List.flatMap_cons]
          rw [List.getElem_append_left ht]
        · cases rest with
          | nil =>
            right
            exact ⟨by simp [List.flatMap_cons], List.cons_ne_nil _ _, by simp⟩
          | cons b rest' =>
            left
            have hb : b = finRotate decomp.ring.k j₀ := hrot 0 (by simp)
            refine ⟨by simp [List.flatMap_cons, stepShellList], ?_⟩
            simp only [Nat.zero_add, List.flatMap_cons]
            rw [List.getElem_append_right le_rfl]
            simp [stepShellList, hb]
      · obtain ⟨i₀, hle, hget, hnext⟩ := ih hrot_r j₀ hrest
        let sa := stepShellList decomp a
        refine ⟨sa.length + i₀, by simp only [List.flatMap_cons, List.length_append, sa]; omega,
          fun t ht => ?_, ?_⟩
        · simp only [List.flatMap_cons]
          rw [List.getElem_append_right (by dsimp only [sa]; omega)]
          have hidx : (rest.flatMap (stepShellList decomp))[sa.length + i₀ + t - sa.length]'(by omega) =
              (rest.flatMap (stepShellList decomp))[i₀ + t]'(by omega) := by congr 1; omega
          simpa [sa] using hidx.trans (hget t ht)
        · rcases hnext with ⟨hlt, hget2⟩ | ⟨heq, hne, hlast⟩
          · left
            refine ⟨by simp only [List.flatMap_cons, List.length_append, sa]; omega, ?_⟩
            simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by dsimp only [sa]; omega)]
            have hidx : (rest.flatMap (stepShellList decomp))[sa.length + i₀ + (stepShellList decomp j₀).length - sa.length]'(by omega) =
                (rest.flatMap (stepShellList decomp))[i₀ + (stepShellList decomp j₀).length]'hlt := by congr 1; omega
            simpa [sa] using hidx.trans hget2
          · right
            refine ⟨by simp only [List.flatMap_cons, List.length_append, sa]; omega, List.cons_ne_nil _ _, ?_⟩
            rw [List.getLast_cons hne]
            exact hlast
  have hfin_rot : ∀ a (ha : a + 1 < (List.finRange decomp.ring.k).length),
      (List.finRange decomp.ring.k)[a + 1] =
        finRotate decomp.ring.k (List.finRange decomp.ring.k)[a] := by
    intro a ha
    rw [List.length_finRange] at ha
    apply Fin.ext
    simp only [List.getElem_finRange,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact (Nat.mod_eq_of_lt ha).symm
  obtain ⟨i₀, hle, hget, hnext⟩ := hrec (List.finRange decomp.ring.k) hfin_rot j (List.mem_finRange j)
  refine ⟨i₀, hle, hget, ?_⟩
  rcases hnext with ⟨hlt, hget2⟩ | ⟨heq, hne, hlast⟩
  · have hidx : L[(i₀ + sl.length) % L.length]'(Nat.mod_lt _ hpos) = L[i₀ + sl.length]'hlt := by
      congr 1; exact Nat.mod_eq_of_lt hlt
    rw [hidx]; exact hget2
  · have hmod : (i₀ + sl.length) % L.length = 0 := by
      change (i₀ + (stepShellList decomp j).length) % ((List.finRange decomp.ring.k).flatMap (stepShellList decomp)).length = 0
      rw [heq, Nat.mod_self]
    have h0 : L[0]'hpos = decomp.ring.ring ⟨0, decomp.ring.k_pos⟩ := by
      have hfr0 : (List.finRange decomp.ring.k)[0]'(by rw [List.length_finRange]; exact decomp.ring.k_pos) =
          ⟨0, decomp.ring.k_pos⟩ := by simp [List.getElem_finRange]
      cases hfr : List.finRange decomp.ring.k with
      | nil => exact (hne hfr).elim
      | cons x xs =>
        have hx : x = ⟨0, decomp.ring.k_pos⟩ := by simpa [hfr] using hfr0
        simp [L, shellOrder, hfr, List.flatMap_cons, stepShellList, hx]
    have hj_last : finRotate decomp.ring.k j = ⟨0, decomp.ring.k_pos⟩ := by
      rw [hlast, List.getLast_eq_getElem]
      apply Fin.ext
      simp only [List.getElem_finRange, List.length_finRange, Fin.val_cast,
        DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      rw [show decomp.ring.k - 1 + 1 = decomp.ring.k by have := decomp.ring.k_pos; omega, Nat.mod_self]
    have hget0 : L[(i₀ + sl.length) % L.length]'(Nat.mod_lt _ hpos) = L[0]'hpos := by congr 1
    rw [hget0, h0, hj_last]

/-- Every inner-ring site's starting boundary owner `oIn = decomp.fanStart (ring j)` has
base role in `{.r2c0.r2.r3R.r3B}` (and `.r3R` whenever `fanDegree = 0`). -/
theorem ownerBaseRole_ring_fanStart {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (j : Fin decomp.ring.k) :
    let o := decomp.fanStart (decomp.ring.ring j)
    let r := ownerBaseRole decomp o
    r = .r2c0 ∨ r = .r2 ∨ (r = .r3R ∧ cert.hasZeroFan = true) ∨ (r = .r3B ∧ cert.hasZeroFan = true) := by
  intro o r
  have hzero_has (s : Fin D.m) (hs : s ∈ ShellSites D) (hg0 : fanDegree D s = 0) :
      cert.hasZeroFan = true :=
    hMatch.zeroFan_iff.mpr (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hg0⟩⟩)
  unfold r ownerBaseRole
  by_cases h3R : ∃ i : Fin decomp.ring.k, fanDegree D (decomp.ring.ring i) = 0 ∧
      decomp.fanStart (decomp.ring.ring i) = o
  · rw [ite_eq_left h3R]
    obtain ⟨i, hg0, _⟩ := h3R
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hzero_has _ (decomp.ring.ring_mem_shell i) hg0⟩))
  · rw [ite_eq_right h3R]
    by_cases h3B : ∃ s ∈ pureShellSites D, fanDegree D s = 0 ∧ decomp.fanStart s = o
    · rw [ite_eq_left h3B]
      obtain ⟨s, hs, hg0, _⟩ := h3B
      exact Or.inr (Or.inr (Or.inr ⟨rfl,
        hzero_has s ((deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hs) hg0⟩))
    · rw [ite_eq_right h3B]
      dsimp only
      have hg_pos : 1 ≤ fanDegree D (decomp.ring.ring j) := by
        by_contra h0; exact h3R ⟨j, by omega, rfl⟩
      have hsR : boundaryEdgeApex D o = decomp.ring.ring j := by
        have hm : o ∈ shellBoundaryEdges D (decomp.ring.ring j) := by
          rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell j)]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        exact (Finset.mem_filter.mp hm).2
      have hne_sLsR : boundaryEdgeApex D (ownerPrev D o) ≠ boundaryEdgeApex D o := by
        intro heq
        rw [hsR] at heq
        have hm : ownerPrev D o ∈ shellBoundaryEdges D (decomp.ring.ring j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell j)] at hm
        obtain ⟨r0, hr0, hreq⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_range] at hr0
        have hstep : ownerStep D (r0 + 1) o = o := by
          rw [ownerStep_succ_eq, hreq, ownerNext_ownerPrev]
        have hrB : r0 + 1 = D.B := by
          by_contra hlt
          have hlt' : r0 + 1 < D.B := by
            have hleB : fanDegree D (decomp.ring.ring j) ≤ D.B := by
              have h1 := fanDegree_sum_add_ooo_eq_B D
              have h2 : fanDegree D (decomp.ring.ring j) ≤ ∑ s ∈ ShellSites D, fanDegree D s :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (decomp.ring.ring_mem_shell j)
              omega
            omega
          have := ownerStep_inj_lt_B D o hlt' D.boundary.count_pos hstep
          omega
        -- Then `fanDegree (ring j) = D.B`, so every other `ring i` (`k ≥ 5`) has `fanDegree = 0`
        -- and `fanStart (ring i) = o`.
        have hdegB : fanDegree D (decomp.ring.ring j) = D.B := by
          have hleB : fanDegree D (decomp.ring.ring j) ≤ D.B := by
            have h1 := fanDegree_sum_add_ooo_eq_B D
            have h2 : fanDegree D (decomp.ring.ring j) ≤ ∑ s ∈ ShellSites D, fanDegree D s :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (decomp.ring.ring_mem_shell j)
            omega
          omega
        let hnext_j := finRotate decomp.ring.k j
        have hne_j : hnext_j ≠ j := finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j
        have hdeg0 : fanDegree D (decomp.ring.ring hnext_j) = 0 := by
          have h1 := fanDegree_sum_add_ooo_eq_B D
          have hpair : fanDegree D (decomp.ring.ring j) + fanDegree D (decomp.ring.ring hnext_j) ≤
              ∑ s ∈ ShellSites D, fanDegree D s := by
            have hsub : ({decomp.ring.ring j, decomp.ring.ring hnext_j} : Finset (Fin D.m)) ⊆ ShellSites D := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact decomp.ring.ring_mem_shell j
              · exact decomp.ring.ring_mem_shell hnext_j
            have hsum2 := Finset.sum_le_sum_of_subset (f := fanDegree D) hsub
            rw [Finset.sum_pair (decomp.ring.ring_inj.ne hne_j.symm)] at hsum2
            exact hsum2
          omega
        -- Also `fanStart (ring hnext_j) = o`: `ring j` spans all `D.B` edges back to `o`, and any pocket sits at `o` too.
        have hfs_next : decomp.fanStart (decomp.ring.ring hnext_j) = o := by
          have hloc := shellOrder_locate_step decomp j
          obtain ⟨i₀, hle, hget, hnext⟩ := hloc
          have hpos := (shellOrder_nodup_and_mem decomp).2.2.2
          have hfs_off := (shellOrder_fanStart_eq_offset decomp).1
          have hi₀_lt : i₀ < (shellOrder decomp).length := by
            have : 0 < (stepShellList decomp j).length := by simp [stepShellList]
            omega
          have hget0 : (shellOrder decomp)[i₀]'hi₀_lt = decomp.ring.ring j := by
            simpa [stepShellList] using hget 0 (by simp [stepShellList])
          have htot := shellOffset_length decomp
          have hmon1 := shellOffset_mono decomp (show i₀ + 1 ≤ (shellOrder decomp).length by omega) le_rfl
          rw [shellOffset_succ decomp hi₀_lt, hget0, hdegB] at hmon1
          have hoff0 : shellOffset decomp i₀ = 0 := by omega
          have hoff_all (m : ℕ) (hm : m ≤ (shellOrder decomp).length) (hge : i₀ + 1 ≤ m) :
              shellOffset decomp m = D.B := by
            have ha := shellOffset_mono decomp hge hm
            have hb := shellOffset_le_B decomp hm
            rw [shellOffset_succ decomp hi₀_lt, hget0, hdegB] at ha
            omega
          have hmod_eq : ownerStep D (shellOffset decomp ((i₀ + (stepShellList decomp j).length) % (shellOrder decomp).length))
              (decomp.fanStart ((shellOrder decomp)[0]'hpos)) = o := by
            have ho_eq : o = decomp.fanStart ((shellOrder decomp)[0]'hpos) := by
              have h1 := hfs_off i₀ hi₀_lt
              rw [hget0, hoff0, ownerStep_zero_eq] at h1
              exact h1
            rw [ho_eq]
            by_cases hlt : i₀ + (stepShellList decomp j).length < (shellOrder decomp).length
            · rw [Nat.mod_eq_of_lt hlt, hoff_all _ (le_of_lt hlt) (by simp [stepShellList]), ownerStep_B_eq]
            · have heqm : i₀ + (stepShellList decomp j).length = (shellOrder decomp).length := by omega
              rw [heqm, Nat.mod_self, shellOffset_zero, ownerStep_zero_eq]
          have h2 := hfs_off ((i₀ + (stepShellList decomp j).length) % (shellOrder decomp).length)
            (Nat.mod_lt (i₀ + (stepShellList decomp j).length) hpos)
          rw [hnext] at h2
          exact h2.trans hmod_eq
        exact h3R ⟨hnext_j, hdeg0, hfs_next⟩
      rw [ite_eq_right hne_sLsR, hsR, shellKindOf_ring decomp j]
      by_cases hR2 : shellKindOf decomp (boundaryEdgeApex D (ownerPrev D o)) = .R
      · rw [ite_eq_left ⟨hR2, rfl⟩]; exact Or.inl rfl
      · have hnotR : ¬ (shellKindOf decomp (boundaryEdgeApex D (ownerPrev D o)) = .R ∧ D1ShellKind.R = .R) :=
          fun h => hR2 h.1
        rw [ite_eq_right hnotR]
        have hnotAB : ¬ ((shellKindOf decomp (boundaryEdgeApex D (ownerPrev D o)) = .A ∧ D1ShellKind.R = .B) ∨
            (shellKindOf decomp (boundaryEdgeApex D (ownerPrev D o)) = .B ∧ D1ShellKind.R = .A)) := by
          rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h
        rw [ite_eq_right hnotAB]
        exact Or.inr (Or.inl rfl)

/-- Physical fan-choice constructor for a shell site `s ∈ ShellSites D`. -/
def physicalFanChoice {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (s : Fin D.m) : D1FanChoice :=
  let g := fanDegree D s
  let oL := decomp.fanStart s
  if g = 0 then .zero
  else if g = 1 then .one
  else .twoSplit
    (ownerRoleOf decomp P (ownerStep D 1 oL))
    (ownerRoleOf decomp P (ownerStep D (g - 1) oL))

/-- Physical main step `D1SpecStep` emitted by inner-ring step `j: Fin decomp.ring.k`. -/
def physicalMainStep {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (j : Fin decomp.ring.k) : D1SpecStep :=
  let uL := decomp.ring.ring j
  let uR := decomp.ring.ring (finRotate decomp.ring.k j)
  let gL := min (fanDegree D uL) 2
  let gR := min (fanDegree D uR) 2
  let oIn := ownerRoleOf decomp P (decomp.fanStart uL)
  let fanL := physicalFanChoice decomp P uL
  match decomp.stepKind j with
  | .c0 o =>
      .mainC0 oIn (ownerRoleOf decomp P o) gL gR fanL
        (decide (1 ≤ gL ∧ 1 ≤ gR))
  | .c1 t oL oR _ _ =>
      let gT := (shellLabelOf decomp cert t).2
      .mainC1 oIn (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oR) gL gR gT
        fanL (physicalFanChoice decomp P t)
  | .c2L a b oL oM oR _ _ _ _ =>
      let gA := min (fanDegree D a) 2
      let gB := min (fanDegree D b) 2
      .mainC2L oIn (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oM) (ownerRoleOf decomp P oR)
        gL gR gA gB fanL (physicalFanChoice decomp P a) (physicalFanChoice decomp P b)
  | .c2R a b oL oM oR _ _ _ _ =>
      let gA := min (fanDegree D a) 2
      let gB := min (fanDegree D b) 2
      .mainC2R oIn (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oM) (ownerRoleOf decomp P oR)
        gL gR gA gB fanL (physicalFanChoice decomp P b) (physicalFanChoice decomp P a)

/-- Physical middle-fan `D1SpecStep` list emitted by shell site `s` (`max 0 (fanDegree D s - 2)` steps). -/
def physicalMidSteps {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (s : Fin D.m) : List D1SpecStep :=
  let g := fanDegree D s
  let oL := decomp.fanStart s
  let sl := shellLabelOf decomp cert s
  (List.range (g - 2)).map fun idx =>
    let a := ownerStep D (idx + 1) oL
    let m1 := ownerRoleOf decomp P a
    let m2 := ownerRoleOf decomp P (D.boundary.next a)
    if sl.1 = .T1 ∧ cert.gTMode = .tge3 then
      if idx = 0 then .midT3First m1 m2 else .midT3Rest m1 m2
    else
      .midFan sl m1 m2

/-- Full list of symbolic `D1SpecStep`s emitted by `decomp`. -/
def physicalAllSpecSteps {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert) :
    List D1SpecStep :=
  (List.finRange decomp.ring.k).map (physicalMainStep decomp P) ++
  (shellOrder decomp).flatMap (physicalMidSteps decomp P)

/-- Every `physicalFanChoice` for a shell site `s ∈ ShellSites D` with endpoints `(oL, oR)`
satisfies `LegalFanChoice`. -/
theorem physicalFanChoice_legal {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (hMatch : MatchesD1Row decomp cert) {s : Fin D.m} (hs : s ∈ ShellSites D)
    {oL oR : Fin D.B} (_hStart : decomp.fanStart s = oL)
    (hEnd : ownerStep D (fanDegree D s) oL = oR) :
    LegalFanChoice P (shellLabelOf decomp cert s)
      (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oR) (physicalFanChoice decomp P s) := by
  unfold physicalFanChoice
  by_cases hg0 : fanDegree D s = 0
  · rw [ite_eq_left hg0]
    have hlab : (shellLabelOf decomp cert s).2 = 0 := by
      unfold shellLabelOf; cases shellKindOf decomp s <;> simp [hg0]
    have ho : oL = oR := by rw [← hEnd, hg0, ownerStep_zero_eq]
    exact ⟨hlab, by rw [ho]⟩
  · rw [ite_eq_right hg0]
    by_cases hg1 : fanDegree D s = 1
    · rw [ite_eq_left hg1]
      unfold LegalFanChoice shellLabelOf; cases shellKindOf decomp s <;> simp [hg1]
    · rw [ite_eq_right hg1]
      have hg2 : 2 ≤ fanDegree D s := by omega
      have hlab : (shellLabelOf decomp cert s).2 = 2 ∨
          ((shellLabelOf decomp cert s).1 = .T1 ∧ cert.gTMode = .tge3 ∧
            (shellLabelOf decomp cert s).2 = 3) := by
        unfold shellLabelOf
        cases hsk : shellKindOf decomp s with
        | R => left; simp [Nat.min_eq_right hg2]
        | A => left; simp [Nat.min_eq_right hg2]
        | B => left; simp [Nat.min_eq_right hg2]
        | T1 =>
          by_cases ht3 : cert.gTMode = .tge3
          · by_cases hg3 : 3 ≤ fanDegree D s
            · right; simp [ht3, Nat.min_eq_right hg3]
            · left; have : fanDegree D s = 2 := by omega
              simp [ht3, this]
          · left; simp [ht3, Nat.min_eq_right hg2]
      have hkind_eq : (shellLabelOf decomp cert s).1 = shellKindOf decomp s := by
        unfold shellLabelOf; cases shellKindOf decomp s <;> rfl
      have hr1 := ownerBaseRole_interior_fan decomp hs (r := 1) le_rfl (by omega)
      have hr2 := ownerBaseRole_interior_fan decomp hs (r := fanDegree D s - 1) (by omega) (by omega)
      have hbin1 : ValidRoleBin P (ownerRoleOf decomp P (ownerStep D 1 (decomp.fanStart s))) :=
        (binOfRadius_bounds _ _).1
      have hbin2 : ValidRoleBin P (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) (decomp.fanStart s))) :=
        (binOfRadius_bounds _ _).1
      refine ⟨hlab, ?_, ?_, hbin1, hbin2, ?_⟩
      · change ownerBaseRole decomp _ = interiorBaseRole (shellLabelOf decomp cert s).1
        rw [hr1, hkind_eq]; cases shellKindOf decomp s <;> rfl
      · change ownerBaseRole decomp _ = interiorBaseRole (shellLabelOf decomp cert s).1
        rw [hr2, hkind_eq]; cases shellKindOf decomp s <;> rfl
      · rintro ⟨hT1, hneAll, h2⟩
        rw [hkind_eq] at hT1
        have hfg_eq2 : fanDegree D s = 2 := by
          cases hgt : cert.gTMode with
          | all => exact (hneAll hgt).elim
          | tge3 =>
            unfold shellLabelOf at h2; rw [hT1, hgt] at h2; simp at h2; omega
          | tle2 =>
            -- `s` is a `T1` site, so `s ∈ pureShellSites`, specifically a `c1` pocket with `fanDegree ≤ 2`
            have hnd : s ∉ deepShellSites D := by
              intro hd; unfold shellKindOf at hT1; rw [ite_eq_left hd] at hT1; cases hT1
            have hps : s ∈ pureShellSites D :=
              (Finset.mem_union.mp ((deepShellSites_union_pureShellSites D).1.symm ▸ hs)).resolve_left hnd
            rw [← decomp.pocket_cover] at hps
            obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
            cases hskj : decomp.stepKind j with
            | c0 _ => rw [hskj] at hjp; simp [D1StepKind.pocketSites] at hjp
            | c1 t oL' oR' fL' fR' =>
              rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
              subst hjp
              have hle2 := hMatch.gT_match; rw [hgt] at hle2
              have := hle2 j s oL' oR' fL' fR' hskj; omega
            | c2L a b _ _ _ _ _ _ _ =>
              rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
              rcases hjp with rfl | rfl
              · rw [(shellKindOf_c2L decomp hskj).1] at hT1; cases hT1
              · rw [(shellKindOf_c2L decomp hskj).2] at hT1; cases hT1
            | c2R a b _ _ _ _ _ _ _ =>
              rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
              rcases hjp with rfl | rfl
              · rw [(shellKindOf_c2R decomp hskj).1] at hT1; cases hT1
              · rw [(shellKindOf_c2R decomp hskj).2] at hT1; cases hT1
        rw [hfg_eq2]

/-- Every middle-fan step emitted by `physicalMidSteps decomp P s` (`s ∈ ShellSites D`) is legal. -/
theorem physicalMidSteps_legal {D : RadialStrictVoronoiCover 30 radius}
    (hR : RegimeD1Clean D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert)
    (hMatch : MatchesD1Row decomp cert) {s : Fin D.m} (hs : s ∈ ShellSites D)
    {st : D1SpecStep} (hst : st ∈ physicalMidSteps decomp P s) :
    st.Legal cert P := by
  have hcons := stepCount_conservation hR decomp
  have hc1_eq : 2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k) = c1StepCount decomp := by
    rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
  have hc2_eq : (cert.nTarget - 1 - cert.B - cert.k) - cert.h = c2StepCount decomp := by
    rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
  unfold physicalMidSteps at hst
  rw [List.mem_map] at hst
  obtain ⟨idx, hidx, rfl⟩ := hst
  rw [List.mem_range] at hidx
  have hg3 : 3 ≤ fanDegree D s := by omega
  have hr1 := ownerBaseRole_interior_fan decomp hs (r := idx + 1) (by omega) (by omega)
  have hr2 := ownerBaseRole_interior_fan decomp hs (r := idx + 2) (by omega) (by omega)
  have hnext_eq : D.boundary.next (ownerStep D (idx + 1) (decomp.fanStart s)) =
      ownerStep D (idx + 2) (decomp.fanStart s) := (ownerStep_succ_eq D (idx + 1) _).symm
  have hkind_eq : (shellLabelOf decomp cert s).1 = shellKindOf decomp s := by
    unfold shellLabelOf; cases shellKindOf decomp s <;> rfl
  have hbin1 : ValidRoleBin P (ownerRoleOf decomp P (ownerStep D (idx + 1) (decomp.fanStart s))) :=
    (binOfRadius_bounds _ _).1
  have hbin2 : ValidRoleBin P (ownerRoleOf decomp P (D.boundary.next (ownerStep D (idx + 1) (decomp.fanStart s)))) :=
    (binOfRadius_bounds _ _).1
  -- Show if `shellKindOf decomp s = .T1`, then `0 < c1StepCount decomp` and `cert.gTMode ≠ .tle2`;
  -- if `.A` or `.B`, then `0 < c2StepCount decomp`.
  have hkind_pos :
      (shellKindOf decomp s = .T1 → 0 < c1StepCount decomp ∧ cert.gTMode ≠ .tle2) ∧
      ((shellKindOf decomp s = .A ∨ shellKindOf decomp s = .B) → 0 < c2StepCount decomp) := by
    have hnotR_pure (hsk : shellKindOf decomp s ≠ .R) : s ∈ pureShellSites D := by
      have hnd : s ∉ deepShellSites D := fun hd => hsk (by unfold shellKindOf; rw [ite_eq_left hd])
      exact (Finset.mem_union.mp ((deepShellSites_union_pureShellSites D).1.symm ▸ hs)).resolve_left hnd
    constructor
    · intro hT1
      have hps := hnotR_pure (by rw [hT1]; decide)
      rw [← decomp.pocket_cover] at hps
      obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
      cases hskj : decomp.stepKind j with
      | c0 _ => rw [hskj] at hjp; simp [D1StepKind.pocketSites] at hjp
      | c1 t oL' oR' fL' fR' =>
        rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
        subst hjp
        refine ⟨Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hskj]; rfl⟩⟩, ?_⟩
        intro htle
        have hm := hMatch.gT_match; rw [htle] at hm
        have := hm j s oL' oR' fL' fR' hskj; omega
      | c2L a b _ _ _ _ _ _ _ =>
        rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
        rcases hjp with rfl | rfl
        · rw [(shellKindOf_c2L decomp hskj).1] at hT1; cases hT1
        · rw [(shellKindOf_c2L decomp hskj).2] at hT1; cases hT1
      | c2R a b _ _ _ _ _ _ _ =>
        rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
        rcases hjp with rfl | rfl
        · rw [(shellKindOf_c2R decomp hskj).1] at hT1; cases hT1
        · rw [(shellKindOf_c2R decomp hskj).2] at hT1; cases hT1
    · intro hAB
      have hps := hnotR_pure (by rcases hAB with h | h <;> rw [h] <;> decide)
      rw [← decomp.pocket_cover] at hps
      obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
      cases hskj : decomp.stepKind j with
      | c0 _ => rw [hskj] at hjp; simp [D1StepKind.pocketSites] at hjp
      | c1 t _ _ _ _ =>
        rw [hskj] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
        subst hjp; rcases hAB with h | h <;> rw [shellKindOf_c1 decomp hskj] at h <;> cases h
      | c2L _ _ _ _ _ _ _ _ _ =>
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hskj]; rfl⟩⟩
      | c2R _ _ _ _ _ _ _ _ _ =>
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hskj]; rfl⟩⟩
  split_ifs with hT3 h0
  · obtain ⟨hc1p, _⟩ := hkind_pos.1 (hkind_eq.symm.trans hT3.1)
    refine ⟨hT3.2, hc1_eq.symm ▸ hc1p, ?_, ?_, hbin1, hbin2⟩
    · change ownerBaseRole decomp _ = .r1T1; rw [hr1, hkind_eq.symm.trans hT3.1]
    · change ownerBaseRole decomp _ = .r1T1; rw [hnext_eq, hr2, hkind_eq.symm.trans hT3.1]
  · obtain ⟨hc1p, _⟩ := hkind_pos.1 (hkind_eq.symm.trans hT3.1)
    refine ⟨hT3.2, hc1_eq.symm ▸ hc1p, ?_, ?_, hbin1, hbin2⟩
    · change ownerBaseRole decomp _ = .r1T1; rw [hr1, hkind_eq.symm.trans hT3.1]
    · change ownerBaseRole decomp _ = .r1T1; rw [hnext_eq, hr2, hkind_eq.symm.trans hT3.1]
  · have hsl2 : (shellLabelOf decomp cert s).2 = 2 := by
      unfold shellLabelOf
      cases hsk : shellKindOf decomp s with
      | R => simp [Nat.min_eq_right (show 2 ≤ fanDegree D s by omega)]
      | A => simp [Nat.min_eq_right (show 2 ≤ fanDegree D s by omega)]
      | B => simp [Nat.min_eq_right (show 2 ≤ fanDegree D s by omega)]
      | T1 =>
        have hnt3 : cert.gTMode ≠ .tge3 := fun ht3 => hT3 ⟨by rw [hkind_eq, hsk], ht3⟩
        simp [hnt3, Nat.min_eq_right (show 2 ≤ fanDegree D s by omega)]
    have hnot_T1_mode : ¬ ((shellLabelOf decomp cert s).1 = .T1 ∧ cert.gTMode ≠ .all) := by
      rintro ⟨h1, hna⟩
      have hT1 : shellKindOf decomp s = .T1 := hkind_eq.symm.trans h1
      cases hgt : cert.gTMode with
      | all => exact hna hgt
      | tle2 => exact (hkind_pos.1 hT1).2 hgt
      | tge3 => exact hT3 ⟨h1, hgt⟩
    have hsk_ok : (shellLabelOf decomp cert s).1 = .R ∨
        ((shellLabelOf decomp cert s).1 = .T1 ∧ 0 < 2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k)) ∨
        (((shellLabelOf decomp cert s).1 = .A ∨ (shellLabelOf decomp cert s).1 = .B) ∧
          0 < (cert.nTarget - 1 - cert.B - cert.k) - cert.h) := by
      rw [hkind_eq, hc1_eq, hc2_eq]
      cases hsk : shellKindOf decomp s with
      | R => exact Or.inl rfl
      | T1 => exact Or.inr (Or.inl ⟨rfl, (hkind_pos.1 hsk).1⟩)
      | A => exact Or.inr (Or.inr ⟨Or.inl rfl, hkind_pos.2 (Or.inl hsk)⟩)
      | B => exact Or.inr (Or.inr ⟨Or.inr rfl, hkind_pos.2 (Or.inr hsk)⟩)
    refine ⟨hsl2, hnot_T1_mode, hsk_ok, ?_, ?_, hbin1, hbin2⟩
    · change ownerBaseRole decomp _ = interiorBaseRole (shellLabelOf decomp cert s).1
      rw [hr1, hkind_eq]; cases shellKindOf decomp s <;> rfl
    · change ownerBaseRole decomp _ = interiorBaseRole (shellLabelOf decomp cert s).1
      rw [hnext_eq, hr2, hkind_eq]; cases shellKindOf decomp s <;> rfl

/-- Every main step `physicalMainStep decomp P j` (`j: Fin decomp.ring.k`) is legal. -/
theorem physicalMainStep_legal {D : RadialStrictVoronoiCover 30 radius}
    (hR : RegimeD1Clean D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert)
    (hMatch : MatchesD1Row decomp cert) (j : Fin decomp.ring.k) :
    (physicalMainStep decomp P j).Legal cert P := by
  have hcons := stepCount_conservation hR decomp
  have hc1_eq : 2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k) = c1StepCount decomp := by
    rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
  have hc2_eq : (cert.nTarget - 1 - cert.B - cert.k) - cert.h = c2StepCount decomp := by
    rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
  have hhM_eq : cert.k - cert.h = c0StepCount decomp := by
    rw [hMatch.k_eq, hMatch.h_eq]; omega
  let uL := decomp.ring.ring j
  let uR := decomp.ring.ring (finRotate decomp.ring.k j)
  have huL_sh := decomp.ring.ring_mem_shell j
  have huR_sh := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have hzero_has (s : Fin D.m) (hs : s ∈ ShellSites D) (hg0 : fanDegree D s = 0) :
      cert.hasZeroFan = true :=
    hMatch.zeroFan_iff.mpr (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hg0⟩⟩)
  have hgMin (s : Fin D.m) (hs : s ∈ ShellSites D) :
      min (fanDegree D s) 2 = 1 ∨ min (fanDegree D s) 2 = 2 ∨
      (min (fanDegree D s) 2 = 0 ∧ cert.hasZeroFan = true) := by
    by_cases h0 : fanDegree D s = 0
    · exact Or.inr (Or.inr ⟨by simp [h0], hzero_has s hs h0⟩)
    · by_cases h1 : fanDegree D s = 1
      · exact Or.inl (by simp [h1])
      · exact Or.inr (Or.inl (by omega))
  have hoIn_role := ownerBaseRole_ring_fanStart decomp hMatch j
  have hoIn_zero : min (fanDegree D uL) 2 = 0 → (ownerRoleOf decomp P (decomp.fanStart uL)).1 = .r3R := fun h => by
    have hg0 : fanDegree D uL = 0 := by omega
    exact ownerBaseRole_zero_ring decomp j hg0
  have hnot_eq2_00 (hnotC2 : (decomp.stepKind j).isC2 = false) :
      ¬ (cert.r0Mode = .eq2 ∧ min (fanDegree D uL) 2 = 0 ∧ min (fanDegree D uR) 2 = 0) := by
    rintro ⟨heq2, hL0, hR0⟩
    have hgL0 : fanDegree D uL = 0 := by omega
    have hgR0 : fanDegree D uR = 0 := by omega
    have hr0 := hMatch.r0Mode_match; rw [heq2] at hr0
    have hc2m := hMatch.c2Mode_match; rw [hr0.1] at hc2m
    obtain ⟨j2, hj2⟩ := Finset.card_pos.mp (by rw [hc2m.1]; decide : 0 < c2StepCount decomp)
    have hj2_c2 : (decomp.stepKind j2).isC2 = true := (Finset.mem_filter.mp hj2).2
    have h2_00 := hc2m.2 j2 hj2_c2
    have hj_ne_j2 : j ≠ j2 := fun h => by subst h; rw [hj2_c2] at hnotC2; cases hnotC2
    have hne_uL_uR : j ≠ finRotate decomp.ring.k j :=
      (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
    have hne_j2_rot : j2 ≠ finRotate decomp.ring.k j2 :=
      (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j2).symm
    have hsub : ({j, finRotate decomp.ring.k j, j2, finRotate decomp.ring.k j2} : Finset (Fin decomp.ring.k)) ⊆
        Finset.univ.filter fun i => fanDegree D (decomp.ring.ring i) = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact hgL0
      · exact hgR0
      · exact h2_00.1
      · exact h2_00.2
    have hcard_le : ({j, finRotate decomp.ring.k j, j2, finRotate decomp.ring.k j2} : Finset _).card ≤ 2 := by
      have := Finset.card_le_card hsub; exact this.trans (le_of_eq hr0.2)
    -- If `{j, rot j, j2, rot j2}` has card ≤ 2 with `j ≠ rot j`, `j2 ≠ rot j2`, and `j ≠ j2`,
    -- then `j = rot j2` AND `j2 = rot j`, so `rot (rot j) = j`, contradicting `k ≥ 5`.
    have hmem_pair (x : Fin decomp.ring.k) (hx : x ∈ ({j2, finRotate decomp.ring.k j2} : Finset _)) :
        x = j ∨ x = finRotate decomp.ring.k j := by
      by_contra hnot
      push Not at hnot
      have h3 : ({x, j, finRotate decomp.ring.k j} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact hnot),
          Finset.card_pair hne_uL_uR]
      have hsub3 : ({x, j, finRotate decomp.ring.k j} : Finset _) ⊆
          {j, finRotate decomp.ring.k j, j2, finRotate decomp.ring.k j2} := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hy with rfl | rfl | rfl
        · rcases hx with rfl | rfl <;> tauto
        · left; rfl
        · right; left; rfl
      have := Finset.card_le_card hsub3; omega
    have hj2_eq : j2 = finRotate decomp.ring.k j :=
      (hmem_pair j2 (by simp)).resolve_left hj_ne_j2.symm
    have hrot_j2_eq : finRotate decomp.ring.k j2 = j := by
      rcases hmem_pair (finRotate decomp.ring.k j2) (by simp) with h | h
      · exact h
      · exact (hne_j2_rot (hj2_eq.trans h.symm)).elim
    have h2step : finRotate decomp.ring.k (finRotate decomp.ring.k j) = j := by
      rw [← hj2_eq, hrot_j2_eq]
    have hval := congrArg Fin.val h2step
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      Nat.mod_add_mod, Nat.add_assoc] at hval
    have hk5 := decomp.ring.hk5; have hjlt := j.isLt
    by_cases hlt2 : j.val + 2 < decomp.ring.k
    · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
    · rw [show (j.val + 2) % decomp.ring.k = j.val + 2 - decomp.ring.k by
          rw [← Nat.mod_eq_of_lt (show j.val + 2 - decomp.ring.k < decomp.ring.k by omega),
            ← Nat.add_mod_right (j.val + 2 - decomp.ring.k) decomp.ring.k,
            show j.val + 2 - decomp.ring.k + decomp.ring.k = j.val + 2 by omega]] at hval
      omega
  have hposL := (shellOrder_nodup_and_mem decomp).2.2.2
  obtain ⟨i₀, hle_i₀, hget_i₀, hnext_i₀⟩ := shellOrder_locate_step decomp j
  have hre := decomp.ring_fan_end j
  have hrs_next := decomp.ring_fan_start (finRotate decomp.ring.k j)
  rw [ringPrev_finRotate decomp.ring.k_pos j] at hrs_next
  unfold physicalMainStep
  cases hsk : decomp.stepKind j with
  | c0 o =>
    dsimp only [D1SpecStep.Legal]
    rw [hsk] at hre hrs_next
    dsimp only [D1StepKind.entryOwner, D1StepKind.exitOwner] at hre hrs_next
    have hc0_pos : 0 < c0StepCount decomp :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsk]; rfl⟩⟩
    have hfanL := physicalFanChoice_legal decomp P hMatch huL_sh rfl hre
    have hox : if min (fanDegree D uL) 2 = 0 then ownerRoleOf decomp P o = ownerRoleOf decomp P (decomp.fanStart uL)
        else if decide (1 ≤ min (fanDegree D uL) 2 ∧ 1 ≤ min (fanDegree D uR) 2) = true then
          (ownerRoleOf decomp P o).1 = .r2c0
        else (ownerRoleOf decomp P o).1 = .r3R := by
      split_ifs with h0 heqm
      · have hg0 : fanDegree D uL = 0 := by omega
        rw [← hre, hg0, ownerStep_zero_eq]
      · simp only [decide_eq_true_eq] at heqm
        dsimp only [uL, uR] at heqm
        exact (ownerBaseRole_eq_r2c0_iff decomp o).mpr ⟨j, hsk, by omega, by omega⟩
      · simp only [decide_eq_true_eq] at heqm
        have hgR0 : fanDegree D uR = 0 := by omega
        have ho_eq : o = decomp.fanStart uR := hrs_next.symm
        rw [ho_eq]; exact ownerBaseRole_zero_ring decomp (finRotate decomp.ring.k j) hgR0
    exact ⟨hhM_eq.symm ▸ hc0_pos, (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      hgMin uL huL_sh, hgMin uR huR_sh, hoIn_zero, hoIn_role, rfl,
      hnot_eq2_00 (by rw [hsk]; rfl), hox, by simpa [shellLabelOf, shellKindOf_ring decomp j] using hfanL⟩
  | c1 t oL oR fL fR =>
    dsimp only [D1SpecStep.Legal]
    have hv := decomp.step_valid j; have hpf := decomp.pocket_fans j
    rw [hsk] at hv hpf hre hrs_next
    dsimp only [D1StepKind.entryOwner, D1StepKind.exitOwner] at hre hrs_next
    have ht_sh : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hgt1 : 1 ≤ fanDegree D t := hv.2.2.1
    have hc1_pos : 0 < c1StepCount decomp :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsk]; rfl⟩⟩
    have hgT_ok : (shellLabelOf decomp cert t).2 = 1 ∨ (shellLabelOf decomp cert t).2 = 2 ∨
        ((shellLabelOf decomp cert t).2 = 3 ∧ cert.gTMode = .tge3) := by
      unfold shellLabelOf; rw [shellKindOf_c1 decomp hsk]
      by_cases ht3 : cert.gTMode = .tge3
      · by_cases h3 : 3 ≤ fanDegree D t
        · exact Or.inr (Or.inr ⟨by simp [ht3, Nat.min_eq_right h3], ht3⟩)
        · by_cases h1 : fanDegree D t = 1
          · exact Or.inl (by simp [ht3, h1])
          · exact Or.inr (Or.inl (by simp [ht3, show fanDegree D t = 2 by omega]))
      · by_cases h1 : fanDegree D t = 1
        · exact Or.inl (by simp [ht3, h1])
        · exact Or.inr (Or.inl (by simp [ht3, Nat.min_eq_right (show 2 ≤ fanDegree D t by omega)]))
    have hsl_len : (stepShellList decomp j).length = 2 := by simp [stepShellList, hsk]
    have hget0 : (shellOrder decomp)[i₀]'(by omega) = uL := by
      simpa [stepShellList, hsk] using hget_i₀ 0 (by omega)
    have hget1 : (shellOrder decomp)[i₀ + 1]'(by omega) = t := by
      simpa [stepShellList, hsk] using hget_i₀ 1 (by omega)
    have hox : if min (fanDegree D uL) 2 = 0 then ownerRoleOf decomp P oL = ownerRoleOf decomp P (decomp.fanStart uL)
        else (ownerRoleOf decomp P oL).1 = .r2 := by
      split_ifs with h0
      · have hg0 : fanDegree D uL = 0 := by omega
        rw [← hre, hg0, ownerStep_zero_eq]
      · have hmod1 : (shellOrder decomp)[(i₀ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = t := by
          have : (i₀ + 1) % (shellOrder decomp).length = i₀ + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget1
        have hrole := ownerBaseRole_junction_of_pos_step decomp
          ⟨i₀, by omega, hget0, hmod1⟩ (by omega) hgt1 hpf.1
        rw [shellKindOf_ring decomp j, shellKindOf_c1 decomp hsk] at hrole
        simpa [ownerRoleOf] using hrole
    have hrn : if 1 ≤ min (fanDegree D uR) 2 then (ownerRoleOf decomp P oR).1 = .r2
        else (ownerRoleOf decomp P oR).1 = .r3R := by
      split_ifs with h1
      · have hmod2 : (shellOrder decomp)[((i₀ + 1) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = uR := by
          dsimp only [uR]; rw [← hnext_i₀]; congr 2; rw [hsl_len]
        have hrole := ownerBaseRole_junction_of_pos_step decomp
          ⟨i₀ + 1, by omega, hget1, hmod2⟩ hgt1 (by omega) hrs_next
        rw [shellKindOf_c1 decomp hsk, shellKindOf_ring decomp (finRotate decomp.ring.k j)] at hrole
        simpa [ownerRoleOf] using hrole
      · have hg0 : fanDegree D uR = 0 := by omega
        change ownerBaseRole decomp oR = .r3R
        rw [← hrs_next]; exact ownerBaseRole_zero_ring decomp (finRotate decomp.ring.k j) hg0
    have hfanL := physicalFanChoice_legal decomp P hMatch huL_sh rfl hre
    have hfanT := physicalFanChoice_legal decomp P hMatch ht_sh hpf.1 hpf.2
    have hlabT : shellLabelOf decomp cert t = (.T1, (shellLabelOf decomp cert t).2) := by
      unfold shellLabelOf; rw [shellKindOf_c1 decomp hsk]
    exact ⟨hc1_eq.symm ▸ hc1_pos, (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      (binOfRadius_bounds _ _).1, hgMin uL huL_sh, hgMin uR huR_sh, hgT_ok,
      hoIn_zero, hoIn_role, hnot_eq2_00 (by rw [hsk]; rfl), hox, hrn,
      by simpa [shellLabelOf, shellKindOf_ring decomp j] using hfanL,
      by rwa [hlabT] at hfanT⟩
  | c2L a b oL oM oR fSSS2 fL fM fR =>
    dsimp only [D1SpecStep.Legal]
    have hv := decomp.step_valid j; have hpf := decomp.pocket_fans j
    rw [hsk] at hv hpf hre hrs_next
    dsimp only [D1StepKind.entryOwner, D1StepKind.exitOwner] at hre hrs_next
    have ha_sh : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hb_sh : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
    have hga1 : 1 ≤ fanDegree D a := hv.2.2.2.2.1
    have hc2_pos : 0 < c2StepCount decomp :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsk]; rfl⟩⟩
    have hside : cert.c2Side ≠ .side2R := by
      intro hsr; have hm := hMatch.c2Side_match; rw [hsr] at hm
      have := hm j; rw [hsk] at this; cases this
    have hc2m_ok : match cert.c2Mode with
        | .all => True
        | .m00 => min (fanDegree D uL) 2 = 0 ∧ min (fanDegree D uR) 2 = 0
        | .m0p => min (fanDegree D uL) 2 = 0 ∧ 1 ≤ min (fanDegree D uR) 2
        | .mp0 => 1 ≤ min (fanDegree D uL) 2 ∧ min (fanDegree D uR) 2 = 0
        | .mpp => 1 ≤ min (fanDegree D uL) 2 ∧ 1 ≤ min (fanDegree D uR) 2 := by
      have hm := hMatch.c2Mode_match
      dsimp only [uL, uR]
      cases hcm : cert.c2Mode with
      | all => trivial
      | m00 => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | m0p => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | mp0 => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | mpp => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
    have hsl_len : (stepShellList decomp j).length = 3 := by simp [stepShellList, hsk]
    have hget0 : (shellOrder decomp)[i₀]'(by omega) = uL := by simpa [stepShellList, hsk] using hget_i₀ 0 (by omega)
    have hget1 : (shellOrder decomp)[i₀ + 1]'(by omega) = a := by simpa [stepShellList, hsk] using hget_i₀ 1 (by omega)
    have hget2 : (shellOrder decomp)[i₀ + 2]'(by omega) = b := by simpa [stepShellList, hsk] using hget_i₀ 2 (by omega)
    have hox : if min (fanDegree D uL) 2 = 0 then ownerRoleOf decomp P oL = ownerRoleOf decomp P (decomp.fanStart uL)
        else (ownerRoleOf decomp P oL).1 = .r2 := by
      split_ifs with h0
      · have hg0 : fanDegree D uL = 0 := by omega
        rw [← hre, hg0, ownerStep_zero_eq]
      · have hmod1 : (shellOrder decomp)[(i₀ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = a := by
          have : (i₀ + 1) % (shellOrder decomp).length = i₀ + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget1
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀, by omega, hget0, hmod1⟩ (by omega) hga1 hpf.1
        rw [shellKindOf_ring decomp j, (shellKindOf_c2L decomp hsk).1] at hrole
        simpa [ownerRoleOf] using hrole
    have hom : if 1 ≤ min (fanDegree D b) 2 then (ownerRoleOf decomp P oM).1 = .r2AB
        else if 1 ≤ min (fanDegree D uR) 2 then (ownerRoleOf decomp P oM).1 = .r3B
        else (ownerRoleOf decomp P oM).1 = .r3R := by
      split_ifs with hB1 hR1
      · have hmod2 : (shellOrder decomp)[((i₀ + 1) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = b := by
          have : ((i₀ + 1) + 1) % (shellOrder decomp).length = i₀ + 2 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget2
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀ + 1, by omega, hget1, hmod2⟩ hga1 (by omega) hpf.2.2.1
        rw [(shellKindOf_c2L decomp hsk).1, (shellKindOf_c2L decomp hsk).2] at hrole
        simpa [ownerRoleOf] using hrole
      · have hgB0 : fanDegree D b = 0 := by omega
        have huR_pos : 1 ≤ fanDegree D uR := by omega
        have hmod2 : (shellOrder decomp)[((i₀ + 1) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = b := by
          have : ((i₀ + 1) + 1) % (shellOrder decomp).length = i₀ + 2 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget2
        have hmod3 : (shellOrder decomp)[((i₀ + 1) + 2) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = uR := by
          dsimp only [uR]; rw [← hnext_i₀]; congr 2; rw [hsl_len]
        have hiso := shellOrder_isolated_zero_fan decomp (i₁ := i₀ + 1) (by omega)
          (hget1.symm ▸ hga1) (hmod2.symm ▸ hgB0) (hmod3.symm ▸ huR_pos)
        dsimp only at hiso
        rw [hmod2, hpf.2.2.1] at hiso
        have hno3R : ¬ ∃ i : Fin decomp.ring.k, fanDegree D (decomp.ring.ring i) = 0 ∧
            decomp.fanStart (decomp.ring.ring i) = oM := by
          rintro ⟨i, hg0, hf⟩
          have heq := hiso _ (decomp.ring.ring_mem_shell i) hg0 hf
          exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (decomp.ring.ring_mem_deepShell i) (heq ▸ hv.2.1)
        have h3B : ∃ s ∈ pureShellSites D, fanDegree D s = 0 ∧ decomp.fanStart s = oM :=
          ⟨b, hv.2.1, hgB0, hpf.2.2.1⟩
        change ownerBaseRole decomp oM = .r3B
        unfold ownerBaseRole; rw [ite_eq_right hno3R, ite_eq_left h3B]
      · have hgB0 : fanDegree D b = 0 := by omega
        have hgR0 : fanDegree D uR = 0 := by omega
        have hoM_eq : oM = decomp.fanStart uR := by
          rw [hrs_next, ← hpf.2.2.2, hgB0, ownerStep_zero_eq]
        change ownerBaseRole decomp oM = .r3R
        rw [hoM_eq]; exact ownerBaseRole_zero_ring decomp (finRotate decomp.ring.k j) hgR0
    have hrn : if min (fanDegree D b) 2 = 0 then ownerRoleOf decomp P oR = ownerRoleOf decomp P oM
        else if 1 ≤ min (fanDegree D uR) 2 then (ownerRoleOf decomp P oR).1 = .r2
        else (ownerRoleOf decomp P oR).1 = .r3R := by
      split_ifs with hB0 hR1
      · have hgB0 : fanDegree D b = 0 := by omega
        rw [← hpf.2.2.2, hgB0, ownerStep_zero_eq]
      · have hmod3 : (shellOrder decomp)[((i₀ + 2) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = uR := by
          dsimp only [uR]; rw [← hnext_i₀]; congr 2; rw [hsl_len]
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀ + 2, by omega, hget2, hmod3⟩ (by omega) (by omega) hrs_next
        rw [(shellKindOf_c2L decomp hsk).2, shellKindOf_ring decomp (finRotate decomp.ring.k j)] at hrole
        simpa [ownerRoleOf] using hrole
      · have hgR0 : fanDegree D uR = 0 := by omega
        change ownerBaseRole decomp oR = .r3R
        rw [← hrs_next]; exact ownerBaseRole_zero_ring decomp (finRotate decomp.ring.k j) hgR0
    have hfanL := physicalFanChoice_legal decomp P hMatch huL_sh rfl hre
    have hfanA := physicalFanChoice_legal decomp P hMatch ha_sh hpf.1 hpf.2.1
    have hfanB := physicalFanChoice_legal decomp P hMatch hb_sh hpf.2.2.1 hpf.2.2.2
    exact ⟨hc2_eq.symm ▸ hc2_pos, hside, (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      hgMin uL huL_sh, hgMin uR huR_sh, by omega, hgMin b hb_sh,
      hc2m_ok, hoIn_zero, hoIn_role, hox, hom, hrn,
      by simpa [shellLabelOf, shellKindOf_ring decomp j] using hfanL,
      by simpa [shellLabelOf, (shellKindOf_c2L decomp hsk).1] using hfanA,
      by simpa [shellLabelOf, (shellKindOf_c2L decomp hsk).2] using hfanB⟩
  | c2R a b oL oM oR fSSS2 fL fM fR =>
    dsimp only [D1SpecStep.Legal]
    have hv := decomp.step_valid j; have hpf := decomp.pocket_fans j
    rw [hsk] at hv hpf hre hrs_next
    dsimp only [D1StepKind.entryOwner, D1StepKind.exitOwner] at hre hrs_next
    have ha_sh : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hb_sh : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
    have hga1 : 1 ≤ fanDegree D a := hv.2.2.2.2.1
    have hc2_pos : 0 < c2StepCount decomp :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsk]; rfl⟩⟩
    have hside : cert.c2Side ≠ .side2L := by
      intro hsl; have hm := hMatch.c2Side_match; rw [hsl] at hm
      have := hm j; rw [hsk] at this; cases this
    have hc2m_ok : match cert.c2Mode with
        | .all => True
        | .m00 => min (fanDegree D uL) 2 = 0 ∧ min (fanDegree D uR) 2 = 0
        | .m0p => min (fanDegree D uL) 2 = 0 ∧ 1 ≤ min (fanDegree D uR) 2
        | .mp0 => 1 ≤ min (fanDegree D uL) 2 ∧ min (fanDegree D uR) 2 = 0
        | .mpp => 1 ≤ min (fanDegree D uL) 2 ∧ 1 ≤ min (fanDegree D uR) 2 := by
      have hm := hMatch.c2Mode_match
      dsimp only [uL, uR]
      cases hcm : cert.c2Mode with
      | all => trivial
      | m00 => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | m0p => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | mp0 => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
      | mpp => rw [hcm] at hm; obtain ⟨h1, h2⟩ := hm.2 j (by rw [hsk]; rfl); exact ⟨by omega, by omega⟩
    have hsl_len : (stepShellList decomp j).length = 3 := by simp [stepShellList, hsk]
    have hget0 : (shellOrder decomp)[i₀]'(by omega) = uL := by simpa [stepShellList, hsk] using hget_i₀ 0 (by omega)
    have hget1 : (shellOrder decomp)[i₀ + 1]'(by omega) = b := by simpa [stepShellList, hsk] using hget_i₀ 1 (by omega)
    have hget2 : (shellOrder decomp)[i₀ + 2]'(by omega) = a := by simpa [stepShellList, hsk] using hget_i₀ 2 (by omega)
    have hox : if min (fanDegree D uL) 2 = 0 then ownerRoleOf decomp P oL = ownerRoleOf decomp P (decomp.fanStart uL)
        else if 1 ≤ min (fanDegree D b) 2 then (ownerRoleOf decomp P oL).1 = .r2
        else (ownerRoleOf decomp P oL).1 = .r3B := by
      split_ifs with hL0 hB1
      · have hg0 : fanDegree D uL = 0 := by omega
        rw [← hre, hg0, ownerStep_zero_eq]
      · have hmod1 : (shellOrder decomp)[(i₀ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = b := by
          have : (i₀ + 1) % (shellOrder decomp).length = i₀ + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget1
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀, by omega, hget0, hmod1⟩ (by omega) (by omega) hpf.1
        rw [shellKindOf_ring decomp j, (shellKindOf_c2R decomp hsk).2] at hrole
        simpa [ownerRoleOf] using hrole
      · have hgB0 : fanDegree D b = 0 := by omega
        have huL_pos : 1 ≤ fanDegree D uL := by omega
        have hmod1 : (shellOrder decomp)[(i₀ + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = b := by
          have : (i₀ + 1) % (shellOrder decomp).length = i₀ + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget1
        have hmod2 : (shellOrder decomp)[(i₀ + 2) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = a := by
          have : (i₀ + 2) % (shellOrder decomp).length = i₀ + 2 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget2
        have hiso := shellOrder_isolated_zero_fan decomp (i₁ := i₀) (by omega)
          (hget0.symm ▸ huL_pos) (hmod1.symm ▸ hgB0) (hmod2.symm ▸ hga1)
        dsimp only at hiso
        rw [hmod1, hpf.1] at hiso
        have hno3R : ¬ ∃ i : Fin decomp.ring.k, fanDegree D (decomp.ring.ring i) = 0 ∧
            decomp.fanStart (decomp.ring.ring i) = oL := by
          rintro ⟨i, hg0, hf⟩
          have heq := hiso _ (decomp.ring.ring_mem_shell i) hg0 hf
          exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (decomp.ring.ring_mem_deepShell i) (heq ▸ hv.2.1)
        have h3B : ∃ s ∈ pureShellSites D, fanDegree D s = 0 ∧ decomp.fanStart s = oL :=
          ⟨b, hv.2.1, hgB0, hpf.1⟩
        change ownerBaseRole decomp oL = .r3B
        unfold ownerBaseRole; rw [ite_eq_right hno3R, ite_eq_left h3B]
    have hom : if min (fanDegree D b) 2 = 0 then ownerRoleOf decomp P oM = ownerRoleOf decomp P oL
        else (ownerRoleOf decomp P oM).1 = .r2AB := by
      split_ifs with hB0
      · have hgB0 : fanDegree D b = 0 := by omega
        rw [← hpf.2.1, hgB0, ownerStep_zero_eq]
      · have hmod2 : (shellOrder decomp)[((i₀ + 1) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = a := by
          have : ((i₀ + 1) + 1) % (shellOrder decomp).length = i₀ + 2 := Nat.mod_eq_of_lt (by omega)
          simpa [this] using hget2
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀ + 1, by omega, hget1, hmod2⟩ (by omega) hga1 hpf.2.2.1
        rw [(shellKindOf_c2R decomp hsk).2, (shellKindOf_c2R decomp hsk).1] at hrole
        simpa [ownerRoleOf] using hrole
    have hrn : if 1 ≤ min (fanDegree D uR) 2 then (ownerRoleOf decomp P oR).1 = .r2
        else (ownerRoleOf decomp P oR).1 = .r3R := by
      split_ifs with hR1
      · have hmod3 : (shellOrder decomp)[((i₀ + 2) + 1) % (shellOrder decomp).length]'(Nat.mod_lt _ hposL) = uR := by
          dsimp only [uR]; rw [← hnext_i₀]; congr 2; rw [hsl_len]
        have hrole := ownerBaseRole_junction_of_pos_step decomp ⟨i₀ + 2, by omega, hget2, hmod3⟩ hga1 (by omega) hrs_next
        rw [(shellKindOf_c2R decomp hsk).1, shellKindOf_ring decomp (finRotate decomp.ring.k j)] at hrole
        simpa [ownerRoleOf] using hrole
      · have hgR0 : fanDegree D uR = 0 := by omega
        change ownerBaseRole decomp oR = .r3R
        rw [← hrs_next]; exact ownerBaseRole_zero_ring decomp (finRotate decomp.ring.k j) hgR0
    have hfanL := physicalFanChoice_legal decomp P hMatch huL_sh rfl hre
    have hfanB := physicalFanChoice_legal decomp P hMatch hb_sh hpf.1 hpf.2.1
    have hfanA := physicalFanChoice_legal decomp P hMatch ha_sh hpf.2.2.1 hpf.2.2.2
    exact ⟨hc2_eq.symm ▸ hc2_pos, hside, (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      (binOfRadius_bounds _ _).1, (binOfRadius_bounds _ _).1,
      hgMin uL huL_sh, hgMin uR huR_sh, by omega, hgMin b hb_sh,
      hc2m_ok, hoIn_zero, hoIn_role, hox, hom, hrn,
      by simpa [shellLabelOf, shellKindOf_ring decomp j] using hfanL,
      by simpa [shellLabelOf, (shellKindOf_c2R decomp hsk).2] using hfanB,
      by simpa [shellLabelOf, (shellKindOf_c2R decomp hsk).1] using hfanA⟩

/-! ### Physical Edge-Bound Transfer, Potential Telescoping & Dual-Balance Proofs -/

/-- Radial lower-cut bound on any boundary-owner-to-inner-ring half-edge matching `ownerHalfEdgeCut`. -/
theorem ownerHalfEdgeCut_le_physical {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (o : Fin D.B) {u : Fin D.m} (hu : u ∈ deepShellSites D) :
    0 ≤ (ownerHalfEdgeCut P.roleCuts (ownerRoleOf decomp P o) : ℝ) ∧
    (ownerHalfEdgeCut P.roleCuts (ownerRoleOf decomp P o) : ℝ) ≤
      length (vsub (scaledCenter D (D.boundary.owner o)) (scaledCenter D u)) / (2 * upperRadius) := by
  have hu_adj : VoronoiAdjacent D.center decomp.ring.v0 u :=
    mem_neighbors.mp (deepShellSites_eq_neighbors_v0 D decomp.ring.v0_deep ▸ hu)
  have hgt := scaled_O_to_R_halfEdge_gt D hT hR.2.1 decomp.ring.v0_mem_deep hu_adj o
  have hbin := binOfRadius_bounds (P.roleCuts (ownerBaseRole decomp o)) (scaledNormRadius D (D.boundary.owner o))
  unfold ownerHalfEdgeCut ownerRoleOf
  cases hlo : roleLoCut (P.roleCuts (ownerBaseRole decomp o))
      (binOfRadius (P.roleCuts (ownerBaseRole decomp o)) (scaledNormRadius D (D.boundary.owner o))) with
  | none =>
    simp only [cutToRat, q4Rat_cast]
    exact ⟨by linarith [Q0_gt_four], hgt.2.le⟩
  | some p =>
    rcases p with ⟨cn, cd⟩
    have hlo_le : (cn : ℝ) / (cd : ℝ) ≤ scaledNormRadius D (D.boundary.owner o) := hbin.2.1 cn cd hlo
    have hlo_gt := hgt.1 ((cn : ℝ) / (cd : ℝ)) hlo_le
    simp only [cutToRat]
    push_cast
    rw [q4Rat_cast, s0Rat_cast]
    exact ⟨le_max_of_le_left (by linarith [Q0_gt_four]), max_le hgt.2.le hlo_gt.le⟩

/-- Radial lower-cut bound for `ownerHalfEdgeCut` feeding `scaled_c0_diamond_bounds`. -/
theorem ownerHalfEdgeCut_le_diamond {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (decomp : D1PocketDecomposition D)
    {cert : D1RingLeafCert} (P : D1DualParams cert) (o : Fin D.B) :
    0 ≤ (ownerHalfEdgeCut P.roleCuts (ownerRoleOf decomp P o) : ℝ) ∧
    (ownerHalfEdgeCut P.roleCuts (ownerRoleOf decomp P o) : ℝ) ≤
      (scaledNormRadius D (D.boundary.owner o) - (7 - Q0)) / 2 := by
  have hM0 : Q0 - 1 ≤ scaledNormRadius D (D.boundary.owner o) := (lemma_B1_radial_band D hT.1 o).1.le
  have hbin := binOfRadius_bounds (P.roleCuts (ownerBaseRole decomp o)) (scaledNormRadius D (D.boundary.owner o))
  unfold ownerHalfEdgeCut ownerRoleOf
  cases hlo : roleLoCut (P.roleCuts (ownerBaseRole decomp o))
      (binOfRadius (P.roleCuts (ownerBaseRole decomp o)) (scaledNormRadius D (D.boundary.owner o))) with
  | none =>
    simp only [cutToRat, q4Rat_cast]; constructor <;> linarith [Q0_gt_four]
  | some p =>
    rcases p with ⟨cn, cd⟩
    have hlo_le : (cn : ℝ) / (cd : ℝ) ≤ scaledNormRadius D (D.boundary.owner o) := hbin.2.1 cn cd hlo
    simp only [cutToRat]; push_cast; rw [q4Rat_cast, s0Rat_cast]
    exact ⟨le_max_of_le_left (by linarith [Q0_gt_four]), max_le (by linarith) (by linarith)⟩

/-- Helper: `shellKindOf decomp s = .R → s ∈ deepShellSites D` for any `s ∈ ShellSites D`. -/
theorem mem_deepShellSites_of_shellKindOf_R {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {s : Fin D.m} (hs : s ∈ ShellSites D)
    (hk : shellKindOf decomp s = .R) : s ∈ deepShellSites D := by
  by_contra hnd
  have hps : s ∈ pureShellSites D :=
    (Finset.mem_union.mp ((deepShellSites_union_pureShellSites D).1.symm ▸ hs)).resolve_left hnd
  rw [← decomp.pocket_cover] at hps
  obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
  cases h : decomp.stepKind j with
  | c0 _ => rw [h] at hjp; simp [D1StepKind.pocketSites] at hjp
  | c1 t _ _ _ _ =>
    rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
    subst hjp; rw [shellKindOf_c1 decomp h] at hk; cases hk
  | c2L a b _ _ _ _ _ _ _ =>
    rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
    rcases hjp with rfl | rfl
    · rw [(shellKindOf_c2L decomp h).1] at hk; cases hk
    · rw [(shellKindOf_c2L decomp h).2] at hk; cases hk
  | c2R a b _ _ _ _ _ _ _ =>
    rw [h] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
    rcases hjp with rfl | rfl
    · rw [(shellKindOf_c2R decomp h).1] at hk; cases hk
    · rw [(shellKindOf_c2R decomp h).2] at hk; cases hk

/-- Helper: every boundary edge `a: Fin D.B` belongs to a legal emitted step (`main` or `mid`)
and therefore its `SOO` face and boundary edge satisfy their certified shifted upper bounds. -/
theorem boundaryEdge_oracle_bounds {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert) (a : Fin D.B) :
    let P := hCert.params
    let W := buildGlobalDualWeights decomp P
    let s := boundaryEdgeApex D a
    let oL := ownerRoleOf decomp P a
    let oR := ownerRoleOf decomp P (D.boundary.next a)
    let sl := shellLabelOf decomp cert s
    let fk := D1FaceKey.soo oL oR sl
    let bk : D1BndKey := (oL, oR)
    dualFaceWeight W (boundaryEdgeFace D a) ≤ (cert.faceBounds.getD (P.faceIdx fk) 0 : ℝ) / (S : ℝ) ∧
    dualBoundaryWeight W a -
      (if ownerBaseRole decomp (D.boundary.next a) = .r2c0 then
        ((cert.muM : ℝ) / (cert.den : ℝ)) *
          (scaledNormRadius D (D.boundary.owner (D.boundary.next a)) ^ 2 / 4 -
            (7 - Q0) * scaledNormRadius D (D.boundary.owner (D.boundary.next a)) / 2)
      else 0) ≤ (cert.bndBounds.getD (P.bndIdx bk) 0 : ℝ) / (S : ℝ) := by
  intro P W s oL oR sl fk bk
  have hclean := boundaryEdgeFace_edges_of_clean D decomp.hClean a
  have hs : s ∈ ShellSites D := hclean.1
  -- Locate a legal `st ∈ physicalAllSpecSteps` containing `fk` and `bk`
  have ha_mem : a ∈ shellBoundaryEdges D s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [decomp.fan_edges s hs] at ha_mem
  obtain ⟨r, hr, ha_eq⟩ := Finset.mem_image.mp ha_mem
  rw [Finset.mem_range] at hr
  have hg1 : 1 ≤ fanDegree D s := by omega
  have hex_st : ∃ st : D1SpecStep, st.Legal cert P ∧ fk ∈ st.faceKeys ∧ bk ∈ st.bndKeys := by
    by_cases hmid : 1 ≤ r ∧ r + 1 < fanDegree D s
    · -- `a` is a middle-fan edge of `s` (`idx = r - 1 < fanDegree D s - 2`)
      let idx := r - 1
      have hidx_lt : idx < fanDegree D s - 2 := by omega
      have hidx_eq : idx + 1 = r := by omega
      let st :=
        if sl.1 = .T1 ∧ cert.gTMode = .tge3 then
          if idx = 0 then D1SpecStep.midT3First oL oR else D1SpecStep.midT3Rest oL oR
        else D1SpecStep.midFan sl oL oR
      have hst_mem : st ∈ physicalMidSteps decomp P s := by
        unfold physicalMidSteps
        rw [List.mem_map]
        refine ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
        dsimp only [st, oL, oR, sl]
        rw [hidx_eq, ha_eq]
      have hst_leg := physicalMidSteps_legal hR decomp P hMatch hs hst_mem
      have hkind_eq : sl.1 = shellKindOf decomp s := by
        unfold sl shellLabelOf; cases shellKindOf decomp s <;> split_ifs <;> rfl
      refine ⟨st, hst_leg, ?_, ?_⟩
      · dsimp only [st]
        split_ifs with hT3 h0
        · have hsl3 : sl = (.T1, 3) := by
            unfold sl shellLabelOf
            rw [hkind_eq.symm.trans hT3.1, hT3.2]; simp [Nat.min_eq_right (show 3 ≤ fanDegree D s by omega)]
          simp [D1SpecStep.faceKeys, fk, hsl3]
        · have hsl3 : sl = (.T1, 3) := by
            unfold sl shellLabelOf
            rw [hkind_eq.symm.trans hT3.1, hT3.2]; simp [Nat.min_eq_right (show 3 ≤ fanDegree D s by omega)]
          simp [D1SpecStep.faceKeys, fk, hsl3]
        · simp [D1SpecStep.faceKeys, fk]
      · dsimp only [st]; split_ifs <;> simp [D1SpecStep.bndKeys, bk]
    · -- `a` is either the first (`r = 0`) or last (`r = g - 1`) edge of `s`'s fan,
      -- absorbed into the unique main step `j` owning `s`.
      have hfc_mem : ∀ (oS oE : Fin D.B), decomp.fanStart s = oS →
          ownerStep D (fanDegree D s) oS = oE →
          fk ∈ fanChoiceFaceKeys (ownerRoleOf decomp P oS) (ownerRoleOf decomp P oE) sl
            (physicalFanChoice decomp P s) ∧
          bk ∈ fanChoiceBndKeys (ownerRoleOf decomp P oS) (ownerRoleOf decomp P oE)
            (physicalFanChoice decomp P s) := by
        intro oS oE hS hE
        have hg0 : fanDegree D s ≠ 0 := by omega
        unfold physicalFanChoice
        rw [ite_eq_right hg0]
        by_cases hg_eq1 : fanDegree D s = 1
        · rw [ite_eq_left hg_eq1]
          have hr0 : r = 0 := by omega
          have ha_oS : a = oS := by rw [← ha_eq, hr0, ownerStep_zero_eq, hS]
          have hnext_oE : D.boundary.next oS = oE := by
            rw [← hE, hg_eq1]; exact (ownerStep_succ_eq D 0 oS).symm
          simp [fanChoiceFaceKeys, fanChoiceBndKeys, fk, bk, oL, oR, ha_oS, hnext_oE]
        · rw [ite_eq_right hg_eq1]
          have hr_end : r = 0 ∨ r = fanDegree D s - 1 := by omega
          rcases hr_end with rfl | hr_last
          · have ha_oS : a = oS := by rw [← ha_eq, ownerStep_zero_eq, hS]
            have hnext1 : D.boundary.next oS = ownerStep D 1 (decomp.fanStart s) := by
              rw [← hS]; exact (ownerStep_succ_eq D 0 _).symm
            simp [fanChoiceFaceKeys, fanChoiceBndKeys, fk, bk, oL, oR, ha_oS, hnext1]
          · have ha_m2 : a = ownerStep D (fanDegree D s - 1) (decomp.fanStart s) := by
              rw [← ha_eq, hr_last]
            have hnext_oE : D.boundary.next (ownerStep D (fanDegree D s - 1) (decomp.fanStart s)) = oE := by
              rw [← ownerStep_succ_eq, show fanDegree D s - 1 + 1 = fanDegree D s by omega, hS, hE]
            simp [fanChoiceFaceKeys, fanChoiceBndKeys, fk, bk, oL, oR, ha_m2, hnext_oE]
      rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union] at hs
      rcases hs with hds | hps
      · obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (decomp.ring.ring_surj.symm ▸ hds)
        refine ⟨physicalMainStep decomp P j, physicalMainStep_legal hR decomp P hMatch j, ?_⟩
        have hre := decomp.ring_fan_end j
        have hlabR : sl = (.R, min (fanDegree D (decomp.ring.ring j)) 2) := by
          unfold sl shellLabelOf; rw [← hj_eq, shellKindOf_ring decomp j]
        have hmem := hfc_mem (decomp.fanStart (decomp.ring.ring j)) (decomp.stepKind j).entryOwner
          (by rw [hj_eq]) (by rw [← hj_eq]; exact hre)
        rw [← hj_eq] at hmem
        unfold physicalMainStep
        cases hsk : decomp.stepKind j <;> rw [hsk] at hmem <;>
          (dsimp only [D1StepKind.entryOwner] at hmem
           constructor <;> (simp only [D1SpecStep.faceKeys, D1SpecStep.bndKeys, List.mem_append, ← hlabR]; tauto))
      · rw [← decomp.pocket_cover] at hps
        obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
        refine ⟨physicalMainStep decomp P j, physicalMainStep_legal hR decomp P hMatch j, ?_⟩
        have hpf := decomp.pocket_fans j
        unfold physicalMainStep
        cases hsk : decomp.stepKind j with
        | c0 _ => rw [hsk] at hjp; simp [D1StepKind.pocketSites] at hjp
        | c1 t oL' oR' fL' fR' =>
          rw [hsk] at hjp hpf; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
          subst hjp
          have hmem := hfc_mem oL' oR' hpf.1 hpf.2
          have hlabT : sl = (.T1, (shellLabelOf decomp cert s).2) := by
            unfold sl shellLabelOf; rw [shellKindOf_c1 decomp hsk]
          simp [D1SpecStep.faceKeys, D1SpecStep.bndKeys, ← hlabT, hmem.1, hmem.2]
        | c2L x y oL' oM' oR' fSSS2 fL' fM' fR' =>
          rw [hsk] at hjp hpf; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
          rcases hjp with rfl | rfl
          · have hmem := hfc_mem oL' oM' hpf.1 hpf.2.1
            have hlabA : sl = (.A, min (fanDegree D s) 2) := by
              unfold sl shellLabelOf; rw [(shellKindOf_c2L decomp hsk).1]
            simp [D1SpecStep.faceKeys, D1SpecStep.bndKeys, ← hlabA, hmem.1, hmem.2]
          · have hmem := hfc_mem oM' oR' hpf.2.2.1 hpf.2.2.2
            have hlabB : sl = (.B, min (fanDegree D s) 2) := by
              unfold sl shellLabelOf; rw [(shellKindOf_c2L decomp hsk).2]
            simp [D1SpecStep.faceKeys, D1SpecStep.bndKeys, ← hlabB, hmem.1, hmem.2]
        | c2R x y oL' oM' oR' fSSS2 fL' fM' fR' =>
          rw [hsk] at hjp hpf; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
          rcases hjp with rfl | rfl
          · have hmem := hfc_mem oM' oR' hpf.2.2.1 hpf.2.2.2
            have hlabA : sl = (.A, min (fanDegree D s) 2) := by
              unfold sl shellLabelOf; rw [(shellKindOf_c2R decomp hsk).1]
            simp [D1SpecStep.faceKeys, D1SpecStep.bndKeys, ← hlabA, hmem.1, hmem.2]
          · have hmem := hfc_mem oL' oM' hpf.1 hpf.2.1
            have hlabB : sl = (.B, min (fanDegree D s) 2) := by
              unfold sl shellLabelOf; rw [(shellKindOf_c2R decomp hsk).2]
            simp [D1SpecStep.faceKeys, D1SpecStep.bndKeys, ← hlabB, hmem.1, hmem.2]
  obtain ⟨st, hst_leg, hfk_in, hbk_in⟩ := hex_st
  constructor
  · -- Soundness of `SOO` face bound
    have hFC := hCert.faceCert st hst_leg fk hfk_in
    have hEqW := buildGlobalDualWeights_sooFaceWeight hT decomp P a
    have hne1 : s ≠ D.boundary.owner a := fun h =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary a) (h ▸ hs)
    have hne2 : D.boundary.owner a ≠ D.boundary.owner (D.boundary.next a) :=
      D.boundary.neighbor_labels_ne (by have : 7 ≤ D.boundary.count := seven_le_boundary D; omega) a
    have hne3 : s ≠ D.boundary.owner (D.boundary.next a) := fun h =>
      Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary (D.boundary.next a)) (h ▸ hs)
    have hvs : s ∈ (boundaryEdgeFace D a).val := (boundaryEdgeApex_spec D a).1
    have hva : D.boundary.owner a ∈ (boundaryEdgeFace D a).val := boundaryEdgeFace_mem_left D a
    have hvn : D.boundary.owner (D.boundary.next a) ∈ (boundaryEdgeFace D a).val := boundaryEdgeFace_mem_right D a
    have hkind_eq : sl.1 = shellKindOf decomp s := by
      unfold sl shellLabelOf; cases shellKindOf decomp s <;> split_ifs <;> rfl
    have hSnd := hFC.sound D hT.1 (boundaryEdgeFace D a) hne1 hne2 hne3 hvs hva hvn
      (fun _ h => by simp [faceEdgeLowerCut] at h)
      (fun qr h => by
        dsimp only [faceEdgeLowerCut, fk] at h
        by_cases hR1 : sl.1 = .R
        · rw [ite_eq_left hR1, Option.some.injEq] at h; subst h
          exact ownerHalfEdgeCut_le_physical hT hR decomp P (D.boundary.next a)
            (mem_deepShellSites_of_shellKindOf_R decomp hs (hkind_eq.symm.trans hR1))
        · rw [ite_eq_right hR1] at h; cases h)
      (fun qr h => by
        dsimp only [faceEdgeLowerCut, fk] at h
        by_cases hR1 : sl.1 = .R
        · rw [ite_eq_left hR1, Option.some.injEq] at h; subst h
          rw [length_vsub_swap]
          exact ownerHalfEdgeCut_le_physical hT hR decomp P a
            (mem_deepShellSites_of_shellKindOf_R decomp hs (hkind_eq.symm.trans hR1))
        · rw [ite_eq_right hR1] at h; cases h)
      (fun _ h => by simp [faceE0CapSq, fk] at h)
    rw [hEqW]
    simpa [faceIsEqm, fk] using hSnd
  · -- Soundness of boundary-edge bound
    have hBC := hCert.bndCert st hst_leg bk hbk_in
    have hEqB := buildGlobalDualWeights_boundaryWeight decomp P a
    let bL := binOfRadius (P.roleCuts (ownerBaseRole decomp a)) (scaledNormRadius D (D.boundary.owner a))
    let bR := binOfRadius (P.roleCuts (ownerBaseRole decomp (D.boundary.next a)))
      (scaledNormRadius D (D.boundary.owner (D.boundary.next a)))
    have hbinL := binOfRadius_bounds (P.roleCuts (ownerBaseRole decomp a)) (scaledNormRadius D (D.boundary.owner a))
    have hbinR := binOfRadius_bounds (P.roleCuts (ownerBaseRole decomp (D.boundary.next a)))
      (scaledNormRadius D (D.boundary.owner (D.boundary.next a)))
    have hSnd := hBC.sound D hT.1 a
      (fun c h => by
        change cutToRat (roleLoCut (P.roleCuts (ownerBaseRole decomp a)) bL) = some c at h
        cases hlo : roleLoCut (P.roleCuts (ownerBaseRole decomp a)) bL with
        | none => rw [hlo] at h; cases h
        | some p => rcases p with ⟨cn, cd⟩; rw [hlo] at h; simp only [cutToRat, Option.some.injEq] at h; subst h; push_cast; exact hbinL.2.1 cn cd hlo)
      (fun c h => by
        change cutToRat (roleHiCut (P.roleCuts (ownerBaseRole decomp a)) bL) = some c at h
        cases hhi : roleHiCut (P.roleCuts (ownerBaseRole decomp a)) bL with
        | none => rw [hhi] at h; cases h
        | some p => rcases p with ⟨cn, cd⟩; rw [hhi] at h; simp only [cutToRat, Option.some.injEq] at h; subst h; push_cast; exact hbinL.2.2 cn cd hhi)
      (fun c h => by
        change cutToRat (roleLoCut (P.roleCuts (ownerBaseRole decomp (D.boundary.next a))) bR) = some c at h
        cases hlo : roleLoCut (P.roleCuts (ownerBaseRole decomp (D.boundary.next a))) bR with
        | none => rw [hlo] at h; cases h
        | some p => rcases p with ⟨cn, cd⟩; rw [hlo] at h; simp only [cutToRat, Option.some.injEq] at h; subst h; push_cast; exact hbinR.2.1 cn cd hlo)
      (fun c h => by
        change cutToRat (roleHiCut (P.roleCuts (ownerBaseRole decomp (D.boundary.next a))) bR) = some c at h
        cases hhi : roleHiCut (P.roleCuts (ownerBaseRole decomp (D.boundary.next a))) bR with
        | none => rw [hhi] at h; cases h
        | some p => rcases p with ⟨cn, cd⟩; rw [hhi] at h; simp only [cutToRat, Option.some.injEq] at h; subst h; push_cast; exact hbinR.2.2 cn cd hhi)
    rw [hEqB]
    dsimp only [bk, oL, oR, ownerRoleOf, P] at hSnd ⊢
    by_cases hr : ownerBaseRole decomp (D.boundary.next a) = .r2c0 <;>
      simp only [hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_div, Rat.cast_intCast] at hSnd ⊢ <;>
      exact hSnd

/-- Private helper: shifted `ZSS` oracle bound on `decomp.ring.ringFaces j`. -/
private theorem stepFaces_zss_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert)
    (j : Fin decomp.ring.k) (ek : D1SSEdgeKind)
    (hek : ek = match decomp.stepKind j with
      | .c0 _ => .c0 | .c1 _ _ _ _ _ => .c1 | .c2L _ _ _ _ _ _ _ _ _ => .c2 | .c2R _ _ _ _ _ _ _ _ _ => .c2)
    (hfk : D1FaceKey.zss ek (min (fanDegree D (decomp.ring.ring j)) 2)
        (min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2) ∈
      (physicalMainStep decomp hCert.params j).faceKeys)
    (hcap : ∀ c : ℚ, faceE0CapSq hCert.params.roleCuts
        (.zss ek (min (fanDegree D (decomp.ring.ring j)) 2)
          (min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2)) = some c →
      (length (vsub (scaledCenter D (decomp.ring.ring j))
        (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j)))) / (2 * upperRadius)) ^ 2 ≤ (c : ℝ)) :
    dualFaceWeight (buildGlobalDualWeights decomp hCert.params) (decomp.ring.ringFaces j).val ≤
      (cert.faceBounds.getD (hCert.params.faceIdx
        (.zss ek (min (fanDegree D (decomp.ring.ring j)) 2)
          (min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2))) 0 : ℝ) / (S : ℝ) := by
  let P := hCert.params
  let uL := decomp.ring.ring j
  let uR := decomp.ring.ring (finRotate decomp.ring.k j)
  have huL_sh := decomp.ring.ring_mem_shell j
  have huR_sh := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have hne_v0L : decomp.ring.v0 ≠ uL := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huL_sh (by dsimp only [uL] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hne_v0R : decomp.ring.v0 ≠ uR := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huR_sh (by dsimp only [uR] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hne_LR : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hZ_v := positiveTriangle_of_directedEdges_eq D (decomp.ring.ringFaces j).val
    hne_v0L hne_LR hne_v0R (decomp.ring.ringFace_edges j)
  have hFC := hCert.faceCert _ (physicalMainStep_legal hR decomp P hMatch j) _ hfk
  have hEq := buildGlobalDualWeights_zssFaceWeight hT decomp P j
  dsimp only at hEq
  rw [← hek] at hEq
  have hSnd := hFC.sound D hT.1 (decomp.ring.ringFaces j).val hne_v0L hne_LR hne_v0R
    hZ_v.1 hZ_v.2.1 hZ_v.2.2.1
    (fun _ h => by simp [faceEdgeLowerCut] at h)
    (fun qr h => by
      simp only [faceEdgeLowerCut, Option.some.injEq] at h; subst h
      rw [q4Rat_cast]
      exact ⟨by linarith [Q0_gt_four], (scaled_Z_to_R_halfEdge_gt_q4 D hT hR.2.1 decomp.ring.v0_mem_deep huR_sh).le⟩)
    (fun qr h => by
      simp only [faceEdgeLowerCut, Option.some.injEq] at h; subst h
      rw [q4Rat_cast, length_vsub_swap]
      exact ⟨by linarith [Q0_gt_four], (scaled_Z_to_R_halfEdge_gt_q4 D hT hR.2.1 decomp.ring.v0_mem_deep huL_sh).le⟩)
    hcap
  simp only [faceIsEqm, Bool.false_eq_true, ↓reduceIte, sub_zero] at hSnd
  dsimp only [uL, uR, P] at hSnd ⊢
  rw [hEq]; exact hSnd

/-- Private helper: shifted `SSO` oracle bound on any pocket `SSO` face of step `j`. -/
private theorem stepFaces_sso_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert)
    (j : Fin decomp.ring.k) (f : D.Face) (o : Fin D.B) (sL sR : Fin D.m)
    (hsL : sL ∈ ShellSites D) (hsR : sR ∈ ShellSites D) (hne_s : sL ≠ sR)
    (ek : D1SSEdgeKind) (eqmF : Bool)
    (hEdges : directedEdges (positiveTriangle f) =
      {(sR, sL), (sL, D.boundary.owner o), (D.boundary.owner o, sR)})
    (hlx : (buildGlobalDualWeights decomp hCert.params).lx (sL, sR) = (hCert.params.lSS ek : ℝ) / (cert.den : ℝ))
    (hle : (buildGlobalDualWeights decomp hCert.params).le (sL, sR) = (hCert.params.mSS ek : ℝ) / (cert.den : ℝ))
    (hfk : D1FaceKey.sso (ownerRoleOf decomp hCert.params o) ek eqmF
        (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR) ∈
      (physicalMainStep decomp hCert.params j).faceKeys)
    (hcap : ∀ c : ℚ, faceE0CapSq hCert.params.roleCuts
        (.sso (ownerRoleOf decomp hCert.params o) ek eqmF
          (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR)) = some c →
      (length (vsub (scaledCenter D sL) (scaledCenter D sR)) / (2 * upperRadius)) ^ 2 ≤ (c : ℝ)) :
    dualFaceWeight (buildGlobalDualWeights decomp hCert.params) f -
      (if faceIsEqm (.sso (ownerRoleOf decomp hCert.params o) ek eqmF
          (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR)) then
        ((cert.muM : ℝ) / (cert.den : ℝ)) * (sqDist (scaledCenter D sL) (scaledCenter D sR) / (4 * upperRadius ^ 2)) else 0) ≤
      (cert.faceBounds.getD (hCert.params.faceIdx
        (.sso (ownerRoleOf decomp hCert.params o) ek eqmF
          (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR))) 0 : ℝ) / (S : ℝ) := by
  let P := hCert.params
  let fk := D1FaceKey.sso (ownerRoleOf decomp P o) ek eqmF (shellLabelOf decomp cert sL) (shellLabelOf decomp cert sR)
  have hFC := hCert.faceCert _ (physicalMainStep_legal hR decomp P hMatch j) fk hfk
  have hEq := buildGlobalDualWeights_ssoFaceWeight hT decomp P f o hsL hsR hne_s ek eqmF hEdges hlx hle
  have hne1 : D.boundary.owner o ≠ sL := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ hsL)
  have hne3 : D.boundary.owner o ≠ sR := fun h =>
    Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ hsR)
  have hE' : directedEdges (positiveTriangle f) =
      {(D.boundary.owner o, sR), (sR, sL), (sL, D.boundary.owner o)} := by
    rw [hEdges]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hfv := positiveTriangle_of_directedEdges_eq D f hne3 hne_s.symm hne1 hE'
  have hkindL : (shellLabelOf decomp cert sL).1 = shellKindOf decomp sL := by
    unfold shellLabelOf; cases shellKindOf decomp sL <;> split_ifs <;> rfl
  have hkindR : (shellLabelOf decomp cert sR).1 = shellKindOf decomp sR := by
    unfold shellLabelOf; cases shellKindOf decomp sR <;> split_ifs <;> rfl
  have hSnd := hFC.sound D hT.1 f hne1 hne_s hne3 hfv.1 hfv.2.2.1 hfv.2.1
    (fun _ h => by simp [faceEdgeLowerCut] at h)
    (fun qr h => by
      dsimp only [faceEdgeLowerCut, fk] at h
      by_cases hR1 : (shellLabelOf decomp cert sR).1 = .R
      · rw [ite_eq_left hR1, Option.some.injEq] at h; subst h
        rw [length_vsub_swap]
        exact ownerHalfEdgeCut_le_physical hT hR decomp P o
          (mem_deepShellSites_of_shellKindOf_R decomp hsR (hkindR.symm.trans hR1))
      · rw [ite_eq_right hR1] at h; cases h)
    (fun qr h => by
      dsimp only [faceEdgeLowerCut, fk] at h
      by_cases hR1 : (shellLabelOf decomp cert sL).1 = .R
      · rw [ite_eq_left hR1, Option.some.injEq] at h; subst h
        exact ownerHalfEdgeCut_le_physical hT hR decomp P o
          (mem_deepShellSites_of_shellKindOf_R decomp hsL (hkindL.symm.trans hR1))
      · rw [ite_eq_right hR1] at h; cases h)
    hcap
  simp only [Rat.cast_div, Rat.cast_intCast] at hSnd
  dsimp only [P, fk] at hSnd ⊢
  rw [hEq]; exact hSnd

/-- Private helper: shifted `SSS` oracle bound on any pocket `SSS` face of step `j`. -/
private theorem stepFaces_sss_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert)
    (j : Fin decomp.ring.k) (f : D.Face) (v0 v1 v2 : Fin D.m)
    (h01 : v0 ≠ v1) (h12 : v1 ≠ v2) (h02 : v0 ≠ v2)
    (hv0 : v0 ∈ f.val) (hv1 : v1 ∈ f.val) (hv2 : v2 ∈ f.val)
    (fk : D1FaceKey) (hfk : fk ∈ (physicalMainStep decomp hCert.params j).faceKeys)
    (hEq : dualFaceWeight (buildGlobalDualWeights decomp hCert.params) f =
      physicalTriangleWeight (hCert.params.baseFaceSpec fk)
        (scaledCenter D v0) (scaledCenter D v1) (scaledCenter D v2))
    (hq1 : faceEdgeLowerCut hCert.params.roleCuts fk 1 = none)
    (hq2 : faceEdgeLowerCut hCert.params.roleCuts fk 2 = none)
    (hcap : faceE0CapSq hCert.params.roleCuts fk = none) (heqmF : faceIsEqm fk = false) :
    dualFaceWeight (buildGlobalDualWeights decomp hCert.params) f ≤
      (cert.faceBounds.getD (hCert.params.faceIdx fk) 0 : ℝ) / (S : ℝ) := by
  have hFC := hCert.faceCert _ (physicalMainStep_legal hR decomp hCert.params hMatch j) fk hfk
  have hSnd := hFC.sound D hT.1 f h01 h12 h02 hv0 hv1 hv2
    (fun _ h => by simp [faceEdgeLowerCut] at h)
    (fun _ h => by rw [hq1] at h; cases h)
    (fun _ h => by rw [hq2] at h; cases h)
    (fun _ h => by rw [hcap] at h; cases h)
  rw [hEq]; simpa [heqmF] using hSnd

/-- Helper: every inner-ring `ZSS`, `SSS`, and `SSO` face of step `j` satisfies its
certified shifted upper bound (with `eqm` edge-0 shift on active `2c0` `SSO` faces). -/
theorem stepFaces_oracle_bounds {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert)
    (j : Fin decomp.ring.k) :
    let P := hCert.params
    let W := buildGlobalDualWeights decomp P
    let fVal : Nat → ℝ := fun idx => (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
    let uL := decomp.ring.ring j
    let uR := decomp.ring.ring (finRotate decomp.ring.k j)
    let gL := min (fanDegree D uL) 2
    let gR := min (fanDegree D uR) 2
    let eqm := match decomp.stepKind j with | .c0 _ => decide (1 ≤ gL ∧ 1 ≤ gR) | _ => false
    dualFaceWeight W (decomp.ring.ringFaces j).val +
      (∑ f ∈ (decomp.stepKind j).sssSet (decomp.ring.outerRingFace j), dualFaceWeight W f) +
      (∑ f ∈ (decomp.stepKind j).ssoSet (decomp.ring.outerRingFace j), dualFaceWeight W f) -
      (if eqm then ((cert.muM : ℝ) / (cert.den : ℝ)) *
        (sqDist (scaledCenter D uL) (scaledCenter D uR) / (4 * upperRadius ^ 2)) else 0) ≤
      ((match decomp.stepKind j with
        | .c0 o => [D1FaceKey.zss .c0 gL gR,
            .sso (ownerRoleOf decomp P o) .c0 eqm (.R, gL) (.R, gR)]
        | .c1 t oL oR _ _ =>
            let gT := (shellLabelOf decomp cert t).2
            [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
             .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
             .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
        | .c2L a b oL oM oR _ _ _ _ =>
            let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
            [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
             .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
             .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
             .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
        | .c2R a b oL oM oR _ _ _ _ =>
            let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
            [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
             .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
             .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
             .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
        fun fk => fVal (P.faceIdx fk)).sum := by
  intro P W fVal uL uR gL gR eqm
  have huL_sh := decomp.ring.ring_mem_shell j
  have huR_sh := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
  have huL_ds := decomp.ring.ring_mem_deepShell j
  have huR_ds := decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)
  have hne_v0L : decomp.ring.v0 ≠ uL := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huL_sh (by dsimp only [uL] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hne_v0R : decomp.ring.v0 ≠ uR := fun h =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) huR_sh (by dsimp only [uR] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
  have hne_LR : uL ≠ uR :=
    decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
  have hZ_v := positiveTriangle_of_directedEdges_eq D (decomp.ring.ringFaces j).val
    hne_v0L hne_LR hne_v0R (decomp.ring.ringFace_edges j)
  have hv := decomp.step_valid j
  have hdisj := (deepShellSites_union_pureShellSites D).2
  have hslL : shellLabelOf decomp cert uL = (.R, gL) := by unfold shellLabelOf; dsimp only [uL, gL]; rw [shellKindOf_ring decomp j]
  have hslR : shellLabelOf decomp cert uR = (.R, gR) := by unfold shellLabelOf; dsimp only [uR, gR]; rw [shellKindOf_ring decomp (finRotate decomp.ring.k j)]
  cases hsk : decomp.stepKind j with
  | c0 o =>
    rw [hsk] at hv
    have hfk_eq : (physicalMainStep decomp P j).faceKeys =
        [D1FaceKey.zss .c0 gL gR, .sso (ownerRoleOf decomp P o) .c0 eqm (.R, gL) (.R, gR)] ++
          fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart uL)) (ownerRoleOf decomp P o) (.R, gL)
            (physicalFanChoice decomp P uL) := by
      dsimp only [physicalMainStep, eqm, uL, uR, gL, gR]; rw [hsk]; rfl
    have hE_o : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
        {(uR, uL), (uL, D.boundary.owner o), (D.boundary.owner o, uR)} := by
      rw [decomp.ring.outerRingFace_edges j, hv]
    have hO_v : D.boundary.owner o ∈ (decomp.ring.outerRingFace j).val ∧
        uL ∈ (decomp.ring.outerRingFace j).val ∧ uR ∈ (decomp.ring.outerRingFace j).val := by
      have hne1 : D.boundary.owner o ≠ uL := fun h => Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ huL_sh)
      have hne3 : D.boundary.owner o ≠ uR := fun h => Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ huR_sh)
      have hE' : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
          {(D.boundary.owner o, uR), (uR, uL), (uL, D.boundary.owner o)} := by
        rw [hE_o]; ext e; dsimp only [uL, uR]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
      have hp := positiveTriangle_of_directedEdges_eq D _ hne3 hne_LR.symm hne1 hE'
      exact ⟨hp.1, hp.2.2.1, hp.2.1⟩
    have hdiam := scaled_c0_diamond_bounds D hT hR.2.1 decomp.ring.v0_mem_deep
      o (decomp.ring.ringFaces j).val (decomp.ring.outerRingFace j)
      hZ_v.1 hZ_v.2.1 hZ_v.2.2.1 hO_v.1 hO_v.2.1 hO_v.2.2
    have hZ := stepFaces_zss_bound hT hR decomp hMatch hCert j .c0 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (by simp [gL, gR, uL, uR]))
      (fun c hc => by
        simp only [faceE0CapSq, Option.some.injEq] at hc; subst hc
        have hM0 : Q0 - 1 ≤ scaledNormRadius D (D.boundary.owner o) := (lemma_B1_radial_band D hT.1 o).1.le
        have hle := hdiam.2.2.2.2 (Q0 - 4) (by linarith [Q0_gt_four]) (by linarith)
        push_cast; rw [q4Rat_cast]; exact hle)
    have hlx_c0 : W.lx (uL, uR) = (P.lSS .c0 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh huR_sh, stepSSFlux_sum_ringEdge, hsk]
    have hle_c0 : W.le (uL, uR) = (P.mSS .c0 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh huR_sh, stepSSFlux_sum_ringEdge, hsk]
    have hSSO := stepFaces_sso_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) o uL uR
      huL_sh huR_sh hne_LR .c0 eqm hE_o hlx_c0 hle_c0
      (by rw [hslL, hslR, hfk_eq]; exact List.mem_append_left _ (by simp [P]))
      (fun c hc => by
        simp only [faceE0CapSq, Option.some.injEq] at hc; subst hc
        have hcut := ownerHalfEdgeCut_le_diamond hT decomp P o
        have hle := hdiam.2.2.2.2 _ hcut.1 hcut.2
        push_cast; exact hle)
    rw [hslL, hslR] at hSSO
    have heqm_eq : faceIsEqm (.sso (ownerRoleOf decomp P o) .c0 eqm (.R, gL) (.R, gR)) = eqm := by
      cases eqm <;> rfl
    rw [heqm_eq] at hSSO
    simp only [D1StepKind.sssSet, D1StepKind.ssoSet, Finset.sum_empty, Finset.sum_singleton,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [W, fVal, uL, uR, gL, gR, P] at hZ hSSO ⊢
    linarith [hZ, hSSO]
  | c1 t oL oR fL fR =>
    rw [hsk] at hv
    have ht_sh : t ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hne_uLt : uL ≠ t := fun h => Finset.disjoint_left.mp hdisj huL_ds (by dsimp only [uL] at h; rw [h]; exact hv.1)
    have hne_uRt : uR ≠ t := fun h => Finset.disjoint_left.mp hdisj huR_ds (by dsimp only [uR] at h; rw [h]; exact hv.1)
    have hslT : shellLabelOf decomp cert t = (.T1, (shellLabelOf decomp cert t).2) := by
      unfold shellLabelOf; rw [shellKindOf_c1 decomp hsk]
    have hfk_eq : (physicalMainStep decomp P j).faceKeys =
        [D1FaceKey.zss .c1 gL gR, .sss1 gL gR (shellLabelOf decomp cert t).2,
         .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, (shellLabelOf decomp cert t).2),
         .sso (ownerRoleOf decomp P oR) .e1 false (.T1, (shellLabelOf decomp cert t).2) (.R, gR)] ++
          fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart uL)) (ownerRoleOf decomp P oL) (.R, gL)
            (physicalFanChoice decomp P uL) ++
          fanChoiceFaceKeys (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oR)
            (.T1, (shellLabelOf decomp cert t).2) (physicalFanChoice decomp P t) := by
      dsimp only [physicalMainStep, uL, uR, gL, gR]; rw [hsk]; rfl
    have hZ := stepFaces_zss_bound hT hR decomp hMatch hCert j .c1 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR])))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hE_sss : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
        {(uL, t), (t, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV_sss := positiveTriangle_of_directedEdges_eq D _ hne_uLt hne_uRt.symm hne_LR hE_sss
    have hSSS := stepFaces_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR t
      hne_LR hne_uRt hne_uLt hV_sss.1 hV_sss.2.2.1 hV_sss.2.1 (.sss1 gL gR (shellLabelOf decomp cert t).2)
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [P])))
      (buildGlobalDualWeights_sss1FaceWeight hT decomp hCert.params hsk) rfl rfl rfl rfl
    have hlx_L : W.lx (uL, t) = (P.lSS .e1 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ht_sh, (stepSSFlux_sum_c1_edges decomp _ hsk).1]
    have hle_L : W.le (uL, t) = (P.mSS .e1 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ht_sh, (stepSSFlux_sum_c1_edges decomp _ hsk).1]
    have hlx_R : W.lx (t, uR) = (P.lSS .e1 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ht_sh huR_sh, (stepSSFlux_sum_c1_edges decomp _ hsk).2]
    have hle_R : W.le (t, uR) = (P.mSS .e1 : ℝ) / (cert.den : ℝ) := by
      dsimp only [W, buildGlobalDualWeights]
      rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ht_sh huR_sh, (stepSSFlux_sum_c1_edges decomp _ hsk).2]
    have hSSO_L := stepFaces_sso_bound hT hR decomp hMatch hCert j fL oL uL t huL_sh ht_sh hne_uLt .e1 false
      hv.2.2.2.1 hlx_L hle_L
      (by rw [hslL, hslT, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [P])))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_sso_bound hT hR decomp hMatch hCert j fR oR t uR ht_sh huR_sh hne_uRt.symm .e1 false
      hv.2.2.2.2.1 hlx_R hle_R
      (by rw [hslR, hslT, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [P])))
      (fun _ h => by simp [faceE0CapSq] at h)
    rw [hslL, hslT] at hSSO_L; rw [hslR, hslT] at hSSO_R
    simp only [faceIsEqm, Bool.false_eq_true, ↓reduceIte, sub_zero] at hSSO_L hSSO_R
    have heqmF : eqm = false := by simp [eqm, hsk]
    simp only [D1StepKind.sssSet, D1StepKind.ssoSet, Finset.sum_singleton,
      Finset.sum_pair hv.2.2.2.2.2.2.2.2, heqmF, Bool.false_eq_true, ↓reduceIte, sub_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [W, fVal, uL, uR, gL, gR, P] at hZ hSSS hSSO_L hSSO_R ⊢
    linarith [hZ, hSSS, hSSO_L, hSSO_R]
  | c2L a b oL oM oR fSSS2 fL fM fR =>
    rw [hsk] at hv
    have ha_sh : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hb_sh : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
    have hne_uLa : uL ≠ a := fun h => Finset.disjoint_left.mp hdisj huL_ds (by dsimp only [uL] at h; rw [h]; exact hv.1)
    have hne_uLb : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj huL_ds (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
    have hne_uRb : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj huR_ds (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
    have hab : a ≠ b := hv.2.2.1
    have hslA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).1]
    have hslB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).2]
    have hfk_eq : (physicalMainStep decomp P j).faceKeys =
        [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR (min (fanDegree D b) 2),
         .sss2bL gL (min (fanDegree D b) 2) (min (fanDegree D a) 2),
         .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, min (fanDegree D a) 2),
         .sso (ownerRoleOf decomp P oM) .AB false (.A, min (fanDegree D a) 2) (.B, min (fanDegree D b) 2),
         .sso (ownerRoleOf decomp P oR) .RBo false (.B, min (fanDegree D b) 2) (.R, gR)] ++
          fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart uL)) (ownerRoleOf decomp P oL) (.R, gL)
            (physicalFanChoice decomp P uL) ++
          fanChoiceFaceKeys (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oM)
            (.A, min (fanDegree D a) 2) (physicalFanChoice decomp P a) ++
          fanChoiceFaceKeys (ownerRoleOf decomp P oM) (ownerRoleOf decomp P oR)
            (.B, min (fanDegree D b) 2) (physicalFanChoice decomp P b) := by
      dsimp only [physicalMainStep, uL, uR, gL, gR]; rw [hsk]; rfl
    have hZ := stepFaces_zss_bound hT hR decomp hMatch hCert j .c2 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR]))))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hSSSw := buildGlobalDualWeights_sss2LFaceWeights hT decomp hCert.params hsk
    have hE1 : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) = {(uL, b), (b, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV1 := positiveTriangle_of_directedEdges_eq D _ hne_uLb hne_uRb.symm hne_LR hE1
    have hSSS1 := stepFaces_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR b
      hne_LR hne_uRb hne_uLb hV1.1 hV1.2.2.1 hV1.2.1 (.sss2aL gL gR (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.1 rfl rfl rfl rfl
    have hE2 : directedEdges (positiveTriangle fSSS2) = {(uL, a), (a, b), (b, uL)} := by
      rw [hv.2.2.2.2.2.1]; ext e; dsimp only [uL]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV2 := positiveTriangle_of_directedEdges_eq D _ hne_uLa hab hne_uLb hE2
    have hSSS2 := stepFaces_sss_bound hT hR decomp hMatch hCert j fSSS2 uL b a hne_uLb hab.symm hne_uLa
      hV2.1 hV2.2.2.1 hV2.2.1 (.sss2bL gL (min (fanDegree D b) 2) (min (fanDegree D a) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.2 rfl rfl rfl rfl
    have hSSO_L := stepFaces_sso_bound hT hR decomp hMatch hCert j fL oL uL a huL_sh ha_sh hne_uLa .RA false hv.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ha_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ha_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).1])
      (by rw [hslL, hslA, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_M := stepFaces_sso_bound hT hR decomp hMatch hCert j fM oM a b ha_sh hb_sh hab .AB false hv.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh hb_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh hb_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.1])
      (by rw [hslA, hslB, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_sso_bound hT hR decomp hMatch hCert j fR oR b uR hb_sh huR_sh hne_uRb.symm .RBo false hv.2.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh huR_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.2.2])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh huR_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.2.2])
      (by rw [hslB, hslR, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    rw [hslL, hslA] at hSSO_L; rw [hslA, hslB] at hSSO_M; rw [hslB, hslR] at hSSO_R
    simp only [faceIsEqm, Bool.false_eq_true, ↓reduceIte, sub_zero] at hSSO_L hSSO_M hSSO_R
    have hdist_sss := hv.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_LM := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_MR := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_LR := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hsum_sso : (∑ f ∈ ({fL, fM, fR} : Finset D.Face), dualFaceWeight W f) =
        dualFaceWeight W fL + dualFaceWeight W fM + dualFaceWeight W fR := by
      rw [Finset.sum_insert (by simp [hdist_LM, hdist_LR]), Finset.sum_pair hdist_MR]; ring
    have heqmF : eqm = false := by simp [eqm, hsk]
    simp only [D1StepKind.sssSet, D1StepKind.ssoSet, Finset.sum_pair hdist_sss, hsum_sso,
      heqmF, Bool.false_eq_true, ↓reduceIte, sub_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [W, fVal, uL, uR, gL, gR, P] at hZ hSSS1 hSSS2 hSSO_L hSSO_M hSSO_R ⊢
    linarith [hZ, hSSS1, hSSS2, hSSO_L, hSSO_M, hSSO_R]
  | c2R a b oL oM oR fSSS2 fL fM fR =>
    rw [hsk] at hv
    have ha_sh : a ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.1
    have hb_sh : b ∈ ShellSites D := (deepShellSites_union_pureShellSites D).1 ▸ Finset.mem_union_right _ hv.2.1
    have hne_uRa : uR ≠ a := fun h => Finset.disjoint_left.mp hdisj huR_ds (by dsimp only [uR] at h; rw [h]; exact hv.1)
    have hne_uLb : uL ≠ b := fun h => Finset.disjoint_left.mp hdisj huL_ds (by dsimp only [uL] at h; rw [h]; exact hv.2.1)
    have hne_uRb : uR ≠ b := fun h => Finset.disjoint_left.mp hdisj huR_ds (by dsimp only [uR] at h; rw [h]; exact hv.2.1)
    have hab : a ≠ b := hv.2.2.1
    have hslA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).1]
    have hslB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).2]
    have hfk_eq : (physicalMainStep decomp P j).faceKeys =
        [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR (min (fanDegree D b) 2),
         .sss2bR gR (min (fanDegree D a) 2) (min (fanDegree D b) 2),
         .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, min (fanDegree D b) 2),
         .sso (ownerRoleOf decomp P oM) .AB false (.B, min (fanDegree D b) 2) (.A, min (fanDegree D a) 2),
         .sso (ownerRoleOf decomp P oR) .RA false (.A, min (fanDegree D a) 2) (.R, gR)] ++
          fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart uL)) (ownerRoleOf decomp P oL) (.R, gL)
            (physicalFanChoice decomp P uL) ++
          fanChoiceFaceKeys (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oM)
            (.B, min (fanDegree D b) 2) (physicalFanChoice decomp P b) ++
          fanChoiceFaceKeys (ownerRoleOf decomp P oM) (ownerRoleOf decomp P oR)
            (.A, min (fanDegree D a) 2) (physicalFanChoice decomp P a) := by
      dsimp only [physicalMainStep, uL, uR, gL, gR]; rw [hsk]; rfl
    have hZ := stepFaces_zss_bound hT hR decomp hMatch hCert j .c2 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR]))))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hSSSw := buildGlobalDualWeights_sss2RFaceWeights hT decomp hCert.params hsk
    have hE1 : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) = {(uL, b), (b, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV1 := positiveTriangle_of_directedEdges_eq D _ hne_uLb hne_uRb.symm hne_LR hE1
    have hSSS1 := stepFaces_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR b
      hne_LR hne_uRb hne_uLb hV1.1 hV1.2.2.1 hV1.2.1 (.sss2aR gL gR (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.1 rfl rfl rfl rfl
    have hE2 : directedEdges (positiveTriangle fSSS2) = {(uR, b), (b, a), (a, uR)} := hv.2.2.2.2.2.1
    have hV2 := positiveTriangle_of_directedEdges_eq D _ hne_uRb hab.symm hne_uRa hE2
    have hSSS2 := stepFaces_sss_bound hT hR decomp hMatch hCert j fSSS2 uR a b hne_uRa hab hne_uRb
      hV2.1 hV2.2.2.1 hV2.2.1 (.sss2bR gR (min (fanDegree D a) 2) (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.2 rfl rfl rfl rfl
    have hSSO_L := stepFaces_sso_bound hT hR decomp hMatch hCert j fL oL uL b huL_sh hb_sh hne_uLb .RBo false hv.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh hb_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh hb_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).1])
      (by rw [hslL, hslB, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_M := stepFaces_sso_bound hT hR decomp hMatch hCert j fM oM b a hb_sh ha_sh hab.symm .AB false hv.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh ha_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh ha_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.1])
      (by rw [hslB, hslA, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_sso_bound hT hR decomp hMatch hCert j fR oR a uR ha_sh huR_sh hne_uRa.symm .RA false hv.2.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh huR_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.2.2])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh huR_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.2.2])
      (by rw [hslA, hslR, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    rw [hslL, hslB] at hSSO_L; rw [hslB, hslA] at hSSO_M; rw [hslA, hslR] at hSSO_R
    simp only [faceIsEqm, Bool.false_eq_true, ↓reduceIte, sub_zero] at hSSO_L hSSO_M hSSO_R
    have hdist_sss := hv.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_LM := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_MR := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdist_LR := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hsum_sso : (∑ f ∈ ({fL, fM, fR} : Finset D.Face), dualFaceWeight W f) =
        dualFaceWeight W fL + dualFaceWeight W fM + dualFaceWeight W fR := by
      rw [Finset.sum_insert (by simp [hdist_LM, hdist_LR]), Finset.sum_pair hdist_MR]; ring
    have heqmF : eqm = false := by simp [eqm, hsk]
    simp only [D1StepKind.sssSet, D1StepKind.ssoSet, Finset.sum_pair hdist_sss, hsum_sso,
      heqmF, Bool.false_eq_true, ↓reduceIte, sub_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    dsimp only [W, fVal, uL, uR, gL, gR, P] at hZ hSSS1 hSSS2 hSSO_L hSSO_M hSSO_R ⊢
    linarith [hZ, hSSS1, hSSS2, hSSO_L, hSSO_M, hSSO_R]

/-- Elementary finite telescoping sum over `List.range m`. -/
theorem sum_range_sub (f : ℕ → ℝ) (m : ℕ) :
    ((List.range m).map fun r => f (r + 1) - f r).sum = f m - f 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton]
    ring

/-- Exact per-shell-site fan accounting: for every `s ∈ ShellSites D` with `fanStart s = oL`
and `ownerStep D (fanDegree D s) oL = oR`:
1. The absorbed `SOO` faces + middle-fan `SOO` faces sum over exactly `shellBoundaryEdges D s`.
2. The absorbed boundary edges + middle-fan boundary edges sum over exactly `shellBoundaryEdges D s`.
3. Total `mu_B` weight = `-fanDegree D s * (cert.muB / cert.denPi)`.
4. Total `PiS` / `PiTi` / `PiTo` fan potentials telescope identically to `0`. -/
theorem shell_fan_accounting {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert} (P : D1DualParams cert)
    (hMatch : MatchesD1Row decomp cert) {s : Fin D.m} (hs : s ∈ ShellSites D)
    {oL oR : Fin D.B} (hStart : decomp.fanStart s = oL)
    (hEnd : ownerStep D (fanDegree D s) oL = oR)
    (fVal bVal : Nat → ℝ) :
    let sl := shellLabelOf decomp cert s
    let fc := physicalFanChoice decomp P s
    let mids := physicalMidSteps decomp P s
    ((fanChoiceFaceKeys (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oR) sl fc).map
        fun fk => fVal (P.faceIdx fk)).sum +
      (mids.map fun st => (st.faceKeys.map fun fk => fVal (P.faceIdx fk)).sum).sum =
      ∑ a ∈ shellBoundaryEdges D s,
        fVal (P.faceIdx (.soo (ownerRoleOf decomp P a) (ownerRoleOf decomp P (D.boundary.next a)) sl)) ∧
    ((fanChoiceBndKeys (ownerRoleOf decomp P oL) (ownerRoleOf decomp P oR) fc).map
        fun bk => bVal (P.bndIdx bk)).sum +
      (mids.map fun st => (st.bndKeys.map fun bk => bVal (P.bndIdx bk)).sum).sum =
      ∑ a ∈ shellBoundaryEdges D s,
        bVal (P.bndIdx (ownerRoleOf decomp P a, ownerRoleOf decomp P (D.boundary.next a))) ∧
    ((-fanChoiceEdgeCount fc : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ)) +
      evalScaledFracs cert.denPi (fanChoicePiTerms P sl fc) +
      (mids.map fun st => evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum) =
      -((fanDegree D s : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ))) := by
  intro sl fc mids
  have hinj_range : Set.InjOn (fun r => ownerStep D r oL) ↑(Finset.range (fanDegree D s)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hleB : fanDegree D s ≤ D.B := by
      have h1 := fanDegree_sum_add_ooo_eq_B D
      have h2 := Finset.single_le_sum (f := fanDegree D) (fun _ _ => Nat.zero_le _) hs
      omega
    exact ownerStep_inj_lt_B D oL (by omega) (by omega) heq
  have hsum_edges (F : Fin D.B → ℝ) :
      (∑ a ∈ shellBoundaryEdges D s, F a) =
      ((List.range (fanDegree D s)).map fun r => F (ownerStep D r oL)).sum := by
    rw [decomp.fan_edges s hs, hStart, Finset.sum_image hinj_range]
    have hnd : (List.range (fanDegree D s)).Nodup := List.nodup_range
    have hto : (List.range (fanDegree D s)).toFinset = Finset.range (fanDegree D s) := by
      ext x; simp
    rw [← hto, List.sum_toFinset _ hnd]
  have hnext_step (r : ℕ) : D.boundary.next (ownerStep D r oL) = ownerStep D (r + 1) oL :=
    (ownerStep_succ_eq D r oL).symm
  -- Split `List.range g` into `0`, `1 .. g-2`, `g-1` when `g ≥ 2`
  have hrange_split (g : ℕ) (hg : 2 ≤ g) (G : ℕ → ℝ) :
      ((List.range g).map G).sum =
      G 0 + G (g - 1) + ((List.range (g - 2)).map fun idx => G (idx + 1)).sum := by
    have h1 : g = (g - 1) + 1 := by omega
    have h2 : g - 1 = (g - 2) + 1 := by omega
    calc ((List.range g).map G).sum
        = ((List.range ((g - 1) + 1)).map G).sum := by rw [← h1]
      _ = ((List.range (g - 1)).map G).sum + G (g - 1) := by
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      _ = ((List.range ((g - 2) + 1)).map G).sum + G (g - 1) := by rw [← h2]
      _ = G 0 + ((List.range (g - 2)).map fun idx => G (idx + 1)).sum + G (g - 1) := by
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          congr 2
      _ = G 0 + G (g - 1) + ((List.range (g - 2)).map fun idx => G (idx + 1)).sum := by ring
  have hkind_eq : sl.1 = shellKindOf decomp s := by
    unfold sl shellLabelOf; cases shellKindOf decomp s <;> split_ifs <;> rfl
  have hT1_not_gt2_if_tle2 : sl.1 = .T1 → cert.gTMode = .tle2 → fanDegree D s ≤ 2 := by
    intro hT1 htle
    have hkind : shellKindOf decomp s = .T1 := hkind_eq.symm.trans hT1
    have hnd : s ∉ deepShellSites D := fun hd => by unfold shellKindOf at hkind; rw [ite_eq_left hd] at hkind; cases hkind
    have hps : s ∈ pureShellSites D := (Finset.mem_union.mp ((deepShellSites_union_pureShellSites D).1.symm ▸ hs)).resolve_left hnd
    rw [← decomp.pocket_cover] at hps
    obtain ⟨j, _, hjp⟩ := Finset.mem_biUnion.mp hps
    cases hsk : decomp.stepKind j with
    | c0 _ => rw [hsk] at hjp; simp [D1StepKind.pocketSites] at hjp
    | c1 t oL' oR' fL' fR' =>
      rw [hsk] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hjp
      subst hjp; have hm := hMatch.gT_match; rw [htle] at hm; exact hm j s oL' oR' fL' fR' hsk
    | c2L a b _ _ _ _ _ _ _ =>
      rw [hsk] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
      rcases hjp with rfl | rfl
      · rw [(shellKindOf_c2L decomp hsk).1] at hkind; cases hkind
      · rw [(shellKindOf_c2L decomp hsk).2] at hkind; cases hkind
    | c2R a b _ _ _ _ _ _ _ =>
      rw [hsk] at hjp; simp only [D1StepKind.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hjp
      rcases hjp with rfl | rfl
      · rw [(shellKindOf_c2R decomp hsk).1] at hkind; cases hkind
      · rw [(shellKindOf_c2R decomp hsk).2] at hkind; cases hkind
  by_cases hg0 : fanDegree D s = 0
  · simp [fc, mids, physicalFanChoice, physicalMidSteps, fanChoiceFaceKeys, fanChoiceBndKeys,
      fanChoiceEdgeCount, fanChoicePiTerms, hg0, hsum_edges, evalScaledFracs]
  · by_cases hg1 : fanDegree D s = 1
    · have hoR_eq : oR = D.boundary.next oL := by rw [← hEnd, hg1, ownerStep_succ_eq, ownerStep_zero_eq]
      simp [fc, mids, physicalFanChoice, physicalMidSteps, fanChoiceFaceKeys, fanChoiceBndKeys,
        fanChoiceEdgeCount, fanChoicePiTerms, hg1, hsum_edges, hoR_eq, ownerStep_zero_eq, evalScaledFracs]
    · have hg2 : 2 ≤ fanDegree D s := by omega
      have hfc_eq : fc = .twoSplit (ownerRoleOf decomp P (ownerStep D 1 oL))
          (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)) := by
        unfold fc physicalFanChoice; rw [ite_eq_right hg0, ite_eq_right hg1, hStart]
      have hoR_eq : oR = D.boundary.next (ownerStep D (fanDegree D s - 1) oL) := by
        rw [← hEnd, ← ownerStep_succ_eq, show fanDegree D s - 1 + 1 = fanDegree D s by omega]
      have hm1_eq : ownerStep D 1 oL = D.boundary.next oL := (ownerStep_succ_eq D 0 oL)
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum_edges, hrange_split (fanDegree D s) hg2, hfc_eq]
        simp only [fanChoiceFaceKeys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, ownerStep_zero_eq, hm1_eq, hoR_eq]
        congr 1
        unfold mids physicalMidSteps
        rw [hStart, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun idx hidx => ?_)
        rw [List.mem_range] at hidx
        have hg3 : 3 ≤ fanDegree D s := by omega
        dsimp only [Function.comp_def]
        split_ifs with hT3 h0
        · have hsl3 : sl = (.T1, 3) := by
            unfold sl shellLabelOf; rw [hkind_eq.symm.trans hT3.1, hT3.2]; simp [Nat.min_eq_right hg3]
          simp [D1SpecStep.faceKeys, sl, hsl3]
        · have hsl3 : sl = (.T1, 3) := by
            unfold sl shellLabelOf; rw [hkind_eq.symm.trans hT3.1, hT3.2]; simp [Nat.min_eq_right hg3]
          simp [D1SpecStep.faceKeys, sl, hsl3]
        · simp [D1SpecStep.faceKeys, sl]
      · rw [hsum_edges, hrange_split (fanDegree D s) hg2, hfc_eq]
        simp only [fanChoiceBndKeys, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, ownerStep_zero_eq, hm1_eq, hoR_eq]
        congr 1
        unfold mids physicalMidSteps
        rw [hStart, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun idx _ => ?_)
        dsimp only [Function.comp_def]
        split_ifs <;> simp [D1SpecStep.bndKeys]
      · -- `muB` + fan-potential telescoping.
        rw [hfc_eq]
        have hmuB_cast : (fanDegree D s : ℝ) = 2 + ((fanDegree D s - 2 : ℕ) : ℝ) := by
          have : fanDegree D s = 2 + (fanDegree D s - 2) := by omega
          exact_mod_cast this
        by_cases hgt2 : fanDegree D s = 2
        · -- `g = 2`, `mids = []`, `m1 = m2`
          have hmids_nil : mids = [] := by simp [mids, physicalMidSteps, hgt2]
          rw [hmids_nil, List.map_nil, List.sum_nil, add_zero, hgt2]
          dsimp only [fanChoiceEdgeCount, fanChoicePiTerms]
          have h21 : (2 : ℕ) - 1 = 1 := rfl
          rw [h21]
          have hne3 : sl.2 ≠ 3 := by
            unfold sl shellLabelOf
            cases shellKindOf decomp s <;> split_ifs <;> simp [hgt2]
          split_ifs with h1 h2
          · exact (hne3 h1.2.2).elim
          · simp [evalScaledFracs]
          · simp [evalScaledFracs]
        · -- `g ≥ 3`
          have hg3 : 3 ≤ fanDegree D s := by omega
          by_cases hT3 : sl.1 = .T1 ∧ cert.gTMode = .tge3
          · have hsl3 : sl.2 = 3 := by
              unfold sl shellLabelOf
              rw [hkind_eq.symm.trans hT3.1, hT3.2]; simp [Nat.min_eq_right hg3]
            have hmain_pi : evalScaledFracs cert.denPi
                (fanChoicePiTerms P sl (.twoSplit (ownerRoleOf decomp P (ownerStep D 1 oL))
                  (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)))) =
                (P.piTi (ownerRoleOf decomp P (ownerStep D 1 oL)) : ℝ) / (cert.denPi : ℝ) -
                (P.piTo (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)) : ℝ) / (cert.denPi : ℝ) := by
              dsimp only [fanChoicePiTerms]
              rw [ite_eq_left ⟨hT3.1, hT3.2, hsl3⟩]
              simp [evalScaledFracs]; ring
            let F : ℕ → ℝ := fun idx =>
              let a := ownerStep D (idx + 1) oL
              let m1 := ownerRoleOf decomp P a
              let m2 := ownerRoleOf decomp P (D.boundary.next a)
              evalScaledFracs cert.denPi
                ((if sl.1 = .T1 ∧ cert.gTMode = .tge3 then
                    if idx = 0 then D1SpecStep.midT3First m1 m2 else D1SpecStep.midT3Rest m1 m2
                  else D1SpecStep.midFan sl m1 m2).toTransition cert P).piTerms.toList
            have hmids_sum : (mids.map fun st => evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum =
                -((fanDegree D s - 2 : ℕ) : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ)) -
                (P.piTi (ownerRoleOf decomp P (ownerStep D 1 oL)) : ℝ) / (cert.denPi : ℝ) +
                (P.piTo (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)) : ℝ) / (cert.denPi : ℝ) := by
              have hF_eq : (mids.map fun st => evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum =
                  ((List.range (fanDegree D s - 2)).map F).sum := by
                unfold mids physicalMidSteps
                rw [hStart, List.map_map]; rfl
              rw [hF_eq]
              have hlen : fanDegree D s - 2 = (fanDegree D s - 3) + 1 := by omega
              rw [hlen, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
              have hhead : F 0 =
                  -((cert.muB : ℝ) / (cert.denPi : ℝ)) -
                  (P.piTi (ownerRoleOf decomp P (ownerStep D 1 oL)) : ℝ) / (cert.denPi : ℝ) +
                  (P.piTo (ownerRoleOf decomp P (ownerStep D 2 oL)) : ℝ) / (cert.denPi : ℝ) := by
                dsimp only [F]
                simp only [hT3, and_self, ↓reduceIte, D1SpecStep.toTransition, evalScaledFracs, hnext_step]
                ring
              let fTo : ℕ → ℝ := fun k =>
                (P.piTo (ownerRoleOf decomp P (ownerStep D (k + 2) oL)) : ℝ) / (cert.denPi : ℝ)
              have hpt (k : ℕ) : (F ∘ Nat.succ) k =
                  (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fTo (k + 1) - fTo k) := by
                dsimp only [Function.comp_def, F]
                rw [Nat.succ_eq_add_one]
                simp only [hT3, and_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  D1SpecStep.toTransition, evalScaledFracs, hnext_step, fTo,
                  show (k + 1) + 1 = k + 2 by omega, show (k + 1) + 2 = k + 3 by omega]
                ring
              have hmap : ((List.range (fanDegree D s - 3)).map fun k =>
                  (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fTo (k + 1) - fTo k)).sum =
                  ((List.range (fanDegree D s - 3)).map fun _ => -((cert.muB : ℝ) / (cert.denPi : ℝ))).sum +
                  ((List.range (fanDegree D s - 3)).map fun k => fTo (k + 1) - fTo k).sum := by
                clear hpt; induction (fanDegree D s - 3) with
                | zero => simp
                | succ n ih => simp [List.range_succ, ih]; ring
              have htail : ((List.range (fanDegree D s - 3)).map (F ∘ Nat.succ)).sum =
                  -((fanDegree D s - 3 : ℕ) : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ)) +
                  (fTo (fanDegree D s - 3) - fTo 0) := by
                rw [show ((List.range (fanDegree D s - 3)).map (F ∘ Nat.succ)).sum =
                      ((List.range (fanDegree D s - 3)).map fun k =>
                        (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fTo (k + 1) - fTo k)).sum from
                    congrArg List.sum (List.map_congr_left fun k _ => hpt k),
                  hmap, sum_range_sub fTo, List.map_const', List.sum_replicate, List.length_range,
                  nsmul_eq_mul]
                ring
              rw [hhead, htail]
              dsimp only [fTo]
              rw [show fanDegree D s - 3 + 2 = fanDegree D s - 1 by omega, Nat.zero_add]
              have hcast : ((fanDegree D s - 3 + 1 : ℕ) : ℝ) = ((fanDegree D s - 3 : ℕ) : ℝ) + 1 := by
                push_cast; ring
              rw [hcast]; ring
            rw [hmain_pi, hmids_sum, hmuB_cast]
            unfold fanChoiceEdgeCount; ring
          · -- General `g ≥ 3` fan (`PiS` telescoping!)
            have hnot_T1_neAll : ¬ (sl.1 = .T1 ∧ cert.gTMode ≠ .all) := by
              rintro ⟨h1, hna⟩
              cases hgt : cert.gTMode with
              | all => exact hna hgt
              | tle2 => have := hT1_not_gt2_if_tle2 h1 hgt; omega
              | tge3 => exact hT3 ⟨h1, hgt⟩
            have hmain_pi : evalScaledFracs cert.denPi
                (fanChoicePiTerms P sl (.twoSplit (ownerRoleOf decomp P (ownerStep D 1 oL))
                  (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)))) =
                (P.piS (ownerRoleOf decomp P (ownerStep D 1 oL)) sl.1 : ℝ) / (cert.denPi : ℝ) -
                (P.piS (ownerRoleOf decomp P (ownerStep D (fanDegree D s - 1) oL)) sl.1 : ℝ) / (cert.denPi : ℝ) := by
              dsimp only [fanChoicePiTerms]
              rw [ite_eq_right (fun h => hT3 ⟨h.1, h.2.1⟩), ite_eq_right hnot_T1_neAll]
              simp [evalScaledFracs]; ring
            let fS : ℕ → ℝ := fun k =>
              (P.piS (ownerRoleOf decomp P (ownerStep D (k + 1) oL)) sl.1 : ℝ) / (cert.denPi : ℝ)
            let F : ℕ → ℝ := fun idx =>
              let a := ownerStep D (idx + 1) oL
              let m1 := ownerRoleOf decomp P a
              let m2 := ownerRoleOf decomp P (D.boundary.next a)
              evalScaledFracs cert.denPi
                ((if sl.1 = .T1 ∧ cert.gTMode = .tge3 then
                    if idx = 0 then D1SpecStep.midT3First m1 m2 else D1SpecStep.midT3Rest m1 m2
                  else D1SpecStep.midFan sl m1 m2).toTransition cert P).piTerms.toList
            have hmids_sum : (mids.map fun st => evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum =
                -((fanDegree D s - 2 : ℕ) : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ)) +
                (fS (fanDegree D s - 2) - fS 0) := by
              have hF_eq : (mids.map fun st => evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum =
                  ((List.range (fanDegree D s - 2)).map F).sum := by
                unfold mids physicalMidSteps
                rw [hStart, List.map_map]; rfl
              rw [hF_eq]
              have hpt (k : ℕ) : F k =
                  (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fS (k + 1) - fS k) := by
                dsimp only [F]
                rw [ite_eq_right hT3]
                simp only [D1SpecStep.toTransition, evalScaledFracs, hnext_step, fS,
                  show (k + 1) + 1 = k + 2 by omega]
                ring
              have hmap : ((List.range (fanDegree D s - 2)).map fun k =>
                  (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fS (k + 1) - fS k)).sum =
                  ((List.range (fanDegree D s - 2)).map fun _ => -((cert.muB : ℝ) / (cert.denPi : ℝ))).sum +
                  ((List.range (fanDegree D s - 2)).map fun k => fS (k + 1) - fS k).sum := by
                clear hpt; induction (fanDegree D s - 2) with
                | zero => simp
                | succ n ih => simp [List.range_succ, ih]; ring
              rw [show ((List.range (fanDegree D s - 2)).map F).sum =
                    ((List.range (fanDegree D s - 2)).map fun k =>
                      (-((cert.muB : ℝ) / (cert.denPi : ℝ))) + (fS (k + 1) - fS k)).sum from
                  congrArg List.sum (List.map_congr_left fun k _ => hpt k),
                hmap, sum_range_sub fS, List.map_const', List.sum_replicate, List.length_range,
                nsmul_eq_mul]
              ring
            rw [hmain_pi, hmids_sum, hmuB_cast]
            dsimp only [fS]
            rw [show fanDegree D s - 2 + 1 = fanDegree D s - 1 by omega, Nat.zero_add]
            unfold fanChoiceEdgeCount; ring

/-! ## Section 6: Forward Constructor (`d1PhysicalRing_of_cover`) & Slab-Partition Exclusion -/

/-- **Single-Deep Ring Forward Constructor (`d1PhysicalRing_of_cover`)**:
constructs `RealizationBridge.D1PhysicalRing D q30Num q30Den cert` directly from ANY
clean single-deep cover `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`,
`RegimeD1Clean D`) equipped with `decomp: D1PocketDecomposition D` matching `cert`
and `hCert: OracleCertified cert`, proving:
- exact `steps_mem: ∀ tr ∈ steps, tr ∈ cert.transitions.toList`,
- exact `D1OracleValid cert faceVal bndVal`,
- exact `geom_conservation` via `Oracles.PhysicalBridge.global_telescoping_zero_of_balanced`,
  `scaled_c0_diamond_bounds`, `ShiftedFaceOracleCert.sound`, and `ShiftedBndOracleCert.sound`,
- exact `pi_telescoping` of `(H_cyc, mu_B, Pi*, PiS*, PiTi*, PiTo*)`,
- exact `dual_balance` of `(mu_1, mu_2, mu_0, mu_T3, mu_R0)`. -/
def d1PhysicalRing_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert)
    (hMatch : MatchesD1Row decomp cert) (hCert : OracleCertified cert)
    (_hSlab : cert.slab.Contains (scaledNormRadius D decomp.ring.v0)) :
    D1PhysicalRing D q30Num q30Den cert := by
  let P := hCert.params
  let W := buildGlobalDualWeights decomp P
  let fVal : Nat → ℝ := fun idx => (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  let bVal : Nat → ℝ := fun idx => (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)
  let specs := physicalAllSpecSteps decomp P
  have hspecs_leg : ∀ st ∈ specs, st.Legal cert P := by
    intro st hst
    unfold specs physicalAllSpecSteps at hst
    rw [List.mem_append] at hst
    rcases hst with hm | hmid
    · rw [List.mem_map] at hm
      obtain ⟨j, _, rfl⟩ := hm
      exact physicalMainStep_legal hR decomp P hMatch j
    · rw [List.mem_flatMap] at hmid
      obtain ⟨s, hs, hsm⟩ := hmid
      exact physicalMidSteps_legal hR decomp P hMatch
        ((shellOrder_nodup_and_mem decomp).2.1 s |>.mp hs) hsm
  -- Pick the concrete serialized `tr ∈ cert.transitions.toList` matching each spec step.
  let pickTr : D1SpecStep → D1Transition := fun st =>
    if h : st.Legal cert P then (hCert.transComplete st h).choose else st.toTransition cert P
  have hpick_mem (st : D1SpecStep) (h : st.Legal cert P) :
      pickTr st ∈ cert.transitions.toList ∧ MatchesTransition cert (pickTr st) (st.toTransition cert P) := by
    simp only [pickTr, h, ↓reduceDIte]
    exact (hCert.transComplete st h).choose_spec
  let steps : List D1Transition := specs.map pickTr
  -- Helper transferring any `List.map` sum from `steps` to `specs.map (toTransition cert P)`
  have hsum_steps_eq (F : D1Transition → ℝ)
      (hF : ∀ st ∈ specs, F (pickTr st) = F (st.toTransition cert P)) :
      (steps.map F).sum = (specs.map fun st => F (st.toTransition cert P)).sum := by
    dsimp only [steps]
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun st hst => hF st hst)
  have hden_pos : (0 : ℝ) < (cert.den : ℝ) := by exact_mod_cast hCert.den_pos
  have hmuM_nn : (0 : ℝ) ≤ (cert.muM : ℝ) / (cert.den : ℝ) :=
    div_nonneg (by exact_mod_cast hCert.muM_nonneg) hden_pos.le
  -- Useful Finset ↔ List.finRange / shellOrder sum bridges
  have hsum_flatMap {α : Type} (l : List α) (f : α → List ℝ) :
      (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
    induction l with
    | nil => simp
    | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hsum_fin (G : Fin decomp.ring.k → ℝ) :
      ((List.finRange decomp.ring.k).map G).sum = ∑ j : Fin decomp.ring.k, G j := by
    have hnd := List.nodup_finRange decomp.ring.k
    have hto : (List.finRange decomp.ring.k).toFinset = Finset.univ := by ext x; simp
    rw [← hto, List.sum_toFinset _ hnd]
  have hsum_shell (G : Fin D.m → ℝ) :
      ((shellOrder decomp).map G).sum = ∑ s ∈ ShellSites D, G s := by
    have hnd := (shellOrder_nodup_and_mem decomp).1
    have hto : (shellOrder decomp).toFinset = ShellSites D := by
      ext s; simp [(shellOrder_nodup_and_mem decomp).2.1 s]
    rw [← hto, List.sum_toFinset _ hnd]
  have hsum_shell_by_step (G : Fin D.m → ℝ) :
      (∑ s ∈ ShellSites D, G s) =
      ∑ j : Fin decomp.ring.k,
        match decomp.stepKind j with
        | .c0 _ => G (decomp.ring.ring j)
        | .c1 t _ _ _ _ => G (decomp.ring.ring j) + G t
        | .c2L a b _ _ _ _ _ _ _ => G (decomp.ring.ring j) + G a + G b
        | .c2R a b _ _ _ _ _ _ _ => G (decomp.ring.ring j) + G b + G a := by
    rw [← hsum_shell G, shellOrder, List.map_flatMap, hsum_flatMap, hsum_fin]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [stepShellList]
    cases decomp.stepKind j <;> simp [add_assoc]
  -- Partition of `Finset.univ: Finset (Fin D.B)` into `shellBoundaryEdges D s` over `ShellSites D`
  have hbnd_part (G : Fin D.B → ℝ) :
      (∑ a : Fin D.B, G a) = ∑ s ∈ ShellSites D, ∑ a ∈ shellBoundaryEdges D s, G a := by
    have hdisj : (↑(ShellSites D) : Set (Fin D.m)).PairwiseDisjoint (shellBoundaryEdges D) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have hcov : (ShellSites D).biUnion (shellBoundaryEdges D) = Finset.univ := by
      ext a
      simp only [Finset.mem_biUnion, shellBoundaryEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact ⟨boundaryEdgeApex D a, (boundaryEdgeFace_edges_of_clean D decomp.hClean a).1, rfl⟩
    rw [← hcov, Finset.sum_biUnion hdisj]
  -- Partition of `Finset.univ: Finset D.Face` into `deepFaces ∪ sssFaces ∪ ssoFaces ∪ sooFaces`
  have hface_part (G : D.Face → ℝ) :
      (∑ f : D.Face, G f) =
      (∑ j : Fin decomp.ring.k,
        (G (decomp.ring.ringFaces j).val +
         (∑ f ∈ (decomp.stepKind j).sssSet (decomp.ring.outerRingFace j), G f) +
         (∑ f ∈ (decomp.stepKind j).ssoSet (decomp.ring.outerRingFace j), G f))) +
      (∑ a : Fin D.B, G (boundaryEdgeFace D a)) := by
    have hcleanP := clean_boundary_face_partition D decomp.hClean decomp.hNoChord
    have hd_deep_sss : Disjoint (deepFaces D) (sssFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have hnd := (Finset.mem_filter.mp h2).1
      simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hnd
      exact h1 hnd
    have hd_deep_sso : Disjoint (deepFaces D) (ssoFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have hnd := (Finset.mem_filter.mp h2).1
      simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hnd
      exact h1 hnd
    have hd_deep_soo : Disjoint (deepFaces D) (sooFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have hnd := (Finset.mem_filter.mp h2).1
      simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at h1 hnd
      exact h1 hnd
    have hd_sss_sso : Disjoint (sssFaces D) (ssoFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hd_sss_soo : Disjoint (sssFaces D) (sooFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hd_sso_soo : Disjoint (ssoFaces D) (sooFaces D) := by
      rw [Finset.disjoint_left]; intro f h1 h2
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    change (∑ f ∈ actualDelaunayFaces D, G f) = _
    rw [hcleanP.2.2.2.2,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_deep_soo, hd_sss_soo⟩, hd_sso_soo⟩),
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd_deep_sso, hd_sss_sso⟩),
      Finset.sum_union hd_deep_sss]
    have hdeep_sum : (∑ f ∈ deepFaces D, G f) = ∑ j : Fin decomp.ring.k, G (decomp.ring.ringFaces j).val := by
      rw [decomp.ring.deepFaces_eq_ringFaces, Finset.sum_image]
      intro j₁ _ j₂ _ heq
      exact decomp.ring.ringFaces.injective (Subtype.ext heq)
    have hsss_sum : (∑ f ∈ sssFaces D, G f) =
        ∑ j : Fin decomp.ring.k, ∑ f ∈ (decomp.stepKind j).sssSet (decomp.ring.outerRingFace j), G f := by
      rw [← decomp.sss_cover, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => decomp.sss_disj j₁ j₂ hne)]
    have hsso_sum : (∑ f ∈ ssoFaces D, G f) =
        ∑ j : Fin decomp.ring.k, ∑ f ∈ (decomp.stepKind j).ssoSet (decomp.ring.outerRingFace j), G f := by
      rw [← decomp.sso_cover, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => decomp.sso_disj j₁ j₂ hne)]
    have hsoo_sum : (∑ f ∈ sooFaces D, G f) = ∑ a : Fin D.B, G (boundaryEdgeFace D a) := by
      rw [hcleanP.2.1, Finset.sum_image (fun a₁ _ a₂ _ h => hcleanP.2.2.1 h)]
    rw [hdeep_sum, hsss_sum, hsso_sum, hsoo_sum]
    simp only [Finset.sum_add_distrib]
  -- Bijection between active `2c0` steps and `{a: Fin D.B | ownerBaseRole (next a) = .r2c0}`
  let activeC0 : Finset (Fin decomp.ring.k) := Finset.univ.filter fun j =>
    match decomp.stepKind j with
    | .c0 _ => decide (1 ≤ min (fanDegree D (decomp.ring.ring j)) 2 ∧
        1 ≤ min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2)
    | _ => false
  have heqm_bnd_sum :
      (∑ a : Fin D.B,
        if ownerBaseRole decomp (D.boundary.next a) = .r2c0 then
          ((cert.muM : ℝ) / (cert.den : ℝ)) *
            (scaledNormRadius D (D.boundary.owner (D.boundary.next a)) ^ 2 / 4 -
              (7 - Q0) * scaledNormRadius D (D.boundary.owner (D.boundary.next a)) / 2)
        else 0) =
      ∑ j ∈ activeC0,
        ((cert.muM : ℝ) / (cert.den : ℝ)) *
          (scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) ^ 2 / 4 -
            (7 - Q0) * scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) / 2) := by
    rw [DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.sum_ownerNext D (fun o =>
        if ownerBaseRole decomp o = .r2c0 then
          ((cert.muM : ℝ) / (cert.den : ℝ)) *
            (scaledNormRadius D (D.boundary.owner o) ^ 2 / 4 -
              (7 - Q0) * scaledNormRadius D (D.boundary.owner o) / 2)
        else 0)]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun j => (decomp.stepKind j).entryOwner) ?_ ?_ ?_ ?_
    · intro j hj
      have hjf := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hsk : decomp.stepKind j with
      | c0 o =>
        rw [hsk] at hjf; simp only [decide_eq_true_eq] at hjf
        exact (ownerBaseRole_eq_r2c0_iff decomp o).mpr ⟨j, hsk, by omega, by omega⟩
      | _ => rw [hsk] at hjf; cases hjf
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      cases hsk1 : decomp.stepKind j₁ with
      | c0 o₁ =>
        cases hsk2 : decomp.stepKind j₂ with
        | c0 o₂ =>
          rw [hsk1] at h1; rw [hsk2] at h2
          simp only [decide_eq_true_eq] at h1 h2
          simp only [hsk1, hsk2, D1StepKind.entryOwner] at heq
          subst heq
          -- `ownerPrev o₁` belongs to BOTH `ring j₁` and `ring j₂`.
          have hmem (j : Fin decomp.ring.k) (hc0 : decomp.stepKind j = .c0 o₁)
              (hg1 : 1 ≤ fanDegree D (decomp.ring.ring j)) :
              boundaryEdgeApex D (ownerPrev D o₁) = decomp.ring.ring j := by
            have hre := decomp.ring_fan_end j; rw [hc0] at hre
            dsimp only [D1StepKind.entryOwner] at hre
            have hprev : ownerPrev D o₁ = ownerStep D (fanDegree D (decomp.ring.ring j) - 1)
                (decomp.fanStart (decomp.ring.ring j)) := by
              calc ownerPrev D o₁
                  = ownerPrev D (ownerStep D (fanDegree D (decomp.ring.ring j))
                      (decomp.fanStart (decomp.ring.ring j))) := by rw [← hre]
                _ = ownerPrev D (ownerStep D ((fanDegree D (decomp.ring.ring j) - 1) + 1)
                      (decomp.fanStart (decomp.ring.ring j))) := by congr 2; omega
                _ = ownerStep D (fanDegree D (decomp.ring.ring j) - 1)
                      (decomp.fanStart (decomp.ring.ring j)) := ownerPrev_ownerStep_succ D _ _
            have hm : ownerPrev D o₁ ∈ shellBoundaryEdges D (decomp.ring.ring j) := by
              rw [decomp.fan_edges _ (decomp.ring.ring_mem_shell j), hprev]
              exact Finset.mem_image.mpr ⟨fanDegree D (decomp.ring.ring j) - 1,
                Finset.mem_range.mpr (by omega), rfl⟩
            exact (Finset.mem_filter.mp hm).2
          exact decomp.ring.ring_inj ((hmem j₁ hsk1 (by omega)).symm.trans (hmem j₂ hsk2 (by omega)))
        | _ => rw [hsk2] at h2; cases h2
      | _ => rw [hsk1] at h1; cases h1
    · intro o ho
      have hr := (Finset.mem_filter.mp ho).2
      obtain ⟨j, hc0, hgL, hgR⟩ := (ownerBaseRole_eq_r2c0_iff decomp o).mp hr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hc0]; simp only [decide_eq_true_eq]; omega
      · simp [hc0, D1StepKind.entryOwner]
    · intro j _; rfl
  -- Active `2c0` diamond non-negativity sum.
  have heqm_nonneg :
      (∑ j ∈ activeC0,
        ((cert.muM : ℝ) / (cert.den : ℝ)) *
          (sqDist (scaledCenter D (decomp.ring.ring j))
              (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j))) / (4 * upperRadius ^ 2) +
            (scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) ^ 2 / 4 -
              (7 - Q0) * scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) / 2))) ≤
      (activeC0.card : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjf := (Finset.mem_filter.mp hj).2
    cases hsk : decomp.stepKind j with
    | c0 o =>
      have hv := decomp.step_valid j; rw [hsk] at hv
      let uL := decomp.ring.ring j
      let uR := decomp.ring.ring (finRotate decomp.ring.k j)
      have huL_sh := decomp.ring.ring_mem_shell j
      have huR_sh := decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
      have hne_v0L : decomp.ring.v0 ≠ uL := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) huL_sh (by dsimp only [uL] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
      have hne_v0R : decomp.ring.v0 ≠ uR := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) huR_sh (by dsimp only [uR] at h; rw [← h]; exact decomp.ring.v0_mem_deep)
      have hne_LR : uL ≠ uR := decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
      have hZ_v := positiveTriangle_of_directedEdges_eq D (decomp.ring.ringFaces j).val
        hne_v0L hne_LR hne_v0R (decomp.ring.ringFace_edges j)
      have hE_o : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
          {(D.boundary.owner o, uR), (uR, uL), (uL, D.boundary.owner o)} := by
        rw [decomp.ring.outerRingFace_edges j, hv]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hne1 : D.boundary.owner o ≠ uL := fun h => Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ huL_sh)
      have hne3 : D.boundary.owner o ≠ uR := fun h => Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary o) (h.symm ▸ huR_sh)
      have hO_v := positiveTriangle_of_directedEdges_eq D (decomp.ring.outerRingFace j) hne3 hne_LR.symm hne1 hE_o
      have hdiam := (scaled_c0_diamond_bounds D hT hR.2.1 decomp.ring.v0_mem_deep
        o (decomp.ring.ringFaces j).val (decomp.ring.outerRingFace j)
        hZ_v.1 hZ_v.2.1 hZ_v.2.2.1 hO_v.1 hO_v.2.2.1 hO_v.2.1).2.2.2.1
      have hsq_eq : sqDist (scaledCenter D uL) (scaledCenter D uR) / (4 * upperRadius ^ 2) =
          (length (vsub (scaledCenter D uL) (scaledCenter D uR)) / (2 * upperRadius)) ^ 2 := by
        rw [div_pow, length_sq, show sqNorm (vsub (scaledCenter D uL) (scaledCenter D uR)) =
          sqDist (scaledCenter D uL) (scaledCenter D uR) from rfl]; ring
      unfold evalEqmFactor
      rw [q30_div_eq_Q0]; dsimp only [D1StepKind.entryOwner]
      rw [hsq_eq]
      nlinarith [hmuM_nn, hdiam]
    | _ => rw [hsk] at hjf; cases hjf
  -- Now construct ALL fields of `D1PhysicalRing D q30Num q30Den cert`.
  refine
    { hd1 := hR.2.1
      v0 := decomp.ring.v0
      v0_deep := decomp.ring.v0_deep
      faceVal := fVal
      bndVal := bVal
      oracle := ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
      steps := steps
      steps_mem := by
        intro tr htr
        dsimp only [steps] at htr
        rw [List.mem_map] at htr
        obtain ⟨st, hst, rfl⟩ := htr
        exact (hpick_mem st (hspecs_leg st hst)).1
      geom_conservation := ?_
      pi_telescoping := ?_
      dual_balance := ?_ }
  · -- **1. `geom_conservation`**
    -- Transfer sum from `steps` to `specs.map (toTransition cert P)`
    rw [hsum_steps_eq _ (fun st hst => by
      have hm := (hpick_mem st (hspecs_leg st hst)).2
      rw [hm.1 fVal, hm.2.1 bVal, hm.2.2.2.2.1, hm.2.2.2.2.2])]
    -- Global telescoping on `W` (since `W.wL = W.wR = 0`)
    have htel := global_telescoping_zero_of_balanced D hT.1 W (fun _ => add_zero 0)
    have hint_split : (∑ v ∈ D.interiorSites, W.p v) =
        (cert.pZ : ℝ) / (cert.den : ℝ) +
        ∑ s ∈ ShellSites D, (P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ) := by
      rw [← shell_union_deep_eq_interior D, Finset.sum_union (disjoint_shell_deep D),
        decomp.ring.v0_deep, Finset.sum_singleton, buildGlobalDualWeights_p_v0, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun s hs => buildGlobalDualWeights_p_shell decomp P hs
    have hglob : 2 * Real.pi * ((cert.L : ℝ) / (cert.den : ℝ) + (cert.pZ : ℝ) / (cert.den : ℝ)) =
        (∑ f : D.Face, dualFaceWeight W f) + (∑ a : Fin D.B, dualBoundaryWeight W a) +
        (∑ s ∈ ShellSites D, (-2) * Real.pi * ((P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ))) := by
      have hL : W.L = (cert.L : ℝ) / (cert.den : ℝ) := rfl
      rw [hint_split, hL] at htel
      have hneg : (∑ s ∈ ShellSites D, (-2) * Real.pi * ((P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ))) =
          -(2 * Real.pi * (∑ s ∈ ShellSites D, (P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ))) := by
        rw [← Finset.mul_sum]; ring
      linarith
    -- Upper-bound `∑ f, dualFaceWeight W f + ∑ a, dualBoundaryWeight W a` using `stepFaces_oracle_bounds`,
    -- `boundaryEdge_oracle_bounds`, and `heqm_nonneg`.
    have hstep_sum_le :
        (∑ f : D.Face, dualFaceWeight W f) + (∑ a : Fin D.B, dualBoundaryWeight W a) ≤
        (∑ j : Fin decomp.ring.k,
          ((match decomp.stepKind j with
            | .c0 o =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                [D1FaceKey.zss .c0 gL gR,
                 .sso (ownerRoleOf decomp P o) .c0 (decide (1 ≤ gL ∧ 1 ≤ gR)) (.R, gL) (.R, gR)]
            | .c1 t oL oR _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gT := (shellLabelOf decomp cert t).2
                [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
                 .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
                 .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
            | .c2L a b oL oM oR _ _ _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
                 .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
                 .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
                 .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
            | .c2R a b oL oM oR _ _ _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
                 .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
                 .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
                 .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
            fun fk => fVal (P.faceIdx fk)).sum) +
        (∑ a : Fin D.B, fVal (P.faceIdx (.soo (ownerRoleOf decomp P a)
          (ownerRoleOf decomp P (D.boundary.next a)) (shellLabelOf decomp cert (boundaryEdgeApex D a))))) +
        (∑ a : Fin D.B, bVal (P.bndIdx (ownerRoleOf decomp P a, ownerRoleOf decomp P (D.boundary.next a)))) +
        (activeC0.card : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den := by
      have hF_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => stepFaces_oracle_bounds hT hR decomp hMatch hCert j
      have hSOO_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (boundaryEdge_oracle_bounds hT hR decomp hMatch hCert a).1
      have hB_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (boundaryEdge_oracle_bounds hT hR decomp hMatch hCert a).2
      rw [Finset.sum_sub_distrib] at hF_le hB_le
      have hF_eqm_sum : (∑ j : Fin decomp.ring.k,
          if (match decomp.stepKind j with
              | .c0 _ => decide (1 ≤ min (fanDegree D (decomp.ring.ring j)) 2 ∧
                  1 ≤ min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2)
              | _ => false) = true then
            ((cert.muM : ℝ) / (cert.den : ℝ)) *
              (sqDist (scaledCenter D (decomp.ring.ring j))
                (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j))) / (4 * upperRadius ^ 2))
          else 0) =
          ∑ j ∈ activeC0, ((cert.muM : ℝ) / (cert.den : ℝ)) *
            (sqDist (scaledCenter D (decomp.ring.ring j))
              (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j))) / (4 * upperRadius ^ 2)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, activeC0]
        cases decomp.stepKind j <;> rfl
      have hF_rhs_eq :
          (∑ j : Fin decomp.ring.k,
            ((match decomp.stepKind j with
              | .c0 o =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let eqm := match decomp.stepKind j with | .c0 _ => decide (1 ≤ gL ∧ 1 ≤ gR) | _ => false
                  [D1FaceKey.zss .c0 gL gR,
                   .sso (ownerRoleOf decomp P o) .c0 eqm (.R, gL) (.R, gR)]
              | .c1 t oL oR _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gT := (shellLabelOf decomp cert t).2
                  [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
                   .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
                   .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
              | .c2L a b oL oM oR _ _ _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                  [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
                   .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
                   .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
                   .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
              | .c2R a b oL oM oR _ _ _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                  [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
                   .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
                   .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
                   .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
              fun fk => fVal (P.faceIdx fk)).sum) =
          (∑ j : Fin decomp.ring.k,
            ((match decomp.stepKind j with
              | .c0 o =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  [D1FaceKey.zss .c0 gL gR,
                   .sso (ownerRoleOf decomp P o) .c0 (decide (1 ≤ gL ∧ 1 ≤ gR)) (.R, gL) (.R, gR)]
              | .c1 t oL oR _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gT := (shellLabelOf decomp cert t).2
                  [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
                   .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
                   .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
              | .c2L a b oL oM oR _ _ _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                  [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
                   .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
                   .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
                   .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
              | .c2R a b oL oM oR _ _ _ _ =>
                  let gL := min (fanDegree D (decomp.ring.ring j)) 2
                  let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                  let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                  [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
                   .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
                   .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
                   .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
              fun fk => fVal (P.faceIdx fk)).sum) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        cases decomp.stepKind j <;> simp
      rw [hF_eqm_sum] at hF_le
      rw [heqm_bnd_sum] at hB_le
      have hcomb : (∑ j ∈ activeC0, ((cert.muM : ℝ) / (cert.den : ℝ)) *
          (sqDist (scaledCenter D (decomp.ring.ring j))
            (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j))) / (4 * upperRadius ^ 2))) +
          (∑ j ∈ activeC0, ((cert.muM : ℝ) / (cert.den : ℝ)) *
            (scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) ^ 2 / 4 -
              (7 - Q0) * scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) / 2)) =
          ∑ j ∈ activeC0, ((cert.muM : ℝ) / (cert.den : ℝ)) *
            (sqDist (scaledCenter D (decomp.ring.ring j))
                (scaledCenter D (decomp.ring.ring (finRotate decomp.ring.k j))) / (4 * upperRadius ^ 2) +
              (scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) ^ 2 / 4 -
                (7 - Q0) * scaledNormRadius D (D.boundary.owner (decomp.stepKind j).entryOwner) / 2)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hface_part (dualFaceWeight W)]
      dsimp only [W, fVal, bVal, P] at hF_le hF_rhs_eq hSOO_le hB_le ⊢
      linarith [hF_le, hF_rhs_eq, hSOO_le, hB_le, hcomb, heqm_nonneg]
    -- Show the RHS of `specs` equals the RHS of `hstep_sum_le` + shell `piAngleTerms`.
    have hspec_geom_eq :
        (specs.map fun st =>
          let tr := st.toTransition cert P
          (tr.faceTerms.toList.map fun p => (p.2 : ℝ) * fVal p.1).sum +
          (tr.bndTerms.toList.map fun p => (p.2 : ℝ) * bVal p.1).sum +
          evalScaledPiFracs cert.den tr.piAngleTerms.toList +
          (tr.nEq : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den).sum =
        (∑ j : Fin decomp.ring.k,
          ((match decomp.stepKind j with
            | .c0 o =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                [D1FaceKey.zss .c0 gL gR,
                 .sso (ownerRoleOf decomp P o) .c0 (decide (1 ≤ gL ∧ 1 ≤ gR)) (.R, gL) (.R, gR)]
            | .c1 t oL oR _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gT := (shellLabelOf decomp cert t).2
                [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
                 .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
                 .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
            | .c2L a b oL oM oR _ _ _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
                 .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
                 .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
                 .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
            | .c2R a b oL oM oR _ _ _ _ =>
                let gL := min (fanDegree D (decomp.ring.ring j)) 2
                let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
                let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
                [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
                 .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
                 .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
                 .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
            fun fk => fVal (P.faceIdx fk)).sum) +
        (∑ a : Fin D.B, fVal (P.faceIdx (.soo (ownerRoleOf decomp P a)
          (ownerRoleOf decomp P (D.boundary.next a)) (shellLabelOf decomp cert (boundaryEdgeApex D a))))) +
        (∑ a : Fin D.B, bVal (P.bndIdx (ownerRoleOf decomp P a, ownerRoleOf decomp P (D.boundary.next a)))) +
        (∑ s ∈ ShellSites D, (-2) * Real.pi * ((P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ))) +
        (activeC0.card : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den := by
      have hfT (st : D1SpecStep) :
          ((st.toTransition cert P).faceTerms.toList.map fun p => (p.2 : ℝ) * fVal p.1).sum =
          (st.faceKeys.map fun fk => fVal (P.faceIdx fk)).sum := by
        cases st <;> simp [D1SpecStep.toTransition, List.map_map, Function.comp_def]
      have hbT (st : D1SpecStep) :
          ((st.toTransition cert P).bndTerms.toList.map fun p => (p.2 : ℝ) * bVal p.1).sum =
          (st.bndKeys.map fun bk => bVal (P.bndIdx bk)).sum := by
        cases st <;> simp [D1SpecStep.toTransition, List.map_map, Function.comp_def]
      -- Combine main + mid fan sums via `shell_fan_accounting`
      have hSOO_acc :
          (∑ s ∈ ShellSites D,
            (((fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart s))
              (ownerRoleOf decomp P (ownerStep D (fanDegree D s) (decomp.fanStart s)))
              (shellLabelOf decomp cert s) (physicalFanChoice decomp P s)).map
              fun fk => fVal (P.faceIdx fk)).sum +
            ((physicalMidSteps decomp P s).map fun st =>
              (st.faceKeys.map fun fk => fVal (P.faceIdx fk)).sum).sum)) =
          ∑ a : Fin D.B, fVal (P.faceIdx (.soo (ownerRoleOf decomp P a)
            (ownerRoleOf decomp P (D.boundary.next a)) (shellLabelOf decomp cert (boundaryEdgeApex D a)))) := by
        rw [hbnd_part]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [(shell_fan_accounting decomp P hMatch hs rfl rfl fVal bVal).1]
        exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      have hBnd_acc :
          (∑ s ∈ ShellSites D,
            (((fanChoiceBndKeys (ownerRoleOf decomp P (decomp.fanStart s))
              (ownerRoleOf decomp P (ownerStep D (fanDegree D s) (decomp.fanStart s)))
              (physicalFanChoice decomp P s)).map
              fun bk => bVal (P.bndIdx bk)).sum +
            ((physicalMidSteps decomp P s).map fun st =>
              (st.bndKeys.map fun bk => bVal (P.bndIdx bk)).sum).sum)) =
          ∑ a : Fin D.B, bVal (P.bndIdx (ownerRoleOf decomp P a, ownerRoleOf decomp P (D.boundary.next a))) := by
        rw [hbnd_part]
        refine Finset.sum_congr rfl fun s hs =>
          (shell_fan_accounting decomp P hMatch hs rfl rfl fVal bVal).2.1
      -- Expand `specs = main ++ mids`
      unfold specs physicalAllSpecSteps
      rw [List.map_append, List.sum_append, List.map_map, hsum_fin,
        List.map_flatMap, hsum_flatMap, hsum_shell]
      have hmid_simp (s : Fin D.m) :
          ((physicalMidSteps decomp P s).map fun st =>
            let tr := st.toTransition cert P
            (tr.faceTerms.toList.map fun p => (p.2 : ℝ) * fVal p.1).sum +
            (tr.bndTerms.toList.map fun p => (p.2 : ℝ) * bVal p.1).sum +
            evalScaledPiFracs cert.den tr.piAngleTerms.toList +
            (tr.nEq : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den).sum =
          ((physicalMidSteps decomp P s).map fun st =>
            (st.faceKeys.map fun fk => fVal (P.faceIdx fk)).sum).sum +
          ((physicalMidSteps decomp P s).map fun st =>
            (st.bndKeys.map fun bk => bVal (P.bndIdx bk)).sum).sum := by
        have heq_l : ((physicalMidSteps decomp P s).map fun st =>
            let tr := st.toTransition cert P
            (tr.faceTerms.toList.map fun p => (p.2 : ℝ) * fVal p.1).sum +
            (tr.bndTerms.toList.map fun p => (p.2 : ℝ) * bVal p.1).sum +
            evalScaledPiFracs cert.den tr.piAngleTerms.toList +
            (tr.nEq : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den) =
            (physicalMidSteps decomp P s).map fun st =>
              (st.faceKeys.map fun fk => fVal (P.faceIdx fk)).sum +
              (st.bndKeys.map fun bk => bVal (P.bndIdx bk)).sum := by
          refine List.map_congr_left fun st hst => ?_
          dsimp only
          rw [hfT st, hbT st]
          unfold physicalMidSteps at hst; rw [List.mem_map] at hst
          obtain ⟨idx, _, rfl⟩ := hst
          split_ifs <;> simp [D1SpecStep.toTransition, evalScaledPiFracs]
        rw [heq_l]
        clear heq_l
        induction physicalMidSteps decomp P s with
        | nil => simp
        | cons hd tl ih => simp [ih]; ring
      rw [Finset.sum_congr rfl fun s _ => hmid_simp s, Finset.sum_add_distrib]
      -- Split each `mainStep j` cleanly into non-fan faces + fan faces + fan bnds + piAngle + nEq.
      let mainNonFanF (j : Fin decomp.ring.k) : ℝ :=
        ((match decomp.stepKind j with
          | .c0 o =>
              let gL := min (fanDegree D (decomp.ring.ring j)) 2
              let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
              [D1FaceKey.zss .c0 gL gR,
               .sso (ownerRoleOf decomp P o) .c0 (decide (1 ≤ gL ∧ 1 ≤ gR)) (.R, gL) (.R, gR)]
          | .c1 t oL oR _ _ =>
              let gL := min (fanDegree D (decomp.ring.ring j)) 2
              let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
              let gT := (shellLabelOf decomp cert t).2
              [D1FaceKey.zss .c1 gL gR, .sss1 gL gR gT,
               .sso (ownerRoleOf decomp P oL) .e1 false (.R, gL) (.T1, gT),
               .sso (ownerRoleOf decomp P oR) .e1 false (.T1, gT) (.R, gR)]
          | .c2L a b oL oM oR _ _ _ _ =>
              let gL := min (fanDegree D (decomp.ring.ring j)) 2
              let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
              let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
              [D1FaceKey.zss .c2 gL gR, .sss2aL gL gR gB, .sss2bL gL gB gA,
               .sso (ownerRoleOf decomp P oL) .RA false (.R, gL) (.A, gA),
               .sso (ownerRoleOf decomp P oM) .AB false (.A, gA) (.B, gB),
               .sso (ownerRoleOf decomp P oR) .RBo false (.B, gB) (.R, gR)]
          | .c2R a b oL oM oR _ _ _ _ =>
              let gL := min (fanDegree D (decomp.ring.ring j)) 2
              let gR := min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2
              let gA := min (fanDegree D a) 2; let gB := min (fanDegree D b) 2
              [D1FaceKey.zss .c2 gL gR, .sss2aR gL gR gB, .sss2bR gR gA gB,
               .sso (ownerRoleOf decomp P oL) .RBo false (.R, gL) (.B, gB),
               .sso (ownerRoleOf decomp P oM) .AB false (.B, gB) (.A, gA),
               .sso (ownerRoleOf decomp P oR) .RA false (.A, gA) (.R, gR)]).map
          fun fk => fVal (P.faceIdx fk)).sum
      let sFanF (s : Fin D.m) : ℝ :=
        ((fanChoiceFaceKeys (ownerRoleOf decomp P (decomp.fanStart s))
          (ownerRoleOf decomp P (ownerStep D (fanDegree D s) (decomp.fanStart s)))
          (shellLabelOf decomp cert s) (physicalFanChoice decomp P s)).map
          fun fk => fVal (P.faceIdx fk)).sum
      let sFanB (s : Fin D.m) : ℝ :=
        ((fanChoiceBndKeys (ownerRoleOf decomp P (decomp.fanStart s))
          (ownerRoleOf decomp P (ownerStep D (fanDegree D s) (decomp.fanStart s)))
          (physicalFanChoice decomp P s)).map
          fun bk => bVal (P.bndIdx bk)).sum
      let sAng (s : Fin D.m) : ℝ :=
        (-2) * Real.pi * ((P.pS (shellLabelOf decomp cert s) : ℝ) / (cert.den : ℝ))
      have hmain_pt (j : Fin decomp.ring.k) :
          (let tr := (physicalMainStep decomp P j).toTransition cert P
           (tr.faceTerms.toList.map fun p => (p.2 : ℝ) * fVal p.1).sum +
           (tr.bndTerms.toList.map fun p => (p.2 : ℝ) * bVal p.1).sum +
           evalScaledPiFracs cert.den tr.piAngleTerms.toList +
           (tr.nEq : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den) =
          mainNonFanF j +
          (match decomp.stepKind j with
           | .c0 _ => sFanF (decomp.ring.ring j)
           | .c1 t _ _ _ _ => sFanF (decomp.ring.ring j) + sFanF t
           | .c2L a b _ _ _ _ _ _ _ => sFanF (decomp.ring.ring j) + sFanF a + sFanF b
           | .c2R a b _ _ _ _ _ _ _ => sFanF (decomp.ring.ring j) + sFanF b + sFanF a) +
          (match decomp.stepKind j with
           | .c0 _ => sFanB (decomp.ring.ring j)
           | .c1 t _ _ _ _ => sFanB (decomp.ring.ring j) + sFanB t
           | .c2L a b _ _ _ _ _ _ _ => sFanB (decomp.ring.ring j) + sFanB a + sFanB b
           | .c2R a b _ _ _ _ _ _ _ => sFanB (decomp.ring.ring j) + sFanB b + sFanB a) +
          (match decomp.stepKind j with
           | .c0 _ => sAng (decomp.ring.ring j)
           | .c1 t _ _ _ _ => sAng (decomp.ring.ring j) + sAng t
           | .c2L a b _ _ _ _ _ _ _ => sAng (decomp.ring.ring j) + sAng a + sAng b
           | .c2R a b _ _ _ _ _ _ _ => sAng (decomp.ring.ring j) + sAng b + sAng a) +
          (if j ∈ activeC0 then evalEqmFactor q30Num q30Den cert.muM cert.den else 0) := by
        dsimp only
        rw [hfT, hbT]
        have hre := decomp.ring_fan_end j
        have hpf := decomp.pocket_fans j
        have hlabR : shellLabelOf decomp cert (decomp.ring.ring j) = (.R, min (fanDegree D (decomp.ring.ring j)) 2) := by
          unfold shellLabelOf; rw [shellKindOf_ring decomp j]
        cases hsk : decomp.stepKind j with
        | c0 o =>
          rw [hsk] at hre
          have hmemA : j ∈ activeC0 ↔ decide (1 ≤ min (fanDegree D (decomp.ring.ring j)) 2 ∧
              1 ≤ min (fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j))) 2) = true := by
            simp [activeC0, hsk]
          simp only [physicalMainStep, hsk, D1SpecStep.faceKeys, D1SpecStep.bndKeys,
            D1SpecStep.toTransition, mainNonFanF, sFanF, sFanB, sAng, D1StepKind.entryOwner,
            List.map_append, List.sum_append, evalScaledPiFracs, hre, hlabR, hmemA]
          split_ifs <;> simp <;> ring
        | c1 t oL oR fL fR =>
          rw [hsk] at hre hpf
          have hlabT : shellLabelOf decomp cert t = (.T1, (shellLabelOf decomp cert t).2) := by
            unfold shellLabelOf; rw [shellKindOf_c1 decomp hsk]
          have hnotA : j ∉ activeC0 := by simp [activeC0, hsk]
          simp only [physicalMainStep, hsk, D1SpecStep.faceKeys, D1SpecStep.bndKeys,
            D1SpecStep.toTransition, mainNonFanF, sFanF, sFanB, sAng, D1StepKind.entryOwner,
            List.map_append, List.sum_append, evalScaledPiFracs, hre, hpf.1, hpf.2, hlabR,
            hnotA, ↓reduceIte]
          rw [hlabT]
          ring
        | c2L a b oL oM oR fSSS2 fL fM fR =>
          rw [hsk] at hre hpf
          have hlabA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by
            unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).1]
          have hlabB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by
            unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).2]
          have hnotA : j ∉ activeC0 := by simp [activeC0, hsk]
          simp only [physicalMainStep, hsk, D1SpecStep.faceKeys, D1SpecStep.bndKeys,
            D1SpecStep.toTransition, mainNonFanF, sFanF, sFanB, sAng, D1StepKind.entryOwner,
            List.map_append, List.sum_append, evalScaledPiFracs, hre, hpf.1, hpf.2.1,
            hpf.2.2.1, hpf.2.2.2, hlabR, hlabA, hlabB, hnotA, ↓reduceIte]
          ring
        | c2R a b oL oM oR fSSS2 fL fM fR =>
          rw [hsk] at hre hpf
          have hlabA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by
            unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).1]
          have hlabB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by
            unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).2]
          have hnotA : j ∉ activeC0 := by simp [activeC0, hsk]
          simp only [physicalMainStep, hsk, D1SpecStep.faceKeys, D1SpecStep.bndKeys,
            D1SpecStep.toTransition, mainNonFanF, sFanF, sFanB, sAng, D1StepKind.entryOwner,
            List.map_append, List.sum_append, evalScaledPiFracs, hre, hpf.1, hpf.2.1,
            hpf.2.2.1, hpf.2.2.2, hlabR, hlabA, hlabB, hnotA, ↓reduceIte]
          ring
      dsimp only [Function.comp_def]
      rw [Finset.sum_congr rfl fun j _ => hmain_pt j]
      simp only [Finset.sum_add_distrib, ← hsum_shell_by_step sFanF, ← hsum_shell_by_step sFanB,
        ← hsum_shell_by_step sAng]
      have hact_sum : (∑ j : Fin decomp.ring.k,
          if j ∈ activeC0 then evalEqmFactor q30Num q30Den cert.muM cert.den else 0) =
          (activeC0.card : ℝ) * evalEqmFactor q30Num q30Den cert.muM cert.den := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun j => j ∈ activeC0) = activeC0 := by ext x; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      rw [hact_sum]
      rw [Finset.sum_add_distrib] at hSOO_acc hBnd_acc
      linarith [hSOO_acc, hBnd_acc]
    rw [hspec_geom_eq, hglob]
    linarith [hstep_sum_le]
  · -- **2. `pi_telescoping`**
    rw [hsum_steps_eq _ (fun st hst => (hpick_mem st (hspecs_leg st hst)).2.2.2.2.1)]
    unfold specs physicalAllSpecSteps
    rw [List.map_append, List.sum_append, List.map_map, hsum_fin,
      List.map_flatMap, hsum_flatMap, hsum_shell]
    -- State potential `Pi(oIn, gL)` telescopes around `Fin decomp.ring.k`.
    let statePot (j : Fin decomp.ring.k) : ℝ :=
      (P.piState (ownerRoleOf decomp P (decomp.fanStart (decomp.ring.ring j)))
        (min (fanDegree D (decomp.ring.ring j)) 2) : ℝ) / (cert.denPi : ℝ)
    have hstate_tel : (∑ j : Fin decomp.ring.k, (statePot (finRotate decomp.ring.k j) - statePot j)) = 0 :=
      cyclic_potential_telescoping statePot (fun j => j)
    let sFanPi (s : Fin D.m) : ℝ :=
      (-fanChoiceEdgeCount (physicalFanChoice decomp P s) : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ)) +
      evalScaledFracs cert.denPi (fanChoicePiTerms P (shellLabelOf decomp cert s) (physicalFanChoice decomp P s))
    have hmain_pi (j : Fin decomp.ring.k) :
        evalScaledFracs cert.denPi ((physicalMainStep decomp P j).toTransition cert P).piTerms.toList =
        -((cert.hCyc : ℝ) / (cert.denPi : ℝ)) + (statePot (finRotate decomp.ring.k j) - statePot j) +
        (match decomp.stepKind j with
         | .c0 _ => sFanPi (decomp.ring.ring j)
         | .c1 t _ _ _ _ => sFanPi (decomp.ring.ring j) + sFanPi t
         | .c2L a b _ _ _ _ _ _ _ => sFanPi (decomp.ring.ring j) + sFanPi a + sFanPi b
         | .c2R a b _ _ _ _ _ _ _ => sFanPi (decomp.ring.ring j) + sFanPi b + sFanPi a) := by
      have hrs := decomp.ring_fan_start (finRotate decomp.ring.k j)
      rw [ringPrev_finRotate decomp.ring.k_pos j] at hrs
      have hlabR : shellLabelOf decomp cert (decomp.ring.ring j) = (.R, min (fanDegree D (decomp.ring.ring j)) 2) := by
        unfold shellLabelOf; rw [shellKindOf_ring decomp j]
      have heval_app (l₁ l₂ : List (Int × Int)) :
          evalScaledFracs cert.denPi (l₁ ++ l₂) = evalScaledFracs cert.denPi l₁ + evalScaledFracs cert.denPi l₂ := by
        induction l₁ with
        | nil => simp [evalScaledFracs]
        | cons hd tl ih => rcases hd with ⟨c, n⟩; simp [evalScaledFracs, ih]; ring
      have htoList {α : Type} (l : List α) : l.toArray.toList = l := rfl
      cases hsk : decomp.stepKind j with
      | c0 o =>
        rw [hsk] at hrs
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          heval_app, evalScaledFracs, statePot, sFanPi, hlabR, hrs, D1StepKind.exitOwner]
        push_cast; ring
      | c1 t oL oR fL fR =>
        rw [hsk] at hrs
        have hlabT : shellLabelOf decomp cert t = (.T1, (shellLabelOf decomp cert t).2) := by
          unfold shellLabelOf; rw [shellKindOf_c1 decomp hsk]
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          heval_app, evalScaledFracs, statePot, sFanPi, hlabR, hrs, D1StepKind.exitOwner]
        rw [hlabT]
        push_cast; ring
      | c2L a b oL oM oR fSSS2 fL fM fR =>
        rw [hsk] at hrs
        have hlabA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by
          unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).1]
        have hlabB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by
          unfold shellLabelOf; rw [(shellKindOf_c2L decomp hsk).2]
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          heval_app, evalScaledFracs, statePot, sFanPi, hlabR, hlabA, hlabB, hrs, D1StepKind.exitOwner]
        push_cast; ring
      | c2R a b oL oM oR fSSS2 fL fM fR =>
        rw [hsk] at hrs
        have hlabA : shellLabelOf decomp cert a = (.A, min (fanDegree D a) 2) := by
          unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).1]
        have hlabB : shellLabelOf decomp cert b = (.B, min (fanDegree D b) 2) := by
          unfold shellLabelOf; rw [(shellKindOf_c2R decomp hsk).2]
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          heval_app, evalScaledFracs, statePot, sFanPi, hlabR, hlabA, hlabB, hrs, D1StepKind.exitOwner]
        push_cast; ring
    have hfan_tot :
        (∑ s ∈ ShellSites D,
          (sFanPi s + ((physicalMidSteps decomp P s).map fun st =>
            evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum)) =
        -((D.B : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ))) := by
      have hpt (s : Fin D.m) (hs : s ∈ ShellSites D) :
          sFanPi s + ((physicalMidSteps decomp P s).map fun st =>
            evalScaledFracs cert.denPi (st.toTransition cert P).piTerms.toList).sum =
          -((fanDegree D s : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ))) := by
        have hacc := (shell_fan_accounting decomp P hMatch hs rfl rfl fVal bVal).2.2
        simpa [sFanPi] using hacc
      rw [Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hB := fanDegree_sum_add_ooo_eq_B D
      rw [decomp.hClean, Finset.card_empty, add_zero] at hB
      have hBR : (∑ s ∈ ShellSites D, (fanDegree D s : ℝ)) = (D.B : ℝ) := by
        exact_mod_cast hB
      rw [hBR]
    dsimp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun j _ => hmain_pi j]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hstate_tel, add_zero, ← hsum_shell_by_step sFanPi]
    rw [Finset.sum_add_distrib] at hfan_tot
    rw [hMatch.k_eq, hMatch.B_eq]
    linarith [hfan_tot]
  · -- **3. `dual_balance`**
    rw [hsum_steps_eq _ (fun st hst => (hpick_mem st (hspecs_leg st hst)).2.2.2.1)]
    unfold specs physicalAllSpecSteps
    rw [List.map_append, List.sum_append, List.map_map, hsum_fin,
      List.map_flatMap, hsum_flatMap]
    have hmid_zero : ((shellOrder decomp).map fun s =>
        ((physicalMidSteps decomp P s).map fun st =>
          evalScaledFracs cert.den (st.toTransition cert P).dualTerms.toList).sum).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨s, _, rfl⟩ := hx
      refine List.sum_eq_zero fun y hy => ?_
      rw [List.mem_map] at hy
      obtain ⟨st, hst, rfl⟩ := hy
      unfold physicalMidSteps at hst; rw [List.mem_map] at hst
      obtain ⟨idx, _, rfl⟩ := hst
      split_ifs <;> simp [D1SpecStep.toTransition, evalScaledFracs]
    rw [hmid_zero, add_zero]
    have hcons := stepCount_conservation hR decomp
    have hc1_eq : 2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k) = c1StepCount decomp := by
      rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
    have hc2_eq : (cert.nTarget - 1 - cert.B - cert.k) - cert.h = c2StepCount decomp := by
      rw [hMatch.nTarget_eq, hMatch.B_eq, hMatch.k_eq, hMatch.h_eq, ← hcons.2.1]; omega
    have heval_app (l₁ l₂ : List (Int × Int)) :
        evalScaledFracs cert.den (l₁ ++ l₂) = evalScaledFracs cert.den l₁ + evalScaledFracs cert.den l₂ := by
      induction l₁ with
      | nil => simp [evalScaledFracs]
      | cons hd tl ih => rcases hd with ⟨c, n⟩; simp [evalScaledFracs, ih]; ring
    have heval_ite (b : Bool) (x : Int) :
        evalScaledFracs cert.den (if b = true then [(1, x)] else []) =
        if b = true then (x : ℝ) / (cert.den : ℝ) else 0 := by
      cases b <;> simp [evalScaledFracs]
    -- Split `dualTerms` of `physicalMainStep j` into `mu1`, `mu2`, `mu0`, `muT3`, `muR0`.
    have hmain_dual (j : Fin decomp.ring.k) :
        evalScaledFracs cert.den ((physicalMainStep decomp P j).toTransition cert P).dualTerms.toList =
        (if (decomp.stepKind j).isC1 then -((cert.mu1 : ℝ) / (cert.den : ℝ)) else 0) +
        (if (decomp.stepKind j).isC2 then -((cert.mu2 : ℝ) / (cert.den : ℝ)) else 0) +
        (if cert.hasZeroFan = true then
          (match decomp.stepKind j with
           | .c0 _ => if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0
           | .c1 t _ _ _ _ =>
               (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
               (if fanDegree D t = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0)
           | .c2L a b _ _ _ _ _ _ _ =>
               (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
               (if fanDegree D a = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
               (if fanDegree D b = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0)
           | .c2R a b _ _ _ _ _ _ _ =>
               (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
               (if fanDegree D b = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
               (if fanDegree D a = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0))
        else 0) +
        (if cert.gTMode == .tge3 then
          (match decomp.stepKind j with
           | .c1 t _ _ _ _ => if 3 ≤ fanDegree D t then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0
           | _ => 0)
        else 0) +
        (if cert.r0Mode != .all then
          (if (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0 then
            (cert.muR0 : ℝ) / (cert.den : ℝ) else 0)
        else 0) := by
      have hv := decomp.step_valid j
      have hmin0 (s : Fin D.m) : (min (fanDegree D s) 2 == 0) = decide (fanDegree D s = 0) := by
        by_cases h : fanDegree D s = 0 <;> simp [h]
      have hite_and (b : Bool) (P : Prop) [Decidable P] (v : ℝ) :
          (if (b && decide P) = true then v else 0) = if b = true then (if P then v else 0) else 0 := by
        cases b <;> by_cases hP : P <;> simp [hP]
      have htoList {α : Type} (l : List α) : l.toArray.toList = l := rfl
      cases hsk : decomp.stepKind j with
      | c0 o =>
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          D1StepKind.isC1, D1StepKind.isC2, heval_app, heval_ite, hmin0, hite_and,
          Bool.false_eq_true, ↓reduceIte, true_and, ite_self, add_zero]
        ring
      | c1 t oL oR fL fR =>
        rw [hsk] at hv
        have hgt1 : fanDegree D t ≠ 0 := by have := hv.2.2.1; omega
        have hgt3_iff : (cert.gTMode == .tge3 && ((shellLabelOf decomp cert t).2 == 3)) =
            (cert.gTMode == .tge3 && decide (3 ≤ fanDegree D t)) := by
          cases hgm : cert.gTMode with
          | all => rfl
          | tle2 => rfl
          | tge3 =>
            simp only [beq_self_eq_true, Bool.true_and, shellLabelOf, shellKindOf_c1 decomp hsk, hgm, ↓reduceIte]
            by_cases h3 : 3 ≤ fanDegree D t
            · simp [h3]
            · simp [h3]
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          D1StepKind.isC1, D1StepKind.isC2, heval_app, heval_ite, evalScaledFracs, hmin0, hgt1,
          hgt3_iff, hite_and, Bool.false_eq_true, ↓reduceIte, true_and, add_zero]
        ring
      | c2L a b oL oM oR fSSS2 fL fM fR =>
        rw [hsk] at hv
        have hga1 : fanDegree D a ≠ 0 := by have := hv.2.2.2.2.1; omega
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          D1StepKind.isC1, D1StepKind.isC2, heval_app, heval_ite, evalScaledFracs, hmin0, hga1,
          hite_and, Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
        by_cases h0 : cert.hasZeroFan = true <;> simp [h0]; ring
      | c2R a b oL oM oR fSSS2 fL fM fR =>
        rw [hsk] at hv
        have hga1 : fanDegree D a ≠ 0 := by have := hv.2.2.2.2.1; omega
        simp only [physicalMainStep, hsk, D1SpecStep.toTransition, htoList,
          D1StepKind.isC1, D1StepKind.isC2, heval_app, heval_ite, evalScaledFracs, hmin0, hga1,
          hite_and, Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
        by_cases h0 : cert.hasZeroFan = true <;> simp [h0]; ring
    dsimp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun j _ => hmain_dual j]
    simp only [Finset.sum_add_distrib]
    -- Evaluate each of the 5 sums cleanly.
    have hS1 : (∑ j : Fin decomp.ring.k,
        if (decomp.stepKind j).isC1 = true then -((cert.mu1 : ℝ) / (cert.den : ℝ)) else 0) =
        -((c1StepCount decomp : ℝ) * ((cert.mu1 : ℝ) / (cert.den : ℝ))) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; unfold c1StepCount; ring
    have hS2 : (∑ j : Fin decomp.ring.k,
        if (decomp.stepKind j).isC2 = true then -((cert.mu2 : ℝ) / (cert.den : ℝ)) else 0) =
        -((c2StepCount decomp : ℝ) * ((cert.mu2 : ℝ) / (cert.den : ℝ))) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; unfold c2StepCount; ring
    have hS0 : (if cert.hasZeroFan = true then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) ≤
        ∑ j : Fin decomp.ring.k,
          if cert.hasZeroFan = true then
            match decomp.stepKind j with
            | .c0 _ => if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0
            | .c1 t _ _ _ _ =>
                (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
                (if fanDegree D t = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0)
            | .c2L a b _ _ _ _ _ _ _ =>
                (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
                (if fanDegree D a = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
                (if fanDegree D b = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0)
            | .c2R a b _ _ _ _ _ _ _ =>
                (if fanDegree D (decomp.ring.ring j) = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
                (if fanDegree D b = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) +
                (if fanDegree D a = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0)
          else 0 := by
      by_cases h0 : cert.hasZeroFan = true
      · simp only [h0, ↓reduceIte]
        rw [← hsum_shell_by_step (fun s => if fanDegree D s = 0 then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h1 : (1 : ℝ) ≤ (zeroFanCount D : ℝ) := by exact_mod_cast (hMatch.zeroFan_iff.mp h0)
        have hnn : (0 : ℝ) ≤ (cert.mu0 : ℝ) / (cert.den : ℝ) :=
          div_nonneg (by exact_mod_cast hCert.mu0_nonneg h0) hden_pos.le
        change (cert.mu0 : ℝ) / (cert.den : ℝ) ≤ (zeroFanCount D : ℝ) * ((cert.mu0 : ℝ) / (cert.den : ℝ))
        nlinarith
      · simp [h0]
    have hST3 : (if (cert.gTMode == .tge3) = true then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0) ≤
        ∑ j : Fin decomp.ring.k,
          if (cert.gTMode == .tge3) = true then
            match decomp.stepKind j with
            | .c1 t _ _ _ _ => if 3 ≤ fanDegree D t then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0
            | _ => 0
          else 0 := by
      cases hgt : cert.gTMode with
      | all => simp
      | tle2 => simp
      | tge3 =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hm := hMatch.gT_match; rw [hgt] at hm
        obtain ⟨j0, t0, oL0, oR0, fL0, fR0, hj0, h30⟩ := hm
        have hnn : (0 : ℝ) ≤ (cert.muT3 : ℝ) / (cert.den : ℝ) :=
          div_nonneg (by exact_mod_cast hCert.muT3_nonneg hgt) hden_pos.le
        have hle := Finset.single_le_sum (f := fun j =>
            match decomp.stepKind j with
            | .c1 t _ _ _ _ => if 3 ≤ fanDegree D t then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0
            | _ => 0)
          (fun j _ => by cases decomp.stepKind j <;> simp; split_ifs <;> linarith)
          (Finset.mem_univ j0)
        simpa [hj0, h30] using hle
    have hSR0 : (r0ModeCoeff cert.r0Mode : ℝ) * ((cert.muR0 : ℝ) / (cert.den : ℝ)) ≤
        ∑ j : Fin decomp.ring.k,
          if (cert.r0Mode != .all) = true then
            if (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0 then
              (cert.muR0 : ℝ) / (cert.den : ℝ) else 0
          else 0 := by
      cases hr0 : cert.r0Mode with
      | all => simp [r0ModeCoeff]
      | eq2 =>
        simp only [r0ModeCoeff, Int.cast_one, one_mul, bne_iff_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hm := hMatch.r0Mode_match; rw [hr0] at hm
        have hc2m := hMatch.c2Mode_match; rw [hm.1] at hc2m
        have hcard1 : (Finset.univ.filter fun j : Fin decomp.ring.k =>
            (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0).card = 1 := by
          have hsub : (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) ⊆
              (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) := by
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc2m.2 j (Finset.mem_filter.mp hj).2).1⟩
          have hsdiff : (Finset.univ.filter fun j : Fin decomp.ring.k =>
              (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0) =
              (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) \
              (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            cases (decomp.stepKind j).isC2 <;> simp
          have hunion := Finset.sdiff_union_of_subset hsub
          have hdisj : Disjoint
              ((Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) \
                (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true))
              (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) :=
            Finset.sdiff_disjoint
          have hadd := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hadd
          rw [hsdiff]
          have h1 : (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0).card = 2 := hm.2
          have h2 : (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true).card = 1 := hc2m.1
          omega
        rw [hcard1]; simp
      | ge3 =>
        simp only [r0ModeCoeff, Int.cast_ofNat, bne_iff_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hm := hMatch.r0Mode_match; rw [hr0] at hm
        have hc2m := hMatch.c2Mode_match; rw [hm.1] at hc2m
        have hcard2 : 2 ≤ (Finset.univ.filter fun j : Fin decomp.ring.k =>
            (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0).card := by
          have hsub : (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) ⊆
              (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) := by
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc2m.2 j (Finset.mem_filter.mp hj).2).1⟩
          have hsdiff : (Finset.univ.filter fun j : Fin decomp.ring.k =>
              (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0) =
              (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) \
              (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
            cases (decomp.stepKind j).isC2 <;> simp
          have hunion := Finset.sdiff_union_of_subset hsub
          have hdisj : Disjoint
              ((Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0) \
                (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true))
              (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true) :=
            Finset.sdiff_disjoint
          have hadd := Finset.card_union_of_disjoint hdisj
          rw [hunion] at hadd
          rw [hsdiff]
          have h1 : 3 ≤ (Finset.univ.filter fun j : Fin decomp.ring.k => fanDegree D (decomp.ring.ring j) = 0).card := hm.2
          have h2 : (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true).card = 1 := hc2m.1
          omega
        have hnn : (0 : ℝ) ≤ (cert.muR0 : ℝ) / (cert.den : ℝ) :=
          div_nonneg (by exact_mod_cast hCert.muR0_nonneg hr0) hden_pos.le
        have h2R : (2 : ℝ) ≤ ((Finset.univ.filter fun j : Fin decomp.ring.k =>
            (decomp.stepKind j).isC2 = false ∧ fanDegree D (decomp.ring.ring j) = 0).card : ℝ) := by
          exact_mod_cast hcard2
        nlinarith
    rw [hc1_eq, hc2_eq, hS1, hS2]
    linarith [hS0, hST3, hSR0]

/-- **Pure-Ring Forward Constructor (`pureShellSites D = ∅`)**:
constructs `D1PhysicalRing D q30Num q30Den cert` directly from `D`, `ResidualTarget D`,
`RegimeD1Clean D`, `pureShellSites D = ∅`, `oooBoundaryEdges D = ∅`, and `NoBoundaryChords D`
with zero external pocket decomposition hypothesis (via `D1PocketDecomposition.ofPureRing`). -/
def d1PhysicalRing_of_pure_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hPure : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅) (hNoChord : NoBoundaryChords D)
    (cert : D1RingLeafCert)
    (hMatch : MatchesD1Row (D1PocketDecomposition.ofPureRing D hT hR hPure hClean hNoChord) cert)
    (hCert : OracleCertified cert)
    (hSlab : cert.slab.Contains
      (scaledNormRadius D (D1PocketDecomposition.ofPureRing D hT hR hPure hClean hNoChord).ring.v0)) :
    D1PhysicalRing D q30Num q30Den cert :=
  d1PhysicalRing_of_cover D hT hR
    (D1PocketDecomposition.ofPureRing D hT hR hPure hClean hNoChord) cert hMatch hCert hSlab

/-- **Unconditional Single-Deep Slab-Partition Exclusion (Tight Band `[0, 5 - Q_0]`)**:
on ANY clean single-deep strict 30-disk cover `D: RadialStrictVoronoiCover 30 radius`
(`ResidualTarget D`, `RegimeD1Clean D`) with `decomp: D1PocketDecomposition D`, since
`0 ≤ scaledNormRadius D v_0 < 5 - Q_0`, ANY certified slab partition covering `[0, 5 - Q_0]`
whose leaves are `OracleCertified` and match `decomp` immediately yields `False`. -/
theorem d1_clean_cover_excluded_of_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D)
    {sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition q30Num q30Den sLo sHi leaves = true)
    (hsLo : sLo ≤ 0) (hsHi : 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ))
    (hCert : ∀ cert ∈ leaves, OracleCertified cert)
    (hMatch : ∀ cert ∈ leaves, MatchesD1Row decomp cert) : False := by
  have hs0 := unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hR.2.1 decomp.ring.v0_mem_deep
  have hlo : (sLo : ℝ) / (S : ℝ) ≤ scaledNormRadius D decomp.ring.v0 :=
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsLo) S_pos_real.le).trans hs0.1
  have hhi : scaledNormRadius D decomp.ring.v0 ≤ (sHi : ℝ) / (S : ℝ) :=
    hs0.2.1.le.trans hsHi
  exact d1_physical_ring_excluded D hpart hlo hhi fun cert hmem hcont =>
    d1PhysicalRing_of_cover D hT hR decomp cert (hMatch cert hmem) (hCert cert hmem) hcont

/-- **Unconditional Single-Deep Slab-Partition Exclusion (Full `[0, M_0]` Band)**:
direct corollary feeding `RealizationBridge.d1_deep_radius_slab_excluded`. -/
theorem d1_clean_cover_excluded_of_M0_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D)
    {sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition q30Num q30Den sLo sHi leaves = true)
    (hsLo : sLo ≤ 0) (hsHi : M0 ≤ (sHi : ℝ) / (S : ℝ))
    (hCert : ∀ cert ∈ leaves, OracleCertified cert)
    (hMatch : ∀ cert ∈ leaves, MatchesD1Row decomp cert) : False := by
  have h5_lt_M0 : 5 - Q0 ≤ M0 := by unfold M0; linarith [Q0_gt_four]
  exact d1_clean_cover_excluded_of_partition D hT hR decomp hpart hsLo
    (h5_lt_M0.trans hsHi) hCert hMatch

/-- **Pure-Ring Slab-Partition Exclusion Corollary (`pureShellSites D = ∅`)**:
closes any pure-ring clean single-deep cover directly without supplying a pocket decomposition. -/
theorem d1_pure_ring_excluded_of_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hPure : pureShellSites D = ∅) (hClean : oooBoundaryEdges D = ∅) (hNoChord : NoBoundaryChords D)
    {sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition q30Num q30Den sLo sHi leaves = true)
    (hsLo : sLo ≤ 0) (hsHi : 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ))
    (hCert : ∀ cert ∈ leaves, OracleCertified cert)
    (hMatch : ∀ cert ∈ leaves,
      MatchesD1Row (D1PocketDecomposition.ofPureRing D hT hR hPure hClean hNoChord) cert) :
    False :=
  d1_clean_cover_excluded_of_partition D hT hR
    (D1PocketDecomposition.ofPureRing D hT hR hPure hClean hNoChord)
    hpart hsLo hsHi hCert hMatch

/-- **Single-Leaf Exclusion Corollary**:
closes any clean single-deep cover matching a single certified `D1RingLeafCert` covering
`[0, 5 - Q_0]` (such as a unified non-split row certificate). -/
theorem d1_clean_cover_excluded_of_leaf (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert)
    (hleaf : checkD1RingLeaf q30Num q30Den cert = true)
    (hLo : cert.slab.lo ≤ 0) (hHi : 5 - Q0 ≤ (cert.slab.hi : ℝ) / (S : ℝ))
    (hCert : OracleCertified cert) (hMatch : MatchesD1Row decomp cert) : False := by
  have hs0 := unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hR.2.1 decomp.ring.v0_mem_deep
  have hcont : cert.slab.Contains (scaledNormRadius D decomp.ring.v0) :=
    ⟨(div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hLo) S_pos_real.le).trans hs0.1,
     hs0.2.1.le.trans hHi⟩
  have hring := d1PhysicalRing_of_cover D hT hR decomp cert hMatch hCert hcont
  exact DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier.d1_ring_leaf_sound hleaf hring.toRealization

end
end DiskCovering.N30.Lower.Residual.OneDeep.Realization
