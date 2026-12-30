module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
public import DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
public import DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.Energy.Graph.ClosedTurnGaps
public import DiskCovering.Energy.Graph.CyclicAngleTransport
public import DiskCovering.Energy.Graph.BoundaryGram
public import DiskCovering.Energy.Graph.RodBudget
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Energy.Analytic.SignedCircleTangent
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.N30.Lower.Geometry.ShortTurnPath
public import DiskCovering.N30.Lower.Geometry.RadialBoundaryIncidence
public import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
Physical realization bridges directly from a prepared radial strict Voronoi cover
`D: RadialStrictVoronoiCover 30 radius` into the three Milestone 3 / Milestone 4
verification back ends:

1. **`FAM_07` Candidate Graph-Isomorphism Bridge (`MatchesCandidateLeaf`)**:
   Whenever `D` has `D.B = 16`, `D.m = 30` and its actual Voronoi edge set
   `voronoiEdges D.center` is contained in the image of a candidate triangulation
   leaf `k: Fin 21` (with exact or cyclically shifted boundary-owner alignment),
   we build `MatchesCandidateLeaf D hB k` (or shifted `ShiftedOwnerOrder`) and
   conclude `False` via `Frontend.CandidateExit.candidate_leaf_excluded` /
   `StarAreaReduction.candidate_exit_contradiction_shifted`.

2. **`d = 1` Ring Physical Realization (`D1RingRealization`)**:
   Establishes unique-deep origin service (`0 ≤ s_0 < 1 < M_0`), bridges every
   actual scaled Voronoi face and boundary edge directly into `FaceAndRadialOracle`
   and `BoundaryOracle`, proves exact area, angle, edge-ray, radial-potential,
   and cyclic-potential telescoping (`FixedScaleBridge` B4–B6, `DirectedBoundary`,
   `VoronoiPositiveStar`, and `OneDeepRing.eqM_diamond_ineq`), and builds a
   genuine `OneDeepRing.D1RingRealization` closing via
   `OneDeepRing.d1_slab_partition_excluded`.

3. **K5 Physical Complex-Coordinate & Anchor-Turn Realization (`K5PhysicalState`)**:
   Constructs the exact complex site vector `z: Fin D.m → ℂ`, face witness
   vector `wFace: D.Face → ℂ`, unit anchor vector `anchor: Fin D.B → ℂ`, and
   unwrapped anchor angles `φ: Fin D.B → ℝ` directly from `D`, proving:
   - exact Voronoi edge length upper bounds `‖z i - z j‖² ≤ 4 D.rho² < 4 U_30²`
     and equal-radius rod budgets (`HermitianSchur.Atom.rod`, `RodBudget`),
   - exact empty-circle Delaunay (`del_cuts`) and anchor Voronoi half-plane
     (`avor_cuts`) inequalities,
   - exact radial caps (`cap_W`, `cap_c`) and `h`-hop boundary-footprint tangent
     inequalities (`anchor_footprint_tangents`) unconditionally for all `t > 0`,
   - exact 8-hop DBM turn lifting via `ShortTurnPath.prefix_eq_turn_of_edge_bound`,
     `IntegerDifferenceClosure.sound`, `ClosedTurnGaps`, and
     `CyclicAngleTransport.circle_transport`,
   - exact area, boundary-Gram, dihedral-Schur, and signed-circle tangent setup
     for `CircleAnchorArea`, `BoundaryGram`, `SharedSchurKernel`, and
     `SignedCircleTangent`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge

open DiskCovering.N30.Root (radius radius_pos radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four
   rho_lt_upperRadius rho_ge_lower rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq adjacent_of_face)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledWitness scaledNormRadius
   footprintHalfAngle scaledFootprintHalfAngle polarGap scaledPolarGap
   sqNorm_smul length_smul_of_pos sqDist_smul cross_smul angle_smul_of_pos
   owner_length_bounds owner_length_pos lemma_B1_sqNorm_lt lemma_B1_owner_length
   lemma_B1_radial_band lemma_B1_face_circumradius lemma_B3_scaled
   lemma_B4_ccw_order scaledFaceArea scaledSectorArea scaledSectorArea_eq_half_cross
   scaledSectorArea_normalized lemma_B5_area_telescoping starAngleLeft starAngleRight
   lemma_B5_sector_angle_sum lemma_B5_total_star_angle_sum
   lemma_B5_subfamily_telescoping lemma_B6_potential_telescoping
   lemma_B6_zero_fan_cancellation)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (ShiftedOwnerOrder candidate_exit_contradiction_shifted)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (CandidateLeaf candidateLeaf candidatePerm candidate_perm_boundary_aligned
   candidate_edges_allowed MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (RadialSlab D1Transition D1RingLeafCert evalScaledFracs evalScaledPiFracs
   evalEqmFactor evalD1TransitionReal evalD1ObjectiveReal evalD1ObjectiveIv
   D1OracleValid d1OracleValid_of_m2_oracles D1RingRealization
   checkD1RingLeaf checkD1SlabPartition d1_ring_leaf_sound
   d1_slab_partition_excluded eqM_diamond_ineq r0ModeCoeff)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec BoundaryDomain boundaryObj betaOfS chordSq halfChord dxI geomEtaI alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec FaceDomain faceObj triangle_inscribed_faceDomain)
open DiskCovering.N30.Lower.Candidate.Stress (Anchor Site)
open DiskCovering.N30.Lower.Candidate.Angles (boundarySite boundaryIndex PhysicalEdges)
open DiskCovering.N30.Lower.Classification (diagram_faces)
open DiskCovering.N30.Lower.Geometry.ShortTurnPath (prefix_eq_turn_of_edge_bound)
open DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry (next_eq_finRotate)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryCenterWinding (boundaryPoint_length turn_boundaryPoint)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outerEdges)
open DiskCovering.Geometry.Basic
  (cross dot dot_comm dot_le_length_mul length length_nonneg length_sq length_vsub_swap
   sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc angle_symm gram
  angle_pos_lt_pi_of_cross_pos cross_eq_of_nonneg)
open DiskCovering.Geometry.Basic.SignedAngle (abs_turn abs_value)
open DiskCovering.Geometry.Basic.TriangleChordAngles (actual_sine triangle_angle_sum)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace faceAngle)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (angle_sum_eq_two_pi)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (deepSites deep_contains_origin)
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps
  (prefixSum prefix_angle prefix_step prefix_all ofTurns ofTurns_eq ofTurns_sum prefix_ofTurns
   toTurns toTurns_gap)
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
  (anglePrefix Domain Data circle reflect sqDist_reflect circle_transport)
open DiskCovering.Energy.Graph.BoundaryGram (unit_pair_le corrected_response_lower)
open DiskCovering.Energy.Graph (weighted_rod_budget)
open DiskCovering.Energy.Analytic.CircleAnchorArea
  (area area_eq_sin sineArea_lower_two_pi_concave)
open DiskCovering.Energy.Analytic.SignedCircleTangent
  (pairSum pair_sum_lower lower_after_remainders)
open DiskCovering.Energy.Schur.Exact.HermitianSchur (Atom Terms eval)
open DiskCovering.Energy.Schur.SharedSchurKernel
  (Block LocatedBlock Update relabel reflected transportPoint dihedral_iff)
open DiskCovering.Exact.Root.IntegerDifferenceClosure (Edge matrixGet)
open scoped BigOperators Classical

/-! ## Section 1: `FAM_07` Candidate Graph-Isomorphism Bridge (`MatchesCandidateLeaf`) -/

/-- Every edge `(u, v)` recorded in every candidate leaf (`21` leaves × `71` edges)
is strictly ordered (`u < v < 30`). -/
def checkAllLeafEdgesOrdered : Bool :=
  (List.finRange 21).all fun k =>
    (candidateLeaf k).edges.toList.all fun e => e.1 < e.2 && e.2 < 30

theorem checkAllLeafEdgesOrdered_ok : checkAllLeafEdgesOrdered = true := by
  decide +kernel

theorem leaf_edge_ordered (k : Fin 21) {e : Nat × Nat}
    (he : e ∈ (candidateLeaf k).edges.toList) : e.1 < e.2 ∧ e.2 < 30 := by
  have hk := List.all_eq_true.mp checkAllLeafEdgesOrdered_ok k (List.mem_finRange k)
  have h := List.all_eq_true.mp hk e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Undirected image of all `71` triangulation edges of candidate leaf `k: Fin 21`
under a vertex bijection `φ: Fin 30 ≃ Fin m`. -/
def leafEdgeImage {m : ℕ} (φ : Fin 30 ≃ Fin m) (k : Fin 21) : Finset (Finset (Fin m)) :=
  ((candidateLeaf k).edges.toList.filterMap fun e =>
    if hu : e.1 < 30 then
      if hv : e.2 < 30 then some ({φ ⟨e.1, hu⟩, φ ⟨e.2, hv⟩} : Finset (Fin m))
      else none
    else none).toFinset

theorem hasEdge_of_mem_leafEdgeImage {m : ℕ} (φ : Fin 30 ≃ Fin m) (k : Fin 21)
    {u v : Fin 30} (hmem : ({φ u, φ v} : Finset (Fin m)) ∈ leafEdgeImage φ k) :
    (candidateLeaf k).hasEdge u.val v.val = true := by
  rw [leafEdgeImage, List.mem_toFinset, List.mem_filterMap] at hmem
  rcases hmem with ⟨e, heList, heSome⟩
  obtain ⟨hlt, hv30⟩ := leaf_edge_ordered k heList
  have hu30 : e.1 < 30 := lt_trans hlt hv30
  simp only [hu30, hv30, ↓reduceDIte, Option.some.injEq] at heSome
  have hpair : ({⟨e.1, hu30⟩, ⟨e.2, hv30⟩} : Finset (Fin 30)) = {u, v} := by
    have hmap : ({⟨e.1, hu30⟩, ⟨e.2, hv30⟩} : Finset (Fin 30)).map φ.toEmbedding =
        ({u, v} : Finset (Fin 30)).map φ.toEmbedding := by
      simpa using heSome
    exact Finset.map_injective φ.toEmbedding hmap
  have hmemU : u ∈ ({⟨e.1, hu30⟩, ⟨e.2, hv30⟩} : Finset (Fin 30)) := by rw [hpair]; simp
  have hmemV : v ∈ ({⟨e.1, hu30⟩, ⟨e.2, hv30⟩} : Finset (Fin 30)) := by rw [hpair]; simp
  have hmem1 : (⟨e.1, hu30⟩ : Fin 30) ∈ ({u, v} : Finset (Fin 30)) := by rw [← hpair]; simp
  have hmem2 : (⟨e.2, hv30⟩ : Fin 30) ∈ ({u, v} : Finset (Fin 30)) := by rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmemU hmemV hmem1 hmem2
  have hminmax : (min u.val v.val, max u.val v.val) = e := by
    rcases hmemU with rfl | rfl <;> rcases hmemV with rfl | rfl
    · rcases hmem2 with h | h <;> exact absurd (congrArg Fin.val h) (ne_of_gt hlt)
    · ext
      · exact Nat.min_eq_left hlt.le
      · exact Nat.max_eq_right hlt.le
    · ext
      · exact Nat.min_eq_right hlt.le
      · exact Nat.max_eq_left hlt.le
    · rcases hmem1 with h | h <;> exact absurd (congrArg Fin.val h) (ne_of_lt hlt)
  unfold CandidateLeaf.hasEdge
  rw [hminmax]
  simp [heList]

/-- Construct `MatchesCandidateLeaf D hB k` directly whenever `D`'s actual Voronoi
edges lie inside `leafEdgeImage φ k` and `φ` aligns the `16` boundary owners. -/
theorem matchesCandidateLeaf_of_edge_subset
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16) (k : Fin 21)
    (φ : Fin 30 ≃ Fin D.m)
    (hBound : ∀ j : Anchor, φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j))
    (hSub : voronoiEdges D.center ⊆ leafEdgeImage φ k) :
    MatchesCandidateLeaf D hB k :=
  ⟨φ, hBound, fun _ _ _ hedge => hasEdge_of_mem_leafEdgeImage φ k (hSub hedge)⟩

/-- Direct exclusion from actual Voronoi edge-set containment into candidate leaf `k`. -/
theorem candidate_edge_subset_excluded
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16) (k : Fin 21)
    (φ : Fin 30 ≃ Fin D.m)
    (hBound : ∀ j : Anchor, φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j))
    (hSub : voronoiEdges D.center ⊆ leafEdgeImage φ k) : False :=
  candidate_leaf_excluded k D hB (matchesCandidateLeaf_of_edge_subset D hB k φ hBound hSub)

/-- Construct `MatchesCandidateLeaf D hB k` directly from `VoronoiAdjacent` inclusion. -/
theorem matchesCandidateLeaf_of_adjacent
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16) (k : Fin 21)
    (φ : Fin 30 ≃ Fin D.m)
    (hBound : ∀ j : Anchor, φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j))
    (hAdj : ∀ u v : Fin 30, VoronoiAdjacent D.center (φ u) (φ v) →
      (candidateLeaf k).hasEdge u.val v.val = true) :
    MatchesCandidateLeaf D hB k := by
  refine ⟨φ, hBound, fun u v _ hedge => hAdj u v ?_⟩
  exact (pair_mem_voronoiEdges_iff D.center (φ u) (φ v)).mp hedge

/-- Direct exclusion from `VoronoiAdjacent` inclusion into candidate leaf `k`. -/
theorem candidate_adjacent_excluded
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16) (k : Fin 21)
    (φ : Fin 30 ≃ Fin D.m)
    (hBound : ∀ j : Anchor, φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB j))
    (hAdj : ∀ u v : Fin 30, VoronoiAdjacent D.center (φ u) (φ v) →
      (candidateLeaf k).hasEdge u.val v.val = true) : False :=
  candidate_leaf_excluded k D hB (matchesCandidateLeaf_of_adjacent D hB k φ hBound hAdj)

/-- **Cyclically Shifted `FAM_07` Candidate Graph-Isomorphism Exclusion**:
whenever `D` has `D.B = 16` and `φ: Fin 30 ≃ Fin D.m` aligns the `16` boundary
owners up to any CCW cyclic rotation `rot: Fin 16` while mapping every actual
Voronoi edge into `leafEdgeImage φ k`, `D` is immediately excluded (`False`). -/
theorem candidate_graph_iso_shifted_excluded
    (D : RadialStrictVoronoiCover 30 radius) (hB : D.B = 16) (k : Fin 21)
    (rot : Anchor) (φ : Fin 30 ≃ Fin D.m)
    (hBound : ∀ j : Anchor,
      φ (boundarySite j) = D.boundary.owner (boundaryIndex D hB (j + rot)))
    (hSub : voronoiEdges D.center ⊆ leafEdgeImage φ k) : False := by
  let E : Site ≃ Fin D.m := (candidatePerm k).trans φ
  have ho : ShiftedOwnerOrder D E hB ((candidateLeaf k).shift + rot) := by
    intro j
    change φ (candidatePerm k (boundarySite j)) = _
    rw [candidate_perm_boundary_aligned k j, hBound, add_assoc]
  have he : PhysicalEdges D E := by
    intro a b _ hedge
    exact candidate_edges_allowed k (hasEdge_of_mem_leafEdgeImage φ k (hSub hedge))
  exact candidate_exit_contradiction_shifted D E hB ((candidateLeaf k).shift + rot) ho he

/-- Explicit `D.m = 30, D.B = 16` wrapper taking a vertex permutation `ψ: Fin 30 ≃ Fin 30`
and arbitrary cyclic boundary rotation `rot: Fin 16`. -/
theorem candidate_fin30_excluded
    (D : RadialStrictVoronoiCover 30 radius) (hm : D.m = 30) (hB : D.B = 16) (k : Fin 21)
    (rot : Anchor) (ψ : Fin 30 ≃ Fin 30)
    (hBound : ∀ j : Anchor,
      (ψ (boundarySite j)).cast hm.symm = D.boundary.owner (boundaryIndex D hB (j + rot)))
    (hSub : voronoiEdges D.center ⊆ leafEdgeImage (ψ.trans (finCongr hm.symm)) k) : False :=
  candidate_graph_iso_shifted_excluded D hB k rot (ψ.trans (finCongr hm.symm)) hBound hSub

/-! ## Section 2: `d = 1` Ring Physical Realization (`D1RingRealization`) -/

noncomputable section

/-- When `deepCount D = 1` and `D.rho < 1/4`, the unique deep site `v_0` serves the
origin `(0, 0)` and satisfies `|c_{v_0}| ≤ D.rho`. -/
theorem unique_deep_serves_origin {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hquarter : D.rho < 1 / 4) (hd1 : deepCount D = 1) :
    ∃ v0 : Fin D.m,
      deepSites D.center = {v0} ∧
      v0 ∈ D.interiorSites ∧
      VoronoiCell D.center v0 (0, 0) ∧
      sqNorm (D.center v0) ≤ D.rho ^ 2 ∧
      length (D.center v0) ≤ D.rho := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hd1
  obtain ⟨u, hu_deep, hu_orig⟩ := deep_contains_origin (L := 1 / 4) D.covering hquarter
    (by norm_num) (by norm_num) (by linarith)
  have huv : u = v0 := by
    rw [hv0_eq, Finset.mem_singleton] at hu_deep
    exact hu_deep
  subst huv
  have hv0_int : u ∈ D.interiorSites := by
    rw [interiorSites_eq D]
    exact (Finset.mem_sdiff.mp (by rw [hv0_eq]; simp : u ∈ deepSites D.center)).1
  have hsq : sqNorm (D.center u) ≤ D.rho ^ 2 := by
    have hd := cell_distance_le D.covering hu_orig
    simpa [sqDist, sqNorm] using hd
  have hlen : length (D.center u) ≤ D.rho := by
    have h1 := length_sq (D.center u)
    have h2 := length_nonneg (D.center u)
    have h3 := D.radius_nonneg
    nlinarith
  exact ⟨u, hv0_eq, hv0_int, hu_orig, hsq, hlen⟩

/-- For any `d = 1` strict cover below `upperRadius`, the unique deep site `v_0`
has normalized scaled radius `s_0 = |c'_{v_0}| / upperRadius ∈ [0, 1) ⊂ [0, M_0]`. -/
theorem unique_deep_scaledNormRadius_bounds {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (hd1 : deepCount D = 1) :
    ∃ v0 : Fin D.m,
      deepSites D.center = {v0} ∧
      v0 ∈ D.interiorSites ∧
      0 ≤ scaledNormRadius D v0 ∧
      scaledNormRadius D v0 < 1 ∧
      scaledNormRadius D v0 < M0 ∧
      0 ≤ length (scaledCenter D v0) ∧
      length (scaledCenter D v0) < upperRadius := by
  obtain ⟨v0, hv0_eq, hv0_int, _, _, hlen⟩ :=
    unique_deep_serves_origin D (hU.trans upperRadius_lt_quarter) hd1
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hsc_len : length (scaledCenter D v0) = scaleFactor D.rho * length (D.center v0) :=
    length_smul_of_pos hlam.1 (D.center v0)
  have hsc_lt : length (scaledCenter D v0) < upperRadius := by
    rw [hsc_len]
    have h1 : scaleFactor D.rho * length (D.center v0) ≤ scaleFactor D.rho * D.rho :=
      mul_le_mul_of_nonneg_left hlen hlam.1.le
    have h2 : scaleFactor D.rho * D.rho < upperRadius := by nlinarith [D.radius_nonneg]
    exact h1.trans_lt h2
  have hsr_nn : 0 ≤ scaledNormRadius D v0 :=
    div_nonneg (length_nonneg _) hu0.le
  have hsr_lt1 : scaledNormRadius D v0 < 1 := by
    unfold scaledNormRadius
    exact (div_lt_one hu0).mpr hsc_lt
  have hM0_gt3 : (3 : ℝ) < M0 := by
    unfold M0
    linarith [Q0_gt_four]
  exact ⟨v0, hv0_eq, hv0_int, hsr_nn, hsr_lt1, by linarith, length_nonneg _, hsc_lt⟩

/-! ### Physical M2 Oracle Bridges (`FaceAndRadialOracle` & `BoundaryOracle`) -/

/-- Exact inscribed-triangle area identity: for any non-degenerate triangle
inscribed in a circle of radius `R ≥ 0`, its unsigned area equals
`2 R² sin θ_0 sin θ_1 sin θ_2`. -/
theorem inscribed_triangle_area_eq_trig {a b c o : Point} {R : ℝ}
    (hR : 0 ≤ R) (ha : sqDist a o = R ^ 2) (hb : sqDist b o = R ^ 2) (hc : sqDist c o = R ^ 2)
    (hne : cross (vsub b a) (vsub c a) ≠ 0) :
    |cross (vsub b a) (vsub c a)| / 2 =
      2 * R ^ 2 * Real.sin (angle (vsub b a) (vsub c a)) *
        Real.sin (angle (vsub c b) (vsub a b)) *
        Real.sin (angle (vsub a c) (vsub b c)) := by
  have hnB : cross (vsub c b) (vsub a b) ≠ 0 := by
    have he : cross (vsub c b) (vsub a b) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]; ring
    rwa [he]
  have hnC : cross (vsub a c) (vsub b c) ≠ 0 := by
    have he : cross (vsub a c) (vsub b c) = cross (vsub b a) (vsub c a) := by
      dsimp [cross, vsub]; ring
    rwa [he]
  have hB : length (vsub c a) = 2 * R * Real.sin (angle (vsub c b) (vsub a b)) :=
    actual_sine hR hb hc ha hnB
  have hC : length (vsub a b) = 2 * R * Real.sin (angle (vsub a c) (vsub b c)) :=
    actual_sine hR hc ha hb hnC
  have hba : length (vsub b a) = 2 * R * Real.sin (angle (vsub a c) (vsub b c)) := by
    rw [length_vsub_swap]; exact hC
  have hcross : |cross (vsub b a) (vsub c a)| =
      length (vsub b a) * length (vsub c a) * Real.sin (angle (vsub b a) (vsub c a)) := by
    by_cases hp : 0 ≤ cross (vsub b a) (vsub c a)
    · rw [abs_of_nonneg hp]; exact cross_eq_of_nonneg hp
    · rw [abs_of_neg (lt_of_not_ge hp),
          Geometry.Basic.VectorAngle.cross_eq_of_nonpos (le_of_not_ge hp), neg_neg]
  rw [hcross, hba, hB]
  ring

/-- Every actual Voronoi face `f: D.Face` with vertices `a, b, c ∈ f.val` realizes
a point in `FaceAndRadialOracle.FaceDomain false`, with normalized circumradius
`ρ_f < 1`, exact normalized half-chords `ρ_f sin θ_k`, and exact normalized area
`2 ρ_f² sin θ_0 sin θ_1 sin θ_2`. -/
theorem scaledFace_in_faceDomain {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (f : D.Face) {a b c : Fin D.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val) :
    let pa := scaledCenter D a
    let pb := scaledCenter D b
    let pc := scaledCenter D c
    let Rf := length (vsub (scaledWitness D f) pa)
    let ρf := Rf / upperRadius
    let t0 := angle (vsub pb pa) (vsub pc pa)
    let t1 := angle (vsub pc pb) (vsub pa pb)
    let t2 := angle (vsub pa pc) (vsub pb pc)
    FaceDomain false ρf t0 t1 t2 ∧
      ρf < 1 ∧
      length (vsub pb pc) / (2 * upperRadius) = ρf * Real.sin t0 ∧
      |cross (vsub pb pa) (vsub pc pa)| / (2 * upperRadius ^ 2) =
        2 * ρf ^ 2 * Real.sin t0 * Real.sin t1 * Real.sin t2 := by
  intro pa pb pc Rf ρf t0 t1 t2
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hRf_nn : 0 ≤ Rf := length_nonneg _
  have hρ_lt : ρf < 1 := lemma_B1_face_circumradius D hU f ha
  have hRf_le : Rf ≤ upperRadius := ((div_lt_one hu0).mp hρ_lt).le
  have hsq_a : sqDist pa (scaledWitness D f) = Rf ^ 2 := by
    dsimp [Rf, length]
    rw [Real.sq_sqrt (sqNorm_nonneg _)]
    dsimp [sqDist, sqNorm, vsub]
    ring
  have hsq_b : sqDist pb (scaledWitness D f) = Rf ^ 2 := by
    rw [← hsq_a, sqDist_swap, sqDist_swap pa]
    dsimp [pa, pb, scaledCenter, scaledWitness]
    rw [sqDist_smul, sqDist_smul, D.witness_equal_distance f hb ha]
  have hsq_c : sqDist pc (scaledWitness D f) = Rf ^ 2 := by
    rw [← hsq_a, sqDist_swap, sqDist_swap pa]
    dsimp [pa, pc, scaledCenter, scaledWitness]
    rw [sqDist_smul, sqDist_smul, D.witness_equal_distance f hc ha]
  have hne : cross (vsub pb pa) (vsub pc pa) ≠ 0 := by
    have h1 : vsub pb pa = scaleFactor D.rho • vsub (D.center b) (D.center a) := by
      ext <;> dsimp [pa, pb, scaledCenter, vsub, Prod.smul_mk] <;> ring
    have h2 : vsub pc pa = scaleFactor D.rho • vsub (D.center c) (D.center a) := by
      ext <;> dsimp [pa, pc, scaledCenter, vsub, Prod.smul_mk] <;> ring
    rw [h1, h2, cross_smul]
    exact mul_ne_zero (pow_ne_zero 2 hlam.1.ne')
      (D.normalizedCover.no_three_collinear a b c hab hbc hac)
  have htri := triangle_inscribed_faceDomain hRf_nn hu0 hRf_le hsq_a hsq_b hsq_c hne
  have harea := inscribed_triangle_area_eq_trig hRf_nn hsq_a hsq_b hsq_c hne
  refine ⟨htri.1, hρ_lt, htri.2, ?_⟩
  have hdiv : |cross (vsub pb pa) (vsub pc pa)| / (2 * upperRadius ^ 2) =
      (|cross (vsub pb pa) (vsub pc pa)| / 2) / upperRadius ^ 2 := by ring
  rw [hdiv, harea]
  dsimp [ρf]
  ring

/-- Exact bridge between `FixedScaleBridge.scaledFootprintHalfAngle` and
`BoundaryOracle.betaOfS Q0`. -/
theorem scaledFootprintHalfAngle_eq_betaOfS {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (i : Fin D.m) :
    scaledFootprintHalfAngle D i = betaOfS Q0 (scaledNormRadius D i) := by
  have hu0 : 0 < upperRadius := upperRadius_pos
  unfold scaledFootprintHalfAngle DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle
    DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.cosine betaOfS Q0 scaledNormRadius
  congr 1
  field_simp [hu0.ne']

/-- Exact bridge between squared scaled chord distance and `BoundaryOracle.chordSq`. -/
theorem scaledChordSq_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    sqDist (scaledCenter D i) (scaledCenter D j) / upperRadius ^ 2 =
      chordSq (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k) := by
  intro i j
  have hu0 : 0 < upperRadius := upperRadius_pos
  let ci := scaledCenter D i
  let cj := scaledCenter D j
  have hpos : 0 < cross ci cj := (lemma_B4_ccw_order D hU).2.1 k
  have hgap : scaledPolarGap D k = angle ci cj := by
    change (if 0 ≤ cross ci cj then angle ci cj else -angle ci cj) = angle ci cj
    simp [hpos.le]
  have hdist : sqDist ci cj =
      length ci ^ 2 + length cj ^ 2 - 2 * length ci * length cj * Real.cos (scaledPolarGap D k) := by
    rw [sqDist_eq, ← length_sq ci, ← length_sq cj, gram ci cj, hgap]
    ring
  have hcos : Real.cos (scaledPolarGap D k) = 1 - 2 * (Real.sin (scaledPolarGap D k / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul' (scaledPolarGap D k / 2)
    have harg : 2 * (scaledPolarGap D k / 2) = scaledPolarGap D k := by ring
    rw [harg] at h2
    linarith [Real.sin_sq_add_cos_sq (scaledPolarGap D k / 2)]
  rw [hdist, hcos]
  unfold chordSq scaledNormRadius
  field_simp [hu0.ne']
  ring

/-- Every adjacent scaled boundary-owner chord has normalized squared length `< 4`. -/
theorem scaledChordSq_lt_four {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    chordSq (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k) < 4 := by
  intro i j
  rw [← scaledChordSq_eq D hU k]
  have hu0 : 0 < upperRadius := upperRadius_pos
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have hqi : sqDist (D.boundary.switch k) (D.center i) ≤ D.rho ^ 2 := (D.anchor_rods k).2
  have hqj : sqDist (D.boundary.switch k) (D.center j) ≤ D.rho ^ 2 := by
    have h := (D.anchor_rods (D.boundary.next k)).1
    rwa [← D.boundary.switch_eq_next_start k] at h
  have hpar : sqDist (D.center i) (D.center j) ≤ 4 * D.rho ^ 2 := by
    let q := D.boundary.switch k
    let A := D.center i
    let B := D.center j
    change sqDist q A ≤ D.rho ^ 2 at hqi
    change sqDist q B ≤ D.rho ^ 2 at hqj
    dsimp [sqDist] at hqi hqj ⊢
    nlinarith [sq_nonneg (2 * q.1 - A.1 - B.1), sq_nonneg (2 * q.2 - A.2 - B.2)]
  have hsc : sqDist (scaledCenter D i) (scaledCenter D j) < 4 * upperRadius ^ 2 := by
    dsimp [scaledCenter]
    rw [sqDist_smul]
    have h1 : scaleFactor D.rho ^ 2 * sqDist (D.center i) (D.center j) ≤
        scaleFactor D.rho ^ 2 * (4 * D.rho ^ 2) :=
      mul_le_mul_of_nonneg_left hpar (sq_nonneg _)
    have h2 : scaleFactor D.rho ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
    have h3 : D.rho ^ 2 < upperRadius ^ 2 := by nlinarith [D.radius_nonneg, hU]
    nlinarith [sq_nonneg D.rho, sq_nonneg (scaleFactor D.rho)]
  exact (div_lt_iff₀ (sq_pos_of_pos hu0)).mpr hsc

/-- Exact bridge between `FixedScaleBridge.starAngleLeft` and `BoundaryOracle.geomEtaI`. -/
theorem starAngleLeft_eq_geomEtaI {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    starAngleLeft D k =
      geomEtaI (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k) := by
  intro i j
  have hu0 : 0 < upperRadius := upperRadius_pos
  let ci := scaledCenter D i
  let cj := scaledCenter D j
  have hpos : 0 < cross ci cj := (lemma_B4_ccw_order D hU).2.1 k
  have hgap : scaledPolarGap D k = angle ci cj := by
    change (if 0 ≤ cross ci cj then angle ci cj else -angle ci cj) = angle ci cj
    simp [hpos.le]
  have hli : 0 < length ci := (lemma_B1_owner_length D hU k).1.trans_le' (by linarith [upperRadius_lt_one])
  have hne_ij : ci ≠ cj := by
    intro h
    rw [h] at hpos
    dsimp [cross] at hpos
    linarith
  have hdist_pos : 0 < sqDist ci cj := Geometry.Basic.sqDist_pos hne_ij
  have hlen_sub : length (vsub cj ci) = upperRadius *
      Real.sqrt (chordSq (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k)) := by
    rw [← scaledChordSq_eq D hU k, Real.sqrt_div (sqDist_eq ci cj ▸ hdist_pos.le),
        Real.sqrt_sq hu0.le, mul_div_cancel₀ _ hu0.ne']
    have hsq : sqDist ci cj = sqNorm (vsub cj ci) := by dsimp [sqDist, sqNorm, vsub]; ring
    rw [hsq]; rfl
  have hlen_neg : length (vsub (0, 0) ci) = length ci := by
    unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hcos : Real.cos (scaledPolarGap D k) = 1 - 2 * (Real.sin (scaledPolarGap D k / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul' (scaledPolarGap D k / 2)
    have harg : 2 * (scaledPolarGap D k / 2) = scaledPolarGap D k := by ring
    rw [harg] at h2
    linarith [Real.sin_sq_add_cos_sq (scaledPolarGap D k / 2)]
  have hdot : dot (vsub (0, 0) ci) (vsub cj ci) =
      length ci * upperRadius *
        dxI (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k) := by
    have h1 : dot (vsub (0, 0) ci) (vsub cj ci) = length ci ^ 2 - dot ci cj := by
      rw [length_sq]; dsimp [dot, vsub, sqNorm]; ring
    rw [h1, gram ci cj, ← hgap, hcos]
    unfold dxI scaledNormRadius
    field_simp [hu0.ne']
    ring
  unfold starAngleLeft geomEtaI angle
  rw [hlen_neg, hlen_sub, hdot]
  congr 1
  have hrad_pos : 0 < Real.sqrt (chordSq (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k)) := by
    rw [← scaledChordSq_eq D hU k]
    exact Real.sqrt_pos.mpr (div_pos hdist_pos (sq_pos_of_pos hu0))
  field_simp [hli.ne', hu0.ne', hrad_pos.ne']

/-- Every actual scaled boundary edge `k: Fin D.B` realizes a genuine feasible
point in `BoundaryOracle.BoundaryDomain sp` (whenever `sp` targets `Q0` with
`4 ≤ sp.lMaxSq`). -/
theorem scaledBoundaryEdge_in_boundaryDomain {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (sp : BoundarySpec) (hQ : (sp.qNum : ℝ) / (sp.qDen : ℝ) = Q0)
    (hlMax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ)) (k : Fin D.B) :
    let i := D.boundary.owner k
    let j := D.boundary.owner (D.boundary.next k)
    BoundaryDomain sp (scaledNormRadius D i) (scaledNormRadius D j)
      (scaledPolarGap D k) (starAngleLeft D k) := by
  intro i j
  have hB1i := lemma_B1_radial_band D hU k
  have hB1j := lemma_B1_radial_band D hU (D.boundary.next k)
  have hB3 := lemma_B3_scaled D hU k
  have hB4 := lemma_B4_ccw_order D hU
  have hpos : 0 < cross (scaledCenter D i) (scaledCenter D j) := hB4.2.1 k
  have hlt_pi : scaledPolarGap D k < Real.pi := by
    have hgap : scaledPolarGap D k = angle (scaledCenter D i) (scaledCenter D j) := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value
      simp [i, j, hpos.le]
    rw [hgap]
    exact (angle_pos_lt_pi_of_cross_pos hpos).2
  have halpha_nn : 0 ≤ alphaMax Q0 := by
    unfold alphaMax
    have hQ0_pos : 0 < Q0 := by linarith [Q0_gt_four]
    simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg zero_le_one hQ0_pos.le)
  have hch_lt : chordSq (scaledNormRadius D i) (scaledNormRadius D j) (scaledPolarGap D k) < 4 :=
    scaledChordSq_lt_four D hU k
  unfold BoundaryDomain
  rw [hQ]
  refine ⟨hB1i.1.le, hB1i.2.le, hB1j.1.le, hB1j.2.le, (hB4.2.2.1 k).le, hlt_pi.le,
    ?_, ?_, hch_lt.le.trans hlMax, (angle_mem_Icc _ _).1, (angle_mem_Icc _ _).2,
    fun _ => starAngleLeft_eq_geomEtaI D hU k⟩
  · intro _
    rw [← scaledFootprintHalfAngle_eq_betaOfS D i, ← scaledFootprintHalfAngle_eq_betaOfS D j]
    exact hB3.1
  · rw [← scaledFootprintHalfAngle_eq_betaOfS D i, ← scaledFootprintHalfAngle_eq_betaOfS D j]
    have hcm : (0 : ℝ) ≤ (sp.cutMult : ℝ) * alphaMax Q0 :=
      mul_nonneg (Nat.cast_nonneg _) halpha_nn
    linarith [hB3.2]

/-! ### Exact Telescoping & Conservation Identities (`B5–B6` + `DirectedBoundary`) -/

/-- Exact telescoping of any vertex potential along any cyclic ring `u: Fin K → V`. -/
theorem cyclic_potential_telescoping {K : ℕ} {V : Type*} (pot : V → ℝ) (u : Fin K → V) :
    (∑ i : Fin K, (pot (u (finRotate K i)) - pot (u i))) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate K) (fun i => pot (u i)), sub_self]

/-- Exact telescoping of any boundary-owner radial potential `φ` around `D.boundary`. -/
theorem boundary_owner_potential_telescoping {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (φ : Fin D.m → ℝ) :
    (∑ k : Fin D.B, (φ (D.boundary.owner k) - φ (D.boundary.owner (D.boundary.next k)))) = 0 := by
  have hnext : ∀ k : Fin D.B, D.boundary.next k = finRotate D.B k :=
    next_eq_finRotate D.boundary
  simp_rw [hnext]
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate D.B) (fun k => φ (D.boundary.owner k)),
      sub_self]

/-- Exact global edge-weight cancellation across all faces of `D`: for any
antisymmetric edge weight `w` (`w e.swap = -w e`), all internal edges cancel
leaving only the `B` outer CCW boundary edges `(owner k, owner (next k))`. -/
theorem full_diagram_edge_telescoping {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (w : Fin D.m × Fin D.m → ℝ)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ f : D.Face, ∑ e ∈ directedEdges (positiveTriangle f), w e) =
      ∑ k : Fin D.B, w (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := by
  have hsum := DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.sum_faces_eq_boundary
    (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) w
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by linarith [hw e])
  rw [(diagram_faces D).1] at hsum
  rw [hsum, outerEdges, Finset.sum_image]
  intro i _ j _ he
  exact D.boundary.owner_injective (congrArg Prod.fst he)

/-- Exact full-turn interior angle sum (`2π`) around any interior site of `D`
(including the unique deep site `v_0` and every shell site `u_j`). -/
theorem interior_star_angle_sum_two_pi {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v : Fin D.m} (hv : v ∈ D.interiorSites) :
    (∑ fi : IncidentFace D.center v, faceAngle fi) = 2 * Real.pi :=
  angle_sum_eq_two_pi D.normalizedCover ((mem_interiorSites_iff D v).mp hv)

/-- Combined `d = 1` geometric conservation law on `D`:
normalized face areas minus boundary sector areas vanish identically (Lemma B5),
boundary polar gaps sum to `2π` (Lemma B4), and deep-star angles sum to `2π`. -/
theorem d1_area_and_angle_conservation {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {v0 : Fin D.m} (hv0 : v0 ∈ D.interiorSites) (L pZ : ℝ) :
    (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) +
      (∑ k : Fin D.B, L * scaledPolarGap D k) +
      (∑ fi : IncidentFace D.center v0, pZ * faceAngle fi) =
      2 * Real.pi * (L + pZ) := by
  have harea : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) -
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) = 0 := by
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D, sub_self]
  have hgap : (∑ k : Fin D.B, L * scaledPolarGap D k) = 2 * Real.pi * L := by
    rw [← Finset.mul_sum, (lemma_B4_ccw_order D hU).2.2.2]
    ring
  have hdeep : (∑ fi : IncidentFace D.center v0, pZ * faceAngle fi) = 2 * Real.pi * pZ := by
    rw [← Finset.mul_sum, interior_star_angle_sum_two_pi D hv0]
    ring
  rw [harea, zero_add, hgap, hdeep]
  ring

/-- Helper: splitting `evalD1TransitionReal` summed over a list of ring steps into
its geometric (faces + boundary + shell-angle + Eq.(M)), dual-multiplier, and
potential-telescoping components. -/
theorem sum_evalD1TransitionReal_split (qNum qDen : Int) (cert : D1RingLeafCert)
    (faceVal bndVal : Nat → ℝ) (steps : List D1Transition) :
    (steps.map (evalD1TransitionReal qNum qDen cert faceVal bndVal)).sum =
      (steps.map fun tr =>
        (tr.faceTerms.toList.map fun (idx, mult) => (mult : ℝ) * faceVal idx).sum +
        (tr.bndTerms.toList.map fun (idx, mult) => (mult : ℝ) * bndVal idx).sum +
        evalScaledPiFracs cert.den tr.piAngleTerms.toList +
        (tr.nEq : ℝ) * evalEqmFactor qNum qDen cert.muM cert.den).sum +
      (steps.map fun tr => evalScaledFracs cert.den tr.dualTerms.toList).sum +
      (steps.map fun tr => evalScaledFracs cert.denPi tr.piTerms.toList).sum := by
  induction steps with
  | nil => simp
  | cons tr rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, evalD1TransitionReal]
    ring

/-- Physical `d = 1` ring decomposition on `D: RadialStrictVoronoiCover 30 radius`
realizing a radial-slab leaf certificate `cert: D1RingLeafCert`:
- `v0` is the unique deep site (`deepSites D.center = {v0}`),
- `faceVal` / `bndVal` satisfy the M2 oracle upper bounds `D1OracleValid`,
- `steps` is the closed cycle of ring transitions from `cert.transitions`,
- `geom_conservation` packages the exact physical face-area / boundary-sector /
  star-angle / edge-ray / Eq. `(M)` diamond lower bound (`2π(L + pZ) / den`),
- `pi_telescoping` packages exact telescoping of `(H_cyc, mu_B, Pi*, PiS*, PiTi*, PiTo*)`,
- `dual_balance` packages exact `(c1, c2, hasZeroFan, gTMode, r0Mode)` dual accounting. -/
structure D1PhysicalRing (D : RadialStrictVoronoiCover 30 radius)
    (qNum qDen : Int) (cert : D1RingLeafCert) where
  hd1 : deepCount D = 1
  v0 : Fin D.m
  v0_deep : deepSites D.center = {v0}
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  oracle : D1OracleValid cert faceVal bndVal
  steps : List D1Transition
  steps_mem : ∀ tr ∈ steps, tr ∈ cert.transitions.toList
  geom_conservation :
    2 * Real.pi * ((cert.L : ℝ) / (cert.den : ℝ) + (cert.pZ : ℝ) / (cert.den : ℝ)) ≤
      (steps.map fun tr =>
        (tr.faceTerms.toList.map fun (idx, mult) => (mult : ℝ) * faceVal idx).sum +
        (tr.bndTerms.toList.map fun (idx, mult) => (mult : ℝ) * bndVal idx).sum +
        evalScaledPiFracs cert.den tr.piAngleTerms.toList +
        (tr.nEq : ℝ) * evalEqmFactor qNum qDen cert.muM cert.den).sum
  pi_telescoping :
    -((cert.k : ℝ) * ((cert.hCyc : ℝ) / (cert.denPi : ℝ)) +
      (cert.B : ℝ) * ((cert.muB : ℝ) / (cert.denPi : ℝ))) ≤
      (steps.map fun tr => evalScaledFracs cert.denPi tr.piTerms.toList).sum
  dual_balance :
    -(((2 * cert.h - (cert.nTarget - 1 - cert.B - cert.k) : Nat) : ℝ) *
        ((cert.mu1 : ℝ) / (cert.den : ℝ)) +
      (((cert.nTarget - 1 - cert.B - cert.k) - cert.h : Nat) : ℝ) *
        ((cert.mu2 : ℝ) / (cert.den : ℝ)) -
      (if cert.hasZeroFan then (cert.mu0 : ℝ) / (cert.den : ℝ) else 0) -
      (if cert.gTMode == .tge3 then (cert.muT3 : ℝ) / (cert.den : ℝ) else 0) -
      (r0ModeCoeff cert.r0Mode : ℝ) * ((cert.muR0 : ℝ) / (cert.den : ℝ))) ≤
      (steps.map fun tr => evalScaledFracs cert.den tr.dualTerms.toList).sum

/-- Every `D1PhysicalRing` on `D` directly constructs a genuine
`OneDeepRing.D1RingRealization qNum qDen cert`. -/
def D1PhysicalRing.toRealization {D : RadialStrictVoronoiCover 30 radius}
    {qNum qDen : Int} {cert : D1RingLeafCert}
    (R : D1PhysicalRing D qNum qDen cert) :
    D1RingRealization qNum qDen cert where
  faceVal := R.faceVal
  bndVal := R.bndVal
  oracle := R.oracle
  steps := R.steps
  steps_mem := R.steps_mem
  telescoping := by
    rw [sum_evalD1TransitionReal_split]
    unfold evalD1ObjectiveReal
    have hg := R.geom_conservation
    have hp := R.pi_telescoping
    have hd := R.dual_balance
    linarith

/-- **Unified `d = 1` Physical Slab-Partition Exclusion**:
whenever a certified slab partition `checkD1SlabPartition qNum qDen sLo sHi leaves = true`
covers a physical radial parameter `s0Val ∈ [sLo / S, sHi / S]` and every leaf
containing `s0Val` admits a `D1PhysicalRing D qNum qDen cert`, `D` is excluded (`False`). -/
theorem d1_physical_ring_excluded (D : RadialStrictVoronoiCover 30 radius)
    {qNum qDen sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition qNum qDen sLo sHi leaves = true)
    {s0Val : ℝ} (hsLo : (sLo : ℝ) / (S : ℝ) ≤ s0Val) (hsHi : s0Val ≤ (sHi : ℝ) / (S : ℝ))
    (hreal : ∀ cert ∈ leaves, cert.slab.Contains s0Val → D1PhysicalRing D qNum qDen cert) :
    False :=
  d1_slab_partition_excluded hpart hsLo hsHi
    (fun cert hmem hcont => (hreal cert hmem hcont).toRealization)

/-- **Deep-Site Radial Slab (`[0, M_0]`) Exclusion Corollary**:
when `deepCount D = 1`, the unique deep site `v_0` automatically satisfies
`0 ≤ scaledNormRadius D v_0 < M_0`, so any certified slab partition covering
`[0, M_0]` directly closes `D` via `OneDeepRing.d1_slab_partition_excluded`. -/
theorem d1_deep_radius_slab_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hd1 : deepCount D = 1)
    {qNum qDen sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition qNum qDen sLo sHi leaves = true)
    (hsLo : sLo ≤ 0) (hsHi : M0 ≤ (sHi : ℝ) / (S : ℝ))
    (hreal : ∀ v0 : Fin D.m, deepSites D.center = {v0} →
      ∀ cert ∈ leaves, cert.slab.Contains (scaledNormRadius D v0) →
        D1PhysicalRing D qNum qDen cert) : False := by
  obtain ⟨v0, hv0_eq, _, hs0_nn, _, hs0_lt_M0, _, _⟩ :=
    unique_deep_scaledNormRadius_bounds D (rho_lt_upperRadius D) hd1
  have hlo : (sLo : ℝ) / (S : ℝ) ≤ scaledNormRadius D v0 :=
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsLo) S_pos_real.le).trans hs0_nn
  have hhi : scaledNormRadius D v0 ≤ (sHi : ℝ) / (S : ℝ) :=
    hs0_lt_M0.le.trans hsHi
  exact d1_physical_ring_excluded D hpart hlo hhi (hreal v0 hv0_eq)

/-! ## Section 3: K5 Physical Complex-Coordinate & Anchor-Turn Realization (`K5PhysicalState`) -/

/-- Canonical embedding of planar points `Point = ℝ × ℝ` into `ℂ`. -/
def toComplex (p : Point) : ℂ := ⟨p.1, p.2⟩

/-- Inverse projection from `ℂ` back to `Point = ℝ × ℝ`. -/
def ofComplex (w : ℂ) : Point := (w.re, w.im)

@[simp] theorem ofComplex_toComplex (p : Point) : ofComplex (toComplex p) = p := rfl

@[simp] theorem toComplex_ofComplex (w : ℂ) : toComplex (ofComplex w) = w := by
  cases w; rfl

theorem complex_norm_sq_eq (p : Point) : ‖toComplex p‖ ^ 2 = sqNorm p := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp [toComplex, sqNorm]
  ring

theorem complex_dist_sq_eq (p q : Point) : ‖toComplex p - toComplex q‖ ^ 2 = sqDist p q := by
  have hsub : toComplex p - toComplex q = toComplex (vsub p q) := by
    apply Complex.ext <;> simp [toComplex, vsub]
  rw [hsub, complex_norm_sq_eq]
  rfl

theorem complex_re_conj_mul_eq_dot (p q : Point) :
    (starRingEnd ℂ (toComplex p) * toComplex q).re = dot p q := by
  simp [toComplex, dot]

theorem complex_im_conj_mul_eq_cross (p q : Point) :
    (starRingEnd ℂ (toComplex p) * toComplex q).im = cross p q := by
  simp [toComplex, cross]
  ring

/-- Direct bridge between `HermitianSchur.Atom.eval` on `Point` and `ℂ` coordinates. -/
theorem hermitian_atom_eval_complex {n : ℕ} (pts : Fin n → Point) :
    (∀ a : Fin n, Atom.eval pts (.norm a) = ‖toComplex (pts a)‖ ^ 2) ∧
    (∀ a b : Fin n, Atom.eval pts (.rod a b) = ‖toComplex (pts a) - toComplex (pts b)‖ ^ 2) ∧
    (∀ a b : Fin n, Atom.eval pts (.cross a b) =
      (starRingEnd ℂ (toComplex (pts a)) * toComplex (pts b)).im) :=
  ⟨fun a => (complex_norm_sq_eq (pts a)).symm,
   fun a b => (complex_dist_sq_eq (pts a) (pts b)).symm,
   fun a b => (complex_im_conj_mul_eq_cross (pts a) (pts b)).symm⟩

/-- Physical K5 state constructed directly from `D: RadialStrictVoronoiCover 30 radius`:
- exact complex site coordinates `z: Fin D.m → ℂ`,
- exact complex face circumcenters `wFace: D.Face → ℂ`,
- exact unit complex boundary anchors `anchor: Fin D.B → ℂ`,
- exact unwrapped anchor angles `φ: Fin D.B → ℝ` (`φ k = 2π * turns (k + 1)`),
- exact positive radian gaps `gapRad: Fin D.B → ℝ` summing to `2π`. -/
structure K5PhysicalState (D : RadialStrictVoronoiCover 30 radius) where
  z : Fin D.m → ℂ
  wFace : D.Face → ℂ
  anchor : Fin D.B → ℂ
  φ : Fin D.B → ℝ
  gapRad : Fin D.B → ℝ
  z_eq : ∀ i, z i = toComplex (D.center i)
  wFace_eq : ∀ f, wFace f = toComplex (D.witness f)
  anchor_eq : ∀ k, anchor k = toComplex (D.boundary.switch k)
  anchor_norm_sq : ∀ k, ‖anchor k‖ ^ 2 = 1
  anchor_polar : ∀ k, D.boundary.switch k = circle (φ k)
  φ_eq_prefix : ∀ k, φ k = φ ⟨0, D.boundary.count_pos⟩ + anglePrefix gapRad k
  gapRad_pos : ∀ k, 0 < gapRad k
  gapRad_le_cap : ∀ k, gapRad k ≤ 2 * Real.arcsin upperRadius
  gapRad_sum : (∑ k : Fin D.B, gapRad k) = 2 * Real.pi

/-- Zero-based closed turn function of the boundary switches of `D`. -/
def switchTurnSeq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : ℕ) : ℝ :=
  if hk : k < D.B then
    D.boundary.turns ⟨k + 1, by dsimp [RadialStrictVoronoiCover.B] at hk; omega⟩ -
      D.boundary.turns ⟨1, by have := D.boundary.count_pos; omega⟩
  else 1

theorem switchTurnSeq_zero {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    switchTurnSeq D 0 = 0 := by
  simp [switchTurnSeq, D.boundary.count_pos]

/-- Radian gap between consecutive switches `k` and `next k` equals `ofTurns` of
`switchTurnSeq D`. -/
theorem switch_gapRad_eq_ofTurns {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next k) =
      ofTurns D.B (switchTurnSeq D) k := by
  rw [ofTurns_eq]
  have hBpos : 0 < D.B := D.boundary.count_pos
  have hnext : D.boundary.next k = finRotate D.B k := next_eq_finRotate D.boundary k
  unfold Energy.Analytic.RadialStrictVoronoiCover.arc
  by_cases hlt : k.val + 1 < D.B
  · have hnv : (D.boundary.next k).val = k.val + 1 := by
      rw [hnext, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact Nat.mod_eq_of_lt hlt
    have hcs : (D.boundary.next k).castSucc = ⟨k.val + 1, by
        dsimp [RadialStrictVoronoiCover.B] at hlt; omega⟩ := Fin.ext hnv
    have hsc : (D.boundary.next k).succ = ⟨k.val + 2, by
        dsimp [RadialStrictVoronoiCover.B] at hlt; omega⟩ := Fin.ext (by simp [hnv])
    rw [hcs, hsc]
    simp only [hlt, ↓reduceIte, switchTurnSeq, k.isLt, ↓reduceDIte]
    ring
  · have hlast : k.val + 1 = D.B := by have := k.isLt; omega
    have hnv : (D.boundary.next k).val = 0 := by
      rw [hnext, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hlast,
          Nat.mod_self]
    have hcs : (D.boundary.next k).castSucc = ⟨0, by
        dsimp [RadialStrictVoronoiCover.B] at hBpos; omega⟩ := Fin.ext hnv
    have hsc : (D.boundary.next k).succ = ⟨1, by
        dsimp [RadialStrictVoronoiCover.B] at hBpos; omega⟩ := Fin.ext (by simp [hnv])
    have hper : D.boundary.turns ⟨k.val + 1, by
        have := k.isLt; dsimp [RadialStrictVoronoiCover.B] at this; omega⟩ =
        D.boundary.turns ⟨0, by dsimp [RadialStrictVoronoiCover.B] at hBpos; omega⟩ + 1 := by
      have heq : (⟨k.val + 1, by
          have := k.isLt; dsimp [RadialStrictVoronoiCover.B] at this; omega⟩ : Fin (D.B + 1)) =
          Fin.last D.B := Fin.ext hlast
      rw [heq, D.boundary.period]
    rw [hcs, hsc]
    simp only [hlt, ↓reduceIte, switchTurnSeq, k.isLt, ↓reduceDIte, hper]
    ring

/-- Canonical construction of `K5PhysicalState D` directly from
`D: RadialStrictVoronoiCover 30 radius`. -/
def K5PhysicalState.ofCover (D : RadialStrictVoronoiCover 30 radius) : K5PhysicalState D where
  z i := toComplex (D.center i)
  wFace f := toComplex (D.witness f)
  anchor k := toComplex (D.boundary.switch k)
  φ k := 2 * Real.pi * D.boundary.turns k.succ
  gapRad k := 2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next k)
  z_eq _ := rfl
  wFace_eq _ := rfl
  anchor_eq _ := rfl
  anchor_norm_sq k := by
    rw [complex_norm_sq_eq, D.boundary.switch_unit k]
  anchor_polar k := rfl
  φ_eq_prefix k := by
    have hfun : (fun j : Fin D.B =>
        2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next j)) =
        ofTurns D.B (switchTurnSeq D) := funext (switch_gapRad_eq_ofTurns D)
    rw [hfun, prefix_ofTurns D.boundary.count_pos (switchTurnSeq D) (switchTurnSeq_zero D) k]
    simp only [switchTurnSeq, k.isLt, ↓reduceDIte]
    have h0 : (⟨0, D.boundary.count_pos⟩ : Fin D.B).succ =
        ⟨1, by have := D.boundary.count_pos; dsimp [RadialStrictVoronoiCover.B]; omega⟩ := rfl
    have hk : (⟨k.val + 1, by
        have := k.isLt; dsimp [RadialStrictVoronoiCover.B] at this ⊢; omega⟩ : Fin (D.B + 1)) =
        k.succ := Fin.ext rfl
    rw [h0, hk]
    ring
  gapRad_pos k :=
    mul_pos (by positivity) (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D _)
  gapRad_le_cap k := by
    have harc := Energy.Analytic.RadialStrictVoronoiCover.arc_le_arcsin_of_le D
      (rho_lt_upperRadius D).le (D.boundary.next k)
    have hmul := mul_le_mul_of_nonneg_left harc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have heq : 2 * Real.pi * (Real.arcsin upperRadius / Real.pi) = 2 * Real.arcsin upperRadius := by
      field_simp [Real.pi_ne_zero]
    linarith
  gapRad_sum := by
    have hfun : (fun j : Fin D.B =>
        2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next j)) =
        ofTurns D.B (switchTurnSeq D) := funext (switch_gapRad_eq_ofTurns D)
    rw [hfun]
    exact ofTurns_sum D.boundary.count_pos (switchTurnSeq D) (switchTurnSeq_zero D)

/-! #### 3.1 Voronoi Edge Length Upper Bounds & Equal-Radius Rod Budgets -/

/-- Any two Voronoi-adjacent sites of `D` satisfy `sqDist (c i) (c j) ≤ 4 D.rho² < 4 U_30²`. -/
theorem voronoi_edge_sqDist_le (D : RadialStrictVoronoiCover 30 radius)
    {i j : Fin D.m} (hedge : {i, j} ∈ voronoiEdges D.center) :
    sqDist (D.center i) (D.center j) ≤ 4 * D.rho ^ 2 ∧
    sqDist (D.center i) (D.center j) < 4 * upperRadius ^ 2 := by
  obtain ⟨_, p, hp⟩ := (mem_voronoiEdges_iff D.center {i, j}).mp hedge
  have hi : sqDist p (D.center i) ≤ D.rho ^ 2 := cell_distance_le D.covering (hp i (by simp))
  have hj : sqDist p (D.center j) ≤ D.rho ^ 2 := cell_distance_le D.covering (hp j (by simp))
  have hle : sqDist (D.center i) (D.center j) ≤ 4 * D.rho ^ 2 := by
    dsimp [sqDist] at hi hj ⊢
    nlinarith [sq_nonneg (2 * p.1 - (D.center i).1 - (D.center j).1),
      sq_nonneg (2 * p.2 - (D.center i).2 - (D.center j).2)]
  have hlt : 4 * D.rho ^ 2 < 4 * upperRadius ^ 2 := by
    nlinarith [D.radius_nonneg, rho_lt_upperRadius D]
  exact ⟨hle, hle.trans_lt hlt⟩

/-- Complex-coordinate form of the Voronoi edge rod bound (`HermitianSchur.Atom.rod`). -/
theorem K5PhysicalState.voronoi_edge_norm_sq_le {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) {i j : Fin D.m} (hedge : {i, j} ∈ voronoiEdges D.center) :
    ‖st.z i - st.z j‖ ^ 2 ≤ 4 * D.rho ^ 2 ∧
    ‖st.z i - st.z j‖ ^ 2 < 4 * upperRadius ^ 2 := by
  rw [st.z_eq i, st.z_eq j, complex_dist_sq_eq]
  exact voronoi_edge_sqDist_le D hedge

/-- Anchor unit-radius rod bounds and equal-radius signed group inequality. -/
theorem K5PhysicalState.anchor_rod_group_le {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (k : Fin D.B) (w1 w2 : ℝ) (hw : 0 ≤ w1 + w2) :
    ‖st.anchor k - st.z (D.boundary.owner k)‖ ^ 2 ≤ D.rho ^ 2 ∧
    ‖st.anchor k - st.z (D.boundary.owner (D.boundary.next k))‖ ^ 2 ≤ D.rho ^ 2 ∧
    w1 * ‖st.anchor k - st.z (D.boundary.owner k)‖ ^ 2 +
      w2 * ‖st.anchor k - st.z (D.boundary.owner (D.boundary.next k))‖ ^ 2 ≤
      (w1 + w2) * D.rho ^ 2 := by
  rw [st.anchor_eq k, st.z_eq, st.z_eq, complex_dist_sq_eq, complex_dist_sq_eq]
  have h1 : sqDist (D.boundary.switch k) (D.center (D.boundary.owner k)) ≤ D.rho ^ 2 :=
    (D.anchor_rods k).2
  have heq : sqDist (D.boundary.switch k) (D.center (D.boundary.owner k)) =
      sqDist (D.boundary.switch k) (D.center (D.boundary.owner (D.boundary.next k))) :=
    D.boundary.switch_equidistant k
  refine ⟨h1, heq ▸ h1, ?_⟩
  rw [← heq]
  nlinarith

/-- Face circumcenter unit-radius rod bounds and equal-radius signed group inequality. -/
theorem K5PhysicalState.face_rod_group_le {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (f : D.Face) {u v w : Fin D.m}
    (hu : u ∈ f.val) (hv : v ∈ f.val) (hwm : w ∈ f.val)
    (c1 c2 c3 : ℝ) (hc : 0 ≤ c1 + c2 + c3) :
    ‖st.wFace f - st.z u‖ ^ 2 ≤ D.rho ^ 2 ∧
    c1 * ‖st.wFace f - st.z u‖ ^ 2 + c2 * ‖st.wFace f - st.z v‖ ^ 2 +
      c3 * ‖st.wFace f - st.z w‖ ^ 2 ≤ (c1 + c2 + c3) * D.rho ^ 2 := by
  rw [st.wFace_eq f, st.z_eq u, st.z_eq v, st.z_eq w,
      complex_dist_sq_eq, complex_dist_sq_eq, complex_dist_sq_eq]
  have h1 := D.witness_rods f hu
  have hev := D.witness_equal_distance f hv hu
  have hew := D.witness_equal_distance f hwm hu
  refine ⟨h1, ?_⟩
  rw [hev, hew]
  nlinarith

/-- Direct `RodBudget.weighted_rod_budget` instantiation for any weighted family of
Voronoi edges of `D`. -/
theorem K5PhysicalState.voronoi_edges_weighted_rod_budget
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    {E : Type*} [Fintype E] (endpts : E → Fin D.m × Fin D.m) (weight : E → ℝ)
    (hnn : ∀ e, 0 ≤ weight e)
    (hedge : ∀ e, {(endpts e).1, (endpts e).2} ∈ voronoiEdges D.center) :
    (∑ e, weight e * ‖st.z (endpts e).1 - st.z (endpts e).2‖ ^ 2) ≤
      D.rho ^ 2 * ∑ e, weight e * 4 :=
  weighted_rod_budget weight (fun e => ‖st.z (endpts e).1 - st.z (endpts e).2‖ ^ 2)
    (fun _ => (4 : ℝ)) (D.rho ^ 2) hnn
    (fun e => by linarith [(st.voronoi_edge_norm_sq_le (hedge e)).1])

/-! #### 3.2 Exact Empty-Circle Delaunay (`del_cuts`) & Anchor Voronoi (`avor_cuts`) Cuts -/

/-- Exact empty-circle Delaunay cut (`del_cuts`) in both single-vertex and
symmetric 3-vertex averaged forms for every face `f: D.Face` and site `x: Fin D.m`. -/
theorem K5PhysicalState.del_cut_le {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (f : D.Face) {u v w : Fin D.m}
    (hu : u ∈ f.val) (hv : v ∈ f.val) (hw : w ∈ f.val) (x : Fin D.m) :
    ‖st.wFace f - st.z u‖ ^ 2 - ‖st.wFace f - st.z x‖ ^ 2 ≤ 0 ∧
    (1 / 3 : ℝ) * (‖st.wFace f - st.z u‖ ^ 2 + ‖st.wFace f - st.z v‖ ^ 2 +
      ‖st.wFace f - st.z w‖ ^ 2) - ‖st.wFace f - st.z x‖ ^ 2 ≤ 0 := by
  rw [st.wFace_eq f, st.z_eq u, st.z_eq v, st.z_eq w, st.z_eq x,
      complex_dist_sq_eq, complex_dist_sq_eq, complex_dist_sq_eq, complex_dist_sq_eq]
  have hempty := D.witness_empty_circle f hu x
  have hev := D.witness_equal_distance f hv hu
  have hew := D.witness_equal_distance f hw hu
  constructor
  · linarith
  · rw [hev, hew]; linarith

/-- `HermitianSchur.eval` form of a Delaunay empty-circle cut `del_cuts`. -/
theorem del_cut_hermitian_le {N : ℕ} {D : RadialStrictVoronoiCover 30 radius}
    (pts : Fin N → Point) (f : D.Face) {u v w : Fin D.m}
    (hu : u ∈ f.val) (hv : v ∈ f.val) (hw : w ∈ f.val) (x : Fin D.m)
    {iw iu iv iw' ix : Fin N}
    (hW : pts iw = D.witness f) (hU : pts iu = D.center u) (hV : pts iv = D.center v)
    (hWm : pts iw' = D.center w) (hX : pts ix = D.center x) :
    eval pts [(1 / 3, .rod iw iu), (1 / 3, .rod iw iv), (1 / 3, .rod iw iw'),
      (-1, .rod iw ix)] ≤ 0 := by
  simp only [eval, Atom.eval, hW, hU, hV, hWm, hX]
  have hempty := D.witness_empty_circle f hu x
  have hev := D.witness_equal_distance f hv hu
  have hew := D.witness_equal_distance f hw hu
  rw [hev, hew]
  push_cast
  linarith

/-- Exact anchor Voronoi half-plane cut (`avor_cuts`) in direct distance,
inner-product half-plane, and symmetric 2-owner averaged forms. -/
theorem K5PhysicalState.avor_cut_le {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (k : Fin D.B) (x : Fin D.m) :
    let o0 := D.boundary.owner k
    let o1 := D.boundary.owner (D.boundary.next k)
    ‖st.anchor k - st.z o0‖ ^ 2 - ‖st.anchor k - st.z x‖ ^ 2 ≤ 0 ∧
    2 * dot (D.boundary.switch k) (vsub (D.center x) (D.center o0)) ≤
      sqNorm (D.center x) - sqNorm (D.center o0) ∧
    (1 / 2 : ℝ) * (‖st.anchor k - st.z o0‖ ^ 2 + ‖st.anchor k - st.z o1‖ ^ 2) -
      ‖st.anchor k - st.z x‖ ^ 2 ≤ 0 := by
  intro o0 o1
  rw [st.anchor_eq k, st.z_eq o0, st.z_eq o1, st.z_eq x,
      complex_dist_sq_eq, complex_dist_sq_eq, complex_dist_sq_eq]
  have hcell0 : sqDist (D.boundary.switch k) (D.center o0) ≤
      sqDist (D.boundary.switch k) (D.center x) :=
    (D.boundary.switch_cells k).1.2 x
  have heq : sqDist (D.boundary.switch k) (D.center o0) =
      sqDist (D.boundary.switch k) (D.center o1) :=
    D.boundary.switch_equidistant k
  refine ⟨by linarith, ?_, by rw [← heq]; linarith⟩
  have hid : sqDist (D.boundary.switch k) (D.center x) -
      sqDist (D.boundary.switch k) (D.center o0) =
      (sqNorm (D.center x) - sqNorm (D.center o0)) -
        2 * dot (D.boundary.switch k) (vsub (D.center x) (D.center o0)) := by
    dsimp [sqDist, sqNorm, dot, vsub]; ring
  linarith

/-- `HermitianSchur.eval` form of an anchor Voronoi cut `avor_cuts`. -/
theorem avor_cut_hermitian_le {N : ℕ} {D : RadialStrictVoronoiCover 30 radius}
    (pts : Fin N → Point) (k : Fin D.B) (x : Fin D.m)
    {ia io0 io1 ix : Fin N}
    (hA : pts ia = D.boundary.switch k)
    (hO0 : pts io0 = D.center (D.boundary.owner k))
    (hO1 : pts io1 = D.center (D.boundary.owner (D.boundary.next k)))
    (hX : pts ix = D.center x) :
    eval pts [(1 / 2, .rod ia io0), (1 / 2, .rod ia io1), (-1, .rod ia ix)] ≤ 0 := by
  simp only [eval, Atom.eval, hA, hO0, hO1, hX]
  have hcell0 := (D.boundary.switch_cells k).1.2 x
  have heq := D.boundary.switch_equidistant k
  rw [← heq]
  push_cast
  linarith

/-! #### 3.3 Radial Caps (`cap_W`, `cap_c`) & `h`-Hop Anchor-Footprint Tangents -/

/-- Exact face-witness radial cap `cap_W`: `‖wFace f‖² < 1`. -/
theorem K5PhysicalState.cap_W_bound {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (f : D.Face) :
    ‖st.wFace f‖ ^ 2 < 1 := by
  rw [st.wFace_eq f, complex_norm_sq_eq]
  exact D.witness_interior f

/-- Exact site radial cap `cap_c`: `‖z i‖² + D.rho² < 1`. -/
theorem K5PhysicalState.cap_c_bound {D : RadialStrictVoronoiCover 30 radius}
    (st : K5PhysicalState D) (i : Fin D.m) :
    ‖st.z i‖ ^ 2 + D.rho ^ 2 < 1 := by
  rw [st.z_eq i, complex_norm_sq_eq]
  linarith [D.radial_wall i]

/-- Base (`h = 0`) anchor-footprint tangent inequality: for ANY `t > 0`, any
`0 < r ≤ U < 1` (`Q = 1 / U`), any unit circle chord endpoints `a, b`, and any
center `O` covering both `a, b` at radius `r`,
`r² * a_t + (U² * b_t / 4) * sqDist a b ≤ sqNorm O`
where `a_t = Q² + 1 - Q (t + 1/t)` and `b_t = Q (t + Q²/t - 2Q)`. -/
theorem owner_footprint_tangent_base {a b O : Point} {r U t : ℝ}
    (hr : 0 < r) (hrU : r ≤ U) (hU1 : U < 1) (ht : 0 < t)
    (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hOa : sqDist a O ≤ r ^ 2) (hOb : sqDist b O ≤ r ^ 2) :
    let Q := 1 / U
    let a_t := Q ^ 2 + 1 - Q * (t + 1 / t)
    let b_t := Q * (t + Q ^ 2 / t - 2 * Q)
    r ^ 2 * a_t + (U ^ 2 * b_t / 4) * sqDist a b ≤ sqNorm O := by
  intro Q a_t b_t
  have hU0 : 0 < U := lt_of_lt_of_le hr hrU
  have hQ0 : 0 < Q := div_pos one_pos hU0
  have hQ1 : 1 < Q := (one_lt_div hU0).mpr hU1
  have hQU : Q * U = 1 := div_mul_cancel₀ 1 hU0.ne'
  have hU2b : U ^ 2 * b_t = t / Q + Q / t - 2 := by
    dsimp [b_t, Q]
    field_simp [hU0.ne', ht.ne']
  have hU2b_nn : 0 ≤ U ^ 2 * b_t := by
    rw [hU2b]
    have hsq : 0 ≤ (t - Q) ^ 2 / (Q * t) := div_nonneg (sq_nonneg _) (mul_pos hQ0 ht).le
    have hid : t / Q + Q / t - 2 = (t - Q) ^ 2 / (Q * t) := by
      field_simp [hQ0.ne', ht.ne']; ring
    linarith
  let m : Point := ((a.1 + b.1) / 2, (a.2 + b.2) / 2)
  let d2 : ℝ := sqDist a b / 4
  have hm_sq : sqNorm m = 1 - d2 := by
    dsimp [m, d2, sqNorm, sqDist] at ha hb ⊢
    linarith
  have hmO_sq : sqDist m O ≤ r ^ 2 - d2 := by
    have hpar : 2 * (sqDist m O + d2) = sqDist a O + sqDist b O := by
      dsimp [m, d2, sqDist]; ring
    linarith
  have hd2_le_r2 : d2 ≤ r ^ 2 := by
    have hnn : 0 ≤ sqDist m O := sqNorm_nonneg (vsub m O)
    linarith
  by_cases htQ : t ≤ Q
  · have h1_d2 : 0 ≤ 1 - d2 := by
      rw [← hm_sq]; exact sqNorm_nonneg m
    have hr2_d2 : 0 ≤ r ^ 2 - d2 := by linarith
    have hrev : Real.sqrt (1 - d2) - Real.sqrt (r ^ 2 - d2) ≤ length O := by
      have hlen_m : length m = Real.sqrt (1 - d2) := by
        unfold length; rw [hm_sq]
      have hlen_mO : length (vsub m O) ≤ Real.sqrt (r ^ 2 - d2) := by
        unfold length
        exact Real.sqrt_le_sqrt (by simpa [sqNorm, vsub, sqDist] using hmO_sq)
      have htri : length m ≤ length O + length (vsub m O) := by
        have hdot := dot_le_length_mul O (vsub m O)
        have hadd : sqNorm m = sqNorm O + sqNorm (vsub m O) + 2 * dot O (vsub m O) := by
          dsimp [sqNorm, vsub, dot]; ring
        have hsq : length m ^ 2 ≤ (length O + length (vsub m O)) ^ 2 := by
          rw [length_sq, hadd, ← length_sq O, ← length_sq (vsub m O)]
          nlinarith
        nlinarith [length_nonneg m, length_nonneg O, length_nonneg (vsub m O)]
      linarith
    have hdiff_nn : 0 ≤ Real.sqrt (1 - d2) - Real.sqrt (r ^ 2 - d2) := by
      have hle : r ^ 2 - d2 ≤ 1 - d2 := by nlinarith
      linarith [Real.sqrt_le_sqrt hle]
    have hsqO : (Real.sqrt (1 - d2) - Real.sqrt (r ^ 2 - d2)) ^ 2 ≤ sqNorm O := by
      rw [← length_sq O]
      nlinarith [length_nonneg O]
    have hexp : (Real.sqrt (1 - d2) - Real.sqrt (r ^ 2 - d2)) ^ 2 =
        1 + r ^ 2 - 2 * d2 - 2 * (Real.sqrt (1 - d2) * Real.sqrt (r ^ 2 - d2)) := by
      rw [sub_sq, Real.sq_sqrt h1_d2, Real.sq_sqrt hr2_d2]; ring
    have hamgm : 2 * (Real.sqrt (1 - d2) * Real.sqrt (r ^ 2 - d2)) ≤
        (t / Q) * (1 - d2) + (Q / t) * (r ^ 2 - d2) := by
      have hsq : 0 ≤ (Real.sqrt (t / Q) * Real.sqrt (1 - d2) -
          Real.sqrt (Q / t) * Real.sqrt (r ^ 2 - d2)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (t / Q) * Real.sqrt (Q / t) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg ht.le hQ0.le)]
        have h1 : (t / Q) * (Q / t) = 1 := by field_simp [ht.ne', hQ0.ne']
        rw [h1, Real.sqrt_one]
      have hsq1 : (Real.sqrt (t / Q) * Real.sqrt (1 - d2)) ^ 2 = (t / Q) * (1 - d2) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg ht.le hQ0.le), Real.sq_sqrt h1_d2]
      have hsq2 : (Real.sqrt (Q / t) * Real.sqrt (r ^ 2 - d2)) ^ 2 = (Q / t) * (r ^ 2 - d2) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hQ0.le ht.le), Real.sq_sqrt hr2_d2]
      have hcross : 2 * (Real.sqrt (t / Q) * Real.sqrt (1 - d2)) *
          (Real.sqrt (Q / t) * Real.sqrt (r ^ 2 - d2)) =
          2 * (Real.sqrt (1 - d2) * Real.sqrt (r ^ 2 - d2)) := by
        calc
          _ = 2 * ((Real.sqrt (t / Q) * Real.sqrt (Q / t)) *
              (Real.sqrt (1 - d2) * Real.sqrt (r ^ 2 - d2))) := by ring
          _ = _ := by rw [hprod, one_mul]
      linarith [sub_sq (Real.sqrt (t / Q) * Real.sqrt (1 - d2))
        (Real.sqrt (Q / t) * Real.sqrt (r ^ 2 - d2))]
    have hrem_nn : 0 ≤ (1 - t / Q) * (1 - Q ^ 2 * r ^ 2) := by
      have h1 : 0 ≤ 1 - t / Q := sub_nonneg.mpr ((div_le_one hQ0).mpr htQ)
      have hQr : Q * r ≤ 1 := by
        dsimp [Q]; rw [one_div_mul_eq_div]; exact (div_le_one hU0).mpr hrU
      have h2 : 0 ≤ 1 - Q ^ 2 * r ^ 2 := by nlinarith [mul_pos hQ0 hr]
      exact mul_nonneg h1 h2
    have halg : (1 + r ^ 2 - 2 * d2) - ((t / Q) * (1 - d2) + (Q / t) * (r ^ 2 - d2)) =
        r ^ 2 * a_t + (U ^ 2 * b_t / 4) * sqDist a b + (1 - t / Q) * (1 - Q ^ 2 * r ^ 2) := by
      rw [hU2b]
      dsimp [a_t, d2]
      field_simp [hQ0.ne', ht.ne']
      ring
    linarith
  · have hQt : Q < t := lt_of_not_ge htQ
    have hsum_nonpos : a_t + U ^ 2 * b_t ≤ 0 := by
      rw [hU2b]
      have hid : a_t + (t / Q + Q / t - 2) = (Q ^ 2 - 1) * (1 - t / Q) := by
        dsimp [a_t]
        field_simp [hQ0.ne', ht.ne']
        ring
      rw [hid]
      have h1 : 0 ≤ Q ^ 2 - 1 := by nlinarith
      have h2 : 1 - t / Q ≤ 0 := by
        have : 1 < t / Q := (one_lt_div hQ0).mpr hQt
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    have hrhs_le : r ^ 2 * a_t + (U ^ 2 * b_t / 4) * sqDist a b ≤
        r ^ 2 * (a_t + U ^ 2 * b_t) := by
      have h4 : (U ^ 2 * b_t / 4) * sqDist a b = (U ^ 2 * b_t) * d2 := by dsimp [d2]; ring
      rw [h4]
      nlinarith
    have hrhs_nonpos : r ^ 2 * (a_t + U ^ 2 * b_t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hsum_nonpos
    linarith [sqNorm_nonneg O]

/-- Triangle inequality along an `h`-hop unit-radius rod path: if consecutive points
satisfy `sqDist (q s) (q (s + 1)) ≤ r²`, then `length (vsub (q 0) (q h)) ≤ h * r`. -/
theorem unit_rod_path_length_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ {h : ℕ} (q : Fin (h + 1) → Point),
      (∀ i : Fin h, sqDist (q i.castSucc) (q i.succ) ≤ r ^ 2) →
      length (vsub (q 0) (q (Fin.last h))) ≤ (h : ℝ) * r
  | 0, q, _ => by
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]
      simp [vsub, length, sqNorm]
  | h + 1, q, hstep => by
      have hprev := unit_rod_path_length_le hr (fun i : Fin (h + 1) => q i.castSucc)
        (fun i => hstep i.castSucc)
      have hlast_sq : sqDist (q (Fin.last h).castSucc) (q (Fin.last (h + 1))) ≤ r ^ 2 := by
        simpa [Fin.succ_last] using hstep (Fin.last h)
      have hlast_len : length (vsub (q (Fin.last h).castSucc) (q (Fin.last (h + 1)))) ≤ r := by
        have hsq : length (vsub (q (Fin.last h).castSucc) (q (Fin.last (h + 1)))) ^ 2 =
            sqDist (q (Fin.last h).castSucc) (q (Fin.last (h + 1))) := by
          rw [length_sq]; rfl
        nlinarith [length_nonneg (vsub (q (Fin.last h).castSucc) (q (Fin.last (h + 1))))]
      have htri : length (vsub (q 0) (q (Fin.last (h + 1)))) ≤
          length (vsub (q 0) (q (Fin.last h).castSucc)) +
            length (vsub (q (Fin.last h).castSucc) (q (Fin.last (h + 1)))) := by
        let u := vsub (q 0) (q (Fin.last h).castSucc)
        let v := vsub (q (Fin.last h).castSucc) (q (Fin.last (h + 1)))
        have hsum : vsub (q 0) (q (Fin.last (h + 1))) = (u.1 + v.1, u.2 + v.2) := by
          ext <;> dsimp [u, v, vsub] <;> ring
        have hsq : length (vsub (q 0) (q (Fin.last (h + 1)))) ^ 2 ≤ (length u + length v) ^ 2 := by
          rw [length_sq, hsum]
          have hdot := dot_le_length_mul u v
          have h1 : sqNorm (u.1 + v.1, u.2 + v.2) = sqNorm u + sqNorm v + 2 * dot u v := by
            dsimp [sqNorm, dot]; ring
          rw [h1, ← length_sq u, ← length_sq v]
          nlinarith
        nlinarith [length_nonneg (vsub (q 0) (q (Fin.last (h + 1)))),
          length_nonneg u, length_nonneg v]
      simp only [Fin.castSucc_zero] at hprev
      push_cast
      linarith

/-- **`h`-Hop Anchor-Footprint Tangent Inequality (`anchor_footprint_tangents`)**:
for any boundary owner `j: Fin D.B` (flanked by anchors `a_prev = switch (prev j)`
and `a_cur = switch j`), any point `X` reachable from `D.center (owner j)` in
`h` unit-radius rods (`length (vsub O X) ≤ h * D.rho`), and any rational/real
parameters `t > 0`, `R_f > h`:
`D.rho² * a_h + c_h * ‖a_prev - a_cur‖² ≤ ‖toComplex X‖²`
(and for any downward-rounded `c_lo ≤ c_h`, `-‖toComplex X‖² + c_lo * ‖a_prev - a_cur‖² ≤ -D.rho² * a_h`). -/
theorem K5PhysicalState.anchor_footprint_tangent_bound
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    (j : Fin D.B) (h : ℕ) (X : Point)
    (hreach : length (vsub (D.center (D.boundary.owner j)) X) ≤ (h : ℝ) * D.rho)
    {t Rf : ℝ} (ht : 0 < t) (hRf : (h : ℝ) < Rf) :
    let a_prev := (finRotate D.B).symm j
    let a_t := Q0 ^ 2 + 1 - Q0 * (t + 1 / t)
    let b_t := Q0 * (t + Q0 ^ 2 / t - 2 * Q0)
    let k_fac := 1 - (h : ℝ) / Rf
    let a_h := k_fac * a_t + (h : ℝ) ^ 2 - (h : ℝ) * Rf
    let c_h := upperRadius ^ 2 * k_fac * b_t / 4
    D.rho ^ 2 * a_h + c_h * ‖st.anchor a_prev - st.anchor j‖ ^ 2 ≤ ‖toComplex X‖ ^ 2 := by
  intro a_prev a_t b_t k_fac a_h c_h
  have hO_prev : sqDist (D.boundary.switch a_prev) (D.center (D.boundary.owner j)) ≤ D.rho ^ 2 := by
    have hnext : D.boundary.next a_prev = j := by
      rw [next_eq_finRotate D.boundary]
      exact (finRotate D.B).apply_symm_apply j
    have h1 := (D.anchor_rods j).1
    have hsw : boundaryPoint (D.boundary.turns j.castSucc) = D.boundary.switch a_prev := by
      rw [← hnext, ← D.boundary.switch_eq_next_start a_prev]
    rwa [hsw] at h1
  have hO_cur : sqDist (D.boundary.switch j) (D.center (D.boundary.owner j)) ≤ D.rho ^ 2 :=
    (D.anchor_rods j).2
  have hbase := owner_footprint_tangent_base (rho_pos D) (rho_lt_upperRadius D).le
    upperRadius_lt_one ht (D.boundary.switch_unit a_prev) (D.boundary.switch_unit j) hO_prev hO_cur
  rw [st.anchor_eq a_prev, st.anchor_eq j, complex_dist_sq_eq, complex_norm_sq_eq]
  cases h with
  | zero =>
    have h0 : length (vsub (D.center (D.boundary.owner j)) X) = 0 := by
      have hnn := length_nonneg (vsub (D.center (D.boundary.owner j)) X)
      simp at hreach
      linarith
    have hsq0 : sqNorm (vsub (D.center (D.boundary.owner j)) X) = 0 := by
      have := length_sq (vsub (D.center (D.boundary.owner j)) X)
      rw [h0] at this; linarith
    have hXeq : X = D.center (D.boundary.owner j) := by
      have hv := (Geometry.Basic.sqNorm_eq_zero_iff _).mp hsq0
      have hv1 : (D.center (D.boundary.owner j)).1 - X.1 = 0 := congrArg Prod.fst hv
      have hv2 : (D.center (D.boundary.owner j)).2 - X.2 = 0 := congrArg Prod.snd hv
      ext <;> linarith
    rw [hXeq]
    simpa [k_fac, a_h, c_h, Q0, a_t, b_t] using hbase
  | succ h' =>
    have hh_pos : (0 : ℝ) < ((h' + 1 : ℕ) : ℝ) := by positivity
    have hRf_pos : 0 < Rf := lt_trans hh_pos hRf
    have hk_pos : 0 < k_fac := by
      dsimp [k_fac]
      have : ((h' + 1 : ℕ) : ℝ) / Rf < 1 := (div_lt_one hRf_pos).mpr hRf
      linarith
    set O := D.center (D.boundary.owner j)
    set Δ := vsub O X
    have hperf : 0 ≤ sqNorm ((((h' + 1 : ℕ) : ℝ) * O.1 - Rf * Δ.1,
        ((h' + 1 : ℕ) : ℝ) * O.2 - Rf * Δ.2)) / (((h' + 1 : ℕ) : ℝ) * Rf) :=
      div_nonneg (sqNorm_nonneg _) (mul_pos hh_pos hRf_pos).le
    have hquad : k_fac * sqNorm O + (1 - Rf / ((h' + 1 : ℕ) : ℝ)) * sqNorm Δ ≤ sqNorm X := by
      have hid : sqNorm X - k_fac * sqNorm O - (1 - Rf / ((h' + 1 : ℕ) : ℝ)) * sqNorm Δ =
          sqNorm ((((h' + 1 : ℕ) : ℝ) * O.1 - Rf * Δ.1,
            ((h' + 1 : ℕ) : ℝ) * O.2 - Rf * Δ.2)) / (((h' + 1 : ℕ) : ℝ) * Rf) := by
        dsimp [k_fac, Δ, vsub, sqNorm]
        field_simp [hh_pos.ne', hRf_pos.ne']
        ring
      linarith
    have hΔ_sq : sqNorm Δ ≤ (((h' + 1 : ℕ) : ℝ) * D.rho) ^ 2 := by
      rw [← length_sq Δ]
      have hnn := length_nonneg Δ
      nlinarith
    have hcoeff_neg : 1 - Rf / ((h' + 1 : ℕ) : ℝ) ≤ 0 := by
      have : 1 < Rf / ((h' + 1 : ℕ) : ℝ) := (one_lt_div hh_pos).mpr hRf
      linarith
    have hΔ_bound : (1 - Rf / ((h' + 1 : ℕ) : ℝ)) * ((((h' + 1 : ℕ) : ℝ) * D.rho) ^ 2) ≤
        (1 - Rf / ((h' + 1 : ℕ) : ℝ)) * sqNorm Δ :=
      mul_le_mul_of_nonpos_left hΔ_sq hcoeff_neg
    have hΔ_simp : (1 - Rf / ((h' + 1 : ℕ) : ℝ)) * ((((h' + 1 : ℕ) : ℝ) * D.rho) ^ 2) =
        D.rho ^ 2 * ((((h' + 1 : ℕ) : ℝ) ^ 2) - ((h' + 1 : ℕ) : ℝ) * Rf) := by
      field_simp [hh_pos.ne']
    have hbase_mul := mul_le_mul_of_nonneg_left hbase hk_pos.le
    dsimp [a_h, c_h]
    dsimp [a_t, b_t, Q0] at hbase_mul ⊢
    linarith

/-- Downward-rounded chord-coefficient corollary (`c_lo ≤ c_h`) matching exact
integer matrix assembly in K5 Hermitian SDP verification. -/
theorem K5PhysicalState.anchor_footprint_tangent_floor
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    (j : Fin D.B) (h : ℕ) (X : Point)
    (hreach : length (vsub (D.center (D.boundary.owner j)) X) ≤ (h : ℝ) * D.rho)
    {t Rf c_lo : ℝ} (ht : 0 < t) (hRf : (h : ℝ) < Rf)
    (hclo : c_lo ≤ upperRadius ^ 2 * (1 - (h : ℝ) / Rf) *
      (Q0 * (t + Q0 ^ 2 / t - 2 * Q0)) / 4) :
    -(‖toComplex X‖ ^ 2) +
      c_lo * ‖st.anchor ((finRotate D.B).symm j) - st.anchor j‖ ^ 2 ≤
      -(D.rho ^ 2 * ((1 - (h : ℝ) / Rf) * (Q0 ^ 2 + 1 - Q0 * (t + 1 / t)) +
        (h : ℝ) ^ 2 - (h : ℝ) * Rf)) := by
  have htan := st.anchor_footprint_tangent_bound j h X hreach ht hRf
  have hsq_nn : 0 ≤ ‖st.anchor ((finRotate D.B).symm j) - st.anchor j‖ ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hclo hsq_nn
  linarith

/-! #### 3.4 Exact 8-Hop DBM Turn Lifting (`ShortTurnPath` + `IntegerDifferenceClosure` + `CyclicAngleTransport`) -/

/-- Exact chord-angle identity on the unit circle: `length (vsub q p) = 2 sin(angle p q / 2)`. -/
theorem unit_circle_chord_eq_two_sin_half {p q : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1) :
    length (vsub q p) = 2 * Real.sin (angle p q / 2) := by
  have hlp : length p = 1 := by simp [length, hp]
  have hlq : length q = 1 := by simp [length, hq]
  have hsq : sqNorm (vsub q p) = (2 * Real.sin (angle p q / 2)) ^ 2 := by
    have h1 : sqNorm (vsub q p) = sqDist p q := by dsimp [sqNorm, vsub, sqDist]; ring
    rw [h1, sqDist_eq, hp, hq, gram p q, hlp, hlq, one_mul, one_mul]
    have hcos : Real.cos (angle p q) = 1 - 2 * (Real.sin (angle p q / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul' (angle p q / 2)
      have harg : 2 * (angle p q / 2) = angle p q := by ring
      rw [harg] at h2
      linarith [Real.sin_sq_add_cos_sq (angle p q / 2)]
    rw [hcos]; ring
  have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [(angle_mem_Icc p q).1],
      by linarith [(angle_mem_Icc p q).2, Real.pi_pos]⟩
  unfold length
  rw [hsq, Real.sqrt_sq (by linarith)]

/-- Any `m`-hop unit-radius rod path between two anchors `j, k` bounds their
principal chord turn by `arcsin (m * U_30 / 2) / π` (strictly non-trivial for
every `m ≤ 8` since `8 * U_30 / 2 < 1`). -/
theorem unit_rod_path_chord_turn_le (D : RadialStrictVoronoiCover 30 radius)
    {m : ℕ} {j k : Fin D.B} (q : Fin (m + 1) → Point)
    (hq0 : q 0 = D.boundary.switch j) (hqm : q (Fin.last m) = D.boundary.switch k)
    (hstep : ∀ i : Fin m, sqDist (q i.castSucc) (q i.succ) ≤ D.rho ^ 2) :
    angle (D.boundary.switch j) (D.boundary.switch k) ≤
      2 * Real.arcsin ((m : ℝ) * upperRadius / 2) ∧
    |Geometry.Basic.SignedAngle.turn (D.boundary.switch j) (D.boundary.switch k)| ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by
  have hlen := unit_rod_path_length_le D.radius_nonneg q hstep
  rw [hq0, hqm, length_vsub_swap,
      unit_circle_chord_eq_two_sin_half (D.boundary.switch_unit j) (D.boundary.switch_unit k)] at hlen
  have hsin_le : Real.sin (angle (D.boundary.switch j) (D.boundary.switch k) / 2) ≤
      (m : ℝ) * upperRadius / 2 := by
    have h1 : (m : ℝ) * D.rho ≤ (m : ℝ) * upperRadius :=
      mul_le_mul_of_nonneg_left (rho_lt_upperRadius D).le (Nat.cast_nonneg m)
    linarith
  have hang_le : angle (D.boundary.switch j) (D.boundary.switch k) / 2 ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) := by
    have h := Real.arcsin_le_arcsin hsin_le
    have hmem := angle_mem_Icc (D.boundary.switch j) (D.boundary.switch k)
    rw [Real.arcsin_sin (by linarith [hmem.1, Real.pi_pos]) (by linarith [hmem.2])] at h
    exact h
  refine ⟨by linarith, ?_⟩
  rw [abs_turn]
  have hdiv := div_le_div_of_nonneg_right (show angle (D.boundary.switch j) (D.boundary.switch k) ≤
      2 * Real.arcsin ((m : ℝ) * upperRadius / 2) by linarith) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  calc
    angle (D.boundary.switch j) (D.boundary.switch k) / (2 * Real.pi)
        ≤ (2 * Real.arcsin ((m : ℝ) * upperRadius / 2)) / (2 * Real.pi) := hdiv
    _ = Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by field_simp [Real.pi_ne_zero]

/-- Explicit 8-hop admissibility check at `U_30 = 218039432 / 10^9`:
for every `m ≤ 8`, `m * upperRadius / 2 ≤ 1`. -/
theorem eight_hop_admissible {m : ℕ} (hm : m ≤ 8) :
    (m : ℝ) * upperRadius / 2 ≤ 1 := by
  have hmR : (m : ℝ) ≤ 8 := by exact_mod_cast hm
  have h8 : (8 : ℝ) * upperRadius / 2 ≤ 1 := by
    norm_num [upperRadius, upperRadiusQ]
  nlinarith [upperRadius_pos]

/-- Consecutive anchor switch step along the boundary cycle has exact principal
signed turn `arc D (next k) ∈ (0, arcsin U_30 / π)`. -/
theorem switch_step_turn_eq (D : RadialStrictVoronoiCover 30 radius) (k : Fin D.B) :
    Geometry.Basic.SignedAngle.turn (D.boundary.switch k) (D.boundary.switch (D.boundary.next k)) =
      Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next k) := by
  have h1 : D.boundary.switch k = boundaryPoint (D.boundary.turns (D.boundary.next k).castSucc) :=
    D.boundary.switch_eq_next_start k
  have h2 : D.boundary.switch (D.boundary.next k) =
      boundaryPoint (D.boundary.turns (D.boundary.next k).succ) := rfl
  rw [h1, h2]
  apply turn_boundaryPoint
  have hpos := D.boundary.arc_span_pos (D.boundary.next k)
  have hlt := D.boundary.arc_span_lt_one_sixth D.normalizedCover D.rho_half (D.boundary.next k)
  exact ⟨by linarith, by linarith⟩

/-- Forward `m`-hop DBM turn lifting via `ShortTurnPath.prefix_eq_turn_of_edge_bound`:
whenever `j < k` (`s = k - j` boundary steps) and `s * (arcsin U_30 / π) + arcsin(m U_30 / 2) / π < 1`,
an `m`-hop unit-rod path from anchor `j` to anchor `k` forces the exact unwrapped
angle bound `φ k - φ j ≤ 2 * arcsin (m * U_30 / 2)`. -/
theorem K5PhysicalState.anchor_forward_turn_lift
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    {j k : Fin D.B} (hjk : j.val < k.val)
    {m : ℕ} (q : Fin (m + 1) → Point)
    (hq0 : q 0 = D.boundary.switch j) (hqm : q (Fin.last m) = D.boundary.switch k)
    (hstep : ∀ i : Fin m, sqDist (q i.castSucc) (q i.succ) ≤ D.rho ^ 2)
    (hshort : ((k.val - j.val : ℕ) : ℝ) * (Real.arcsin upperRadius / Real.pi) +
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi < 1) :
    st.φ k - st.φ j ≤ 2 * Real.arcsin ((m : ℝ) * upperRadius / 2) := by
  let s := k.val - j.val
  have hBpos := D.boundary.count_pos
  let idx : ℕ → Fin D.B := fun i => ⟨(j.val + i) % D.B, Nat.mod_lt _ hBpos⟩
  let p : ℕ → Point := fun i => D.boundary.switch (idx i)
  have hp0 : p 0 = D.boundary.switch j := by
    dsimp [p, idx]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hps : p s = D.boundary.switch k := by
    dsimp [p, idx, s]; congr 1
    apply Fin.ext
    rw [show j.val + (k.val - j.val) = k.val by omega]
    exact Nat.mod_eq_of_lt k.isLt
  have hp_len : ∀ i, i ≤ s → 0 < length (p i) := fun i _ => by
    have h1 : sqNorm (p i) = 1 := D.boundary.switch_unit (idx i)
    simp [length, h1]
  have hstep_idx (i : ℕ) (hi : i < s) : idx (i + 1) = D.boundary.next (idx i) := by
    rw [next_eq_finRotate D.boundary]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [idx]
    have hlt1 : j.val + i < D.B := by have := k.isLt; omega
    have hlt2 : j.val + (i + 1) < D.B := by have := k.isLt; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
    exact (Nat.mod_eq_of_lt hlt2).symm
  have hstep_turn (i : ℕ) (hi : i < s) :
      Geometry.Basic.SignedAngle.turn (p i) (p (i + 1)) =
        st.gapRad (idx i) / (2 * Real.pi) := by
    dsimp [p]
    rw [hstep_idx i hi, switch_step_turn_eq D (idx i)]
    have hg : st.gapRad (idx i) =
        2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next (idx i)) := by
      have h1 := st.φ_eq_prefix (idx i)
      have h2 := st.φ_eq_prefix (idx (i + 1))
      have hlt1 : j.val + i < D.B := by have := k.isLt; omega
      have hlt2 : j.val + (i + 1) < D.B := by have := k.isLt; omega
      have hval1 : (idx i).val = j.val + i := Nat.mod_eq_of_lt hlt1
      have hval2 : (idx (i + 1)).val = j.val + i + 1 := Nat.mod_eq_of_lt hlt2
      have hgap_step : anglePrefix st.gapRad (idx (i + 1)) - anglePrefix st.gapRad (idx i) =
          st.gapRad (idx i) := by
        rw [← prefix_angle, ← prefix_angle, hval2, ← hval1]
        exact prefix_step st.gapRad (idx i)
      have hdiff_phi : st.φ (idx (i + 1)) - st.φ (idx i) = st.gapRad (idx i) := by
        linarith
      have hpolar1 := st.anchor_polar (idx i)
      have hpolar2 := st.anchor_polar (idx (i + 1))
      have hturn_eq : st.φ (idx (i + 1)) - st.φ (idx i) =
          2 * Real.pi * Energy.Analytic.RadialStrictVoronoiCover.arc D (D.boundary.next (idx i)) := by
        have hlt_pi : st.gapRad (idx i) < Real.pi := by
          have h1 := st.gapRad_le_cap (idx i)
          have ha := Real.arcsin_lt_pi_div_two.mpr upperRadius_lt_one
          linarith
        have hval := Geometry.Basic.SignedAngle.value_of_polar_lifts
          (p := D.boundary.switch (idx i)) (q := D.boundary.switch (idx (i + 1)))
          (α := st.φ (idx i)) (β := st.φ (idx (i + 1)))
          (by simp [length, D.boundary.switch_unit]) (by simp [length, D.boundary.switch_unit])
          (by rw [show length (D.boundary.switch (idx i)) = 1 by simp [length, D.boundary.switch_unit]];
              simpa [Geometry.Wheel.PolarChordDistance.polarPoint, circle] using hpolar1)
          (by rw [show length (D.boundary.switch (idx (i + 1))) = 1 by simp [length, D.boundary.switch_unit]];
              simpa [Geometry.Wheel.PolarChordDistance.polarPoint, circle] using hpolar2)
          ⟨by linarith [st.gapRad_pos (idx i), Real.pi_pos], by linarith⟩
        have ht := switch_step_turn_eq D (idx i)
        have hsw_next : D.boundary.switch (D.boundary.next (idx i)) =
            D.boundary.switch (idx (i + 1)) := congrArg _ (hstep_idx i hi).symm
        rw [hsw_next] at ht
        unfold Geometry.Basic.SignedAngle.turn at ht
        rw [hval] at ht
        have := (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp ht
        linarith
      linarith
    rw [hg]
    field_simp [Real.pi_ne_zero]
  have he_bound (i : ℕ) (hi : i < s) :
      |Geometry.Basic.SignedAngle.turn (p i) (p (i + 1))| ≤
        Real.arcsin upperRadius / Real.pi := by
    rw [hstep_turn i hi, abs_of_pos (div_pos (st.gapRad_pos _) (by positivity))]
    have h1 := st.gapRad_le_cap (idx i)
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    calc
      st.gapRad (idx i) / (2 * Real.pi) ≤ (2 * Real.arcsin upperRadius) / (2 * Real.pi) := h2
      _ = Real.arcsin upperRadius / Real.pi := by field_simp [Real.pi_ne_zero]
  have hchord := unit_rod_path_chord_turn_le D q hq0 hqm hstep
  have hend : |Geometry.Basic.SignedAngle.turn (p 0) (p s)| ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by
    rw [hp0, hps]; exact hchord.2
  have hlift := prefix_eq_turn_of_edge_bound hp_len he_bound hend hshort
  have hpref_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» p s =
      (st.φ k - st.φ j) / (2 * Real.pi) := by
    unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
    have hsum : (∑ i ∈ Finset.range s, Geometry.Basic.SignedAngle.turn (p i) (p (i + 1))) =
        ∑ i ∈ Finset.range s, (st.φ (idx (i + 1)) - st.φ (idx i)) / (2 * Real.pi) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < s := Finset.mem_range.mp hi
      rw [hstep_turn i hi']
      have hlt1 : j.val + i < D.B := by have := k.isLt; omega
      have hlt2 : j.val + (i + 1) < D.B := by have := k.isLt; omega
      have hval1 : (idx i).val = j.val + i := Nat.mod_eq_of_lt hlt1
      have hval2 : (idx (i + 1)).val = j.val + i + 1 := Nat.mod_eq_of_lt hlt2
      have hgap_step : anglePrefix st.gapRad (idx (i + 1)) - anglePrefix st.gapRad (idx i) =
          st.gapRad (idx i) := by
        rw [← prefix_angle, ← prefix_angle, hval2, ← hval1]
        exact prefix_step st.gapRad (idx i)
      have h1 := st.φ_eq_prefix (idx i)
      have h2 := st.φ_eq_prefix (idx (i + 1))
      congr 1; linarith
    rw [hsum, ← Finset.sum_div, Finset.sum_range_sub (fun i => st.φ (idx i))]
    have hidx0 : idx 0 = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hidxs : idx s = k := Fin.ext (by
      dsimp [idx, s]; rw [show j.val + (k.val - j.val) = k.val by omega]; exact Nat.mod_eq_of_lt k.isLt)
    rw [hidx0, hidxs]
  rw [hpref_eq, hp0, hps] at hlift
  have hle : (st.φ k - st.φ j) / (2 * Real.pi) ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by
    rw [hlift]
    exact (le_abs_self _).trans hchord.2
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hrhs : 2 * Real.pi * (Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi) =
      2 * Real.arcsin ((m : ℝ) * upperRadius / 2) := by field_simp [Real.pi_ne_zero]
  have hlhs : 2 * Real.pi * ((st.φ k - st.φ j) / (2 * Real.pi)) = st.φ k - st.φ j := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Backward wrapping `m`-hop DBM turn lifting via `ShortTurnPath.prefix_eq_turn_of_edge_bound`:
whenever `j < k` (`s_bwd = B - (k - j)` boundary steps wrapping through `0`) and
`s_bwd * (arcsin U_30 / π) + arcsin(m U_30 / 2) / π < 1`, an `m`-hop unit-rod path
between anchors `k` and `j` forces `φ j - φ k ≤ 2 * arcsin (m * U_30 / 2) - 2π`. -/
theorem K5PhysicalState.anchor_backward_turn_lift
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    {j k : Fin D.B} (hjk : j.val < k.val)
    {m : ℕ} (q : Fin (m + 1) → Point)
    (hq0 : q 0 = D.boundary.switch k) (hqm : q (Fin.last m) = D.boundary.switch j)
    (hstep : ∀ i : Fin m, sqDist (q i.castSucc) (q i.succ) ≤ D.rho ^ 2)
    (hshort : ((D.B - (k.val - j.val) : ℕ) : ℝ) * (Real.arcsin upperRadius / Real.pi) +
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi < 1) :
    st.φ j - st.φ k ≤ 2 * Real.arcsin ((m : ℝ) * upperRadius / 2) - 2 * Real.pi := by
  let s := D.B - (k.val - j.val)
  have hBpos := D.boundary.count_pos
  let idx : ℕ → Fin D.B := fun i => ⟨(k.val + i) % D.B, Nat.mod_lt _ hBpos⟩
  let p : ℕ → Point := fun i => D.boundary.switch (idx i)
  have hp0 : p 0 = D.boundary.switch k := by
    dsimp [p, idx]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have hps : p s = D.boundary.switch j := by
    dsimp [p, idx, s]; congr 1
    apply Fin.ext
    have hkj : k.val + (D.B - (k.val - j.val)) = j.val + D.B := by have := k.isLt; omega
    simp only [hkj, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hp_len : ∀ i, i ≤ s → 0 < length (p i) := fun i _ => by
    have h1 : sqNorm (p i) = 1 := D.boundary.switch_unit (idx i)
    simp [length, h1]
  have hstep_idx (i : ℕ) : idx (i + 1) = D.boundary.next (idx i) := by
    rw [next_eq_finRotate D.boundary]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [idx]
    rw [Nat.mod_add_mod, add_assoc]
  have hstep_turn (i : ℕ) :
      Geometry.Basic.SignedAngle.turn (p i) (p (i + 1)) =
        st.gapRad (idx i) / (2 * Real.pi) := by
    dsimp [p]
    rw [hstep_idx i, switch_step_turn_eq D (idx i)]
    have hlt_pi : st.gapRad (idx i) < Real.pi := by
      have h1 := st.gapRad_le_cap (idx i)
      have ha := Real.arcsin_lt_pi_div_two.mpr upperRadius_lt_one
      linarith
    have hdiff_mod :
        (if (idx i).val + 1 < D.B then st.φ (idx (i + 1)) else st.φ ⟨0, hBpos⟩ + 2 * Real.pi) -
          st.φ (idx i) = st.gapRad (idx i) := by
      have h1 := st.φ_eq_prefix (idx i)
      by_cases hlt : (idx i).val + 1 < D.B
      · have hval : (idx (i + 1)).val = (idx i).val + 1 := by
          rw [hstep_idx i, next_eq_finRotate D.boundary,
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          exact Nat.mod_eq_of_lt hlt
        have h2 := st.φ_eq_prefix (idx (i + 1))
        have hstep_p : anglePrefix st.gapRad (idx (i + 1)) - anglePrefix st.gapRad (idx i) =
            st.gapRad (idx i) := by
          rw [← prefix_angle, ← prefix_angle, hval]
          exact prefix_step st.gapRad (idx i)
        simp only [hlt, ↓reduceIte]
        linarith
      · have hlast : (idx i).val + 1 = D.B := by have := (idx i).isLt; omega
        have hstep_p := prefix_step st.gapRad (idx i)
        rw [hlast, prefix_all, st.gapRad_sum, prefix_angle] at hstep_p
        simp only [hlt, ↓reduceIte]
        linarith
    have hpolar1 := st.anchor_polar (idx i)
    have hpolar2 : D.boundary.switch (idx (i + 1)) =
        circle (if (idx i).val + 1 < D.B then st.φ (idx (i + 1))
                else st.φ ⟨0, hBpos⟩ + 2 * Real.pi) := by
      by_cases hlt : (idx i).val + 1 < D.B
      · simp only [hlt, ↓reduceIte]; exact st.anchor_polar (idx (i + 1))
      · have hlast : (idx i).val + 1 = D.B := by have := (idx i).isLt; omega
        have hzero : idx (i + 1) = ⟨0, hBpos⟩ := by
          rw [hstep_idx i, next_eq_finRotate D.boundary]
          apply Fin.ext
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hlast,
              Nat.mod_self]
        simp only [hlt, ↓reduceIte, hzero]
        rw [st.anchor_polar ⟨0, hBpos⟩]
        simp [circle, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hval := Geometry.Basic.SignedAngle.value_of_polar_lifts
      (p := D.boundary.switch (idx i)) (q := D.boundary.switch (idx (i + 1)))
      (α := st.φ (idx i))
      (β := if (idx i).val + 1 < D.B then st.φ (idx (i + 1)) else st.φ ⟨0, hBpos⟩ + 2 * Real.pi)
      (by simp [length, D.boundary.switch_unit]) (by simp [length, D.boundary.switch_unit])
      (by rw [show length (D.boundary.switch (idx i)) = 1 by simp [length, D.boundary.switch_unit]];
          simpa [Geometry.Wheel.PolarChordDistance.polarPoint, circle] using hpolar1)
      (by rw [show length (D.boundary.switch (idx (i + 1))) = 1 by simp [length, D.boundary.switch_unit]];
          simpa [Geometry.Wheel.PolarChordDistance.polarPoint, circle] using hpolar2)
      ⟨by linarith [st.gapRad_pos (idx i), Real.pi_pos], by linarith⟩
    have ht := switch_step_turn_eq D (idx i)
    have hsw_next : D.boundary.switch (D.boundary.next (idx i)) =
        D.boundary.switch (idx (i + 1)) := congrArg _ (hstep_idx i).symm
    rw [hsw_next] at ht
    unfold Geometry.Basic.SignedAngle.turn at ht
    rw [hval, hdiff_mod] at ht
    exact ht.symm
  have he_bound (i : ℕ) (_ : i < s) :
      |Geometry.Basic.SignedAngle.turn (p i) (p (i + 1))| ≤
        Real.arcsin upperRadius / Real.pi := by
    rw [hstep_turn i, abs_of_pos (div_pos (st.gapRad_pos _) (by positivity))]
    have h1 := st.gapRad_le_cap (idx i)
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    calc
      st.gapRad (idx i) / (2 * Real.pi) ≤ (2 * Real.arcsin upperRadius) / (2 * Real.pi) := h2
      _ = Real.arcsin upperRadius / Real.pi := by field_simp [Real.pi_ne_zero]
  have hchord := unit_rod_path_chord_turn_le D q hq0 hqm hstep
  have hend : |Geometry.Basic.SignedAngle.turn (p 0) (p s)| ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by
    rw [hp0, hps]; exact hchord.2
  have hlift := prefix_eq_turn_of_edge_bound hp_len he_bound hend hshort
  -- Prefix sum over the backward arc equals `(φ j + 2π - φ k) / (2π)`.
  let lifted : ℕ → ℝ := fun i =>
    st.φ (idx i) + if k.val + i < D.B then 0 else 2 * Real.pi
  have hpref_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» p s =
      (st.φ j + 2 * Real.pi - st.φ k) / (2 * Real.pi) := by
    unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
    have hsum : (∑ i ∈ Finset.range s, Geometry.Basic.SignedAngle.turn (p i) (p (i + 1))) =
        ∑ i ∈ Finset.range s, (lifted (i + 1) - lifted i) / (2 * Real.pi) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < s := Finset.mem_range.mp hi
      rw [hstep_turn i]
      congr 1
      have h1 := st.φ_eq_prefix (idx i)
      have h2 := st.φ_eq_prefix (idx (i + 1))
      by_cases hlt1 : k.val + (i + 1) < D.B
      · have hlt0 : k.val + i < D.B := by omega
        have hval0 : (idx i).val = k.val + i := Nat.mod_eq_of_lt hlt0
        have hval1 : (idx (i + 1)).val = k.val + i + 1 := Nat.mod_eq_of_lt (by omega)
        have hstep_p : anglePrefix st.gapRad (idx (i + 1)) - anglePrefix st.gapRad (idx i) =
            st.gapRad (idx i) := by
          rw [← prefix_angle, ← prefix_angle, hval1, ← hval0]
          exact prefix_step st.gapRad (idx i)
        dsimp [lifted]
        simp only [hlt1, hlt0, ↓reduceIte]
        linarith
      · by_cases hlt0 : k.val + i < D.B
        · have hlast : k.val + (i + 1) = D.B := by omega
          have hval0 : (idx i).val = k.val + i := Nat.mod_eq_of_lt hlt0
          have hidx1 : idx (i + 1) = ⟨0, hBpos⟩ := Fin.ext (by dsimp [idx]; rw [hlast, Nat.mod_self])
          have hstep_p := prefix_step st.gapRad (idx i)
          rw [show (idx i).val + 1 = D.B by omega, prefix_all, st.gapRad_sum,
              prefix_angle] at hstep_p
          have hzero : anglePrefix st.gapRad ⟨0, hBpos⟩ = 0 := by rw [← prefix_angle]; simp
          dsimp [lifted]
          simp only [hlt1, hlt0, ↓reduceIte, hidx1]
          rw [hidx1, hzero] at h2
          linarith
        · have hbound : k.val + (i + 1) < 2 * D.B := by have := k.isLt; omega
          have hval0 : (idx i).val = k.val + i - D.B := by
            dsimp [idx]
            have hge : D.B ≤ k.val + i := by omega
            have hltB : k.val + i - D.B < D.B := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltB]
          have hval1 : (idx (i + 1)).val = (idx i).val + 1 := by
            rw [hval0]
            dsimp [idx]
            have hge : D.B ≤ k.val + (i + 1) := by omega
            have hltB : k.val + (i + 1) - D.B < D.B := by omega
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hltB]
            omega
          have hstep_p : anglePrefix st.gapRad (idx (i + 1)) - anglePrefix st.gapRad (idx i) =
              st.gapRad (idx i) := by
            rw [← prefix_angle, ← prefix_angle, hval1]
            exact prefix_step st.gapRad (idx i)
          dsimp [lifted]
          simp only [hlt1, hlt0, ↓reduceIte]
          linarith
    rw [hsum, ← Finset.sum_div, Finset.sum_range_sub lifted]
    have hidx0 : idx 0 = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    have hidxs : idx s = j := Fin.ext (by
      have hkj : k.val + (D.B - (k.val - j.val)) = j.val + D.B := by have := k.isLt; omega
      simp only [idx, s, hkj, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
    have hl0 : lifted 0 = st.φ k := by
      simp only [lifted, hidx0, add_zero, k.isLt, ↓reduceIte]
    have hls : lifted s = st.φ j + 2 * Real.pi := by
      have hge : ¬ (k.val + s < D.B) := by dsimp [s]; have := k.isLt; omega
      simp only [lifted, hidxs, hge, ↓reduceIte]
    rw [hl0, hls]
  rw [hpref_eq, hp0, hps] at hlift
  have hle : (st.φ j + 2 * Real.pi - st.φ k) / (2 * Real.pi) ≤
      Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi := by
    rw [hlift]
    exact (le_abs_self _).trans hchord.2
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hrhs : 2 * Real.pi * (Real.arcsin ((m : ℝ) * upperRadius / 2) / Real.pi) =
      2 * Real.arcsin ((m : ℝ) * upperRadius / 2) := by field_simp [Real.pi_ne_zero]
  have hlhs : 2 * Real.pi * ((st.φ j + 2 * Real.pi - st.φ k) / (2 * Real.pi)) =
      st.φ j + 2 * Real.pi - st.φ k := by field_simp [Real.pi_ne_zero]
  linarith

/-- Direct `IntegerDifferenceClosure.sound` bridge for scaled integer DBM tables
on `st.φ`: if every edge `e ∈ edges` holds for `scale * (φ i - φ 0)` and `top`
bounds all differences, then every closed DBM entry holds on `st.φ`. -/
theorem K5PhysicalState.anchor_dbm_closure_sound
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    (scale : ℝ) (top : ℤ) (edges : List Edge)
    (hbox : ∀ i j : Fin D.B, scale * (st.φ j - st.φ i) ≤ (top : ℝ))
    (hedges : ∀ e ∈ edges,
      (if ht : e.target < D.B then scale * st.φ ⟨e.target, ht⟩ else 0) -
        (if hs : e.source < D.B then scale * st.φ ⟨e.source, hs⟩ else 0) ≤ (e.weight : ℝ)) :
    ∀ i j : Fin D.B,
      scale * (st.φ j - st.φ i) ≤
        (matrixGet top (DiskCovering.Exact.Root.IntegerDifferenceClosure.run (B := D.B) top edges) i j : ℝ) := by
  let ang : ℕ → ℝ := fun k => if hk : k < D.B then scale * st.φ ⟨k, hk⟩ else 0
  have hsound := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := D.B) top edges ang
    (fun i j => by
      have hi : ang i.val = scale * st.φ i := by simp [ang, i.isLt]
      have hj : ang j.val = scale * st.φ j := by simp [ang, j.isLt]
      rw [hi, hj]
      have := hbox i j; linarith)
    hedges
  intro i j
  have h := hsound i j
  have hi : ang i.val = scale * st.φ i := by simp [ang, i.isLt]
  have hj : ang j.val = scale * st.φ j := by simp [ang, j.isLt]
  rw [hi, hj] at h
  linarith

/-- Direct `CyclicAngleTransport.circle_transport` and `Domain` bridge on `D`'s
actual boundary switches and radian gaps. -/
theorem K5PhysicalState.anchor_cyclic_transport
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    (d : Data D.B) (hd : d.Valid) :
    (∀ i : Fin D.B,
      reflect d.reverse (D.boundary.switch (d.anchor i)) =
        circle ((d.sign : ℝ) * st.φ d.base + anglePrefix (fun j => st.gapRad (d.gap j)) i)) ∧
    (∀ cap : ℚ, 2 * Real.arcsin upperRadius ≤ (cap : ℝ) →
      Domain cap (fun j => st.gapRad (d.gap j))) := by
  constructor
  · intro i
    rw [st.anchor_polar (d.anchor i), st.φ_eq_prefix (d.anchor i),
        circle_transport d hd st.gapRad st.gapRad_sum (st.φ ⟨0, D.boundary.count_pos⟩) i,
        ← st.φ_eq_prefix d.base]
  · intro cap hcap
    exact d.domain hd ⟨fun j => ⟨(st.gapRad_pos j).le, (st.gapRad_le_cap j).trans hcap⟩,
      st.gapRad_sum⟩

/-! #### 3.5 Circle-Anchor Area, BoundaryGram, Dihedral `SharedSchurKernel`, & `SignedCircleTangent` -/

/-- Exact sine-area formula for `D`'s unit anchor polygon via `CircleAnchorArea.area_eq_sin`. -/
theorem K5PhysicalState.anchor_cycle_area_eq_sin
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D) :
    area D.boundary.next (fun k => D.boundary.switch k) =
      (1 / 2 : ℝ) * ∑ k : Fin D.B, Real.sin (st.gapRad k) := by
  refine area_eq_sin D.boundary.next st.φ st.gapRad (fun k => D.boundary.switch k)
    (fun k => st.anchor_polar k) (fun k => ?_)
  have hnext : D.boundary.next k = finRotate D.B k := next_eq_finRotate D.boundary k
  by_cases hlt : k.val + 1 < D.B
  · have hnv : (D.boundary.next k).val = k.val + 1 := by
      rw [hnext, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact Nat.mod_eq_of_lt hlt
    have hstep : anglePrefix st.gapRad (D.boundary.next k) - anglePrefix st.gapRad k =
        st.gapRad k := by
      rw [← prefix_angle, ← prefix_angle, hnv]
      exact prefix_step st.gapRad k
    have hdiff : st.φ (D.boundary.next k) - st.φ k = st.gapRad k := by
      rw [st.φ_eq_prefix (D.boundary.next k), st.φ_eq_prefix k]; linarith
    rw [hdiff]
  · have hlast : k.val + 1 = D.B := by have := k.isLt; dsimp [RadialStrictVoronoiCover.B] at this hlt ⊢; omega
    have hzero : D.boundary.next k = ⟨0, D.boundary.count_pos⟩ := by
      rw [hnext]
      apply Fin.ext
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hlast,
          Nat.mod_self]
    have hstep := prefix_step st.gapRad k
    rw [hlast, prefix_all, st.gapRad_sum, prefix_angle] at hstep
    have h0 : anglePrefix st.gapRad ⟨0, D.boundary.count_pos⟩ = 0 := by
      rw [← prefix_angle]; simp
    have hdiff : st.φ (D.boundary.next k) - st.φ k = st.gapRad k - 2 * Real.pi := by
      rw [hzero, st.φ_eq_prefix ⟨0, D.boundary.count_pos⟩, st.φ_eq_prefix k, h0]; linarith
    rw [hdiff, Real.sin_sub_two_pi]

/-- Exact concave endpoint-extremum lower bound on `D`'s unit anchor polygon area
via `CircleAnchorArea.sineArea_lower_two_pi_concave`. -/
theorem K5PhysicalState.anchor_cycle_area_lower_concave
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    {cap : ℝ} (k : ℕ) (hcap_lo : 2 * Real.arcsin upperRadius ≤ cap) (hcap_pi : cap ≤ Real.pi)
    (hl : (k : ℝ) * cap ≤ 2 * Real.pi) (hu : 2 * Real.pi ≤ ((k + 1 : ℕ) : ℝ) * cap) :
    ((k : ℝ) * Real.sin cap + Real.sin (2 * Real.pi - (k : ℝ) * cap)) / 2 ≤
      area D.boundary.next (fun j => D.boundary.switch j) := by
  rw [st.anchor_cycle_area_eq_sin]
  have hcap0 : 0 ≤ cap :=
    le_trans (mul_nonneg (by norm_num) (by
      simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin upperRadius_pos.le)) hcap_lo
  exact sineArea_lower_two_pi_concave st.gapRad k hcap0 hcap_pi
    (fun j => ⟨(st.gapRad_pos j).le, (st.gapRad_le_cap j).trans hcap_lo⟩) st.gapRad_sum hl hu

/-- Direct `BoundaryGram.corrected_response_lower` instantiation on `D`'s unit anchors. -/
theorem K5PhysicalState.anchor_boundary_gram_lower
    {D : RadialStrictVoronoiCover 30 radius} (_st : K5PhysicalState D)
    {K : Type*} [Fintype K] (W : Fin D.B → Fin D.B → ℝ)
    (a : K → Fin D.B → ℝ) (weight : K → ℝ) (hw : ∀ k, 0 ≤ weight k) :
    DiskCovering.Energy.Graph.networkEnergy
      (fun i j => W i j + ∑ k, weight k * a k i * a k j) (fun i => D.boundary.switch i) -
      (∑ k, weight k * (∑ i, a k i) ^ 2) ≤
    DiskCovering.Energy.Graph.networkEnergy W (fun i => D.boundary.switch i) :=
  corrected_response_lower W a weight (fun i => D.boundary.switch i) hw
    (fun i => D.boundary.switch_unit i)

/-- Dihedral invariance and downward Schur reduction on any ambient placement
extending unit boundary anchors (`SharedSchurKernel.dihedral_iff` + `sound`). -/
theorem shared_schur_dihedral_physical
    {N : ℕ} (pts : Fin N → Point) (e : Fin N ≃ Fin N) (reverse : Bool)
    (blocks : List (LocatedBlock N)) (u : Update N) (anchors : Finset (Fin N))
    (hblocks : blocks.all LocatedBlock.check = true)
    (hu : u.check (blocks.flatMap LocatedBlock.lower) = true)
    (hsupp : ∀ a ∈ u.unitShift, a.2 ∈ anchors)
    (hunit : ∀ i ∈ anchors, sqNorm (pts (e i)) = 1) :
    (u.budget : ℝ) <
      eval pts (relabel e (if reverse then
        reflected (blocks.flatMap LocatedBlock.original ++ u.localTerms)
      else (blocks.flatMap LocatedBlock.original ++ u.localTerms))) := by
  have hcanon : ∀ z : Fin N → Point, (∀ i ∈ anchors, sqNorm (z i) = 1) →
      (u.budget : ℝ) < eval z (blocks.flatMap LocatedBlock.original ++ u.localTerms) :=
    fun z hz => DiskCovering.Energy.Schur.SharedSchurKernel.sound hblocks hu z (fun a ha => hz a.2 (hsupp a ha))
  exact (dihedral_iff e reverse (blocks.flatMap LocatedBlock.original ++ u.localTerms)
    anchors (u.budget : ℝ)).mpr hcanon pts hunit

/-- Concrete `D`-anchored dihedral Schur reduction: when an ambient placement `pts`
places `D`'s unit switches at the transported anchor slots `e i`, unit-norm
hypotheses are discharged automatically from `D.boundary.switch_unit`. -/
theorem K5PhysicalState.shared_schur_dihedral_anchors
    {D : RadialStrictVoronoiCover 30 radius} (_st : K5PhysicalState D)
    {N : ℕ} (pts : Fin N → Point) (e : Fin N ≃ Fin N) (reverse : Bool)
    (blocks : List (LocatedBlock N)) (u : Update N) (anchors : Finset (Fin N))
    (hblocks : blocks.all LocatedBlock.check = true)
    (hu : u.check (blocks.flatMap LocatedBlock.lower) = true)
    (hsupp : ∀ a ∈ u.unitShift, a.2 ∈ anchors)
    (hanc : ∀ i ∈ anchors, ∃ k : Fin D.B, pts (e i) = D.boundary.switch k) :
    (u.budget : ℝ) <
      eval pts (relabel e (if reverse then
        reflected (blocks.flatMap LocatedBlock.original ++ u.localTerms)
      else (blocks.flatMap LocatedBlock.original ++ u.localTerms))) :=
  shared_schur_dihedral_physical pts e reverse blocks u anchors hblocks hu hsupp
    (fun i hi => by
      obtain ⟨k, hk⟩ := hanc i hi
      rw [hk]
      exact D.boundary.switch_unit k)

/-- Exact chord-cosine identity on `D`'s unit anchors (`‖a_i - a_j‖² = 2(1 - cos(2π x))`),
connecting `K5PhysicalState` directly to `SignedCircleTangent.pairSum`. -/
theorem K5PhysicalState.anchor_chord_sq_eq_cos
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D) (i j : Fin D.B) :
    ‖st.anchor i - st.anchor j‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * ((st.φ j - st.φ i) / (2 * Real.pi)))) := by
  rw [st.anchor_eq i, st.anchor_eq j, complex_dist_sq_eq]
  have hpi : 2 * Real.pi * ((st.φ j - st.φ i) / (2 * Real.pi)) = st.φ j - st.φ i := by
    field_simp [Real.pi_ne_zero]
  rw [hpi, st.anchor_polar i, st.anchor_polar j, Real.cos_sub]
  dsimp [circle, sqDist]
  linear_combination Real.sin_sq_add_cos_sq (st.φ i) + Real.sin_sq_add_cos_sq (st.φ j)

/-- Exact signed-circle tangent quadratic lower bound (`SignedCircleTangent.pair_sum_lower`
and `lower_after_remainders`) directly on `D`'s physical anchor chords. -/
theorem K5PhysicalState.anchor_signed_tangent_lower
    {D : RadialStrictVoronoiCover 30 radius} (st : K5PhysicalState D)
    {E : Type*} [Fintype E] (pair : E → Fin D.B × Fin D.B)
    (k lo hi a m : E → ℝ)
    (ha : ∀ e, a e ∈ Set.Icc (lo e) (hi e))
    (hx : ∀ e, (st.φ (pair e).2 - st.φ (pair e).1) / (2 * Real.pi) ∈ Set.Icc (lo e) (hi e))
    (hm : ∀ e, ∀ y ∈ Set.Icc (lo e) (hi e), m e ≤ k e * Real.cos (2 * Real.pi * y))
    (anchorLower linearLower negativeUpper piUpper : ℝ)
    (hanchor : anchorLower ≤ pairSum k a)
    (hlinear : linearLower ≤
      ∑ e, 4 * Real.pi * k e * Real.sin (2 * Real.pi * a e) *
        ((st.φ (pair e).2 - st.φ (pair e).1) / (2 * Real.pi) - a e))
    (hnegative : -negativeUpper ≤
      ∑ e, m e * ((st.φ (pair e).2 - st.φ (pair e).1) / (2 * Real.pi) - a e) ^ 2)
    (hnegative0 : 0 ≤ negativeUpper) (hpi : Real.pi ≤ piUpper) :
    anchorLower + linearLower - 4 * piUpper ^ 2 * negativeUpper ≤
      ∑ e, k e * ‖st.anchor (pair e).1 - st.anchor (pair e).2‖ ^ 2 := by
  let x : E → ℝ := fun e => (st.φ (pair e).2 - st.φ (pair e).1) / (2 * Real.pi)
  have heq : (∑ e, k e * ‖st.anchor (pair e).1 - st.anchor (pair e).2‖ ^ 2) = pairSum k x := by
    unfold pairSum
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [st.anchor_chord_sq_eq_cos (pair e).1 (pair e).2]
    dsimp [x]
    ring
  rw [heq]
  exact lower_after_remainders k lo hi a x m ha hx hm
    anchorLower linearLower negativeUpper piUpper hanchor hlinear hnegative hnegative0 hpi

end
end DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
