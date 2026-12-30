module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Exact.FixedInterval
public import DiskCovering.N30.Lower.Exact.CoordinateMVT
public import DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
public import DiskCovering.N30.Lower.Energy.HermitianObstruction
public import DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
public import DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
import Mathlib.Tactic

@[expose] public section

/-!
Unconditional geometric outer-shell decomposition, central-block coverage,
cyclic boundary excision complexes, and central-core triangulation extraction
directly on any prepared strict `30`-disk Voronoi competitor
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`:

1. **1D Pure-Kernel Chord & Bridge Area-Budget Certificates (`decide +kernel`)**:
   - Strict span caps for non-consecutive `OO` chords (`min r (B - r) ≤ B - 14`)
     and 2-edge interior bridges (`min h (B - h) ≤ B - 12`).
   - Exact convexity of `threeEdgeH` on `[0, 2 α_0]` and 1D monotonicity-certified
     area-budget refutations proving every non-consecutive `OO` chord encloses zero
     interior sites and every 2-edge bridge encloses at most one interior site (and
     zero when its short span is at least `4`, or `3` on `B = 15`).
2. **Global Face-Dual Connectivity, `OO`-Chord & Bridge Structure**:
   - Connectedness of the interior Voronoi graph `G[D.interiorSites]` without
     any cleanliness assumption, plus `oo_chord_insideSites_empty`,
     `no_oo_chord_of_clean`, `bridge_insideSites_card_le_one`, and
     `bridge_insideSites_empty_of_span_ge_four`.
3. **Unconditional `CoreBlockCover D` Constructors**:
   - Direct construction of `Frontend.SkeletonForward.CoreBlockCover D`
     from raw `D` whenever no interior shell leaf exists (and unconditionally
     for clean boundaries with `a = 0`, `B = 15` with `a = 0`, and single-ear
     boundaries with `e_1 ≤ 1, e_2 = 0, a = 0`).
4. **Unconditional `K4ExcisedComplex D B0` & `ZeroFootprintBalance`**:
   - Generic cyclic block chaining over contiguous boundary partitions.
   - Direct excision of all `e_1` single ears, `e_2` quad caps, and `a ∈ {0, 1}`
     attached leaves (exhaustively classifying `a = 1` into `h = 2` degree-4
     leaves, `h = 3` ear-merged leaves, and `h = 3` degree-5 leaves) with
     exact `ZeroFootprintBalance` proofs for `buildK4GlobalDualWeights`.
5. **Central Triangulation Extraction**:
   - Direct extraction of `(deepMap, centralTriFaces)` from `D` + `CoreBlockCover D`
     satisfying both orientation-matching and full face coverage for
     `Frontend.SkeletonForward`.
-/

namespace DiskCovering.N30.Lower.Geometry.OuterShellDecomposition

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   site_decomposition face_count_euler deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledNormRadius
   scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross scaledSectorArea_normalized
   lemma_B1_radial_band lemma_B1_owner_length lemma_B3_scaled lemma_B4_ccw_order
   lemma_B5_area_telescoping starAngleLeft starAngleRight angle_smul_of_pos cross_smul
   scaled_owner_length_pos)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_pos face_area_le_A0)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box1 autoCheck1 autoCheck1_sound)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (betaOfS chordSq chordSq_eq_cos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv radialRho_eq_Q radialRho_ge_five_halves radialRho_pos
   strictMonoOn_radialRho hasDerivAt_radialLogDeriv_pos open_chain_radial_product_ge
   threeEdgeH hasDerivAt_threeEdgeH)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (fastSqrt fastSqrt_contains certAsinIv certAsinIv_contains ownerFnIv
   u30Iv q30Iv m30Iv alpha30Iv beta30Iv asin2MIv
   checkU30TranscendentalWitnesses checkU30TranscendentalWitnesses_ok
   u30Iv_contains q30Iv_contains m30Iv_contains alpha30Iv_contains beta30Iv_contains)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (a0Iv a0Iv_contains)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (Q0_gt_one alphaMax_Q0_eq alphaMax_Q0_nonneg alphaMax_Q0_lt_pi_div_six
   betaOfS_scaledNormRadius scaledFootprintHalfAngle_mem
   sqDist_div_U_sq_eq_chordSq star_angle_sum_eq_pi
   scaled_voronoiAdjacent_sqDist_lt scaled_voronoiAdjacent_length_lt scaled_two_step_sqDist_lt
   ownerStep ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext chainPolarSpan chain_polar_span_eq
   physicalPadWeight faceVertexAngle sum_faceVertexAngle_over_faces
   sum_faceVertexAngle_over_vertices boundary_owner_angle_sum
   GlobalDualWeights dualFaceWeight dualBoundaryWeight)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy
   incidentFaces_card_eq_degree_of_interior exists_origin_deep_site
   extracted_core_invariants boundaryPrev boundaryShift boundaryShift_zero
   boundaryShift_one boundaryShift_add boundaryNext_prev boundaryPrev_next
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left
   boundaryEdgeFace_mem_right boundaryEdgeFace_unique boundaryEdgeApex
   boundaryEdgeApex_spec boundaryEdgeFace_val boundaryEdgeApex_mem_boundary_or_shell
   isOOOBoundaryEdge oooBoundaryEdges shellBoundaryEdges fanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   attachedLeafSites attachedLeafCount rawOOOEars_face_val
   forwardQuadCap_face_val backwardQuadCap_face_val rawOOOEars_not_next
   earOwnedEdges earOwnedEdges_card earOwnedEdges_subset_ooo
   earOwnedEdges_pairwiseDisjoint ear_cap_edges_le_ooo ear_cap_leaf_le_B)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord boundaryPrev_eq_ownerPrev ownerStep_two_ownerPrev
   ear_face_structure ear_excision_geometric_identities)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (scaledPolarGap_le_two_arcsin_upperRadius chainPolarSpan_lt_pi_of_le_seven
   chain_polar_span_eq_le_seven oo_chord_chainPolarSpan_le
   ownerStep_val ownerStep_eq_boundaryShift ownerStep_add ownerStep_injOn
   total_polar_sum_le_of_oo_chord b15_no_oo_chord b15_oooBoundaryEdges_empty
   b16_ooo_classified b16_oooBoundaryEdges_empty_of_no_ears
   CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   centralPatch_size_pos shellRing shellRing_shell shellRing_inj shellRing_surj
   centralFaces centralFaces_card_eq supIdx k1VertexEquiv k1VertexEquiv_bound
   k1VertexEquiv_shell k1VertexEquiv_deep k1FullFaces
   ForwardK1TriangulationMatch k1FullTriangulation_match_of_cover
   k1FullTriangulation_covers_all_faces k5Leaf_forwardK1Match_of_cover
   candLeaf_forward_excluded_of_cover candLeaf_forward_excluded_id_of_cover
   checkFacesEdgesInCandidateLeafIso checkFacesEdgesInCandidateLeaf)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (TriFace checkK1FaceIso canonFace)
open DiskCovering.N30.Lower.Energy.FlowDuality (K4SliceCert K4Kind)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (PadParams activeBoundaryCount MatchesK4Family)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
  (dualStepBoundaryWeight dualStepBoundaryWeight_one PhysicalLeaf4
   K4ExcisionBlock K4ExcisedComplex K4DualPriceData buildK4GlobalDualWeights
   buildK4GlobalDualWeights_wL buildK4GlobalDualWeights_wR)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq length_vsub_swap sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.Basic.VectorAngle
  (angle angle_symm angle_mem_Icc angle_pos_lt_pi_of_cross_pos angle_add_of_cross_pos
   cross_eq_of_nonneg lengths_pos_of_cross_pos gram)
open DiskCovering.Geometry.Basic.SignedAngle (second_endpoint_phase)
open DiskCovering.Geometry.Basic.TriangleChordAngles (triangle_angle_sum)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Wheel.PolarChordDistance (polarPoint)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
  (allEdges boundaryEdges boundary_partition sum_faces_eq_boundary)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
  (incidence LabelConnected incidence_cycle_finrank)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
  (neighbors mem_neighbors self_not_neighbor)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   positiveTriangle_positive directedEdges directed_or_swap_iff
   directed_edge_owners directed_edge_unique face_vertices_of_three orient_rotate)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace faceAngle)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
  (faceAngle_eq_of_vertices angle_sum_eq_two_pi)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary existsUnique_actual_filling)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient edgeCoefficient_eq_filter edgeCoefficient_of_filling
   touching_faces_card_le_two nonzero_across_edge)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex adj adj_symm originalBlock mem_originalBlock originalBlock_subset
   origin_mem deep_bypass block_deep_neighbors)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (Data)
open scoped BigOperators Classical

/-! ## Section 1: Pure-Kernel 1D Area-Budget Certificates & Scaled Bridge Inequalities -/

/-- Exact `FixedIv` enclosure of `arcsin(2 / M0)` extracted from
`Frontend.IntervalChecks.checkU30TranscendentalWitnesses_ok`. -/
theorem asin2MIv_contains : asin2MIv.Contains (Real.arcsin (2 / M0)) := by
  have hw := checkU30TranscendentalWitnesses_ok
  unfold checkU30TranscendentalWitnesses at hw
  simp only [Bool.and_eq_true] at hw
  have ha := hw.2
  cases hdiv : FixedIv.div (FixedIv.ofInt 2) m30Iv with
  | none => simp [hdiv] at ha
  | some twoM =>
    simp only [hdiv, beq_iff_eq] at ha
    have h2 : (FixedIv.ofInt 2).Contains (2 : ℝ) := by
      simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2
    have hdivC := (FixedIv.div_contains hdiv h2 m30Iv_contains).1
    exact certAsinIv_contains ha hdivC

/-- Certified pure-kernel span angle thresholds at `U_30`:
- `13 * (2 α_0) + 2 arcsin(1 / M0) < 2 π` (`min r (B - r) ≤ B - 14`),
- `11 * (2 α_0) + 2 arcsin(2 / M0) < 2 π` (`min h (B - h) ≤ B - 12`),
- `2 arcsin(2 / M0) < π / 2`, `4 α_0 < π / 2`, `2 arcsin(1 / M0) < π / 2`. -/
def checkSpanAngleCapsU30 : Bool :=
  let twoA := FixedIv.scaleInt 2 alpha30Iv
  let fourA := FixedIv.scaleInt 4 alpha30Iv
  let dBridge := FixedIv.scaleInt 2 asin2MIv
  (FixedIv.add (FixedIv.scaleInt 13 twoA) beta30Iv).hi < FixedIv.twoPi.lo &&
  (FixedIv.add (FixedIv.scaleInt 11 twoA) dBridge).hi < FixedIv.twoPi.lo &&
  dBridge.hi < FixedIv.halfPi.lo &&
  fourA.hi < FixedIv.halfPi.lo &&
  beta30Iv.hi < FixedIv.halfPi.lo &&
  0 < alpha30Iv.lo - 1

theorem checkSpanAngleCapsU30_ok : checkSpanAngleCapsU30 = true := by
  decide +kernel

theorem span_angle_caps_u30 :
    13 * (2 * Real.arcsin upperRadius) + 2 * Real.arcsin (1 / M0) < 2 * Real.pi ∧
    11 * (2 * Real.arcsin upperRadius) + 2 * Real.arcsin (2 / M0) < 2 * Real.pi ∧
    2 * Real.arcsin (2 / M0) < Real.pi / 2 ∧
    4 * Real.arcsin upperRadius < Real.pi / 2 ∧
    2 * Real.arcsin (1 / M0) < Real.pi / 2 := by
  have hchk := checkSpanAngleCapsU30_ok
  unfold checkSpanAngleCapsU30 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
  have h2a : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have h4a : (FixedIv.scaleInt 4 alpha30Iv).Contains (4 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 alpha30Iv_contains
  have hdb : (FixedIv.scaleInt 2 asin2MIv).Contains (2 * Real.arcsin (2 / M0)) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 asin2MIv_contains
  have h13 : (FixedIv.add (FixedIv.scaleInt 13 (FixedIv.scaleInt 2 alpha30Iv)) beta30Iv).Contains
      (13 * (2 * Real.arcsin upperRadius) + 2 * Real.arcsin (1 / M0)) := by
    refine FixedIv.add_contains ?_ beta30Iv_contains
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 13 h2a
  have h11 : (FixedIv.add (FixedIv.scaleInt 11 (FixedIv.scaleInt 2 alpha30Iv))
      (FixedIv.scaleInt 2 asin2MIv)).Contains
      (11 * (2 * Real.arcsin upperRadius) + 2 * Real.arcsin (2 / M0)) := by
    refine FixedIv.add_contains ?_ hdb
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 11 h2a
  have hlt {iv1 iv2 : FixedIv} {x y : ℝ} (hx : iv1.Contains x) (hy : iv2.Contains y)
      (h : iv1.hi < iv2.lo) : x < y :=
    lt_of_le_of_lt hx.2 ((div_lt_div_of_pos_right (by exact_mod_cast h) S_pos_real).trans_le hy.1)
  exact ⟨hlt h13 FixedIv.twoPi_contains h1,
    hlt h11 FixedIv.twoPi_contains h2,
    hlt hdb FixedIv.halfPi_contains h3,
    hlt h4a FixedIv.halfPi_contains h4,
    hlt beta30Iv_contains FixedIv.halfPi_contains h5⟩

/-- Outward `FixedIv` enclosure of `radialRho upperRadius t` at a point `tIv`,
using pure-kernel `fastSqrt`. -/
def evalFastRhoIv (tIv : FixedIv) : Option FixedIv :=
  let c := FixedIv.cos tIv
  let s := FixedIv.sin tIv
  let qs := FixedIv.mul q30Iv s
  let rad := FixedIv.sub FixedIv.one (FixedIv.sq qs)
  if rad.lo < 0 then none
  else
    match fastSqrt rad with
    | none => none
    | some rt => some (FixedIv.sub (FixedIv.mul q30Iv c) rt)

theorem evalFastRhoIv_contains {tIv rIv : FixedIv} {t : ℝ}
    (h : evalFastRhoIv tIv = some rIv) (ht : tIv.Contains t) :
    rIv.Contains (radialRho upperRadius t) := by
  unfold evalFastRhoIv at h
  dsimp only at h
  set rad := FixedIv.sub FixedIv.one (FixedIv.sq (FixedIv.mul q30Iv (FixedIv.sin tIv)))
  by_cases hneg : rad.lo < 0
  · rw [ite_eq_left hneg] at h; cases h
  rw [ite_eq_right hneg] at h
  cases hsq : fastSqrt rad with
  | none => rw [hsq] at h; cases h
  | some rt =>
    rw [hsq] at h
    injection h with hEq
    subst hEq
    have hc := FixedIv.cos_contains ht
    have hs := FixedIv.sin_contains ht
    have hqs := FixedIv.mul_contains q30Iv_contains hs
    have hrad : rad.Contains (1 - (Q0 * Real.sin t) ^ 2) :=
      FixedIv.sub_contains FixedIv.one_contains (FixedIv.sq_contains hqs)
    have hrt := (fastSqrt_contains hsq hrad).1
    have hres := FixedIv.sub_contains (FixedIv.mul_contains q30Iv_contains hc) hrt
    rw [radialRho_eq_Q upperRadius_pos t]
    have hQ : (1 / upperRadius) ^ 2 * Real.sin t ^ 2 = (Q0 * Real.sin t) ^ 2 := by
      unfold Q0; ring
    have hQ1 : (1 / upperRadius) = Q0 := rfl
    rw [hQ, hQ1]
    exact hres

/-- Exact derivative of `threeEdgeH upperRadius d`. -/
noncomputable def threeEdgeHDeriv (d : ℝ) : ℝ :=
  (1 / 2) * radialRho upperRadius (d / 2) ^ 2 *
    (Real.cos d + Real.sin d * radialLogDeriv upperRadius (d / 2))

theorem ownerFnIv_contains {dIv fIv lpIv hIv hpIv : FixedIv} {d : ℝ}
    (hfn : ownerFnIv q30Iv dIv = some (fIv, lpIv, hIv, hpIv))
    (hd : dIv.Contains d) :
    fIv.Contains (radialRho upperRadius (d / 2)) ∧
    lpIv.Contains (radialLogDeriv upperRadius (d / 2)) ∧
    hIv.Contains (threeEdgeH upperRadius d) ∧
    hpIv.Contains (threeEdgeHDeriv d) := by
  unfold ownerFnIv at hfn
  dsimp only at hfn
  set half := FixedIv.divPosInt dIv 2
  set ch := FixedIv.cos half
  set sh := FixedIv.sin half
  set qsh := FixedIv.mul q30Iv sh
  set rad := FixedIv.sub FixedIv.one (FixedIv.sq qsh)
  by_cases hle : rad.lo ≤ 0
  · rw [ite_eq_left hle] at hfn; cases hfn
  rw [ite_eq_right hle] at hfn
  cases hsq : fastSqrt rad with
  | none => rw [hsq] at hfn; cases hfn
  | some den =>
    rw [hsq] at hfn
    dsimp only at hfn
    cases hdiv : FixedIv.div qsh den with
    | none => rw [hdiv] at hfn; cases hfn
    | some lp =>
      rw [hdiv] at hfn
      dsimp only at hfn
      injection hfn with hEq
      have h1 : fIv = FixedIv.sub (FixedIv.mul q30Iv ch) den := (congrArg Prod.fst hEq).symm
      have h2 : lpIv = lp := (congrArg (fun p => p.2.1) hEq).symm
      have h3 : hIv = FixedIv.divPosInt (FixedIv.mul (FixedIv.sq fIv) (FixedIv.sin dIv)) 2 := by
        rw [h1]; exact (congrArg (fun p => p.2.2.1) hEq).symm
      have h4 : hpIv = FixedIv.divPosInt (FixedIv.mul (FixedIv.sq fIv)
          (FixedIv.add (FixedIv.mul lpIv (FixedIv.sin dIv)) (FixedIv.cos dIv))) 2 := by
        rw [h1, h2]; exact (congrArg (fun p => p.2.2.2) hEq).symm
      have hhalf : half.Contains (d / 2) := by
        simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hd
      have hch := FixedIv.cos_contains hhalf
      have hsh := FixedIv.sin_contains hhalf
      have hqsh := FixedIv.mul_contains q30Iv_contains hsh
      have hrad : rad.Contains (1 - (Q0 * Real.sin (d / 2)) ^ 2) :=
        FixedIv.sub_contains FixedIv.one_contains (FixedIv.sq_contains hqsh)
      have hden := (fastSqrt_contains hsq hrad).1
      have hlp := (FixedIv.div_contains hdiv hqsh hden).1
      have hf : fIv.Contains (radialRho upperRadius (d / 2)) := by
        rw [h1, radialRho_eq_Q upperRadius_pos (d / 2)]
        have hQ : (1 / upperRadius) ^ 2 * Real.sin (d / 2) ^ 2 = (Q0 * Real.sin (d / 2)) ^ 2 := by
          unfold Q0; ring
        have hQ1 : (1 / upperRadius) = Q0 := rfl
        rw [hQ, hQ1]
        exact FixedIv.sub_contains (FixedIv.mul_contains q30Iv_contains hch) hden
      have hlp' : lpIv.Contains (radialLogDeriv upperRadius (d / 2)) := by
        rw [h2]
        have hu : 0 < upperRadius := upperRadius_pos
        have hrad_pos : 0 < 1 - (Q0 * Real.sin (d / 2)) ^ 2 := by
          have : (0 : ℝ) < (rad.lo : ℝ) / (S : ℝ) :=
            div_pos (by exact_mod_cast (not_le.mp hle)) S_pos_real
          linarith [hrad.1]
        have heq : Q0 * Real.sin (d / 2) / Real.sqrt (1 - (Q0 * Real.sin (d / 2)) ^ 2) =
            radialLogDeriv upperRadius (d / 2) := by
          unfold radialLogDeriv Q0
          have hrad2 : 1 - (1 / upperRadius * Real.sin (d / 2)) ^ 2 =
              (upperRadius ^ 2 - Real.sin (d / 2) ^ 2) / upperRadius ^ 2 := by
            field_simp [hu.ne']
          rw [hrad2, Real.sqrt_div' _ (sq_nonneg upperRadius), Real.sqrt_sq hu.le]
          field_simp [hu.ne']
        rwa [heq] at hlp
      have hs2 := FixedIv.sin_contains hd
      have hc2 := FixedIv.cos_contains hd
      have hf2 := FixedIv.sq_contains hf
      have hh : hIv.Contains (threeEdgeH upperRadius d) := by
        rw [h3]
        have := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2 hs2)
        unfold threeEdgeH
        convert this using 1; norm_num; ring
      have hhp : hpIv.Contains (threeEdgeHDeriv d) := by
        rw [h4]
        have := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
          (FixedIv.mul_contains hf2 (FixedIv.add_contains (FixedIv.mul_contains hlp' hs2) hc2))
        unfold threeEdgeHDeriv
        convert this using 1; norm_num; ring
      exact ⟨hf, hlp', hh, hhp⟩

/-- Strict monotonicity of `threeEdgeHDeriv` on `(0, 2 * arcsin upperRadius)`. -/
theorem threeEdgeHDeriv_strictMonoOn :
    StrictMonoOn threeEdgeHDeriv (Set.Ioo 0 (2 * Real.arcsin upperRadius)) := by
  have hu : 0 < upperRadius := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := upperRadius_lt_quarter.le.trans (by norm_num)
  have hsin_lt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 2 * Real.arcsin upperRadius) :
      Real.sin (d / 2) ^ 2 < upperRadius ^ 2 := by
    have hlt : Real.sin (d / 2) < upperRadius := by
      have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ d / 2)
        (Real.arcsin_le_pi_div_two upperRadius) (by linarith)
      rwa [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at hs
    have hnn : 0 ≤ Real.sin (d / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        ((by linarith : d / 2 ≤ Real.arcsin upperRadius).trans
          ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
    nlinarith
  have hg_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 2 * Real.arcsin upperRadius) :
      0 < Real.cos d + Real.sin d * radialLogDeriv upperRadius (d / 2) := by
    have h4a := span_angle_caps_u30.2.2.2.1
    have hd_pi2 : d < Real.pi / 2 := by linarith
    have hcos_pos : 0 < Real.cos d :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd_pi2⟩
    have hsin_pos : 0 < Real.sin d :=
      Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
    have hsin2_pos : 0 < Real.sin (d / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hrad_pos : 0 < upperRadius ^ 2 - Real.sin (d / 2) ^ 2 :=
      sub_pos.mpr (hsin_lt hd0 hd1)
    have hlp_pos : 0 < radialLogDeriv upperRadius (d / 2) :=
      div_pos hsin2_pos (Real.sqrt_pos.mpr hrad_pos)
    nlinarith
  have hg_deriv_pos {d : ℝ} (hd0 : 0 < d) (hd1 : d < 2 * Real.arcsin upperRadius) :
      ∃ d2 > 0, HasDerivAt
        (fun x => Real.cos x + Real.sin x * radialLogDeriv upperRadius (x / 2)) d2 d := by
    obtain ⟨b', hb'_pos, hdb⟩ :=
      hasDerivAt_radialLogDeriv_pos (t := d / 2) hu hu27 (by linarith) (by linarith)
    have hhalf : HasDerivAt (fun x => x / 2) (1 / 2) d := by
      simpa using (hasDerivAt_id d).div_const 2
    have hbc := hdb.comp d hhalf
    have hprod := (Real.hasDerivAt_sin d).mul hbc
    have htot := (Real.hasDerivAt_cos d).add hprod
    refine ⟨_, ?_, htot⟩
    have h4a := span_angle_caps_u30.2.2.2.1
    have hsin_pos : 0 < Real.sin d :=
      Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
    have hsin2_pos : 0 < Real.sin (d / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hrad_pos : 0 < upperRadius ^ 2 - Real.sin (d / 2) ^ 2 := sub_pos.mpr (hsin_lt hd0 hd1)
    have hsqrt_le : Real.sqrt (upperRadius ^ 2 - Real.sin (d / 2) ^ 2) ≤ upperRadius := by
      have h1 : upperRadius ^ 2 - Real.sin (d / 2) ^ 2 ≤ upperRadius ^ 2 := by
        nlinarith [sq_nonneg (Real.sin (d / 2))]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hu.le)
    have hlp_ge : Real.sin (d / 2) / upperRadius ≤ radialLogDeriv upperRadius (d / 2) :=
      div_le_div_of_nonneg_left hsin2_pos.le (Real.sqrt_pos.mpr hrad_pos) hsqrt_le
    have hcos_d_ge : 7 / 8 ≤ Real.cos d := by
      have hcos_eq : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
        have h := Real.cos_two_mul' (d / 2)
        have h2 : 2 * (d / 2) = d := by ring
        rw [h2] at h
        linarith [Real.sin_sq_add_cos_sq (d / 2)]
      have hsq : Real.sin (d / 2) ^ 2 < (1 / 4 : ℝ) ^ 2 :=
        (hsin_lt hd0 hd1).trans (by nlinarith [upperRadius_pos, upperRadius_lt_quarter])
      linarith
    have hsin_d_le : Real.sin d ≤ 2 * Real.sin (d / 2) := by
      have h := Real.sin_two_mul (d / 2)
      have h2 : 2 * (d / 2) = d := by ring
      rw [h2] at h
      have hc1 : Real.cos (d / 2) ≤ 1 := Real.cos_le_one _
      nlinarith
    have h4sin : 4 * Real.sin (d / 2) < Real.sin (d / 2) / upperRadius := by
      rw [lt_div_iff₀ hu]; nlinarith [upperRadius_lt_quarter]
    change 0 < -Real.sin d + (Real.cos d * radialLogDeriv upperRadius (d / 2) +
      Real.sin d * (b' * (1 / 2)))
    nlinarith
  have hg_mono : StrictMonoOn
      (fun x => Real.cos x + Real.sin x * radialLogDeriv upperRadius (x / 2))
      (Set.Ioo 0 (2 * Real.arcsin upperRadius)) := by
    have hcont_g : ContinuousOn
        (fun x => Real.cos x + Real.sin x * radialLogDeriv upperRadius (x / 2))
        (Set.Ioo 0 (2 * Real.arcsin upperRadius)) := by
      intro d hd
      obtain ⟨_, _, hdg⟩ := hg_deriv_pos hd.1 hd.2
      exact hdg.continuousAt.continuousWithinAt
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont_g
    intro d hd
    rw [interior_Ioo] at hd
    obtain ⟨d2, hd2_pos, hdg⟩ := hg_deriv_pos hd.1 hd.2
    rwa [hdg.deriv]
  intro x hx y hy hxy
  unfold threeEdgeHDeriv
  have hrx : 0 < radialRho upperRadius (x / 2) :=
    radialRho_pos hu hu27 (by linarith [hx.1]) (by linarith [hx.2])
  have hry : 0 < radialRho upperRadius (y / 2) :=
    radialRho_pos hu hu27 (by linarith [hy.1]) (by linarith [hy.2])
  have hr_lt : radialRho upperRadius (x / 2) < radialRho upperRadius (y / 2) :=
    strictMonoOn_radialRho hu hu27 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hgx := hg_pos hx.1 hx.2
  have hgy := hg_pos hy.1 hy.2
  have hg_lt : Real.cos x + Real.sin x * radialLogDeriv upperRadius (x / 2) <
      Real.cos y + Real.sin y * radialLogDeriv upperRadius (y / 2) := hg_mono hx hy hxy
  have hsq_lt : radialRho upperRadius (x / 2) ^ 2 < radialRho upperRadius (y / 2) ^ 2 := by
    nlinarith
  nlinarith [sq_pos_of_pos hrx]

/-- **Exact 1-point tangent minorant for `threeEdgeH upperRadius`** via MVT +
`threeEdgeHDeriv_strictMonoOn`: for ANY `d0 ∈ (0, 2 α_0)` and ANY `d ∈ [0, 2 α_0]`,
`threeEdgeH upperRadius d ≥ (threeEdgeH upperRadius d0 - threeEdgeHDeriv d0 * d0) + threeEdgeHDeriv d0 * d`. -/
theorem threeEdgeH_ge_tangent {d0 d : ℝ}
    (hd0_pos : 0 < d0) (hd0_lt : d0 < 2 * Real.arcsin upperRadius)
    (hd_nn : 0 ≤ d) (hd_le : d ≤ 2 * Real.arcsin upperRadius) :
    (threeEdgeH upperRadius d0 - threeEdgeHDeriv d0 * d0) + threeEdgeHDeriv d0 * d ≤
      threeEdgeH upperRadius d := by
  have hu := upperRadius_pos
  have hcont : ContinuousOn (threeEdgeH upperRadius) (Set.Icc 0 (2 * Real.arcsin upperRadius)) := by
    have hrho_c : Continuous (fun x => radialRho upperRadius (x / 2)) :=
      (Energy.SupportCapacity.continuous_radialT upperRadius).comp
        ((continuous_id.div_const 2).div_const Real.pi)
    exact ((((hrho_c.pow 2).const_mul (1 / 2)).mul Real.continuous_sin)).continuousOn
  have hderiv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 2 * Real.arcsin upperRadius) :
      HasDerivAt (threeEdgeH upperRadius) (threeEdgeHDeriv x) x := by
    have hlt : Real.sin (x / 2) < upperRadius := by
      have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ x / 2)
        (Real.arcsin_le_pi_div_two upperRadius) (by linarith)
      rwa [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at hs
    have hnn : 0 ≤ Real.sin (x / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        ((by linarith : x / 2 ≤ Real.arcsin upperRadius).trans
          ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])))
    exact hasDerivAt_threeEdgeH hu.ne' (by nlinarith)
  by_cases heq : d = d0
  · subst heq; linarith
  · rcases lt_or_gt_of_ne heq with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (threeEdgeH upperRadius) threeEdgeHDeriv
        hlt (hcont.mono (fun x hx => ⟨by linarith [hd_nn, hx.1], by linarith [hd0_lt, hx.2]⟩))
        (fun x hx => hderiv (by linarith [hd_nn, hx.1]) (by linarith [hd0_lt, hx.2]))
      have hle : threeEdgeHDeriv c < threeEdgeHDeriv d0 :=
        threeEdgeHDeriv_strictMonoOn ⟨by linarith [hd_nn, hc.1], by linarith [hd0_lt, hc.2]⟩
          ⟨hd0_pos, hd0_lt⟩ hc.2
      have hpos : 0 < d0 - d := sub_pos.mpr hlt
      have heq' : threeEdgeH upperRadius d0 - threeEdgeH upperRadius d =
          threeEdgeHDeriv c * (d0 - d) := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      nlinarith
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (threeEdgeH upperRadius) threeEdgeHDeriv
        hgt (hcont.mono (fun x hx => ⟨by linarith [hd0_pos, hx.1], by linarith [hd_le, hx.2]⟩))
        (fun x hx => hderiv (by linarith [hd0_pos, hx.1]) (by linarith [hd_le, hx.2]))
      have hle : threeEdgeHDeriv d0 < threeEdgeHDeriv c :=
        threeEdgeHDeriv_strictMonoOn ⟨hd0_pos, hd0_lt⟩
          ⟨by linarith [hd0_pos, hc.1], by linarith [hd_le, hc.2]⟩ hc.1
      have hpos : 0 < d - d0 := sub_pos.mpr hgt
      have heq' : threeEdgeH upperRadius d - threeEdgeH upperRadius d0 =
          threeEdgeHDeriv c * (d - d0) := by
        rw [hslope, div_mul_cancel₀ _ hpos.ne']
      nlinarith

/-- Tangent constant `C(d0) = threeEdgeH upperRadius d0 - threeEdgeHDeriv d0 * d0` is `≤ 0`. -/
theorem threeEdgeH_tangent_const_nonpos {d0 : ℝ}
    (hd0_pos : 0 < d0) (hd0_lt : d0 < 2 * Real.arcsin upperRadius) :
    threeEdgeH upperRadius d0 - threeEdgeHDeriv d0 * d0 ≤ 0 := by
  have h := threeEdgeH_ge_tangent hd0_pos hd0_lt le_rfl (by linarith)
  have h0 : threeEdgeH upperRadius 0 = 0 := by unfold threeEdgeH; simp
  linarith

/-- Clamped lower evaluation point in `[0, α_0)` for `evalFastRhoIv` on `Box1`. -/
def clampAlphaLo (raw : Int) : Int :=
  max 0 (min raw (alpha30Iv.lo - 1))

/-- 1D monotonicity leaf check certifying
`slope * d - (1/2) pLo(d) sin d + lensUpper(4 pLo(d) sin²(d/2)) ≤ gTarget`
on `b.x ∩ [0, dMax]`. -/
def checkBridgeGLeaf (isH2 : Bool) (slopeIv : FixedIv) (gTarget : Int) (b : Box1) : Bool :=
  let dMaxHi := if isH2 then 4 * alpha30Iv.hi else 2 * asin2MIv.hi
  if b.x.hi < b.x.lo then true
  else if b.x.hi < 0 || dMaxHi < b.x.lo then true
  else
    let aLo := max 0 b.x.lo
    let bHi := min b.x.hi dMaxHi
    let pLoOpt : Option FixedIv :=
      if isH2 then
        let tLo := clampAlphaLo (aLo / 2 - alpha30Iv.hi)
        match evalFastRhoIv (FixedIv.point tLo) with
        | none => none
        | some rhoIv => if rhoIv.lo < 0 then none else some (FixedIv.sq rhoIv)
      else
        some (FixedIv.sq m30Iv)
    match pLoOpt with
    | none => false
    | some pLoIv =>
      if pLoIv.lo < 0 then false
      else
        let sHalf := FixedIv.sin (FixedIv.point (aLo / 2))
        let xMinIv := FixedIv.scaleInt 4 (FixedIv.mul pLoIv (FixedIv.sq sHalf))
        let lensOpt : Option FixedIv :=
          if 8 * S ≤ xMinIv.lo then
            let diff := FixedIv.sub xMinIv (FixedIv.ofInt 8)
            let rad := FixedIv.clampNonneg
              (FixedIv.sub (FixedIv.ofInt 16) (FixedIv.divPosInt (FixedIv.sq diff) 4))
            match fastSqrt rad with
            | none => none
            | some rt => some (FixedIv.divPosInt rt 2)
          else
            some (FixedIv.ofInt 2)
        match lensOpt with
        | none => false
        | some lensIv =>
          let lin := FixedIv.mul slopeIv (FixedIv.point bHi)
          let area := FixedIv.divPosInt (FixedIv.mul pLoIv (FixedIv.sin (FixedIv.point aLo))) 2
          (FixedIv.add (FixedIv.sub lin area) lensIv).hi ≤ gTarget

/-- Certified 1-edge `OO`-chord row `(L_out, F_out, d0Num)` (`d0 = d0Num / 10^5`),
verified in 1 single evaluation using exact convexity of `threeEdgeH` and
`slope * d - (1/2) M0^2 sin d`. -/
def checkOOChordRow1D (lOut fOut : Nat) (d0Num : Int) : Bool :=
  let d0Iv := FixedIv.ofFrac d0Num 100000
  if d0Iv.lo ≤ 0 || 2 * alpha30Iv.lo ≤ d0Iv.hi then false
  else
    match ownerFnIv q30Iv d0Iv with
    | none => false
    | some (_, _, hIv, hpIv) =>
      if hpIv.lo ≤ 0 then false
      else
        let cIv := FixedIv.sub hIv (FixedIv.mul hpIv d0Iv)
        let gEndIv := FixedIv.sub (FixedIv.mul hpIv beta30Iv)
          (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin beta30Iv)) 2)
        let gMaxIv := FixedIv.point (max 0 gEndIv.hi)
        let lhs := FixedIv.sub
          (FixedIv.add (FixedIv.scaleInt (lOut : Int) cIv) (FixedIv.mul FixedIv.twoPi hpIv))
          gMaxIv
        let rhs := FixedIv.scaleInt (fOut : Int) a0Iv
        rhs.hi < lhs.lo

/-- Certified 2-edge bridge row `(L_out, F_out, d0Num, gNum)` (`d0 = d0Num / 10^5`,
`gTarget = gNum / 10^5`). -/
def checkBridgeRow1D (isH2 : Bool) (lOut fOut : Nat) (d0Num gNum : Int) : Bool :=
  let d0Iv := FixedIv.ofFrac d0Num 100000
  let gIv := FixedIv.ofFrac gNum 100000
  if d0Iv.lo ≤ 0 || 2 * alpha30Iv.lo ≤ d0Iv.hi then false
  else
    match ownerFnIv q30Iv d0Iv with
    | none => false
    | some (_, _, hIv, hpIv) =>
      if hpIv.lo ≤ 0 then false
      else
        let cIv := FixedIv.sub hIv (FixedIv.mul hpIv d0Iv)
        let rootG : Box1 :=
          if isH2 then ⟨⟨0, 4 * alpha30Iv.hi⟩⟩ else ⟨⟨0, 2 * asin2MIv.hi⟩⟩
        let gOk := autoCheck1 (checkBridgeGLeaf isH2 hpIv gIv.lo) 10 rootG
        let lhs := FixedIv.sub
          (FixedIv.add (FixedIv.scaleInt (lOut : Int) cIv) (FixedIv.mul FixedIv.twoPi hpIv))
          gIv
        let rhs := FixedIv.scaleInt (fOut : Int) a0Iv
        gOk && rhs.hi < lhs.lo

/-- `3` certified 1-edge `OO`-chord rows (`B = 17, 18, 19`, `r ≥ 3, s ≥ 1`). -/
def ooChordRowsU30 : List (Nat × Nat × Int) :=
  [(14, 37, 40793), (15, 36, 38175), (16, 35, 35628)]

/-- `5` certified `h = 2, s ≥ 2` 2-edge bridge rows (`B = 15..19`). -/
def bridgeH2RowsU30 : List (Nat × Nat × Int × Int) :=
  [(13, 37, 42010, 1440173),
   (14, 36, 39162, 791572),
   (15, 35, 36880, 590634),
   (16, 34, 34614, 500946),
   (17, 33, 32732, 478693)]

/-- `5` certified `h ≥ 3` 2-edge bridge rows (`B = 15, h ≥ 3, s ≥ 1`,
`B ∈ {16..19}, h ≥ 4, s ≥ 1`, and `B ∈ {16..19}, h ≥ 3, s ≥ 2`). -/
def bridgeH3RowsU30 : List (Nat × Nat × Int × Int) :=
  [(12, 38, 42621, 2201818),
   (13, 35, 39569, 1203194),
   (14, 34, 36880, 868682),
   (15, 33, 34614, 734185),
   (16, 32, 32732, 686328)]

theorem checkOOChordRowsU30_ok :
    ooChordRowsU30.all (fun (l, f, d0) => checkOOChordRow1D l f d0) = true := by
  decide +kernel

theorem checkBridgeH2RowsU30_ok :
    bridgeH2RowsU30.all (fun (l, f, d0, g) => checkBridgeRow1D true l f d0 g) = true := by
  decide +kernel

theorem checkBridgeH3RowsU30_ok :
    bridgeH3RowsU30.all (fun (l, f, d0, g) => checkBridgeRow1D false l f d0 g) = true := by
  decide +kernel

/-! ### Soundness of 1D Chord & Bridge Area-Budget Certificates -/

/-- Exact real lower bound on `radialRho upperRadius` product for a 2-edge bridge (`isH2`). -/
noncomputable def bridgePLo (isH2 : Bool) (d : ℝ) : ℝ :=
  if isH2 then radialRho upperRadius (max 0 (d / 2 - Real.arcsin upperRadius)) ^ 2
  else M0 ^ 2

/-- Upper bound on `(1/2) * √(x * (4 - x / 4))` over `x ∈ [xMin, 16]` (`x ≥ 0`). -/
theorem half_sqrt_lens_le_of_lower {x xMin : ℝ} (hxMin : xMin ≤ x) :
    (1 / 2 : ℝ) * Real.sqrt (x * (4 - x / 4)) ≤
      if 8 ≤ xMin then (1 / 2) * Real.sqrt (max 0 (16 - (xMin - 8) ^ 2 / 4)) else 2 := by
  have hid : x * (4 - x / 4) = 16 - (x - 8) ^ 2 / 4 := by ring
  rw [hid]
  by_cases h8 : 8 ≤ xMin
  · rw [ite_eq_left h8]
    have hsq : (xMin - 8) ^ 2 ≤ (x - 8) ^ 2 := by nlinarith
    have hle : 16 - (x - 8) ^ 2 / 4 ≤ max 0 (16 - (xMin - 8) ^ 2 / 4) :=
      (by linarith : 16 - (x - 8) ^ 2 / 4 ≤ 16 - (xMin - 8) ^ 2 / 4).trans (le_max_right _ _)
    have hrt := Real.sqrt_le_sqrt hle
    linarith
  · rw [ite_eq_right h8]
    have hle : 16 - (x - 8) ^ 2 / 4 ≤ 16 := by nlinarith [sq_nonneg (x - 8)]
    have hrt : Real.sqrt (16 - (x - 8) ^ 2 / 4) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hle
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

theorem checkBridgeGLeaf_sound {isH2 : Bool} {slopeIv : FixedIv} {slope : ℝ}
    {gTarget : Int} {b : Box1}
    (hsl : slopeIv.Contains slope) (hsl_pos : 0 ≤ slope)
    (hleaf : checkBridgeGLeaf isH2 slopeIv gTarget b = true)
    {d sA sB x : ℝ}
    (hd0 : 0 ≤ d)
    (hdMax : d ≤ if isH2 then 4 * Real.arcsin upperRadius else 2 * Real.arcsin (2 / M0))
    (hb : b.Contains d)
    (hp : bridgePLo isH2 d ≤ sA * sB)
    (hxMin : 4 * bridgePLo isH2 d * Real.sin (d / 2) ^ 2 ≤ x) :
    slope * d - (1 / 2) * (sA * sB) * Real.sin d + (1 / 2) * Real.sqrt (x * (4 - x / 4)) ≤
      (gTarget : ℝ) / (S : ℝ) := by
  have hu := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := upperRadius_lt_quarter.le.trans (by norm_num)
  have hcaps := span_angle_caps_u30
  have hd_pi2 : d ≤ Real.pi / 2 := by
    cases isH2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hdMax <;> linarith
  have hdMax_iv_hi : d ≤ ((if isH2 then 4 * alpha30Iv.hi else 2 * asin2MIv.hi : Int) : ℝ) / (S : ℝ) := by
    cases isH2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hdMax ⊢
      have h2 := asin2MIv_contains.2
      push_cast; rw [mul_div_assoc]; linarith
    · simp only [↓reduceIte] at hdMax ⊢
      have h4 := alpha30Iv_contains.2
      push_cast; rw [mul_div_assoc]; linarith
  have hox : b.x.lo ≤ b.x.hi := by
    have h1 := (FixedIv.contains_iff_mul b.x d).mp hb
    exact_mod_cast (by linarith : (b.x.lo : ℝ) ≤ b.x.hi)
  have hxhi_nn : 0 ≤ b.x.hi := by
    have : (0 : ℝ) ≤ (b.x.hi : ℝ) / (S : ℝ) := hd0.trans hb.2
    exact_mod_cast (by nlinarith [S_pos_real, div_mul_cancel₀ (b.x.hi : ℝ) S_ne_zero_real] : (0 : ℝ) ≤ b.x.hi)
  set dMaxHi : Int := if isH2 then 4 * alpha30Iv.hi else 2 * asin2MIv.hi
  have hxlo_le : b.x.lo ≤ dMaxHi := by
    have h1 : (b.x.lo : ℝ) / (S : ℝ) ≤ (dMaxHi : ℝ) / (S : ℝ) := hb.1.trans hdMax_iv_hi
    have h2 : (b.x.lo : ℝ) ≤ (dMaxHi : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 S_pos_real.le
      rwa [div_mul_cancel₀ _ S_ne_zero_real, div_mul_cancel₀ _ S_ne_zero_real] at hm
    exact_mod_cast h2
  unfold checkBridgeGLeaf at hleaf
  dsimp only at hleaf
  rw [ite_eq_right (not_lt.mpr hox)] at hleaf
  have hnot_out : (b.x.hi < 0 || dMaxHi < b.x.lo) = false := by
    simp [not_lt.mpr hxhi_nn, not_lt.mpr hxlo_le]
  change (if (b.x.hi < 0 || dMaxHi < b.x.lo) = true then true else _) = true at hleaf
  rw [hnot_out] at hleaf
  simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
  set aLo : Int := max 0 b.x.lo
  set bHi : Int := min b.x.hi dMaxHi
  have haLo_nn : (0 : ℝ) ≤ (aLo : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast (le_max_left 0 b.x.lo)) S_pos_real.le
  have haLo_le_d : (aLo : ℝ) / (S : ℝ) ≤ d := by
    rcases max_cases (0 : Int) b.x.lo with ⟨heq, _⟩ | ⟨heq, _⟩
    · simp [aLo, heq, hd0]
    · simp only [aLo, heq]; exact hb.1
  have hd_le_bHi : d ≤ (bHi : ℝ) / (S : ℝ) := by
    rcases min_cases b.x.hi dMaxHi with ⟨heq, _⟩ | ⟨heq, _⟩
    · simp only [bHi, heq]; exact hb.2
    · simp only [bHi, heq]; exact hdMax_iv_hi
  have haLo2_le : ((aLo / 2 : Int) : ℝ) / (S : ℝ) ≤ d / 2 := by
    have hdiv : (2 : Int) * (aLo / 2) ≤ aLo := by omega
    have hdivR : (2 : ℝ) * ((aLo / 2 : Int) : ℝ) ≤ (aLo : ℝ) := by exact_mod_cast hdiv
    have h1 : ((aLo / 2 : Int) : ℝ) / (S : ℝ) ≤ ((aLo : ℝ) / (S : ℝ)) / 2 := by
      rw [div_div, div_le_div_iff₀ S_pos_real (mul_pos S_pos_real (by norm_num))]
      nlinarith [S_pos_real]
    linarith
  have haLo2_nn : (0 : ℝ) ≤ ((aLo / 2 : Int) : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast Int.ediv_nonneg (le_max_left 0 b.x.lo) (by decide)) S_pos_real.le
  -- Extract `pLoIv` and its lower bound `pLoIv.lo / S ≤ bridgePLo isH2 d`
  have hpLo_step : ∃ pLoIv : FixedIv,
      (if isH2 then
        let tLo := clampAlphaLo (aLo / 2 - alpha30Iv.hi)
        match evalFastRhoIv (FixedIv.point tLo) with
        | none => none
        | some rhoIv => if rhoIv.lo < 0 then none else some (FixedIv.sq rhoIv)
      else some (FixedIv.sq m30Iv)) = some pLoIv ∧
      0 ≤ pLoIv.lo ∧
      (pLoIv.lo : ℝ) / (S : ℝ) ≤ bridgePLo isH2 d ∧
      ∃ pReal : ℝ, pLoIv.Contains pReal ∧ 0 ≤ pReal ∧ pReal ≤ bridgePLo isH2 d := by
    cases isH2
    · refine ⟨FixedIv.sq m30Iv, rfl, ?_, ?_, M0 ^ 2, FixedIv.sq_contains m30Iv_contains,
        sq_nonneg M0, le_rfl⟩
      · have : (FixedIv.sq m30Iv).lo ≥ 0 := by decide
        exact this
      · exact (FixedIv.sq_contains m30Iv_contains).1
    · dsimp only [↓reduceIte] at hleaf ⊢
      set tLo := clampAlphaLo (aLo / 2 - alpha30Iv.hi)
      cases hev : evalFastRhoIv (FixedIv.point tLo) with
      | none => rw [hev] at hleaf; cases hleaf
      | some rhoIv =>
        rw [hev] at hleaf
        dsimp only at hleaf
        by_cases hneg : rhoIv.lo < 0
        · rw [ite_eq_left hneg] at hleaf; cases hleaf
        rw [ite_eq_right hneg] at hleaf
        simp only [↓reduceIte] at hleaf
        by_cases hneg2 : (FixedIv.sq rhoIv).lo < 0
        · rw [ite_eq_left hneg2] at hleaf; cases hleaf
        have hrhoC := evalFastRhoIv_contains hev (FixedIv.point_contains tLo)
        have hsqC := FixedIv.sq_contains hrhoC
        have htLo_nn : (0 : ℝ) ≤ (tLo : ℝ) / (S : ℝ) :=
          div_nonneg (by exact_mod_cast le_max_left 0 _) S_pos_real.le
        have htLo_le_alpha : (tLo : ℝ) / (S : ℝ) ≤ Real.arcsin upperRadius := by
          have h1 : tLo ≤ alpha30Iv.lo - 1 := by
            have hchk := checkSpanAngleCapsU30_ok
            unfold checkSpanAngleCapsU30 at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            have hpos := hchk.2
            unfold tLo clampAlphaLo
            exact max_le (by omega) (min_le_right _ _)
          have h2 : (tLo : ℝ) / (S : ℝ) ≤ (alpha30Iv.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : tLo ≤ alpha30Iv.lo)) S_pos_real.le
          exact h2.trans alpha30Iv_contains.1
        have htLo_le_arg : (tLo : ℝ) / (S : ℝ) ≤ max 0 (d / 2 - Real.arcsin upperRadius) := by
          unfold tLo clampAlphaLo
          rcases max_cases (0 : Int) (min (aLo / 2 - alpha30Iv.hi) (alpha30Iv.lo - 1)) with
            ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [heq]; simp
          · rw [heq]
            have hle1 : min (aLo / 2 - alpha30Iv.hi) (alpha30Iv.lo - 1) ≤ aLo / 2 - alpha30Iv.hi :=
              min_le_left _ _
            have hle2 : ((min (aLo / 2 - alpha30Iv.hi) (alpha30Iv.lo - 1) : Int) : ℝ) / (S : ℝ) ≤
                ((aLo / 2 : Int) : ℝ) / (S : ℝ) - (alpha30Iv.hi : ℝ) / (S : ℝ) := by
              rw [← sub_div]
              exact div_le_div_of_nonneg_right (by exact_mod_cast hle1) S_pos_real.le
            have hle3 : ((aLo / 2 : Int) : ℝ) / (S : ℝ) - (alpha30Iv.hi : ℝ) / (S : ℝ) ≤
                d / 2 - Real.arcsin upperRadius := by
              linarith [haLo2_le, alpha30Iv_contains.2]
            exact (hle2.trans hle3).trans (le_max_right _ _)
        have harg_le_alpha : max 0 (d / 2 - Real.arcsin upperRadius) ≤ Real.arcsin upperRadius := by
          simp only [↓reduceIte] at hdMax
          exact max_le (Real.arcsin_nonneg.mpr hu.le) (by linarith)
        have hrho_mono : radialRho upperRadius ((tLo : ℝ) / (S : ℝ)) ≤
            radialRho upperRadius (max 0 (d / 2 - Real.arcsin upperRadius)) :=
          (strictMonoOn_radialRho hu hu27).monotoneOn
            ⟨htLo_nn, htLo_le_alpha⟩ ⟨le_max_left _ _, harg_le_alpha⟩ htLo_le_arg
        have hrho_pos := radialRho_pos hu hu27 htLo_nn htLo_le_alpha
        have hsq_le : radialRho upperRadius ((tLo : ℝ) / (S : ℝ)) ^ 2 ≤ bridgePLo true d := by
          unfold bridgePLo; simp only [↓reduceIte]; nlinarith
        refine ⟨FixedIv.sq rhoIv, by simp [ite_eq_right hneg], not_lt.mp hneg2,
          hsqC.1.trans hsq_le, radialRho upperRadius ((tLo : ℝ) / (S : ℝ)) ^ 2, hsqC,
          sq_nonneg _, hsq_le⟩
  obtain ⟨pLoIv, hpOpt, hpLo_nn, _, pReal, hpRealC, hpReal_nn, hpReal_le⟩ := hpLo_step
  rw [hpOpt] at hleaf
  dsimp only at hleaf
  rw [ite_eq_right (not_lt.mpr hpLo_nn)] at hleaf
  set sHalf := FixedIv.sin (FixedIv.point (aLo / 2))
  set xMinIv := FixedIv.scaleInt 4 (FixedIv.mul pLoIv (FixedIv.sq sHalf))
  have hsHalfC := FixedIv.sin_contains (FixedIv.point_contains (aLo / 2))
  have hxMinReal_C : xMinIv.Contains (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2) := by
    have h1 := FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hpRealC (FixedIv.sq_contains hsHalfC))
    simpa only [Int.cast_ofNat, mul_assoc] using h1
  have hsin_half_le : Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ≤ Real.sin (d / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) haLo2_le
  have hsin_half_nn : 0 ≤ Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi haLo2_nn (by linarith [Real.pi_pos])
  have hxMin_le_x : 4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 ≤ x := by
    have h1 : 4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 ≤
        4 * bridgePLo isH2 d * Real.sin (d / 2) ^ 2 := by
      have hsq : Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 ≤ Real.sin (d / 2) ^ 2 := by nlinarith
      have hbp_nn : 0 ≤ bridgePLo isH2 d := hpReal_nn.trans hpReal_le
      nlinarith
    exact h1.trans hxMin
  have hsin_le : Real.sin ((aLo : ℝ) / (S : ℝ)) ≤ Real.sin d :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hd_pi2 haLo_le_d
  have hsin_nn : 0 ≤ Real.sin ((aLo : ℝ) / (S : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi haLo_nn (by linarith [Real.pi_pos])
  -- Extract `lensIv` upper bound
  have hlens_step : ∃ lensIv : FixedIv,
      (if 8 * S ≤ xMinIv.lo then
        let diff := FixedIv.sub xMinIv (FixedIv.ofInt 8)
        let rad := FixedIv.clampNonneg
          (FixedIv.sub (FixedIv.ofInt 16) (FixedIv.divPosInt (FixedIv.sq diff) 4))
        match fastSqrt rad with
        | none => none
        | some rt => some (FixedIv.divPosInt rt 2)
      else some (FixedIv.ofInt 2)) = some lensIv ∧
      ∃ lensReal : ℝ, lensIv.Contains lensReal ∧
        (1 / 2 : ℝ) * Real.sqrt (x * (4 - x / 4)) ≤ lensReal := by
    by_cases h8 : 8 * S ≤ xMinIv.lo
    · rw [ite_eq_left h8] at hleaf ⊢
      dsimp only at hleaf ⊢
      set diff := FixedIv.sub xMinIv (FixedIv.ofInt 8)
      set rad := FixedIv.clampNonneg
        (FixedIv.sub (FixedIv.ofInt 16) (FixedIv.divPosInt (FixedIv.sq diff) 4))
      cases hsq : fastSqrt rad with
      | none => rw [hsq] at hleaf; cases hleaf
      | some rt =>
        have h8R : (8 : ℝ) ≤ 4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 := by
          have h1 : (8 : ℝ) ≤ (xMinIv.lo : ℝ) / (S : ℝ) := by
            rw [le_div_iff₀ S_pos_real]
            have : ((8 * S : Int) : ℝ) ≤ (xMinIv.lo : ℝ) := by exact_mod_cast h8
            push_cast at this; linarith
          exact h1.trans hxMinReal_C.1
        have hdiffC : diff.Contains (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) := by
          simpa only [Int.cast_ofNat] using FixedIv.sub_contains hxMinReal_C (FixedIv.ofInt_contains 8)
        have hradC : rad.Contains (max 0 (16 - (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) ^ 2 / 4)) := by
          have hsub := FixedIv.sub_contains (FixedIv.ofInt_contains 16)
            (FixedIv.divPosInt_contains (by decide : (0 : Int) < 4) (FixedIv.sq_contains hdiffC))
          simp only [Int.cast_ofNat] at hsub
          by_cases hnn : 0 ≤ 16 - (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) ^ 2 / 4
          · rw [max_eq_right hnn]
            exact FixedIv.clampNonneg_contains hsub hnn
          · rw [max_eq_left (le_of_not_ge hnn)]
            unfold rad FixedIv.clampNonneg
            have hlo_le0 : (FixedIv.sub (FixedIv.ofInt 16)
                (FixedIv.divPosInt (FixedIv.sq diff) 4)).lo ≤ 0 := by
              have h1 : ((FixedIv.sub (FixedIv.ofInt 16)
                  (FixedIv.divPosInt (FixedIv.sq diff) 4)).lo : ℝ) / (S : ℝ) < 0 :=
                lt_of_le_of_lt hsub.1 (lt_of_not_ge hnn)
              have h2 : ((FixedIv.sub (FixedIv.ofInt 16)
                  (FixedIv.divPosInt (FixedIv.sq diff) 4)).lo : ℝ) < 0 := by
                nlinarith [S_pos_real, div_mul_cancel₀ ((FixedIv.sub (FixedIv.ofInt 16)
                  (FixedIv.divPosInt (FixedIv.sq diff) 4)).lo : ℝ) S_ne_zero_real]
              exact_mod_cast h2.le
            have hmax0 : max (0 : Int) (FixedIv.sub (FixedIv.ofInt 16)
                (FixedIv.divPosInt (FixedIv.sq diff) 4)).lo = 0 := max_eq_left hlo_le0
            constructor
            · change ((max (0 : Int) _ : Int) : ℝ) / (S : ℝ) ≤ 0
              rw [hmax0]; simp
            · exact div_nonneg (by exact_mod_cast le_max_left 0 _) S_pos_real.le
        have hrtC := (fastSqrt_contains hsq hradC).1
        have hhalfC := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hrtC
        have hbound := half_sqrt_lens_le_of_lower hxMin_le_x
        rw [ite_eq_left h8R] at hbound
        refine ⟨FixedIv.divPosInt rt 2, rfl,
          (1 / 2) * Real.sqrt (max 0 (16 - (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) ^ 2 / 4)),
          ?_, hbound⟩
        convert hhalfC using 1; norm_num; ring
    · rw [ite_eq_right h8] at hleaf ⊢
      have hbound := half_sqrt_lens_le_of_lower hxMin_le_x
      have hle2 : (1 / 2 : ℝ) * Real.sqrt (x * (4 - x / 4)) ≤ 2 := by
        by_cases h8' : 8 ≤ 4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2
        · rw [ite_eq_left h8'] at hbound
          have h1 : max 0 (16 - (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) ^ 2 / 4) ≤ 16 :=
            max_le (by norm_num) (by nlinarith [sq_nonneg (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8)])
          have hrt : Real.sqrt (max 0 (16 - (4 * pReal * Real.sin (((aLo / 2 : Int) : ℝ) / (S : ℝ)) ^ 2 - 8) ^ 2 / 4)) ≤ 4 := by
            calc _ ≤ Real.sqrt 16 := Real.sqrt_le_sqrt h1
              _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        · rwa [ite_eq_right h8'] at hbound
      exact ⟨FixedIv.ofInt 2, rfl, 2, by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2, hle2⟩
  obtain ⟨lensIv, hlOpt, lensReal, hlensC, hlensLe⟩ := hlens_step
  rw [hlOpt] at hleaf
  dsimp only at hleaf
  have hle_raw : (FixedIv.add (FixedIv.sub (FixedIv.mul slopeIv (FixedIv.point bHi))
      (FixedIv.divPosInt (FixedIv.mul pLoIv (FixedIv.sin (FixedIv.point aLo))) 2)) lensIv).hi ≤ gTarget :=
    of_decide_eq_true hleaf
  have hlinC := FixedIv.mul_contains hsl (FixedIv.point_contains bHi)
  have hareaC : (FixedIv.divPosInt (FixedIv.mul pLoIv (FixedIv.sin (FixedIv.point aLo))) 2).Contains
      ((1 / 2) * pReal * Real.sin ((aLo : ℝ) / (S : ℝ))) := by
    have := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpRealC (FixedIv.sin_contains (FixedIv.point_contains aLo)))
    convert this using 1; norm_num; ring
  have htotC := FixedIv.add_contains (FixedIv.sub_contains hlinC hareaC) hlensC
  have h1 : slope * d ≤ slope * ((bHi : ℝ) / (S : ℝ)) :=
    mul_le_mul_of_nonneg_left hd_le_bHi hsl_pos
  have h2 : (1 / 2) * pReal * Real.sin ((aLo : ℝ) / (S : ℝ)) ≤ (1 / 2) * (sA * sB) * Real.sin d := by
    have hps : pReal ≤ sA * sB := hpReal_le.trans hp
    nlinarith
  have hle_real : (((FixedIv.add (FixedIv.sub (FixedIv.mul slopeIv (FixedIv.point bHi))
      (FixedIv.divPosInt (FixedIv.mul pLoIv (FixedIv.sin (FixedIv.point aLo))) 2)) lensIv).hi : Int) : ℝ) ≤
      (gTarget : ℝ) := by exact_mod_cast hle_raw
  have h3 := htotC.2.trans (div_le_div_of_nonneg_right hle_real S_pos_real.le)
  linarith

/-- **Soundness of Certified 1-Edge `OO`-Chord Rows (`checkOOChordRow1D`)**:
for every `(lOut, fOut, d0N) ∈ ooChordRowsU30`, yields exact `(C, slope, G)` with
`C ≤ 0`, `0 < slope`, tangent minorant on `threeEdgeH`, chord bound on `[0, 2 arcsin(1/M0)]`,
and strict budget margin `fOut * A0 < lOut * C + 2π * slope - G`. -/
theorem ooChordRow_sound {lOut fOut : Nat} {d0N : Int}
    (hmem : (lOut, fOut, d0N) ∈ ooChordRowsU30) :
    ∃ (C slope G : ℝ),
      C ≤ 0 ∧ 0 < slope ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ 2 * Real.arcsin upperRadius →
        C + slope * d ≤ threeEdgeH upperRadius d) ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ 2 * Real.arcsin (1 / M0) →
        slope * d - (1 / 2) * M0 ^ 2 * Real.sin d ≤ G) ∧
      (fOut : ℝ) * A0 < (lOut : ℝ) * C + 2 * Real.pi * slope - G := by
  have hchk := List.all_eq_true.mp checkOOChordRowsU30_ok (lOut, fOut, d0N) hmem
  dsimp only at hchk
  unfold checkOOChordRow1D at hchk
  dsimp only at hchk
  set d0Iv := FixedIv.ofFrac d0N 100000
  set d0 : ℝ := (d0N : ℝ) / 100000
  have hd0C : d0Iv.Contains d0 := FixedIv.ofFrac_contains (by decide)
  by_cases hdom : (d0Iv.lo ≤ 0 || 2 * alpha30Iv.lo ≤ d0Iv.hi) = true
  · rw [ite_eq_left hdom] at hchk; cases hchk
  rw [ite_eq_right hdom] at hchk
  have hdom' : 0 < d0Iv.lo ∧ d0Iv.hi < 2 * alpha30Iv.lo := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdom
    exact hdom
  have hd0_pos : 0 < d0 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hdom'.1) S_pos_real) hd0C.1
  have hd0_lt : d0 < 2 * Real.arcsin upperRadius := by
    have h1 : (d0Iv.hi : ℝ) / (S : ℝ) < ((2 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hdom'.2) S_pos_real
    have h2 : ((2 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) ≤ 2 * Real.arcsin upperRadius := by
      have ha := alpha30Iv_contains.1
      push_cast; rw [mul_div_assoc]; linarith
    exact lt_of_le_of_lt hd0C.2 (h1.trans_le h2)
  cases hfn : ownerFnIv q30Iv d0Iv with
  | none => rw [hfn] at hchk; cases hchk
  | some res =>
    rcases res with ⟨fIv, lpIv, hIv, hpIv⟩
    rw [hfn] at hchk
    dsimp only at hchk
    by_cases hsl_le : hpIv.lo ≤ 0
    · rw [ite_eq_left hsl_le] at hchk; cases hchk
    rw [ite_eq_right hsl_le] at hchk
    obtain ⟨_, _, hhC, hhpC⟩ := ownerFnIv_contains hfn hd0C
    set slope := threeEdgeHDeriv d0
    set C := threeEdgeH upperRadius d0 - slope * d0
    have hsl_pos : 0 < slope :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast not_le.mp hsl_le) S_pos_real) hhpC.1
    have hC_nonpos : C ≤ 0 := threeEdgeH_tangent_const_nonpos hd0_pos hd0_lt
    set cIv := FixedIv.sub hIv (FixedIv.mul hpIv d0Iv)
    set gEndIv := FixedIv.sub (FixedIv.mul hpIv beta30Iv)
      (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin beta30Iv)) 2)
    set G : ℝ := ((max 0 gEndIv.hi : Int) : ℝ) / (S : ℝ)
    have hcC : cIv.Contains C := FixedIv.sub_contains hhC (FixedIv.mul_contains hhpC hd0C)
    have hgEndC : gEndIv.Contains (slope * (2 * Real.arcsin (1 / M0)) -
        (1 / 2) * M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0))) := by
      refine FixedIv.sub_contains (FixedIv.mul_contains hhpC beta30Iv_contains) ?_
      have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
        (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains)
          (FixedIv.sin_contains beta30Iv_contains))
      convert h1 using 1; norm_num; ring
    have hgMaxC : (FixedIv.point (max 0 gEndIv.hi)).Contains G := FixedIv.point_contains (max 0 gEndIv.hi)
    have hbudget : (fOut : ℝ) * A0 < (lOut : ℝ) * C + 2 * Real.pi * slope - G := by
      have hraw : (FixedIv.scaleInt (fOut : Int) a0Iv).hi <
          (FixedIv.sub (FixedIv.add (FixedIv.scaleInt (lOut : Int) cIv)
            (FixedIv.mul FixedIv.twoPi hpIv)) (FixedIv.point (max 0 gEndIv.hi))).lo :=
        of_decide_eq_true hchk
      have hrhsC : (FixedIv.scaleInt (fOut : Int) a0Iv).Contains ((fOut : ℝ) * A0) := by
        simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (fOut : Int) a0Iv_contains
      have hlhsC : (FixedIv.sub (FixedIv.add (FixedIv.scaleInt (lOut : Int) cIv)
          (FixedIv.mul FixedIv.twoPi hpIv)) (FixedIv.point (max 0 gEndIv.hi))).Contains
          ((lOut : ℝ) * C + 2 * Real.pi * slope - G) := by
        refine FixedIv.sub_contains (FixedIv.add_contains ?_
          (FixedIv.mul_contains FixedIv.twoPi_contains hhpC)) hgMaxC
        simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (lOut : Int) hcC
      exact lt_of_le_of_lt hrhsC.2
        ((div_lt_div_of_pos_right (by exact_mod_cast hraw) S_pos_real).trans_le hlhsC.1)
    -- `g(d) = slope * d - (1/2) M0^2 sin d` is convex on `[0, β]` since `g'(d) = slope - (1/2) M0^2 cos d` increases
    have hg_le : ∀ d : ℝ, 0 ≤ d → d ≤ 2 * Real.arcsin (1 / M0) →
        slope * d - (1 / 2) * M0 ^ 2 * Real.sin d ≤ G := by
      intro d hd0 hdBeta
      have hG_nn : 0 ≤ G := div_nonneg (by exact_mod_cast le_max_left 0 gEndIv.hi) S_pos_real.le
      have hG_end : slope * (2 * Real.arcsin (1 / M0)) -
          (1 / 2) * M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) ≤ G :=
        hgEndC.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 gEndIv.hi) S_pos_real.le)
      set β := 2 * Real.arcsin (1 / M0)
      have hβ_pi2 : β < Real.pi / 2 := span_angle_caps_u30.2.2.2.2
      by_cases h0 : d = 0
      · subst h0; simp [hG_nn]
      by_cases hb : d = β
      · subst hb; exact hG_end
      have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
      have hd_lt : d < β := lt_of_le_of_ne hdBeta hb
      let gFn : ℝ → ℝ := fun x => slope * x - (1 / 2) * M0 ^ 2 * Real.sin x
      let gDeriv : ℝ → ℝ := fun x => slope - (1 / 2) * M0 ^ 2 * Real.cos x
      have hg_deriv : ∀ x : ℝ, HasDerivAt gFn (gDeriv x) x := fun x => by
        have h1 : HasDerivAt (fun t => slope * t) slope x := by
          simpa using (hasDerivAt_id x).const_mul slope
        have h2 : HasDerivAt (fun t => (1 / 2) * M0 ^ 2 * Real.sin t)
            ((1 / 2) * M0 ^ 2 * Real.cos x) x :=
          (Real.hasDerivAt_sin x).const_mul ((1 / 2) * M0 ^ 2)
        exact h1.sub h2
      have hg_cont : Continuous gFn :=
        (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_sin)
      obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope gFn gDeriv hd_pos
        hg_cont.continuousOn (fun x _ => hg_deriv x)
      obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope gFn gDeriv hd_lt
        hg_cont.continuousOn (fun x _ => hg_deriv x)
      have hcos_lt : Real.cos c2 ≤ Real.cos c1 :=
        Real.antitoneOn_cos ⟨by linarith [hc1.1], by linarith [hc1.2, hβ_pi2, Real.pi_pos]⟩
          ⟨by linarith [hc2.1], by linarith [hc2.2, hβ_pi2, Real.pi_pos]⟩
          (hc1.2.trans hc2.1).le
      have hgd_le : gDeriv c1 ≤ gDeriv c2 := by
        dsimp only [gDeriv]; nlinarith [sq_nonneg M0]
      have hsec1 : gFn d = gDeriv c1 * d := by
        have hg0 : gFn 0 = 0 := by simp [gFn]
        rw [hg0, sub_zero, sub_zero] at hs1
        have h := congrArg (· * d) hs1
        rw [div_mul_cancel₀ _ hd_pos.ne'] at h
        exact h.symm
      have hsec2 : gFn β - gFn d = gDeriv c2 * (β - d) := by
        have h := congrArg (· * (β - d)) hs2
        rw [div_mul_cancel₀ _ (sub_pos.mpr hd_lt).ne'] at h
        exact h.symm
      have hβ_pos : 0 < β := hd_pos.trans hd_lt
      have hG_end' : gFn β ≤ G := hG_end
      have hmul_deriv : gDeriv c1 * (d * (β - d)) ≤ gDeriv c2 * (d * (β - d)) :=
        mul_le_mul_of_nonneg_right hgd_le (mul_nonneg hd_pos.le (sub_pos.mpr hd_lt).le)
      have hgd_le_G : β * gFn d ≤ β * G := by nlinarith
      exact le_of_mul_le_mul_left hgd_le_G hβ_pos
    exact ⟨C, slope, G, hC_nonpos, hsl_pos,
      fun d h0 h1 => threeEdgeH_ge_tangent hd0_pos hd0_lt h0 h1, hg_le, hbudget⟩

/-- **Soundness of Certified 2-Edge Bridge Rows (`checkBridgeRow1D`)** covering
both `bridgeH2RowsU30` (`isH2 = true`) and `bridgeH3RowsU30` (`isH2 = false`). -/
theorem bridgeRow_sound {isH2 : Bool} {lOut fOut : Nat} {d0N gN : Int}
    (hchk : checkBridgeRow1D isH2 lOut fOut d0N gN = true) :
    ∃ (C slope G : ℝ),
      C ≤ 0 ∧ 0 < slope ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ 2 * Real.arcsin upperRadius →
        C + slope * d ≤ threeEdgeH upperRadius d) ∧
      (∀ d sA sB x : ℝ, 0 ≤ d →
        d ≤ (if isH2 then 4 * Real.arcsin upperRadius else 2 * Real.arcsin (2 / M0)) →
        bridgePLo isH2 d ≤ sA * sB → 0 ≤ x →
        4 * bridgePLo isH2 d * Real.sin (d / 2) ^ 2 ≤ x →
        slope * d - (1 / 2) * (sA * sB) * Real.sin d +
          (1 / 2) * Real.sqrt (x * (4 - x / 4)) ≤ G) ∧
      (fOut : ℝ) * A0 < (lOut : ℝ) * C + 2 * Real.pi * slope - G := by
  unfold checkBridgeRow1D at hchk
  dsimp only at hchk
  set d0Iv := FixedIv.ofFrac d0N 100000
  set gIv := FixedIv.ofFrac gN 100000
  set d0 : ℝ := (d0N : ℝ) / 100000
  set G : ℝ := (gN : ℝ) / 100000
  have hd0C : d0Iv.Contains d0 := FixedIv.ofFrac_contains (by decide)
  have hgC : gIv.Contains G := FixedIv.ofFrac_contains (by decide)
  by_cases hdom : (d0Iv.lo ≤ 0 || 2 * alpha30Iv.lo ≤ d0Iv.hi) = true
  · rw [ite_eq_left hdom] at hchk; cases hchk
  rw [ite_eq_right hdom] at hchk
  have hdom' : 0 < d0Iv.lo ∧ d0Iv.hi < 2 * alpha30Iv.lo := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdom
    exact hdom
  have hd0_pos : 0 < d0 :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hdom'.1) S_pos_real) hd0C.1
  have hd0_lt : d0 < 2 * Real.arcsin upperRadius := by
    have h1 : (d0Iv.hi : ℝ) / (S : ℝ) < ((2 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hdom'.2) S_pos_real
    have h2 : ((2 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) ≤ 2 * Real.arcsin upperRadius := by
      have ha := alpha30Iv_contains.1
      push_cast; rw [mul_div_assoc]; linarith
    exact lt_of_le_of_lt hd0C.2 (h1.trans_le h2)
  cases hfn : ownerFnIv q30Iv d0Iv with
  | none => rw [hfn] at hchk; cases hchk
  | some res =>
    rcases res with ⟨fIv, lpIv, hIv, hpIv⟩
    rw [hfn] at hchk
    dsimp only at hchk
    by_cases hsl_le : hpIv.lo ≤ 0
    · rw [ite_eq_left hsl_le] at hchk; cases hchk
    rw [ite_eq_right hsl_le] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hgOk, hraw⟩
    obtain ⟨_, _, hhC, hhpC⟩ := ownerFnIv_contains hfn hd0C
    set slope := threeEdgeHDeriv d0
    set C := threeEdgeH upperRadius d0 - slope * d0
    have hsl_pos : 0 < slope :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast not_le.mp hsl_le) S_pos_real) hhpC.1
    have hC_nonpos : C ≤ 0 := threeEdgeH_tangent_const_nonpos hd0_pos hd0_lt
    set cIv := FixedIv.sub hIv (FixedIv.mul hpIv d0Iv)
    have hcC : cIv.Contains C := FixedIv.sub_contains hhC (FixedIv.mul_contains hhpC hd0C)
    have hbudget : (fOut : ℝ) * A0 < (lOut : ℝ) * C + 2 * Real.pi * slope - G := by
      have hrhsC : (FixedIv.scaleInt (fOut : Int) a0Iv).Contains ((fOut : ℝ) * A0) := by
        simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (fOut : Int) a0Iv_contains
      have hlhsC : (FixedIv.sub (FixedIv.add (FixedIv.scaleInt (lOut : Int) cIv)
          (FixedIv.mul FixedIv.twoPi hpIv)) gIv).Contains
          ((lOut : ℝ) * C + 2 * Real.pi * slope - G) := by
        refine FixedIv.sub_contains (FixedIv.add_contains ?_
          (FixedIv.mul_contains FixedIv.twoPi_contains hhpC)) hgC
        simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (lOut : Int) hcC
      exact lt_of_le_of_lt hrhsC.2
        ((div_lt_div_of_pos_right (by exact_mod_cast hraw) S_pos_real).trans_le hlhsC.1)
    have hg_bound : ∀ d sA sB x : ℝ, 0 ≤ d →
        d ≤ (if isH2 then 4 * Real.arcsin upperRadius else 2 * Real.arcsin (2 / M0)) →
        bridgePLo isH2 d ≤ sA * sB → 0 ≤ x →
        4 * bridgePLo isH2 d * Real.sin (d / 2) ^ 2 ≤ x →
        slope * d - (1 / 2) * (sA * sB) * Real.sin d +
          (1 / 2) * Real.sqrt (x * (4 - x / 4)) ≤ G := by
      intro d sA sB x hd0 hdMax hp hx0 hxMin
      set rootG : Box1 :=
        if isH2 then ⟨⟨0, 4 * alpha30Iv.hi⟩⟩ else ⟨⟨0, 2 * asin2MIv.hi⟩⟩
      have hroot : rootG.Contains d := by
        cases isH2
        · simp only [rootG, Bool.false_eq_true, ↓reduceIte] at hdMax ⊢
          refine ⟨by simpa using hd0, ?_⟩
          have h2 := asin2MIv_contains.2
          push_cast; rw [mul_div_assoc]; linarith
        · simp only [rootG, ↓reduceIte] at hdMax ⊢
          refine ⟨by simpa using hd0, ?_⟩
          have h4 := alpha30Iv_contains.2
          push_cast; rw [mul_div_assoc]; linarith
      have hle_gLo := autoCheck1_sound
        (P := fun d' => ∀ sA' sB' x', 0 ≤ d' →
          d' ≤ (if isH2 then 4 * Real.arcsin upperRadius else 2 * Real.arcsin (2 / M0)) →
          bridgePLo isH2 d' ≤ sA' * sB' → 0 ≤ x' →
          4 * bridgePLo isH2 d' * Real.sin (d' / 2) ^ 2 ≤ x' →
          slope * d' - (1 / 2) * (sA' * sB') * Real.sin d' +
            (1 / 2) * Real.sqrt (x' * (4 - x' / 4)) ≤ (gIv.lo : ℝ) / (S : ℝ))
        (fun _b hlf _d' hb' _sA _sB _x h1 h2 h3 _h4 h5 =>
          checkBridgeGLeaf_sound hhpC hsl_pos.le hlf h1 h2 hb' h3 h5)
        10 rootG hgOk d hroot sA sB x hd0 hdMax hp hx0 hxMin
      exact hle_gLo.trans hgC.1
    exact ⟨C, slope, G, hC_nonpos, hsl_pos,
      fun d h0 h1 => threeEdgeH_ge_tangent hd0_pos hd0_lt h0 h1, hg_bound, hbudget⟩

/-! ### Physical Scaled-Cover Bridges (`threeEdgeH`, Lens Area, Chord & Bridge Angles) -/

/-- Exact radial identity `scaledNormRadius D O_k = radialRho upperRadius (scaledFootprintHalfAngle D O_k)`. -/
theorem scaledNormRadius_eq_radialRho {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    scaledNormRadius D (D.boundary.owner k) =
      radialRho upperRadius (scaledFootprintHalfAngle D (D.boundary.owner k)) := by
  have hu := upperRadius_pos
  have hQ0 : Q0 = 1 / upperRadius := rfl
  have hband := lemma_B1_radial_band D hU k
  unfold M0 S0 at hband
  have hbeta_eq := betaOfS_scaledNormRadius D hU k
  set s := scaledNormRadius D (D.boundary.owner k)
  set β := scaledFootprintHalfAngle D (D.boundary.owner k)
  have hβ_mem := scaledFootprintHalfAngle_mem D hU k
  rw [alphaMax_Q0_eq] at hβ_mem
  have hβ_lt_pi2 : β < Real.pi / 2 :=
    hβ_mem.2.trans_lt (Real.arcsin_lt_pi_div_two.mpr upperRadius_lt_one)
  have hs_pos : 0 < s := by linarith [Q0_gt_four, hband.1]
  have hQ0_pos : 0 < Q0 := by linarith [Q0_gt_four]
  have hcos_arg : (s ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * s) ∈ Set.Icc (-1 : ℝ) 1 := by
    have hden : 0 < 2 * Q0 * s := by positivity
    constructor
    · rw [le_div_iff₀ hden]; nlinarith [Q0_gt_four, hband.1]
    · rw [div_le_iff₀ hden]
      have hs_le_Q : s ≤ Q0 := by
        have h1 : Q0 ^ 2 - 1 ≤ Q0 ^ 2 := by linarith
        have h2 : Real.sqrt (Q0 ^ 2 - 1) ≤ Q0 :=
          (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hQ0_pos.le)
        linarith [hband.2]
      nlinarith [hband.1, hs_le_Q]
  have hcosβ : Real.cos β = (s ^ 2 + Q0 ^ 2 - 1) / (2 * Q0 * s) := by
    rw [← hbeta_eq]; unfold betaOfS
    exact Real.cos_arccos hcos_arg.1 hcos_arg.2
  have hquad : (Q0 * Real.cos β - s) ^ 2 = 1 - (Q0 * Real.sin β) ^ 2 := by
    have hden : 2 * Q0 * s ≠ 0 := by positivity
    have h1 : 2 * Q0 * s * Real.cos β = s ^ 2 + Q0 ^ 2 - 1 := by
      rw [hcosβ]; exact mul_div_cancel₀ _ hden
    have hsc : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    linear_combination -h1 + Q0 ^ 2 * hsc
  have hdiff_nn : 0 ≤ Q0 * Real.cos β - s := by
    have hden : 0 < 2 * Q0 * s := by positivity
    have h1 : 2 * Q0 * s * Real.cos β = s ^ 2 + Q0 ^ 2 - 1 := by
      rw [hcosβ]; exact mul_div_cancel₀ _ hden.ne'
    have h2 : s ^ 2 ≤ Q0 ^ 2 - 1 := by
      have h1u : 0 ≤ Q0 ^ 2 - 1 := by nlinarith [Q0_gt_four]
      have h3 : s ^ 2 ≤ (Real.sqrt (Q0 ^ 2 - 1)) ^ 2 := by
        nlinarith [hband.2, Real.sqrt_nonneg (Q0 ^ 2 - 1)]
      rwa [Real.sq_sqrt h1u] at h3
    nlinarith
  have hsqrt : Real.sqrt (1 - (Q0 * Real.sin β) ^ 2) = Q0 * Real.cos β - s := by
    rw [← hquad, Real.sqrt_sq hdiff_nn]
  rw [radialRho_eq_Q hu β]
  have hQ2 : (1 / upperRadius) ^ 2 * Real.sin β ^ 2 = (Q0 * Real.sin β) ^ 2 := by
    rw [← hQ0]; ring
  rw [hQ2, ← hQ0, hsqrt]; ring

/-- Lower bound `threeEdgeH upperRadius (scaledPolarGap D k) ≤ scaledSectorArea D k / upperRadius^2`
directly from `FaceAndRadialOracle.open_chain_radial_product_ge`. -/
theorem threeEdgeH_le_scaledSectorArea {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (k : Fin D.B) :
    threeEdgeH upperRadius (scaledPolarGap D k) ≤ scaledSectorArea D k / upperRadius ^ 2 := by
  have hu := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := upperRadius_lt_quarter.le.trans (by norm_num)
  have hB3 := lemma_B3_scaled D hU k
  have hβ1 := scaledFootprintHalfAngle_mem D hU k
  have hβ2 := scaledFootprintHalfAngle_mem D hU (D.boundary.next k)
  rw [alphaMax_Q0_eq] at hβ1 hβ2
  have hgap_nn : 0 ≤ scaledPolarGap D k := (abs_nonneg _).trans hB3.1
  have hprod := open_chain_radial_product_ge hu hu27 hβ1.1 hβ1.2 hβ2.1 hβ2.2 hgap_nn hB3.2
  rw [← scaledNormRadius_eq_radialRho D hU k,
      ← scaledNormRadius_eq_radialRho D hU (D.boundary.next k)] at hprod
  rw [scaledSectorArea_normalized D k]
  have hsin_nn : 0 ≤ Real.sin (scaledPolarGap D k) := by
    have h4a := span_angle_caps_u30.2.2.2.1
    exact Real.sin_nonneg_of_nonneg_of_le_pi hgap_nn (by linarith [hB3.2, hβ1.2, hβ2.2, Real.pi_pos])
  unfold threeEdgeH
  nlinarith

/-- Exact normalized lower bound on the two-triangle area of a 2-edge interior bridge `(O_a, s, O_b)`:
`(1/2) s_a s_b sin d - (1/2) √(x (4 - x / 4)) ≤ (cross A S + cross S B) / (2 U^2)`,
where `x = chordSq s_a s_b d ∈ [4 s_a s_b sin²(d/2), 16]`. -/
theorem scaled_lens_area_ge {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {a b : Fin D.B} {s : Fin D.m}
    (has : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hsb : VoronoiAdjacent D.center s (D.boundary.owner b))
    (hcr : 0 ≤ cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b))) :
    let A := scaledCenter D (D.boundary.owner a)
    let B := scaledCenter D (D.boundary.owner b)
    let Spt := scaledCenter D s
    let sA := scaledNormRadius D (D.boundary.owner a)
    let sB := scaledNormRadius D (D.boundary.owner b)
    let d := angle A B
    let x := chordSq sA sB d
    0 ≤ x ∧ 4 * (sA * sB) * Real.sin (d / 2) ^ 2 ≤ x ∧ x ≤ 16 ∧
    (1 / 2) * (sA * sB) * Real.sin d - (1 / 2) * Real.sqrt (x * (4 - x / 4)) ≤
      (cross A Spt + cross Spt B) / (2 * upperRadius ^ 2) := by
  intro A B Spt sA sB d x
  have hu := upperRadius_pos
  have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos hu
  have hx_eq : x = sqDist A B / upperRadius ^ 2 := (sqDist_div_U_sq_eq_chordSq A B).symm
  have hx_nn : 0 ≤ x := by rw [hx_eq]; exact div_nonneg (by dsimp [sqDist]; positivity) hu2.le
  have hx_lo : 4 * (sA * sB) * Real.sin (d / 2) ^ 2 ≤ x := by
    dsimp only [x]; unfold chordSq; nlinarith [sq_nonneg (sA - sB)]
  have hx_hi : x ≤ 16 := by
    rw [hx_eq, div_le_iff₀ hu2]
    exact (scaled_two_step_sqDist_lt D hU has hsb).le
  refine ⟨hx_nn, hx_lo, hx_hi, ?_⟩
  let p := vsub Spt A
  let q := vsub Spt B
  have hcr_id : cross A Spt + cross Spt B = cross A B - cross p q := by
    dsimp [p, q, cross, vsub]; ring
  have hAB_eq : cross A B / (2 * upperRadius ^ 2) = (1 / 2) * (sA * sB) * Real.sin d := by
    rw [cross_eq_of_nonneg hcr]
    dsimp only [A, B, sA, sB, d, scaledNormRadius]
    field_simp [hu.ne']
  have ha_lt4 : sqNorm p / upperRadius ^ 2 < 4 := by
    have hsq : sqNorm p = sqDist A Spt := by dsimp [p, sqNorm, vsub, sqDist]; ring
    rw [hsq, div_lt_iff₀ hu2]
    exact scaled_voronoiAdjacent_sqDist_lt D hU has
  have hb_lt4 : sqNorm q / upperRadius ^ 2 < 4 := by
    have hsq : sqNorm q = sqDist Spt B := rfl
    rw [hsq, div_lt_iff₀ hu2]
    exact scaled_voronoiAdjacent_sqDist_lt D hU hsb
  have hsub_eq : sqNorm (vsub p q) / upperRadius ^ 2 = x := by
    rw [hx_eq]; congr 1; dsimp [p, q, sqNorm, vsub, sqDist]; ring
  have hheron : 4 * (cross p q / upperRadius ^ 2) ^ 2 ≤ 4 * (x * (4 - x / 4)) := by
    set u := sqNorm p / upperRadius ^ 2
    set v := sqNorm q / upperRadius ^ 2
    have hlag : 4 * (cross p q) ^ 2 =
        sqNorm (vsub p q) * (2 * (sqNorm p + sqNorm q) - sqNorm (vsub p q)) -
        (sqNorm p - sqNorm q) ^ 2 := by
      dsimp [cross, sqNorm, vsub]; ring
    have hdiv : 4 * (cross p q / upperRadius ^ 2) ^ 2 =
        x * (2 * (u + v) - x) - (u - v) ^ 2 := by
      have h1 : sqNorm p = u * upperRadius ^ 2 := by dsimp [u]; field_simp [hu2.ne']
      have h2 : sqNorm q = v * upperRadius ^ 2 := by dsimp [v]; field_simp [hu2.ne']
      have h3 : sqNorm (vsub p q) = x * upperRadius ^ 2 := by rw [← hsub_eq]; field_simp [hu2.ne']
      have h4 : (4 * (cross p q / upperRadius ^ 2) ^ 2) * (upperRadius ^ 2) ^ 2 =
          (x * (2 * (u + v) - x) - (u - v) ^ 2) * (upperRadius ^ 2) ^ 2 := by
        calc _ = 4 * (cross p q) ^ 2 := by field_simp [hu2.ne']
          _ = sqNorm (vsub p q) * (2 * (sqNorm p + sqNorm q) - sqNorm (vsub p q)) -
              (sqNorm p - sqNorm q) ^ 2 := hlag
          _ = (x * (2 * (u + v) - x) - (u - v) ^ 2) * (upperRadius ^ 2) ^ 2 := by
              rw [h1, h2, h3]; ring
      exact mul_right_cancel₀ (pow_ne_zero 2 hu2.ne') h4
    rw [hdiv]
    nlinarith [sq_nonneg (u - v)]
  have habs_le : cross p q / (2 * upperRadius ^ 2) ≤ (1 / 2) * Real.sqrt (x * (4 - x / 4)) := by
    have h1 : (cross p q / upperRadius ^ 2) ^ 2 ≤ x * (4 - x / 4) := by linarith
    have hnn : 0 ≤ x * (4 - x / 4) := by nlinarith
    have h2 : cross p q / upperRadius ^ 2 ≤ Real.sqrt (x * (4 - x / 4)) := by
      have hsq : Real.sqrt (x * (4 - x / 4)) ^ 2 = x * (4 - x / 4) := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg (x * (4 - x / 4))]
    have hhalf : cross p q / (2 * upperRadius ^ 2) = (cross p q / upperRadius ^ 2) / 2 := by ring
    linarith
  rw [hcr_id, sub_div, hAB_eq]
  linarith

/-- Any 2-edge interior bridge `(O_a, s, O_b)` satisfies `angle A B ≤ 2 * arcsin(2 / M0)`. -/
theorem bridge_angle_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {a b : Fin D.B} {s : Fin D.m}
    (has : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hsb : VoronoiAdjacent D.center s (D.boundary.owner b)) :
    angle (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) ≤
      2 * Real.arcsin (2 / M0) := by
  set A := scaledCenter D (D.boundary.owner a)
  set B := scaledCenter D (D.boundary.owner b)
  set sA := scaledNormRadius D (D.boundary.owner a)
  set sB := scaledNormRadius D (D.boundary.owner b)
  set d := angle A B
  have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hsA : M0 < sA := (lemma_B1_radial_band D hU a).1
  have hsB : M0 < sB := (lemma_B1_radial_band D hU b).1
  have hx_lt : chordSq sA sB d < 16 := by
    dsimp only [sA, sB, d, scaledNormRadius]
    rw [← sqDist_div_U_sq_eq_chordSq, div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]
    exact scaled_two_step_sqDist_lt D hU has hsb
  have hsin_sq : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 < 16 := by
    have h1 : 4 * (sA * sB) * Real.sin (d / 2) ^ 2 ≤ chordSq sA sB d := by
      unfold chordSq; nlinarith [sq_nonneg (sA - sB)]
    have h2 : M0 ^ 2 < sA * sB := by nlinarith
    nlinarith [sq_nonneg (Real.sin (d / 2))]
  have hsin_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc A B).1])
      (by linarith [(angle_mem_Icc A B).2, Real.pi_pos])
  have hsin_le : Real.sin (d / 2) ≤ 2 / M0 := by
    have hsq : Real.sin (d / 2) ^ 2 ≤ (2 / M0) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hM)]; linarith
    have h2m : 0 ≤ 2 / M0 := by positivity
    nlinarith
  have hd_mem := angle_mem_Icc A B
  have h := Real.arcsin_le_arcsin hsin_le
  rw [Real.arcsin_sin (by linarith [hd_mem.1, Real.pi_pos]) (by linarith [hd_mem.2])] at h
  linarith

/-- Any `OO` Voronoi chord `(O_a, O_b)` satisfies `angle A B ≤ 2 * arcsin(1 / M0)`. -/
theorem oo_chord_angle_le {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {a b : Fin D.B}
    (hab : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b)) :
    angle (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner b)) ≤
      2 * Real.arcsin (1 / M0) := by
  set A := scaledCenter D (D.boundary.owner a)
  set B := scaledCenter D (D.boundary.owner b)
  set sA := scaledNormRadius D (D.boundary.owner a)
  set sB := scaledNormRadius D (D.boundary.owner b)
  set d := angle A B
  have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hsA : M0 < sA := (lemma_B1_radial_band D hU a).1
  have hsB : M0 < sB := (lemma_B1_radial_band D hU b).1
  have hx_lt : chordSq sA sB d < 4 := by
    dsimp only [sA, sB, d, scaledNormRadius]
    rw [← sqDist_div_U_sq_eq_chordSq, div_lt_iff₀ (sq_pos_of_pos upperRadius_pos)]
    exact scaled_voronoiAdjacent_sqDist_lt D hU hab
  have hsin_sq : 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 < 4 := by
    have h1 : 4 * (sA * sB) * Real.sin (d / 2) ^ 2 ≤ chordSq sA sB d := by
      unfold chordSq; nlinarith [sq_nonneg (sA - sB)]
    have h2 : M0 ^ 2 < sA * sB := by nlinarith
    nlinarith [sq_nonneg (Real.sin (d / 2))]
  have hsin_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(angle_mem_Icc A B).1])
      (by linarith [(angle_mem_Icc A B).2, Real.pi_pos])
  have hsin_le : Real.sin (d / 2) ≤ 1 / M0 := by
    have hsq : Real.sin (d / 2) ^ 2 ≤ (1 / M0) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hM)]; linarith
    have h1m : 0 ≤ 1 / M0 := by positivity
    nlinarith
  have hd_mem := angle_mem_Icc A B
  have h := Real.arcsin_le_arcsin hsin_le
  rw [Real.arcsin_sin (by linarith [hd_mem.1, Real.pi_pos]) (by linarith [hd_mem.2])] at h
  linarith

/-! ## Section 2: `ZMod 2` Cap Fillings, `OO`-Chord & Bridge Exclusions, Interior Connectivity -/

private theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact (h rfl).elim

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

private theorem zmod2_eq_iff_eq_one {x y : ZMod 2} (h : x = 1 ↔ y = 1) : x = y := by
  fin_cases x <;> fin_cases y
  · rfl
  · exact absurd (h.mpr rfl) zero_ne_one
  · exact absurd (h.mp rfl) zero_ne_one
  · rfl

/-- Exact upper bound `scaledFaceArea D f / upperRadius^2 ≤ A0` for every actual face of `D`. -/
theorem scaledFaceArea_div_U_sq_le_A0 {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) (f : D.Face) :
    scaledFaceArea D f / upperRadius ^ 2 ≤ A0 := by
  have hlam := scaleFactor_pos_lt_one D.radius_nonneg hU
  have harea := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.scaledFaceArea_eq_sq_mul_area D f
  have hfa := face_area_le_A0 D.normalizedCover f
  have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
  have hlam2 : scaleFactor D.rho ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
  have hrho2 : D.rho ^ 2 ≤ upperRadius ^ 2 := by nlinarith [D.radius_nonneg, hU]
  rw [harea, div_le_iff₀ hu2]
  have h1 : scaleFactor D.rho ^ 2 * VoronoiStarArea.area f ≤
      scaleFactor D.rho ^ 2 * (A0 * D.rho ^ 2) :=
    mul_le_mul_of_nonneg_left hfa (sq_nonneg _)
  have h2 : scaleFactor D.rho ^ 2 * (A0 * D.rho ^ 2) ≤ 1 * (A0 * upperRadius ^ 2) := by
    have ha0 := A0_pos
    calc scaleFactor D.rho ^ 2 * (A0 * D.rho ^ 2)
        ≤ 1 * (A0 * D.rho ^ 2) := by nlinarith [mul_nonneg ha0.le (sq_nonneg D.rho)]
      _ ≤ 1 * (A0 * upperRadius ^ 2) := by nlinarith
  linarith

/-- Directed boundary of a finite set `S` of actual Delaunay faces of `D`. -/
noncomputable def directedBoundaryOf {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face) : Finset (Fin D.m × Fin D.m) :=
  boundaryEdges S (fun f => directedEdges (positiveTriangle f))

/-- `ZMod 2` face indicator of a finite face subset `S`. -/
noncomputable def faceIndicator {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face) : D.Face → ZMod 2 :=
  fun f => if f ∈ S then 1 else 0

/-- Vertex-divergence conservation: in `directedBoundaryOf D S`, every vertex
has equal out-degree and in-degree. -/
theorem directedBoundaryOf_out_eq_in {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face) (v : Fin D.m) :
    ((directedBoundaryOf D S).filter (fun e => e.1 = v)).card =
      ((directedBoundaryOf D S).filter (fun e => e.2 = v)).card := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e =>
    (if e.1 = v then (1 : ℝ) else 0) - (if e.2 = v then 1 else 0)
  have hsum := sum_faces_eq_boundary S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt]; ring)
  have hface_zero : ∀ f ∈ S, (∑ e ∈ directedEdges (positiveTriangle f), wt e) = 0 := by
    intro f _
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    have hab : t.a ≠ t.b := ht.1.1
    have hbc : t.b ≠ t.c := ht.2.1.1
    have hca : t.c ≠ t.a := ht.2.2.1
    have h12 : (t.a, t.b) ≠ (t.b, t.c) := fun h => hab (congrArg Prod.fst h)
    have h13 : (t.a, t.b) ≠ (t.c, t.a) := fun h => hca (congrArg Prod.fst h).symm
    have h23 : (t.b, t.c) ≠ (t.c, t.a) := fun h => hbc (congrArg Prod.fst h)
    change ∑ e ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _), wt e = 0
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    dsimp [wt]; ring
  have hlhs0 : (∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), wt e) = 0 :=
    Finset.sum_eq_zero hface_zero
  rw [hlhs0] at hsum
  change 0 = ∑ e ∈ directedBoundaryOf D S, ((if e.1 = v then (1 : ℝ) else 0) -
    (if e.2 = v then 1 else 0)) at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have h1 : (∑ e ∈ directedBoundaryOf D S, if e.1 = v then (1 : ℝ) else 0) =
      (((directedBoundaryOf D S).filter (fun e => e.1 = v)).card : ℝ) := by
    rw [Finset.sum_boole]
  have h2 : (∑ e ∈ directedBoundaryOf D S, if e.2 = v then (1 : ℝ) else 0) =
      (((directedBoundaryOf D S).filter (fun e => e.2 = v)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [h1, h2] at hsum
  exact_mod_cast (by linarith : (((directedBoundaryOf D S).filter (fun e => e.1 = v)).card : ℝ) =
    (((directedBoundaryOf D S).filter (fun e => e.2 = v)).card : ℝ))

/-- Exact equivalence between `directedBoundaryOf D S` and the `ZMod 2` boundary
`edgeCoefficient (faceIndicator D S)` on any actual Voronoi edge `e`. -/
theorem edgeCoefficient_faceIndicator_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face)
    (e : Edge D.center) {u v : Fin D.m} (huv : u ≠ v) (heval : e.val = {u, v}) :
    (edgeCoefficient (faceIndicator D S) e = 1 ↔
      (u, v) ∈ directedBoundaryOf D S ∨ (v, u) ∈ directedBoundaryOf D S) ∧
    (edgeCoefficient (faceIndicator D S) e = 1 ↔
      (S.filter (fun f => touch f e)).card = 1) ∧
    (edgeCoefficient (faceIndicator D S) e = 0 ↔
      (S.filter (fun f => touch f e)).card = 0 ∨ (S.filter (fun f => touch f e)).card = 2) := by
  have hle2 : (S.filter (fun f => touch f e)).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans
      (touching_faces_card_le_two D.normalizedCover e)
  have hcoeff_eq : edgeCoefficient (faceIndicator D S) e =
      (((S.filter (fun f => touch f e)).card : ℕ) : ZMod 2) := by
    rw [edgeCoefficient_eq_filter]
    have hfilt : (Finset.univ.filter (fun f => touch f e)).filter (fun f => f ∈ S) =
        S.filter (fun f => touch f e) := by
      ext f; simp [and_comm]
    calc
      (∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D S f)
          = ∑ f ∈ (Finset.univ.filter (fun f => touch f e)).filter (fun f => f ∈ S), (1 : ZMod 2) := by
              symm; rw [Finset.sum_filter]; rfl
      _ = ((S.filter (fun f => touch f e)).card : ZMod 2) := by rw [hfilt]; simp
  have htouch_iff (f : D.Face) :
      touch f e ↔ (u, v) ∈ directedEdges (positiveTriangle f) ∨
        (v, u) ∈ directedEdges (positiveTriangle f) := by
    rw [directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
      (positiveTriangle_valid D.normalizedCover f), positiveTriangle_vertices]
    simp [touch, heval, huv, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hno_both (f : D.Face) :
      ¬ ((u, v) ∈ directedEdges (positiveTriangle f) ∧ (v, u) ∈ directedEdges (positiveTriangle f)) := by
    rintro ⟨h1, h2⟩
    let t := positiveTriangle f
    have ht := positiveTriangle_valid D.normalizedCover f
    simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact huv h3.symm
    · exact ht.2.2.1 h4.symm
    · exact ht.2.1.1 h3
    · exact ht.2.2.1 h3
    · exact huv h3.symm
    · exact ht.1.1 h4.symm
    · exact ht.2.1.1 h4.symm
    · exact ht.1.1 h3
    · exact huv h3.symm
  have h1iff : edgeCoefficient (faceIndicator D S) e = 1 ↔
      (S.filter (fun f => touch f e)).card = 1 := by
    rw [hcoeff_eq]
    rcases (show (S.filter (fun f => touch f e)).card = 0 ∨
        (S.filter (fun f => touch f e)).card = 1 ∨
        (S.filter (fun f => touch f e)).card = 2 by omega) with h | h | h <;> rw [h] <;> decide
  have h0iff : edgeCoefficient (faceIndicator D S) e = 0 ↔
      (S.filter (fun f => touch f e)).card = 0 ∨ (S.filter (fun f => touch f e)).card = 2 := by
    rw [hcoeff_eq]
    rcases (show (S.filter (fun f => touch f e)).card = 0 ∨
        (S.filter (fun f => touch f e)).card = 1 ∨
        (S.filter (fun f => touch f e)).card = 2 by omega) with h | h | h <;> rw [h] <;> decide
  refine ⟨?_, h1iff, h0iff⟩
  rw [h1iff]
  constructor
  · intro hc1
    obtain ⟨f, hfEq⟩ := Finset.card_eq_one.mp hc1
    have hfMem : f ∈ S.filter (fun g => touch g e) := by rw [hfEq]; simp
    obtain ⟨hfS, hft⟩ := Finset.mem_filter.mp hfMem
    rcases (htouch_iff f).mp hft with hdir | hdir
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hdir⟩, ?_⟩
      intro hrev
      obtain ⟨g, hgS, hgdir⟩ := Finset.mem_biUnion.mp hrev
      have hgt : touch g e := (htouch_iff g).mpr (Or.inr hgdir)
      have hg_eq : g = f := by
        have hm : g ∈ ({f} : Finset D.Face) := by rw [← hfEq]; exact Finset.mem_filter.mpr ⟨hgS, hgt⟩
        exact Finset.mem_singleton.mp hm
      exact hno_both f ⟨hdir, hg_eq ▸ hgdir⟩
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hdir⟩, ?_⟩
      intro hrev
      obtain ⟨g, hgS, hgdir⟩ := Finset.mem_biUnion.mp hrev
      have hgt : touch g e := (htouch_iff g).mpr (Or.inl hgdir)
      have hg_eq : g = f := by
        have hm : g ∈ ({f} : Finset D.Face) := by rw [← hfEq]; exact Finset.mem_filter.mpr ⟨hgS, hgt⟩
        exact Finset.mem_singleton.mp hm
      exact hno_both f ⟨hg_eq ▸ hgdir, hdir⟩
  · intro hor
    rcases hor with hdir | hdir
    · obtain ⟨hAll, hNoRev⟩ := Finset.mem_filter.mp hdir
      obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp hAll
      have hEq : S.filter (fun g => touch g e) = {f} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hgS, hgt⟩
          rcases (htouch_iff g).mp hgt with h1 | h2
          · exact directed_edge_unique D.normalizedCover g f (u, v) h1 hfdir
          · exact (hNoRev (Finset.mem_biUnion.mpr ⟨g, hgS, h2⟩)).elim
        · rintro rfl; exact ⟨hfS, (htouch_iff _).mpr (Or.inl hfdir)⟩
      rw [hEq, Finset.card_singleton]
    · obtain ⟨hAll, hNoRev⟩ := Finset.mem_filter.mp hdir
      obtain ⟨f, hfS, hfdir⟩ := Finset.mem_biUnion.mp hAll
      have hEq : S.filter (fun g => touch g e) = {f} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hgS, hgt⟩
          rcases (htouch_iff g).mp hgt with h1 | h2
          · exact (hNoRev (Finset.mem_biUnion.mpr ⟨g, hgS, h1⟩)).elim
          · exact directed_edge_unique D.normalizedCover g f (v, u) h2 hfdir
        · rintro rfl; exact ⟨hfS, (htouch_iff _).mpr (Or.inr hfdir)⟩
      rw [hEq, Finset.card_singleton]

/-- Every edge of `directedBoundaryOf D S` is an actual Voronoi edge of `D`. -/
theorem directedBoundaryOf_adjacent {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {S : Finset D.Face} {u v : Fin D.m}
    (h : (u, v) ∈ directedBoundaryOf D S) :
    VoronoiAdjacent D.center u v := by
  obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  obtain ⟨_, _, hu, hv, huv, _, _, _⟩ := directed_edge_owners D.normalizedCover f hf
  exact adjacent_of_face D f huv hu hv

/-- Every proper nonempty face subset `S` has at least one directed boundary edge
that is NOT an outer boundary edge (`¬ directedBoundaryOf D S ⊆ outerEdges D.boundary`). -/
theorem directedBoundaryOf_not_subset_outer_of_proper {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {S : Finset D.Face}
    (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    ¬ directedBoundaryOf D S ⊆ outerEdges D.boundary := by
  intro hsub
  have hstep : ∀ k : Fin D.B,
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ directedBoundaryOf D S ↔
      (D.boundary.owner (D.boundary.next k),
        D.boundary.owner (D.boundary.next (D.boundary.next k))) ∈ directedBoundaryOf D S := by
    intro k
    let v := D.boundary.owner (D.boundary.next k)
    have hdiv := directedBoundaryOf_out_eq_in D S v
    have hout : (directedBoundaryOf D S).filter (fun e => e.1 = v) =
        if (v, D.boundary.owner (D.boundary.next (D.boundary.next k))) ∈ directedBoundaryOf D S
        then {(v, D.boundary.owner (D.boundary.next (D.boundary.next k)))} else ∅ := by
      ext e
      by_cases hm : (v, D.boundary.owner (D.boundary.next (D.boundary.next k))) ∈ directedBoundaryOf D S
      · rw [ite_eq_left hm]
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he, he1⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub he)
          have hjeq : j = D.boundary.next k :=
            D.boundary.owner_injective ((congrArg Prod.fst hj).trans he1)
          rw [← hj, hjeq]
        · rintro rfl; exact ⟨hm, rfl⟩
      · rw [ite_eq_right hm]
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he he1
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub he)
        have hjeq : j = D.boundary.next k :=
          D.boundary.owner_injective ((congrArg Prod.fst hj).trans he1)
        have he_eq : e = (v, D.boundary.owner (D.boundary.next (D.boundary.next k))) := by
          rw [← hj, hjeq]
        exact hm (he_eq ▸ he)
    have hin : (directedBoundaryOf D S).filter (fun e => e.2 = v) =
        if (D.boundary.owner k, v) ∈ directedBoundaryOf D S
        then {(D.boundary.owner k, v)} else ∅ := by
      ext e
      by_cases hm : (D.boundary.owner k, v) ∈ directedBoundaryOf D S
      · rw [ite_eq_left hm]
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he, he2⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub he)
          have hjeq : D.boundary.next j = D.boundary.next k :=
            D.boundary.owner_injective ((congrArg Prod.snd hj).trans he2)
          have hjk : j = k := D.boundary.next_injective hjeq
          rw [← hj, hjk]
        · rintro rfl; exact ⟨hm, rfl⟩
      · rw [ite_eq_right hm]
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he he2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub he)
        have hjeq : D.boundary.next j = D.boundary.next k :=
          D.boundary.owner_injective ((congrArg Prod.snd hj).trans he2)
        have hjk : j = k := D.boundary.next_injective hjeq
        have he_eq : e = (D.boundary.owner k, v) := by rw [← hj, hjk]
        exact hm (he_eq ▸ he)
    rw [hout, hin] at hdiv
    by_cases h1 : (D.boundary.owner k, v) ∈ directedBoundaryOf D S <;>
      by_cases h2 : (v, D.boundary.owner (D.boundary.next (D.boundary.next k))) ∈ directedBoundaryOf D S
    · simp [h1, h2] at hdiv; dsimp only [v] at h1 h2; exact ⟨fun _ => h2, fun _ => h1⟩
    · simp [h1, h2] at hdiv
    · simp [h1, h2] at hdiv
    · simp [h1, h2] at hdiv; dsimp only [v] at h1 h2; exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  have hiter : ∀ (t : ℕ) (k : Fin D.B),
      (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ directedBoundaryOf D S ↔
      (D.boundary.owner (ownerStep D t k),
        D.boundary.owner (D.boundary.next (ownerStep D t k))) ∈ directedBoundaryOf D S := by
    intro t k
    induction t with
    | zero => rfl
    | succ m ih =>
      rw [ih]
      have hsucc : ownerStep D (m + 1) k = D.boundary.next (ownerStep D m k) :=
        Function.iterate_succ_apply' D.boundary.next m k
      rw [hsucc]
      exact hstep (ownerStep D m k)
  let k0 : Fin D.B := ⟨0, D.boundary.count_pos⟩
  by_cases h0 : (D.boundary.owner k0, D.boundary.owner (D.boundary.next k0)) ∈ directedBoundaryOf D S
  · -- All outer edges lie in `directedBoundaryOf D S`, so `faceIndicator D S` and `1` have same boundary.
    have hall : directedBoundaryOf D S = outerEdges D.boundary := by
      refine Finset.Subset.antisymm hsub ?_
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      have hj : ownerStep D j.val k0 = j := by
        apply Fin.ext; rw [ownerStep_val]; simp [k0, Nat.mod_eq_of_lt j.isLt]
      rw [← hj]
      exact (hiter j.val k0).mp h0
    have hdiff0 : (∑ f : D.Face, (faceIndicator D Finset.univ f - faceIndicator D S f) •
        faceBoundary f) = 0 := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib]
      change edgeCoefficient (faceIndicator D Finset.univ) e - edgeCoefficient (faceIndicator D S) e = 0
      have hu := edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq
      have hs := edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hiff : edgeCoefficient (faceIndicator D Finset.univ) e = 1 ↔
          edgeCoefficient (faceIndicator D S) e = 1 := by
        rw [hu.1, hs.1, hfull, hall]
      have heq : edgeCoefficient (faceIndicator D Finset.univ) e =
          edgeCoefficient (faceIndicator D S) e := zmod2_eq_iff_eq_one hiff
      rw [heq, sub_self]
    have hlin := Fintype.linearIndependent_iff.mp
      (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)
      (fun f => faceIndicator D Finset.univ f - faceIndicator D S f) hdiff0
    apply hproper
    ext f
    simp only [Finset.mem_univ, iff_true]
    have hf0 := hlin f
    by_contra hfS
    simp [faceIndicator, hfS] at hf0
  · -- Zero edges lie in `directedBoundaryOf D S`, contradicting `faceBoundary_linearIndependent`.
    have hempty : directedBoundaryOf D S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub he)
      have hj : ownerStep D j.val k0 = j := by
        apply Fin.ext; rw [ownerStep_val]; simp [k0, Nat.mod_eq_of_lt j.isLt]
      rw [← hj] at he
      exact h0 ((hiter j.val k0).mpr he)
    have hsum0 : (∑ f : D.Face, faceIndicator D S f • faceBoundary f) = 0 := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      change edgeCoefficient (faceIndicator D S) e = 0
      have hs := (edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).1
      rw [hempty] at hs
      have hne1 : edgeCoefficient (faceIndicator D S) e ≠ 1 := by
        intro h1; exact (by simp : ¬ ((e.src, e.dst) ∈ (∅ : Finset _) ∨ _)) (hs.mp h1)
      exact zmod2_eq_zero_of_ne_one hne1
    have hlin := Fintype.linearIndependent_iff.mp
      (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)
      (faceIndicator D S) hsum0
    obtain ⟨f, hfS⟩ := hne
    have hf0 := hlin f
    simp [faceIndicator, hfS] at hf0

/-- **Exact `ZMod 2` Rank / Euler Lower Bound on Face Count of Any Simple-Rim Cap**:
for any face subset `S` whose vertices partition as `V_rim ⊔ I` (with `I` closed under
incident faces and `E_rim` forming a connected rim of size `V_rim.card`),
`V_rim.card + 2 * I.card ≤ S.card + 2`. -/
theorem cap_face_count_ge {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    (S : Finset D.Face) (V_rim I : Finset (Fin D.m)) (E_rim : Finset (Edge D.center))
    (hDisj : Disjoint V_rim I) (hVrim_ne : V_rim.Nonempty)
    (hCardRim : E_rim.card = V_rim.card)
    (hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ I)
    (hI_closed : ∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S)
    (hRim_edges : ∀ e : Edge D.center, e ∈ E_rim ↔ (S.filter (fun f => touch f e)).card = 1)
    (hRim_conn : ∀ x : Fin D.m → ZMod 2,
      (∀ e ∈ E_rim, x e.src = x e.dst) → ∀ u ∈ V_rim, ∀ v ∈ V_rim, x u = x v) :
    V_rim.card + 2 * I.card ≤ S.card + 2 := by
  let V_S : Finset (Fin D.m) := V_rim ∪ I
  let E_S : Finset (Edge D.center) := Finset.univ.filter (fun e => ∃ f ∈ S, touch f e)
  have hVS_card : V_S.card = V_rim.card + I.card := Finset.card_union_of_disjoint hDisj
  have hErim_sub : E_rim ⊆ E_S := by
    intro e he
    have hc1 := (hRim_edges e).mp he
    obtain ⟨f, hfEq⟩ := Finset.card_eq_one.mp hc1
    have hfMem : f ∈ S.filter (fun g => touch g e) := by rw [hfEq]; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, f, (Finset.mem_filter.mp hfMem).1,
      (Finset.mem_filter.mp hfMem).2⟩
  -- 1. Edge-face double counting: `2 * E_S.card = 3 * S.card + E_rim.card`
  have hDouble : 2 * E_S.card = 3 * S.card + E_rim.card := by
    have hsum_faces : (∑ f ∈ S, ∑ e ∈ E_S, if touch f e then (1 : ℕ) else 0) = 3 * S.card := by
      calc
        _ = ∑ f ∈ S, 3 := by
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [← Finset.card_filter]
              have himg : Finset.univ.image (VoronoiCycleFilling.faceEdge D.normalizedCover f) =
                  E_S.filter (fun e => touch f e) := by
                ext e
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, E_S]
                constructor
                · rintro ⟨i, rfl⟩
                  have ht := VoronoiCycleFilling.faceEdge_touch D.normalizedCover f i
                  exact ⟨⟨f, hf, ht⟩, ht⟩
                · rintro ⟨_, ht⟩
                  exact (VoronoiCycleFilling.touch_iff_faceEdge D.normalizedCover f e).mp ht
              rw [← himg, Finset.card_image_of_injective _
                (VoronoiCycleFilling.faceEdge_injective D.normalizedCover f)]
              simp
        _ = 3 * S.card := by simp [Nat.mul_comm]
    have hsum_edges : (∑ e ∈ E_S, ∑ f ∈ S, if touch f e then (1 : ℕ) else 0) =
        E_rim.card + 2 * (E_S.card - E_rim.card) := by
      have hpart : E_S = E_rim ∪ (E_S \ E_rim) := (Finset.union_sdiff_of_subset hErim_sub).symm
      conv_lhs => rw [hpart]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have h1 : (∑ e ∈ E_rim, ∑ f ∈ S, if touch f e then (1 : ℕ) else 0) = E_rim.card := by
        calc _ = ∑ _e ∈ E_rim, 1 := by
                refine Finset.sum_congr rfl fun e he => ?_
                rw [← Finset.card_filter]; exact (hRim_edges e).mp he
          _ = E_rim.card := by simp
      have h2 : (∑ e ∈ E_S \ E_rim, ∑ f ∈ S, if touch f e then (1 : ℕ) else 0) =
          2 * (E_S \ E_rim).card := by
        calc _ = ∑ _e ∈ E_S \ E_rim, 2 := by
                refine Finset.sum_congr rfl fun e he => ?_
                obtain ⟨heS, heNotRim⟩ := Finset.mem_sdiff.mp he
                have hcf : (∑ f ∈ S, if touch f e then (1 : ℕ) else 0) =
                    (S.filter (fun f => touch f e)).card := (Finset.card_filter _ _).symm
                rw [hcf]
                have hpos : 1 ≤ (S.filter (fun f => touch f e)).card := by
                  obtain ⟨f, hfS, hft⟩ := (Finset.mem_filter.mp heS).2
                  exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hfS, hft⟩⟩
                have hne1 : (S.filter (fun f => touch f e)).card ≠ 1 := fun h1 =>
                  heNotRim ((hRim_edges e).mpr h1)
                have hle2 : (S.filter (fun f => touch f e)).card ≤ 2 := by
                  have hsub : S.filter (fun f => touch f e) ⊆ Finset.univ.filter (fun f => touch f e) := by
                    intro f hf; exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2⟩
                  exact (Finset.card_le_card hsub).trans (touching_faces_card_le_two D.normalizedCover e)
                omega
          _ = 2 * (E_S \ E_rim).card := by simp [Nat.mul_comm]
      rw [h1, h2, Finset.card_sdiff_of_subset hErim_sub]
    rw [Finset.sum_comm, hsum_edges] at hsum_faces
    have hErim_le : E_rim.card ≤ E_S.card := Finset.card_le_card hErim_sub
    omega
  -- 2. Subgraph `(V_S, E_S)` is connected (`LabelConnected`), so `S.card + V_S.card ≤ E_S.card + 1`
  have hsrc_mem (e : ↥E_S) : e.val.src ∈ V_S := by
    obtain ⟨f, hfS, hft⟩ := (Finset.mem_filter.mp e.property).2
    exact hSub f hfS ((touch_iff f e.val).mp hft).1
  have hdst_mem (e : ↥E_S) : e.val.dst ∈ V_S := by
    obtain ⟨f, hfS, hft⟩ := (Finset.mem_filter.mp e.property).2
    exact hSub f hfS ((touch_iff f e.val).mp hft).2
  let srcS : ↥E_S → ↥V_S := fun e => ⟨e.val.src, hsrc_mem e⟩
  let dstS : ↥E_S → ↥V_S := fun e => ⟨e.val.dst, hdst_mem e⟩
  have hneS : ∀ e : ↥E_S, srcS e ≠ dstS e := fun e h => by
    have hv := congrArg Subtype.val h
    exact e.val.src_ne_dst hv
  obtain ⟨v0, hv0⟩ := hVrim_ne
  let _ : Nonempty ↥V_S := ⟨⟨v0, Finset.mem_union_left _ hv0⟩⟩
  have hconnS : LabelConnected srcS dstS := by
    intro x hx u w
    let c0 : ZMod 2 := x ⟨v0, Finset.mem_union_left _ hv0⟩
    let xExt : Fin D.m → ZMod 2 := fun z => if hz : z ∈ V_S then x ⟨z, hz⟩ else c0
    have hx_rim : ∀ z ∈ V_rim, xExt z = c0 := by
      have h1 := hRim_conn xExt (fun e he => by
        have heS : e ∈ E_S := hErim_sub he
        have hsrc : e.src ∈ V_S := hsrc_mem ⟨e, heS⟩
        have hdst : e.dst ∈ V_S := hdst_mem ⟨e, heS⟩
        simp only [xExt, hsrc, hdst, ↓reduceDIte]
        exact hx ⟨e, heS⟩)
      intro z hz
      have h2 := h1 z hz v0 hv0
      have hv0V : v0 ∈ V_S := Finset.mem_union_left I hv0
      have hxv0 : xExt v0 = c0 := by simp [xExt, hv0V, c0]
      exact h2.trans hxv0
    have hfull_eq : ∀ e : Edge D.center, xExt e.src = xExt e.dst := by
      intro e
      by_cases heS : e ∈ E_S
      · have hsrc : e.src ∈ V_S := hsrc_mem ⟨e, heS⟩
        have hdst : e.dst ∈ V_S := hdst_mem ⟨e, heS⟩
        simp only [xExt, hsrc, hdst, ↓reduceDIte]
        exact hx ⟨e, heS⟩
      · have hnotI : ∀ z, z ∈ e.val → z ∉ I := by
          intro z hze hzI
          obtain ⟨f, hsrcf, hdstf⟩ :=
            DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
              D.normalizedCover D.rho_half e
          have hft : touch f e := (touch_iff f e).mpr ⟨hsrcf, hdstf⟩
          have hzf : z ∈ f.val := hft hze
          have hfS : f ∈ S := hI_closed z hzI f hzf
          exact heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, f, hfS, hft⟩)
        have hval (z : Fin D.m) (hze : z ∈ e.val) : xExt z = c0 := by
          by_cases hzV : z ∈ V_S
          · rcases Finset.mem_union.mp hzV with hzR | hzI
            · exact hx_rim z hzR
            · exact (hnotI z hze hzI).elim
          · simp [xExt, hzV]
        rw [hval e.src (e.labels_mem 0), hval e.dst (e.labels_mem 1)]
    let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
    have hglob := VoronoiCycleFilling.actual_label_connected D.normalizedCover xExt hfull_eq u.val w.val
    simp only [xExt, u.property, w.property, ↓reduceDIte] at hglob
    exact hglob
  have hfinrank := incidence_cycle_finrank srcS dstS hneS hconnS
  -- Map each `f ∈ S` into `ker (incidence srcS dstS).mulVecLin`
  let restr : ↥S → LinearMap.ker (incidence srcS dstS).mulVecLin :=
    fun f => ⟨fun e => faceBoundary f.val e.val, by
      rw [LinearMap.mem_ker]
      funext v
      have hcl := congrFun (VoronoiCycleFilling.faceBoundary_closed D.normalizedCover f.val) v.val
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hcl ⊢
      have hcongr : (∑ e : ↥E_S, incidence srcS dstS v e *
          faceBoundary f.val e.val) =
          ∑ e : ↥E_S, incidence Edge.src Edge.dst v.val e.val *
            faceBoundary f.val e.val := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [incidence, srcS, dstS, Subtype.ext_iff]
      rw [hcongr]
      have hsub2 : (∑ e : ↥E_S, incidence Edge.src Edge.dst v.val e.val *
          faceBoundary f.val e.val) =
          ∑ e ∈ E_S, incidence Edge.src Edge.dst v.val e *
            faceBoundary f.val e :=
        Finset.sum_coe_sort E_S (fun e => incidence Edge.src Edge.dst v.val e * faceBoundary f.val e)
      rw [hsub2]
      have hzero_out : (∑ e ∈ E_S, incidence Edge.src Edge.dst v.val e *
          faceBoundary f.val e) =
          ∑ e : Edge D.center, incidence Edge.src Edge.dst v.val e *
            faceBoundary f.val e := by
        refine Finset.sum_subset (Finset.subset_univ E_S) fun e _ heNot => ?_
        have hnt : ¬ touch f.val e := fun ht =>
          heNot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, f.val, f.property, ht⟩)
        simp [faceBoundary, hnt]
      rw [hzero_out]
      exact hcl⟩
  have hlin : LinearIndependent (ZMod 2) restr := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let gFull : D.Face → ZMod 2 := fun f => if hf : f ∈ S then g ⟨f, hf⟩ else 0
    have hfull0 : (∑ f : D.Face, gFull f • faceBoundary f) = 0 := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      by_cases heS : e ∈ E_S
      · have h1 := congrFun (congrArg Subtype.val hg) ⟨e, heS⟩
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
          Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
        rw [← h1]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun f _ hfNot => by simp [gFull, hfNot])]
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp [gFull, f.property, restr]
      · refine Finset.sum_eq_zero fun f _ => ?_
        by_cases hfS : f ∈ S
        · have hnt : ¬ touch f e := fun ht =>
            heS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, f, hfS, ht⟩)
          simp [faceBoundary, hnt]
        · simp [gFull, hfS]
    have hall0 := Fintype.linearIndependent_iff.mp
      (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover) gFull hfull0
    intro f
    have := hall0 f.val
    simpa [gFull, f.property] using this
  have hcard_le : S.card ≤ Module.finrank (ZMod 2)
      (LinearMap.ker (incidence srcS dstS).mulVecLin) := by
    have h1 := hlin.fintype_card_le_finrank
    rwa [Fintype.card_coe] at h1
  have hV_coe : Fintype.card ↥V_S = V_S.card := Fintype.card_coe V_S
  have hE_coe : Fintype.card ↥E_S = E_S.card := Fintype.card_coe E_S
  rw [hV_coe, hE_coe] at hfinrank
  omega

/-- Unit `ZMod 2` edge chain supported on a single Voronoi edge `e`. -/
noncomputable def edgeAtom {n : ℕ} {c : Fin n → Point} (e : Edge c) : Edge c → ZMod 2 :=
  fun e' => if e' = e then 1 else 0

theorem incidence_edgeAtom {n : ℕ} {c : Fin n → Point} (e : Edge c) (v : Fin n) :
    ((incidence Edge.src Edge.dst).mulVecLin (edgeAtom e)) v =
      (if v = e.src then (1 : ZMod 2) else 0) + (if v = e.dst then 1 else 0) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, edgeAtom, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, incidence]
  have hne := e.src_ne_dst
  by_cases h1 : v = e.src
  · subst h1; simp [hne]
  · by_cases h2 : v = e.dst
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- Any cyclic sequence `w: Fin L → Fin D.m` of adjacent Voronoi vertices defines
a closed `ZMod 2` cycle chain (`incidence.mulVecLin cycle = 0`). -/
noncomputable def cycleChainOfWalk {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {L : ℕ} (w : Fin L → Fin D.m)
    (hadj : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t))) :
    Edge D.center → ZMod 2 :=
  ∑ t : Fin L, edgeAtom (edgeOfAdjacent (hadj t))

theorem cycleChainOfWalk_closed {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {L : ℕ} (w : Fin L → Fin D.m)
    (hadj : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t))) :
    (incidence Edge.src Edge.dst).mulVecLin
      (cycleChainOfWalk D w hadj) = 0 := by
  funext v
  unfold cycleChainOfWalk
  rw [map_sum, Finset.sum_apply, Pi.zero_apply]
  have hterm (t : Fin L) :
      ((incidence Edge.src Edge.dst).mulVecLin
        (edgeAtom (edgeOfAdjacent (hadj t)))) v =
      (if v = w t then (1 : ZMod 2) else 0) + (if v = w (finRotate L t) then 1 else 0) := by
    rw [incidence_edgeAtom]
    let e := edgeOfAdjacent (hadj t)
    have hmem : ∀ z, z = e.src ∨ z = e.dst ↔ z = w t ∨ z = w (finRotate L t) := by
      intro z; rw [← e.mem_iff]; simp [e, edgeOfAdjacent]
    have hne1 := e.src_ne_dst
    rcases (hmem e.src).mp (Or.inl rfl) with h1 | h1 <;>
      rcases (hmem e.dst).mp (Or.inr rfl) with h2 | h2
    · exact (hne1 (h1.trans h2.symm)).elim
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
    · exact (hne1 (h1.trans h2.symm)).elim
  simp_rw [hterm, Finset.sum_add_distrib]
  have hrot : (∑ t : Fin L, if v = w (finRotate L t) then (1 : ZMod 2) else 0) =
      ∑ t : Fin L, if v = w t then (1 : ZMod 2) else 0 :=
    Equiv.sum_comp (finRotate L) (fun t => if v = w t then (1 : ZMod 2) else 0)
  rw [hrot]
  exact CharTwo.add_self_eq_zero _

/-- Consecutive boundary owners are always Voronoi adjacent. -/
theorem boundary_next_adjacent {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner (D.boundary.next k)) :=
  ⟨D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; omega) k,
   D.boundary.switch k, (D.boundary.switch_cells k).1, (D.boundary.switch_cells k).2⟩

/-- Simple-cycle orientation locking: if the undirected support of `directedBoundaryOf D S`
equals a simple cycle `w: Fin L → Fin D.m` (`3 ≤ L`, injective `w`) and ONE edge `(w t0, w (next t0))`
goes forward, then ALL edges of `directedBoundaryOf D S` go forward. -/
theorem directedBoundaryOf_simple_cycle_forward {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face)
    {L : ℕ} (hL3 : 3 ≤ L) (w : Fin L → Fin D.m) (hwInj : Function.Injective w)
    (hSupp : ∀ u v : Fin D.m,
      ((u, v) ∈ directedBoundaryOf D S ∨ (v, u) ∈ directedBoundaryOf D S) ↔
      ∃ t : Fin L, ({u, v} : Finset (Fin D.m)) = {w t, w (finRotate L t)})
    (t0 : Fin L) (hfwd0 : (w t0, w (finRotate L t0)) ∈ directedBoundaryOf D S) :
    directedBoundaryOf D S = Finset.univ.image (fun t : Fin L => (w t, w (finRotate L t))) := by
  have hno_rev : ∀ u v : Fin D.m, (u, v) ∈ directedBoundaryOf D S →
      (v, u) ∉ directedBoundaryOf D S := fun u v h hrev =>
    (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hrev).1
  have hrot_ne : ∀ t : Fin L, finRotate L t ≠ t := by
    intro t h
    have hv := congrArg Fin.val h
    rw [finRotate_val] at hv
    have ht := t.isLt
    by_cases hlt : t.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : t.val + 1 = L := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hrot2_ne : ∀ t : Fin L, finRotate L (finRotate L t) ≠ t := by
    intro t h
    have hv := congrArg Fin.val h
    rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
    have ht := t.isLt
    by_cases hlt : t.val + 2 < L
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (t.val + 1 + 1) % L = t.val + 2 - L := by
        have h1 : t.val + 1 + 1 = (t.val + 2 - L) + L := by omega
        calc (t.val + 1 + 1) % L = ((t.val + 2 - L) + L) % L := congrArg (· % L) h1
          _ = (t.val + 2 - L) % L := Nat.add_mod_right _ _
          _ = t.val + 2 - L := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hv; omega
  have hstep : ∀ t : Fin L,
      (w t, w (finRotate L t)) ∈ directedBoundaryOf D S →
      (w (finRotate L t), w (finRotate L (finRotate L t))) ∈ directedBoundaryOf D S := by
    intro t ht
    let v := w (finRotate L t)
    let t1 := finRotate L t
    let t2 := finRotate L t1
    have hEither := (hSupp v (w t2)).mpr ⟨t1, rfl⟩
    rcases hEither with hgood | hbad
    · exact hgood
    · exfalso
      have hdiv := directedBoundaryOf_out_eq_in D S v
      have hne_tt2 : w t ≠ w t2 := hwInj.ne (hrot2_ne t).symm
      have hin2 : 2 ≤ ((directedBoundaryOf D S).filter (fun e => e.2 = v)).card := by
        have hsub : ({(w t, v), (w t2, v)} : Finset _) ⊆
            (directedBoundaryOf D S).filter (fun e => e.2 = v) := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨ht, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hbad, rfl⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair (fun h => hne_tt2 (congrArg Prod.fst h))] at hc
      have hout0 : ((directedBoundaryOf D S).filter (fun e => e.1 = v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heD, he1⟩ := Finset.mem_filter.mp he
        obtain ⟨s, hsEq⟩ := (hSupp e.1 e.2).mp (Or.inl heD)
        have hvMem : v ∈ ({w s, w (finRotate L s)} : Finset (Fin D.m)) := by
          rw [← hsEq, ← he1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvMem
        rcases hvMem with hvs | hvs
        · have hs_eq : s = t1 := hwInj hvs.symm
          have he2_eq : e.2 = w t2 := by
            have hm : e.2 ∈ ({w t1, w t2} : Finset (Fin D.m)) := by
              dsimp only [t2]; rw [← hs_eq, ← hsEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact ((directedBoundaryOf_adjacent D heD).1 (he1.trans h.symm)).elim
            · exact h
          have he_eq : e = (v, w t2) := Prod.ext he1 he2_eq
          exact hno_rev (w t2) v hbad (he_eq ▸ heD)
        · have hs_eq : s = t := (finRotate L).injective (hwInj hvs.symm)
          have he2_eq : e.2 = w t := by
            have hm : e.2 ∈ ({w t, w t1} : Finset (Fin D.m)) := by
              dsimp only [t1]; rw [← hs_eq, ← hsEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact h
            · exact ((directedBoundaryOf_adjacent D heD).1 (he1.trans h.symm)).elim
          have he_eq : e = (v, w t) := Prod.ext he1 he2_eq
          exact hno_rev (w t) v ht (he_eq ▸ heD)
      omega
  have hall_fwd : ∀ t : Fin L, (w t, w (finRotate L t)) ∈ directedBoundaryOf D S := by
    have hiter : ∀ m : ℕ,
        (w ((finRotate L)^[m] t0), w (finRotate L ((finRotate L)^[m] t0))) ∈ directedBoundaryOf D S := by
      intro m
      induction m with
      | zero => exact hfwd0
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    intro t
    let d := (t.val + L - t0.val) % L
    have hd : (finRotate L)^[d] t0 = t := by
      have hval (m : ℕ) : ((finRotate L)^[m] t0).val = (t0.val + m) % L := by
        induction m with
        | zero => simp [Nat.mod_eq_of_lt t0.isLt]
        | succ m ih =>
          rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
      apply Fin.ext
      rw [hval d]
      have ht := t.isLt; have ht0 := t0.isLt
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show t0.val + (t.val + L - t0.val) = t.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    rw [← hd]
    exact hiter d
  ext ⟨u, v⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro huv
    obtain ⟨t, htEq⟩ := (hSupp u v).mp (Or.inl huv)
    have hne : u ≠ v := (directedBoundaryOf_adjacent D huv).1
    have huMem : u ∈ ({w t, w (finRotate L t)} : Finset (Fin D.m)) := by rw [← htEq]; simp
    have hvMem : v ∈ ({w t, w (finRotate L t)} : Finset (Fin D.m)) := by rw [← htEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at huMem hvMem
    rcases huMem with rfl | rfl <;> rcases hvMem with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨t, rfl⟩
    · exact (hno_rev _ _ (hall_fwd t) huv).elim
    · exact (hne rfl).elim
  · rintro ⟨t, hEq⟩
    rw [← hEq]; exact hall_fwd t

/-- Complement directed boundary identity: for any face subset `S`,
`∑ f ∈ Finset.univ \ S, scaledFaceArea D f / U^2 = totalBoundaryCross - ∑ e ∈ directedBoundaryOf D S, cross e`. -/
theorem outsideFaces_scaled_area_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face) :
    (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) -
        (∑ e ∈ directedBoundaryOf D S,
          cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e =>
    cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)
  have hS := sum_faces_eq_boundary S (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  have hS_area : (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      ∑ e ∈ directedBoundaryOf D S, wt e := by
    unfold directedBoundaryOf
    rw [← hS]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold scaledFaceArea wt
    rw [← Finset.sum_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
  have htot : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) =
      ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2 := by
    rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
  have hsplit : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (∑ f ∈ S, scaledFaceArea D f / upperRadius ^ 2) =
      ∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset (Finset.subset_univ S)]
  linarith

/-- Cyclic `OO`-chord short-span cap builder: for `2 ≤ r ≤ D.B - 2` and an `OO` chord
`{O_a, O_{a+r}}`, extracts the unique `ZMod 2` cap filling `S` with exact forward rim
`arc(a, r) ++ [(O_{a+r}, O_a)]`, zero external boundary faces, and exact rank lower bound
`r + 1 + 2 * I.card ≤ S.card + 2` (so `I.Nonempty → r + 1 ≤ S.card`). -/
theorem oo_chord_cap_structure (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {r : ℕ} (hr2 : 2 ≤ r) (hrB : r + 2 ≤ D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a))) :
    ∃ S : Finset D.Face,
      let V_rim : Finset (Fin D.m) :=
        (Finset.univ : Finset (Fin (r + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))
      let I : Finset (Fin D.m) := D.interiorSites.filter (fun v => ∃ f ∈ S, v ∈ f.val)
      (∀ f ∈ S, f.val ⊆ V_rim ∪ I) ∧
      (∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S) ∧
      (∀ t : Fin r, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - r), boundaryEdgeFace D (ownerStep D (r + t.val) a) ∉ S) ∧
      (∀ t : Fin (r - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin r)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D r a), D.boundary.owner a)} ∧
      (r + 1) + 2 * I.card ≤ S.card + 2 ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj ∨
            ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  let L := r + 1
  let w : Fin L → Fin D.m := fun t => D.boundary.owner (ownerStep D t.val a)
  have hwInj : Function.Injective w := fun x y h =>
    ownerStep_injOn D a (by omega) (D.owner_injective h)
  have hadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t)) := by
    intro t
    by_cases hlast : t.val + 1 < L
    · have hrot : (finRotate L t).val = t.val + 1 := by
        rw [finRotate_val, Nat.mod_eq_of_lt hlast]
      have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
        rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
      dsimp only [w]; rw [hstep]; exact boundary_next_adjacent D _
    · have ht_eq : t.val = r := by omega
      have hrot : (finRotate L t).val = 0 := by
        rw [finRotate_val,
          show t.val + 1 = L by omega, Nat.mod_self]
      dsimp only [w]; rw [ht_eq, hrot]
      exact ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
  let cyc := cycleChainOfWalk D w hadjW
  have hcl := cycleChainOfWalk_closed D w hadjW
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cyc hcl
  let S : Finset D.Face := Finset.univ.filter (fun f => coeff f ≠ 0)
  have hcoeff_eq_ind : coeff = faceIndicator D S := by
    funext f; simp only [faceIndicator, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : coeff f = 0
    · simp [h0]
    · simp [zmod2_eq_one_of_ne_zero h0]
  have hfillS : (∑ f, faceIndicator D S f • faceBoundary f) = cyc := hcoeff_eq_ind ▸ hfill
  -- Distinctness of the `L` edges of `w`
  have hWalkEdge_inj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hadjW t)) := by
    intro x y h
    have hval := congrArg Subtype.val h
    change ({w x, w (finRotate L x)} : Finset (Fin D.m)) = {w y, w (finRotate L y)} at hval
    have hxMem : w x ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    have hx1Mem : w (finRotate L x) ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by
      rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hx1Mem
    rcases hxMem with h1 | h1
    · exact hwInj h1
    · rcases hx1Mem with h2 | h2
      · exfalso
        have hx' := hwInj h1
        have hy' := hwInj h2
        have h2rot : finRotate L (finRotate L y) = y := by rw [← hx', hy']
        have hv := congrArg Fin.val h2rot
        rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
        have hyLt := y.isLt
        by_cases hlt : y.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hmod : (y.val + 1 + 1) % L = y.val + 2 - L := by
            have h1' : y.val + 1 + 1 = (y.val + 2 - L) + L := by dsimp [L]; omega
            calc (y.val + 1 + 1) % L = ((y.val + 2 - L) + L) % L := congrArg (· % L) h1'
              _ = (y.val + 2 - L) % L := Nat.add_mod_right _ _
              _ = y.val + 2 - L := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          rw [hmod] at hv; dsimp [L] at *; omega
      · exact (finRotate L).injective (hwInj h2)
  have hcyc_eval : ∀ e : Edge D.center,
      cyc e = if ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) then 1 else 0 := by
    intro e
    unfold cyc cycleChainOfWalk
    rw [Finset.sum_apply]
    by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
    · rw [ite_eq_left hex]
      obtain ⟨t, rfl⟩ := hex
      rw [Finset.sum_eq_single t]
      · simp [edgeAtom]
      · intro s _ hst; unfold edgeAtom; exact ite_eq_right (hWalkEdge_inj.ne hst.symm)
      · intro h; exact (h (Finset.mem_univ t)).elim
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : e ≠ edgeOfAdjacent (hadjW s) := fun h => hex ⟨s, h⟩
      unfold edgeAtom; exact ite_eq_right hne
  have hEdgeWalk_iff : ∀ e : Edge D.center,
      (∃ t : Fin L, e = edgeOfAdjacent (hadjW t)) ↔
      (e = edgeOfAdjacent hadj ∨
        ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
    intro e
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < r
      · right; refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
          {D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
        have hrot : (finRotate L t).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [hstep]
      · left; apply Subtype.ext
        have ht_eq : t.val = r := by dsimp [L] at t; omega
        have hrot : (finRotate L t).val = 0 := by
          rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
        change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
          {D.boundary.owner a, D.boundary.owner (ownerStep D r a)}
        dsimp only [w]; rw [ht_eq, hrot, Finset.pair_comm]; rfl
    · rintro (rfl | ⟨t, rfl⟩)
      · refine ⟨⟨r, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hrot : (finRotate L ⟨r, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show r + 1 = L by rfl, Nat.mod_self]
        change ({D.boundary.owner a, D.boundary.owner (ownerStep D r a)} : Finset (Fin D.m)) =
          {w ⟨r, by dsimp [L]; omega⟩, w (finRotate L ⟨r, by dsimp [L]; omega⟩)}
        dsimp only [w]; rw [hrot, Finset.pair_comm]; rfl
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hrot : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val a =
            D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        change ({D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset (Fin D.m)) =
          {w ⟨t.val, by dsimp [L]; omega⟩, w (finRotate L ⟨t.val, by dsimp [L]; omega⟩)}
        dsimp only [w]; rw [hstep]
  have hCoeff_eval : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj ∨
          ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0 := by
    intro e
    rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
    simp only [hEdgeWalk_iff]
  -- Boundary-edge membership in `S` vs outside `S`
  have hBnd_unique (k : Fin D.B) :
      edgeCoefficient (faceIndicator D S) (edgeOfAdjacent (boundary_next_adjacent D k)) =
      faceIndicator D S (boundaryEdgeFace D k) := by
    rw [edgeCoefficient_eq_filter]
    have hfilt : Finset.univ.filter (fun f : D.Face =>
        touch f (edgeOfAdjacent (boundary_next_adjacent D k))) = {boundaryEdgeFace D k} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, touch,
        edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨h1, h2⟩ => boundaryEdgeFace_unique D k h1 h2,
        fun h => h ▸ ⟨boundaryEdgeFace_mem_left D k, boundaryEdgeFace_mem_right D k⟩⟩
    rw [hfilt, Finset.sum_singleton]
  have hArc_in : ∀ t : Fin r, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := by
    intro t
    have h1 := hBnd_unique (ownerStep D t.val a)
    rw [hCoeff_eval] at h1
    have hcond : edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) = edgeOfAdjacent hadj ∨
        ∃ s : Fin r, edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a)) := Or.inr ⟨t, rfl⟩
    rw [ite_eq_left hcond] at h1
    by_contra hnot
    simp [faceIndicator, hnot] at h1
  have hOut_not : ∀ t : Fin (D.B - r), boundaryEdgeFace D (ownerStep D (r + t.val) a) ∉ S := by
    intro t
    let k := ownerStep D (r + t.val) a
    have h1 := hBnd_unique k
    rw [hCoeff_eval] at h1
    have hnot : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj ∨
        ∃ s : Fin r, edgeOfAdjacent (boundary_next_adjacent D k) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a))) := by
      have hpair_eq (j1 j2 : Fin D.B)
          (h : ({D.boundary.owner j1, D.boundary.owner (D.boundary.next j1)} : Finset (Fin D.m)) =
               {D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)}) :
          j1 = j2 := by
        have h7 := seven_le_boundary D
        have hm : D.boundary.owner j1 ∈
            ({D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)} : Finset (Fin D.m)) := by
          rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact D.owner_injective h'
        · exfalso
          have hj1 : j1 = D.boundary.next j2 := D.owner_injective h'
          have hm2 : D.boundary.owner (D.boundary.next j1) ∈
              ({D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)} : Finset (Fin D.m)) := by
            rw [← h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h2 | h2
          · have h2' : D.boundary.next (D.boundary.next j2) = j2 := hj1 ▸ D.owner_injective h2
            have hsh : boundaryShift D j2 2 = boundaryShift D j2 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact h2'
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j2 (by omega) (by omega)).mp hsh
            omega
          · have h2' : D.boundary.next j1 = D.boundary.next j2 := D.owner_injective h2
            rw [hj1] at h2'
            have h2'' : D.boundary.next j2 = j2 := D.boundary.next_injective h2'
            exact (boundary_next_adjacent D j2).1 (congrArg D.boundary.owner h2''.symm)
      rintro (hch | ⟨s, hs⟩)
      · have hval := congrArg Subtype.val hch
        change ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) =
          {D.boundary.owner a, D.boundary.owner (ownerStep D r a)} at hval
        have hmem1 : D.boundary.owner k ∈ ({D.boundary.owner a, D.boundary.owner (ownerStep D r a)} : Finset _) := by
          rw [← hval]; simp
        have hmem2 : D.boundary.owner (D.boundary.next k) ∈
            ({D.boundary.owner a, D.boundary.owner (ownerStep D r a)} : Finset _) := by
          rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hkn : D.boundary.next k = ownerStep D (r + t.val + 1) a := by
          dsimp [k]; rw [show r + t.val + 1 = (r + t.val) + 1 by omega]
          exact (Function.iterate_succ_apply' D.boundary.next (r + t.val) a).symm
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact (boundary_next_adjacent D k).1 (h1.trans h2.symm)
        · have hk0 : r + t.val = 0 := by
            have := D.owner_injective h1
            have hsh : boundaryShift D a (r + t.val) = boundaryShift D a 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact this
            exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
          omega
        · have hkr : r + t.val = r := by
            have := D.owner_injective h1
            have hsh : boundaryShift D a (r + t.val) = boundaryShift D a r := by
              rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact this
            exact (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
          have ht0 : t.val = 0 := by omega
          have hkn0 := D.owner_injective h2
          rw [hkn, ht0, add_zero] at hkn0
          have hsh : boundaryShift D a (r + 1) = boundaryShift D a 0 := by
            rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact hkn0
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
          omega
        · exact (boundary_next_adjacent D k).1 (h1.trans h2.symm)
      · have hjeq := hpair_eq k (ownerStep D s.val a) (congrArg Subtype.val hs)
        have hsh : boundaryShift D a (r + t.val) = boundaryShift D a s.val := by
          rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact hjeq
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
        omega
    rw [ite_eq_right hnot] at h1
    intro hmem
    change boundaryEdgeFace D k ∈ S at hmem
    simp only [faceIndicator, hmem, ↓reduceIte] at h1
    exact zero_ne_one h1
  -- Directed boundary equals exact forward cycle
  have hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin r)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D r a), D.boundary.owner a)} := by
    have hSupp : ∀ u v : Fin D.m,
        ((u, v) ∈ directedBoundaryOf D S ∨ (v, u) ∈ directedBoundaryOf D S) ↔
        ∃ t : Fin L, ({u, v} : Finset (Fin D.m)) = {w t, w (finRotate L t)} := by
      intro u v
      constructor
      · intro hor
        have hadjUV : VoronoiAdjacent D.center u v := by
          rcases hor with h | h
          · exact directedBoundaryOf_adjacent D h
          · have := directedBoundaryOf_adjacent D h
            exact ⟨this.1.symm, this.2.choose, this.2.choose_spec.2, this.2.choose_spec.1⟩
        let e := edgeOfAdjacent hadjUV
        have h1 := (edgeCoefficient_faceIndicator_iff D S e hadjUV.1 rfl).1.mpr hor
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e] at h1
        by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, ht⟩ := hex
          exact ⟨t, congrArg Subtype.val ht⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 (by decide)
      · rintro ⟨t, hEq⟩
        let e := edgeOfAdjacent (hadjW t)
        have hne : u ≠ v := by
          intro huv; subst huv
          have hc := congrArg Finset.card hEq
          have htne : t ≠ finRotate L t := by
            intro h; have := congrArg Fin.val h
            rw [finRotate_val] at this
            have ht := t.isLt
            by_cases hlt : t.val + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self] at this; dsimp [L] at *; omega
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair (hwInj.ne htne)] at hc
          omega
        have h1 : edgeCoefficient (faceIndicator D S) e = 1 := by
          rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e, ite_eq_left ⟨t, rfl⟩]
        exact (edgeCoefficient_faceIndicator_iff D S e hne hEq.symm).1.mp h1
    have hfwd0 : (w ⟨0, by dsimp [L]; omega⟩, w (finRotate L ⟨0, by dsimp [L]; omega⟩)) ∈
        directedBoundaryOf D S := by
      have hrot0 : (finRotate L ⟨0, by dsimp [L]; omega⟩).val = 1 := by
        rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      have hw0 : w ⟨0, by dsimp [L]; omega⟩ = D.boundary.owner a := rfl
      have hw1 : w (finRotate L ⟨0, by dsimp [L]; omega⟩) = D.boundary.owner (D.boundary.next a) := by
        dsimp only [w]; rw [hrot0]; rfl
      rw [hw0, hw1]
      obtain ⟨f0, hf0⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half a
      obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f0 hf0
      have hf0_eq : f0 = boundaryEdgeFace D a := boundaryEdgeFace_unique D a h1 h2
      rw [hf0_eq] at hf0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D a, hArc_in ⟨0, by omega⟩, hf0⟩, ?_⟩
      intro hrev
      obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hmemOut : (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈ outerEdges D.boundary :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      rw [← hfull] at hmemOut
      exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hg⟩)
    rw [directedBoundaryOf_simple_cycle_forward D S (by dsimp [L]; omega) w hwInj hSupp
      ⟨0, by dsimp [L]; omega⟩ hfwd0]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < r
      · left; refine ⟨⟨t.val, hlt⟩, ?_⟩
        have hrot : (finRotate L t).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [hstep]
      · right
        have ht_eq : t.val = r := by dsimp [L] at t; omega
        have hrot : (finRotate L t).val = 0 := by
          rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
        dsimp only [w]; rw [ht_eq, hrot]; rfl
    · rintro (⟨t, rfl⟩ | rfl)
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩
        have hrot : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val a =
            D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [hstep]
      · refine ⟨⟨r, by dsimp [L]; omega⟩, ?_⟩
        have hrot : (finRotate L ⟨r, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show r + 1 = L by rfl, Nat.mod_self]
        dsimp only [w]; rw [hrot]; rfl
  -- Vertices outside `V_rim ∪ I` have zero incident faces in `S`, and strictly internal
  -- rim boundary owners `O_{a+1}..., O_{a+r-1}` have ALL incident faces in `S`.
  let V_rim : Finset (Fin D.m) := Finset.univ.image w
  let I : Finset (Fin D.m) := D.interiorSites.filter (fun v => ∃ f ∈ S, v ∈ f.val)
  have hRim_no_other_bnd : ∀ f ∈ S, f.val ⊆ V_rim ∪ I := by
    intro f hfS v hvf
    by_cases hvI : v ∈ D.interiorSites
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvI, f, hfS, hvf⟩)
    · refine Finset.mem_union_left I ?_
      have hvB : v ∈ BoundarySites D := by
        have := (mem_interiorSites_iff D v).not.mp hvI; exact not_not.mp this
      by_contra hvNotRim
      have hzero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient (faceIndicator D S) e = 0 := by
        intro e hve
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
          rintro ⟨t, rfl⟩
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact hvNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          · exact hvNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hnot
      have hf0 := VoronoiFaceCoefficients.boundary_site_faces_zero D.normalizedCover
        (faceIndicator D S) v hvB hzero f hvf
      simp [faceIndicator, hfS] at hf0
  have hI_closed : ∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S := by
    intro v hvI
    obtain ⟨hvInt, f0, hf0S, hvf0⟩ := Finset.mem_filter.mp hvI
    have hvNotRim : v ∉ V_rim := by
      intro h; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact (mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)
    -- Apply `incident_faces_zero_of_one_zero` to `1 + faceIndicator D S`.
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hve
      have hnoCyc : edgeCoefficient (faceIndicator D S) e = 0 := by
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
          rintro ⟨t, rfl⟩
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact hvNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          · exact hvNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hnot
      -- Since `v` is interior, `e` is NOT a boundary edge, so `e` touches exactly 2 faces of `D`.
      have he_not_outer : (e.src, e.dst) ∉ outerEdges D.boundary ∧
          (e.dst, e.src) ∉ outerEdges D.boundary := by
        have hvNeB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
        constructor <;> intro hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm <;>
          rcases (e.mem_iff v).mp hve with rfl | rfl
        · exact hvNeB (by rw [show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
        · exact hvNeB (by rw [show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hvNeB (by rw [show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hvNeB (by rw [show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
      have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
          full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
        rw [hfull] at h1
        have hne1 : edgeCoefficient (faceIndicator D Finset.univ) e ≠ 1 := fun hc => by
          rcases h1.mp hc with h | h
          · exact he_not_outer.1 h
          · exact he_not_outer.2 h
        exact zmod2_eq_zero_of_ne_one hne1
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd, hfull0, hnoCyc, add_zero]
    have hbf0 : bInd f0 = 0 := by simp [bInd, faceIndicator, hf0S]
    intro f hvf
    have hbf := VoronoiFaceCoefficients.incident_faces_zero_of_one_zero D.normalizedCover
      bInd v hb_zero f0 hvf0 hbf0 f hvf
    by_contra hnot
    simp [bInd, faceIndicator, hnot] at hbf
  have hMid_in : ∀ t : Fin (r - 1), ∀ f : D.Face,
      D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S := by
    intro t
    let idx := ownerStep D (t.val + 1) a
    let v := D.boundary.owner idx
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hve
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd]
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      by_cases hOut : e = edgeOfAdjacent (boundary_next_adjacent D idx) ∨
          e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
      · rcases hOut with rfl | rfl
        · have h1 : edgeCoefficient (faceIndicator D S) (edgeOfAdjacent (boundary_next_adjacent D idx)) = 1 := by
            rw [hBnd_unique idx]; simp only [faceIndicator, idx, hArc_in ⟨t.val + 1, by omega⟩, ↓reduceIte]
          have h2 : edgeCoefficient (faceIndicator D Finset.univ) (edgeOfAdjacent (boundary_next_adjacent D idx)) = 1 := by
            have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ
              (edgeOfAdjacent (boundary_next_adjacent D idx)) (boundary_next_adjacent D idx).1 rfl).1
            rw [hfull] at hu
            exact hu.mpr (Or.inl (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩))
          rw [h1, h2]; decide
        · have h1 : edgeCoefficient (faceIndicator D S)
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) = 1 := by
            rw [hBnd_unique]; simp [faceIndicator, hArc_in ⟨t.val, by omega⟩]
          have h2 : edgeCoefficient (faceIndicator D Finset.univ)
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) = 1 := by
            have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)))
              (boundary_next_adjacent D (ownerStep D t.val a)).1 rfl).1
            rw [hfull] at hu
            exact hu.mpr (Or.inl (Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩))
          rw [h1, h2]; decide
      · push Not at hOut
        have hnot_cyc : ¬ (e = edgeOfAdjacent hadj ∨
            ∃ s : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a))) := by
          rintro (rfl | ⟨s, rfl⟩)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with h | h
            · have := D.owner_injective h
              have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a 0 := by
                rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact this
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
              omega
            · have := D.owner_injective h
              have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a r := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact this
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
              omega
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with h | h
            · have heq := D.owner_injective h
              have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a s.val := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact heq
              have hs_eq : s.val = t.val + 1 :=
                ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh).symm
              exact hOut.1 (Subtype.ext (by
                change ({D.boundary.owner (ownerStep D s.val a),
                  D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) = _
                dsimp [idx]; rw [hs_eq]; rfl))
            · have heq := D.owner_injective h
              have hstep : D.boundary.next (ownerStep D s.val a) = ownerStep D (s.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next s.val a).symm
              rw [hstep] at heq
              have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a (s.val + 1) := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact heq
              have hs_eq : s.val = t.val := by
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
                omega
              exact hOut.2 (Subtype.ext (by
                change ({D.boundary.owner (ownerStep D s.val a),
                  D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset _) = _
                rw [hs_eq]; rfl))
        have hS0 : edgeCoefficient (faceIndicator D S) e = 0 := by
          rw [hCoeff_eval e, ite_eq_right hnot_cyc]
        have hnot_outer : (e.src, e.dst) ∉ outerEdges D.boundary ∧
            (e.dst, e.src) ∉ outerEdges D.boundary := by
          have haux : ∀ j : Fin D.B, e.val ≠ {D.boundary.owner j, D.boundary.owner (D.boundary.next j)} := by
            intro j hval
            have hvj : v ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) := by
              rw [← hval]; exact hve
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
            rcases hvj with h | h
            · have hj : j = idx := (D.owner_injective h).symm
              exact hOut.1 (Subtype.ext (by rw [hval, hj]; rfl))
            · have hj : D.boundary.next j = idx := (D.owner_injective h).symm
              have hstep : D.boundary.next (ownerStep D t.val a) = idx :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              have hj2 : j = ownerStep D t.val a := D.boundary.next_injective (hj.trans hstep.symm)
              exact hOut.2 (Subtype.ext (by rw [hval, hj2]; rfl))
          constructor <;> intro hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          · apply haux j
            have h1 : e.src = D.boundary.owner j := (congrArg Prod.fst hj).symm
            have h2 : e.dst = D.boundary.owner (D.boundary.next j) := (congrArg Prod.snd hj).symm
            rw [e.val_eq, h1, h2]
          · apply haux j
            have h1 : e.dst = D.boundary.owner j := (congrArg Prod.fst hj).symm
            have h2 : e.src = D.boundary.owner (D.boundary.next j) := (congrArg Prod.snd hj).symm
            rw [e.val_eq, Finset.pair_comm, h1, h2]
        have hU0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
          have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
          rw [hfull] at hu
          have hne1 : edgeCoefficient (faceIndicator D Finset.univ) e ≠ 1 := fun hc => by
            rcases hu.mp hc with h | h
            · exact hnot_outer.1 h
            · exact hnot_outer.2 h
          exact zmod2_eq_zero_of_ne_one hne1
        rw [hU0, hS0, add_zero]
    intro f hvf
    have hbf := VoronoiFaceCoefficients.boundary_site_faces_zero D.normalizedCover
      bInd v (D.boundary.owner_boundary idx) hb_zero f hvf
    by_contra hnot
    simp [bInd, faceIndicator, hnot] at hbf
  -- Rank lower bound `r + 1 + 2 * I.card ≤ S.card + 2`
  let E_rim : Finset (Edge D.center) := Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hadjW t))
  have hRank : V_rim.card + 2 * I.card ≤ S.card + 2 := by
    refine cap_face_count_ge D S V_rim I E_rim ?_ ?_ ?_ hRim_no_other_bnd hI_closed ?_ ?_
    · rw [Finset.disjoint_left]; intro z hzR hzI
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzR
      exact (mem_interiorSites_iff D _).mp (Finset.mem_filter.mp hzI).1 (D.boundary.owner_boundary _)
    · exact ⟨w ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    · rw [Finset.card_image_of_injective _ hWalkEdge_inj, Finset.card_image_of_injective _ hwInj]
    · intro e
      rw [← (edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).2.1,
        edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
      simp only [E_rim, Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
      · rw [ite_eq_left hex]
        exact ⟨fun _ => rfl, fun _ => by obtain ⟨t, rfl⟩ := hex; exact ⟨t, rfl⟩⟩
      · rw [ite_eq_right hex]
        exact ⟨fun ⟨t, ht⟩ => (hex ⟨t, ht.symm⟩).elim, fun h => absurd h (by decide)⟩
    · intro x hx u hu v hv
      obtain ⟨tu, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨tv, _, rfl⟩ := Finset.mem_image.mp hv
      have hstep_x (t : Fin L) : x (w t) = x (w (finRotate L t)) := by
        let e := edgeOfAdjacent (hadjW t)
        have he : e ∈ E_rim := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have h1 := hx e he
        have hmem : ∀ z, z = e.src ∨ z = e.dst ↔ z = w t ∨ z = w (finRotate L t) := by
          intro z; rw [← e.mem_iff]; simp [e, edgeOfAdjacent]
        rcases (hmem e.src).mp (Or.inl rfl) with ha | ha <;>
          rcases (hmem e.dst).mp (Or.inr rfl) with hb | hb
        · exact (e.src_ne_dst (ha.trans hb.symm)).elim
        · rw [← ha, ← hb]; exact h1
        · rw [← ha, ← hb]; exact h1.symm
        · exact (e.src_ne_dst (ha.trans hb.symm)).elim
      have hiter_x (m : ℕ) : x (w ⟨0, by omega⟩) = x (w ((finRotate L)^[m] ⟨0, by omega⟩)) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_x _)
      have hreach (t : Fin L) : (finRotate L)^[t.val] ⟨0, by omega⟩ = t := by
        have hval (m : ℕ) : ((finRotate L)^[m] ⟨0, by omega⟩).val = m % L := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', finRotate_val,
              ih, Nat.mod_add_mod]
        apply Fin.ext; rw [hval t.val, Nat.mod_eq_of_lt t.isLt]
      rw [← hreach tu, ← hreach tv, ← hiter_x tu.val, ← hiter_x tv.val]
  have hVcard : V_rim.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hwInj]; simp [L]
  rw [hVcard] at hRank
  exact ⟨S, hRim_no_other_bnd, hI_closed, hArc_in, hOut_not, hMid_in, hDir, hRank, hCoeff_eval⟩

/-- Universal multi-step CCW boundary polar-angle identities for EVERY step count `r: ℕ`,
with no upper bound on `r`. -/
theorem chain_polar_dot_cross {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (k : Fin D.B) (r : ℕ) :
    let p := scaledCenter D (D.boundary.owner k)
    let q := scaledCenter D (D.boundary.owner (ownerStep D r k))
    dot p q = length p * length q * Real.cos (chainPolarSpan D r k) ∧
    cross p q = length p * length q * Real.sin (chainPolarSpan D r k) := by
  have hB4 := lemma_B4_ccw_order D hU
  let pts : ℕ → Point := fun t => scaledCenter D (D.boundary.owner (ownerStep D t k))
  have hstep_next (t : ℕ) : ownerStep D (t + 1) k = D.boundary.next (ownerStep D t k) :=
    Function.iterate_succ_apply' D.boundary.next t k
  have hlen_pos (t : ℕ) : 0 < length (pts t) := scaled_owner_length_pos D hU (ownerStep D t k)
  induction r with
  | zero =>
    change dot (pts 0) (pts 0) = length (pts 0) * length (pts 0) * Real.cos (chainPolarSpan D 0 k) ∧
      cross (pts 0) (pts 0) = length (pts 0) * length (pts 0) * Real.sin (chainPolarSpan D 0 k)
    have h0 : chainPolarSpan D 0 k = 0 := by simp [chainPolarSpan]
    rw [h0, Real.cos_zero, Real.sin_zero]
    constructor
    · have hds : dot (pts 0) (pts 0) = sqNorm (pts 0) := by dsimp [dot, sqNorm]; ring
      rw [hds, ← length_sq, pow_two]; ring
    · dsimp [cross]; ring
  | succ m ih =>
    obtain ⟨hdot_m, hcross_m⟩ := ih
    change dot (pts 0) (pts m) = length (pts 0) * length (pts m) * Real.cos (chainPolarSpan D m k) at hdot_m
    change cross (pts 0) (pts m) = length (pts 0) * length (pts m) * Real.sin (chainPolarSpan D m k) at hcross_m
    have hsplit : chainPolarSpan D (m + 1) k =
        chainPolarSpan D m k + scaledPolarGap D (ownerStep D m k) := by
      unfold chainPolarSpan; exact Fin.sum_univ_castSucc _
    have hcr_step : 0 < cross (pts m) (pts (m + 1)) := by
      dsimp [pts]; rw [hstep_next m]; exact hB4.2.1 _
    have hang_step : angle (pts m) (pts (m + 1)) = scaledPolarGap D (ownerStep D m k) := by
      dsimp [pts, scaledPolarGap, Geometry.Basic.SignedAngle.value]
      rw [hstep_next m]
      have hc := hB4.2.1 (ownerStep D m k)
      rw [ite_eq_left hc.le]
    have hdot_step : dot (pts m) (pts (m + 1)) =
        length (pts m) * length (pts (m + 1)) * Real.cos (scaledPolarGap D (ownerStep D m k)) := by
      rw [← hang_step]; exact gram (pts m) (pts (m + 1))
    have hcross_step : cross (pts m) (pts (m + 1)) =
        length (pts m) * length (pts (m + 1)) * Real.sin (scaledPolarGap D (ownerStep D m k)) := by
      rw [← hang_step]; exact cross_eq_of_nonneg hcr_step.le
    have hsq_m : sqNorm (pts m) = length (pts m) ^ 2 := (length_sq (pts m)).symm
    have hne_m : length (pts m) ^ 2 ≠ 0 := pow_ne_zero 2 (hlen_pos m).ne'
    have hlag_dot : dot (pts 0) (pts (m + 1)) * sqNorm (pts m) =
        dot (pts 0) (pts m) * dot (pts m) (pts (m + 1)) -
        cross (pts 0) (pts m) * cross (pts m) (pts (m + 1)) := by
      dsimp [dot, cross, sqNorm]; ring
    have hlag_cross : cross (pts 0) (pts (m + 1)) * sqNorm (pts m) =
        cross (pts 0) (pts m) * dot (pts m) (pts (m + 1)) +
        dot (pts 0) (pts m) * cross (pts m) (pts (m + 1)) := by
      dsimp [dot, cross, sqNorm]; ring
    change dot (pts 0) (pts (m + 1)) =
        length (pts 0) * length (pts (m + 1)) * Real.cos (chainPolarSpan D (m + 1) k) ∧
      cross (pts 0) (pts (m + 1)) =
        length (pts 0) * length (pts (m + 1)) * Real.sin (chainPolarSpan D (m + 1) k)
    rw [hsplit, Real.cos_add, Real.sin_add]
    constructor
    · refine mul_right_cancel₀ hne_m ?_
      rw [← hsq_m, hlag_dot, hdot_m, hcross_m, hdot_step, hcross_step, hsq_m]; ring
    · refine mul_right_cancel₀ hne_m ?_
      rw [← hsq_m, hlag_cross, hdot_m, hcross_m, hdot_step, hcross_step, hsq_m]; ring

/-- Complementary CCW boundary polar-angle spans sum to `2 π`. -/
theorem chain_polar_sum_compl {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (a : Fin D.B) {r : ℕ} (hr : r ≤ D.B) :
    chainPolarSpan D r a + chainPolarSpan D (D.B - r) (ownerStep D r a) = 2 * Real.pi := by
  have h2pi := (lemma_B4_ccw_order D hU).2.2.2
  let arc1 : Finset (Fin D.B) := Finset.univ.image (fun t : Fin r => ownerStep D t.val a)
  let arc2 : Finset (Fin D.B) :=
    Finset.univ.image (fun t : Fin (D.B - r) => ownerStep D t.val (ownerStep D r a))
  have hdisj : Disjoint arc1 arc2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hk1
    obtain ⟨t2, _, hEq⟩ := Finset.mem_image.mp hk2
    rw [ownerStep_add] at hEq
    have hsh : boundaryShift D a (r + t2.val) = boundaryShift D a t1.val := by
      rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact hEq
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
    omega
  have hunion : arc1 ∪ arc2 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (ownerStep_injOn D a hr),
      Finset.card_image_of_injective _ (ownerStep_injOn D (ownerStep D r a) (by omega))]
    simp; omega
  have hsum1 : (∑ k ∈ arc1, scaledPolarGap D k) = chainPolarSpan D r a := by
    rw [Finset.sum_image (fun x _ y _ h => ownerStep_injOn D a hr h)]; rfl
  have hsum2 : (∑ k ∈ arc2, scaledPolarGap D k) = chainPolarSpan D (D.B - r) (ownerStep D r a) := by
    rw [Finset.sum_image (fun x _ y _ h => ownerStep_injOn D (ownerStep D r a) (by omega) h)]; rfl
  rw [← hsum1, ← hsum2, ← Finset.sum_union hdisj, hunion, h2pi]

/-- Universal angle formula for ANY two boundary owners `O_a` and `O_{a+r}` (`r ≤ D.B`):
their undirected angle equals `min (chainPolarSpan D r a) (chainPolarSpan D (D.B - r) (ownerStep D r a))`. -/
theorem angle_eq_min_chainPolarSpan {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (a : Fin D.B) {r : ℕ} (hrB : r ≤ D.B) :
    angle (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D r a))) =
    min (chainPolarSpan D r a) (chainPolarSpan D (D.B - r) (ownerStep D r a)) := by
  let p := scaledCenter D (D.boundary.owner a)
  let q := scaledCenter D (D.boundary.owner (ownerStep D r a))
  set S1 := chainPolarSpan D r a
  set S2 := chainPolarSpan D (D.B - r) (ownerStep D r a)
  have hsum : S1 + S2 = 2 * Real.pi := chain_polar_sum_compl D hU a hrB
  have hgap_nn (k : Fin D.B) : 0 ≤ scaledPolarGap D k :=
    (abs_nonneg _).trans (lemma_B3_scaled D hU k).1
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun t _ => hgap_nn _
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun t _ => hgap_nn _
  have hdot := (chain_polar_dot_cross D hU a r).1
  have hgram := gram p q
  have hlen_pos : 0 < length p * length q :=
    mul_pos (scaled_owner_length_pos D hU a) (scaled_owner_length_pos D hU (ownerStep D r a))
  have hcos : Real.cos (angle p q) = Real.cos S1 := by
    exact mul_left_cancel₀ hlen_pos.ne' (hgram.symm.trans hdot)
  have hcos_min : Real.cos (min S1 S2) = Real.cos S1 := by
    by_cases hle : S1 ≤ S2
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), show S2 = 2 * Real.pi - S1 by linarith,
        Real.cos_two_pi_sub]
  have hmin_mem : min S1 S2 ∈ Set.Icc 0 Real.pi := by
    refine ⟨le_min hS1_nn hS2_nn, ?_⟩
    by_cases hle : S1 ≤ S2
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right (le_of_not_ge hle)]; linarith
  exact Real.injOn_cos (angle_mem_Icc p q) hmin_mem (hcos.trans hcos_min.symm)

/-- Every non-consecutive `OO` Voronoi chord has short cyclic span `≤ D.B - 14 ≤ 5`. -/
theorem oo_chord_short_span_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {r : ℕ} (hr1 : 1 ≤ r) (hrB : r < D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a))) :
    min r (D.B - r) ≤ D.B - 14 := by
  set S1 := chainPolarSpan D r a
  set S2 := chainPolarSpan D (D.B - r) (ownerStep D r a)
  have hsum : S1 + S2 = 2 * Real.pi := chain_polar_sum_compl D hT.1 a (le_of_lt hrB)
  have hang_eq : angle (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D r a))) = min S1 S2 :=
    angle_eq_min_chainPolarSpan D hT.1 a (le_of_lt hrB)
  have hd_le : min S1 S2 ≤ 2 * Real.arcsin (1 / M0) := by
    rw [← hang_eq]; exact oo_chord_angle_le D hT.1 hadj
  have hcap13 := span_angle_caps_u30.1
  have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
  have hS_upper (m : ℕ) (k : Fin D.B) :
      chainPolarSpan D m k ≤ (m : ℝ) * (2 * Real.arcsin upperRadius) := by
    calc chainPolarSpan D m k
        ≤ ∑ _t : Fin m, 2 * Real.arcsin upperRadius :=
            Finset.sum_le_sum fun t _ => scaledPolarGap_le_two_arcsin_upperRadius D hT.1 _
      _ = (m : ℝ) * (2 * Real.arcsin upperRadius) := by simp
  by_cases hle : S1 ≤ S2
  · rw [min_eq_left hle] at hd_le
    have hS2_up : S2 ≤ ((D.B - r : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := hS_upper _ _
    have hge14 : 14 ≤ D.B - r := by
      by_contra hlt; push Not at hlt
      have h13 : ((D.B - r : ℕ) : ℝ) ≤ 13 := by exact_mod_cast (show D.B - r ≤ 13 by omega)
      nlinarith
    omega
  · rw [min_eq_right (le_of_not_ge hle)] at hd_le
    have hS1_up : S1 ≤ (r : ℝ) * (2 * Real.arcsin upperRadius) := hS_upper _ _
    have hge14 : 14 ≤ r := by
      by_contra hlt; push Not at hlt
      have h13 : (r : ℝ) ≤ 13 := by exact_mod_cast (show r ≤ 13 by omega)
      nlinarith
    omega

/-- **Unconditional `OO`-Chord Empty-Interior Theorem**:
for ANY strict `30`-disk competitor `D` with `ResidualTarget D` (no cleanliness
assumption!) and ANY non-consecutive `OO` chord of short span `2 ≤ r ≤ D.B - 14`,
its cap encloses no interior sites (`∀ f ∈ S, f.val ⊆ BoundarySites D`). -/
theorem oo_chord_insideSites_empty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {r : ℕ} (hr2 : 2 ≤ r) (hr14 : r + 14 ≤ D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a))) :
    ∃ S : Finset D.Face,
      (∀ f ∈ S, f.val ⊆ BoundarySites D) ∧
      (∀ t : Fin r, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - r), boundaryEdgeFace D (ownerStep D (r + t.val) a) ∉ S) ∧
      (∀ t : Fin (r - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin r)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D r a), D.boundary.owner a)} ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj ∨
            ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  have hB_range : D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> omega
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> omega
  obtain ⟨S, hSub, hICl, hArcIn, hOutNot, hMidIn, hDir, hRank, hCoeff⟩ :=
    oo_chord_cap_structure D a hr2 (by omega) hadj
  -- Show `I = ∅`
  have hI_empty : D.interiorSites.filter (fun v => ∃ f ∈ S, v ∈ f.val) = ∅ := by
    by_cases hr2eq : r = 2
    · -- For `r = 2`, `{O_a, O_{a+1}, O_{a+2}}` is an actual 3-cycle ⇒ single face `fEar`,
      -- whose boundary equals `capChain`, so `S = {fEar}` and `I = ∅`.
      subst hr2eq
      have h1 : VoronoiAdjacent D.center (D.boundary.owner a)
          (D.boundary.owner (D.boundary.next a)) := boundary_next_adjacent D a
      have h2 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next a))
          (D.boundary.owner (ownerStep D 2 a)) := boundary_next_adjacent D (D.boundary.next a)
      have h3 : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D 2 a))
          (D.boundary.owner a) :=
        ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
      obtain ⟨fEar, hfEarVal⟩ := three_cycle_is_face D h1 h2 h3
      have hS_eq : S = {fEar} := by
        have hEqCoeff : faceIndicator D S = faceIndicator D {fEar} := by
          have hfill1 : (∑ f, faceIndicator D S f • faceBoundary f) =
              ∑ f, faceIndicator D {fEar} f • faceBoundary f := by
            funext e
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            change edgeCoefficient (faceIndicator D S) e = edgeCoefficient (faceIndicator D {fEar}) e
            rw [hCoeff e, edgeCoefficient_eq_filter]
            have hfEq : (Finset.univ.filter (fun f => touch f e)).filter (fun f => f = fEar) =
                if touch fEar e then {fEar} else ∅ := by
              ext f
              by_cases ht : touch fEar e
              · rw [ite_eq_left ht]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
              · rw [ite_eq_right ht]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, not_and]
                intro h1 h2; exact ht (h2 ▸ h1)
            have hRHS : (∑ f ∈ Finset.univ.filter (fun f => touch f e),
                faceIndicator D {fEar} f) = if touch fEar e then 1 else 0 := by
              have : (∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D {fEar} f) =
                  ∑ f ∈ (Finset.univ.filter (fun f => touch f e)).filter (fun f => f = fEar), (1 : ZMod 2) := by
                symm; rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun f _ => ?_
                simp [faceIndicator]
              rw [this, hfEq]
              by_cases ht : touch fEar e <;> simp [ht]
            rw [hRHS]
            have htouch_iff : touch fEar e ↔
                e = edgeOfAdjacent hadj ∨
                ∃ t : Fin 2, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := by
              have hne1 := h1.1; have hne2 := h2.1; have hne3 := h3.1
              constructor
              · intro ht
                have hs := (touch_iff fEar e).mp ht
                rw [hfEarVal] at hs
                simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                rcases hs.1 with hA | hA | hA <;> rcases hs.2 with hB | hB | hB
                · exact (e.src_ne_dst (hA.trans hB.symm)).elim
                · right; refine ⟨0, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent, ownerStep]
                · left; apply Subtype.ext; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent]
                · right; refine ⟨0, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent, ownerStep]
                · exact (e.src_ne_dst (hA.trans hB.symm)).elim
                · right; refine ⟨1, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent, ownerStep]
                · left; apply Subtype.ext; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent]
                · right; refine ⟨1, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent, ownerStep]
                · exact (e.src_ne_dst (hA.trans hB.symm)).elim
              · rintro (rfl | ⟨t, rfl⟩)
                · simp [touch, edgeOfAdjacent, hfEarVal]
                · fin_cases t <;> simp [touch, edgeOfAdjacent, hfEarVal, ownerStep]
            by_cases ht : touch fEar e
            · rw [ite_eq_left ht, ite_eq_left (htouch_iff.mp ht)]
            · rw [ite_eq_right ht, ite_eq_right (mt htouch_iff.mpr ht)]
          have hlin := Fintype.linearIndependent_iff.mp
            (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)
            (fun f => faceIndicator D S f - faceIndicator D {fEar} f) (by
              funext e
              have h1 := congrFun hfill1 e
              simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
                Finset.sum_sub_distrib] at h1 ⊢
              rw [h1, sub_self])
          funext f; exact sub_eq_zero.mp (hlin f)
        ext f
        have := congrFun hEqCoeff f
        simp only [Finset.mem_singleton]
        by_cases h1 : f ∈ S <;> by_cases h2 : f = fEar
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · simp only [faceIndicator, Finset.mem_singleton, h1, h2, ↓reduceIte] at this
          exact absurd this one_ne_zero
        · subst h2
          simp only [faceIndicator, Finset.mem_singleton, h1, ↓reduceIte] at this
          exact absurd this zero_ne_one
        · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvInt, f, hfS, hvf⟩ := Finset.mem_filter.mp hv
      rw [hS_eq, Finset.mem_singleton] at hfS
      rw [hfS, hfEarVal] at hvf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
      rcases hvf with rfl | rfl | rfl <;>
        exact (mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)
    · -- `3 ≤ r ≤ D.B - 14`, so `D.B ∈ {17, 18, 19}`! Refute `I.Nonempty` via `ooChordRowsU30`.
      by_contra hne
      have hI_pos : 1 ≤ (D.interiorSites.filter (fun v => ∃ f ∈ S, v ∈ f.val)).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hRank' : r + 1 + 2 * (D.interiorSites.filter (fun v => ∃ f ∈ S, v ∈ f.val)).card ≤
          S.card + 2 := by convert hRank
      have hS_ge : r + 1 ≤ S.card := by omega
      have hF_euler := face_count_euler D
      have hm_le : D.m ≤ 30 := D.within_budget
      have hOut_card : (Finset.univ \ S).card ≤ 57 - D.B - r := by
        have htot : (Finset.univ : Finset D.Face).card = D.faces.card := Fintype.card_coe D.faces
        have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [htot] at hsub; omega
      have hr3 : 3 ≤ r := by omega
      have hB17 : D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by omega
      -- Select the exact certified row `(D.B - 3, 54 - D.B, d0N) ∈ ooChordRowsU30`
      have hRow : ∃ d0N : Int, (D.B - 3, 54 - D.B, d0N) ∈ ooChordRowsU30 := by
        rcases hB17 with h | h | h <;> rw [h]
        · exact ⟨40793, by simp [ooChordRowsU30]⟩
        · exact ⟨38175, by simp [ooChordRowsU30]⟩
        · exact ⟨35628, by simp [ooChordRowsU30]⟩
      obtain ⟨d0N, hRowMem⟩ := hRow
      obtain ⟨C, slope, G, hC_nonpos, hsl_pos, hTan, hG_le, hBudget⟩ := ooChordRow_sound hRowMem
      -- Evaluate `outsideFaces_scaled_area_eq`
      have hAreaEq := outsideFaces_scaled_area_eq D S
      have hAreaUp : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) ≤
          ((Finset.univ \ S).card : ℝ) * A0 := by
        calc _ ≤ ∑ _f ∈ Finset.univ \ S, A0 :=
                Finset.sum_le_sum fun f _ => scaledFaceArea_div_U_sq_le_A0 D hT.1 f
          _ = ((Finset.univ \ S).card : ℝ) * A0 := by simp
      let arcBnd : Finset (Fin D.B) := Finset.univ.image (fun t : Fin r => ownerStep D t.val a)
      let outBnd : Finset (Fin D.B) := Finset.univ \ arcBnd
      have hArc_card : arcBnd.card = r := by
        rw [Finset.card_image_of_injective _ (ownerStep_injOn D a (by omega))]; simp
      have hOutBnd_card : outBnd.card = D.B - r := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcBnd)
        simp only [Finset.card_univ, Fintype.card_fin, hArc_card] at h; dsimp [outBnd]; omega
      -- Split `directedBoundaryOf D S` into `arc` and `{chord}`
      have hChordNotArc : (D.boundary.owner (ownerStep D r a), D.boundary.owner a) ∉
          (Finset.univ : Finset (Fin r)).image (fun t =>
            (D.boundary.owner (ownerStep D t.val a),
             D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := by
        intro hm
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
        have h1 := D.owner_injective (congrArg Prod.fst ht)
        have hsh : boundaryShift D a t.val = boundaryShift D a r := by
          rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h1
        have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
        omega
      have hArcCross :
          (∑ e ∈ (Finset.univ : Finset (Fin r)).image (fun t =>
              (D.boundary.owner (ownerStep D t.val a),
               D.boundary.owner (D.boundary.next (ownerStep D t.val a)))),
            cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
          ∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2 := by
        have hinj1 : Function.Injective (fun t : Fin r =>
            (D.boundary.owner (ownerStep D t.val a),
             D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := fun x y h =>
          ownerStep_injOn D a (by omega) (D.owner_injective (congrArg Prod.fst h))
        rw [Finset.sum_image (fun x _ y _ h => hinj1 h),
          Finset.sum_image (fun x _ y _ h => ownerStep_injOn D a (by omega) h)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
      have hDirCross :
          (∑ e ∈ directedBoundaryOf D S,
            cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
          (∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2) -
            cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D r a))) / (2 * upperRadius ^ 2) := by
        rw [hDir, Finset.sum_union (Finset.disjoint_singleton_right.mpr hChordNotArc),
          hArcCross, Finset.sum_singleton]
        have hsw : cross (scaledCenter D (D.boundary.owner (ownerStep D r a)))
            (scaledCenter D (D.boundary.owner a)) =
            -cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D r a))) := by
          dsimp [cross]; ring
        rw [hsw]; ring
      have hOutSectors :
          (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) -
            (∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2) =
          ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 := by
        have hpart : (Finset.univ : Finset (Fin D.B)) = outBnd ∪ arcBnd :=
          (Finset.sdiff_union_of_subset (Finset.subset_univ arcBnd)).symm
        conv_lhs => rw [hpart, Finset.sum_union disjoint_sdiff_self_left]
        ring
      have hAreaLo_eq : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) =
          (∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2) +
            cross (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D r a))) / (2 * upperRadius ^ 2) := by
        rw [hAreaEq, hDirCross]; linarith
      -- Lower bound the `D.B - r` outer sectors via `threeEdgeH` + tangent
      have hOutLo : (outBnd.card : ℝ) * C + slope * (∑ k ∈ outBnd, scaledPolarGap D k) ≤
          ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 := by
        calc
          (outBnd.card : ℝ) * C + slope * (∑ k ∈ outBnd, scaledPolarGap D k)
              = ∑ k ∈ outBnd, (C + slope * scaledPolarGap D k) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ ∑ k ∈ outBnd, threeEdgeH upperRadius (scaledPolarGap D k) := by
                  refine Finset.sum_le_sum fun k _ => hTan _
                    ((abs_nonneg _).trans (lemma_B3_scaled D hT.1 k).1)
                    (scaledPolarGap_le_two_arcsin_upperRadius D hT.1 k)
          _ ≤ ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 :=
                  Finset.sum_le_sum fun k _ => threeEdgeH_le_scaledSectorArea D hT.1 k
      -- Polar-angle sum over `outBnd` equals `2 π - chainPolarSpan D r a`
      have hch := chain_polar_span_eq_le_seven D hT.1 a (r := r) (by omega) (by omega)
      have hAngle_eq : (∑ k ∈ outBnd, scaledPolarGap D k) =
          2 * Real.pi - angle (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D r a))) := by
        have htot2pi := (lemma_B4_ccw_order D hT.1).2.2
        have hpart : (Finset.univ : Finset (Fin D.B)) = outBnd ∪ arcBnd :=
          (Finset.sdiff_union_of_subset (Finset.subset_univ arcBnd)).symm
        have harc_sum : (∑ k ∈ arcBnd, scaledPolarGap D k) =
            angle (scaledCenter D (D.boundary.owner a))
              (scaledCenter D (D.boundary.owner (ownerStep D r a))) := by
          rw [Finset.sum_image (fun x _ y _ h => ownerStep_injOn D a (by omega) h)]
          exact hch.2.2.symm
        rw [hpart, Finset.sum_union disjoint_sdiff_self_left, harc_sum] at htot2pi
        linarith
      -- Lower bound the chord triangle area `(1/2) sA sB sin d ≥ (1/2) M0^2 sin d`
      set d := angle (scaledCenter D (D.boundary.owner a))
        (scaledCenter D (D.boundary.owner (ownerStep D r a)))
      have hd_nn : 0 ≤ d := (angle_mem_Icc _ _).1
      have hd_le : d ≤ 2 * Real.arcsin (1 / M0) := oo_chord_angle_le D hT.1 hadj
      have hChordLo : (1 / 2) * M0 ^ 2 * Real.sin d ≤
          cross (scaledCenter D (D.boundary.owner a))
            (scaledCenter D (D.boundary.owner (ownerStep D r a))) / (2 * upperRadius ^ 2) := by
        rw [cross_eq_of_nonneg hch.1.le]
        have hsA := (lemma_B1_radial_band D hT.1 a).1
        have hsB := (lemma_B1_radial_band D hT.1 (ownerStep D r a)).1
        have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
        have hprod : M0 ^ 2 ≤ scaledNormRadius D (D.boundary.owner a) *
            scaledNormRadius D (D.boundary.owner (ownerStep D r a)) := by nlinarith
        have hsin_nn : 0 ≤ Real.sin d :=
          Real.sin_nonneg_of_nonneg_of_le_pi hd_nn (by linarith [hd_le, span_angle_caps_u30.2.2.2.2, Real.pi_pos])
        have heq : length (scaledCenter D (D.boundary.owner a)) *
            length (scaledCenter D (D.boundary.owner (ownerStep D r a))) * Real.sin d /
              (2 * upperRadius ^ 2) =
            (1 / 2) * (scaledNormRadius D (D.boundary.owner a) *
              scaledNormRadius D (D.boundary.owner (ownerStep D r a))) * Real.sin d := by
          unfold scaledNormRadius; field_simp [upperRadius_pos.ne']
        rw [heq]; nlinarith
      have hG_app := hG_le d hd_nn hd_le
      -- Monotonicity in `k = r - 3 ≥ 0`: `C ≤ 0, A0 > 0`
      have hMono : ((D.B - 3 : ℕ) : ℝ) * C - ((54 - D.B : ℕ) : ℝ) * A0 ≤
          ((D.B - r : ℕ) : ℝ) * C - ((Finset.univ \ S).card : ℝ) * A0 := by
        have h1 : ((D.B - r : ℕ) : ℝ) + ((r - 3 : ℕ) : ℝ) = ((D.B - 3 : ℕ) : ℝ) := by
          exact_mod_cast (show D.B - r + (r - 3) = D.B - 3 by omega)
        have h2 : ((Finset.univ \ S).card : ℝ) + ((r - 3 : ℕ) : ℝ) ≤ ((54 - D.B : ℕ) : ℝ) := by
          exact_mod_cast (show (Finset.univ \ S).card + (r - 3) ≤ 54 - D.B by omega)
        have hk_nn : (0 : ℝ) ≤ ((r - 3 : ℕ) : ℝ) := Nat.cast_nonneg _
        have ha0 := A0_pos
        nlinarith
      rw [hOutBnd_card, hAngle_eq] at hOutLo
      nlinarith
  refine ⟨S, ?_, hArcIn, hOutNot, hMidIn, hDir, hCoeff⟩
  intro f hfS v hvf
  rcases Finset.mem_union.mp (hSub f hfS hvf) with hvR | hvI
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvR
    exact D.boundary.owner_boundary _
  · rw [hI_empty] at hvI; exact (Finset.notMem_empty v hvI).elim

/-- **Clean-Boundary Zero-Chord Theorem**:
whenever `oooBoundaryEdges D = ∅`, `D` has no non-consecutive `OO` Voronoi chords. -/
theorem no_oo_chord_of_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hClean : oooBoundaryEdges D = ∅) {a b : Fin D.B}
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b)) :
    b = D.boundary.next a ∨ a = D.boundary.next b := by
  by_contra hnot
  push Not at hnot
  have hne : a ≠ b := fun h => hadj.1 (congrArg D.boundary.owner h)
  let r := (b.val + D.B - a.val) % D.B
  have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r a = b := by
    apply Fin.ext; rw [ownerStep_val]
    have ha := a.isLt; have hb := b.isLt
    dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := by
    intro h0; rw [h0] at hstep_r; exact hne hstep_r
  have hr_ne1 : r ≠ 1 := by
    intro h1; rw [h1] at hstep_r; exact hnot.1 hstep_r.symm
  have hr_neB1 : r ≠ D.B - 1 := by
    intro hB1
    apply hnot.2
    have hnext : D.boundary.next b = ownerStep D D.B a := by
      rw [← hstep_r, hB1]
      have hs := (Function.iterate_succ_apply' D.boundary.next (D.B - 1) a).symm
      rwa [show (D.B - 1).succ = D.B by omega] at hs
    rw [hnext]; apply Fin.ext
    rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hadj_r : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a)) := by
    rwa [hstep_r]
  have hsp := oo_chord_short_span_le D hT a (by omega) hr_lt hadj_r
  by_cases hle : r ≤ D.B - r
  · have hr14 : r + 14 ≤ D.B := by omega
    obtain ⟨S, hPure, hArcIn, _, _, _, _⟩ :=
      oo_chord_insideSites_empty D hT a (by omega) hr14 hadj_r
    have hf0 : boundaryEdgeFace D a ∈ S := hArcIn ⟨0, by omega⟩
    have hapex : boundaryEdgeApex D a ∈ BoundarySites D :=
      hPure _ hf0 (boundaryEdgeApex_spec D a).1
    have hmem : a ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hapex⟩
    rw [hClean] at hmem; exact Finset.notMem_empty a hmem
  · let r' := D.B - r
    have hr'14 : r' + 14 ≤ D.B := by omega
    have hstep_r' : ownerStep D r' b = a := by
      rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
      apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    have hadj' : VoronoiAdjacent D.center (D.boundary.owner b)
        (D.boundary.owner (ownerStep D r' b)) := by
      rw [hstep_r']
      exact ⟨hadj.1.symm, hadj.2.choose, hadj.2.choose_spec.2, hadj.2.choose_spec.1⟩
    obtain ⟨S, hPure, hArcIn, _, _, _, _⟩ :=
      oo_chord_insideSites_empty D hT b (by omega) hr'14 hadj'
    have hf0 : boundaryEdgeFace D b ∈ S := hArcIn ⟨0, by omega⟩
    have hapex : boundaryEdgeApex D b ∈ BoundarySites D :=
      hPure _ hf0 (boundaryEdgeApex_spec D b).1
    have hmem : b ∈ oooBoundaryEdges D := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hapex⟩
    rw [hClean] at hmem; exact Finset.notMem_empty b hmem

/-- **Unconditional Interior Graph Connectivity Theorem**:
for EVERY strict `30`-disk competitor `D` with `ResidualTarget D` (even with
`e_1, e_2, a ≥ 1`), the induced Voronoi graph on `D.interiorSites` is connected. -/
theorem interior_graph_connected (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (u v : InteriorVertex D.center) :
    Relation.ReflTransGen (adj D.center) u v := by
  by_contra hnot
  have hmem_int (x : Fin D.m) :
      x ∈ D.interiorSites ↔
        x ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [interiorSites_eq D]
  let C : Finset (Fin D.m) :=
    D.interiorSites.filter (fun z =>
      ∃ hz : z ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center,
        Relation.ReflTransGen (adj D.center) u ⟨z, hz⟩)
  have huC : u.val ∈ C := Finset.mem_filter.mpr
    ⟨(hmem_int u.val).mpr u.property, u.property, .refl⟩
  have hvNotC : v.val ∉ C := by
    intro h
    obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp h
    exact hnot hreach
  have hC_closed : ∀ z ∈ C, ∀ w ∈ D.interiorSites, VoronoiAdjacent D.center z w → w ∈ C := by
    intro z hzC w hwI hzw
    obtain ⟨_, hzI, hreach⟩ := Finset.mem_filter.mp hzC
    exact Finset.mem_filter.mpr ⟨hwI, (hmem_int w).mp hwI, hreach.tail hzw⟩
  let S_C : Finset D.Face := Finset.univ.filter (fun f => (f.val ∩ C).Nonempty)
  -- Define `good S`: `S_C ⊆ S`, every `f ∈ S \ S_C` is pure `OOO`, and every edge of
  -- `directedBoundaryOf D S` is an `OO` edge.
  let nonOuter (S : Finset D.Face) : Finset (Fin D.m × Fin D.m) :=
    directedBoundaryOf D S \ outerEdges D.boundary
  let good (S : Finset D.Face) : Prop :=
    S_C ⊆ S ∧
    (∀ f ∈ S, f ∈ S_C ∨ f.val ⊆ BoundarySites D) ∧
    (∀ e ∈ directedBoundaryOf D S, e.1 ∈ BoundarySites D ∧ e.2 ∈ BoundarySites D)
  have hSC_good : good S_C := by
    refine ⟨Finset.Subset.rfl, fun f hf => Or.inl hf, ?_⟩
    intro ⟨x, y⟩ hxy
    have hmem_one (z : Fin D.m) (hz_pair : z = x ∨ z = y) : z ∈ BoundarySites D := by
      by_contra hzNotB
      have hzI : z ∈ D.interiorSites := (mem_interiorSites_iff D z).mpr hzNotB
      obtain ⟨f, hfSC, hfdir⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hxy).1
      obtain ⟨_, _, hxf, hyf, hxy_ne, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfdir
      have hzf : z ∈ f.val := by rcases hz_pair with rfl | rfl <;> assumption
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hfSC).2
      obtain ⟨hcf, hcC⟩ := Finset.mem_inter.mp hc
      have hzC : z ∈ C := by
        by_cases hzc : z = c
        · exact hzc ▸ hcC
        · exact hC_closed c hcC z hzI (adjacent_of_face D f (Ne.symm hzc) hcf hzf)
      -- Since `z` is interior, `(x, y)` is not outer, so there exists an opposite face `g`.
      have hnotOut : (x, y) ∉ outerEdges D.boundary := by
        intro hm; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
        rcases hz_pair with rfl | rfl
        · exact hzNotB (by rw [show z = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
        · exact hzNotB (by rw [show z = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
      have hexOpp : ∃ g : D.Face, (y, x) ∈ directedEdges (positiveTriangle g) := by
        by_contra! hno
        apply hnotOut
        rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half]
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hfdir⟩,
          fun hm => by obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hm; exact hno g hg⟩
      obtain ⟨g, hg⟩ := hexOpp
      obtain ⟨_, _, hyg, hxg, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hg
      have hzg : z ∈ g.val := by rcases hz_pair with rfl | rfl <;> assumption
      have hgSC : g ∈ S_C := Finset.mem_filter.mpr ⟨Finset.mem_univ g, ⟨z, Finset.mem_inter.mpr ⟨hzg, hzC⟩⟩⟩
      exact (Finset.mem_filter.mp hxy).2 (Finset.mem_biUnion.mpr ⟨g, hgSC, hg⟩)
    exact ⟨hmem_one x (Or.inl rfl), hmem_one y (Or.inr rfl)⟩
  -- Pick `S` minimizing `(nonOuter S).card` among all `good S`.
  let cands : Finset (Finset D.Face) := Finset.univ.filter good
  have hcands_ne : cands.Nonempty := ⟨S_C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC_good⟩⟩
  obtain ⟨S, hSm, hSmin⟩ := cands.exists_min_image (fun T => (nonOuter T).card) hcands_ne
  have hSg : good S := (Finset.mem_filter.mp hSm).2
  -- `S` is proper and nonempty: `u`'s faces lie in `S_C ⊆ S`, and `v`'s faces lie outside `S`.
  have hS_ne : S.Nonempty := by
    have huI : u.val ∈ D.interiorSites := (hmem_int u.val).mpr u.property
    have hdeg := interior_degree_ge_four D huI
    have hinc := incidentFaces_card_eq_degree_of_interior D huI
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (incidentFaces D u.val).card by unfold siteDegree at hinc; omega)
    have huf : u.val ∈ f.val := (Finset.mem_filter.mp hf).2
    exact ⟨f, hSg.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ f, ⟨u.val, Finset.mem_inter.mpr ⟨huf, huC⟩⟩⟩)⟩
  have hS_proper : S ≠ Finset.univ := by
    have hvI : v.val ∈ D.interiorSites := (hmem_int v.val).mpr v.property
    have hdeg := interior_degree_ge_four D hvI
    have hinc := incidentFaces_card_eq_degree_of_interior D hvI
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (incidentFaces D v.val).card by unfold siteDegree at hinc; omega)
    have hvf : v.val ∈ f.val := (Finset.mem_filter.mp hf).2
    intro hUniv
    have hfS : f ∈ S := hUniv ▸ Finset.mem_univ f
    rcases hSg.2.1 f hfS with hfSC | hfPure
    · obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hfSC).2
      obtain ⟨hcf, hcC⟩ := Finset.mem_inter.mp hc
      by_cases hvc : v.val = c
      · exact hvNotC (hvc ▸ hcC)
      · exact hvNotC (hC_closed c hcC v.val hvI (adjacent_of_face D f (Ne.symm hvc) hcf hvf))
    · exact (mem_interiorSites_iff D v.val).mp hvI (hfPure hvf)
  -- Since `S` is proper & nonempty, `nonOuter S` is NONEMPTY.
  have hNO_ne : (nonOuter S).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    exact directedBoundaryOf_not_subset_outer_of_proper D hS_ne hS_proper hEmp
  obtain ⟨⟨x, y⟩, hxyNO⟩ := hNO_ne
  obtain ⟨hxyDir, hxyNotOut⟩ := Finset.mem_sdiff.mp hxyNO
  obtain ⟨hxB, hyB⟩ := hSg.2.2 (x, y) hxyDir
  obtain ⟨a, rfl⟩ := (mem_BoundarySites_iff D x).mp hxB
  obtain ⟨b, rfl⟩ := (mem_BoundarySites_iff D y).mp hyB
  have hadjAB : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner b) :=
    directedBoundaryOf_adjacent D hxyDir
  -- `(O_a, O_b)` is NOT consecutive (`b ≠ next a`, and `a ≠ next b` since outer edges are never reversed)
  have hNotNext1 : b ≠ D.boundary.next a := fun h =>
    hxyNotOut (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [h]⟩)
  have hNotNext2 : a ≠ D.boundary.next b := by
    intro h
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hxyDir).1
    have hmemOut : (D.boundary.owner b, D.boundary.owner (D.boundary.next b)) ∈ outerEdges D.boundary :=
      Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hmemOut
    exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, h ▸ hf⟩)
  -- Take the short-span pure-`OOO` cap `S_ch` of the chord `{O_a, O_b}` and form `S' = symmDiff S S_ch`.
  let r := (b.val + D.B - a.val) % D.B
  have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r a = b := by
    apply Fin.ext; rw [ownerStep_val]
    have ha := a.isLt; have hb := b.isLt
    dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := by
    intro h0; rw [h0] at hstep_r; exact hadjAB.1 (congrArg D.boundary.owner hstep_r)
  have hr_ne1 : r ≠ 1 := by
    intro h1; rw [h1] at hstep_r; exact hNotNext1 hstep_r.symm
  have hr_neB1 : r ≠ D.B - 1 := by
    intro hB1; apply hNotNext2
    have hnext : D.boundary.next b = ownerStep D D.B a := by
      rw [← hstep_r, hB1]
      have hs := (Function.iterate_succ_apply' D.boundary.next (D.B - 1) a).symm
      rwa [show (D.B - 1).succ = D.B by omega] at hs
    rw [hnext]; apply Fin.ext
    rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hadjAB_r : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a)) := by
    rwa [hstep_r]
  have hsp := oo_chord_short_span_le D hT a (by omega) hr_lt hadjAB_r
  have hexCap : ∃ S_ch : Finset D.Face,
      (∀ f ∈ S_ch, f.val ⊆ BoundarySites D) ∧
      edgeCoefficient (faceIndicator D S_ch) (edgeOfAdjacent hadjAB) = 1 ∧
      (∀ e : Edge D.center, e ≠ edgeOfAdjacent hadjAB →
        edgeCoefficient (faceIndicator D S_ch) e = 1 →
        (e.src, e.dst) ∈ outerEdges D.boundary ∨ (e.dst, e.src) ∈ outerEdges D.boundary) := by
    by_cases hle : r ≤ D.B - r
    · obtain ⟨S_ch, hPure, _, _, _, _, hCoeff⟩ :=
        oo_chord_insideSites_empty D hT a (by omega) (by omega) hadjAB_r
      have heEq : edgeOfAdjacent hadjAB_r = edgeOfAdjacent hadjAB :=
        Subtype.ext (by simp [edgeOfAdjacent, hstep_r])
      refine ⟨S_ch, hPure, ?_, ?_⟩
      · rw [hCoeff, heEq, ite_eq_left (Or.inl rfl)]
      · intro e hne h1
        rw [hCoeff e, heEq] at h1
        by_cases hex : ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        · obtain ⟨t, rfl⟩ := hex
          let k := ownerStep D t.val a
          have hmem : D.boundary.owner k ∈ (edgeOfAdjacent (boundary_next_adjacent D k)).val := by
            simp [edgeOfAdjacent]
          have hmem2 : D.boundary.owner (D.boundary.next k) ∈
              (edgeOfAdjacent (boundary_next_adjacent D k)).val := by simp [edgeOfAdjacent]
          rcases ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mp hmem with h1' | h1' <;>
            rcases ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mp hmem2 with h2' | h2'
          · exact ((boundary_next_adjacent D k).1 (h1'.trans h2'.symm)).elim
          · left; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1' h2'⟩
          · right; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1' h2'⟩
          · exact ((boundary_next_adjacent D k).1 (h1'.trans h2'.symm)).elim
        · rw [ite_eq_right (by tauto)] at h1; exact absurd h1 (by decide)
    · let r' := D.B - r
      have hstep_r' : ownerStep D r' b = a := by
        rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have hadj' : VoronoiAdjacent D.center (D.boundary.owner b)
          (D.boundary.owner (ownerStep D r' b)) := by
        rw [hstep_r']
        exact ⟨hadjAB.1.symm, hadjAB.2.choose, hadjAB.2.choose_spec.2, hadjAB.2.choose_spec.1⟩
      obtain ⟨S_ch, hPure, _, _, _, _, hCoeff⟩ :=
        oo_chord_insideSites_empty D hT b (by omega) (by omega) hadj'
      have heEq : edgeOfAdjacent hadj' = edgeOfAdjacent hadjAB :=
        Subtype.ext (by simp [edgeOfAdjacent, hstep_r', Finset.pair_comm])
      refine ⟨S_ch, hPure, ?_, ?_⟩
      · rw [hCoeff, heEq, ite_eq_left (Or.inl rfl)]
      · intro e hne h1
        rw [hCoeff e, heEq] at h1
        by_cases hex : ∃ t : Fin r', e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val b))
        · obtain ⟨t, rfl⟩ := hex
          let k := ownerStep D t.val b
          have hmem : D.boundary.owner k ∈ (edgeOfAdjacent (boundary_next_adjacent D k)).val := by
            simp [edgeOfAdjacent]
          have hmem2 : D.boundary.owner (D.boundary.next k) ∈
              (edgeOfAdjacent (boundary_next_adjacent D k)).val := by simp [edgeOfAdjacent]
          rcases ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mp hmem with h1' | h1' <;>
            rcases ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mp hmem2 with h2' | h2'
          · exact ((boundary_next_adjacent D k).1 (h1'.trans h2'.symm)).elim
          · left; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1' h2'⟩
          · right; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1' h2'⟩
          · exact ((boundary_next_adjacent D k).1 (h1'.trans h2'.symm)).elim
        · rw [ite_eq_right (by tauto)] at h1; exact absurd h1 (by decide)
  obtain ⟨S_ch, hPureCh, hChAB, hChOut⟩ := hexCap
  let S' : Finset D.Face := symmDiff S S_ch
  have hIndS' : faceIndicator D S' = fun f => faceIndicator D S f + faceIndicator D S_ch f := by
    funext f
    by_cases h1 : f ∈ S <;> by_cases h2 : f ∈ S_ch <;>
      simp [S', symmDiff, faceIndicator, h1, h2]
  have hCoeffS' (e : Edge D.center) :
      edgeCoefficient (faceIndicator D S') e =
      edgeCoefficient (faceIndicator D S) e + edgeCoefficient (faceIndicator D S_ch) e := by
    simp only [edgeCoefficient, hIndS', add_mul, Finset.sum_add_distrib]
  -- `S'` is still `good` and `nonOuter S'` has STRICTLY smaller cardinality.
  have hS'_good : good S' := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hfSC
      have hfS : f ∈ S := hSg.1 hfSC
      have hfNotCh : f ∉ S_ch := by
        intro h
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hfSC).2
        obtain ⟨hcf, hcC⟩ := Finset.mem_inter.mp hc
        exact (mem_interiorSites_iff D c).mp (Finset.mem_filter.mp hcC).1 (hPureCh f h hcf)
      exact Finset.mem_symmDiff.mpr (Or.inl ⟨hfS, hfNotCh⟩)
    · intro f hfS'
      rcases Finset.mem_symmDiff.mp hfS' with ⟨hfS, _⟩ | ⟨hfCh, _⟩
      · exact hSg.2.1 f hfS
      · exact Or.inr (hPureCh f hfCh)
    · intro ⟨p, q⟩ hpq
      have hadjPQ := directedBoundaryOf_adjacent D hpq
      let e := edgeOfAdjacent hadjPQ
      have h1 := (edgeCoefficient_faceIndicator_iff D S' e hadjPQ.1 rfl).1.mpr (Or.inl hpq)
      rw [hCoeffS' e] at h1
      by_cases hS1 : edgeCoefficient (faceIndicator D S) e = 1
      · rcases (edgeCoefficient_faceIndicator_iff D S e hadjPQ.1 rfl).1.mp hS1 with h | h
        · exact hSg.2.2 (p, q) h
        · exact (hSg.2.2 (q, p) h).symm
      · have hS0 : edgeCoefficient (faceIndicator D S) e = 0 := zmod2_eq_zero_of_ne_one hS1
        rw [hS0, zero_add] at h1
        by_cases hAB : e = edgeOfAdjacent hadjAB
        · have hval := congrArg Subtype.val hAB
          change ({p, q} : Finset (Fin D.m)) = {D.boundary.owner a, D.boundary.owner b} at hval
          have hp : p ∈ ({D.boundary.owner a, D.boundary.owner b} : Finset _) := by rw [← hval]; simp
          have hq : q ∈ ({D.boundary.owner a, D.boundary.owner b} : Finset _) := by rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          constructor
          · rcases hp with rfl | rfl <;> exact D.boundary.owner_boundary _
          · rcases hq with rfl | rfl <;> exact D.boundary.owner_boundary _
        · rcases hChOut e hAB h1 with h | h <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          · have hpe : p ∈ e.val := by simp [e, edgeOfAdjacent]
            have hqe : q ∈ e.val := by simp [e, edgeOfAdjacent]
            constructor
            · rcases (e.mem_iff p).mp hpe with hpE | hpE
              · rw [hpE, show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j
              · rw [hpE, show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _
            · rcases (e.mem_iff q).mp hqe with hqE | hqE
              · rw [hqE, show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j
              · rw [hqE, show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _
          · have hpe : p ∈ e.val := by simp [e, edgeOfAdjacent]
            have hqe : q ∈ e.val := by simp [e, edgeOfAdjacent]
            constructor
            · rcases (e.mem_iff p).mp hpe with hpE | hpE
              · rw [hpE, show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _
              · rw [hpE, show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j
            · rcases (e.mem_iff q).mp hqe with hqE | hqE
              · rw [hqE, show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _
              · rw [hqE, show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j
  -- Every undirected edge of `nonOuter S'` lies in `nonOuter S` and is NOT `{O_a, O_b}`.
  have hCardLt : (nonOuter S').card < (nonOuter S).card := by
    let toEdge : Fin D.m × Fin D.m → Finset (Fin D.m) := fun e => {e.1, e.2}
    have hinjOn (T : Finset D.Face) : Set.InjOn toEdge (nonOuter T) := by
      intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 hEq
      dsimp only [toEdge] at hEq
      have hd1 := (Finset.mem_sdiff.mp h1).1
      have hd2 := (Finset.mem_sdiff.mp h2).1
      have hne1 := (directedBoundaryOf_adjacent D hd1).1
      have hp1 : p1 ∈ ({p2, q2} : Finset _) := by rw [← hEq]; simp
      have hq1 : q1 ∈ ({p2, q2} : Finset _) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
      rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl
      · exact (hne1 rfl).elim
      · rfl
      · exact ((Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).1).elim
      · exact (hne1 rfl).elim
    have hImgSub : (nonOuter S').image toEdge ⊂ (nonOuter S).image toEdge := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro s hs
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨hpqDir, hpqNotOut⟩ := Finset.mem_sdiff.mp hpq
        have hadjPQ := directedBoundaryOf_adjacent D hpqDir
        let e := edgeOfAdjacent hadjPQ
        have h1 := (edgeCoefficient_faceIndicator_iff D S' e hadjPQ.1 rfl).1.mpr (Or.inl hpqDir)
        rw [hCoeffS' e] at h1
        have hCh0 : edgeCoefficient (faceIndicator D S_ch) e = 0 := by
          by_contra hne0
          have hCh1 : edgeCoefficient (faceIndicator D S_ch) e = 1 := zmod2_eq_one_of_ne_zero hne0
          by_cases hAB : e = edgeOfAdjacent hadjAB
          · have hS1 : edgeCoefficient (faceIndicator D S) e = 1 := by
              rw [hAB]; exact (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadjAB)
                hadjAB.1 rfl).1.mpr (Or.inl hxyDir)
            rw [hS1, hCh1] at h1; exact absurd h1 (by decide)
          · rcases hChOut e hAB hCh1 with hout | hout
            · have hpe : p ∈ e.val := by simp [e, edgeOfAdjacent]
              have hqe : q ∈ e.val := by simp [e, edgeOfAdjacent]
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hout
              have hsrc : D.boundary.owner j = e.src := congrArg Prod.fst hj
              have hdst : D.boundary.owner (D.boundary.next j) = e.dst := congrArg Prod.snd hj
              rcases (e.mem_iff p).mp hpe with hpE | hpE <;> rcases (e.mem_iff q).mp hqe with hqE | hqE
              · exact hadjPQ.1 (hpE.trans hqE.symm)
              · exact hpqNotOut (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
                  Prod.ext (hsrc.trans hpE.symm) (hdst.trans hqE.symm)⟩)
              · obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hpqDir).1
                have hmo : (q, p) ∈ outerEdges D.boundary := Finset.mem_image.mpr
                  ⟨j, Finset.mem_univ j, Prod.ext (hsrc.trans hqE.symm) (hdst.trans hpE.symm)⟩
                rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hmo
                exact (Finset.mem_filter.mp hmo).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hf⟩)
              · exact hadjPQ.1 (hpE.trans hqE.symm)
            · have hpe : p ∈ e.val := by simp [e, edgeOfAdjacent]
              have hqe : q ∈ e.val := by simp [e, edgeOfAdjacent]
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hout
              have hdst : D.boundary.owner j = e.dst := congrArg Prod.fst hj
              have hsrc : D.boundary.owner (D.boundary.next j) = e.src := congrArg Prod.snd hj
              rcases (e.mem_iff p).mp hpe with hpE | hpE <;> rcases (e.mem_iff q).mp hqe with hqE | hqE
              · exact hadjPQ.1 (hpE.trans hqE.symm)
              · obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hpqDir).1
                have hmo : (q, p) ∈ outerEdges D.boundary := Finset.mem_image.mpr
                  ⟨j, Finset.mem_univ j, Prod.ext (hdst.trans hqE.symm) (hsrc.trans hpE.symm)⟩
                rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hmo
                exact (Finset.mem_filter.mp hmo).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hf⟩)
              · exact hpqNotOut (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
                  Prod.ext (hdst.trans hpE.symm) (hsrc.trans hqE.symm)⟩)
              · exact hadjPQ.1 (hpE.trans hqE.symm)
        rw [hCh0, add_zero] at h1
        rcases (edgeCoefficient_faceIndicator_iff D S e hadjPQ.1 rfl).1.mp h1 with hSdir | hSdir
        · exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_sdiff.mpr ⟨hSdir, hpqNotOut⟩, rfl⟩
        · have hqpNotOut : (q, p) ∉ outerEdges D.boundary := by
            intro hm
            obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hpqDir).1
            rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hm
            exact (Finset.mem_filter.mp hm).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, hf⟩)
          exact Finset.mem_image.mpr ⟨(q, p), Finset.mem_sdiff.mpr ⟨hSdir, hqpNotOut⟩, Finset.pair_comm q p⟩
      · intro hEq
        have hmem : toEdge (D.boundary.owner a, D.boundary.owner b) ∈ (nonOuter S').image toEdge := by
          rw [hEq]; exact Finset.mem_image.mpr ⟨(D.boundary.owner a, D.boundary.owner b), hxyNO, rfl⟩
        obtain ⟨⟨p, q⟩, hpq, hpqEq⟩ := Finset.mem_image.mp hmem
        have hpqDir := (Finset.mem_sdiff.mp hpq).1
        have h1 := (edgeCoefficient_faceIndicator_iff D S' (edgeOfAdjacent hadjAB)
          (directedBoundaryOf_adjacent D hpqDir).1 hpqEq.symm).1.mpr (Or.inl hpqDir)
        have hS1 : edgeCoefficient (faceIndicator D S) (edgeOfAdjacent hadjAB) = 1 :=
          (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hadjAB) hadjAB.1 rfl).1.mpr (Or.inl hxyDir)
        rw [hCoeffS', hS1, hChAB] at h1
        exact absurd h1 (by decide)
    have hlt := Finset.card_lt_card hImgSub
    rwa [Finset.card_image_of_injOn (hinjOn S'), Finset.card_image_of_injOn (hinjOn S)] at hlt
  have hS'm : S' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'_good⟩
  exact absurd (hSmin S' hS'm) (not_le_of_gt hCardLt)

/-! ## Section 2B: 2-Edge Interior Bridges and Attached-Leaf Characterization -/

/-- Full face-cap structure of any 2-edge interior bridge `(O_a, s, O_{a+h})`
(`1 ≤ h`, `h + 1 ≤ D.B`, `s ∈ D.interiorSites`):
exact unique `ZMod 2` filling `S`, directed boundary, vertex containment,
strict interior-site closure, and Euler-rank lower bound `h + 2 * I.card ≤ S.card`. -/
theorem bridge_cap_structure (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {h : ℕ} (hh1 : 1 ≤ h) (hhB : h + 1 ≤ D.B)
    {s : Fin D.m} (hsInt : s ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a))) :
    let V_rim : Finset (Fin D.m) :=
      insert s (Finset.univ.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
    ∃ S : Finset D.Face,
      let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
      (∀ f ∈ S, f.val ⊆ V_rim ∪ I) ∧
      (∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S) ∧
      (∀ t : Fin h, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - h), boundaryEdgeFace D (ownerStep D (h + t.val) a) ∉ S) ∧
      (∀ t : Fin (h - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin h)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)} ∧
      h + 2 * I.card ≤ S.card ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  let L := h + 2
  have hsNotB : s ∉ BoundarySites D := (mem_interiorSites_iff D s).mp hsInt
  let w : Fin L → Fin D.m := fun t =>
    if ht : t.val < h + 1 then D.boundary.owner (ownerStep D t.val a) else s
  have hwInj : Function.Injective w := by
    intro x y hxy
    by_cases hx : x.val < h + 1 <;> by_cases hy : y.val < h + 1
    · simp only [w, hx, hy, ↓reduceDIte] at hxy
      have h1 : (⟨x.val, hx⟩ : Fin (h + 1)) = ⟨y.val, hy⟩ :=
        ownerStep_injOn D a hhB (D.owner_injective hxy)
      exact Fin.ext (show x.val = y.val from congrArg (fun z : Fin (h + 1) => z.val) h1)
    · simp only [w, hx, hy, ↓reduceDIte] at hxy
      exact (hsNotB (hxy ▸ D.boundary.owner_boundary _)).elim
    · simp only [w, hx, hy, ↓reduceDIte] at hxy
      exact (hsNotB (hxy.symm ▸ D.boundary.owner_boundary _)).elim
    · exact Fin.ext (by dsimp [L] at x y; omega)
  have hadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t)) := by
    intro t
    by_cases hlt : t.val < h
    · have ht1 : t.val < h + 1 := by omega
      have hrot : (finRotate L t).val = t.val + 1 := by
        rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      have ht2 : (finRotate L t).val < h + 1 := by omega
      have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
        rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
      simp only [w, ht1, ht2, ↓reduceDIte, hstep]
      exact boundary_next_adjacent D _
    · by_cases heq : t.val = h
      · have ht1 : t.val < h + 1 := by omega
        have hrot : (finRotate L t).val = h + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
        have ht2 : ¬ (finRotate L t).val < h + 1 := by omega
        simp only [w, ht1, ht2, ↓reduceDIte]; rw [heq]
        exact ⟨hadj2.1.symm, hadj2.2.choose, hadj2.2.choose_spec.2, hadj2.2.choose_spec.1⟩
      · have ht1 : ¬ t.val < h + 1 := by dsimp [L] at t; omega
        have hrot : (finRotate L t).val = 0 := by
          rw [finRotate_val, show t.val + 1 = L by dsimp [L] at t ⊢; omega, Nat.mod_self]
        have ht2 : (finRotate L t).val < h + 1 := by omega
        simp only [w, ht1, ht2, ↓reduceDIte]; rw [hrot]
        exact ⟨hadj1.1.symm, hadj1.2.choose, hadj1.2.choose_spec.2, hadj1.2.choose_spec.1⟩
  let cyc := cycleChainOfWalk D w hadjW
  have hcl := cycleChainOfWalk_closed D w hadjW
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cyc hcl
  let S : Finset D.Face := Finset.univ.filter (fun f => coeff f ≠ 0)
  have hcoeff_eq_ind : coeff = faceIndicator D S := by
    funext f; simp only [faceIndicator, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : coeff f = 0
    · simp [h0]
    · simp [zmod2_eq_one_of_ne_zero h0]
  have hfillS : (∑ f, faceIndicator D S f • faceBoundary f) = cyc := hcoeff_eq_ind ▸ hfill
  have hWalkEdge_inj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hadjW t)) := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    change ({w x, w (finRotate L x)} : Finset (Fin D.m)) = {w y, w (finRotate L y)} at hval
    have hxMem : w x ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    have hx1Mem : w (finRotate L x) ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by
      rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hx1Mem
    rcases hxMem with h1 | h1
    · exact hwInj h1
    · rcases hx1Mem with h2 | h2
      · exfalso
        have hx' := hwInj h1
        have hy' := hwInj h2
        have h2rot : finRotate L (finRotate L y) = y := by rw [← hx', hy']
        have hv := congrArg Fin.val h2rot
        rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
        have hyLt := y.isLt
        by_cases hlt : y.val + 2 < L
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hmod : (y.val + 1 + 1) % L = y.val + 2 - L := by
            have h1' : y.val + 1 + 1 = (y.val + 2 - L) + L := by dsimp [L]; omega
            calc (y.val + 1 + 1) % L = ((y.val + 2 - L) + L) % L := congrArg (· % L) h1'
              _ = (y.val + 2 - L) % L := Nat.add_mod_right _ _
              _ = y.val + 2 - L := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          rw [hmod] at hv; dsimp [L] at *; omega
      · exact (finRotate L).injective (hwInj h2)
  have hcyc_eval : ∀ e : Edge D.center,
      cyc e = if ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) then 1 else 0 := by
    intro e
    unfold cyc cycleChainOfWalk
    rw [Finset.sum_apply]
    by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
    · rw [ite_eq_left hex]
      obtain ⟨t, rfl⟩ := hex
      rw [Finset.sum_eq_single t]
      · simp [edgeAtom]
      · intro u _ hut; unfold edgeAtom; exact ite_eq_right (hWalkEdge_inj.ne hut.symm)
      · intro hm; exact (hm (Finset.mem_univ t)).elim
    · rw [ite_eq_right hex]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hne : e ≠ edgeOfAdjacent (hadjW u) := fun hm => hex ⟨u, hm⟩
      unfold edgeAtom; exact ite_eq_right hne
  have hEdgeWalk_iff : ∀ e : Edge D.center,
      (∃ t : Fin L, e = edgeOfAdjacent (hadjW t)) ↔
      (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
        ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
    intro e
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < h
      · right; right; refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
          {D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
        have ht1 : t.val < h + 1 := by omega
        have hrot : (finRotate L t).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : (finRotate L t).val < h + 1 := by omega
        have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        simp only [w, ht1, ht2, ↓reduceDIte, hstep]
      · by_cases heq : t.val = h
        · right; left; apply Subtype.ext
          change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
            {s, D.boundary.owner (ownerStep D h a)}
          have ht1 : t.val < h + 1 := by omega
          have hrot : (finRotate L t).val = h + 1 := by
            rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          have ht2 : ¬ (finRotate L t).val < h + 1 := by omega
          simp only [w, ht1, ht2, ↓reduceDIte]; rw [heq, Finset.pair_comm]
        · left; apply Subtype.ext
          change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {D.boundary.owner a, s}
          have ht1 : ¬ t.val < h + 1 := by dsimp [L] at t; omega
          have hrot : (finRotate L t).val = 0 := by
            rw [finRotate_val, show t.val + 1 = L by dsimp [L] at t ⊢; omega, Nat.mod_self]
          have ht2 : (finRotate L t).val < h + 1 := by omega
          simp only [w, ht1, ht2, ↓reduceDIte]; rw [hrot, Finset.pair_comm]; rfl
    · rintro (rfl | rfl | ⟨t, rfl⟩)
      · refine ⟨⟨h + 1, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have ht1 : ¬ (h + 1) < h + 1 := by omega
        have hrot : (finRotate L ⟨h + 1, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show h + 1 + 1 = L by rfl, Nat.mod_self]
        have ht2 : (finRotate L ⟨h + 1, by dsimp [L]; omega⟩).val < h + 1 := by omega
        change ({D.boundary.owner a, s} : Finset (Fin D.m)) =
          {w ⟨h + 1, by dsimp [L]; omega⟩, w (finRotate L ⟨h + 1, by dsimp [L]; omega⟩)}
        simp only [w, ht1, ht2, ↓reduceDIte]; rw [hrot, Finset.pair_comm]; rfl
      · refine ⟨⟨h, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have ht1 : h < h + 1 := by omega
        have hrot : (finRotate L ⟨h, by dsimp [L]; omega⟩).val = h + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : ¬ (finRotate L ⟨h, by dsimp [L]; omega⟩).val < h + 1 := by omega
        change ({s, D.boundary.owner (ownerStep D h a)} : Finset (Fin D.m)) =
          {w ⟨h, by dsimp [L]; omega⟩, w (finRotate L ⟨h, by dsimp [L]; omega⟩)}
        simp only [w, ht1, ht2, ↓reduceDIte, Finset.pair_comm]
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have ht1 : t.val < h + 1 := by omega
        have hrot : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val < h + 1 := by omega
        have hstep : ownerStep D (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val a =
            D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        change ({D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset (Fin D.m)) =
          {w ⟨t.val, by dsimp [L]; omega⟩, w (finRotate L ⟨t.val, by dsimp [L]; omega⟩)}
        simp only [w, ht1, ht2, ↓reduceDIte, hstep]
  have hCoeff_eval : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
          ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0 := by
    intro e
    rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
    simp only [hEdgeWalk_iff]
  have hBnd_unique (k : Fin D.B) :
      edgeCoefficient (faceIndicator D S) (edgeOfAdjacent (boundary_next_adjacent D k)) =
      faceIndicator D S (boundaryEdgeFace D k) := by
    rw [edgeCoefficient_eq_filter]
    have hfilt : Finset.univ.filter (fun f : D.Face =>
        touch f (edgeOfAdjacent (boundary_next_adjacent D k))) = {boundaryEdgeFace D k} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, touch,
        edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun ⟨h1, h2⟩ => boundaryEdgeFace_unique D k h1 h2,
        fun hm => hm ▸ ⟨boundaryEdgeFace_mem_left D k, boundaryEdgeFace_mem_right D k⟩⟩
    rw [hfilt, Finset.sum_singleton]
  have hArc_in : ∀ t : Fin h, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := by
    intro t
    have h1 := hBnd_unique (ownerStep D t.val a)
    rw [hCoeff_eval, ite_eq_left (Or.inr (Or.inr ⟨t, rfl⟩))] at h1
    by_contra hnot
    simp [faceIndicator, hnot] at h1
  have hOut_not : ∀ t : Fin (D.B - h), boundaryEdgeFace D (ownerStep D (h + t.val) a) ∉ S := by
    intro t
    let k := ownerStep D (h + t.val) a
    have h1 := hBnd_unique k
    rw [hCoeff_eval] at h1
    have hnot : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
        ∃ u : Fin h, edgeOfAdjacent (boundary_next_adjacent D k) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val a))) := by
      rintro (h1' | h2' | ⟨u, hu⟩)
      · have hval := congrArg Subtype.val h1'
        have hsMem : s ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
          change s ∈ (edgeOfAdjacent (boundary_next_adjacent D k)).val
          rw [hval]; simp [edgeOfAdjacent]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsMem
        rcases hsMem with rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
      · have hval := congrArg Subtype.val h2'
        have hsMem : s ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by
          change s ∈ (edgeOfAdjacent (boundary_next_adjacent D k)).val
          rw [hval]; simp [edgeOfAdjacent]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsMem
        rcases hsMem with rfl | rfl <;> exact hsNotB (D.boundary.owner_boundary _)
      · have hval := congrArg Subtype.val hu
        change ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
          {D.boundary.owner (ownerStep D u.val a),
           D.boundary.owner (D.boundary.next (ownerStep D u.val a))} at hval
        have h7 := seven_le_boundary D
        have hm : D.boundary.owner k ∈ ({D.boundary.owner (ownerStep D u.val a),
            D.boundary.owner (D.boundary.next (ownerStep D u.val a))} : Finset _) := by
          rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hEq | hEq
        · have hsh : boundaryShift D a (h + t.val) = boundaryShift D a u.val := by
            rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]
            exact D.owner_injective hEq
          have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
          omega
        · have hkj : k = D.boundary.next (ownerStep D u.val a) := D.owner_injective hEq
          have hm2 : D.boundary.owner (D.boundary.next k) ∈ ({D.boundary.owner (ownerStep D u.val a),
              D.boundary.owner (D.boundary.next (ownerStep D u.val a))} : Finset _) := by
            rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with hEq2 | hEq2
          · have h2' : D.boundary.next (D.boundary.next (ownerStep D u.val a)) =
                ownerStep D u.val a := hkj ▸ D.owner_injective hEq2
            have hsh : boundaryShift D (ownerStep D u.val a) 2 =
                boundaryShift D (ownerStep D u.val a) 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact h2'
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (ownerStep D u.val a)
              (by omega) (by omega)).mp hsh
            omega
          · have h2' : D.boundary.next k = D.boundary.next (ownerStep D u.val a) := D.owner_injective hEq2
            rw [hkj] at h2'
            have h2'' := D.boundary.next_injective h2'
            exact (boundary_next_adjacent D (ownerStep D u.val a)).1 (congrArg D.boundary.owner h2''.symm)
    rw [ite_eq_right hnot] at h1
    intro hmem
    change boundaryEdgeFace D k ∈ S at hmem
    simp only [faceIndicator, hmem, ↓reduceIte] at h1
    exact zero_ne_one h1
  -- Directed boundary
  have hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin h)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)} := by
    have hSupp : ∀ u v : Fin D.m,
        ((u, v) ∈ directedBoundaryOf D S ∨ (v, u) ∈ directedBoundaryOf D S) ↔
        ∃ t : Fin L, ({u, v} : Finset (Fin D.m)) = {w t, w (finRotate L t)} := by
      intro u v
      constructor
      · intro hor
        have hadjUV : VoronoiAdjacent D.center u v := by
          rcases hor with hm | hm
          · exact directedBoundaryOf_adjacent D hm
          · have := directedBoundaryOf_adjacent D hm
            exact ⟨this.1.symm, this.2.choose, this.2.choose_spec.2, this.2.choose_spec.1⟩
        let e := edgeOfAdjacent hadjUV
        have h1 := (edgeCoefficient_faceIndicator_iff D S e hadjUV.1 rfl).1.mpr hor
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e] at h1
        by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, ht⟩ := hex; exact ⟨t, congrArg Subtype.val ht⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 zero_ne_one
      · rintro ⟨t, hEq⟩
        let e := edgeOfAdjacent (hadjW t)
        have hne : u ≠ v := by
          intro huv; subst huv
          have hc := congrArg Finset.card hEq
          have htne : t ≠ finRotate L t := by
            intro hm; have := congrArg Fin.val hm
            rw [finRotate_val] at this
            have ht := t.isLt
            by_cases hlt : t.val + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self] at this; dsimp [L] at *; omega
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair (hwInj.ne htne)] at hc
          omega
        have h1 : edgeCoefficient (faceIndicator D S) e = 1 := by
          rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e, ite_eq_left ⟨t, rfl⟩]
        exact (edgeCoefficient_faceIndicator_iff D S e hne hEq.symm).1.mp h1
    have hfwd0 : (w ⟨0, by dsimp [L]; omega⟩, w (finRotate L ⟨0, by dsimp [L]; omega⟩)) ∈
        directedBoundaryOf D S := by
      have hrot0 : (finRotate L ⟨0, by dsimp [L]; omega⟩).val = 1 := by
        rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      have hw0 : w ⟨0, by dsimp [L]; omega⟩ = D.boundary.owner a := by
        have ht0 : (0 : ℕ) < h + 1 := by omega
        simp only [w, ht0, ↓reduceDIte]; rfl
      have hw1 : w (finRotate L ⟨0, by dsimp [L]; omega⟩) = D.boundary.owner (D.boundary.next a) := by
        have ht2 : (finRotate L ⟨0, by dsimp [L]; omega⟩).val < h + 1 := by omega
        simp only [w, ht2, ↓reduceDIte]; rw [hrot0]; rfl
      rw [hw0, hw1]
      obtain ⟨f0, hf0⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half a
      obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f0 hf0
      have hf0_eq : f0 = boundaryEdgeFace D a := boundaryEdgeFace_unique D a h1 h2
      rw [hf0_eq] at hf0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D a, hArc_in ⟨0, by omega⟩, hf0⟩, ?_⟩
      intro hrev
      obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hmemOut : (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈ outerEdges D.boundary :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      rw [← hfull] at hmemOut
      exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hg⟩)
    rw [directedBoundaryOf_simple_cycle_forward D S (by dsimp [L]; omega) w hwInj hSupp
      ⟨0, by dsimp [L]; omega⟩ hfwd0]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < h
      · left; refine ⟨⟨t.val, hlt⟩, ?_⟩
        have ht1 : t.val < h + 1 := by omega
        have hrot : (finRotate L t).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : (finRotate L t).val < h + 1 := by omega
        have hstep : ownerStep D (finRotate L t).val a = D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        simp only [w, ht1, ht2, ↓reduceDIte, hstep]
      · by_cases heq : t.val = h
        · right; left
          have ht1 : t.val < h + 1 := by omega
          have hrot : (finRotate L t).val = h + 1 := by
            rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          have ht2 : ¬ (finRotate L t).val < h + 1 := by omega
          simp only [w, ht1, ht2, ↓reduceDIte]; rw [heq]
        · right; right
          have ht1 : ¬ t.val < h + 1 := by dsimp [L] at t; omega
          have hrot : (finRotate L t).val = 0 := by
            rw [finRotate_val, show t.val + 1 = L by dsimp [L] at t ⊢; omega, Nat.mod_self]
          have ht2 : (finRotate L t).val < h + 1 := by omega
          simp only [w, ht1, ht2, ↓reduceDIte]; rw [hrot]; rfl
    · rintro (⟨t, rfl⟩ | rfl | rfl)
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩
        have ht1 : t.val < h + 1 := by omega
        have hrot : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val < h + 1 := by omega
        have hstep : ownerStep D (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val a =
            D.boundary.next (ownerStep D t.val a) := by
          rw [hrot]; exact Function.iterate_succ_apply' D.boundary.next t.val a
        simp only [w, ht1, ht2, ↓reduceDIte, hstep]
      · refine ⟨⟨h, by dsimp [L]; omega⟩, ?_⟩
        have ht1 : h < h + 1 := by omega
        have hrot : (finRotate L ⟨h, by dsimp [L]; omega⟩).val = h + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have ht2 : ¬ (finRotate L ⟨h, by dsimp [L]; omega⟩).val < h + 1 := by omega
        simp only [w, ht1, ht2, ↓reduceDIte]
      · refine ⟨⟨h + 1, by dsimp [L]; omega⟩, ?_⟩
        have ht1 : ¬ (h + 1) < h + 1 := by omega
        have hrot : (finRotate L ⟨h + 1, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show h + 1 + 1 = L by rfl, Nat.mod_self]
        have ht2 : (finRotate L ⟨h + 1, by dsimp [L]; omega⟩).val < h + 1 := by omega
        simp only [w, ht1, ht2, ↓reduceDIte]; rw [hrot]; rfl
  -- Rim & inside-site containment
  let V_rim : Finset (Fin D.m) :=
    insert s (Finset.univ.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
  have hVrim_eq : Finset.univ.image w = V_rim := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, V_rim, Finset.mem_insert]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t.val < h + 1
      · right; refine ⟨⟨t.val, ht⟩, ?_⟩; simp only [w, ht, ↓reduceDIte]
      · left; simp only [w, ht, ↓reduceDIte]
    · rintro (hz | ⟨t, rfl⟩)
      · refine ⟨⟨h + 1, by dsimp [L]; omega⟩, ?_⟩
        have hnt : ¬ (h + 1) < h + 1 := by omega
        simp only [w, hnt, ↓reduceDIte, hz]
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩
        simp only [w, t.isLt, ↓reduceDIte]
  let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
  have hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ I := by
    intro f hfS v hvf
    by_cases hvs : v = s
    · rw [hvs]; exact Finset.mem_union_left I (Finset.mem_insert_self s _)
    · by_cases hvI : v ∈ D.interiorSites
      · exact Finset.mem_union_right V_rim
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvs, hvI⟩, f, hfS, hvf⟩)
      · refine Finset.mem_union_left I ?_
        have hvB : v ∈ BoundarySites D := by
          have := (mem_interiorSites_iff D v).not.mp hvI; exact not_not.mp this
        by_contra hvNotRim
        have hzero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient (faceIndicator D S) e = 0 := by
          intro e hve
          rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
          have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
            rintro ⟨t, rfl⟩
            simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact hvNotRim (hVrim_eq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
            · exact hvNotRim (hVrim_eq ▸ Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
          exact ite_eq_right hnot
        have hf0 := VoronoiFaceCoefficients.boundary_site_faces_zero D.normalizedCover
          (faceIndicator D S) v hvB hzero f hvf
        simp [faceIndicator, hfS] at hf0
  have hI_closed : ∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S := by
    intro v hvI
    obtain ⟨hvEr, f0, hf0S, hvf0⟩ := Finset.mem_filter.mp hvI
    obtain ⟨hvs, hvInt⟩ := Finset.mem_erase.mp hvEr
    have hvNotRim : v ∉ V_rim := by
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact hvs rfl
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm2
        exact (mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hve
      have hnoCyc : edgeCoefficient (faceIndicator D S) e = 0 := by
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
          rintro ⟨t, rfl⟩
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with rfl | rfl
          · exact hvNotRim (hVrim_eq ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          · exact hvNotRim (hVrim_eq ▸ Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hnot
      have he_not_outer : (e.src, e.dst) ∉ outerEdges D.boundary ∧
          (e.dst, e.src) ∉ outerEdges D.boundary := by
        have hvNeB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
        constructor <;> intro hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm <;>
          rcases (e.mem_iff v).mp hve with rfl | rfl
        · exact hvNeB (by rw [show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
        · exact hvNeB (by rw [show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hvNeB (by rw [show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hvNeB (by rw [show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
      have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
          full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
        rw [hfull] at h1
        have hne1 : edgeCoefficient (faceIndicator D Finset.univ) e ≠ 1 := fun hc => by
          rcases h1.mp hc with hm | hm
          · exact he_not_outer.1 hm
          · exact he_not_outer.2 hm
        exact zmod2_eq_zero_of_ne_one hne1
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd, hfull0, hnoCyc, add_zero]
    have hbf0 : bInd f0 = 0 := by simp [bInd, faceIndicator, hf0S]
    intro f hvf
    have hbf := VoronoiFaceCoefficients.incident_faces_zero_of_one_zero D.normalizedCover
      bInd v hb_zero f0 hvf0 hbf0 f hvf
    by_contra hnot
    simp [bInd, faceIndicator, hnot] at hbf
  have hMid_in : ∀ t : Fin (h - 1), ∀ f : D.Face,
      D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S := by
    intro t
    let idx := ownerStep D (t.val + 1) a
    let v := D.boundary.owner idx
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, v ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hve
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd]
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      by_cases hOut : e = edgeOfAdjacent (boundary_next_adjacent D idx) ∨
          e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
      · rcases hOut with rfl | rfl
        · have h1 : edgeCoefficient (faceIndicator D S) (edgeOfAdjacent (boundary_next_adjacent D idx)) = 1 := by
            rw [hBnd_unique idx]; simp only [faceIndicator, idx, hArc_in ⟨t.val + 1, by omega⟩, ↓reduceIte]
          have h2 : edgeCoefficient (faceIndicator D Finset.univ) (edgeOfAdjacent (boundary_next_adjacent D idx)) = 1 := by
            have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ
              (edgeOfAdjacent (boundary_next_adjacent D idx)) (boundary_next_adjacent D idx).1 rfl).1
            rw [hfull] at hu
            exact hu.mpr (Or.inl (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩))
          rw [h1, h2]; decide
        · have h1 : edgeCoefficient (faceIndicator D S)
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) = 1 := by
            rw [hBnd_unique]; simp [faceIndicator, hArc_in ⟨t.val, by omega⟩]
          have h2 : edgeCoefficient (faceIndicator D Finset.univ)
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) = 1 := by
            have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)))
              (boundary_next_adjacent D (ownerStep D t.val a)).1 rfl).1
            rw [hfull] at hu
            exact hu.mpr (Or.inl (Finset.mem_image.mpr ⟨ownerStep D t.val a, Finset.mem_univ _, rfl⟩))
          rw [h1, h2]; decide
      · push Not at hOut
        have hnot_cyc : ¬ (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ u : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val a))) := by
          rintro (rfl | rfl | ⟨u, rfl⟩)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hm | hm
            · have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a 0 := by
                rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact D.owner_injective hm
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
              omega
            · exact hsNotB (hm ▸ D.boundary.owner_boundary idx)
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hm | hm
            · exact hsNotB (hm ▸ D.boundary.owner_boundary idx)
            · have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a h := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective hm
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
              omega
          · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hve
            rcases hve with hm | hm
            · have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a u.val := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective hm
              have hu_eq : u.val = t.val + 1 :=
                ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh).symm
              exact hOut.1 (Subtype.ext (by
                change ({D.boundary.owner (ownerStep D u.val a),
                  D.boundary.owner (D.boundary.next (ownerStep D u.val a))} : Finset _) = _
                dsimp [idx]; rw [hu_eq]; rfl))
            · have heq := D.owner_injective hm
              have hstep : D.boundary.next (ownerStep D u.val a) = ownerStep D (u.val + 1) a :=
                (Function.iterate_succ_apply' D.boundary.next u.val a).symm
              rw [hstep] at heq
              have hsh : boundaryShift D a (t.val + 1) = boundaryShift D a (u.val + 1) := by
                rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact heq
              have hu_eq : u.val = t.val := by
                have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
                omega
              exact hOut.2 (Subtype.ext (by
                change ({D.boundary.owner (ownerStep D u.val a),
                  D.boundary.owner (D.boundary.next (ownerStep D u.val a))} : Finset _) = _
                rw [hu_eq]; rfl))
        have hS0 : edgeCoefficient (faceIndicator D S) e = 0 := by
          rw [hCoeff_eval e, ite_eq_right hnot_cyc]
        have hnot_outer : (e.src, e.dst) ∉ outerEdges D.boundary ∧
            (e.dst, e.src) ∉ outerEdges D.boundary := by
          have haux : ∀ j : Fin D.B, e.val ≠ {D.boundary.owner j, D.boundary.owner (D.boundary.next j)} := by
            intro j hval
            have hvj : v ∈ ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset _) := by
              rw [← hval]; exact hve
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
            rcases hvj with hm | hm
            · have hj : j = idx := (D.owner_injective hm).symm
              exact hOut.1 (Subtype.ext (by rw [hval, hj]; rfl))
            · have hj : D.boundary.next j = idx := (D.owner_injective hm).symm
              have hstep : D.boundary.next (ownerStep D t.val a) = idx :=
                (Function.iterate_succ_apply' D.boundary.next t.val a).symm
              have hj2 : j = ownerStep D t.val a := D.boundary.next_injective (hj.trans hstep.symm)
              exact hOut.2 (Subtype.ext (by rw [hval, hj2]; rfl))
          constructor <;> intro hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          · apply haux j
            have h1 : e.src = D.boundary.owner j := (congrArg Prod.fst hj).symm
            have h2 : e.dst = D.boundary.owner (D.boundary.next j) := (congrArg Prod.snd hj).symm
            rw [e.val_eq, h1, h2]
          · apply haux j
            have h1 : e.dst = D.boundary.owner j := (congrArg Prod.fst hj).symm
            have h2 : e.src = D.boundary.owner (D.boundary.next j) := (congrArg Prod.snd hj).symm
            rw [e.val_eq, Finset.pair_comm, h1, h2]
        have hU0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
          have hu := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
          rw [hfull] at hu
          have hne1 : edgeCoefficient (faceIndicator D Finset.univ) e ≠ 1 := fun hc => by
            rcases hu.mp hc with hm | hm
            · exact hnot_outer.1 hm
            · exact hnot_outer.2 hm
          exact zmod2_eq_zero_of_ne_one hne1
        rw [hU0, hS0, add_zero]
    intro f hvf
    have hbf := VoronoiFaceCoefficients.boundary_site_faces_zero D.normalizedCover
      bInd v (D.boundary.owner_boundary idx) hb_zero f hvf
    by_contra hnot
    simp [bInd, faceIndicator, hnot] at hbf
  -- Rank lower bound `h + 2 * I.card ≤ S.card`
  let E_rim : Finset (Edge D.center) := Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hadjW t))
  have hRank : V_rim.card + 2 * I.card ≤ S.card + 2 := by
    refine cap_face_count_ge D S V_rim I E_rim ?_ ?_ ?_ hSub hI_closed ?_ ?_
    · rw [Finset.disjoint_left]; intro z hzR hzI
      obtain ⟨hzEr, _⟩ := Finset.mem_filter.mp hzI
      obtain ⟨hzs, hzInt⟩ := Finset.mem_erase.mp hzEr
      rcases Finset.mem_insert.mp hzR with rfl | hzB
      · exact hzs rfl
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hzB
        exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
    · exact ⟨s, Finset.mem_insert_self s _⟩
    · rw [Finset.card_image_of_injective _ hWalkEdge_inj, ← hVrim_eq,
        Finset.card_image_of_injective _ hwInj]
    · intro e
      rw [← (edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).2.1,
        edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
      simp only [E_rim, Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
      · rw [ite_eq_left hex]
        exact ⟨fun _ => rfl, fun _ => by obtain ⟨t, rfl⟩ := hex; exact ⟨t, rfl⟩⟩
      · rw [ite_eq_right hex]
        exact ⟨fun ⟨t, ht⟩ => (hex ⟨t, ht.symm⟩).elim, fun hm => absurd hm zero_ne_one⟩
    · intro x hx u hu v hv
      rw [← hVrim_eq] at hu hv
      obtain ⟨tu, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨tv, _, rfl⟩ := Finset.mem_image.mp hv
      have hstep_x (t : Fin L) : x (w t) = x (w (finRotate L t)) := by
        let e := edgeOfAdjacent (hadjW t)
        have he : e ∈ E_rim := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have h1 := hx e he
        have hmem : ∀ z, z = e.src ∨ z = e.dst ↔ z = w t ∨ z = w (finRotate L t) := by
          intro z; rw [← e.mem_iff]; simp [e, edgeOfAdjacent]
        rcases (hmem e.src).mp (Or.inl rfl) with ha | ha <;>
          rcases (hmem e.dst).mp (Or.inr rfl) with hb | hb
        · exact (e.src_ne_dst (ha.trans hb.symm)).elim
        · rw [← ha, ← hb]; exact h1
        · rw [← ha, ← hb]; exact h1.symm
        · exact (e.src_ne_dst (ha.trans hb.symm)).elim
      have hiter_x (m : ℕ) : x (w ⟨0, by dsimp [L]; omega⟩) =
          x (w ((finRotate L)^[m] ⟨0, by dsimp [L]; omega⟩)) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_x _)
      have hreach (t : Fin L) : (finRotate L)^[t.val] ⟨0, by dsimp [L]; omega⟩ = t := by
        have hval (m : ℕ) : ((finRotate L)^[m] ⟨0, by dsimp [L]; omega⟩).val = m % L := by
          induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod]
        apply Fin.ext; rw [hval t.val, Nat.mod_eq_of_lt t.isLt]
      rw [← hreach tu, ← hreach tv, ← hiter_x tu.val, ← hiter_x tv.val]
  have hVcard : V_rim.card = h + 2 := by
    rw [← hVrim_eq, Finset.card_image_of_injective _ hwInj]; simp [L]
  rw [hVcard] at hRank
  have hRankOut : h + 2 * I.card ≤ S.card := by omega
  exact ⟨S, hSub, hI_closed, hArc_in, hOut_not, hMid_in, hDir, by convert hRankOut, hCoeff_eval⟩

/-- Every 2-edge interior bridge `(O_a, s, O_{a+h})` has short cyclic span `≤ D.B - 12 ≤ 7`. -/
theorem bridge_short_span_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {h : ℕ} (hhB : h < D.B)
    {s : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a))) :
    min h (D.B - h) ≤ D.B - 12 := by
  set S1 := chainPolarSpan D h a
  set S2 := chainPolarSpan D (D.B - h) (ownerStep D h a)
  have hsum : S1 + S2 = 2 * Real.pi := chain_polar_sum_compl D hT.1 a (le_of_lt hhB)
  have hang_eq : angle (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D h a))) = min S1 S2 :=
    angle_eq_min_chainPolarSpan D hT.1 a (le_of_lt hhB)
  have hd_le : min S1 S2 ≤ 2 * Real.arcsin (2 / M0) := by
    rw [← hang_eq]; exact bridge_angle_le D hT.1 hadj1 hadj2
  have hcap11 := span_angle_caps_u30.2.1
  have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
  have hS_upper (m : ℕ) (k : Fin D.B) :
      chainPolarSpan D m k ≤ (m : ℝ) * (2 * Real.arcsin upperRadius) := by
    calc chainPolarSpan D m k
        ≤ ∑ _t : Fin m, 2 * Real.arcsin upperRadius :=
            Finset.sum_le_sum fun t _ => scaledPolarGap_le_two_arcsin_upperRadius D hT.1 _
      _ = (m : ℝ) * (2 * Real.arcsin upperRadius) := by simp
  by_cases hle : S1 ≤ S2
  · rw [min_eq_left hle] at hd_le
    have hS2_up : S2 ≤ ((D.B - h : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := hS_upper _ _
    have hge12 : 12 ≤ D.B - h := by
      by_contra hlt; push Not at hlt
      have h11 : ((D.B - h : ℕ) : ℝ) ≤ 11 := by exact_mod_cast (show D.B - h ≤ 11 by omega)
      nlinarith
    omega
  · rw [min_eq_right (le_of_not_ge hle)] at hd_le
    have hS1_up : S1 ≤ (h : ℝ) * (2 * Real.arcsin upperRadius) := hS_upper _ _
    have hge12 : 12 ≤ h := by
      by_contra hlt; push Not at hlt
      have h11 : (h : ℝ) ≤ 11 := by exact_mod_cast (show h ≤ 11 by omega)
      nlinarith
    omega

/-- Shared area-budget refutation helper for 2-edge bridge caps against a certified
`bridgeH2RowsU30` or `bridgeH3RowsU30` row. -/
private theorem bridge_area_refutation_aux (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {h : ℕ} (hh2 : 2 ≤ h) (hh7 : h ≤ 7) (hhB : h + 1 ≤ D.B)
    {s : Fin D.m} (hsInt : s ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a)))
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin h)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)})
    {isH2 : Bool} (hh2_eq : isH2 = true → h = 2)
    {lRow fRow : Nat} {d0N gN : Int}
    (hRowMem : (lRow, fRow, d0N, gN) ∈ if isH2 then bridgeH2RowsU30 else bridgeH3RowsU30)
    (hlLe : D.B - h ≤ lRow) (hfLe : (Finset.univ \ S).card ≤ fRow) : False := by
  have hRowOk : checkBridgeRow1D isH2 lRow fRow d0N gN = true := by
    cases isH2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hRowMem
      exact List.all_eq_true.mp checkBridgeH3RowsU30_ok (lRow, fRow, d0N, gN) hRowMem
    · simp only [↓reduceIte] at hRowMem
      exact List.all_eq_true.mp checkBridgeH2RowsU30_ok (lRow, fRow, d0N, gN) hRowMem
  obtain ⟨C, slope, G, hC_nonpos, hsl_pos, hTan, hG_le, hBudget⟩ := bridgeRow_sound hRowOk
  have hAreaEq := outsideFaces_scaled_area_eq D S
  have hAreaUp : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) ≤
      ((Finset.univ \ S).card : ℝ) * A0 := by
    calc _ ≤ ∑ _f ∈ Finset.univ \ S, A0 :=
            Finset.sum_le_sum fun f _ => scaledFaceArea_div_U_sq_le_A0 D hT.1 f
      _ = ((Finset.univ \ S).card : ℝ) * A0 := by simp
  let arcBnd : Finset (Fin D.B) := Finset.univ.image (fun t : Fin h => ownerStep D t.val a)
  let outBnd : Finset (Fin D.B) := Finset.univ \ arcBnd
  have hArc_card : arcBnd.card = h := by
    rw [Finset.card_image_of_injective _ (ownerStep_injOn D a (by omega))]; simp
  have hOutBnd_card : outBnd.card = D.B - h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcBnd)
    simp only [Finset.card_univ, Fintype.card_fin, hArc_card] at h1; dsimp [outBnd]; omega
  have hsNotB : s ∉ BoundarySites D := (mem_interiorSites_iff D s).mp hsInt
  have hBridgeNotArc : Disjoint
      ((Finset.univ : Finset (Fin h)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a)))))
      {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)} := by
    rw [Finset.disjoint_right]
    intro e he hm
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact hsNotB (by rw [show s = D.boundary.owner (D.boundary.next (ownerStep D t.val a)) from (congrArg Prod.snd ht).symm]; exact D.boundary.owner_boundary _)
    · exact hsNotB (by rw [show s = D.boundary.owner (ownerStep D t.val a) from (congrArg Prod.fst ht).symm]; exact D.boundary.owner_boundary _)
  have hPairNe : (D.boundary.owner (ownerStep D h a), s) ≠ (s, D.boundary.owner a) := fun hm =>
    hsNotB (by rw [show s = D.boundary.owner (ownerStep D h a) from (congrArg Prod.fst hm).symm]; exact D.boundary.owner_boundary _)
  have hArcCross :
      (∑ e ∈ (Finset.univ : Finset (Fin h)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a)))),
        cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
      ∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2 := by
    have hinj1 : Function.Injective (fun t : Fin h =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := fun x y hxy =>
      ownerStep_injOn D a (by omega) (D.owner_injective (congrArg Prod.fst hxy))
    rw [Finset.sum_image (fun x _ y _ hxy => hinj1 hxy),
      Finset.sum_image (fun x _ y _ hxy => ownerStep_injOn D a (by omega) hxy)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
  set pA := scaledCenter D (D.boundary.owner a)
  set pB := scaledCenter D (D.boundary.owner (ownerStep D h a))
  set pS := scaledCenter D s
  have hDirCross :
      (∑ e ∈ directedBoundaryOf D S,
        cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
      (∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2) -
        (cross pA pS + cross pS pB) / (2 * upperRadius ^ 2) := by
    rw [hDir, Finset.sum_union hBridgeNotArc, hArcCross, Finset.sum_pair hPairNe]
    have hsw1 : cross pB pS = -cross pS pB := by dsimp [cross]; ring
    have hsw2 : cross pS pA = -cross pA pS := by dsimp [cross]; ring
    change _ + (cross pB pS / (2 * upperRadius ^ 2) + cross pS pA / (2 * upperRadius ^ 2)) = _
    rw [hsw1, hsw2]; ring
  have hOutSectors :
      (∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2) -
        (∑ k ∈ arcBnd, scaledSectorArea D k / upperRadius ^ 2) =
      ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 := by
    have hpart : (Finset.univ : Finset (Fin D.B)) = outBnd ∪ arcBnd :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ arcBnd)).symm
    conv_lhs => rw [hpart, Finset.sum_union disjoint_sdiff_self_left]
    ring
  have hAreaLo_eq : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2) +
        (cross pA pS + cross pS pB) / (2 * upperRadius ^ 2) := by
    rw [hAreaEq, hDirCross]; linarith
  have hOutLo : (outBnd.card : ℝ) * C + slope * (∑ k ∈ outBnd, scaledPolarGap D k) ≤
      ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 := by
    calc
      (outBnd.card : ℝ) * C + slope * (∑ k ∈ outBnd, scaledPolarGap D k)
          = ∑ k ∈ outBnd, (C + slope * scaledPolarGap D k) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ ∑ k ∈ outBnd, threeEdgeH upperRadius (scaledPolarGap D k) := by
              refine Finset.sum_le_sum fun k _ => hTan _
                ((abs_nonneg _).trans (lemma_B3_scaled D hT.1 k).1)
                (scaledPolarGap_le_two_arcsin_upperRadius D hT.1 k)
      _ ≤ ∑ k ∈ outBnd, scaledSectorArea D k / upperRadius ^ 2 :=
              Finset.sum_le_sum fun k _ => threeEdgeH_le_scaledSectorArea D hT.1 k
  have hch := chain_polar_span_eq_le_seven D hT.1 a (r := h) (by omega) hh7
  set d := angle pA pB
  have hAngle_eq : (∑ k ∈ outBnd, scaledPolarGap D k) = 2 * Real.pi - d := by
    have htot2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = outBnd ∪ arcBnd :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ arcBnd)).symm
    have harc_sum : (∑ k ∈ arcBnd, scaledPolarGap D k) = d := by
      rw [Finset.sum_image (fun x _ y _ hxy => ownerStep_injOn D a (by omega) hxy)]
      exact hch.2.2.symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, harc_sum] at htot2pi
    linarith
  obtain ⟨hx_nn, hx_lo, _, hLens⟩ := scaled_lens_area_ge D hT.1 hadj1 hadj2 hch.1.le
  set sA := scaledNormRadius D (D.boundary.owner a)
  set sB := scaledNormRadius D (D.boundary.owner (ownerStep D h a))
  set x := chordSq sA sB d
  change 4 * (sA * sB) * Real.sin (d / 2) ^ 2 ≤ x at hx_lo
  change (1 / 2) * (sA * sB) * Real.sin d - (1 / 2) * Real.sqrt (x * (4 - x / 4)) ≤
    (cross pA pS + cross pS pB) / (2 * upperRadius ^ 2) at hLens
  have hd_nn : 0 ≤ d := (angle_mem_Icc pA pB).1
  have hd_max : d ≤ (if isH2 then 4 * Real.arcsin upperRadius else 2 * Real.arcsin (2 / M0)) := by
    cases isH2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bridge_angle_le D hT.1 hadj1 hadj2
    · simp only [↓reduceIte]
      have h2 := hh2_eq rfl
      subst h2
      have hd_sum : d = scaledPolarGap D a + scaledPolarGap D (D.boundary.next a) := by
        have hch2 := hch.2.2
        change d = chainPolarSpan D 2 a at hch2
        rw [hch2]; unfold chainPolarSpan; rw [Fin.sum_univ_two]; rfl
      have hg1 := scaledPolarGap_le_two_arcsin_upperRadius D hT.1 a
      have hg2 := scaledPolarGap_le_two_arcsin_upperRadius D hT.1 (D.boundary.next a)
      linarith
  have hPLo : bridgePLo isH2 d ≤ sA * sB := by
    cases isH2
    · unfold bridgePLo
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsA := (lemma_B1_radial_band D hT.1 a).1
      have hsB := (lemma_B1_radial_band D hT.1 (ownerStep D h a)).1
      have hM : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
      nlinarith
    · unfold bridgePLo
      simp only [↓reduceIte]
      have h2 := hh2_eq rfl
      subst h2
      have hd_sum : d = scaledPolarGap D a + scaledPolarGap D (D.boundary.next a) := by
        have hch2 := hch.2.2
        change d = chainPolarSpan D 2 a at hch2
        rw [hch2]; unfold chainPolarSpan; rw [Fin.sum_univ_two]; rfl
      have hB3_0 := (lemma_B3_scaled D hT.1 a).2
      have hB3_1 := (lemma_B3_scaled D hT.1 (D.boundary.next a)).2
      have hβ0 := scaledFootprintHalfAngle_mem D hT.1 a
      have hβ1 := scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next a)
      have hβ2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D 2 a)
      rw [alphaMax_Q0_eq] at hβ0 hβ1 hβ2
      have hnext2 : D.boundary.next (D.boundary.next a) = ownerStep D 2 a := rfl
      rw [hnext2] at hB3_1
      set u := max 0 (d - 2 * Real.arcsin upperRadius)
      have hu_nn : 0 ≤ u := le_max_left _ _
      have hu_le : u ≤ scaledFootprintHalfAngle D (D.boundary.owner a) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D 2 a)) :=
        max_le (by linarith [hβ0.1, hβ2.1]) (by linarith [hd_sum, hB3_0, hB3_1, hβ1.2])
      have hu_half : u / 2 = max 0 (d / 2 - Real.arcsin upperRadius) := by
        dsimp only [u]
        rcases le_total 0 (d - 2 * Real.arcsin upperRadius) with hpos | hneg
        · rw [max_eq_right hpos, max_eq_right (by linarith)]; ring
        · rw [max_eq_left hneg, max_eq_left (by linarith)]; ring
      have hprod := open_chain_radial_product_ge upperRadius_pos
        (upperRadius_lt_quarter.le.trans (by norm_num))
        hβ0.1 hβ0.2 hβ2.1 hβ2.2 hu_nn hu_le
      rw [← scaledNormRadius_eq_radialRho D hT.1 a,
          ← scaledNormRadius_eq_radialRho D hT.1 (ownerStep D 2 a), hu_half] at hprod
      exact hprod
  have hx_min : 4 * bridgePLo isH2 d * Real.sin (d / 2) ^ 2 ≤ x := by
    have hsq_nn : 0 ≤ Real.sin (d / 2) ^ 2 := sq_nonneg _
    nlinarith [hx_lo, hPLo]
  have hG_app := hG_le d sA sB x hd_nn hd_max hPLo hx_nn hx_min
  have hMono : (lRow : ℝ) * C - (fRow : ℝ) * A0 ≤
      ((D.B - h : ℕ) : ℝ) * C - ((Finset.univ \ S).card : ℝ) * A0 := by
    have h1 : ((D.B - h : ℕ) : ℝ) ≤ (lRow : ℝ) := by exact_mod_cast hlLe
    have h2 : ((Finset.univ \ S).card : ℝ) ≤ (fRow : ℝ) := by exact_mod_cast hfLe
    have ha0 := A0_pos
    nlinarith
  rw [hOutBnd_card, hAngle_eq] at hOutLo
  nlinarith

/-- **2-Edge Bridge Interior-Count Cap (`|I| ≤ 1`)**:
for EVERY strict `30`-disk competitor `D` with `ResidualTarget D` and EVERY short-span
2-edge bridge `(O_a, s, O_{a+h})` (`1 ≤ h ≤ D.B - 12`), its cap `S` encloses AT MOST ONE
strictly interior site `v ∈ D.interiorSites \ {s}`. -/
theorem bridge_insideSites_card_le_one (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {h : ℕ} (hh1 : 1 ≤ h) (hh12 : h + 12 ≤ D.B)
    {s : Fin D.m} (hsInt : s ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a))) :
    let V_rim : Finset (Fin D.m) :=
      insert s (Finset.univ.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
    ∃ S : Finset D.Face,
      let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
      (∀ f ∈ S, f.val ⊆ V_rim ∪ I) ∧
      (∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S) ∧
      (∀ t : Fin h, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - h), boundaryEdgeFace D (ownerStep D (h + t.val) a) ∉ S) ∧
      (∀ t : Fin (h - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin h)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)} ∧
      h + 2 * I.card ≤ S.card ∧
      I.card ≤ 1 ∧
      (h = 1 → I = ∅) ∧
      (4 ≤ h ∨ (D.B = 15 ∧ 3 ≤ h) → I = ∅) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  have hB_range : D.B = 15 ∨ D.B = 16 ∨ D.B = 17 ∨ D.B = 18 ∨ D.B = 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with hm | hm | hm <;> omega
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with hm | hm | hm | hm | hm <;> omega
  obtain ⟨S, hSub, hICl, hArcIn, hOutNot, hMidIn, hDir, hRank, hCoeff⟩ :=
    bridge_cap_structure D a hh1 (by omega) hsInt hadj1 hadj2
  let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
  have hRankI : h + 2 * I.card ≤ S.card := by convert hRank
  have hF_euler := face_count_euler D
  have hm_le : D.m ≤ 30 := D.within_budget
  have hOut_card : (Finset.univ \ S).card + S.card = D.faces.card := by
    have htot : (Finset.univ : Finset D.Face).card = D.faces.card := Fintype.card_coe D.faces
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rwa [htot] at hsub
  have hh1_empty : h = 1 → I = ∅ := by
    intro hh1eq
    subst hh1eq
    have hbnd : VoronoiAdjacent D.center (D.boundary.owner a)
        (D.boundary.owner (D.boundary.next a)) := boundary_next_adjacent D a
    have h3 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next a)) s :=
      ⟨hadj2.1.symm, hadj2.2.choose, hadj2.2.choose_spec.2, hadj2.2.choose_spec.1⟩
    obtain ⟨f0, hf0Val⟩ := three_cycle_is_face D hbnd h3
      ⟨hadj1.1.symm, hadj1.2.choose, hadj1.2.choose_spec.2, hadj1.2.choose_spec.1⟩
    have hS_eq : S = {f0} := by
      have hEqCoeff : faceIndicator D S = faceIndicator D {f0} := by
        have hfill1 : (∑ f, faceIndicator D S f • faceBoundary f) =
            ∑ f, faceIndicator D {f0} f • faceBoundary f := by
          funext e
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          change edgeCoefficient (faceIndicator D S) e = edgeCoefficient (faceIndicator D {f0}) e
          rw [hCoeff e, edgeCoefficient_eq_filter]
          have hfEq : (Finset.univ.filter (fun f => touch f e)).filter (fun f => f = f0) =
              if touch f0 e then {f0} else ∅ := by
            ext f
            by_cases ht : touch f0 e
            · rw [ite_eq_left ht]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
            · rw [ite_eq_right ht]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              intro h1 h2; exact ht (h2 ▸ h1)
          have hRHS : (∑ f ∈ Finset.univ.filter (fun f => touch f e),
              faceIndicator D {f0} f) = if touch f0 e then 1 else 0 := by
            have : (∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D {f0} f) =
                ∑ f ∈ (Finset.univ.filter (fun f => touch f e)).filter (fun f => f = f0), (1 : ZMod 2) := by
              symm; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun f _ => ?_
              simp [faceIndicator]
            rw [this, hfEq]
            by_cases ht : touch f0 e <;> simp [ht]
          rw [hRHS]
          have htouch_iff : touch f0 e ↔
              e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
              ∃ t : Fin 1, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := by
            constructor
            · intro ht
              have hs := (touch_iff f0 e).mp ht
              rw [hf0Val] at hs
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs.1 with hA | hA | hA <;> rcases hs.2 with hB | hB | hB
              · exact (e.src_ne_dst (hA.trans hB.symm)).elim
              · right; right; refine ⟨0, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent, ownerStep]
              · left; apply Subtype.ext; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent]
              · right; right; refine ⟨0, Subtype.ext ?_⟩; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent, ownerStep]
              · exact (e.src_ne_dst (hA.trans hB.symm)).elim
              · right; left; apply Subtype.ext; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent, ownerStep]
              · left; apply Subtype.ext; rw [e.val_eq, hA, hB, Finset.pair_comm]; simp [edgeOfAdjacent]
              · right; left; apply Subtype.ext; rw [e.val_eq, hA, hB]; simp [edgeOfAdjacent, ownerStep]
              · exact (e.src_ne_dst (hA.trans hB.symm)).elim
            · rintro (rfl | rfl | ⟨t, rfl⟩)
              · simp [touch, edgeOfAdjacent, hf0Val]
              · simp [touch, edgeOfAdjacent, hf0Val, ownerStep, Finset.insert_subset_iff]
              · fin_cases t; simp [touch, edgeOfAdjacent, hf0Val, ownerStep]
          by_cases ht : touch f0 e
          · rw [ite_eq_left ht, ite_eq_left (htouch_iff.mp ht)]
          · rw [ite_eq_right ht, ite_eq_right (mt htouch_iff.mpr ht)]
        have hlin := Fintype.linearIndependent_iff.mp
          (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)
          (fun f => faceIndicator D S f - faceIndicator D {f0} f) (by
            funext e
            have h1 := congrFun hfill1 e
            simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib] at h1 ⊢
            rw [h1, sub_self])
        funext f; exact sub_eq_zero.mp (hlin f)
      ext f
      have := congrFun hEqCoeff f
      simp only [Finset.mem_singleton]
      by_cases h1 : f ∈ S <;> by_cases h2 : f = f0
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [faceIndicator, Finset.mem_singleton, h1, h2, ↓reduceIte] at this
        exact absurd this one_ne_zero
      · subst h2
        simp only [faceIndicator, Finset.mem_singleton, h1, ↓reduceIte] at this
        exact absurd this zero_ne_one
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvEr, f, hfS, hvf⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvs, hvInt⟩ := Finset.mem_erase.mp hvEr
    rw [hS_eq, Finset.mem_singleton] at hfS
    rw [hfS, hf0Val] at hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
    rcases hvf with rfl | rfl | rfl
    · exact (mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)
    · exact hvs rfl
  have hge4_empty : (4 ≤ h ∨ (D.B = 15 ∧ 3 ≤ h)) → I = ∅ := by
    intro hcond
    by_contra hne
    have hI1 : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hRow : ∃ lRow fRow d0N gN,
        (lRow, fRow, d0N, gN) ∈ bridgeH3RowsU30 ∧ D.B - h ≤ lRow ∧ (Finset.univ \ S).card ≤ fRow := by
      rcases hB_range with hB | hB | hB | hB | hB
      · exact ⟨12, 38, 42621, 2201818, by simp [bridgeH3RowsU30], by omega, by omega⟩
      · rcases hcond with h4 | ⟨h15, _⟩
        · exact ⟨12, 38, 42621, 2201818, by simp [bridgeH3RowsU30], by omega, by omega⟩
        · omega
      · rcases hcond with h4 | ⟨h15, _⟩
        · exact ⟨13, 35, 39569, 1203194, by simp [bridgeH3RowsU30], by omega, by omega⟩
        · omega
      · rcases hcond with h4 | ⟨h15, _⟩
        · exact ⟨14, 34, 36880, 868682, by simp [bridgeH3RowsU30], by omega, by omega⟩
        · omega
      · rcases hcond with h4 | ⟨h15, _⟩
        · exact ⟨15, 33, 34614, 734185, by simp [bridgeH3RowsU30], by omega, by omega⟩
        · omega
    obtain ⟨lRow, fRow, d0N, gN, hMem, hlLe, hfLe⟩ := hRow
    exact bridge_area_refutation_aux D hT a (by omega) (by omega) (by omega) hsInt
      hadj1 hadj2 S hDir (isH2 := false) (by intro h; cases h)
      (by simpa using hMem) hlLe hfLe
  have hI_le1 : I.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    by_cases hh1eq : h = 1
    · rw [hh1_empty hh1eq] at hgt; simp at hgt
    · by_cases hh2eq : h = 2
      · have hRow : ∃ lRow fRow d0N gN,
            (lRow, fRow, d0N, gN) ∈ bridgeH2RowsU30 ∧ D.B - h ≤ lRow ∧ (Finset.univ \ S).card ≤ fRow := by
          rcases hB_range with hB | hB | hB | hB | hB
          · exact ⟨13, 37, 42010, 1440173, by simp [bridgeH2RowsU30], by omega, by omega⟩
          · exact ⟨14, 36, 39162, 791572, by simp [bridgeH2RowsU30], by omega, by omega⟩
          · exact ⟨15, 35, 36880, 590634, by simp [bridgeH2RowsU30], by omega, by omega⟩
          · exact ⟨16, 34, 34614, 500946, by simp [bridgeH2RowsU30], by omega, by omega⟩
          · exact ⟨17, 33, 32732, 478693, by simp [bridgeH2RowsU30], by omega, by omega⟩
        obtain ⟨lRow, fRow, d0N, gN, hMem, hlLe, hfLe⟩ := hRow
        exact bridge_area_refutation_aux D hT a (by omega) (by omega) (by omega) hsInt
          hadj1 hadj2 S hDir (isH2 := true) (fun _ => hh2eq)
          (by simpa using hMem) hlLe hfLe
      · have hh3 : 3 ≤ h := by omega
        have hRow : ∃ lRow fRow d0N gN,
            (lRow, fRow, d0N, gN) ∈ bridgeH3RowsU30 ∧ D.B - h ≤ lRow ∧ (Finset.univ \ S).card ≤ fRow := by
          rcases hB_range with hB | hB | hB | hB | hB
          · exact ⟨12, 38, 42621, 2201818, by simp [bridgeH3RowsU30], by omega, by omega⟩
          · exact ⟨13, 35, 39569, 1203194, by simp [bridgeH3RowsU30], by omega, by omega⟩
          · exact ⟨14, 34, 36880, 868682, by simp [bridgeH3RowsU30], by omega, by omega⟩
          · exact ⟨15, 33, 34614, 734185, by simp [bridgeH3RowsU30], by omega, by omega⟩
          · exact ⟨16, 32, 32732, 686328, by simp [bridgeH3RowsU30], by omega, by omega⟩
        obtain ⟨lRow, fRow, d0N, gN, hMem, hlLe, hfLe⟩ := hRow
        exact bridge_area_refutation_aux D hT a (by omega) (by omega) (by omega) hsInt
          hadj1 hadj2 S hDir (isH2 := false) (by intro h; cases h)
          (by simpa using hMem) hlLe hfLe
  exact ⟨S, hSub, hICl, hArcIn, hOutNot, hMidIn, hDir, hRank, hI_le1, hh1_empty, hge4_empty, hCoeff⟩

/-- **Bridge Interior Site is ALWAYS an Attached Leaf (`v ∈ attachedLeafSites D`)**:
if ANY short-span 2-edge bridge `(O_a, s, O_{a+h})` encloses a strictly interior site `v`,
then `h ∈ {2, 3}`, `v` is the UNIQUE enclosed interior site, `neighbors D.center v ∩ D.interiorSites = {s}`,
and `v ∈ attachedLeafSites D` (with `1 ≤ fanDegree D v`). -/
theorem bridge_inside_is_attachedLeaf (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {h : ℕ} (hh1 : 1 ≤ h) (hh12 : h + 12 ≤ D.B)
    {s : Fin D.m} (hsInt : s ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a))) :
    let V_rim : Finset (Fin D.m) :=
      insert s (Finset.univ.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
    ∃ S : Finset D.Face,
      let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
      (∀ f ∈ S, f.val ⊆ V_rim ∪ I) ∧
      (∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S) ∧
      (∀ t : Fin h, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - h), boundaryEdgeFace D (ownerStep D (h + t.val) a) ∉ S) ∧
      (∀ t : Fin (h - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (t.val + 1) a) ∈ f.val → f ∈ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin h)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D h a), s), (s, D.boundary.owner a)} ∧
      (∀ v ∈ I, v ∈ attachedLeafSites D ∧
        neighbors D.center v ∩ D.interiorSites = {s} ∧
        (h = 2 ∨ h = 3) ∧ I = {v}) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  obtain ⟨S, hSub, hICl, hArcIn, hOutNot, hMidIn, hDir, _, hI_le1, hh1_emp, hge4_emp, hCoeff⟩ :=
    bridge_insideSites_card_le_one D hT a hh1 hh12 hsInt hadj1 hadj2
  let V_rim : Finset (Fin D.m) :=
    insert s (Finset.univ.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
  let I : Finset (Fin D.m) := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
  refine ⟨S, hSub, hICl, hArcIn, hOutNot, hMidIn, hDir, ?_, hCoeff⟩
  intro v hvI
  have hvI' : v ∈ I := by convert hvI
  have hI_card1 : I.card = 1 := by
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hvI'⟩
    have hle : I.card ≤ 1 := by convert hI_le1
    omega
  have hI_eq : I = {v} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hI_card1
    have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hvI')
    rw [hw, hvw]
  have hh23 : h = 2 ∨ h = 3 := by
    have hne1 : h ≠ 1 := fun h1 => by
      have hem : I = ∅ := by convert hh1_emp h1
      rw [hem] at hvI'; exact Finset.notMem_empty v hvI'
    have hlt4 : h < 4 := by
      by_contra hge; push Not at hge
      have hem : I = ∅ := by convert hge4_emp (Or.inl hge)
      rw [hem] at hvI'; exact Finset.notMem_empty v hvI'
    omega
  obtain ⟨hvEr, _⟩ := Finset.mem_filter.mp hvI'
  obtain ⟨hvs, hvInt⟩ := Finset.mem_erase.mp hvEr
  -- Every neighbor of `v` lies in `V_rim`.
  have hNbrSub : neighbors D.center v ⊆ V_rim := by
    intro w hw
    have hadjVW : VoronoiAdjacent D.center v w := mem_neighbors.mp hw
    obtain ⟨f, hvf, hwf⟩ :=
      DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
        D.normalizedCover D.rho_half (edgeOfAdjacent hadjVW)
    have hvf' : v ∈ f.val := by
      have hm := (touch_iff f (edgeOfAdjacent hadjVW)).mpr ⟨hvf, hwf⟩
      exact hm (by simp [edgeOfAdjacent])
    have hwf' : w ∈ f.val := by
      have hm := (touch_iff f (edgeOfAdjacent hadjVW)).mpr ⟨hvf, hwf⟩
      exact hm (by simp [edgeOfAdjacent])
    have hfS : f ∈ S := hICl v hvI f hvf'
    rcases Finset.mem_union.mp (hSub f hfS hwf') with hwR | hwI
    · exact hwR
    · have hwEq : w = v := by
        have hwI' : w ∈ I := by convert hwI
        rw [hI_eq] at hwI'; exact Finset.mem_singleton.mp hwI'
      exact (hadjVW.1 hwEq.symm).elim
  -- Interior neighbors of `v` are `{s}` (nonempty by `interior_graph_connected`!)
  have hIntSub : neighbors D.center v ∩ D.interiorSites ⊆ {s} := by
    intro w hw
    obtain ⟨hwN, hwInt⟩ := Finset.mem_inter.mp hw
    rcases Finset.mem_insert.mp (hNbrSub hwN) with hws | hwB
    · exact Finset.mem_singleton.mpr hws
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwB
      exact ((mem_interiorSites_iff D _).mp hwInt (D.boundary.owner_boundary _)).elim
  have hsAdjV : VoronoiAdjacent D.center v s := by
    have hpath := interior_graph_connected D hT
      ⟨v, (interiorSites_eq D) ▸ hvInt⟩ ⟨s, (interiorSites_eq D) ▸ hsInt⟩
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hvs rfl).elim
    | @head x y hxy _ _ =>
      have hyN : y.val ∈ neighbors D.center v ∩ D.interiorSites :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr hxy, (interiorSites_eq D).symm ▸ y.property⟩
      have hys : y.val = s := Finset.mem_singleton.mp (hIntSub hyN)
      exact hys ▸ hxy
  have hIntEq : neighbors D.center v ∩ D.interiorSites = {s} := by
    refine Finset.Subset.antisymm hIntSub ?_
    intro w hw; rw [Finset.mem_singleton.mp hw]
    exact Finset.mem_inter.mpr ⟨mem_neighbors.mpr hsAdjV, hsInt⟩
  -- `v` has at least `3` boundary neighbors in `{O_a..., O_{a+h}}` (`h ∈ {2, 3}`)
  have hbndCard_of (kB : ℕ) (hkB : kB = h + 1) :
      3 ≤ (Finset.univ.filter (fun t : Fin kB =>
        VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D t.val a)))).card := by
    subst hkB
    let bndIdx : Finset (Fin (h + 1)) :=
      Finset.univ.filter (fun t => VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D t.val a)))
    have hdeg4 : 4 ≤ (neighbors D.center v).card := interior_degree_ge_four D hvInt
    have hsub : neighbors D.center v ⊆
        insert s (bndIdx.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a))) := by
      intro w hw
      rcases Finset.mem_insert.mp (hNbrSub hw) with hws | hwB
      · rw [hws]; exact Finset.mem_insert_self s _
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwB
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, mem_neighbors.mp hw⟩, rfl⟩)
    have hle := Finset.card_le_card hsub
    have hins := Finset.card_insert_le s
      (bndIdx.image (fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a)))
    have himg := Finset.card_image_le (s := bndIdx)
      (f := fun t : Fin (h + 1) => D.boundary.owner (ownerStep D t.val a))
    change 3 ≤ bndIdx.card
    omega
  -- Pigeonhole on `Fin (h + 1)` (`h = 2` or `h = 3`): two consecutive indices `t, t+1`.
  have hConsec : ∃ t : Fin h,
      VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D t.val a)) ∧
      VoronoiAdjacent D.center v (D.boundary.owner (D.boundary.next (ownerStep D t.val a))) := by
    rcases hh23 with h2eq | h3eq
    · have hc3 := hbndCard_of 3 (by omega)
      let B3 : Finset (Fin 3) :=
        Finset.univ.filter (fun t => VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D t.val a)))
      have hc3' : 3 ≤ B3.card := by convert hc3
      have hall : B3 = Finset.univ := Finset.eq_univ_of_card B3 (by
        have hle := Finset.card_le_univ B3; rw [Fintype.card_fin] at hle ⊢; omega)
      have h0 : (0 : Fin 3) ∈ B3 := hall ▸ Finset.mem_univ _
      have h1 : (1 : Fin 3) ∈ B3 := hall ▸ Finset.mem_univ _
      exact ⟨⟨0, by omega⟩, (Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2⟩
    · have hc4 := hbndCard_of 4 (by omega)
      let B4 : Finset (Fin 4) :=
        Finset.univ.filter (fun t => VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D t.val a)))
      have hc4' : 3 ≤ B4.card := by convert hc4
      by_cases h01 : (0 : Fin 4) ∈ B4 ∧ (1 : Fin 4) ∈ B4
      · exact ⟨⟨0, by omega⟩, (Finset.mem_filter.mp h01.1).2, (Finset.mem_filter.mp h01.2).2⟩
      · by_cases h23 : (2 : Fin 4) ∈ B4 ∧ (3 : Fin 4) ∈ B4
        · refine ⟨⟨2, by omega⟩, (Finset.mem_filter.mp h23.1).2, ?_⟩
          have hst : D.boundary.next (ownerStep D 2 a) = ownerStep D 3 a := rfl
          rw [hst]; exact (Finset.mem_filter.mp h23.2).2
        · exfalso
          have htot : B4.card = ∑ x : Fin 4, if x ∈ B4 then 1 else 0 := by
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
          rw [Fin.sum_univ_four] at htot
          by_cases m0 : (0 : Fin 4) ∈ B4 <;>
            by_cases m1 : (1 : Fin 4) ∈ B4 <;>
            by_cases m2 : (2 : Fin 4) ∈ B4 <;>
            by_cases m3 : (3 : Fin 4) ∈ B4 <;>
            simp only [m0, m1, m2, m3, ↓reduceIte, and_self, not_true_eq_false] at h01 h23 htot <;>
            omega
  obtain ⟨t, hvt0, hvt1⟩ := hConsec
  let k := ownerStep D t.val a
  have hvSh : v ∈ ShellSites D :=
    (mem_ShellSites_iff D v).mpr ⟨hvInt, D.boundary.owner k, D.boundary.owner_boundary k, hvt0⟩
  have hApexEq : boundaryEdgeApex D k = v := by
    have hb := boundary_next_adjacent D k
    obtain ⟨f, hfVal⟩ := three_cycle_is_face D hb
      ⟨hvt1.1.symm, hvt1.2.choose, hvt1.2.choose_spec.2, hvt1.2.choose_spec.1⟩ hvt0
    have hfEq : f = boundaryEdgeFace D k :=
      boundaryEdgeFace_unique D k (by rw [hfVal]; simp) (by rw [hfVal]; simp)
    have hvMem : v ∈ (boundaryEdgeFace D k).val := by rw [← hfEq, hfVal]; simp
    have hsp := boundaryEdgeApex_spec D k
    rw [boundaryEdgeFace_val D k] at hvMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvMem
    rcases hvMem with rfl | rfl | hEq
    · exact ((mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)).elim
    · exact ((mem_interiorSites_iff D _).mp hvInt (D.boundary.owner_boundary _)).elim
    · exact hEq.symm
  have hfan1 : 1 ≤ fanDegree D v := by
    unfold fanDegree
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hApexEq⟩⟩
  have hvLeaf : v ∈ attachedLeafSites D :=
    Finset.mem_filter.mpr ⟨hvSh, by rw [hIntEq, Finset.card_singleton], hfan1⟩
  exact ⟨hvLeaf, hIntEq, hh23, hI_eq⟩

/-- **Zero-Leaf Bridge Empty-Interior Theorem**:
whenever `attachedLeafCount D = 0`, EVERY short-span 2-edge bridge `(O_a, s, O_{a+h})`
encloses no strictly interior sites (`∀ f ∈ S, f.val ⊆ {s} ∪ BoundarySites D`). -/
theorem bridge_insideSites_empty_of_a0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (a : Fin D.B) {h : ℕ} (hh1 : 1 ≤ h) (hh12 : h + 12 ≤ D.B)
    {s : Fin D.m} (hsInt : s ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) s)
    (hadj2 : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D h a))) :
    ∃ S : Finset D.Face,
      (∀ f ∈ S, f.val ⊆ insert s (BoundarySites D)) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ t : Fin h, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  obtain ⟨S, hSub, _, _, _, _, _, hLeaf, hCoeff⟩ :=
    bridge_inside_is_attachedLeaf D hT a hh1 hh12 hsInt hadj1 hadj2
  have hEmp : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
  refine ⟨S, ?_, hCoeff⟩
  intro f hfS v hvf
  rcases Finset.mem_union.mp (hSub f hfS hvf) with hvR | hvI
  · rcases Finset.mem_insert.mp hvR with hvs | hvB
    · rw [hvs]; exact Finset.mem_insert_self s _
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hvB
      exact Finset.mem_insert_of_mem (D.boundary.owner_boundary _)
  · have hvl := (hLeaf v hvI).1
    rw [hEmp] at hvl
    exact (Finset.notMem_empty v hvl).elim

/-! ## Section 3: Unconditional `CoreBlockCover D` Directly from Raw `D` -/

/-- **Unconditional Interior Non-Cut Theorem when `attachedLeafCount D = 0`**:
for ANY strict `30`-disk competitor `D` with `ResidualTarget D` and `attachedLeafCount D = 0`
(NO cleanliness assumption, NO `e_1 = 0`, NO `e_2 = 0`, NO `d ≥ 2`!), EVERY interior vertex
`s: InteriorVertex D.center` is a non-cut vertex of `G[D.interiorSites]`. -/
theorem interior_noncut_of_a0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (s : InteriorVertex D.center) :
    Combinatorics.RootBlock.NonCut (adj D.center) s := by
  by_cases hsSh : s.val ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center
  · exact DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_bypass D.normalizedCover s hsSh
  · push Not at hsSh
    refine Combinatorics.RootBlock.noncut_of_neighbor_paths (adj D.center)
      (fun v hv => hv.1 rfl) (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj_symm D.center) s ?_
    intro u v hsu hsv
    by_cases huv : u = v
    · subst huv
      exact Combinatorics.RootBlock.avoid_refl (adj D.center)
        (fun h => hsu.1 (congrArg Subtype.val h).symm)
    have hsInt : s.val ∈ D.interiorSites := (interiorSites_eq D).symm ▸ s.property
    have hsNotB : s.val ∉ unitBoundaryCells D.center :=
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp s.property
    let k := (neighbors D.center s.val).card
    have hk4 : 4 ≤ k := interior_degree_ge_four D hsInt
    obtain ⟨nbr, F, hcyc⟩ := exists_cycle D.normalizedCover hsNotB (k := k) rfl
    have hverts (i : Fin k) :
        (F i).val.val = {s.val, (nbr i).val, (nbr (finRotate k i)).val} := by
      rw [(hcyc i).2, (VoronoiPositiveStar.step D.normalizedCover hsNotB (nbr i)).complete_faces,
        (hcyc i).1]
    have hnbr_inj : Function.Injective nbr := by
      intro i j hij
      apply F.injective
      rw [(hcyc i).2, (hcyc j).2, hij]
    have hnbr_surj : Function.Surjective nbr := by
      have hcard : Fintype.card (VoronoiInteriorLink.Neighbor D.center s.val) = k := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
          Fintype.card_coe]
      have hbij := (Fintype.bijective_iff_injective_and_card nbr).mpr
        ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩
      exact hbij.2
    obtain ⟨iu, hiu⟩ := hnbr_surj ⟨u.val, hsu⟩
    obtain ⟨iv, hiv⟩ := hnbr_surj ⟨v.val, hsv⟩
    have hiuv : iu ≠ iv := fun h => huv (Subtype.ext (by rw [← congrArg Subtype.val hiu,
      ← congrArg Subtype.val hiv, h]))
    -- Helper: consecutive star neighbors `nbr i` and `nbr (finRotate k i)` are Voronoi adjacent.
    have hnbr_adj (i : Fin k) : VoronoiAdjacent D.center (nbr i).val (nbr (finRotate k i)).val := by
      have hne : (nbr i).val ≠ (nbr (finRotate k i)).val := fun h => by
        have hrot : i = finRotate k i := hnbr_inj (Subtype.ext h)
        have hv := congrArg Fin.val hrot
        rw [finRotate_val] at hv
        have hi := i.isLt
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
      exact adjacent_of_face D (F i).val hne
        (by change _ ∈ (F i).val.val; rw [hverts i]; simp)
        (by change _ ∈ (F i).val.val; rw [hverts i]; simp)
    -- Helper: if every `t ∈ [0, len]` along `finRotate k` from `i0` lands in interiorSites, we get `Avoid`.
    let toInt (z : Fin D.m) (hz : z ∈ D.interiorSites) : InteriorVertex D.center :=
      ⟨z, by rwa [← interiorSites_eq D]⟩
    have harc_avoid (i0 : Fin k) (len : ℕ)
        (hall : ∀ t ≤ len, (nbr ((finRotate k)^[t] i0)).val ∈ D.interiorSites) :
        ∀ t (ht : t ≤ len),
          Combinatorics.RootBlock.Avoid (adj D.center) s
            (toInt (nbr i0).val (hall 0 (Nat.zero_le len)))
            (toInt (nbr ((finRotate k)^[t] i0)).val (hall t ht)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact Combinatorics.RootBlock.avoid_refl (adj D.center)
          (fun h => (nbr i0).property.1 (congrArg Subtype.val h).symm)
      | succ m ih =>
        intro hm
        have hm' : m ≤ len := by omega
        have hprev := ih hm'
        have hstep_adj : adj D.center
            (toInt (nbr ((finRotate k)^[m] i0)).val (hall m hm'))
            (toInt (nbr ((finRotate k)^[m + 1] i0)).val (hall (m + 1) hm)) := by
          change VoronoiAdjacent D.center (nbr ((finRotate k)^[m] i0)).val
            (nbr ((finRotate k)^[m + 1] i0)).val
          rw [Function.iterate_succ_apply']
          exact hnbr_adj _
        have hne_s : toInt (nbr ((finRotate k)^[m + 1] i0)).val (hall (m + 1) hm) ≠ s :=
          fun h => (nbr _).property.1 (congrArg Subtype.val h).symm
        exact hprev.tail (adj D.center) hne_s hstep_adj
    let d1 := (iv.val + k - iu.val) % k
    let d2 := (iu.val + k - iv.val) % k
    have hd1_pos : 1 ≤ d1 := by
      by_contra h0; push Not at h0
      have h0' : d1 = 0 := by omega
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      have : iv.val = iu.val := by
        dsimp [d1] at h0'
        by_cases hle : iu.val ≤ iv.val
        · rw [show iv.val + k - iu.val = (iv.val - iu.val) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hiuv (Fin.ext this.symm)
    have hd2_pos : 1 ≤ d2 := by
      by_contra h0; push Not at h0
      have h0' : d2 = 0 := by omega
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      have : iu.val = iv.val := by
        dsimp [d2] at h0'
        by_cases hle : iv.val ≤ iu.val
        · rw [show iu.val + k - iv.val = (iu.val - iv.val) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0'; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
      exact hiuv (Fin.ext this)
    have hd1_lt : d1 < k := Nat.mod_lt _ (by omega)
    have hd2_lt : d2 < k := Nat.mod_lt _ (by omega)
    have hd12 : d1 + d2 = k := by
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d1, d2]
      by_cases hle : iu.val ≤ iv.val
      · rw [show iv.val + k - iu.val = (iv.val - iu.val) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega),
          show iu.val + k - iv.val = (iu.val - iv.val) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hiter_val (i0 : Fin k) (m : ℕ) : ((finRotate k)^[m] i0).val = (i0.val + m) % k := by
      induction m with
      | zero => simp [Nat.mod_eq_of_lt i0.isLt]
      | succ m ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
    have hreach1 : (finRotate k)^[d1] iu = iv := by
      apply Fin.ext; rw [hiter_val]
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iu.val + (iv.val + k - iu.val) = iv.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hiv_lt]
    have hreach2 : (finRotate k)^[d2] iv = iu := by
      apply Fin.ext; rw [hiter_val]
      have hiu_lt := iu.isLt; have hiv_lt := iv.isLt
      dsimp [d2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show iv.val + (iu.val + k - iv.val) = iu.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hiu_lt]
    by_cases hall1 : ∀ t ≤ d1, (nbr ((finRotate k)^[t] iu)).val ∈ D.interiorSites
    · have hA := harc_avoid iu d1 hall1 d1 le_rfl
      have h1 : toInt (nbr iu).val (hall1 0 (Nat.zero_le d1)) = u :=
        Subtype.ext (show (nbr iu).val = u.val from congrArg Subtype.val hiu)
      have h2 : toInt (nbr ((finRotate k)^[d1] iu)).val (hall1 d1 le_rfl) = v :=
        Subtype.ext (by change (nbr ((finRotate k)^[d1] iu)).val = v.val; rw [hreach1]; exact congrArg Subtype.val hiv)
      rwa [h1, h2] at hA
    · by_cases hall2 : ∀ t ≤ d2, (nbr ((finRotate k)^[t] iv)).val ∈ D.interiorSites
      · have hA := harc_avoid iv d2 hall2 d2 le_rfl
        have h1 : toInt (nbr iv).val (hall2 0 (Nat.zero_le d2)) = v :=
          Subtype.ext (show (nbr iv).val = v.val from congrArg Subtype.val hiv)
        have h2 : toInt (nbr ((finRotate k)^[d2] iv)).val (hall2 d2 le_rfl) = u :=
          Subtype.ext (by change (nbr ((finRotate k)^[d2] iv)).val = u.val; rw [hreach2]; exact congrArg Subtype.val hiu)
        rw [h1, h2] at hA
        exact hA.symm (adj D.center)
          (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj_symm D.center)
      · -- Both arcs contain boundary neighbors `nbr ip = O_{j1}` and `nbr iq = O_{j2}` (`ip ≠ iq`).
        exfalso
        push Not at hall1 hall2
        obtain ⟨t1, ht1_le, ht1_notI⟩ := hall1
        obtain ⟨t2, ht2_le, ht2_notI⟩ := hall2
        have ht1_pos : 1 ≤ t1 := by
          by_contra h0; push Not at h0
          have : t1 = 0 := by omega
          subst this; simp at ht1_notI
          exact ht1_notI (by rw [congrArg Subtype.val hiu]; exact (interiorSites_eq D).symm ▸ u.property)
        have ht1_lt : t1 < d1 := by
          by_contra hge; push Not at hge
          have : t1 = d1 := by omega
          subst this; rw [hreach1] at ht1_notI
          exact ht1_notI (by rw [congrArg Subtype.val hiv]; exact (interiorSites_eq D).symm ▸ v.property)
        have ht2_pos : 1 ≤ t2 := by
          by_contra h0; push Not at h0
          have : t2 = 0 := by omega
          subst this; simp at ht2_notI
          exact ht2_notI (by rw [congrArg Subtype.val hiv]; exact (interiorSites_eq D).symm ▸ v.property)
        have ht2_lt : t2 < d2 := by
          by_contra hge; push Not at hge
          have : t2 = d2 := by omega
          subst this; rw [hreach2] at ht2_notI
          exact ht2_notI (by rw [congrArg Subtype.val hiu]; exact (interiorSites_eq D).symm ▸ u.property)
        let ip := (finRotate k)^[t1] iu
        let iq := (finRotate k)^[t2] iv
        have hpB : (nbr ip).val ∈ BoundarySites D := by
          have := (mem_interiorSites_iff D _).not.mp ht1_notI; exact not_not.mp this
        have hqB : (nbr iq).val ∈ BoundarySites D := by
          have := (mem_interiorSites_iff D _).not.mp ht2_notI; exact not_not.mp this
        obtain ⟨j1, hj1⟩ := (mem_BoundarySites_iff D _).mp hpB
        obtain ⟨j2, hj2⟩ := (mem_BoundarySites_iff D _).mp hqB
        have hipq : ip ≠ iq := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp [ip, iq] at hv
          rw [hiter_val, hiter_val] at hv
          have : ((iu.val + t1) % k) = ((iu.val + (d1 + t2)) % k) := by
            rw [hv, ← hreach1, hiter_val, Nat.mod_add_mod, Nat.add_assoc]
          have h1 : (iu.val + t1) % k = (iu.val + (d1 + t2)) % k := this
          have h2 : t1 % k = (d1 + t2) % k := by
            have := congrArg (fun z => (z + (k - iu.val % k)) % k) h1
            have hiu_lt := iu.isLt
            simp only [Nat.mod_eq_of_lt hiu_lt] at this
            rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
            have ha1 : iu.val + t1 + (k - iu.val) = t1 + k := by omega
            have ha2 : iu.val + (d1 + t2) + (k - iu.val) = (d1 + t2) + k := by omega
            rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this
            exact this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
          omega
        have hj12 : j1 ≠ j2 := fun h => hipq (hnbr_inj (Subtype.ext (by rw [← hj1, ← hj2, h])))
        -- Form the short-span empty-interior bridge cap `S_br` of `(O_{j1}, s, O_{j2})`.
        have hadj_j1 : VoronoiAdjacent D.center (D.boundary.owner j1) s.val := by
          rw [hj1]; exact ⟨(nbr ip).property.1.symm, (nbr ip).property.2.choose,
            (nbr ip).property.2.choose_spec.2, (nbr ip).property.2.choose_spec.1⟩
        have hadj_j2 : VoronoiAdjacent D.center s.val (D.boundary.owner j2) := by
          rw [hj2]; exact (nbr iq).property
        let r := (j2.val + D.B - j1.val) % D.B
        have hr_lt : r < D.B := Nat.mod_lt _ D.boundary.count_pos
        have hstep_r : ownerStep D r j1 = j2 := by
          apply Fin.ext; rw [ownerStep_val]
          have h1 := j1.isLt; have h2 := j2.isLt
          dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j1.val + (j2.val + D.B - j1.val) = j2.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        have hr_pos : 1 ≤ r := by
          by_contra h0; push Not at h0
          have : r = 0 := by omega
          rw [this] at hstep_r; exact hj12 hstep_r
        have hadj_j2r : VoronoiAdjacent D.center s.val (D.boundary.owner (ownerStep D r j1)) := by
          rwa [hstep_r]
        have hsp := bridge_short_span_le D hT j1 hr_lt hadj_j1 hadj_j2r
        have hexBr : ∃ S_br : Finset D.Face,
            (∀ f ∈ S_br, f.val ⊆ insert s.val (BoundarySites D)) ∧
            (∀ e : Edge D.center, s.val ∈ e.val →
              edgeCoefficient (faceIndicator D S_br) e =
                if e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2 then 1 else 0) := by
          by_cases hle : r ≤ D.B - r
          · obtain ⟨S_br, hPure, hCoeff⟩ :=
              bridge_insideSites_empty_of_a0 D hT ha0 j1 hr_pos (by omega) hsInt hadj_j1 hadj_j2r
            have he2 : edgeOfAdjacent hadj_j2r = edgeOfAdjacent hadj_j2 :=
              Subtype.ext (by simp [edgeOfAdjacent, hstep_r])
            refine ⟨S_br, hPure, fun e hse => ?_⟩
            rw [hCoeff e, he2]
            have hnotBnd : ¬ ∃ t : Fin r, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val j1)) := by
              rintro ⟨t, rfl⟩
              simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hse
              rcases hse with h1 | h1 <;> exact (mem_interiorSites_iff D s.val).mp hsInt
                (h1 ▸ D.boundary.owner_boundary _)
            by_cases h12 : e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2
            · rw [ite_eq_left (by tauto), ite_eq_left h12]
            · rw [ite_eq_right (by tauto), ite_eq_right h12]
          · let r' := D.B - r
            have hstep_r' : ownerStep D r' j2 = j1 := by
              rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
              apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt j1.isLt]
            have hadj1' : VoronoiAdjacent D.center (D.boundary.owner j2) s.val :=
              ⟨hadj_j2.1.symm, hadj_j2.2.choose, hadj_j2.2.choose_spec.2, hadj_j2.2.choose_spec.1⟩
            have hadj2' : VoronoiAdjacent D.center s.val (D.boundary.owner (ownerStep D r' j2)) := by
              rw [hstep_r']
              exact ⟨hadj_j1.1.symm, hadj_j1.2.choose, hadj_j1.2.choose_spec.2, hadj_j1.2.choose_spec.1⟩
            obtain ⟨S_br, hPure, hCoeff⟩ :=
              bridge_insideSites_empty_of_a0 D hT ha0 j2 (by omega) (by omega) hsInt hadj1' hadj2'
            have he1 : edgeOfAdjacent hadj1' = edgeOfAdjacent hadj_j2 :=
              Subtype.ext (by simp [edgeOfAdjacent, Finset.pair_comm])
            have he2 : edgeOfAdjacent hadj2' = edgeOfAdjacent hadj_j1 :=
              Subtype.ext (by simp [edgeOfAdjacent, hstep_r', Finset.pair_comm])
            refine ⟨S_br, hPure, fun e hse => ?_⟩
            rw [hCoeff e, he1, he2]
            have hnotBnd : ¬ ∃ t : Fin r', e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val j2)) := by
              rintro ⟨t, rfl⟩
              simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hse
              rcases hse with h1 | h1 <;> exact (mem_interiorSites_iff D s.val).mp hsInt
                (h1 ▸ D.boundary.owner_boundary _)
            by_cases h12 : e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2
            · rw [ite_eq_left (by tauto), ite_eq_left h12]
            · rw [ite_eq_right (by tauto), ite_eq_right h12]
        obtain ⟨S_br, hPureBr, hCoeffBr⟩ := hexBr
        -- Track membership `(F i).val ∈ S_br` around the star cycle of `s`.
        have hstep_toggle (i : Fin k) :
            faceIndicator D S_br (F i).val + faceIndicator D S_br (F (finRotate k i)).val =
              if finRotate k i = ip ∨ finRotate k i = iq then 1 else 0 := by
          let j := finRotate k i
          let e := edgeOfAdjacent (nbr j).property
          have hse : s.val ∈ e.val := by simp [e, edgeOfAdjacent]
          have htouch_i : touch (F i).val e := by
            change ({s.val, (nbr j).val} : Finset _) ⊆ (F i).val.val
            rw [hverts i]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> tauto
          have htouch_j : touch (F j).val e := by
            change ({s.val, (nbr j).val} : Finset _) ⊆ (F j).val.val
            rw [hverts j]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> tauto
          have hFne : (F i).val ≠ (F j).val := fun hEq => by
            have hij : i = j := F.injective (Subtype.ext hEq)
            have hv := congrArg Fin.val hij
            dsimp [j] at hv; rw [finRotate_val] at hv
            have hi := i.isLt
            by_cases hlt : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
          have hfilt_eq : Finset.univ.filter (fun f : D.Face => touch f e) = {(F i).val, (F j).val} := by
            have hsub : ({(F i).val, (F j).val} : Finset D.Face) ⊆
                Finset.univ.filter (fun f : D.Face => touch f e) := by
              intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch_i⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htouch_j⟩
            have hle2 : (Finset.univ.filter (fun f : D.Face => touch f e)).card ≤ 2 := by
              convert touching_faces_card_le_two D.normalizedCover e
            have hc2 : ({(F i).val, (F j).val} : Finset D.Face).card = 2 := Finset.card_pair hFne
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hsum_e : edgeCoefficient (faceIndicator D S_br) e =
              faceIndicator D S_br (F i).val + faceIndicator D S_br (F j).val := by
            rw [edgeCoefficient_eq_filter, hfilt_eq, Finset.sum_pair hFne]
          rw [← hsum_e, hCoeffBr e hse]
          have hiff : (e = edgeOfAdjacent hadj_j1 ∨ e = edgeOfAdjacent hadj_j2) ↔ (j = ip ∨ j = iq) := by
            constructor
            · rintro (h1 | h2)
              · left; apply hnbr_inj; apply Subtype.ext
                have hval := congrArg Subtype.val h1
                change ({s.val, (nbr j).val} : Finset _) = {D.boundary.owner j1, s.val} at hval
                have hm : (nbr j).val ∈ ({D.boundary.owner j1, s.val} : Finset _) := by rw [← hval]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with hEq | hEq
                · exact hEq.trans hj1
                · exact ((nbr j).property.1 hEq.symm).elim
              · right; apply hnbr_inj; apply Subtype.ext
                have hval := congrArg Subtype.val h2
                change ({s.val, (nbr j).val} : Finset _) = {s.val, D.boundary.owner j2} at hval
                have hm : (nbr j).val ∈ ({s.val, D.boundary.owner j2} : Finset _) := by rw [← hval]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with hEq | hEq
                · exact ((nbr j).property.1 hEq.symm).elim
                · exact hEq.trans hj2
            · rintro (hEq | hEq)
              · left; apply Subtype.ext; change ({s.val, (nbr j).val} : Finset _) = _
                rw [hEq, ← hj1, Finset.pair_comm]; rfl
              · right; apply Subtype.ext; change ({s.val, (nbr j).val} : Finset _) = _
                rw [hEq, ← hj2]; rfl
          by_cases hcond : j = ip ∨ j = iq
          · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]
        -- Walk from `F iu` to `F iv`: crosses `ip` ONCE (`t = t1`) and NEVER crosses `iq`.
        have hIu_ne_Iv : faceIndicator D S_br (F iu).val ≠ faceIndicator D S_br (F iv).val := by
          have hp_val : ip.val = (iu.val + t1) % k := hiter_val iu t1
          have hq_val : iq.val = (iu.val + (d1 + t2)) % k := by
            dsimp only [iq]; rw [hiter_val, ← hreach1, hiter_val, Nat.mod_add_mod, Nat.add_assoc]
          have hwalk : ∀ m ≤ d1,
              faceIndicator D S_br (F ((finRotate k)^[m] iu)).val =
                faceIndicator D S_br (F iu).val + (if t1 ≤ m then 1 else 0) := by
            intro m
            induction m with
            | zero =>
              intro _; simp [show ¬ t1 ≤ 0 by omega]
            | succ m ih =>
              intro hm
              have hprev := ih (by omega)
              have hstep := hstep_toggle ((finRotate k)^[m] iu)
              have hrot_eq : finRotate k ((finRotate k)^[m] iu) = (finRotate k)^[m + 1] iu :=
                (Function.iterate_succ_apply' (finRotate k) m iu).symm
              rw [hrot_eq] at hstep
              have hnot_iq : (finRotate k)^[m + 1] iu ≠ iq := by
                intro hEq
                have hv := congrArg Fin.val hEq
                rw [hiter_val iu (m + 1), hq_val] at hv
                have h2 : (m + 1) % k = (d1 + t2) % k := by
                  have := congrArg (fun z => (z + (k - iu.val % k)) % k) hv
                  have hiu_lt := iu.isLt
                  simp only [Nat.mod_eq_of_lt hiu_lt] at this
                  rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
                  have ha1 : iu.val + (m + 1) + (k - iu.val) = (m + 1) + k := by omega
                  have ha2 : iu.val + (d1 + t2) + (k - iu.val) = (d1 + t2) + k := by omega
                  rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this
                  exact this
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
                omega
              have his_ip : (finRotate k)^[m + 1] iu = ip ↔ m + 1 = t1 := by
                constructor
                · intro hEq
                  have hv := congrArg Fin.val hEq
                  rw [hiter_val iu (m + 1), hp_val] at hv
                  have h2 : (m + 1) % k = t1 % k := by
                    have := congrArg (fun z => (z + (k - iu.val % k)) % k) hv
                    have hiu_lt := iu.isLt
                    simp only [Nat.mod_eq_of_lt hiu_lt] at this
                    rw [Nat.mod_add_mod, Nat.mod_add_mod] at this
                    have ha1 : iu.val + (m + 1) + (k - iu.val) = (m + 1) + k := by omega
                    have ha2 : iu.val + t1 + (k - iu.val) = t1 + k := by omega
                    rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right] at this
                    exact this
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
                  exact h2
                · intro hEq; dsimp only [ip]; rw [hEq]
              -- Solve in `ZMod 2` using `hstep` and `hprev`
              have hsol : faceIndicator D S_br (F ((finRotate k)^[m + 1] iu)).val =
                  faceIndicator D S_br (F ((finRotate k)^[m] iu)).val +
                    (if m + 1 = t1 then 1 else 0) := by
                have hcond : ((finRotate k)^[m + 1] iu = ip ∨ (finRotate k)^[m + 1] iu = iq) ↔
                    m + 1 = t1 :=
                  ⟨fun h => h.elim his_ip.mp (fun h2 => (hnot_iq h2).elim), fun h => Or.inl (his_ip.mpr h)⟩
                rw [show (if (finRotate k)^[m + 1] iu = ip ∨ (finRotate k)^[m + 1] iu = iq
                  then (1 : ZMod 2) else 0) = if m + 1 = t1 then 1 else 0 by
                    by_cases hc : m + 1 = t1
                    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
                    · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]] at hstep
                have hcancel : ∀ a b c : ZMod 2, a + b = c → b = a + c := fun a b c hab => by
                  rw [← hab, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                exact hcancel _ _ _ hstep
              rw [hsol, hprev, add_assoc]
              congr 1
              by_cases hlt : m + 1 < t1
              · simp [show ¬ t1 ≤ m by omega, show ¬ m + 1 = t1 by omega, show ¬ t1 ≤ m + 1 by omega]
              · by_cases heq : m + 1 = t1
                · simp [show ¬ t1 ≤ m by omega, heq]
                · simp [show t1 ≤ m by omega, heq, show t1 ≤ m + 1 by omega]
          have hfin := hwalk d1 le_rfl
          rw [hreach1, ite_eq_left (by omega)] at hfin
          intro hEq; rw [hEq] at hfin
          have h01 : (0 : ZMod 2) = 1 := by
            have := congrArg (fun z => faceIndicator D S_br (F iv).val + z) hfin
            simp [← add_assoc, CharTwo.add_self_eq_zero] at this
          exact zero_ne_one h01
        -- Therefore ONE of `(F iu).val` or `(F iv).val` lies in `S_br`, forcing `u` or `v` into `BoundarySites D`.
        have hone_in : (F iu).val ∈ S_br ∨ (F iv).val ∈ S_br := by
          by_contra hneither; push Not at hneither
          apply hIu_ne_Iv
          simp [faceIndicator, hneither.1, hneither.2]
        rcases hone_in with huIn | hvIn
        · have huMem : u.val ∈ (F iu).val.val := by
            rw [hverts iu, congrArg Subtype.val hiu]; simp
          rcases Finset.mem_insert.mp (hPureBr _ huIn huMem) with hEq | huB
          · exact hsu.1 hEq.symm
          · exact (mem_interiorSites_iff D u.val).mp ((interiorSites_eq D).symm ▸ u.property) huB
        · have hvMem : v.val ∈ (F iv).val.val := by
            rw [hverts iv, congrArg Subtype.val hiv]; simp
          rcases Finset.mem_insert.mp (hPureBr _ hvIn hvMem) with hEq | hvB
          · exact hsv.1 hEq.symm
          · exact (mem_interiorSites_iff D v.val).mp ((interiorSites_eq D).symm ▸ v.property) hvB

/-- **Unconditional `CoreBlockCover D` Constructor Directly from Raw `D`**:
for EVERY strict `30`-disk Voronoi competitor `D` with `ResidualTarget D` and
`attachedLeafCount D = 0` (NO `oooBoundaryEdges D = ∅` assumption, NO `e_1 = 0`,
NO `e_2 = 0`, NO `2 ≤ deepCount D` needed!), the origin-rooted 2-connected central
block covers ALL of `D.interiorSites`. -/
noncomputable def coreBlockCover_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0) :
    CoreBlockCover D := by
  have hrootEx := exists_origin_deep_site D hT
  let v0 : Fin D.m := hrootEx.choose
  have hv0D : v0 ∈ DeepSites D := hrootEx.choose_spec.1
  let root : InteriorVertex D.center :=
    ⟨v0, (interiorSites_eq D) ▸ DeepSites_subset_interior D hv0D⟩
  refine ⟨root, hv0D, ?_⟩
  refine Finset.Subset.antisymm ?_ ?_
  · exact (interiorSites_eq D).symm ▸
      DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset root
  · intro x hx
    let vx : InteriorVertex D.center := ⟨x, (interiorSites_eq D) ▸ hx⟩
    exact (DiskCovering.Geometry.CentralPatch.CentralRootBlock.mem_originalBlock root vx).mpr
      ((Combinatorics.RootBlock.mem_block (adj D.center)).mpr
        ⟨interior_graph_connected D hT root vx,
         fun s hsr hsx => interior_noncut_of_a0 D hT ha0 s root vx hsr.symm hsx.symm
           (interior_graph_connected D hT root vx)⟩)

/-! ## Section 4A: Generic Cyclic Chaining of Disjoint Boundary Excision Blocks -/

/-- Every `K4ExcisionBlock D` has `1 ≤ stepLen ≤ 3`. -/
theorem block_stepLen_bounds {D : RadialStrictVoronoiCover 30 radius}
    (b : K4ExcisionBlock D) : 1 ≤ b.stepLen ∧ b.stepLen ≤ 3 := by
  cases b <;> simp [K4ExcisionBlock.stepLen]

/-- Every `K4ExcisionBlock D` covers the exact contiguous cyclic arc
`{ownerStep D t b.startIdx | t: Fin b.stepLen}`. -/
theorem block_excisedBndEdges_eq_image {D : RadialStrictVoronoiCover 30 radius}
    (b : K4ExcisionBlock D) :
    b.excisedBndEdges =
      (Finset.univ : Finset (Fin b.stepLen)).image (fun t => ownerStep D t.val b.startIdx) := by
  cases b with
  | ordinary k =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j; simp only [Finset.mem_singleton, Finset.mem_image]
    exact ⟨fun h => ⟨0, Finset.mem_univ _, h.symm⟩, fun ⟨t, _, ht⟩ => by fin_cases t; exact ht.symm⟩
  | singleEar kEar _ =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hj | hj)
      · exact ⟨0, Finset.mem_univ _, hj.symm⟩
      · exact ⟨1, Finset.mem_univ _, (ownerNext_ownerPrev D kEar).trans hj.symm⟩
    · rintro ⟨t, _, rfl⟩
      fin_cases t
      · left; rfl
      · right; exact ownerNext_ownerPrev D kEar
  | forwardQuad kEar _ =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hj | hj | hj)
      · exact ⟨0, Finset.mem_univ _, hj.symm⟩
      · exact ⟨1, Finset.mem_univ _, (ownerNext_ownerPrev D kEar).trans hj.symm⟩
      · exact ⟨2, Finset.mem_univ _, (ownerStep_two_ownerPrev D kEar).trans hj.symm⟩
    · rintro ⟨t, _, rfl⟩
      fin_cases t
      · left; rfl
      · right; left; exact ownerNext_ownerPrev D kEar
      · right; right; exact ownerStep_two_ownerPrev D kEar
  | backwardQuad kEar _ =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    have h1 : ownerStep D 1 (ownerPrev D (ownerPrev D kEar)) = ownerPrev D kEar :=
      ownerNext_ownerPrev D (ownerPrev D kEar)
    have h2 : ownerStep D 2 (ownerPrev D (ownerPrev D kEar)) = kEar := by
      change D.boundary.next (ownerStep D 1 (ownerPrev D (ownerPrev D kEar))) = kEar
      rw [h1]; exact ownerNext_ownerPrev D kEar
    constructor
    · rintro (hj | hj | hj)
      · exact ⟨0, Finset.mem_univ _, hj.symm⟩
      · exact ⟨1, Finset.mem_univ _, h1.trans hj.symm⟩
      · exact ⟨2, Finset.mem_univ _, h2.trans hj.symm⟩
    · rintro ⟨t, _, rfl⟩
      fin_cases t
      · left; rfl
      · right; left; exact h1
      · right; right; exact h2
  | leaf4 lf _ =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hj | hj)
      · exact ⟨0, Finset.mem_univ _, hj.symm⟩
      · exact ⟨1, Finset.mem_univ _, hj.symm⟩
    · rintro ⟨t, _, rfl⟩
      fin_cases t
      · left; rfl
      · right; rfl
  | leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ _ =>
    simp only [K4ExcisionBlock.excisedBndEdges, K4ExcisionBlock.stepLen, K4ExcisionBlock.startIdx]
    ext j
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hj | hj | hj)
      · exact ⟨0, Finset.mem_univ _, hj.symm⟩
      · exact ⟨1, Finset.mem_univ _, hj.symm⟩
      · exact ⟨2, Finset.mem_univ _, hj.symm⟩
    · rintro ⟨t, _, rfl⟩
      fin_cases t
      · left; rfl
      · right; left; rfl
      · right; right; rfl

theorem block_excisedBndEdges_card {D : RadialStrictVoronoiCover 30 radius}
    (b : K4ExcisionBlock D) : b.excisedBndEdges.card = b.stepLen := by
  have h7 := seven_le_boundary D
  have hle := (block_stepLen_bounds b).2
  rw [block_excisedBndEdges_eq_image b,
    Finset.card_image_of_injective _ (ownerStep_injOn D b.startIdx (by omega))]
  simp

theorem block_excisedLeaves_subset_shell {D : RadialStrictVoronoiCover 30 radius}
    (b : K4ExcisionBlock D) : b.excisedLeaves ⊆ ShellSites D := by
  cases b with
  | leaf4 lf _ => exact Finset.singleton_subset_iff.mpr lf.x_shell
  | leaf4Cm4 _ _ _ hSh _ _ _ _ _ _ _ => exact Finset.singleton_subset_iff.mpr hSh
  | ordinary _ | singleEar _ _ | forwardQuad _ _ | backwardQuad _ _ => exact Finset.empty_subset _

/-- Cast a `K4ExcisedComplex D B1` along a definitional/propositional length equality `B1 = B2`. -/
noncomputable def castExcisedComplex {D : RadialStrictVoronoiCover 30 radius} {B1 B2 : ℕ}
    (h : B1 = B2) (E : K4ExcisedComplex D B1) : K4ExcisedComplex D B2 := by
  subst h; exact E

theorem castExcisedComplex_blocks {D : RadialStrictVoronoiCover 30 radius} {B1 B2 : ℕ}
    (h : B1 = B2) (E : K4ExcisedComplex D B1) (i : Fin B2) :
    (castExcisedComplex h E).blocks i = E.blocks (i.cast h.symm) := by
  subst h; rfl

/-- **Generic Cyclic Chaining Constructor (`excisedComplex_of_block_partition`)**:
any finite partition `S_blk: Finset (K4ExcisionBlock D)` of `Fin D.B` into
boundary-disjoint, face-disjoint, leaf-disjoint excision blocks automatically
chains into a single closed cycle `E: K4ExcisedComplex D S_blk.card` whose blocks
biject with `S_blk`. -/
noncomputable def excisedComplex_of_block_partition
    (D : RadialStrictVoronoiCover 30 radius)
    (S_blk : Finset (K4ExcisionBlock D))
    (hDisjBnd : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint
      K4ExcisionBlock.excisedBndEdges)
    (hCovBnd : S_blk.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ)
    (hDisjFaces : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint
      K4ExcisionBlock.excisedFaces)
    (hDisjLeaves : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint
      K4ExcisionBlock.excisedLeaves) :
    { E : K4ExcisedComplex D S_blk.card //
      (∀ i : Fin S_blk.card, E.blocks i ∈ S_blk) ∧
      Finset.univ.image E.blocks = S_blk } := by
  have h7 := seven_le_boundary D
  have hNe : S_blk.Nonempty := by
    have h0 : (⟨0, D.boundary.count_pos⟩ : Fin D.B) ∈ S_blk.biUnion K4ExcisionBlock.excisedBndEdges := by
      rw [hCovBnd]; exact Finset.mem_univ _
    obtain ⟨b, hb, _⟩ := Finset.mem_biUnion.mp h0
    exact ⟨b, hb⟩
  have hexBlk (k : Fin D.B) : ∃ b ∈ S_blk, k ∈ b.excisedBndEdges := by
    have hk : k ∈ S_blk.biUnion K4ExcisionBlock.excisedBndEdges := by rw [hCovBnd]; exact Finset.mem_univ k
    exact Finset.mem_biUnion.mp hk
  have huniqBlk (k : Fin D.B) {b1 b2 : K4ExcisionBlock D}
      (h1 : b1 ∈ S_blk) (h2 : b2 ∈ S_blk)
      (hk1 : k ∈ b1.excisedBndEdges) (hk2 : k ∈ b2.excisedBndEdges) : b1 = b2 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hDisjBnd h1 h2 hne) hk1 hk2
  let blkOf (k : Fin D.B) : ↥S_blk := ⟨(hexBlk k).choose, (hexBlk k).choose_spec.1⟩
  have hmemBlkOf (k : Fin D.B) : k ∈ (blkOf k).val.excisedBndEdges := (hexBlk k).choose_spec.2
  let nextBlk : ↥S_blk → ↥S_blk := fun b => blkOf (ownerStep D b.val.stepLen b.val.startIdx)
  have hnext_start (b : ↥S_blk) :
      (nextBlk b).val.startIdx = ownerStep D b.val.stepLen b.val.startIdx := by
    let kNext := ownerStep D b.val.stepLen b.val.startIdx
    let b' := nextBlk b
    have hkMem : kNext ∈ b'.val.excisedBndEdges := hmemBlkOf kNext
    rw [block_excisedBndEdges_eq_image b'.val] at hkMem
    obtain ⟨t, _, htEq⟩ := Finset.mem_image.mp hkMem
    by_cases ht0 : t.val = 0
    · rw [ht0] at htEq; exact htEq
    · exfalso
      have hlen_b := block_stepLen_bounds b.val
      have hlen_b' := block_stepLen_bounds b'.val
      have hprev_b' : ownerStep D (t.val - 1) b'.val.startIdx = ownerPrev D kNext := by
        have hs : D.boundary.next (ownerStep D (t.val - 1) b'.val.startIdx) = kNext := by
          have := (Function.iterate_succ_apply' D.boundary.next (t.val - 1) b'.val.startIdx).symm
          rw [show (t.val - 1).succ = t.val by omega] at this
          exact this.trans htEq
        rw [← hs]; exact (ownerPrev_ownerNext D _).symm
      have hprev_b : ownerStep D (b.val.stepLen - 1) b.val.startIdx = ownerPrev D kNext := by
        have hs : D.boundary.next (ownerStep D (b.val.stepLen - 1) b.val.startIdx) = kNext := by
          have := (Function.iterate_succ_apply' D.boundary.next (b.val.stepLen - 1) b.val.startIdx).symm
          rw [show (b.val.stepLen - 1).succ = b.val.stepLen by omega] at this
          exact this
        rw [← hs]; exact (ownerPrev_ownerNext D _).symm
      have hmem1 : ownerPrev D kNext ∈ b.val.excisedBndEdges := by
        rw [block_excisedBndEdges_eq_image b.val]
        exact Finset.mem_image.mpr ⟨⟨b.val.stepLen - 1, by omega⟩, Finset.mem_univ _, hprev_b⟩
      have hmem2 : ownerPrev D kNext ∈ b'.val.excisedBndEdges := by
        rw [block_excisedBndEdges_eq_image b'.val]
        exact Finset.mem_image.mpr ⟨⟨t.val - 1, by omega⟩, Finset.mem_univ _, hprev_b'⟩
      have hbb' : b = b' := Subtype.ext (huniqBlk _ b.property b'.property hmem1 hmem2)
      have hstepEq : b'.val.stepLen = b.val.stepLen :=
        congrArg (fun x : ↥S_blk => x.val.stepLen) hbb'.symm
      have hstartEq : b'.val.startIdx = b.val.startIdx :=
        congrArg (fun x : ↥S_blk => x.val.startIdx) hbb'.symm
      have hn_lt : t.val < b.val.stepLen := hstepEq ▸ t.isLt
      have hn_eq : ownerStep D t.val b.val.startIdx = kNext := hstartEq ▸ htEq
      have hsh : boundaryShift D b.val.startIdx t.val = boundaryShift D b.val.startIdx b.val.stepLen := by
        rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact hn_eq
      have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D b.val.startIdx (by omega) (by omega)).mp hsh
      omega
  have hnext_inj : Function.Injective nextBlk := by
    intro b1 b2 hEq
    have hst : ownerStep D b1.val.stepLen b1.val.startIdx =
        ownerStep D b2.val.stepLen b2.val.startIdx := by
      rw [← hnext_start b1, ← hnext_start b2, hEq]
    have hprev (b : ↥S_blk) :
        ownerPrev D (ownerStep D b.val.stepLen b.val.startIdx) ∈ b.val.excisedBndEdges := by
      have hlen := block_stepLen_bounds b.val
      have hs : D.boundary.next (ownerStep D (b.val.stepLen - 1) b.val.startIdx) =
          ownerStep D b.val.stepLen b.val.startIdx := by
        have := (Function.iterate_succ_apply' D.boundary.next (b.val.stepLen - 1) b.val.startIdx).symm
        rwa [show (b.val.stepLen - 1).succ = b.val.stepLen by omega] at this
      rw [← hs, ownerPrev_ownerNext, block_excisedBndEdges_eq_image b.val]
      exact Finset.mem_image.mpr ⟨⟨b.val.stepLen - 1, by omega⟩, Finset.mem_univ _, rfl⟩
    exact Subtype.ext (huniqBlk _ b1.property b2.property (hprev b1) (hst ▸ hprev b2))
  let b0 : ↥S_blk := ⟨hNe.choose, hNe.choose_spec⟩
  have hper : b0 ∈ Function.periodicPts nextBlk := by
    have hfin := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => nextBlk^[n] b0)
    obtain ⟨m, n, hmn, hEq⟩ := hfin
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm hEq.symm (by omega)
    refine ⟨n - m, by omega, ?_⟩
    have hiter : nextBlk^[m] (nextBlk^[n - m] b0) = nextBlk^[m] b0 := by
      rw [← Function.iterate_add_apply, show m + (n - m) = n by omega, hEq]
    exact (hnext_inj.iterate m) hiter
  let p := Function.minimalPeriod nextBlk b0
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let cumLen : ℕ → ℕ := fun m => ∑ j : Fin m, (nextBlk^[j.val] b0).val.stepLen
  have hcum_step (m : ℕ) :
      (nextBlk^[m] b0).val.startIdx = ownerStep D (cumLen m) b0.val.startIdx := by
    induction m with
    | zero => simp [cumLen, ownerStep]
    | succ m ih =>
      rw [Function.iterate_succ_apply', hnext_start, ih, ownerStep_add]
      congr 1
      unfold cumLen; exact (Fin.sum_univ_castSucc (fun j : Fin (m + 1) => (nextBlk^[j.val] b0).val.stepLen)).symm
  have hcyc_inj : Function.Injective (fun j : Fin p => nextBlk^[j.val] b0) := fun x y hxy =>
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod x.isLt y.isLt hxy)
  have hcum_le_B : cumLen p ≤ D.B := by
    let cycSet : Finset (K4ExcisionBlock D) := Finset.univ.image (fun j : Fin p => (nextBlk^[j.val] b0).val)
    have hcycSub : cycSet ⊆ S_blk := by
      intro b hb; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; exact (nextBlk^[j.val] b0).property
    have hdisjC : (↑cycSet : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedBndEdges :=
      hDisjBnd.subset hcycSub
    have hcard_u : (cycSet.biUnion K4ExcisionBlock.excisedBndEdges).card = cumLen p := by
      rw [Finset.card_biUnion hdisjC,
        Finset.sum_image (fun x _ y _ hxy => hcyc_inj (Subtype.ext hxy))]
      refine Finset.sum_congr rfl fun j _ => block_excisedBndEdges_card (nextBlk^[j.val] b0).val
    have hle := Finset.card_le_univ (cycSet.biUnion K4ExcisionBlock.excisedBndEdges)
    rw [hcard_u, Fintype.card_fin] at hle; exact hle
  have hcum_pos : 1 ≤ cumLen p := by
    have h1 := (block_stepLen_bounds (nextBlk^[0] b0).val).1
    have hle : (nextBlk^[0] b0).val.stepLen ≤ cumLen p :=
      Finset.single_le_sum (f := fun j : Fin p => (nextBlk^[j.val] b0).val.stepLen)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, hp_pos⟩)
    omega
  have hcum_eq_B : cumLen p = D.B := by
    have hret : nextBlk^[p] b0 = b0 := Function.iterate_minimalPeriod
    have hst : ownerStep D (cumLen p) b0.val.startIdx = b0.val.startIdx := by
      rw [← hcum_step p, hret]
    by_contra hne
    have hlt : cumLen p < D.B := by omega
    have hsh : boundaryShift D b0.val.startIdx (cumLen p) = boundaryShift D b0.val.startIdx 0 := by
      rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact hst
    have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D b0.val.startIdx hlt D.boundary.count_pos).mp hsh
    omega
  let cycSet : Finset (K4ExcisionBlock D) := Finset.univ.image (fun j : Fin p => (nextBlk^[j.val] b0).val)
  have hcycSub : cycSet ⊆ S_blk := by
    intro b hb; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; exact (nextBlk^[j.val] b0).property
  have hcycCov : cycSet.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (hDisjBnd.subset hcycSub),
      Finset.sum_image (fun x _ y _ hxy => hcyc_inj (Subtype.ext hxy))]
    calc (∑ j : Fin p, (nextBlk^[j.val] b0).val.excisedBndEdges.card)
        = cumLen p := Finset.sum_congr rfl fun j _ => block_excisedBndEdges_card (nextBlk^[j.val] b0).val
      _ = D.B := hcum_eq_B
      _ = Fintype.card (Fin D.B) := (Fintype.card_fin D.B).symm
  have hcycEq : cycSet = S_blk := by
    refine Finset.Subset.antisymm hcycSub fun b hb => ?_
    have hk : b.startIdx ∈ b.excisedBndEdges := by
      rw [block_excisedBndEdges_eq_image b]
      exact Finset.mem_image.mpr ⟨⟨0, (block_stepLen_bounds b).1⟩, Finset.mem_univ _, rfl⟩
    have hkC : b.startIdx ∈ cycSet.biUnion K4ExcisionBlock.excisedBndEdges := by
      rw [hcycCov]; exact Finset.mem_univ _
    obtain ⟨b', hb', hkb'⟩ := Finset.mem_biUnion.mp hkC
    have hEq := huniqBlk b.startIdx hb (hcycSub hb') hk hkb'
    exact hEq ▸ hb'
  have hp_card : p = S_blk.card := by
    rw [← hcycEq, Finset.card_image_of_injective _ (fun x y hxy => hcyc_inj (Subtype.ext hxy)),
      Finset.card_univ, Fintype.card_fin]
  let blocks : Fin S_blk.card → K4ExcisionBlock D := fun i =>
    (nextBlk^[i.val] b0).val
  have hblocks_inj : Function.Injective blocks := fun x y hxy => by
    have h1 := hcyc_inj (a₁ := ⟨x.val, by omega⟩) (a₂ := ⟨y.val, by omega⟩) (Subtype.ext hxy)
    exact Fin.ext (show x.val = y.val from congrArg (fun z : Fin p => z.val) h1)
  have hblocks_img : Finset.univ.image blocks = S_blk := by
    refine Eq.trans ?_ hcycEq
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, cycSet, blocks]
    exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.val, by omega⟩, hi⟩, fun ⟨j, hj⟩ => ⟨⟨j.val, by omega⟩, hj⟩⟩
  have hchained : ∀ i : Fin S_blk.card,
      ownerStep D (blocks i).stepLen (blocks i).startIdx =
        (blocks (finRotate S_blk.card i)).startIdx := by
    intro i
    dsimp only [blocks]
    rw [← hnext_start (nextBlk^[i.val] b0)]
    have hrot : (finRotate S_blk.card i).val = (i.val + 1) % p := by
      rw [finRotate_val, hp_card]
    have hstep : nextBlk (nextBlk^[i.val] b0) = nextBlk^[((finRotate S_blk.card i).val)] b0 := by
      rw [hrot, ← Function.iterate_succ_apply' nextBlk i.val b0]
      exact Function.iterate_mod_minimalPeriod_eq.symm
    exact congrArg (fun x : ↥S_blk => x.val.startIdx) hstep
  refine ⟨⟨blocks, hchained, ?_, ?_, ?_, ?_, fun i => block_excisedLeaves_subset_shell (blocks i)⟩,
    fun i => (nextBlk^[i.val] b0).property, hblocks_img⟩
  · intro i _ j _ hij
    exact hDisjBnd (nextBlk^[i.val] b0).property (nextBlk^[j.val] b0).property (hblocks_inj.ne hij)
  · have hbi : (Finset.univ.image blocks).biUnion K4ExcisionBlock.excisedBndEdges =
        Finset.univ.biUnion (fun i => (blocks i).excisedBndEdges) := by
      ext k; simp
    rw [← hbi, hblocks_img, hCovBnd]
  · intro i _ j _ hij
    exact hDisjFaces (nextBlk^[i.val] b0).property (nextBlk^[j.val] b0).property (hblocks_inj.ne hij)
  · intro i _ j _ hij
    exact hDisjLeaves (nextBlk^[i.val] b0).property (nextBlk^[j.val] b0).property (hblocks_inj.ne hij)

/-! ## Section 4B: Unconditional Ear/Quad Excision Complex (`a = 0` & Clean Boundaries) -/

/-- Canonical `K4ExcisionBlock D` for any raw `OOO` ear tip `k` (`isRawOOOEars D k`). -/
noncomputable def earQuadBlockOf (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) (hk : isRawOOOEars D k) : K4ExcisionBlock D :=
  if hF : isForwardQuadCap D k then K4ExcisionBlock.forwardQuad k hF
  else if hB : isBackwardQuadCap D k then K4ExcisionBlock.backwardQuad k hB
  else K4ExcisionBlock.singleEar k hk

theorem earQuadBlockOf_bndEdges (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) (hk : isRawOOOEars D k) :
    (earQuadBlockOf D k hk).excisedBndEdges = earOwnedEdges D k := by
  unfold earQuadBlockOf earOwnedEdges
  by_cases hF : isForwardQuadCap D k
  · simp only [hF, ↓reduceDIte, ↓reduceIte, K4ExcisionBlock.excisedBndEdges, boundaryPrev_eq_ownerPrev]
  · by_cases hB : isBackwardQuadCap D k
    · simp only [hF, hB, ↓reduceDIte, ↓reduceIte, K4ExcisionBlock.excisedBndEdges,
        boundaryPrev_eq_ownerPrev]
    · simp only [hF, hB, ↓reduceDIte, ↓reduceIte, K4ExcisionBlock.excisedBndEdges,
        boundaryPrev_eq_ownerPrev]

theorem earQuadBlockOf_zeroFootprintBalance (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {W : GlobalDualWeights D}
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (k : Fin D.B) (hk : isRawOOOEars D k) :
    (earQuadBlockOf D k hk).ZeroFootprintBalance W := by
  unfold earQuadBlockOf
  by_cases hF : isForwardQuadCap D k
  · simp only [hF, ↓reduceDIte]
    exact K4ExcisionBlock.zeroFootprintBalance_forwardQuad hU hwL hwR k hF
  · by_cases hB : isBackwardQuadCap D k
    · simp only [hF, hB, ↓reduceDIte]
      exact K4ExcisionBlock.zeroFootprintBalance_backwardQuad hU hwL hwR k hB
    · simp only [hF, hB, ↓reduceDIte]
      exact K4ExcisionBlock.zeroFootprintBalance_singleEar hU hwL hwR k hk

/-- Every excised face `f` of `earQuadBlockOf D k hk` is `boundaryEdgeFace D j` for some
boundary edge `j`, and EVERY boundary edge `j'` whose endpoints both lie in `f.val`
belongs to `earOwnedEdges D k`. -/
theorem earQuadBlockOf_faces_owned_edges (D : RadialStrictVoronoiCover 30 radius)
    {k : Fin D.B} (hk : isRawOOOEars D k) {f : D.Face}
    (hf : f ∈ (earQuadBlockOf D k hk).excisedFaces) :
    (∃ j : Fin D.B, f = boundaryEdgeFace D j) ∧
    (∀ j : Fin D.B, f = boundaryEdgeFace D j → j ∈ earOwnedEdges D k) := by
  have h7 := seven_le_boundary D
  have hshift_ne (j0 : Fin D.B) (a b : ℕ) (ha : a < 7) (hb : b < 7) (hne : a ≠ b) :
      ownerStep D a j0 ≠ ownerStep D b j0 := by
    intro hEq
    have hsh : boundaryShift D j0 a = boundaryShift D j0 b := by
      rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact hEq
    exact hne ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j0 (by omega) (by omega)).mp hsh)
  have h_ear_face (j : Fin D.B) (hEq : boundaryEdgeFace D k = boundaryEdgeFace D j) :
      j = ownerPrev D k ∨ j = k := by
    have hval := rawOOOEars_face_val D hk
    rw [boundaryPrev_eq_ownerPrev] at hval
    have h1 : D.boundary.owner j ∈ (boundaryEdgeFace D k).val := hEq ▸ boundaryEdgeFace_mem_left D j
    have h2 : D.boundary.owner (D.boundary.next j) ∈ (boundaryEdgeFace D k).val :=
      hEq ▸ boundaryEdgeFace_mem_right D j
    rw [hval] at h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    let p := ownerPrev D k
    have hp0 : p = ownerStep D 0 p := rfl
    have hk1 : k = ownerStep D 1 p := (ownerNext_ownerPrev D k).symm
    have hk2 : D.boundary.next k = ownerStep D 2 p := (ownerStep_two_ownerPrev D k).symm
    rcases h1 with hj | hj | hj
    · exact Or.inl (D.owner_injective hj)
    · exact Or.inr (D.owner_injective hj)
    · exfalso
      have hjeq : j = D.boundary.next k := D.owner_injective hj
      have hj3 : D.boundary.next j = ownerStep D 3 p := by
        rw [hjeq, hk2]; exact (Function.iterate_succ_apply' D.boundary.next 2 p).symm
      rcases h2 with h2' | h2' | h2'
      · exact hshift_ne p 3 0 (by omega) (by omega) (by omega) (hj3.symm.trans ((D.owner_injective h2').trans hp0))
      · exact hshift_ne p 3 1 (by omega) (by omega) (by omega) (hj3.symm.trans ((D.owner_injective h2').trans hk1))
      · exact hshift_ne p 3 2 (by omega) (by omega) (by omega) (hj3.symm.trans ((D.owner_injective h2').trans hk2))
  unfold earQuadBlockOf at hf
  by_cases hF : isForwardQuadCap D k
  · simp only [hF, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · refine ⟨⟨k, rfl⟩, fun j hEq => ?_⟩
      unfold earOwnedEdges; simp only [hF, ↓reduceIte, boundaryPrev_eq_ownerPrev,
        Finset.mem_insert, Finset.mem_singleton]
      rcases h_ear_face j hEq with rfl | rfl <;> tauto
    · refine ⟨⟨D.boundary.next k, rfl⟩, fun j hEq => ?_⟩
      unfold earOwnedEdges; simp only [hF, ↓reduceIte, boundaryPrev_eq_ownerPrev,
        Finset.mem_insert, Finset.mem_singleton]
      right; right
      have hval := forwardQuadCap_face_val D hF
      rw [boundaryPrev_eq_ownerPrev] at hval
      have h1 : D.boundary.owner j ∈ (boundaryEdgeFace D (D.boundary.next k)).val :=
        hEq ▸ boundaryEdgeFace_mem_left D j
      have h2 : D.boundary.owner (D.boundary.next j) ∈ (boundaryEdgeFace D (D.boundary.next k)).val :=
        hEq ▸ boundaryEdgeFace_mem_right D j
      rw [hval] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      let p := ownerPrev D k
      have hp0 : p = ownerStep D 0 p := rfl
      have hk2 : D.boundary.next k = ownerStep D 2 p := (ownerStep_two_ownerPrev D k).symm
      have hk3 : boundaryShift D k 2 = ownerStep D 3 p := by
        rw [← ownerStep_eq_boundaryShift]
        change D.boundary.next (D.boundary.next k) = ownerStep D 3 p
        rw [hk2]; exact (Function.iterate_succ_apply' D.boundary.next 2 p).symm
      rcases h1 with hj | hj | hj
      · exfalso
        have hjeq : j = p := D.owner_injective hj
        have hj1 : D.boundary.next j = ownerStep D 1 p := by rw [hjeq]; rfl
        rcases h2 with h2' | h2' | h2'
        · exact hshift_ne p 1 0 (by omega) (by omega) (by omega) (hj1.symm.trans ((D.owner_injective h2').trans hp0))
        · exact hshift_ne p 1 2 (by omega) (by omega) (by omega) (hj1.symm.trans ((D.owner_injective h2').trans hk2))
        · exact hshift_ne p 1 3 (by omega) (by omega) (by omega) (hj1.symm.trans ((D.owner_injective h2').trans hk3))
      · exact D.owner_injective hj
      · exfalso
        have hjeq : j = boundaryShift D k 2 := D.owner_injective hj
        have hj4 : D.boundary.next j = ownerStep D 4 p := by
          rw [hjeq, hk3]; exact (Function.iterate_succ_apply' D.boundary.next 3 p).symm
        rcases h2 with h2' | h2' | h2'
        · exact hshift_ne p 4 0 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hp0))
        · exact hshift_ne p 4 2 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hk2))
        · exact hshift_ne p 4 3 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hk3))
  · by_cases hB : isBackwardQuadCap D k
    · simp only [hF, hB, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_insert,
        Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · refine ⟨⟨k, rfl⟩, fun j hEq => ?_⟩
        unfold earOwnedEdges; simp only [hF, hB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          Finset.mem_insert, Finset.mem_singleton]
        rcases h_ear_face j hEq with rfl | rfl <;> tauto
      · refine ⟨⟨ownerPrev D (ownerPrev D k), rfl⟩, fun j hEq => ?_⟩
        unfold earOwnedEdges; simp only [hF, hB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          Finset.mem_insert, Finset.mem_singleton]
        left
        have hval := backwardQuadCap_face_val D hB
        rw [boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev] at hval
        have h1 : D.boundary.owner j ∈ (boundaryEdgeFace D (ownerPrev D (ownerPrev D k))).val :=
          hEq ▸ boundaryEdgeFace_mem_left D j
        have h2 : D.boundary.owner (D.boundary.next j) ∈
            (boundaryEdgeFace D (ownerPrev D (ownerPrev D k))).val :=
          hEq ▸ boundaryEdgeFace_mem_right D j
        rw [hval] at h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        let p2 := ownerPrev D (ownerPrev D k)
        have hp0 : p2 = ownerStep D 0 p2 := rfl
        have hp1 : ownerPrev D k = ownerStep D 1 p2 := (ownerNext_ownerPrev D (ownerPrev D k)).symm
        have hk2 : k = ownerStep D 2 p2 := by
          change k = D.boundary.next (ownerStep D 1 p2); rw [← hp1]; exact (ownerNext_ownerPrev D k).symm
        have hk3 : D.boundary.next k = ownerStep D 3 p2 := by
          rw [hk2]; exact (Function.iterate_succ_apply' D.boundary.next 2 p2).symm
        rcases h1 with hj | hj | hj
        · exact D.owner_injective hj
        · exfalso
          have hjeq : j = ownerPrev D k := D.owner_injective hj
          have hj2 : D.boundary.next j = ownerStep D 2 p2 := by
            rw [hjeq, hp1]; exact (Function.iterate_succ_apply' D.boundary.next 1 p2).symm
          rcases h2 with h2' | h2' | h2'
          · exact hshift_ne p2 2 0 (by omega) (by omega) (by omega) (hj2.symm.trans ((D.owner_injective h2').trans hp0))
          · exact hshift_ne p2 2 1 (by omega) (by omega) (by omega) (hj2.symm.trans ((D.owner_injective h2').trans hp1))
          · exact hshift_ne p2 2 3 (by omega) (by omega) (by omega) (hj2.symm.trans ((D.owner_injective h2').trans hk3))
        · exfalso
          have hjeq : j = D.boundary.next k := D.owner_injective hj
          have hj4 : D.boundary.next j = ownerStep D 4 p2 := by
            rw [hjeq, hk3]; exact (Function.iterate_succ_apply' D.boundary.next 3 p2).symm
          rcases h2 with h2' | h2' | h2'
          · exact hshift_ne p2 4 0 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hp0))
          · exact hshift_ne p2 4 1 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hp1))
          · exact hshift_ne p2 4 3 (by omega) (by omega) (by omega) (hj4.symm.trans ((D.owner_injective h2').trans hk3))
    · simp only [hF, hB, ↓reduceDIte, K4ExcisionBlock.excisedFaces, Finset.mem_singleton] at hf
      subst hf
      refine ⟨⟨k, rfl⟩, fun j hEq => ?_⟩
      unfold earOwnedEdges; simp only [hF, hB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
        Finset.mem_insert, Finset.mem_singleton]
      exact h_ear_face j hEq

/-- **Unconditional Ear/Quad-Cap Excised Complex on Raw `D`**:
excises EVERY standalone single ear (`e_1`) and quadrilateral cap (`e_2`) from `D`'s
boundary cycle, producing `E: K4ExcisedComplex D (D.B - singleEarCount D - 2 * quadCapCount D)`
with no extra hypotheses on `D` (not even `ResidualTarget D` or `ha0`!), and unconditionally
satisfies `ZeroFootprintBalance W` for ANY zero-footprint `W` (in particular
`buildK4GlobalDualWeights D cert prices`). -/
noncomputable def k4ExcisedComplex_of_cover_earQuad
    (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) :
    { E : K4ExcisedComplex D (D.B - singleEarCount D - 2 * quadCapCount D) //
      (∀ i, (E.blocks i).excisedLeaves = ∅) ∧
      (∀ (W : GlobalDualWeights D), (∀ k, W.wL k = 0) → (∀ k, W.wR k = 0) →
        ∀ i, (E.blocks i).ZeroFootprintBalance W) } := by
  let earBlks : Finset (K4ExcisionBlock D) :=
    (rawOOOEars D).attach.image (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp k.property).2)
  let owned : Finset (Fin D.B) := (rawOOOEars D).biUnion (earOwnedEdges D)
  let ordBlks : Finset (K4ExcisionBlock D) :=
    (Finset.univ \ owned).image K4ExcisionBlock.ordinary
  let S_blk : Finset (K4ExcisionBlock D) := earBlks ∪ ordBlks
  have hear_stepLen (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : 2 ≤ b.stepLen := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    unfold earQuadBlockOf
    by_cases hF : isForwardQuadCap D k.val
    · simp [hF, K4ExcisionBlock.stepLen]
    · by_cases hB : isBackwardQuadCap D k.val
      · simp [hF, hB, K4ExcisionBlock.stepLen]
      · simp [hF, hB, K4ExcisionBlock.stepLen]
  have hord_stepLen (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.stepLen = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hDisjEO : Disjoint earBlks ordBlks := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have h1 := hear_stepLen b hb1; have h2 := hord_stepLen b hb2; omega
  have hear_inj : Function.Injective
      (fun k : ↥(rawOOOEars D) => earQuadBlockOf D k.val (Finset.mem_filter.mp k.property).2) := by
    intro k1 k2 hEq
    by_contra hne
    have hval : k1.val ≠ k2.val := fun h => hne (Subtype.ext h)
    have hdisj := earOwnedEdges_pairwiseDisjoint D k1.property k2.property hval
    have heqEdges : earOwnedEdges D k1.val = earOwnedEdges D k2.val := by
      rw [← earQuadBlockOf_bndEdges D k1.val (Finset.mem_filter.mp k1.property).2,
          ← earQuadBlockOf_bndEdges D k2.val (Finset.mem_filter.mp k2.property).2]
      exact congrArg K4ExcisionBlock.excisedBndEdges hEq
    have hneEmpty : (earOwnedEdges D k1.val).Nonempty := by
      have hc := earOwnedEdges_card D k1.val
      exact Finset.card_pos.mp (by split_ifs at hc <;> omega)
    obtain ⟨j, hj⟩ := hneEmpty
    exact Finset.disjoint_left.mp hdisj hj (heqEdges ▸ hj)
  have hord_inj : Function.Injective (K4ExcisionBlock.ordinary (D := D)) := fun x y h => by
    injection h
  have hS_card : S_blk.card = D.B - singleEarCount D - 2 * quadCapCount D := by
    rw [Finset.card_union_of_disjoint hDisjEO,
      Finset.card_image_of_injective _ hear_inj, Finset.card_attach,
      Finset.card_image_of_injective _ hord_inj]
    have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
      ext k; simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
      constructor
      · intro hr
        by_cases hq : isQuadCap D k
        · exact Or.inr hq
        · exact Or.inl ⟨hr, hq⟩
      · rintro (⟨hr, _⟩ | hq)
        · exact hr
        · rcases hq with hF | hB
          · exact hF.1
          · exact hB.1
    have hdisjSQ : Disjoint (singleEarIndices D) (quadCapIndices D) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2
    have hrawCard : (rawOOOEars D).card = singleEarCount D + quadCapCount D := by
      rw [hsplit, Finset.card_union_of_disjoint hdisjSQ]; rfl
    have hownedCard : owned.card = 2 * singleEarCount D + 3 * quadCapCount D := by
      rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D),
        Finset.sum_congr rfl fun k _ => earOwnedEdges_card D k,
        hsplit, Finset.sum_union hdisjSQ]
      have h1 : (∑ k ∈ singleEarIndices D, if isQuadCap D k then 3 else 2) = 2 * singleEarCount D := by
        calc _ = ∑ _k ∈ singleEarIndices D, 2 :=
                Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_filter.mp hk).2.2
          _ = 2 * singleEarCount D := by simp [singleEarCount, mul_comm]
      have h2 : (∑ k ∈ quadCapIndices D, if isQuadCap D k then 3 else 2) = 3 * quadCapCount D := by
        calc _ = ∑ _k ∈ quadCapIndices D, 3 :=
                Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.mp hk).2
          _ = 3 * quadCapCount D := by simp [quadCapCount, mul_comm]
      rw [h1, h2]
    have hownedLe : owned.card ≤ D.B := by
      have := Finset.card_le_univ owned; rwa [Fintype.card_fin] at this
    have hsdiff : (Finset.univ \ owned).card = D.B - owned.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ owned)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    rw [hrawCard, hsdiff, hownedCard]
    omega
  have hDisjBnd : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedBndEdges := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rcases Finset.mem_union.mp hb1 with h1 | h1 <;> rcases Finset.mem_union.mp hb2 with h2 | h2
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, earQuadBlockOf_bndEdges]
      exact earOwnedEdges_pairwiseDisjoint D k1.property k2.property
        (fun h => hne (by cases Subtype.ext h; rfl))
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
      intro hm
      exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_biUnion.mpr ⟨k1.val, k1.property, hm⟩)
    · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
      intro hm
      exact (Finset.mem_sdiff.mp hj1).2 (Finset.mem_biUnion.mpr ⟨k2.val, k2.property, hm⟩)
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2
      simp only [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton]
      exact fun h => hne (by rw [h])
  have hCovBnd : S_blk.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hj : j ∈ owned
    · obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
      refine ⟨earQuadBlockOf D k (Finset.mem_filter.mp hk).2,
        Finset.mem_union_left ordBlks (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
      rwa [earQuadBlockOf_bndEdges]
    · refine ⟨K4ExcisionBlock.ordinary j,
        Finset.mem_union_right earBlks (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩),
        by simp [K4ExcisionBlock.excisedBndEdges]⟩
  have hDisjFaces : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedFaces := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rcases Finset.mem_union.mp hb1 with h1 | h1 <;> rcases Finset.mem_union.mp hb2 with h2 | h2
    · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2
      rw [Finset.disjoint_left]; intro f hf1 hf2
      obtain ⟨⟨j, hj⟩, hown1⟩ := earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp k1.property).2 hf1
      have hown2 := (earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp k2.property).2 hf2).2 j hj
      exact Finset.disjoint_left.mp
        (earOwnedEdges_pairwiseDisjoint D k1.property k2.property
          (fun h => hne (by cases Subtype.ext h; rfl)))
        (hown1 j hj) hown2
    · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2; simp [K4ExcisionBlock.excisedFaces]
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1; simp [K4ExcisionBlock.excisedFaces]
    · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1; simp [K4ExcisionBlock.excisedFaces]
  have hLeavesEmp (b : K4ExcisionBlock D) (hb : b ∈ S_blk) : b.excisedLeaves = ∅ := by
    rcases Finset.mem_union.mp hb with h1 | h1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      unfold earQuadBlockOf; split_ifs <;> rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1; rfl
  have hDisjLeaves : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedLeaves := by
    intro b1 hb1 _ _ _; dsimp only [Function.onFun]
    rw [hLeavesEmp b1 hb1]; exact Finset.disjoint_empty_left _
  obtain ⟨E0, hMem, _⟩ := excisedComplex_of_block_partition D S_blk hDisjBnd hCovBnd hDisjFaces hDisjLeaves
  let E : K4ExcisedComplex D (D.B - singleEarCount D - 2 * quadCapCount D) := castExcisedComplex hS_card E0
  refine ⟨E, fun i => ?_, fun W hwL hwR i => ?_⟩
  · rw [castExcisedComplex_blocks]; exact hLeavesEmp _ (hMem _)
  · rw [castExcisedComplex_blocks]
    rcases Finset.mem_union.mp (hMem (i.cast hS_card.symm)) with h1 | h1
    · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp h1
      rw [← hEq]
      exact earQuadBlockOf_zeroFootprintBalance D hU hwL hwR k.val (Finset.mem_filter.mp k.property).2
    · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h1
      rw [← hEq]
      exact K4ExcisionBlock.zeroFootprintBalance_ordinary hwL hwR j

/-- **Unconditional `a = 0` `K4ExcisedComplex D cert.B0` + `ZeroFootprintBalance` Constructor**:
for ANY `D` with `D.rho < upperRadius`, `attachedLeafCount D = 0`, and `cert.B0 = activeBoundaryCount D`
(covering ALL `a = 0` active cells across every `e_1 ∈ {0, 1, 2, 3}` and `e_2 ∈ {0, 1}`!),
constructs `E: K4ExcisedComplex D cert.B0` AND proves
`∀ i: Fin cert.B0, (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)`
with no extra hypotheses. -/
noncomputable def k4ExcisedComplex_of_cover_a0
    (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius)
    (ha0 : attachedLeafCount D = 0)
    (cert : K4SliceCert)
    (hB0 : cert.B0 = activeBoundaryCount D) :
    { E : K4ExcisedComplex D cert.B0 //
      (∀ i, (E.blocks i).excisedLeaves = ∅) ∧
      (∀ (prices : K4DualPriceData D cert) (i : Fin cert.B0),
        (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)) } := by
  have hB0_eq : D.B - singleEarCount D - 2 * quadCapCount D = cert.B0 := by
    rw [hB0]; unfold activeBoundaryCount; rw [ha0]; omega
  obtain ⟨E0, hL0, hBal0⟩ := k4ExcisedComplex_of_cover_earQuad D hU
  let E : K4ExcisedComplex D cert.B0 := castExcisedComplex hB0_eq E0
  refine ⟨E, fun i => ?_, fun prices i => ?_⟩
  · rw [castExcisedComplex_blocks]; exact hL0 _
  · rw [castExcisedComplex_blocks]
    exact hBal0 (buildK4GlobalDualWeights D cert prices)
      (buildK4GlobalDualWeights_wL D cert prices)
      (buildK4GlobalDualWeights_wR D cert prices) _

/-- **Clean-Boundary (`e_1 = e_2 = a = 0`) Convenience Corollary**:
for `oooBoundaryEdges D = ∅` and `cert.B0 = D.B`, constructs the all-ordinary
`K4ExcisedComplex D cert.B0` and proves `ZeroFootprintBalance` unconditionally. -/
noncomputable def k4ExcisedComplex_of_cover_clean
    (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius)
    (hClean : oooBoundaryEdges D = ∅)
    (cert : K4SliceCert) (hB0 : cert.B0 = D.B) :
    { E : K4ExcisedComplex D cert.B0 //
      (∀ i, (E.blocks i).excisedLeaves = ∅) ∧
      (∀ (prices : K4DualPriceData D cert) (i : Fin cert.B0),
        (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)) } := by
  have hle := ear_cap_edges_le_ooo D
  rw [hClean, Finset.card_empty] at hle
  have hB0_eq : D.B - singleEarCount D - 2 * quadCapCount D = cert.B0 := by omega
  obtain ⟨E0, hL0, hBal0⟩ := k4ExcisedComplex_of_cover_earQuad D hU
  let E : K4ExcisedComplex D cert.B0 := castExcisedComplex hB0_eq E0
  refine ⟨E, fun i => ?_, fun prices i => ?_⟩
  · rw [castExcisedComplex_blocks]; exact hL0 _
  · rw [castExcisedComplex_blocks]
    exact hBal0 (buildK4GlobalDualWeights D cert prices)
      (buildK4GlobalDualWeights_wL D cert prices)
      (buildK4GlobalDualWeights_wR D cert prices) _

/-! ## Section 4C: Attached-Leaf (`a = 1`) Classification, Unified 3-Step Pad Balance & Full Excision -/

/-- Exact rational-to-real parameter matching between a certified virtual pad
`pp: PadParams` and global dual weights `W: GlobalDualWeights D` on the
virtual triangle `(p, O_{kStart}, O_{kStart + stepLen})`. -/
def PadMatchesWeights {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (W : GlobalDualWeights D) (p : Fin D.m) (kStart : Fin D.B) (stepLen : ℕ)
    (pp : PadParams) : Prop :=
  let a := D.boundary.owner kStart
  let q := D.boundary.owner (ownerStep D stepLen kStart)
  (pp.pP : ℝ) = W.p p ∧
  (pp.pA : ℝ) = W.p a ∧
  (pp.pD : ℝ) = W.p q ∧
  (pp.lxAD : ℝ) = W.lx (a, q) ∧
  (pp.leAD : ℝ) = W.le (a, q) ∧
  (pp.lxD : ℝ) = W.lx (q, p) ∧
  (pp.leD : ℝ) = W.le (q, p) ∧
  (pp.lxA : ℝ) = W.lx (p, a) ∧
  (pp.leA : ℝ) = W.le (p, a)

/-! ### Private Polar-Phase & Subcomplex Telescoping Helpers -/

private theorem exists_polar_rep_loc {u : Point} (hu : 0 < length u) :
    ∃ α : ℝ, u = polarPoint (length u) α := by
  let c : ℝ := u.1 / length u
  let s : ℝ := u.2 / length u
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq := length_sq u
    dsimp [c, s, sqNorm] at hsq ⊢
    field_simp [hu.ne']
    linarith
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hsin_arccos : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hs : 0 ≤ s
  · refine ⟨Real.arccos c, ?_⟩
    apply Prod.ext
    · simp only [polarPoint, Real.cos_arccos hc_lo hc_hi]
      dsimp [c]; exact (mul_div_cancel₀ u.1 hu.ne').symm
    · simp only [polarPoint, hsin_arccos, abs_of_nonneg hs]
      dsimp [s]; exact (mul_div_cancel₀ u.2 hu.ne').symm
  · refine ⟨-Real.arccos c, ?_⟩
    apply Prod.ext
    · simp only [polarPoint, Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
      dsimp [c]; exact (mul_div_cancel₀ u.1 hu.ne').symm
    · simp only [polarPoint, Real.sin_neg, hsin_arccos, abs_of_neg (lt_of_not_ge hs), neg_neg]
      dsimp [s]; exact (mul_div_cancel₀ u.2 hu.ne').symm

private theorem eq_zero_of_cos_eq_one_Ico_loc {x : ℝ}
    (hx0 : 0 ≤ x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hpi : x ≤ Real.pi
  · have h := congrArg Real.arccos hc
    rwa [Real.arccos_cos hx0 hpi, Real.arccos_one] at h
  · have h2 : Real.cos (2 * Real.pi - x) = 1 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith
    have h := congrArg Real.arccos h2
    rw [Real.arccos_cos (by linarith) (by linarith), Real.arccos_one] at h
    linarith

private theorem cos_eq_one_Ioo_neg_two_pi_two_pi_loc {x : ℝ}
    (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hx0 : 0 ≤ x
  · exact eq_zero_of_cos_eq_one_Ico_loc hx0 hhi hc
  · have hneg := eq_zero_of_cos_eq_one_Ico_loc (x := -x) (by linarith) (by linarith)
      (by rwa [Real.cos_neg])
    linarith

private theorem cos_eq_one_Ioo_neg_pi_three_pi_loc {x : ℝ}
    (hlo : -Real.pi < x) (hhi : x < 3 * Real.pi) (hc : Real.cos x = 1) :
    x = 0 ∨ x = 2 * Real.pi := by
  by_cases hlt : x < 2 * Real.pi
  · exact Or.inl (cos_eq_one_Ioo_neg_two_pi_two_pi_loc (by linarith [Real.pi_pos]) hlt hc)
  · right
    have hshift : Real.cos (x - 2 * Real.pi) = 1 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith
    have h0 := eq_zero_of_cos_eq_one_Ico_loc (x := x - 2 * Real.pi) (by linarith)
      (by linarith [Real.pi_pos]) hshift
    linarith

private theorem polar_step_pos_loc {u v : Point} {α : ℝ}
    (hcr : 0 < cross u v) (hu : u = polarPoint (length u) α) :
    v = polarPoint (length v) (α + angle u v) := by
  have hlen := (lengths_pos_of_cross_pos hcr).1
  have hval : DiskCovering.Geometry.Basic.SignedAngle.value u v = angle u v := by
    unfold DiskCovering.Geometry.Basic.SignedAngle.value; simp [hcr.le]
  rw [← hval]
  exact second_endpoint_phase hlen hu

private theorem polar_step_neg_loc {u v : Point} {α : ℝ}
    (hcr : 0 < cross v u) (hu : u = polarPoint (length u) α) :
    v = polarPoint (length v) (α - angle u v) := by
  have hlenU := (lengths_pos_of_cross_pos hcr).2
  have hcrNeg : cross u v < 0 := by
    have : cross u v = -cross v u := by dsimp [cross]; ring
    linarith
  have hval : DiskCovering.Geometry.Basic.SignedAngle.value u v = -angle u v := by
    unfold DiskCovering.Geometry.Basic.SignedAngle.value
    rw [ite_eq_right (not_le.mpr hcrNeg)]
  have h := second_endpoint_phase hlenU hu (q := v)
  rw [hval] at h
  simpa [sub_eq_add_neg] using h

private theorem polar_cos_sub_eq_one_loc {u : Point} {r α β : ℝ}
    (hr : 0 < r) (h1 : u = polarPoint r α) (h2 : u = polarPoint r β) :
    Real.cos (α - β) = 1 := by
  have hcos : Real.cos α = Real.cos β := by
    have hx := congrArg Prod.fst (h1.symm.trans h2)
    dsimp [polarPoint] at hx
    exact mul_left_cancel₀ hr.ne' hx
  have hsin : Real.sin α = Real.sin β := by
    have hy := congrArg Prod.snd (h1.symm.trans h2)
    dsimp [polarPoint] at hy
    exact mul_left_cancel₀ hr.ne' hy
  rw [Real.cos_sub, hcos, hsin]
  linarith [Real.sin_sq_add_cos_sq β]

private theorem cross_polar_loc (r1 r2 α β : ℝ) :
    cross (polarPoint r1 α) (polarPoint r2 β) = r1 * r2 * Real.sin (β - α) := by
  dsimp [cross, polarPoint]; rw [Real.sin_sub]; ring

private theorem dot_polar_loc (r1 r2 α β : ℝ) :
    dot (polarPoint r1 α) (polarPoint r2 β) = r1 * r2 * Real.cos (β - α) := by
  dsimp [dot, polarPoint]; rw [Real.cos_sub]; ring

private theorem polar_fan_pos_loc : ∀ (m : ℕ) (vs : Fin (m + 1) → Point) (α : ℝ),
    (∀ t : Fin m, 0 < cross (vs t.castSucc) (vs t.succ)) →
    vs 0 = polarPoint (length (vs 0)) α →
    vs (Fin.last m) =
      polarPoint (length (vs (Fin.last m)))
        (α + ∑ t : Fin m, angle (vs t.castSucc) (vs t.succ))
  | 0, vs, α, _, h0 => by simpa [Fin.last] using h0
  | m + 1, vs, α, hcr, h0 => by
    let vs' : Fin (m + 1) → Point := fun t => vs t.castSucc
    have hprev := polar_fan_pos_loc m vs' α
      (fun t => by simpa [vs'] using hcr t.castSucc) (by simpa [vs'] using h0)
    have hlast_cr : 0 < cross (vs' (Fin.last m)) (vs (Fin.last (m + 1))) := by
      simpa [vs', Fin.succ_last] using hcr (Fin.last m)
    have hstep := polar_step_pos_loc hlast_cr hprev
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simpa [vs', Fin.succ_last] using hstep

private theorem polar_fan_neg_loc : ∀ (m : ℕ) (vs : Fin (m + 1) → Point) (α : ℝ),
    (∀ t : Fin m, 0 < cross (vs t.succ) (vs t.castSucc)) →
    vs 0 = polarPoint (length (vs 0)) α →
    vs (Fin.last m) =
      polarPoint (length (vs (Fin.last m)))
        (α - ∑ t : Fin m, angle (vs t.succ) (vs t.castSucc))
  | 0, vs, α, _, h0 => by simpa [Fin.last] using h0
  | m + 1, vs, α, hcr, h0 => by
    let vs' : Fin (m + 1) → Point := fun t => vs t.castSucc
    have hprev := polar_fan_neg_loc m vs' α
      (fun t => by simpa [vs'] using hcr t.castSucc) (by simpa [vs'] using h0)
    have hlast_cr : 0 < cross (vs (Fin.last (m + 1))) (vs' (Fin.last m)) := by
      simpa [vs', Fin.succ_last] using hcr (Fin.last m)
    have hstep := polar_step_neg_loc hlast_cr hprev
    rw [angle_symm] at hstep
    rw [Fin.sum_univ_castSucc, sub_add_eq_sub_sub]
    simpa [vs', Fin.succ_last] using hstep

private theorem scaled_angle_eq_loc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (x y z : Fin D.m) :
    angle (vsub (D.center y) (D.center x)) (vsub (D.center z) (D.center x)) =
    angle (vsub (scaledCenter D y) (scaledCenter D x))
      (vsub (scaledCenter D z) (scaledCenter D x)) := by
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hs1 : vsub (scaledCenter D y) (scaledCenter D x) =
      scaleFactor D.rho • vsub (D.center y) (D.center x) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  have hs2 : vsub (scaledCenter D z) (scaledCenter D x) =
      scaleFactor D.rho • vsub (D.center z) (D.center x) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  rw [hs1, hs2, angle_smul_of_pos hlam]

private theorem orient_scaled_pos_loc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {a b c : Fin D.m}
    (hor : 0 < orient (D.center a) (D.center b) (D.center c)) :
    0 < orient (scaledCenter D a) (scaledCenter D b) (scaledCenter D c) := by
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hs1 : vsub (scaledCenter D b) (scaledCenter D a) =
      scaleFactor D.rho • vsub (D.center b) (D.center a) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  have hs2 : vsub (scaledCenter D c) (scaledCenter D a) =
      scaleFactor D.rho • vsub (D.center c) (D.center a) := by
    ext <;> dsimp [scaledCenter, vsub, Prod.smul_mk] <;> ring
  change 0 < cross (vsub (scaledCenter D b) (scaledCenter D a))
    (vsub (scaledCenter D c) (scaledCenter D a))
  rw [hs1, hs2, cross_smul]
  exact mul_pos (sq_pos_of_pos hlam) hor

private theorem face_dir_from_edge_and_val_loc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b c : Fin D.m}
    (hval : f.val = {a, b, c})
    (hdir : (a, b) ∈ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)} ∧
    0 < orient (D.center a) (D.center b) (D.center c) := by
  let t := positiveTriangle f
  have hpos := positiveTriangle_positive D.normalizedCover f
  have ht := positiveTriangle_valid D.normalizedCover f
  have htv : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {a, b, c} := by
    rw [← hval, ← positiveTriangle_vertices f]; rfl
  have hmem : (a, b) ∈ ({(t.a, t.b), (t.b, t.c), (t.c, t.a)} : Finset _) := hdir
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have htc : t.c = c := by
      have hm : t.c ∈ ({a, b, c} : Finset (Fin D.m)) := by rw [← htv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (ht.2.2.1 (h.trans h1)).elim
      · exact (ht.2.1.1 (h2.symm.trans h.symm)).elim
      · exact h
    rw [h1, h2, ← htc]; exact ⟨rfl, hpos⟩
  · have hta : t.a = c := by
      have hm : t.a ∈ ({a, b, c} : Finset (Fin D.m)) := by rw [← htv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (ht.1.1 (h.trans h1)).elim
      · exact (ht.2.2.1 (h2.symm.trans h.symm)).elim
      · exact h
    rw [h1, h2, ← hta]
    refine ⟨by ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rw [orient_rotate]; exact hpos⟩
  · have htb : t.b = c := by
      have hm : t.b ∈ ({a, b, c} : Finset (Fin D.m)) := by rw [← htv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (ht.2.1.1 (h.trans h1)).elim
      · exact (ht.1.1 (h2.symm.trans h.symm)).elim
      · exact h
    rw [h1, h2, ← htb]
    refine ⟨by ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto,
      by rw [orient_rotate (D.center t.b), orient_rotate (D.center t.a)]; exact hpos⟩

private theorem sum_directedEdges_eq_directedBoundary {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face)
    (g : Fin D.m × Fin D.m → ℝ) (hanti : ∀ e, g e.swap = -g e) :
    (∑ f ∈ S, ∑ e ∈ directedEdges (positiveTriangle f), g e) =
      ∑ e ∈ directedBoundaryOf D S, g e :=
  sum_faces_eq_boundary S (fun f => directedEdges (positiveTriangle f)) g
    (fun f _ g' _ e hf hg => directed_edge_unique D.normalizedCover f g' e hf hg)
    (fun e _ => by have h := hanti e; linarith)

/-! ### Unified 3-Step Attached-Leaf Structure (`H = 3`, All Three Branches) -/

/-- Unified geometric record for ANY `3`-step (`5`-face) attached-leaf cap on `D`
spanning `O_{k0} → O_{k1} → O_{k2} → O_{k3}` with unique interior neighbor `p`:
simultaneously models:
- degree-4 leaf + left single ear (`k1`),
- degree-4 leaf + right single ear (`k2`),
- pure degree-5 leaf (`fanDegree D x = 3`). -/
structure PhysicalLeaf3Step (D : RadialStrictVoronoiCover 30 radius) where
  x : Fin D.m
  p : Fin D.m
  k0 : Fin D.B
  x_shell : x ∈ ShellSites D
  p_int : p ∈ D.interiorSites
  p_ne_x : p ≠ x
  faces : Finset D.Face
  f1 : D.Face
  f4 : D.Face
  hf1_mem : f1 ∈ faces
  hf4_mem : f4 ∈ faces
  hf1_val : f1.val = {p, D.boundary.owner k0, x}
  hf4_val : f4.val = {x, D.boundary.owner (ownerStep D 3 k0), p}
  hf1_dir : (p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle f1)
  hf4_dir : (D.boundary.owner (ownerStep D 3 k0), p) ∈ directedEdges (positiveTriangle f4)
  hCard : faces.card = 5
  hSub : ∀ f ∈ faces, f.val ⊆
    {p, x, D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0),
      D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)}
  hIncX : incidentFaces D x ⊆ faces
  hIncB : incidentFaces D (D.boundary.owner (ownerStep D 1 k0)) ⊆ faces
  hIncC : incidentFaces D (D.boundary.owner (ownerStep D 2 k0)) ⊆ faces
  hIncP : faces.filter (fun f => p ∈ f.val) = {f1, f4}
  hDir : directedBoundaryOf D faces =
    {(D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0)),
     (D.boundary.owner (ownerStep D 1 k0), D.boundary.owner (ownerStep D 2 k0)),
     (D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)),
     (D.boundary.owner (ownerStep D 3 k0), p),
     (p, D.boundary.owner k0)}
  hFanA : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
    vs 0 = D.boundary.owner (ownerStep D 1 k0) ∧
    vs (Fin.last (n + 1)) = p ∧
    (∀ t : Fin (n + 1),
      0 < orient (D.center (D.boundary.owner k0)) (D.center (vs t.castSucc)) (D.center (vs t.succ))) ∧
    (∑ f ∈ faces, faceVertexAngle f (D.boundary.owner k0)) =
      ∑ t : Fin (n + 1),
        angle (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner k0)))
              (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner k0)))
  hFanQ : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
    vs 0 = D.boundary.owner (ownerStep D 2 k0) ∧
    vs (Fin.last (n + 1)) = p ∧
    (∀ t : Fin (n + 1),
      0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
        (D.center (vs t.succ)) (D.center (vs t.castSucc))) ∧
    (∑ f ∈ faces, faceVertexAngle f (D.boundary.owner (ownerStep D 3 k0))) =
      ∑ t : Fin (n + 1),
        angle (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0))))
              (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0))))

theorem PhysicalLeaf3Step.sites_distinct {D : RadialStrictVoronoiCover 30 radius}
    (lf : PhysicalLeaf3Step D) :
    let ia := D.boundary.owner lf.k0
    let ib := D.boundary.owner (ownerStep D 1 lf.k0)
    let ic := D.boundary.owner (ownerStep D 2 lf.k0)
    let iq := D.boundary.owner (ownerStep D 3 lf.k0)
    lf.p ≠ ia ∧ lf.p ≠ ib ∧ lf.p ≠ ic ∧ lf.p ≠ iq ∧
    lf.x ≠ ia ∧ lf.x ≠ ib ∧ lf.x ≠ ic ∧ lf.x ≠ iq ∧
    ia ≠ ib ∧ ia ≠ ic ∧ ia ≠ iq ∧ ib ≠ ic ∧ ib ≠ iq ∧ ic ≠ iq := by
  intro ia ib ic iq
  have h7 := seven_le_boundary D
  have hneB {r s : ℕ} (hr : r < 4) (hs : s < 4) (hrs : r ≠ s) :
      D.boundary.owner (ownerStep D r lf.k0) ≠ D.boundary.owner (ownerStep D s lf.k0) := by
    intro h
    have h1 := D.owner_injective h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
    exact hrs ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1)
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (k : Fin D.B) : v ≠ D.boundary.owner k :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary k)
  have hx_int : lf.x ∈ D.interiorSites := ShellSites_subset_interior D lf.x_shell
  exact ⟨hnb lf.p lf.p_int _, hnb lf.p lf.p_int _, hnb lf.p lf.p_int _, hnb lf.p lf.p_int _,
    hnb lf.x hx_int _, hnb lf.x hx_int _, hnb lf.x hx_int _, hnb lf.x hx_int _,
    hneB (r := 0) (s := 1) (by omega) (by omega) (by omega),
    hneB (r := 0) (s := 2) (by omega) (by omega) (by omega),
    hneB (r := 0) (s := 3) (by omega) (by omega) (by omega),
    hneB (r := 1) (s := 2) (by omega) (by omega) (by omega),
    hneB (r := 1) (s := 3) (by omega) (by omega) (by omega),
    hneB (r := 2) (s := 3) (by omega) (by omega) (by omega)⟩

/-- Convert any `PhysicalLeaf3Step D` + `pp: PadParams` directly into a
`K4ExcisionBlock.leaf4Cm4` block (`stepLen = 3`, `uMid = lf.x`). -/
noncomputable def PhysicalLeaf3Step.toBlock {D : RadialStrictVoronoiCover 30 radius}
    (lf : PhysicalLeaf3Step D) (pp : PadParams) : K4ExcisionBlock D :=
  let h := lf.sites_distinct
  K4ExcisionBlock.leaf4Cm4 lf.k0 lf.x lf.x lf.x_shell
    (lf.p, D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 3 lf.k0)) pp
    (adjacent_of_face D lf.f1 h.1 (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp))
    (adjacent_of_face D lf.f4 h.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp))
    (adjacent_of_face D lf.f1 h.2.2.2.2.1.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp))
    (adjacent_of_face D lf.f4 h.2.2.2.2.2.2.2.1 (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp))
    lf.faces

/-- Exact CCW and CW angle conservation identities for ANY `3`-step (`5`-face)
attached-leaf cap `lf: PhysicalLeaf3Step D`. -/
theorem leaf3Step_pad_angle_identities
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    (lf : PhysicalLeaf3Step D) :
    let k0 := lf.k0
    let k1 := ownerStep D 1 k0
    let k2 := ownerStep D 2 k0
    let k3 := ownerStep D 3 k0
    let P := scaledCenter D lf.p
    let A := scaledCenter D (D.boundary.owner k0)
    let Q := scaledCenter D (D.boundary.owner k3)
    let θ := angle (vsub A P) (vsub Q P)
    let θA := angle (vsub P A) (vsub Q A)
    let θD := Real.pi - θ - θA
    let padP := if 0 ≤ orient P A Q then θ else 2 * Real.pi - θ
    let padA := if 0 ≤ orient P A Q then θA else -θA
    let padQ := if 0 ≤ orient P A Q then θD else -θD
    let ηL := angle (vsub (0, 0) A) (vsub Q A)
    let ηR := angle (vsub A Q) (vsub (0, 0) Q)
    (∑ f ∈ lf.faces, faceVertexAngle f lf.p) = padP ∧
    (∑ f ∈ lf.faces, faceVertexAngle f (D.boundary.owner k0)) - starAngleLeft D k0 = padA - ηL ∧
    (∑ f ∈ lf.faces, faceVertexAngle f (D.boundary.owner k3)) - starAngleRight D k2 = padQ - ηR ∧
    (∑ f ∈ lf.faces, faceVertexAngle f lf.x) = 2 * Real.pi ∧
    (∑ f ∈ lf.faces, faceVertexAngle f (D.boundary.owner k1)) =
      starAngleLeft D k1 + starAngleRight D k0 ∧
    (∑ f ∈ lf.faces, faceVertexAngle f (D.boundary.owner k2)) =
      starAngleLeft D k2 + starAngleRight D k1 := by
  intro k0 k1 k2 k3 P A Q θ θA θD padP padA padQ ηL ηR
  obtain ⟨hpa, hpb, hpc, hpq, hxa, hxb, hxc, hxq, hab, hac, haq, hbc, hbq, hcq⟩ := lf.sites_distinct
  let ia := D.boundary.owner k0
  let ib := D.boundary.owner k1
  let ic := D.boundary.owner k2
  let iq := D.boundary.owner k3
  let B := scaledCenter D ib
  let C := scaledCenter D ic
  let X := scaledCenter D lf.x
  have hne14 : lf.f1 ≠ lf.f4 := fun h => by
    have hm : ia ∈ lf.f4.val := by rw [← h, lf.hf1_val]; simp [ia, k0]
    rw [lf.hf4_val] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 | h1
    · exact hxa h1.symm
    · exact haq h1
    · exact hpa h1.symm
  obtain ⟨_, hor1_u⟩ := face_dir_from_edge_and_val_loc D lf.f1 lf.hf1_val lf.hf1_dir
  obtain ⟨_, hor4_u⟩ := face_dir_from_edge_and_val_loc D lf.f4
    (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
  have hor1 : 0 < orient P A X := orient_scaled_pos_loc D hU hor1_u
  have hor4 : 0 < orient Q P X := orient_scaled_pos_loc D hU hor4_u
  -- 1. Full sums at `x`, `ib`, `ic` and exact two-face sum at `p`
  have hSumFull (v : Fin D.m) (hvInc : incidentFaces D v ⊆ lf.faces) :
      (∑ f ∈ lf.faces, faceVertexAngle f v) = ∑ f : D.Face, faceVertexAngle f v := by
    refine Finset.sum_subset (Finset.subset_univ lf.faces) fun f _ hfNot => ?_
    have hnm : v ∉ f.val := fun hvf =>
      hfNot (hvInc (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hvf⟩))
    simp [faceVertexAngle, hnm]
  have hSumX : (∑ f ∈ lf.faces, faceVertexAngle f lf.x) = 2 * Real.pi := by
    rw [hSumFull lf.x lf.hIncX, sum_faceVertexAngle_over_faces lf.x]
    exact angle_sum_eq_two_pi D.normalizedCover
      ((mem_interiorSites_iff D lf.x).mp (ShellSites_subset_interior D lf.x_shell))
  have hSumB : (∑ f ∈ lf.faces, faceVertexAngle f ib) =
      starAngleLeft D k1 + starAngleRight D k0 := by
    rw [hSumFull ib lf.hIncB, sum_faceVertexAngle_over_faces ib]
    have h := boundary_owner_angle_sum D hU k1
    have hp : ownerPrev D k1 = k0 := ownerPrev_ownerNext D k0
    rwa [hp] at h
  have hSumC : (∑ f ∈ lf.faces, faceVertexAngle f ic) =
      starAngleLeft D k2 + starAngleRight D k1 := by
    rw [hSumFull ic lf.hIncC, sum_faceVertexAngle_over_faces ic]
    have h := boundary_owner_angle_sum D hU k2
    have hp : ownerPrev D k2 = k1 := ownerPrev_ownerNext D k1
    rwa [hp] at h
  have hSumP_split : (∑ f ∈ lf.faces, faceVertexAngle f lf.p) =
      faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p := by
    have hsub : (∑ f ∈ lf.faces, faceVertexAngle f lf.p) =
        ∑ f ∈ lf.faces.filter (fun f => lf.p ∈ f.val), faceVertexAngle f lf.p := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f hf hnf => ?_
      have hnm : lf.p ∉ f.val := fun hm => hnf (Finset.mem_filter.mpr ⟨hf, hm⟩)
      simp [faceVertexAngle, hnm]
    rw [hsub, lf.hIncP, Finset.sum_pair hne14]
  have hf1_p : faceVertexAngle lf.f1 lf.p = angle (vsub A P) (vsub X P) := by
    have hm : lf.p ∈ lf.f1.val := by rw [lf.hf1_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨lf.f1, hm⟩ hpa.symm lf.p_ne_x.symm hxa.symm lf.hf1_val]
    exact scaled_angle_eq_loc D hU lf.p ia lf.x
  have hf4_p : faceVertexAngle lf.f4 lf.p = angle (vsub X P) (vsub Q P) := by
    have hm : lf.p ∈ lf.f4.val := by rw [lf.hf4_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨lf.f4, hm⟩ lf.p_ne_x.symm hpq.symm hxq
      (by rw [lf.hf4_val]; ext z; simp; tauto)]
    exact scaled_angle_eq_loc D hU lf.p lf.x iq
  -- 2. Vertex `P` identity (CCW + CW + collinear)
  have hcrP1 : 0 < cross (vsub A P) (vsub X P) := hor1
  have hcrP2 : 0 < cross (vsub X P) (vsub Q P) := by
    have hid : cross (vsub X P) (vsub Q P) = orient Q P X := by dsimp [orient, cross, vsub]; ring
    rwa [hid]
  have hlenAP : 0 < length (vsub A P) := (lengths_pos_of_cross_pos hcrP1).1
  have hlenQP : 0 < length (vsub Q P) := (lengths_pos_of_cross_pos hcrP2).2
  have hAngP : (∑ f ∈ lf.faces, faceVertexAngle f lf.p) = padP := by
    rw [hSumP_split, hf1_p, hf4_p]
    obtain ⟨α, hα⟩ := exists_polar_rep_loc hlenAP
    have hX := polar_step_pos_loc hcrP1 hα
    have hQ := polar_step_pos_loc hcrP2 hX
    set φ : ℝ := angle (vsub A P) (vsub X P) + angle (vsub X P) (vsub Q P)
    have hφ_pos : 0 < φ := by
      linarith [(angle_pos_lt_pi_of_cross_pos hcrP1).1, (angle_pos_lt_pi_of_cross_pos hcrP2).1]
    have hφ_lt : φ < 2 * Real.pi := by
      linarith [(angle_pos_lt_pi_of_cross_pos hcrP1).2, (angle_pos_lt_pi_of_cross_pos hcrP2).2]
    have hQ' : vsub Q P = polarPoint (length (vsub Q P)) (α + φ) := by
      simpa [φ, add_assoc] using hQ
    have hcos : Real.cos θ = Real.cos φ := by
      have hgm := gram (vsub A P) (vsub Q P)
      have hdp : dot (vsub A P) (vsub Q P) = length (vsub A P) * length (vsub Q P) * Real.cos φ := by
        conv_lhs => rw [hα, hQ']
        rw [dot_polar_loc]; ring_nf
      exact mul_left_cancel₀ (mul_pos hlenAP hlenQP).ne' (by linarith only [hgm, hdp])
    have hsin : orient P A Q = length (vsub A P) * length (vsub Q P) * Real.sin φ := by
      change cross (vsub A P) (vsub Q P) = _
      conv_lhs => rw [hα, hQ']
      rw [cross_polar_loc]; ring_nf
    change φ = padP; unfold padP
    by_cases hor : 0 ≤ orient P A Q
    · simp only [hor, ↓reduceIte]
      have hsin_nn : 0 ≤ Real.sin φ := by
        have hpos := mul_pos hlenAP hlenQP; nlinarith only [hpos, hsin, hor]
      have hφ_le_pi : φ ≤ Real.pi := by
        by_contra hgt
        have hsp := Real.sin_pos_of_pos_of_lt_pi (x := φ - Real.pi)
          (by linarith only [lt_of_not_ge hgt]) (by linarith only [hφ_lt])
        rw [Real.sin_sub_pi] at hsp; linarith only [hsin_nn, hsp]
      have h := congrArg Real.arccos hcos
      rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
        Real.arccos_cos hφ_pos.le hφ_le_pi] at h
      exact h.symm
    · simp only [hor, ↓reduceIte]
      have horNeg : orient P A Q < 0 := lt_of_not_ge hor
      have hsin_neg : Real.sin φ < 0 := by
        have hpos := mul_pos hlenAP hlenQP; nlinarith only [hpos, hsin, horNeg]
      have hpi_lt : Real.pi < φ := by
        by_contra hle
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hφ_pos.le (le_of_not_gt hle)
        linarith only [hsin_neg, hnn]
      have hcos2 : Real.cos θ = Real.cos (2 * Real.pi - φ) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith only [hcos]
      have h := congrArg Real.arccos hcos2
      rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
        Real.arccos_cos (by linarith only [hφ_lt]) (by linarith only [hpi_lt])] at h
      linarith only [h]
  -- 3. Sum identity `eA + eQ = 0` from the 5-face angle total `5π`
  have hB4 := lemma_B4_ccw_order D hU
  have hch3 := chain_polar_span_eq D hU k0 (r := 3) (by omega) (by omega)
  have hcrAB : 0 < cross A B := hB4.2.1 k0
  have hcrCQ : 0 < cross C Q := hB4.2.1 k2
  have hcrAQ : 0 < cross A Q := hch3.1
  have hGap3 : DiskCovering.Geometry.Basic.SignedAngle.value A Q =
      scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2 := by
    have hv := hch3.2.1
    change _ = ∑ t : Fin 3, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_three] at hv
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hv
    exact hv
  have hlenA : 0 < length A := scaled_owner_length_pos D hU k0
  have hlenQ : 0 < length Q := scaled_owner_length_pos D hU k3
  have hAng0AQ : angle A Q = scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2 := by
    rw [← hGap3]; unfold DiskCovering.Geometry.Basic.SignedAngle.value; simp [hcrAQ.le]
  have hStar (k : Fin D.B) :
      starAngleLeft D k + starAngleRight D k + scaledPolarGap D k = Real.pi := by
    have hcr := hB4.2.1 k
    have hne0 : orient (0, 0) (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) ≠ 0 := by
      have hid : orient (0, 0) (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k))) =
          cross (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
        dsimp [orient, cross, vsub]; ring
      rw [hid]; exact hcr.ne'
    have htri := triangle_angle_sum hne0
    have hv1 : vsub (scaledCenter D (D.boundary.owner k)) (0, 0) =
        scaledCenter D (D.boundary.owner k) := by ext <;> dsimp [vsub] <;> ring
    have hv2 : vsub (scaledCenter D (D.boundary.owner (D.boundary.next k))) (0, 0) =
        scaledCenter D (D.boundary.owner (D.boundary.next k)) := by ext <;> dsimp [vsub] <;> ring
    have hgap : angle (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (D.boundary.next k))) = scaledPolarGap D k := by
      unfold scaledPolarGap DiskCovering.Geometry.Basic.SignedAngle.value; simp [hcr.le]
    rw [hv1, hv2, hgap,
      angle_symm (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
        (scaledCenter D (D.boundary.owner k))) (vsub (0, 0) (scaledCenter D (D.boundary.owner k))),
      angle_symm (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))
        (vsub (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k))))] at htri
    unfold starAngleLeft starAngleRight
    linarith only [htri]
  have hStar0 := hStar k0
  have hStar1 := hStar k1
  have hStar2 := hStar k2
  have hTri0AQ : ηL + ηR + (scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2) = Real.pi := by
    have hcr0AQ : orient (0, 0) A Q ≠ 0 := by
      have hid : orient (0, 0) A Q = cross A Q := by dsimp [orient, cross, vsub]; ring
      rw [hid]; exact hcrAQ.ne'
    have htri := triangle_angle_sum hcr0AQ
    have hvA : vsub A (0, 0) = A := by ext <;> dsimp [vsub] <;> ring
    have hvQ : vsub Q (0, 0) = Q := by ext <;> dsimp [vsub] <;> ring
    rw [hvA, hvQ, hAng0AQ, angle_symm (vsub Q A) (vsub (0, 0) A),
      angle_symm (vsub (0, 0) Q) (vsub A Q)] at htri
    dsimp [ηL, ηR]; linarith only [htri]
  have h5FacesSum :
      (∑ f ∈ lf.faces, faceVertexAngle f lf.p) +
      (∑ f ∈ lf.faces, faceVertexAngle f lf.x) +
      (∑ f ∈ lf.faces, faceVertexAngle f ia) +
      (∑ f ∈ lf.faces, faceVertexAngle f ib) +
      (∑ f ∈ lf.faces, faceVertexAngle f ic) +
      (∑ f ∈ lf.faces, faceVertexAngle f iq) = 5 * Real.pi := by
    have htot : (∑ f ∈ lf.faces, ∑ v : Fin D.m, faceVertexAngle f v) = 5 * Real.pi := by
      have heach (f : D.Face) : (∑ v : Fin D.m, faceVertexAngle f v) = Real.pi := by
        have h := sum_faceVertexAngle_over_vertices D (fun _ => 1) f
        simp only [one_mul] at h
        rw [h]; exact triangle_angle_sum (ne_of_gt (positiveTriangle_positive D.normalizedCover f))
      rw [Finset.sum_congr rfl fun f _ => heach f, Finset.sum_const, lf.hCard, nsmul_eq_mul]
      norm_num
    rw [Finset.sum_comm] at htot
    have hsub : (∑ v : Fin D.m, ∑ f ∈ lf.faces, faceVertexAngle f v) =
        ∑ v ∈ ({lf.p, lf.x, ia, ib, ic, iq} : Finset (Fin D.m)),
          ∑ f ∈ lf.faces, faceVertexAngle f v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvNot => ?_
      refine Finset.sum_eq_zero fun f hf => ?_
      have hnm : v ∉ f.val := fun hvf => hvNot (lf.hSub f hf hvf)
      simp [faceVertexAngle, hnm]
    rw [hsub] at htot
    rw [Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, lf.p_ne_x, hpa, hpb, hpc, hpq]),
      Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, hxa, hxb, hxc, hxq]),
      Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, hab, hac, haq]),
      Finset.sum_insert (by simp [ib, ic, iq, k0, k1, k2, k3, hbc, hbq]),
      Finset.sum_pair hcq] at htot
    linarith only [htot]
  let SA : ℝ := ∑ f ∈ lf.faces, faceVertexAngle f ia
  let SQ : ℝ := ∑ f ∈ lf.faces, faceVertexAngle f iq
  let eA : ℝ := (SA - starAngleLeft D k0) - (padA - ηL)
  let eQ : ℝ := (SQ - starAngleRight D k2) - (padQ - ηR)
  have hPadSum : padP + padA + padQ = Real.pi := by
    dsimp [padP, padA, padQ, θD]
    by_cases hor : 0 ≤ orient P A Q
    · simp [hor]
    · simp [hor]; ring
  have heSum : eA + eQ = 0 := by
    dsimp [eA, eQ, SA, SQ]
    linarith only [h5FacesSum, hAngP, hSumX, hSumB, hSumC, hStar0, hStar1, hStar2, hTri0AQ, hPadSum]
  -- 4. Bounds on `SA`, `SQ`, `ηL`, `ηR`, and star angles
  have hStarLtPi (k : Fin D.B) :
      0 < starAngleLeft D k ∧ starAngleLeft D k < Real.pi ∧
      0 < starAngleRight D k ∧ starAngleRight D k < Real.pi := by
    have hcr := hB4.2.1 k
    have hcrL : 0 < cross (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k))) (scaledCenter D (D.boundary.owner k)))
        (vsub (0, 0) (scaledCenter D (D.boundary.owner k))) := by
      have hid : cross (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k))) (scaledCenter D (D.boundary.owner k)))
          (vsub (0, 0) (scaledCenter D (D.boundary.owner k))) =
          cross (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
        dsimp [cross, vsub]; ring
      rwa [hid]
    have hcrR : 0 < cross (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))
        (vsub (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k)))) := by
      have hid : cross (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))
          (vsub (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k)))) =
          cross (scaledCenter D (D.boundary.owner k)) (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by
        dsimp [cross, vsub]; ring
      rwa [hid]
    have hL := angle_pos_lt_pi_of_cross_pos hcrL
    have hR := angle_pos_lt_pi_of_cross_pos hcrR
    rw [angle_symm] at hL hR
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  have hcrA_B0 : 0 < cross (vsub B A) (vsub (0, 0) A) := by
    have hid : cross (vsub B A) (vsub (0, 0) A) = cross A B := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hcrA_Q0 : 0 < cross (vsub Q A) (vsub (0, 0) A) := by
    have hid : cross (vsub Q A) (vsub (0, 0) A) = cross A Q := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hηL_pos : 0 < ηL ∧ ηL < Real.pi := by
    have h := angle_pos_lt_pi_of_cross_pos hcrA_Q0; rw [angle_symm] at h; exact h
  have hcrQ_0C : 0 < cross (vsub (0, 0) Q) (vsub C Q) := by
    have hid : cross (vsub (0, 0) Q) (vsub C Q) = cross C Q := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hcrQ_0A : 0 < cross (vsub (0, 0) Q) (vsub A Q) := by
    have hid : cross (vsub (0, 0) Q) (vsub A Q) = cross A Q := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hηR_pos : 0 < ηR ∧ ηR < Real.pi := by
    have h := angle_pos_lt_pi_of_cross_pos hcrQ_0A; rw [angle_symm] at h; exact h
  have hA_le : SA ≤ starAngleLeft D k0 + starAngleRight D (ownerPrev D k0) := by
    have hfull := boundary_owner_angle_sum D hU k0
    rw [← sum_faceVertexAngle_over_faces ia] at hfull
    rw [← hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ lf.faces) fun f _ _ => by
      unfold faceVertexAngle; split_ifs
      · exact (angle_mem_Icc _ _).1
      · exact le_rfl
  have hQ_le : SQ ≤ starAngleLeft D k3 + starAngleRight D k2 := by
    have hfull := boundary_owner_angle_sum D hU k3
    have hp : ownerPrev D k3 = k2 := ownerPrev_ownerNext D k2
    rw [hp, ← sum_faceVertexAngle_over_faces iq] at hfull
    rw [← hfull]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ lf.faces) fun f _ _ => by
      unfold faceVertexAngle; split_ifs
      · exact (angle_mem_Icc _ _).1
      · exact le_rfl
  -- 5. Polar fan at `A`: `SA > 0` and `cos eA = 1`
  obtain ⟨nA, vsA, hvsA0, hvsAL, hvsAcr, hvsASum⟩ := lf.hFanA
  have hSA_pos : 0 < SA := by
    change 0 < ∑ f ∈ lf.faces, faceVertexAngle f ia
    rw [hvsASum]
    have h0pos : 0 < angle (vsub (scaledCenter D (vsA (0 : Fin (nA + 1)).castSucc)) A)
        (vsub (scaledCenter D (vsA (0 : Fin (nA + 1)).succ)) A) :=
      (angle_pos_lt_pi_of_cross_pos (orient_scaled_pos_loc D hU (hvsAcr 0))).1
    have hle : angle (vsub (scaledCenter D (vsA (0 : Fin (nA + 1)).castSucc)) A)
        (vsub (scaledCenter D (vsA (0 : Fin (nA + 1)).succ)) A) ≤
        ∑ t : Fin (nA + 1), angle (vsub (scaledCenter D (vsA t.castSucc)) A)
          (vsub (scaledCenter D (vsA t.succ)) A) :=
      Finset.single_le_sum
        (f := fun t : Fin (nA + 1) =>
          angle (vsub (scaledCenter D (vsA t.castSucc)) A) (vsub (scaledCenter D (vsA t.succ)) A))
        (fun t _ => (angle_mem_Icc _ _).1) (Finset.mem_univ (0 : Fin (nA + 1)))
    linarith only [h0pos, hle]
  have hlen0A : 0 < length (vsub (0, 0) A) := (lengths_pos_of_cross_pos hcrA_B0).2
  have hlenPA : 0 < length (vsub P A) := by
    rw [length_vsub_swap]; exact hlenAP
  have hcos_eA : Real.cos eA = 1 := by
    obtain ⟨α0, hα0⟩ := exists_polar_rep_loc hlen0A
    have hB_pol : vsub B A = polarPoint (length (vsub B A)) (α0 - starAngleLeft D k0) := by
      have h := polar_step_neg_loc hcrA_B0 hα0
      exact h
    let vecA : Fin (nA + 2) → Point := fun t => vsub (scaledCenter D (vsA t)) A
    have hvecA0 : vecA 0 = polarPoint (length (vecA 0)) (α0 - starAngleLeft D k0) := by
      dsimp [vecA]; rw [hvsA0]; exact hB_pol
    have hP_pol1 : vsub P A = polarPoint (length (vsub P A)) (α0 - starAngleLeft D k0 + SA) := by
      have h := polar_fan_pos_loc (nA + 1) vecA (α0 - starAngleLeft D k0)
        (fun t => orient_scaled_pos_loc D hU (hvsAcr t)) hvecA0
      have hlast : vecA (Fin.last (nA + 1)) = vsub P A := by dsimp [vecA]; rw [hvsAL]
      rw [hlast] at h
      have hsumEq : (∑ t : Fin (nA + 1), angle (vecA t.castSucc) (vecA t.succ)) = SA := hvsASum.symm
      rwa [hsumEq] at h
    have hQ_pol : vsub Q A = polarPoint (length (vsub Q A)) (α0 - ηL) :=
      polar_step_neg_loc hcrA_Q0 hα0
    have hP_pol2 : vsub P A = polarPoint (length (vsub P A)) (α0 + (padA - ηL)) := by
      dsimp [padA]
      by_cases hor : 0 < orient P A Q
      · simp only [hor.le, ↓reduceIte]
        have hcrQP : 0 < cross (vsub Q A) (vsub P A) := by
          have hid : cross (vsub Q A) (vsub P A) = orient P A Q := by
            dsimp [orient, cross, vsub]; ring
          rwa [hid]
        have h := polar_step_pos_loc hcrQP hQ_pol
        rw [angle_symm (vsub Q A) (vsub P A)] at h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
      · by_cases hor0 : orient P A Q = 0
        · simp only [hor0, le_refl, ↓reduceIte]
          -- Collinear case: `orient P A Q = 0` with `P, A, Q` and `0 < φ < 2π` forces `φ = π` so `P` lies on ray `A → Q`
          have hcrP : orient P A Q = 0 := hor0
          have hφ_pi : faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p = Real.pi := by
            have h1 : (∑ f ∈ lf.faces, faceVertexAngle f lf.p) = θ := by
              rw [hAngP]; dsimp [padP]; simp [hor0]
            rw [hSumP_split] at h1
            have hφ_pos : 0 < faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p := by
              rw [hf1_p, hf4_p]
              linarith [(angle_pos_lt_pi_of_cross_pos hcrP1).1, (angle_pos_lt_pi_of_cross_pos hcrP2).1]
            have hφ_lt : faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p < 2 * Real.pi := by
              rw [hf1_p, hf4_p]
              linarith [(angle_pos_lt_pi_of_cross_pos hcrP1).2, (angle_pos_lt_pi_of_cross_pos hcrP2).2]
            have hsin0 : Real.sin θ = 0 := by
              have hgm := cross_eq_of_nonneg (show 0 ≤ cross (vsub A P) (vsub Q P) from hor0.ge)
              change orient P A Q = length (vsub A P) * length (vsub Q P) * Real.sin θ at hgm
              rw [hor0] at hgm
              exact (mul_eq_zero.mp hgm.symm).resolve_left (mul_pos hlenAP hlenQP).ne'
            have hθ_mem := angle_mem_Icc (vsub A P) (vsub Q P)
            by_cases hθ0 : θ = 0
            · linarith only [h1, hθ0, hφ_pos]
            · by_contra hne
              have hsp := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ_mem.1 (Ne.symm hθ0))
                (lt_of_le_of_ne hθ_mem.2 (by intro hpi; exact hne (h1.trans hpi)))
              linarith only [hsin0, hsp]
          have hθ_pi : θ = Real.pi := by
            have h1 : (∑ f ∈ lf.faces, faceVertexAngle f lf.p) = θ := by
              rw [hAngP]; dsimp [padP]; simp [hor0]
            rw [hSumP_split] at h1; linarith only [h1, hφ_pi]
          have hdot_neg : dot (vsub A P) (vsub Q P) = -(length (vsub A P) * length (vsub Q P)) := by
            have hgm := gram (vsub A P) (vsub Q P)
            change dot (vsub A P) (vsub Q P) = length (vsub A P) * length (vsub Q P) * Real.cos θ at hgm
            rw [hθ_pi, Real.cos_pi] at hgm; linarith only [hgm]
          have hlen_aq : length (vsub Q A) = length (vsub A P) + length (vsub Q P) := by
            have hsq : sqNorm (vsub Q A) = (length (vsub A P) + length (vsub Q P)) ^ 2 := by
              have hid : sqNorm (vsub Q A) = sqNorm (vsub A P) + sqNorm (vsub Q P) -
                  2 * dot (vsub A P) (vsub Q P) := by dsimp [sqNorm, dot, vsub]; ring
              rw [hid, ← length_sq, ← length_sq, hdot_neg]; ring
            conv_lhs => unfold length
            rw [hsq, Real.sqrt_sq (by linarith only [hlenAP, hlenQP])]
          have hdot_pa_qa : dot (vsub P A) (vsub Q A) = length (vsub P A) * length (vsub Q A) := by
            have hlp : length (vsub P A) = length (vsub A P) := length_vsub_swap _ _
            have hid : dot (vsub P A) (vsub Q A) = sqNorm (vsub A P) - dot (vsub A P) (vsub Q P) := by
              dsimp [dot, sqNorm, vsub]; ring
            rw [hid, ← length_sq, hdot_neg, hlp, hlen_aq]; ring
          have hlenQA : 0 < length (vsub Q A) := by linarith only [hlenAP, hlenQP, hlen_aq]
          have hcosA : Real.cos θA = 1 := by
            have hgm := gram (vsub P A) (vsub Q A)
            exact mul_left_cancel₀ (mul_pos hlenPA hlenQA).ne' (by linarith only [hgm, hdot_pa_qa])
          have hθA0 : θA = 0 := by
            have h := congrArg Real.arccos hcosA
            rwa [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2, Real.arccos_one] at h
          rw [hθA0, zero_sub]
          have hdir_eq : vsub P A = (length (vsub P A) / length (vsub Q A)) • vsub Q A := by
            have hsq0 :
                (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1) ^ 2 +
                (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2) ^ 2 = 0 := by
              have h1 : (vsub P A).1 ^ 2 + (vsub P A).2 ^ 2 = length (vsub P A) ^ 2 := by
                have := length_sq (vsub P A); dsimp [sqNorm] at this; linarith only [this]
              have h2 : (vsub Q A).1 ^ 2 + (vsub Q A).2 ^ 2 = length (vsub Q A) ^ 2 := by
                have := length_sq (vsub Q A); dsimp [sqNorm] at this; linarith only [this]
              have h3 : (vsub P A).1 * (vsub Q A).1 + (vsub P A).2 * (vsub Q A).2 =
                  length (vsub P A) * length (vsub Q A) := hdot_pa_qa
              linear_combination (length (vsub Q A) ^ 2 * h1 + length (vsub P A) ^ 2 * h2 -
                2 * length (vsub P A) * length (vsub Q A) * h3)
            have h1 : length (vsub Q A) * (vsub P A).1 = length (vsub P A) * (vsub Q A).1 := by
              have hz : (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1) ^ 2 = 0 := by
                linarith only [hsq0,
                  sq_nonneg (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1),
                  sq_nonneg (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2)]
              linarith only [sq_eq_zero_iff.mp hz]
            have h2 : length (vsub Q A) * (vsub P A).2 = length (vsub P A) * (vsub Q A).2 := by
              have hz : (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2) ^ 2 = 0 := by
                linarith only [hsq0,
                  sq_nonneg (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1),
                  sq_nonneg (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2)]
              linarith only [sq_eq_zero_iff.mp hz]
            apply Prod.ext <;> dsimp [Prod.smul_mk]
            · rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ hlenQA.ne']
            · rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ hlenQA.ne']
          conv_lhs => rw [hdir_eq]; arg 2; rw [hQ_pol]
          rw [show α0 + -ηL = α0 - ηL by ring]
          apply Prod.ext <;> dsimp [polarPoint, Prod.smul_mk] <;> field_simp [hlenQA.ne']
        · have horNeg : orient P A Q < 0 := lt_of_le_of_ne (le_of_not_gt hor) hor0
          simp only [not_le.mpr horNeg, ↓reduceIte]
          have hcrPQ : 0 < cross (vsub P A) (vsub Q A) := by
            have : cross (vsub P A) (vsub Q A) = -orient P A Q := by
              dsimp [orient, cross, vsub]; ring
            linarith
          have h := polar_step_neg_loc hcrPQ hQ_pol
          rw [angle_symm (vsub Q A) (vsub P A)] at h
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have hdiff : (α0 - starAngleLeft D k0 + SA) - (α0 + (padA - ηL)) = eA := by
      dsimp [eA]; ring
    rw [← hdiff]
    exact polar_cos_sub_eq_one_loc hlenPA hP_pol1 hP_pol2
  -- 6. Decide `eA = 0` and `eQ = 0` in both CCW and CW cases.
  by_cases hor : 0 ≤ orient P A Q
  · have hpadA : padA = θA := by unfold padA; simp [hor]
    have hθA_mem := angle_mem_Icc (vsub P A) (vsub Q A)
    have hlo : -(2 * Real.pi) < eA := by
      dsimp [eA]; rw [hpadA]
      linarith only [hSA_pos, (hStarLtPi k0).2.1, hθA_mem.2, hηL_pos.1]
    have hhi : eA < 2 * Real.pi := by
      dsimp [eA]; rw [hpadA]
      linarith only [hA_le, (hStarLtPi (ownerPrev D k0)).2.2.2, hθA_mem.1, hηL_pos.2]
    have heA0 : eA = 0 := cos_eq_one_Ioo_neg_two_pi_two_pi_loc hlo hhi hcos_eA
    have heQ0 : eQ = 0 := by linarith only [heSum, heA0]
    exact ⟨hAngP, by dsimp [eA, SA] at heA0; linarith only [heA0],
      by dsimp [eQ, SQ] at heQ0; linarith only [heQ0], hSumX, hSumB, hSumC⟩
  · have horNeg : orient P A Q < 0 := lt_of_not_ge hor
    have hpadA : padA = -θA := by unfold padA; simp [hor]
    have hpadQ : padQ = -θD := by unfold padQ; simp [hor]
    obtain ⟨nQ, vsQ, hvsQ0, hvsQL, hvsQcr, hvsQSum⟩ := lf.hFanQ
    have hSQ_pos : 0 < SQ := by
      change 0 < ∑ f ∈ lf.faces, faceVertexAngle f iq
      rw [hvsQSum]
      have h0pos : 0 < angle (vsub (scaledCenter D (vsQ (0 : Fin (nQ + 1)).succ)) Q)
          (vsub (scaledCenter D (vsQ (0 : Fin (nQ + 1)).castSucc)) Q) :=
        (angle_pos_lt_pi_of_cross_pos (orient_scaled_pos_loc D hU (hvsQcr 0))).1
      have hle : angle (vsub (scaledCenter D (vsQ (0 : Fin (nQ + 1)).succ)) Q)
          (vsub (scaledCenter D (vsQ (0 : Fin (nQ + 1)).castSucc)) Q) ≤
          ∑ t : Fin (nQ + 1), angle (vsub (scaledCenter D (vsQ t.succ)) Q)
            (vsub (scaledCenter D (vsQ t.castSucc)) Q) :=
        Finset.single_le_sum
          (f := fun t : Fin (nQ + 1) =>
            angle (vsub (scaledCenter D (vsQ t.succ)) Q) (vsub (scaledCenter D (vsQ t.castSucc)) Q))
          (fun t _ => (angle_mem_Icc _ _).1) (Finset.mem_univ (0 : Fin (nQ + 1)))
      linarith only [h0pos, hle]
    have hθD_eq : θD = angle (vsub A Q) (vsub P Q) := by
      have htri := triangle_angle_sum (ne_of_lt horNeg)
      rw [angle_symm (vsub Q A) (vsub P A), angle_symm (vsub P Q) (vsub A Q)] at htri
      dsimp [θD, θ, θA]; linarith only [htri]
    have hcos_eQ : Real.cos eQ = 1 := by
      have hlen0Q : 0 < length (vsub (0, 0) Q) := (lengths_pos_of_cross_pos hcrQ_0C).1
      have hlenPQ : 0 < length (vsub P Q) := by rw [length_vsub_swap]; exact hlenQP
      obtain ⟨β0, hβ0⟩ := exists_polar_rep_loc hlen0Q
      have hC_pol : vsub C Q = polarPoint (length (vsub C Q)) (β0 + starAngleRight D k2) := by
        have h := polar_step_pos_loc hcrQ_0C hβ0
        rw [angle_symm] at h; exact h
      let vecQ : Fin (nQ + 2) → Point := fun t => vsub (scaledCenter D (vsQ t)) Q
      have hvecQ0 : vecQ 0 = polarPoint (length (vecQ 0)) (β0 + starAngleRight D k2) := by
        dsimp [vecQ]; rw [hvsQ0]; exact hC_pol
      have hP_pol1 : vsub P Q = polarPoint (length (vsub P Q)) (β0 + starAngleRight D k2 - SQ) := by
        have h := polar_fan_neg_loc (nQ + 1) vecQ (β0 + starAngleRight D k2)
          (fun t => orient_scaled_pos_loc D hU (hvsQcr t)) hvecQ0
        have hlast : vecQ (Fin.last (nQ + 1)) = vsub P Q := by dsimp [vecQ]; rw [hvsQL]
        rw [hlast] at h
        have hsumEq : (∑ t : Fin (nQ + 1), angle (vecQ t.succ) (vecQ t.castSucc)) = SQ := hvsQSum.symm
        rwa [hsumEq] at h
      have hA_pol : vsub A Q = polarPoint (length (vsub A Q)) (β0 + ηR) := by
        have h := polar_step_pos_loc hcrQ_0A hβ0
        rw [angle_symm] at h; exact h
      have hcrQ_AP : 0 < cross (vsub A Q) (vsub P Q) := by
        have hid : cross (vsub A Q) (vsub P Q) = -orient P A Q := by
          dsimp [orient, cross, vsub]; ring
        linarith only [hid, horNeg]
      have hP_pol2 := polar_step_pos_loc hcrQ_AP hA_pol
      rw [← hθD_eq] at hP_pol2
      have hdiff : (β0 + ηR + θD) - (β0 + starAngleRight D k2 - SQ) = eQ := by
        dsimp [eQ]; rw [hpadQ]; ring
      rw [← hdiff]
      exact polar_cos_sub_eq_one_loc hlenPQ hP_pol2 hP_pol1
    have hθA_mem := angle_mem_Icc (vsub P A) (vsub Q A)
    have hθD_mem : 0 ≤ θD ∧ θD ≤ Real.pi := by rw [hθD_eq]; exact angle_mem_Icc _ _
    have heA_cases := cos_eq_one_Ioo_neg_pi_three_pi_loc
      (by dsimp [eA]; rw [hpadA]; linarith only [hSA_pos, (hStarLtPi k0).2.1, hθA_mem.1, hηL_pos.1])
      (by dsimp [eA]; rw [hpadA]; linarith only [hA_le, (hStarLtPi (ownerPrev D k0)).2.2.2, hθA_mem.2, hηL_pos.2])
      hcos_eA
    have heQ_cases := cos_eq_one_Ioo_neg_pi_three_pi_loc
      (by dsimp [eQ]; rw [hpadQ]; linarith only [hSQ_pos, (hStarLtPi k2).2.2.2, hθD_mem.1, hηR_pos.1])
      (by dsimp [eQ]; rw [hpadQ]; linarith only [hQ_le, (hStarLtPi k3).2.1, hθD_mem.2, hηR_pos.2])
      hcos_eQ
    have heA0 : eA = 0 := by
      rcases heA_cases with h1 | h1 <;> rcases heQ_cases with h2 | h2 <;>
        linarith only [h1, h2, heSum, Real.pi_pos]
    have heQ0 : eQ = 0 := by linarith only [heSum, heA0]
    exact ⟨hAngP, by dsimp [eA, SA] at heA0; linarith only [heA0],
      by dsimp [eQ, SQ] at heQ0; linarith only [heQ0], hSumX, hSumB, hSumC⟩

/-- **Unified `ZeroFootprintBalance` for all `3`-Step (`5`-Face) Attached-Leaf Blocks**:
proves `(lf.toBlock pp).ZeroFootprintBalance W` simultaneously for degree-4 + left ear,
degree-4 + right ear, and pure degree-5 attached leaves via `sum_faces_eq_boundary`. -/
theorem leaf3Step_zeroFootprintBalance
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    (lf : PhysicalLeaf3Step D) (W : GlobalDualWeights D) (pp : PadParams)
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (hPad : PadMatchesWeights D W lf.p lf.k0 3 pp) :
    (lf.toBlock pp).ZeroFootprintBalance W := by
  let k0 := lf.k0
  let k1 := ownerStep D 1 k0
  let k2 := ownerStep D 2 k0
  let k3 := ownerStep D 3 k0
  let ia := D.boundary.owner k0
  let ib := D.boundary.owner k1
  let ic := D.boundary.owner k2
  let iq := D.boundary.owner k3
  obtain ⟨hpa, hpb, hpc, hpq, hxa, hxb, hxc, hxq, hab, hac, haq, hbc, hbq, hcq⟩ := lf.sites_distinct
  obtain ⟨hpP, hpA, hpD, hlxAD, hleAD, hlxD, hleD, hlxA, hleA⟩ := hPad
  obtain ⟨hAngP, hAngA, hAngQ, hAngX, hAngB, hAngC⟩ := leaf3Step_pad_angle_identities D hU lf
  have hch3 := chain_polar_span_eq D hU k0 (r := 3) (by omega) (by omega)
  have hGap3 : DiskCovering.Geometry.Basic.SignedAngle.value (scaledCenter D ia) (scaledCenter D iq) =
      scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2 := by
    have hv := hch3.2.1
    change _ = ∑ t : Fin 3, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_three] at hv
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hv
    exact hv
  let flux : Fin D.m × Fin D.m → ℝ := fun e =>
    W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
    W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
  have hflux_anti : ∀ e : Fin D.m × Fin D.m, flux e.swap = -flux e := fun e => by
    dsimp [flux, Prod.swap]
    have hlx := W.lx_antisymm e
    have hle := W.le_antisymm e
    dsimp [Prod.swap] at hlx hle
    rw [hlx, hle, sqDist_swap, length_vsub_swap]; ring
  have hcross_anti : ∀ e : Fin D.m × Fin D.m,
      cross (scaledCenter D e.swap.1) (scaledCenter D e.swap.2) / (2 * upperRadius ^ 2) =
      -(cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) := fun e => by
    dsimp [Prod.swap, cross]; ring
  have hSumDir (g : Fin D.m × Fin D.m → ℝ) :
      (∑ e ∈ directedBoundaryOf D lf.faces, g e) =
        g (ia, ib) + g (ib, ic) + g (ic, iq) + g (iq, lf.p) + g (lf.p, ia) := by
    rw [lf.hDir]
    rw [Finset.sum_insert (by simp [hab, hac, haq, hpa.symm]),
      Finset.sum_insert (by simp [hbc, hbq, hpb.symm]),
      Finset.sum_insert (by simp [hcq, hpc.symm]),
      Finset.sum_pair (by intro h; exact hpq.symm (congrArg Prod.fst h))]
    ring
  have hFaceSum : (∑ f ∈ lf.faces, dualFaceWeight W f) =
      W.p lf.p * (∑ f ∈ lf.faces, faceVertexAngle f lf.p) +
      W.p lf.x * (∑ f ∈ lf.faces, faceVertexAngle f lf.x) +
      W.p ia * (∑ f ∈ lf.faces, faceVertexAngle f ia) +
      W.p ib * (∑ f ∈ lf.faces, faceVertexAngle f ib) +
      W.p ic * (∑ f ∈ lf.faces, faceVertexAngle f ic) +
      W.p iq * (∑ f ∈ lf.faces, faceVertexAngle f iq) +
      (cross (scaledCenter D ia) (scaledCenter D ib) +
       cross (scaledCenter D ib) (scaledCenter D ic) +
       cross (scaledCenter D ic) (scaledCenter D iq) +
       cross (scaledCenter D iq) (scaledCenter D lf.p) +
       cross (scaledCenter D lf.p) (scaledCenter D ia)) / (2 * upperRadius ^ 2) +
      (flux (ia, ib) + flux (ib, ic) + flux (ic, iq) + flux (iq, lf.p) + flux (lf.p, ia)) := by
    unfold dualFaceWeight
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hAng : (∑ f ∈ lf.faces, ∑ v : Fin D.m, W.p v * faceVertexAngle f v) =
        W.p lf.p * (∑ f ∈ lf.faces, faceVertexAngle f lf.p) +
        W.p lf.x * (∑ f ∈ lf.faces, faceVertexAngle f lf.x) +
        W.p ia * (∑ f ∈ lf.faces, faceVertexAngle f ia) +
        W.p ib * (∑ f ∈ lf.faces, faceVertexAngle f ib) +
        W.p ic * (∑ f ∈ lf.faces, faceVertexAngle f ic) +
        W.p iq * (∑ f ∈ lf.faces, faceVertexAngle f iq) := by
      rw [Finset.sum_comm]
      have hsub : (∑ v : Fin D.m, ∑ f ∈ lf.faces, W.p v * faceVertexAngle f v) =
          ∑ v ∈ ({lf.p, lf.x, ia, ib, ic, iq} : Finset (Fin D.m)),
            ∑ f ∈ lf.faces, W.p v * faceVertexAngle f v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvNot => ?_
        refine Finset.sum_eq_zero fun f hf => ?_
        have hnm : v ∉ f.val := fun hvf => hvNot (lf.hSub f hf hvf)
        simp [faceVertexAngle, hnm]
      rw [hsub]
      simp only [← Finset.mul_sum]
      rw [Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, lf.p_ne_x, hpa, hpb, hpc, hpq]),
        Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, hxa, hxb, hxc, hxq]),
        Finset.sum_insert (by simp [ia, ib, ic, iq, k0, k1, k2, k3, hab, hac, haq]),
        Finset.sum_insert (by simp [ib, ic, iq, k0, k1, k2, k3, hbc, hbq]),
        Finset.sum_pair hcq]
      ring
    have hArea : (∑ f ∈ lf.faces, scaledFaceArea D f / upperRadius ^ 2) =
        (cross (scaledCenter D ia) (scaledCenter D ib) +
         cross (scaledCenter D ib) (scaledCenter D ic) +
         cross (scaledCenter D ic) (scaledCenter D iq) +
         cross (scaledCenter D iq) (scaledCenter D lf.p) +
         cross (scaledCenter D lf.p) (scaledCenter D ia)) / (2 * upperRadius ^ 2) := by
      have h1 : (∑ f ∈ lf.faces, scaledFaceArea D f / upperRadius ^ 2) =
          ∑ f ∈ lf.faces, ∑ e ∈ directedEdges (positiveTriangle f),
            cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        unfold scaledFaceArea; rw [div_div, Finset.sum_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
      rw [h1, sum_directedEdges_eq_directedBoundary D lf.faces _ hcross_anti, hSumDir]
      ring
    have hFlux : (∑ f ∈ lf.faces, ∑ e ∈ directedEdges (positiveTriangle f), flux e) =
        flux (ia, ib) + flux (ib, ic) + flux (ic, iq) + flux (iq, lf.p) + flux (lf.p, ia) := by
      rw [sum_directedEdges_eq_directedBoundary D lf.faces flux hflux_anti, hSumDir]
    rw [hAng, hArea, hFlux]
  have hk01 : k0 ≠ k1 := fun h => hab (congrArg D.boundary.owner h)
  have hk02 : k0 ≠ k2 := fun h => hac (congrArg D.boundary.owner h)
  have hk12 : k1 ≠ k2 := fun h => hbc (congrArg D.boundary.owner h)
  have hBndSum : (∑ k ∈ ({k0, k1, k2} : Finset (Fin D.B)), dualBoundaryWeight W k) =
      dualBoundaryWeight W k0 + dualBoundaryWeight W k1 + dualBoundaryWeight W k2 := by
    rw [Finset.sum_insert (by simp [hk01, hk02]), Finset.sum_pair hk12]; ring
  have hAreaEq :
      orient (scaledCenter D lf.p) (scaledCenter D ia) (scaledCenter D iq) / (2 * upperRadius ^ 2) -
      cross (scaledCenter D ia) (scaledCenter D iq) / (2 * upperRadius ^ 2) -
      ((cross (scaledCenter D ia) (scaledCenter D ib) +
        cross (scaledCenter D ib) (scaledCenter D ic) +
        cross (scaledCenter D ic) (scaledCenter D iq) +
        cross (scaledCenter D iq) (scaledCenter D lf.p) +
        cross (scaledCenter D lf.p) (scaledCenter D ia)) / (2 * upperRadius ^ 2) -
       (scaledSectorArea D k0 / upperRadius ^ 2 + scaledSectorArea D k1 / upperRadius ^ 2 +
        scaledSectorArea D k2 / upperRadius ^ 2)) = 0 := by
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
      scaledSectorArea_eq_half_cross, div_div, div_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
    have hn0 : D.boundary.next k0 = k1 := rfl
    have hn1 : D.boundary.next k1 = k2 := rfl
    have hn2 : D.boundary.next k2 = k3 := rfl
    rw [hn0, hn1, hn2]
    dsimp [orient, cross, vsub, ia, ib, ic, iq]; ring
  have hLenEq (u v : Point) : (length (vsub v u) / (2 * upperRadius)) ^ 2 =
      sqDist u v / (4 * upperRadius ^ 2) := by
    rw [div_pow, length_sq]
    have hsn : sqNorm (vsub v u) = sqDist u v := by dsimp [sqNorm, vsub, sqDist]; ring
    rw [hsn]; ring
  have hLenSwapP : length (vsub (scaledCenter D iq) (scaledCenter D lf.p)) =
      length (vsub (scaledCenter D lf.p) (scaledCenter D iq)) := length_vsub_swap _ _
  have hSqSwapP : sqDist (scaledCenter D lf.p) (scaledCenter D iq) =
      sqDist (scaledCenter D iq) (scaledCenter D lf.p) := sqDist_swap _ _
  unfold K4ExcisionBlock.ZeroFootprintBalance PhysicalLeaf3Step.toBlock
    K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx K4ExcisionBlock.stepLen
    K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_singleton]
  change physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
      (scaledCenter D lf.p) (scaledCenter D ia) (scaledCenter D iq) +
      dualStepBoundaryWeight W k0 3 0 0 =
      (∑ f ∈ lf.faces, dualFaceWeight W f) +
      (∑ k ∈ ({k0, k1, k2} : Finset (Fin D.B)), dualBoundaryWeight W k) -
      2 * Real.pi * W.p lf.x
  rw [hFaceSum, hBndSum]
  dsimp only [physicalPadWeight, dualStepBoundaryWeight, dualBoundaryWeight, flux]
  rw [hpP, hpA, hpD, hlxAD, hleAD, hlxD, hleD, hlxA, hleA,
    hLenEq, hLenEq, hLenEq, hLenSwapP, hSqSwapP]
  simp only [hwL, hwR, zero_mul, add_zero]
  have hn0 : D.boundary.next k0 = k1 := rfl
  have hn1 : D.boundary.next k1 = k2 := rfl
  have hn2 : D.boundary.next k2 = k3 := rfl
  rw [hn0, hn1, hn2]
  dsimp only [ia, ib, ic, iq, k0, k1, k2, k3] at hAreaEq hGap3 hAngP hAngA hAngQ hAngX hAngB hAngC ⊢
  by_cases hor : 0 ≤ orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
      (scaledCenter D (D.boundary.owner (ownerStep D 3 lf.k0)))
  · simp only [hor, ↓reduceIte] at hAngP hAngA hAngQ ⊢
    linear_combination (hAreaEq + W.L * hGap3 - W.p lf.p * hAngP -
      W.p (D.boundary.owner lf.k0) * hAngA - W.p (D.boundary.owner (ownerStep D 3 lf.k0)) * hAngQ -
      W.p lf.x * hAngX - W.p (D.boundary.owner (ownerStep D 1 lf.k0)) * hAngB -
      W.p (D.boundary.owner (ownerStep D 2 lf.k0)) * hAngC)
  · simp only [hor, ↓reduceIte] at hAngP hAngA hAngQ ⊢
    linear_combination (hAreaEq + W.L * hGap3 - W.p lf.p * hAngP -
      W.p (D.boundary.owner lf.k0) * hAngA - W.p (D.boundary.owner (ownerStep D 3 lf.k0)) * hAngQ -
      W.p lf.x * hAngX - W.p (D.boundary.owner (ownerStep D 1 lf.k0)) * hAngB -
      W.p (D.boundary.owner (ownerStep D 2 lf.k0)) * hAngC)

/-! ### Exhaustive 4-Way Classification of Any Attached Leaf `x ∈ attachedLeafSites D` -/

/-- Exact 4-way geometric classification of any attached leaf `x ∈ attachedLeafSites D`
under `ResidualTarget D`:
1. `leaf4`: `H = 2`, degree-4 leaf (`fanDegree D x = 2`), yielding `PhysicalLeaf4 D` (`stepLen = 2`).
2. `cm4LeftEar`: `H = 3`, degree-4 leaf (`fanDegree D x = 1`) fused with left single ear
   `k1 = ownerStep D 1 lf.k0` (`isSingleEar D k1`), yielding `PhysicalLeaf3Step D` (`stepLen = 3`).
3. `cm4RightEar`: `H = 3`, degree-4 leaf (`fanDegree D x = 1`) fused with right single ear
   `k2 = ownerStep D 2 lf.k0` (`isSingleEar D k2`), yielding `PhysicalLeaf3Step D` (`stepLen = 3`).
4. `cm4Deg5`: `H = 3`, pure degree-5 leaf (`fanDegree D x = 3`), yielding `PhysicalLeaf3Step D`
   (`stepLen = 3`). -/
inductive AttachedLeafKind (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m) where
  | leaf4 (lf : PhysicalLeaf4 D) (hx : lf.x = x) (hfan : fanDegree D x = 2)
  | cm4LeftEar (lf : PhysicalLeaf3Step D) (hx : lf.x = x)
      (hEar : isSingleEar D (ownerStep D 1 lf.k0)) (hfan : fanDegree D x = 1)
      (hfEar : boundaryEdgeFace D (ownerStep D 1 lf.k0) ∈ lf.faces)
      (hOther : ∀ f ∈ lf.faces, f ≠ boundaryEdgeFace D (ownerStep D 1 lf.k0) → x ∈ f.val)
  | cm4RightEar (lf : PhysicalLeaf3Step D) (hx : lf.x = x)
      (hEar : isSingleEar D (ownerStep D 2 lf.k0)) (hfan : fanDegree D x = 1)
      (hfEar : boundaryEdgeFace D (ownerStep D 2 lf.k0) ∈ lf.faces)
      (hOther : ∀ f ∈ lf.faces, f ≠ boundaryEdgeFace D (ownerStep D 2 lf.k0) → x ∈ f.val)
  | cm4Deg5 (lf : PhysicalLeaf3Step D) (hx : lf.x = x)
      (hfan : fanDegree D x = 3)
      (hAllX : ∀ f ∈ lf.faces, x ∈ f.val)

/-- Unique interior neighbor `p` of an attached leaf `x`. -/
def AttachedLeafKind.pSite {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m} :
    AttachedLeafKind D x → Fin D.m
  | .leaf4 lf _ _ => lf.p
  | .cm4LeftEar lf _ _ _ _ _ => lf.p
  | .cm4RightEar lf _ _ _ _ _ => lf.p
  | .cm4Deg5 lf _ _ _ => lf.p

/-- Starting outer-boundary index `k0` of an attached leaf `x`. -/
def AttachedLeafKind.kStart {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m} :
    AttachedLeafKind D x → Fin D.B
  | .leaf4 lf _ _ => lf.k0
  | .cm4LeftEar lf _ _ _ _ _ => lf.k0
  | .cm4RightEar lf _ _ _ _ _ => lf.k0
  | .cm4Deg5 lf _ _ _ => lf.k0

/-- Outer-boundary span (`2` for `leaf4`, `3` for all three `cm4` branches). -/
def AttachedLeafKind.stepLen {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m} :
    AttachedLeafKind D x → ℕ
  | .leaf4 _ _ _ => 2
  | .cm4LeftEar _ _ _ _ _ _ => 3
  | .cm4RightEar _ _ _ _ _ _ => 3
  | .cm4Deg5 _ _ _ _ => 3

/-- Canonical `K4ExcisionBlock D` for a classified attached leaf `x` and pad `pp`. -/
noncomputable def AttachedLeafKind.toBlock {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (K : AttachedLeafKind D x) (pp : PadParams) : K4ExcisionBlock D :=
  match K with
  | .leaf4 lf _ _ => K4ExcisionBlock.leaf4 lf pp
  | .cm4LeftEar lf _ _ _ _ _ => lf.toBlock pp
  | .cm4RightEar lf _ _ _ _ _ => lf.toBlock pp
  | .cm4Deg5 lf _ _ _ => lf.toBlock pp

theorem AttachedLeafKind.toBlock_zeroFootprintBalance
    {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (hU : D.rho < upperRadius) (K : AttachedLeafKind D x)
    (W : GlobalDualWeights D) (pp : PadParams)
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (hPad : PadMatchesWeights D W K.pSite K.kStart K.stepLen pp) :
    (K.toBlock pp).ZeroFootprintBalance W := by
  cases K with
  | leaf4 lf _ _ =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hPad
    exact K4ExcisionBlock.zeroFootprintBalance_leaf4 hU hwL hwR lf pp h1 h2 h3 h4 h5 h6 h7 h8 h9
  | cm4LeftEar lf _ _ _ _ _ =>
    exact leaf3Step_zeroFootprintBalance D hU lf W pp hwL hwR hPad
  | cm4RightEar lf _ _ _ _ _ =>
    exact leaf3Step_zeroFootprintBalance D hU lf W pp hwL hwR hPad
  | cm4Deg5 lf _ _ _ =>
    exact leaf3Step_zeroFootprintBalance D hU lf W pp hwL hwR hPad

/-- Exact active boundary count `B0` produced by excising all ears, quad caps,
and a unique attached leaf `x`: equals `activeBoundaryCount D` when `fanDegree D x ≤ 2`
(`leaf4`, `cm4LeftEar`, `cm4RightEar`) and `activeBoundaryCount D - 1` when
`fanDegree D x = 3` (`cm4Deg5`). -/
noncomputable def attachedLeafActiveB0 (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m) : ℕ :=
  if fanDegree D x = 3 then activeBoundaryCount D - 1 else activeBoundaryCount D

private theorem singleEar_of_interior_chord_face (D : RadialStrictVoronoiCover 30 radius)
    {k0 : Fin D.B} {x : Fin D.m} (hxInt : x ∈ D.interiorSites)
    (hRaw : isRawOOOEars D (ownerStep D 1 k0))
    (fInt : D.Face)
    (hfInt : fInt.val = {x, D.boundary.owner k0, D.boundary.owner (ownerStep D 2 k0)}) :
    isSingleEar D (ownerStep D 1 k0) := by
  let k1 := ownerStep D 1 k0
  let k2 := ownerStep D 2 k0
  have h7 := seven_le_boundary D
  have hprev1 : boundaryPrev D k1 = k0 := by
    rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D k0
  have hnext1 : D.boundary.next k1 = k2 := rfl
  have hne02 : D.boundary.owner k0 ≠ D.boundary.owner k2 := by
    intro h
    have h1 : ownerStep D 0 k0 = ownerStep D 2 k0 := D.owner_injective h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
    exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1) (by omega)
  have hadj02 : VoronoiAdjacent D.center (D.boundary.owner k0) (D.boundary.owner k2) :=
    adjacent_of_face D fInt hne02 (by rw [hfInt]; simp) (by rw [hfInt]; simp [k2])
  let e02 : Edge D.center := edgeOfAdjacent hadj02
  have hfEar_val : (boundaryEdgeFace D k1).val =
      {D.boundary.owner k0, D.boundary.owner k1, D.boundary.owner k2} := by
    rw [rawOOOEars_face_val D hRaw, hprev1, hnext1]
  have hfEar_ne_int : boundaryEdgeFace D k1 ≠ fInt := fun h => by
    have hm : x ∈ (boundaryEdgeFace D k1).val := by rw [h, hfInt]; simp
    rw [hfEar_val] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h1 | h1 <;>
      exact (mem_interiorSites_iff D x).mp hxInt (h1 ▸ D.boundary.owner_boundary _)
  have hcard3_contra (g : D.Face) (hg0 : D.boundary.owner k0 ∈ g.val)
      (hg2 : D.boundary.owner k2 ∈ g.val) (hgNeEar : g ≠ boundaryEdgeFace D k1)
      (hgNeInt : g ≠ fInt) : False := by
    let T : Finset D.Face := {boundaryEdgeFace D k1, fInt, g}
    have hTsub : T ⊆ Finset.univ.filter (fun f : D.Face => touch f e02) := by
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_⟩
      change ({D.boundary.owner k0, D.boundary.owner k2} : Finset (Fin D.m)) ⊆ f.val
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [hfEar_val]; rcases hz with rfl | rfl <;> simp
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [hfInt]; rcases hz with rfl | rfl <;> simp [k2]
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hg0; exact hg2
    have hT3 : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hfEar_ne_int, hgNeEar.symm]),
        Finset.card_pair hgNeInt.symm]
    have hle2 : (Finset.univ.filter (fun f : D.Face => touch f e02)).card ≤ 2 := by
      convert DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two
        D.normalizedCover e02
    have hle3 := Finset.card_le_card hTsub
    omega
  refine ⟨hRaw, ?_⟩
  rintro (hF | hB)
  · have hgval := forwardQuadCap_face_val D hF
    rw [hprev1, hnext1] at hgval
    let g := boundaryEdgeFace D k2
    have hgNeInt : g ≠ fInt := fun h => by
      have hm : x ∈ g.val := by rw [h, hfInt]; simp
      rw [hgval] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 <;>
        exact (mem_interiorSites_iff D x).mp hxInt (h1 ▸ D.boundary.owner_boundary _)
    have hgNeEar : g ≠ boundaryEdgeFace D k1 := fun h => by
      have hm : D.boundary.owner (boundaryShift D k1 2) ∈ (boundaryEdgeFace D k1).val := by
        rw [← h, hgval]; simp [k1]
      rw [hfEar_val] at hm
      have hsh3 : boundaryShift D k1 2 = ownerStep D 3 k0 := by
        rw [← ownerStep_eq_boundaryShift]; dsimp only [k1]; rw [ownerStep_add]
      rw [hsh3] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · have hEq : ownerStep D 3 k0 = ownerStep D 0 k0 := D.owner_injective h1
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hEq) (by omega)
      · have hEq : ownerStep D 3 k0 = ownerStep D 1 k0 := D.owner_injective h1
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hEq) (by omega)
      · have hEq : ownerStep D 3 k0 = ownerStep D 2 k0 := D.owner_injective h1
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hEq) (by omega)
    exact hcard3_contra g (by rw [hgval]; simp) (by rw [hgval]; simp) hgNeEar hgNeInt
  · have hgval := backwardQuadCap_face_val D hB
    rw [hprev1, hnext1] at hgval
    let g := boundaryEdgeFace D (boundaryPrev D k0)
    have hgNeInt : g ≠ fInt := fun h => by
      have hm : x ∈ g.val := by rw [h, hfInt]; simp
      rw [hgval] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 <;>
        exact (mem_interiorSites_iff D x).mp hxInt (h1 ▸ D.boundary.owner_boundary _)
    have hgNeEar : g ≠ boundaryEdgeFace D k1 := fun h => by
      have hm : D.boundary.owner (boundaryPrev D k0) ∈ (boundaryEdgeFace D k1).val := by
        rw [← h, hgval]; simp
      rw [hfEar_val] at hm
      have hp_eq : ownerStep D 1 (boundaryPrev D k0) = k0 := by
        rw [boundaryPrev_eq_ownerPrev]; exact ownerNext_ownerPrev D k0
      have hk1_eq : ownerStep D 2 (boundaryPrev D k0) = k1 := by
        change D.boundary.next (ownerStep D 1 (boundaryPrev D k0)) = k1; rw [hp_eq]; rfl
      have hk2_eq : ownerStep D 3 (boundaryPrev D k0) = k2 := by
        change D.boundary.next (ownerStep D 2 (boundaryPrev D k0)) = k2; rw [hk1_eq]; rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1
      · have hEq : ownerStep D 0 (boundaryPrev D k0) = ownerStep D 1 (boundaryPrev D k0) :=
          (D.owner_injective h1).trans hp_eq.symm
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (boundaryPrev D k0) (by omega) (by omega)).mp hEq) (by omega)
      · have hEq : ownerStep D 0 (boundaryPrev D k0) = ownerStep D 2 (boundaryPrev D k0) :=
          (D.owner_injective h1).trans hk1_eq.symm
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (boundaryPrev D k0) (by omega) (by omega)).mp hEq) (by omega)
      · have hEq : ownerStep D 0 (boundaryPrev D k0) = ownerStep D 3 (boundaryPrev D k0) :=
          (D.owner_injective h1).trans hk2_eq.symm
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D (boundaryPrev D k0) (by omega) (by omega)).mp hEq) (by omega)
    exact hcard3_contra g (by rw [hgval]; simp) (by rw [hgval]; simp) hgNeEar hgNeInt

private theorem fanDegree_eq_of_boundary_faces (D : RadialStrictVoronoiCover 30 radius)
    {x : Fin D.m} (hxInt : x ∈ D.interiorSites) (J : Finset (Fin D.B))
    (hiff : ∀ j : Fin D.B, x ∈ (boundaryEdgeFace D j).val ↔ j ∈ J) :
    fanDegree D x = J.card := by
  unfold fanDegree shellBoundaryEdges
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hiff j]
  constructor
  · intro hEq; rw [← hEq]; exact (boundaryEdgeApex_spec D j).1
  · intro hxMem
    rw [boundaryEdgeFace_val D j] at hxMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem
    rcases hxMem with h | h | h
    · exact ((mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)).elim
    · exact ((mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)).elim
    · exact h.symm

private theorem faceIndicator_eq_of_edgeCoefficient_eq {D : RadialStrictVoronoiCover 30 radius}
    {a b : D.Face → ZMod 2} (h : ∀ e : Edge D.center, edgeCoefficient a e = edgeCoefficient b e) :
    a = b := by
  have hlin := Fintype.linearIndependent_iff.mp
    (VoronoiCycleFilling.faceBoundary_linearIndependent D.normalizedCover)
    (fun f => a f + b f)
  have hz2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
    by_cases h1 : z = 1
    · exact Or.inr h1
    · exact Or.inl (zmod2_eq_zero_of_ne_one h1)
  have hzero : (∑ f : D.Face, (a f + b f) • faceBoundary f) = 0 := by
    funext e
    have h1 : (∑ f : D.Face, (a f + b f) • faceBoundary f) e =
        edgeCoefficient a e + edgeCoefficient b e := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeCoefficient, add_mul,
        Finset.sum_add_distrib]
    rw [h1, h e]; change edgeCoefficient b e + edgeCoefficient b e = 0
    rcases hz2 (edgeCoefficient b e) with hz | hz <;> rw [hz] <;> rfl
  funext f
  have hfg := hlin hzero f
  rcases hz2 (a f) with ha | ha <;> rcases hz2 (b f) with hb | hb <;>
    rw [ha, hb] at hfg ⊢
  · simp at hfg
  · simp at hfg

/-- Private rotated-star data around an attached leaf `x ∈ attachedLeafSites D`. -/
private structure AttachedLeafStarData (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m) where
  hxSh : x ∈ ShellSites D
  hxInt : x ∈ D.interiorSites
  hxNotB : x ∉ unitBoundaryCells D.center
  p : Fin D.m
  hpInt : p ∈ D.interiorSites
  hpNeX : p ≠ x
  hIntEq : neighbors D.center x ∩ D.interiorSites = {p}
  k : ℕ
  hk4 : 4 ≤ k
  nbr : Fin k → Neighbor D.center x
  F : Fin k ≃ IncidentFace D.center x
  hnbr_inj : Function.Injective nbr
  hnbr_surj : Function.Surjective nbr
  hnbr0_eq_p : (nbr ⟨0, by omega⟩).val = p
  hF_edges : ∀ i : Fin k,
    directedEdges (positiveTriangle (F i).val) =
      {(x, (nbr i).val), ((nbr i).val, (nbr (finRotate k i)).val),
       ((nbr (finRotate k i)).val, x)}
  hF_val : ∀ i : Fin k,
    (F i).val.val = {x, (nbr i).val, (nbr (finRotate k i)).val}
  hF_orient : ∀ i : Fin k,
    0 < orient (D.center x) (D.center (nbr i).val) (D.center (nbr (finRotate k i)).val)
  hIncX_eq : incidentFaces D x = Finset.univ.image (fun i : Fin k => (F i).val)
  hF_val_inj : Function.Injective (fun i : Fin k => (F i).val)
  idx : Fin (k - 1) → Fin D.B
  hidx_spec : ∀ t : Fin (k - 1), D.boundary.owner (idx t) = (nbr ⟨t.val + 1, by omega⟩).val
  hidx_inj : Function.Injective idx
  r : Fin (k - 2) → ℕ
  hr_spec : ∀ t : Fin (k - 2),
    1 ≤ r t ∧ r t < D.B ∧
    ownerStep D (r t) (idx ⟨t.val, by omega⟩) = idx ⟨t.val + 1, by omega⟩
  hFT_adj : ∀ t : Fin (k - 2),
    VoronoiAdjacent D.center (D.boundary.owner (idx ⟨t.val, by omega⟩))
      (D.boundary.owner (idx ⟨t.val + 1, by omega⟩))
  hFT_edge : ∀ t : Fin (k - 2),
    (D.boundary.owner (idx ⟨t.val, by omega⟩), D.boundary.owner (idx ⟨t.val + 1, by omega⟩)) ∈
      directedEdges (positiveTriangle (F ⟨t.val + 1, by omega⟩).val)
  hadj1 : VoronoiAdjacent D.center (D.boundary.owner (idx ⟨0, by omega⟩)) p
  hadj2_last : VoronoiAdjacent D.center p (D.boundary.owner (idx ⟨k - 2, by omega⟩))

private theorem attachedLeaf_star_rot_succ {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (st : AttachedLeafStarData D x) (m : ℕ) (hm : m + 1 < st.k) :
    finRotate st.k ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
  apply Fin.ext; rw [finRotate_val, Nat.mod_eq_of_lt hm]

private theorem attachedLeaf_star_rot_last {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (st : AttachedLeafStarData D x) :
    finRotate st.k ⟨st.k - 1, by have := st.hk4; omega⟩ = ⟨0, by have := st.hk4; omega⟩ := by
  have hk4 := st.hk4
  apply Fin.ext; rw [finRotate_val, show st.k - 1 + 1 = st.k by omega, Nat.mod_self]

private theorem attachedLeaf_star_exists (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (x : Fin D.m) (hx : x ∈ attachedLeafSites D) :
    Nonempty (AttachedLeafStarData D x) := by
  have hxSh : x ∈ ShellSites D := (Finset.mem_filter.mp hx).1
  have hxInt : x ∈ D.interiorSites := ShellSites_subset_interior D hxSh
  have hxNotB : x ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D x).mp hxInt
  have hIntCardLe : (neighbors D.center x ∩ D.interiorSites).card ≤ 1 :=
    (Finset.mem_filter.mp hx).2.1
  have hIntCard : 11 ≤ D.interiorSites.card := by
    have hbi := Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
    rcases hT.2.2.1 with h29 | h30
    · have h := hT.2.2.2.1 h29; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · have h := hT.2.2.2.2 h30; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hexY : ∃ y ∈ D.interiorSites, y ≠ x := by
    have hpos : 0 < (D.interiorSites.erase x).card := by
      rw [Finset.card_erase_of_mem hxInt]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
  have hexP : ∃ p ∈ neighbors D.center x ∩ D.interiorSites, True := by
    obtain ⟨y, hyInt, hyNe⟩ := hexY
    have hpath := interior_graph_connected D hT
      ⟨x, (interiorSites_eq D) ▸ hxInt⟩ ⟨y, (interiorSites_eq D) ▸ hyInt⟩
    cases hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hyNe rfl).elim
    | @head a b hab _ _ =>
      exact ⟨b.val, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hab, (interiorSites_eq D).symm ▸ b.property⟩, trivial⟩
  let p : Fin D.m := hexP.choose
  have hpMem : p ∈ neighbors D.center x ∩ D.interiorSites := hexP.choose_spec.1
  have hpAdj : VoronoiAdjacent D.center x p := mem_neighbors.mp (Finset.mem_inter.mp hpMem).1
  have hpInt : p ∈ D.interiorSites := (Finset.mem_inter.mp hpMem).2
  have hpNeX : p ≠ x := hpAdj.1.symm
  have hIntEq : neighbors D.center x ∩ D.interiorSites = {p} := by
    have h1 : (neighbors D.center x ∩ D.interiorSites).card = 1 := by
      have hpos := Finset.card_pos.mpr ⟨p, hpMem⟩; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hpw : p = w := Finset.mem_singleton.mp (hw ▸ hpMem)
    rw [hw, hpw]
  generalize hk_def : (neighbors D.center x).card = k
  have hk4 : 4 ≤ k := hk_def ▸ interior_degree_ge_four D hxInt
  obtain ⟨nbr0, F0, hcyc0⟩ := VoronoiFullStar.exists_cycle D.normalizedCover hxNotB (k := k) hk_def
  have hnbr0_inj : Function.Injective nbr0 := by
    intro i j hij; apply F0.injective; rw [(hcyc0 i).2, (hcyc0 j).2, hij]
  have hnbr0_surj : Function.Surjective nbr0 := by
    have hcard : Fintype.card (Neighbor D.center x) = k := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
        Fintype.card_coe, hk_def]
    exact ((Fintype.bijective_iff_injective_and_card nbr0).mpr ⟨hnbr0_inj, by rw [Fintype.card_fin, hcard]⟩).2
  obtain ⟨i0, hi0⟩ := hnbr0_surj ⟨p, hpAdj⟩
  have hiter_val (m : ℕ) : ((finRotate k)^[m] i0).val = (i0.val + m) % k := by
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i0.isLt]
    | succ m ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod, Nat.add_assoc]
  have hrot_iter (i : Fin k) :
      finRotate k ((finRotate k)^[i.val] i0) = (finRotate k)^[(finRotate k i).val] i0 := by
    apply Fin.ext
    rw [finRotate_val, hiter_val, hiter_val, finRotate_val, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  let rotEquiv : Fin k ≃ Fin k :=
    { toFun := fun i => (finRotate k)^[i.val] i0
      invFun := fun j => ⟨(j.val + k - i0.val) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only; rw [hiter_val]
        have hi := i.isLt; have h0 := i0.isLt
        by_cases hle : i0.val + i.val < k
        · rw [Nat.mod_eq_of_lt hle, show i0.val + i.val + k - i0.val = i.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hmod : (i0.val + i.val) % k = i0.val + i.val - k := by
            rw [← Nat.mod_eq_of_lt (show i0.val + i.val - k < k by omega),
              ← Nat.add_mod_right (i0.val + i.val - k) k,
              show i0.val + i.val - k + k = i0.val + i.val by omega]
          rw [hmod, show i0.val + i.val - k + k - i0.val = i.val by omega, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        apply Fin.ext; dsimp only; rw [hiter_val]
        have hj := j.isLt; have h0 := i0.isLt
        rw [Nat.add_mod_mod, show i0.val + (j.val + k - i0.val) = j.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  let nbr : Fin k → Neighbor D.center x := fun i => nbr0 (rotEquiv i)
  let F : Fin k ≃ IncidentFace D.center x := rotEquiv.trans F0
  have hcyc (i : Fin k) :
      (VoronoiPositiveStar.step D.normalizedCover hxNotB (nbr i)).next = nbr (finRotate k i) ∧
      F i = (VoronoiPositiveStar.step D.normalizedCover hxNotB (nbr i)).face := by
    have h1 := hcyc0 (rotEquiv i)
    refine ⟨?_, h1.2⟩
    change (VoronoiPositiveStar.step D.normalizedCover hxNotB (nbr0 (rotEquiv i))).next =
      nbr0 (rotEquiv (finRotate k i))
    rw [h1.1]; congr 1; exact hrot_iter i
  have hnbr_inj : Function.Injective nbr := hnbr0_inj.comp rotEquiv.injective
  have hnbr_surj : Function.Surjective nbr := hnbr0_surj.comp rotEquiv.surjective
  have hnbr0_eq_p : (nbr ⟨0, by omega⟩).val = p := by
    change (nbr0 i0).val = p; rw [hi0]
  have hF_edges (i : Fin k) :
      directedEdges (positiveTriangle (F i).val) =
        {(x, (nbr i).val), ((nbr i).val, (nbr (finRotate k i)).val),
         ((nbr (finRotate k i)).val, x)} := by
    rw [(hcyc i).2, VoronoiFullStar.step_edges D.normalizedCover hxNotB (nbr i), (hcyc i).1]
  have hF_val (i : Fin k) :
      (F i).val.val = {x, (nbr i).val, (nbr (finRotate k i)).val} := by
    rw [(hcyc i).2, (VoronoiPositiveStar.step D.normalizedCover hxNotB (nbr i)).complete_faces, (hcyc i).1]
  have hF_orient (i : Fin k) :
      0 < orient (D.center x) (D.center (nbr i).val) (D.center (nbr (finRotate k i)).val) :=
    (face_dir_from_edge_and_val_loc D (F i).val (hF_val i) (by rw [hF_edges i]; simp)).2
  have hIncX_eq : incidentFaces D x = Finset.univ.image (fun i : Fin k => (F i).val) := by
    ext f
    simp only [incidentFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hxf; exact ⟨F.symm ⟨f, hxf⟩, by rw [F.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; exact (F i).property
  have hF_val_inj : Function.Injective (fun i : Fin k => (F i).val) :=
    fun i j hij => F.injective (Subtype.ext hij)
  have hnbr_bnd (t : Fin (k - 1)) :
      (nbr ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ∈ BoundarySites D := by
    by_contra hnb
    have hvInt : (nbr ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ∈ D.interiorSites := by
      rw [mem_interiorSites_iff]; exact fun hb => hnb ((mem_BoundarySites_iff D _).mpr
        (by obtain ⟨j, hj⟩ := (D.boundary.owner_range _).mp hb; exact ⟨j, hj⟩))
    have hm : (nbr ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val ∈
        neighbors D.center x ∩ D.interiorSites :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (nbr _).property, hvInt⟩
    rw [hIntEq] at hm
    have hEqP : (nbr ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩).val = (nbr ⟨0, by omega⟩).val :=
      (Finset.mem_singleton.mp hm).trans hnbr0_eq_p.symm
    have hv : t.val + 1 = 0 := congrArg Fin.val (hnbr_inj (Subtype.ext hEqP))
    omega
  let idx : Fin (k - 1) → Fin D.B := fun t => ((mem_BoundarySites_iff D _).mp (hnbr_bnd t)).choose
  have hidx_spec (t : Fin (k - 1)) :
      D.boundary.owner (idx t) = (nbr ⟨t.val + 1, by omega⟩).val :=
    ((mem_BoundarySites_iff D _).mp (hnbr_bnd t)).choose_spec
  have hidx_inj : Function.Injective idx := fun t1 t2 h => by
    have h1 := hidx_spec t1; have h2 := hidx_spec t2; rw [h] at h1
    have hv : t1.val + 1 = t2.val + 1 := congrArg Fin.val (hnbr_inj (Subtype.ext (h1.symm.trans h2)))
    exact Fin.ext (by omega)
  have hrot_succ (m : ℕ) (hm : m + 1 < k) : finRotate k ⟨m, by omega⟩ = ⟨m + 1, hm⟩ := by
    apply Fin.ext; rw [finRotate_val, Nat.mod_eq_of_lt hm]
  have hrot_last : finRotate k ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; rw [finRotate_val, show k - 1 + 1 = k by omega, Nat.mod_self]
  let idx0 (t : Fin (k - 2)) : Fin (k - 1) :=
    ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le_sub_left (Nat.le_succ 1) k)⟩
  let idx1 (t : Fin (k - 2)) : Fin (k - 1) :=
    ⟨t.val + 1, Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_eq t.isLt (Nat.sub_sub k 1 1).symm)⟩
  let r : Fin (k - 2) → ℕ := fun t =>
    ((idx (idx1 t)).val + D.B - (idx (idx0 t)).val) % D.B
  have hr_spec (t : Fin (k - 2)) :
      1 ≤ r t ∧ r t < D.B ∧
      ownerStep D (r t) (idx (idx0 t)) = idx (idx1 t) := by
    have hlt : r t < D.B := Nat.mod_lt _ D.boundary.count_pos
    have hstep : ownerStep D (r t) (idx (idx0 t)) = idx (idx1 t) := by
      apply Fin.ext; rw [ownerStep_val]
      have h1 := (idx (idx0 t)).isLt; have h2 := (idx (idx1 t)).isLt
      dsimp only [r]
      rw [Nat.add_mod_mod,
        show (idx (idx0 t)).val + ((idx (idx1 t)).val + D.B - (idx (idx0 t)).val) =
          (idx (idx1 t)).val + D.B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hpos : 1 ≤ r t := by
      by_contra h0; push Not at h0
      have hr0 : r t = 0 := by omega
      rw [hr0] at hstep
      have hv : (idx0 t).val = (idx1 t).val := congrArg Fin.val (hidx_inj hstep)
      dsimp only [idx0, idx1] at hv; omega
    exact ⟨hpos, hlt, hstep⟩
  have hFT_adj (t : Fin (k - 2)) :
      VoronoiAdjacent D.center (D.boundary.owner (idx (idx0 t)))
        (D.boundary.owner (idx (idx1 t))) := by
    have hne : D.boundary.owner (idx (idx0 t)) ≠ D.boundary.owner (idx (idx1 t)) :=
      D.owner_injective.ne (fun h => by
        have hv : (idx0 t).val = (idx1 t).val := congrArg Fin.val (hidx_inj h)
        dsimp only [idx0, idx1] at hv; omega)
    have hfv := hF_val ⟨t.val + 1, Nat.add_lt_of_lt_sub (idx0 t).isLt⟩
    rw [hrot_succ (t.val + 1) (Nat.add_lt_of_lt_sub (idx1 t).isLt), ← hidx_spec (idx0 t),
      ← hidx_spec (idx1 t)] at hfv
    exact adjacent_of_face D (F ⟨t.val + 1, Nat.add_lt_of_lt_sub (idx0 t).isLt⟩).val hne
      (by rw [hfv]; simp) (by rw [hfv]; simp)
  have hFT_edge (t : Fin (k - 2)) :
      (D.boundary.owner (idx (idx0 t)), D.boundary.owner (idx (idx1 t))) ∈
        directedEdges (positiveTriangle (F ⟨t.val + 1, Nat.add_lt_of_lt_sub (idx0 t).isLt⟩).val) := by
    have hfe := hF_edges ⟨t.val + 1, Nat.add_lt_of_lt_sub (idx0 t).isLt⟩
    rw [hrot_succ (t.val + 1) (Nat.add_lt_of_lt_sub (idx1 t).isLt), ← hidx_spec (idx0 t),
      ← hidx_spec (idx1 t)] at hfe
    rw [hfe]; simp
  have hadj1 : VoronoiAdjacent D.center (D.boundary.owner (idx ⟨0, by omega⟩)) p := by
    have hne : D.boundary.owner (idx ⟨0, by omega⟩) ≠ p :=
      fun h => (mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary _)
    have hfv := hF_val ⟨0, by omega⟩
    rw [hrot_succ 0 (by omega), hnbr0_eq_p, ← hidx_spec ⟨0, by omega⟩] at hfv
    exact adjacent_of_face D (F ⟨0, by omega⟩).val hne (by rw [hfv]; simp) (by rw [hfv]; simp)
  have hadj2_last : VoronoiAdjacent D.center p (D.boundary.owner (idx ⟨k - 2, by omega⟩)) := by
    have hne : p ≠ D.boundary.owner (idx ⟨k - 2, by omega⟩) :=
      fun h => (mem_interiorSites_iff D p).mp hpInt (h ▸ D.boundary.owner_boundary _)
    have hfv := hF_val ⟨k - 1, by omega⟩
    have hidxLast : (nbr ⟨k - 1, by omega⟩).val = D.boundary.owner (idx ⟨k - 2, by omega⟩) := by
      have hEqIdx : (⟨k - 1, by omega⟩ : Fin k) = ⟨(k - 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hEqIdx]; exact (hidx_spec ⟨k - 2, by omega⟩).symm
    rw [hrot_last, hnbr0_eq_p, hidxLast] at hfv
    exact adjacent_of_face D (F ⟨k - 1, by omega⟩).val hne (by rw [hfv]; simp) (by rw [hfv]; simp)
  exact ⟨⟨hxSh, hxInt, hxNotB, p, hpInt, hpNeX, hIntEq, k, hk4, nbr, F, hnbr_inj, hnbr_surj,
    hnbr0_eq_p, hF_edges, hF_val, hF_orient, hIncX_eq, hF_val_inj, idx, hidx_spec, hidx_inj,
    r, hr_spec, hFT_adj, hFT_edge, hadj1, hadj2_last⟩⟩

/-- Exact `ZMod 2` boundary of `incidentFaces D x`: consists precisely of the `k` rim edges
`{O_{k0}, p}`, `{p, O_{kLast}}`, and `{O_{idx t}, O_{idx (t+1)}}` (`t: Fin (k - 2)`). -/
private theorem attachedLeaf_incX_coeff {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (st : AttachedLeafStarData D x) (e : Edge D.center) :
    edgeCoefficient (faceIndicator D (incidentFaces D x)) e =
      if e = edgeOfAdjacent st.hadj1 ∨ e = edgeOfAdjacent st.hadj2_last ∨
        ∃ t : Fin (st.k - 2), e = edgeOfAdjacent (st.hFT_adj t)
      then 1 else 0 := by
  have hk4 := st.hk4
  have hsum_eq : edgeCoefficient (faceIndicator D (incidentFaces D x)) e =
      ∑ i : Fin st.k, if touch (st.F i).val e then (1 : ZMod 2) else 0 := by
    unfold edgeCoefficient
    rw [← Finset.sum_subset (Finset.subset_univ (incidentFaces D x)) (fun f _ hf => by
      simp [faceIndicator, hf]), st.hIncX_eq, Finset.sum_image (fun i _ j _ h => st.hF_val_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : touch (st.F i).val e
    · simp [faceIndicator, faceBoundary, ht]
    · simp [faceIndicator, faceBoundary, ht]
  rw [hsum_eq]
  by_cases hxe : x ∈ e.val
  · have hnotRim : ¬ (e = edgeOfAdjacent st.hadj1 ∨ e = edgeOfAdjacent st.hadj2_last ∨
        ∃ t : Fin (st.k - 2), e = edgeOfAdjacent (st.hFT_adj t)) := by
      rintro (rfl | rfl | ⟨t, rfl⟩)
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with h1 | h1
        · exact (mem_interiorSites_iff D x).mp st.hxInt (h1 ▸ D.boundary.owner_boundary _)
        · exact st.hpNeX h1.symm
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with h1 | h1
        · exact st.hpNeX h1.symm
        · exact (mem_interiorSites_iff D x).mp st.hxInt (h1 ▸ D.boundary.owner_boundary _)
      · simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with h1 | h1 <;>
          exact (mem_interiorSites_iff D x).mp st.hxInt (h1 ▸ D.boundary.owner_boundary _)
    rw [ite_eq_right hnotRim]
    have headj : VoronoiAdjacent D.center e.src e.dst :=
      (pair_mem_voronoiEdges_iff D.center e.src e.dst).mp (e.val_eq ▸ e.property)
    have hother : ∃ w : Fin D.m, e.val = {x, w} ∧ VoronoiAdjacent D.center x w := by
      rcases (e.mem_iff x).mp hxe with hx1 | hx2
      · exact ⟨e.dst, by rw [hx1]; exact e.val_eq, by rw [hx1]; exact headj⟩
      · exact ⟨e.src, by rw [hx2, Finset.pair_comm]; exact e.val_eq,
          by rw [hx2]; exact ⟨headj.1.symm, headj.2.choose, headj.2.choose_spec.2, headj.2.choose_spec.1⟩⟩
    obtain ⟨w, hew, hadjXW⟩ := hother
    obtain ⟨iW, hiW_sub⟩ := st.hnbr_surj ⟨w, hadjXW⟩
    have hiW : (st.nbr iW).val = w := congrArg Subtype.val hiW_sub
    let iPrev := (finRotate st.k).symm iW
    have hne_ip : iPrev ≠ iW := fun h => by
      have h1 := congrArg (finRotate st.k) h
      rw [(finRotate st.k).apply_symm_apply] at h1
      have hv := congrArg Fin.val h1; rw [finRotate_val] at hv
      have hi := iW.isLt
      by_cases hlt : iW.val + 1 < st.k
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [show iW.val + 1 = st.k by omega, Nat.mod_self] at hv; omega
    have htouch_iff (i : Fin st.k) : touch (st.F i).val e ↔ i = iW ∨ i = iPrev := by
      change e.val ⊆ (st.F i).val.val ↔ _
      rw [hew, st.hF_val i]
      constructor
      · intro hsub
        have hwM : w ∈ ({x, (st.nbr i).val, (st.nbr (finRotate st.k i)).val} : Finset (Fin D.m)) :=
          hsub (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwM
        rcases hwM with h1 | h1 | h1
        · exact (hadjXW.1 h1.symm).elim
        · left; exact st.hnbr_inj (Subtype.ext (h1.symm.trans hiW.symm))
        · right
          have hrot : finRotate st.k i = iW := st.hnbr_inj (Subtype.ext (h1.symm.trans hiW.symm))
          exact ((finRotate st.k).symm_apply_apply i).symm.trans (congrArg (finRotate st.k).symm hrot)
      · rintro (rfl | rfl)
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl; left; rfl; right; left; exact hiW.symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · left; rfl
          · right; right; rw [(finRotate st.k).apply_symm_apply]; exact hiW.symm
    rw [Finset.sum_congr rfl fun i _ => by rw [htouch_iff i]]
    have hfilt : (∑ i : Fin st.k, if i = iW ∨ i = iPrev then (1 : ZMod 2) else 0) =
        ∑ _i ∈ ({iW, iPrev} : Finset (Fin st.k)), (1 : ZMod 2) := by
      have hsub : (∑ i ∈ ({iW, iPrev} : Finset (Fin st.k)),
          if i = iW ∨ i = iPrev then (1 : ZMod 2) else 0) =
          ∑ i : Fin st.k, if i = iW ∨ i = iPrev then (1 : ZMod 2) else 0 :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [hi.1, hi.2]
      rw [← hsub]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; simp [hi]
    trans (∑ _i ∈ ({iW, iPrev} : Finset (Fin st.k)), (1 : ZMod 2))
    · convert hfilt
    · rw [Finset.sum_pair hne_ip.symm]; exact (rfl : (1 : ZMod 2) + 1 = 0)
  · have htouch_iff (i : Fin st.k) :
        touch (st.F i).val e ↔ e.val = {(st.nbr i).val, (st.nbr (finRotate st.k i)).val} := by
      change e.val ⊆ (st.F i).val.val ↔ _
      rw [st.hF_val i]
      constructor
      · intro hsub
        have hsub2 : e.val ⊆ {(st.nbr i).val, (st.nbr (finRotate st.k i)).val} := by
          intro z hz; have hm := hsub hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          exact hm.resolve_left (fun hzx => hxe (hzx ▸ hz))
        exact Finset.eq_of_subset_of_card_le hsub2 (by rw [e.card]; exact Finset.card_le_two)
      · intro hEq; rw [hEq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hidxLast : (st.nbr ⟨st.k - 1, by omega⟩).val = D.boundary.owner (st.idx ⟨st.k - 2, by omega⟩) := by
      have hEq : (⟨st.k - 1, by omega⟩ : Fin st.k) = ⟨(st.k - 2) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hEq]; exact (st.hidx_spec ⟨st.k - 2, by omega⟩).symm
    have hrim_iff : (∃ i : Fin st.k, e.val = {(st.nbr i).val, (st.nbr (finRotate st.k i)).val}) ↔
        (e = edgeOfAdjacent st.hadj1 ∨ e = edgeOfAdjacent st.hadj2_last ∨
         ∃ t : Fin (st.k - 2), e = edgeOfAdjacent (st.hFT_adj t)) := by
      constructor
      · rintro ⟨i, hiEq⟩
        by_cases h0 : i.val = 0
        · left; apply Subtype.ext; rw [hiEq, show i = ⟨0, by omega⟩ from Fin.ext h0,
            attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p, ← st.hidx_spec ⟨0, by omega⟩]
          exact Finset.pair_comm _ _
        · by_cases hL : i.val = st.k - 1
          · right; left; apply Subtype.ext; rw [hiEq, show i = ⟨st.k - 1, by omega⟩ from Fin.ext hL,
              attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hidxLast]
            exact Finset.pair_comm _ _
          · right; right
            refine ⟨⟨i.val - 1, by omega⟩, Subtype.ext ?_⟩
            have hi' : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have h1 : (st.nbr i).val = D.boundary.owner (st.idx ⟨i.val - 1, by omega⟩) :=
              (congrArg (fun z => (st.nbr z).val) hi').trans (st.hidx_spec ⟨i.val - 1, by omega⟩).symm
            have h2 : (st.nbr (finRotate st.k i)).val =
                D.boundary.owner (st.idx ⟨(i.val - 1) + 1, by omega⟩) :=
              (congrArg (fun z => (st.nbr (finRotate st.k z)).val) hi').trans (by
                rw [attachedLeaf_star_rot_succ st ((i.val - 1) + 1) (by omega)]
                exact (st.hidx_spec ⟨(i.val - 1) + 1, by omega⟩).symm)
            rw [hiEq, h1, h2]; rfl
      · rintro (rfl | rfl | ⟨t, rfl⟩)
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p, ← st.hidx_spec ⟨0, by omega⟩]
          exact Finset.pair_comm _ _
        · refine ⟨⟨st.k - 1, by omega⟩, ?_⟩
          rw [attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hidxLast]
          exact Finset.pair_comm _ _
        · refine ⟨⟨t.val + 1, by omega⟩, ?_⟩
          rw [attachedLeaf_star_rot_succ st (t.val + 1) (by omega),
            ← st.hidx_spec ⟨t.val, by omega⟩, ← st.hidx_spec ⟨t.val + 1, by omega⟩]
          rfl
    rw [Finset.sum_congr rfl fun i _ => by rw [htouch_iff i]]
    by_cases hex : ∃ i : Fin st.k, e.val = {(st.nbr i).val, (st.nbr (finRotate st.k i)).val}
    · rw [ite_eq_left (hrim_iff.mp hex)]
      obtain ⟨i1, hi1⟩ := hex
      have huniq (i : Fin st.k) (hi : e.val = {(st.nbr i).val, (st.nbr (finRotate st.k i)).val}) : i = i1 := by
        have h1 : (st.F i).val.val = (st.F i1).val.val := by rw [st.hF_val i, st.hF_val i1, ← hi, hi1]
        exact st.hF_val_inj (Subtype.ext h1)
      refine (Finset.sum_eq_single i1 (fun i _ hne => ?_)
        (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
      · split_ifs with h
        · exact (hne (huniq i h)).elim
        · rfl
      · convert ite_eq_left hi1
    · rw [ite_eq_right (fun h => hex (hrim_iff.mpr h))]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun h => hex ⟨i, h⟩)

/-- Pure-`OOO` short-span cap for a single consecutive boundary gap `r t` around `x`. -/
private theorem attachedLeaf_chord_cap_one {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (hT : ResidualTarget D) (st : AttachedLeafStarData D x) (t : Fin (st.k - 2)) :
    ∃ C : Finset D.Face,
      st.r t ≤ D.B - 14 ∧
      (∀ f ∈ C, f.val ⊆ (Finset.univ : Finset (Fin (st.r t + 1))).image
        (fun s => D.boundary.owner (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)))) ∧
      (∀ f ∈ C, f.val ⊆ BoundarySites D) ∧
      (∀ j : Fin (st.r t - 1), ∀ f : D.Face,
        D.boundary.owner (ownerStep D (j.val + 1) (st.idx ⟨t.val, by omega⟩)) ∈ f.val → f ∈ C) ∧
      (∀ s : Fin (st.r t), 2 ≤ st.r t →
        boundaryEdgeFace D (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)) ∈ C) ∧
      (st.r t = 1 → C = ∅) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D C) e =
          if st.r t = 1 then 0
          else if e = edgeOfAdjacent (st.hFT_adj t) ∨
            ∃ s : Fin (st.r t),
              e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)))
          then 1 else 0) := by
  have hB15 : 15 ≤ D.B := by
    rcases hT.2.2.1 with h29 | h30
    · have h := hT.2.2.2.1 h29; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · have h := hT.2.2.2.2 h30; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
  obtain ⟨hr1, hrB, hrSt⟩ := st.hr_spec t
  by_cases hrEq1 : st.r t = 1
  · refine ⟨∅, by omega, by simp, by simp, fun j => by have := j.isLt; omega, fun _ h2 => by omega,
      fun _ => rfl, fun e => by simp [hrEq1, edgeCoefficient, faceIndicator]⟩
  · have hr2 : 2 ≤ st.r t := by omega
    have hrNeB1 : st.r t ≠ D.B - 1 := by
      intro hB1
      have hprev : D.boundary.next (st.idx ⟨t.val + 1, by omega⟩) = st.idx ⟨t.val, by omega⟩ := by
        rw [← hrSt, hB1]
        have hstepB : D.boundary.next (ownerStep D (D.B - 1) (st.idx ⟨t.val, by omega⟩)) =
            ownerStep D D.B (st.idx ⟨t.val, by omega⟩) := by
          have hs := (Function.iterate_succ_apply' D.boundary.next (D.B - 1) (st.idx ⟨t.val, by omega⟩)).symm
          rwa [show (D.B - 1).succ = D.B by omega] at hs
        rw [hstepB]; apply Fin.ext
        rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt (st.idx _).isLt]
      have hout : (D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩),
          D.boundary.owner (st.idx ⟨t.val, by omega⟩)) ∈ outerEdges D.boundary :=
        Finset.mem_image.mpr ⟨st.idx ⟨t.val + 1, by omega⟩, Finset.mem_univ _, by rw [hprev]⟩
      rw [← full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hout
      exact (Finset.mem_filter.mp hout).2
        (Finset.mem_biUnion.mpr ⟨(st.F ⟨t.val + 1, by omega⟩).val, Finset.mem_univ _, st.hFT_edge t⟩)
    have hadjR : VoronoiAdjacent D.center (D.boundary.owner (st.idx ⟨t.val, by omega⟩))
        (D.boundary.owner (ownerStep D (st.r t) (st.idx ⟨t.val, by omega⟩))) := by
      rw [hrSt]; exact st.hFT_adj t
    have hsp := oo_chord_short_span_le D hT (st.idx ⟨t.val, by omega⟩) hr1 hrB hadjR
    have hrShort : st.r t ≤ D.B - 14 := by
      by_contra hgt; push Not at hgt
      have hmin := min_le_iff.mp hsp
      have hrevLe : D.B - st.r t ≤ D.B - 14 := by omega
      let r' := D.B - st.r t
      have hr'St : ownerStep D r' (st.idx ⟨t.val + 1, by omega⟩) = st.idx ⟨t.val, by omega⟩ := by
        rw [← hrSt, ownerStep_add, show st.r t + r' = D.B by omega]
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt (st.idx _).isLt]
      have hadjRev : VoronoiAdjacent D.center (D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩))
          (D.boundary.owner (ownerStep D r' (st.idx ⟨t.val + 1, by omega⟩))) := by
        rw [hr'St]
        exact ⟨(st.hFT_adj t).1.symm, (st.hFT_adj t).2.choose, (st.hFT_adj t).2.choose_spec.2,
          (st.hFT_adj t).2.choose_spec.1⟩
      obtain ⟨S_rev, hPureRev, _, _, _, hDirRev, _⟩ :=
        oo_chord_insideSites_empty D hT (st.idx ⟨t.val + 1, by omega⟩) (by omega) (by omega) hadjRev
      have hmemDir : (D.boundary.owner (st.idx ⟨t.val, by omega⟩),
          D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩)) ∈ directedBoundaryOf D S_rev := by
        rw [hDirRev, hr'St]; simp
      obtain ⟨g, hgS, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmemDir).1
      have hEqG : g = (st.F ⟨t.val + 1, by omega⟩).val :=
        directed_edge_unique D.normalizedCover g (st.F ⟨t.val + 1, by omega⟩).val _ hgE (st.hFT_edge t)
      have hxB : x ∈ BoundarySites D :=
        hPureRev g hgS (by rw [hEqG]; exact (st.F ⟨t.val + 1, by omega⟩).property)
      exact (mem_interiorSites_iff D x).mp st.hxInt
        (by obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D x).mp hxB; exact hj ▸ D.boundary.owner_boundary j)
    obtain ⟨S_cap, hSubCap, _, hArcCap, _, hMidCap, _, _, hCoeffCap⟩ :=
      oo_chord_cap_structure D (st.idx ⟨t.val, by omega⟩) hr2 (by omega) hadjR
    obtain ⟨S_emp, hPureEmp, _, _, _, _, hCoeffEmp⟩ :=
      oo_chord_insideSites_empty D hT (st.idx ⟨t.val, by omega⟩) hr2 (by omega) hadjR
    have hCapEq : S_cap = S_emp := by
      have hEqInd : faceIndicator D S_cap = faceIndicator D S_emp := by
        apply faceIndicator_eq_of_edgeCoefficient_eq
        intro e; rw [hCoeffCap e, hCoeffEmp e]
      ext f; have h := congrFun hEqInd f
      by_cases h1 : f ∈ S_cap <;> by_cases h2 : f ∈ S_emp <;> simp [faceIndicator, h1, h2] at h ⊢
    have hIemp : D.interiorSites.filter (fun v => ∃ f ∈ S_cap, v ∈ f.val) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨hvInt, f, hfS, hvf⟩ := Finset.mem_filter.mp hv
      obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D v).mp (hPureEmp f (hCapEq ▸ hfS) hvf)
      exact (mem_interiorSites_iff D v).mp hvInt (hj ▸ D.boundary.owner_boundary j)
    refine ⟨S_cap, hrShort, ?_, fun f hf => hPureEmp f (hCapEq ▸ hf), hMidCap,
      fun s _ => hArcCap s, fun h => by omega, fun e => ?_⟩
    · intro f hf; have h1 := hSubCap f hf; rw [hIemp, Finset.union_empty] at h1; exact h1
    · rw [ite_eq_right hrEq1, hCoeffCap e]
      have heEq : edgeOfAdjacent hadjR = edgeOfAdjacent (st.hFT_adj t) :=
        Subtype.ext (by simp [edgeOfAdjacent, hrSt])
      rw [heEq]

/-- Private bridge-cap and span-bound data around an attached leaf `x`. -/
private structure AttachedLeafCapData (D : RadialStrictVoronoiCover 30 radius) (x : Fin D.m)
    (st : AttachedLeafStarData D x) where
  C : Fin (st.k - 2) → Finset D.Face
  hC_short : ∀ t, st.r t ≤ D.B - 14
  hC_sub : ∀ t, ∀ f ∈ C t, f.val ⊆ (Finset.univ : Finset (Fin (st.r t + 1))).image
    (fun s => D.boundary.owner (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)))
  hC_pure : ∀ t, ∀ f ∈ C t, f.val ⊆ BoundarySites D
  hC_arc : ∀ t, ∀ s : Fin (st.r t), 2 ≤ st.r t →
    boundaryEdgeFace D (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)) ∈ C t
  hC_emp1 : ∀ t, st.r t = 1 → C t = ∅
  P : ℕ → ℕ
  hP0 : P 0 = 0
  hP_succ : ∀ m (hm : m < st.k - 2), P (m + 1) = P m + st.r ⟨m, hm⟩
  H : ℕ
  hH_def : H = P (st.k - 2)
  hH_ge : st.k - 2 ≤ H
  hH_le3 : H ≤ 3
  hH_step : ownerStep D H (st.idx ⟨0, by have := st.hk4; omega⟩) =
    st.idx ⟨st.k - 2, by have := st.hk4; omega⟩
  S_fwd : Finset D.Face
  hTot_eq_Fwd : incidentFaces D x ∪ Finset.univ.biUnion C = S_fwd
  hDisjXC : ∀ t, Disjoint (incidentFaces D x) (C t)
  hSubFwd : ∀ f ∈ S_fwd, f.val ⊆
    insert st.p ((Finset.univ : Finset (Fin (H + 1))).image
      (fun t => D.boundary.owner (ownerStep D t.val (st.idx ⟨0, by have := st.hk4; omega⟩)))) ∪ {x}
  hMidFwd : ∀ t : Fin (H - 1), ∀ f : D.Face,
    D.boundary.owner (ownerStep D (t.val + 1) (st.idx ⟨0, by have := st.hk4; omega⟩)) ∈ f.val → f ∈ S_fwd
  hDirFwd : directedBoundaryOf D S_fwd =
    ((Finset.univ : Finset (Fin H)).image (fun t =>
      (D.boundary.owner (ownerStep D t.val (st.idx ⟨0, by have := st.hk4; omega⟩)),
       D.boundary.owner (D.boundary.next (ownerStep D t.val (st.idx ⟨0, by have := st.hk4; omega⟩)))))) ∪
    {(D.boundary.owner (ownerStep D H (st.idx ⟨0, by have := st.hk4; omega⟩)), st.p),
     (st.p, D.boundary.owner (st.idx ⟨0, by have := st.hk4; omega⟩))}
  hx_bndFace_iff : ∀ j : Fin D.B,
    x ∈ (boundaryEdgeFace D j).val ↔
    ∃ t : Fin (st.k - 2), st.r t = 1 ∧ j = st.idx ⟨t.val, by omega⟩
  hEarCap_eq : ∀ (t : Fin (st.k - 2)), st.r t = 2 →
    let a := st.idx ⟨t.val, by omega⟩
    let b := ownerStep D 1 a
    let c := ownerStep D 2 a
    isSingleEar D b ∧ C t = {boundaryEdgeFace D b} ∧
    (boundaryEdgeFace D b).val = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} ∧
    0 < orient (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b)) (D.center (D.boundary.owner c))

private theorem attachedLeaf_tot_eq_fwd {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (st : AttachedLeafStarData D x)
    (C : Fin (st.k - 2) → Finset D.Face)
    (hC_short : ∀ t, st.r t ≤ D.B - 14)
    (hC_coeff : ∀ t (e : Edge D.center),
      edgeCoefficient (faceIndicator D (C t)) e =
        if st.r t = 1 then 0
        else if e = edgeOfAdjacent (st.hFT_adj t) ∨
          ∃ s : Fin (st.r t),
            e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (st.idx ⟨t.val, by omega⟩)))
        then 1 else 0)
    (P : ℕ → ℕ) (hP0 : P 0 = 0)
    (hP_succ : ∀ m (hm : m < st.k - 2), P (m + 1) = P m + st.r ⟨m, hm⟩)
    (hP_step : ∀ m (hm : m ≤ st.k - 2),
      ownerStep D (P m) (st.idx ⟨0, by have := st.hk4; omega⟩) =
        st.idx ⟨m, by have := st.hk4; omega⟩)
    (hP_mono : ∀ {m1 m2}, m1 ≤ m2 → P m1 ≤ P m2)
    (hH_lt_B : P (st.k - 2) < D.B)
    (hCoeff_tot : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D (incidentFaces D x ∪ Finset.univ.biUnion C)) e =
      edgeCoefficient (faceIndicator D (incidentFaces D x)) e +
      ∑ t : Fin (st.k - 2), edgeCoefficient (faceIndicator D (C t)) e)
    (S_fwd : Finset D.Face)
    (hadj2 : VoronoiAdjacent D.center st.p
      (D.boundary.owner (ownerStep D (P (st.k - 2)) (st.idx ⟨0, by have := st.hk4; omega⟩))))
    (hCoeffFwd : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S_fwd) e =
        if e = edgeOfAdjacent st.hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
          ∃ u : Fin (P (st.k - 2)),
            e = edgeOfAdjacent (boundary_next_adjacent D
              (ownerStep D u.val (st.idx ⟨0, by have := st.hk4; omega⟩)))
        then 1 else 0) :
    incidentFaces D x ∪ Finset.univ.biUnion C = S_fwd := by
  have hk4 := st.hk4
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  let H := P (st.k - 2)
  have hH_step : ownerStep D H k0 = st.idx ⟨st.k - 2, by omega⟩ := hP_step (st.k - 2) le_rfl
  have he2_eq : edgeOfAdjacent hadj2 = edgeOfAdjacent st.hadj2_last :=
    Subtype.ext (by
      change ({st.p, D.boundary.owner (ownerStep D H k0)} : Finset _) =
        {st.p, D.boundary.owner (st.idx ⟨st.k - 2, by omega⟩)}
      rw [hH_step])
  have hEqInd : faceIndicator D (incidentFaces D x ∪ Finset.univ.biUnion C) = faceIndicator D S_fwd := by
    apply faceIndicator_eq_of_edgeCoefficient_eq
    intro e
    rw [hCoeff_tot e, attachedLeaf_incX_coeff st e, hCoeffFwd e, he2_eq]
    have hne_bnd_p (u : Fin H) :
        edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0)) ≠ edgeOfAdjacent st.hadj1 ∧
        edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0)) ≠ edgeOfAdjacent st.hadj2_last := by
      constructor <;> intro hEq <;>
      · have hm : st.p ∈ (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0))).val := by
          rw [hEq]; simp [edgeOfAdjacent]
        simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h1 <;>
          exact (mem_interiorSites_iff D st.p).mp st.hpInt (h1 ▸ D.boundary.owner_boundary _)
    have hne_chord_p (t : Fin (st.k - 2)) :
        edgeOfAdjacent (st.hFT_adj t) ≠ edgeOfAdjacent st.hadj1 ∧
        edgeOfAdjacent (st.hFT_adj t) ≠ edgeOfAdjacent st.hadj2_last := by
      constructor <;> intro hEq <;>
      · have hm : st.p ∈ (edgeOfAdjacent (st.hFT_adj t)).val := by rw [hEq]; simp [edgeOfAdjacent]
        simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h1 <;>
          exact (mem_interiorSites_iff D st.p).mp st.hpInt (h1 ▸ D.boundary.owner_boundary _)
    have hbnd_loc (u : Fin H) :
        ∃! t : Fin (st.k - 2), P t.val ≤ u.val ∧ u.val < P t.val + st.r t := by
      have hex : ∃ m : ℕ, m < st.k - 2 ∧ u.val < P (m + 1) :=
        ⟨st.k - 3, by omega, by rw [show st.k - 3 + 1 = st.k - 2 by omega]; exact u.isLt⟩
      let m0 := Nat.find hex
      have hm0 := Nat.find_spec hex
      have hm0_lt_P : u.val < P (m0 + 1) := hm0.2
      have hle : P m0 ≤ u.val := by
        by_cases h0 : m0 = 0
        · rw [h0, hP0]; omega
        · by_contra hlt; push Not at hlt
          exact Nat.find_min hex (show m0 - 1 < m0 by omega)
            ⟨by omega, by rwa [show m0 - 1 + 1 = m0 by omega]⟩
      refine ⟨⟨m0, hm0.1⟩, ⟨hle, by rw [← hP_succ m0 hm0.1]; exact hm0_lt_P⟩, ?_⟩
      intro t ⟨ht1, ht2⟩
      by_contra hne
      have hneV : t.val ≠ m0 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hneV with hlt | hgt
      · have := hP_mono (show t.val + 1 ≤ m0 by omega)
        have hp := hP_succ t.val t.isLt; change P (t.val + 1) = P t.val + st.r t at hp; omega
      · have := hP_mono (show m0 + 1 ≤ t.val by omega); omega
    have hne_chord_bnd {t1 t2 : Fin (st.k - 2)} (hr2 : 2 ≤ st.r t1) (s : Fin (st.r t2)) :
        edgeOfAdjacent (st.hFT_adj t1) ≠
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (st.idx ⟨t2.val, by omega⟩))) := by
      intro hEq
      have hval := congrArg Subtype.val hEq
      let a := st.idx ⟨t1.val, by omega⟩
      let b := ownerStep D s.val (st.idx ⟨t2.val, by omega⟩)
      have h1 : D.boundary.owner a ∈ ({D.boundary.owner b, D.boundary.owner (D.boundary.next b)} : Finset _) := by
        change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D b)).val; rw [← hval]; simp [edgeOfAdjacent, a]
      have h2 : D.boundary.owner (ownerStep D (st.r t1) a) ∈
          ({D.boundary.owner b, D.boundary.owner (D.boundary.next b)} : Finset _) := by
        change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D b)).val
        rw [(st.hr_spec t1).2.2, ← hval]; simp [edgeOfAdjacent]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hrt1_le := hC_short t1
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
      · have hEq' : ownerStep D 0 a = ownerStep D (st.r t1) a := D.owner_injective (h1'.trans h2'.symm)
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq'
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hEq') (by omega)
      · have ha : a = b := D.owner_injective h1'
        have hr1 : ownerStep D (st.r t1) a = ownerStep D 1 a := by rw [D.owner_injective h2', ← ha]; rfl
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hr1
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hr1) (by omega)
      · have ha : a = D.boundary.next b := D.owner_injective h1'
        have hrb : ownerStep D (st.r t1 + 1) b = ownerStep D 0 b := by
          have hstep1 : ownerStep D (st.r t1 + 1) b = ownerStep D (st.r t1) (D.boundary.next b) := by
            rw [Nat.add_comm, ← ownerStep_add]; rfl
          rw [hstep1, ← ha]; exact D.owner_injective h2'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hrb
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D b (by omega) (by omega)).mp hrb) (by omega)
      · have hEq' : ownerStep D 0 a = ownerStep D (st.r t1) a := D.owner_injective (h1'.trans h2'.symm)
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hEq'
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hEq') (by omega)
    have hch_inj (t1 t2 : Fin (st.k - 2)) (hEq : edgeOfAdjacent (st.hFT_adj t1) = edgeOfAdjacent (st.hFT_adj t2)) :
        t1 = t2 := by
      have hval := congrArg Subtype.val hEq
      have h1 : D.boundary.owner (st.idx ⟨t1.val, by omega⟩) ∈
          ({D.boundary.owner (st.idx ⟨t2.val, by omega⟩),
            D.boundary.owner (st.idx ⟨t2.val + 1, by omega⟩)} : Finset _) := by
        change _ ∈ (edgeOfAdjacent (st.hFT_adj t2)).val; rw [← hval]; simp [edgeOfAdjacent]
      have h2 : D.boundary.owner (st.idx ⟨t1.val + 1, by omega⟩) ∈
          ({D.boundary.owner (st.idx ⟨t2.val, by omega⟩),
            D.boundary.owner (st.idx ⟨t2.val + 1, by omega⟩)} : Finset _) := by
        change _ ∈ (edgeOfAdjacent (st.hFT_adj t2)).val; rw [← hval]; simp [edgeOfAdjacent]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
      · exact Fin.ext (congrArg (@Fin.val (st.k - 1)) (st.hidx_inj (D.owner_injective h1')))
      · exact Fin.ext (congrArg (@Fin.val (st.k - 1)) (st.hidx_inj (D.owner_injective h1')))
      · have e1 : t1.val = t2.val + 1 := congrArg Fin.val (st.hidx_inj (D.owner_injective h1'))
        have e2 : t1.val + 1 = t2.val := congrArg Fin.val (st.hidx_inj (D.owner_injective h2'))
        omega
      · have e1 : t1.val = t2.val + 1 := congrArg Fin.val (st.hidx_inj (D.owner_injective h1'))
        have e2 : t1.val + 1 = t2.val + 1 := congrArg Fin.val (st.hidx_inj (D.owner_injective h2'))
        omega
    have hbnd_inj (u1 u2 : Fin H)
        (hEq : edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u1.val k0)) =
               edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u2.val k0))) :
        u1 = u2 := by
      have hval := congrArg Subtype.val hEq
      have hn (u : Fin H) : D.boundary.next (ownerStep D u.val k0) = ownerStep D (u.val + 1) k0 :=
        (Function.iterate_succ_apply' D.boundary.next u.val k0).symm
      have h1 : D.boundary.owner (ownerStep D u1.val k0) ∈
          ({D.boundary.owner (ownerStep D u2.val k0),
            D.boundary.owner (ownerStep D (u2.val + 1) k0)} : Finset _) := by
        rw [← hn u2]; change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u2.val k0))).val
        rw [← hval]; simp [edgeOfAdjacent]
      have h2 : D.boundary.owner (ownerStep D (u1.val + 1) k0) ∈
          ({D.boundary.owner (ownerStep D u2.val k0),
            D.boundary.owner (ownerStep D (u2.val + 1) k0)} : Finset _) := by
        rw [← hn u1, ← hn u2]; change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u2.val k0))).val
        rw [← hval]; simp [edgeOfAdjacent]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
      · have e1 := D.owner_injective h1'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at e1
        exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e1)
      · have e1 := D.owner_injective h1'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at e1
        exact Fin.ext ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e1)
      · have e1 := D.owner_injective h1'; have e2 := D.owner_injective h2'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at e1 e2
        have v1 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e1
        have v2 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e2
        omega
      · have e1 := D.owner_injective h1'; have e2 := D.owner_injective h2'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at e1 e2
        have v1 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e1
        have v2 := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp e2
        omega
    by_cases hp12 : e = edgeOfAdjacent st.hadj1 ∨ e = edgeOfAdjacent st.hadj2_last
    · rw [ite_eq_left (by tauto), ite_eq_left (by tauto)]
      have hsum0 : (∑ t : Fin (st.k - 2), edgeCoefficient (faceIndicator D (C t)) e) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hC_coeff t e]
        split_ifs with h1 h2
        · rfl
        · exfalso
          rcases h2 with rfl | ⟨s, rfl⟩
          · rcases hp12 with h | h; exact (hne_chord_p t).1 h; exact (hne_chord_p t).2 h
          · let u : Fin H := ⟨P t.val + s.val, by
              have hp := hP_succ t.val t.isLt; change P (t.val + 1) = P t.val + st.r t at hp
              have := s.isLt; have := hP_mono (show t.val + 1 ≤ st.k - 2 by omega); omega⟩
            have heqB : ownerStep D s.val (st.idx ⟨t.val, by omega⟩) = ownerStep D u.val k0 := by
              rw [← hP_step t.val (by omega), ownerStep_add]
            rcases hp12 with h | h
            · exact (hne_bnd_p u).1 (by rwa [← heqB])
            · exact (hne_bnd_p u).2 (by rwa [← heqB])
        · rfl
      rw [hsum0, add_zero]
    · by_cases hbnd : ∃ u : Fin H, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0))
      · obtain ⟨u, rfl⟩ := hbnd
        obtain ⟨t0, ⟨ht0_lo, ht0_hi⟩, ht0_uniq⟩ := hbnd_loc u
        conv_rhs => rw [ite_eq_left (Or.inr (Or.inr ⟨u, rfl⟩))]
        let s0 : Fin (st.r t0) := ⟨u.val - P t0.val, by omega⟩
        have hs0_eq : ownerStep D s0.val (st.idx ⟨t0.val, by omega⟩) = ownerStep D u.val k0 := by
          rw [← hP_step t0.val (by omega), ownerStep_add, show P t0.val + (u.val - P t0.val) = u.val by omega]
        have hother0 (t : Fin (st.k - 2)) (hne : t ≠ t0) :
            edgeCoefficient (faceIndicator D (C t))
              (edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0))) = 0 := by
          rw [hC_coeff t]
          split_ifs with hr1 h2
          · rfl
          · exfalso
            rcases h2 with hCh | ⟨s, hBs⟩
            · exact hne_chord_bnd (t1 := t) (t2 := t0) (by have := (st.hr_spec t).1; omega) s0
                (hCh.symm.trans (by simp [hs0_eq]))
            · let u' : Fin H := ⟨P t.val + s.val, by
                have hp := hP_succ t.val t.isLt; change P (t.val + 1) = P t.val + st.r t at hp
                have := s.isLt; have := hP_mono (show t.val + 1 ≤ st.k - 2 by omega); omega⟩
              have heqB : ownerStep D s.val (st.idx ⟨t.val, by omega⟩) = ownerStep D u'.val k0 := by
                rw [← hP_step t.val (by omega), ownerStep_add]
              have huEq := hbnd_inj u u' (by rwa [← heqB])
              have htu : P t.val ≤ u.val ∧ u.val < P t.val + st.r t := by
                rw [huEq]; exact ⟨Nat.le_add_right _ _, by dsimp [u']; omega⟩
              exact hne (ht0_uniq t htu)
          · rfl
        rw [Finset.sum_eq_single t0 (fun t _ hne => hother0 t hne) (fun h => (h (Finset.mem_univ _)).elim)]
        by_cases hr0_1 : st.r t0 = 1
        · have hu_eq_P : u.val = P t0.val := by omega
          have heq_ch : edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0)) =
              edgeOfAdjacent (st.hFT_adj t0) := by
            apply Subtype.ext
            have h1 : ownerStep D u.val k0 = st.idx ⟨t0.val, by omega⟩ := by
              rw [hu_eq_P]; exact hP_step t0.val (by omega)
            have h2 : D.boundary.next (ownerStep D u.val k0) = st.idx ⟨t0.val + 1, by omega⟩ := by
              rw [h1]; have hs := (st.hr_spec t0).2.2; rw [hr0_1] at hs; exact hs
            simp only [edgeOfAdjacent]; rw [h2, h1]
          rw [ite_eq_left (Or.inr (Or.inr ⟨t0, heq_ch⟩)), hC_coeff t0, ite_eq_left hr0_1, add_zero]
        · have hnotCh : ¬ ∃ t : Fin (st.k - 2),
              edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0)) = edgeOfAdjacent (st.hFT_adj t) := by
            rintro ⟨t, htEq⟩
            by_cases hrt1 : st.r t = 1
            · let u' : Fin H := ⟨P t.val, by
                have hp := hP_succ t.val t.isLt; change P (t.val + 1) = P t.val + st.r t at hp
                have := (st.hr_spec t).1; have := hP_mono (show t.val + 1 ≤ st.k - 2 by omega); omega⟩
              have heqB : edgeOfAdjacent (st.hFT_adj t) =
                  edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u'.val k0)) := by
                apply Subtype.ext
                have h1 : ownerStep D u'.val k0 = st.idx ⟨t.val, by omega⟩ := hP_step t.val (by omega)
                have h2 : D.boundary.next (ownerStep D u'.val k0) = st.idx ⟨t.val + 1, by omega⟩ := by
                  rw [h1]; have hs := (st.hr_spec t).2.2; rw [hrt1] at hs; exact hs
                simp only [edgeOfAdjacent]; rw [h2, h1]
              have huEq := hbnd_inj u u' (htEq.trans heqB)
              have htu : P t.val ≤ u.val ∧ u.val < P t.val + st.r t := by
                rw [huEq]; exact ⟨le_rfl, by dsimp [u']; omega⟩
              exact hr0_1 (ht0_uniq t htu ▸ hrt1)
            · exact hne_chord_bnd (t1 := t) (t2 := t0) (by have := (st.hr_spec t).1; omega) s0
                (htEq.symm.trans (by simp [hs0_eq]))
          rw [ite_eq_right (by tauto), hC_coeff t0, ite_eq_right hr0_1,
            ite_eq_left (Or.inr ⟨s0, by simp [hs0_eq]⟩), zero_add]
      · conv_rhs => rw [ite_eq_right (by tauto)]
        by_cases hch : ∃ t : Fin (st.k - 2), e = edgeOfAdjacent (st.hFT_adj t)
        · obtain ⟨t0, rfl⟩ := hch
          have hrt0_ge2 : 2 ≤ st.r t0 := by
            by_contra hlt; push Not at hlt
            have hrt0_1 : st.r t0 = 1 := by have := (st.hr_spec t0).1; omega
            let u : Fin H := ⟨P t0.val, by
              have hp := hP_succ t0.val t0.isLt; change P (t0.val + 1) = P t0.val + st.r t0 at hp
              have := (st.hr_spec t0).1; have := hP_mono (show t0.val + 1 ≤ st.k - 2 by omega); omega⟩
            have heqB : edgeOfAdjacent (st.hFT_adj t0) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D u.val k0)) := by
              apply Subtype.ext
              have h1 : ownerStep D u.val k0 = st.idx ⟨t0.val, by omega⟩ := hP_step t0.val (by omega)
              have h2 : D.boundary.next (ownerStep D u.val k0) = st.idx ⟨t0.val + 1, by omega⟩ := by
                rw [h1]; have hs := (st.hr_spec t0).2.2; rw [hrt0_1] at hs; exact hs
              simp only [edgeOfAdjacent]; rw [h2, h1]
            exact hbnd ⟨u, heqB⟩
          rw [ite_eq_left (Or.inr (Or.inr ⟨t0, rfl⟩))]
          rw [Finset.sum_eq_single t0 (fun t _ hne => by
            rw [hC_coeff t]
            split_ifs with h1 h2
            · rfl
            · exfalso
              rcases h2 with hCh | ⟨s, hBs⟩
              · exact hne (hch_inj t0 t hCh).symm
              · exact hne_chord_bnd hrt0_ge2 s hBs
            · rfl) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [hC_coeff t0, ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]
          exact (rfl : (1 : ZMod 2) + 1 = 0)
        · rw [ite_eq_right (by tauto)]
          have hsum0 : (∑ t : Fin (st.k - 2), edgeCoefficient (faceIndicator D (C t)) e) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [hC_coeff t]
            split_ifs with h1 h2
            · rfl
            · exfalso
              rcases h2 with rfl | ⟨s, rfl⟩
              · exact hch ⟨t, rfl⟩
              · let u : Fin H := ⟨P t.val + s.val, by
                  have hp := hP_succ t.val t.isLt; change P (t.val + 1) = P t.val + st.r t at hp
                  have := s.isLt; have := hP_mono (show t.val + 1 ≤ st.k - 2 by omega); omega⟩
                have heqB : ownerStep D s.val (st.idx ⟨t.val, by omega⟩) = ownerStep D u.val k0 := by
                  rw [← hP_step t.val (by omega), ownerStep_add]
                exact hbnd ⟨u, by simp [heqB]⟩
            · rfl
          rw [hsum0, add_zero]
  ext f; have h := congrFun hEqInd f
  by_cases h1 : f ∈ incidentFaces D x ∪ Finset.univ.biUnion C <;> by_cases h2 : f ∈ S_fwd <;>
    simp [faceIndicator, h1, h2] at h ⊢

private theorem bridge_compl_union_univ {D : RadialStrictVoronoiCover 30 radius}
    {k0 kLast : Fin D.B} {H : ℕ} {p : Fin D.m}
    (hH_lt : H < D.B) (hH_step : ownerStep D H k0 = kLast)
    (hpInt : p ∈ D.interiorSites)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner k0) p)
    (hadj2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D H k0)))
    (hadj1' : VoronoiAdjacent D.center (D.boundary.owner kLast) p)
    (hadj2' : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D (D.B - H) kLast)))
    (S_fwd S_bwd : Finset D.Face)
    (hCoeffFwd : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S_fwd) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
          ∃ t : Fin H, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val k0))
        then 1 else 0)
    (hCoeffBwd : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S_bwd) e =
        if e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨
          ∃ t : Fin (D.B - H), e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val kLast))
        then 1 else 0) :
    S_fwd ∪ S_bwd = Finset.univ := by
  have h7 := seven_le_boundary D
  have hH'St : ownerStep D (D.B - H) kLast = k0 := by
    rw [← hH_step, ownerStep_add, show H + (D.B - H) = D.B by omega]
    apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
  have he1 : edgeOfAdjacent hadj1' = edgeOfAdjacent hadj2 := by
    apply Subtype.ext; simp only [edgeOfAdjacent, hH_step, Finset.pair_comm]
  have he2 : edgeOfAdjacent hadj2' = edgeOfAdjacent hadj1 := by
    apply Subtype.ext; simp only [edgeOfAdjacent, hH'St, Finset.pair_comm]
  have hEdgeInj (j1 j2 : Fin D.B)
      (hEq : edgeOfAdjacent (boundary_next_adjacent D j1) =
             edgeOfAdjacent (boundary_next_adjacent D j2)) : j1 = j2 := by
    have hval := congrArg Subtype.val hEq
    have h1 : D.boundary.owner j1 ∈
        ({D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)} : Finset _) := by
      change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D j2)).val; rw [← hval]; simp [edgeOfAdjacent]
    have h2 : D.boundary.owner (D.boundary.next j1) ∈
        ({D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)} : Finset _) := by
      change _ ∈ (edgeOfAdjacent (boundary_next_adjacent D j2)).val; rw [← hval]; simp [edgeOfAdjacent]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1' | h1'
    · exact D.owner_injective h1'
    · rcases h2 with h2' | h2'
      · have e1 : j1 = D.boundary.next j2 := D.owner_injective h1'
        have e2 : D.boundary.next j1 = j2 := D.owner_injective h2'
        have h2step : ownerStep D 2 j2 = ownerStep D 0 j2 := by
          change D.boundary.next (D.boundary.next j2) = j2; rw [← e1, e2]
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h2step
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D j2 (by omega) (by omega)).mp h2step) (by omega)
      · exact D.boundary.next_injective (D.owner_injective h2')
  have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
    full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
  have hEq : (fun f => faceIndicator D S_fwd f + faceIndicator D S_bwd f) =
      faceIndicator D Finset.univ := by
    apply faceIndicator_eq_of_edgeCoefficient_eq
    intro e
    have hadd : edgeCoefficient (fun f => faceIndicator D S_fwd f + faceIndicator D S_bwd f) e =
        edgeCoefficient (faceIndicator D S_fwd) e + edgeCoefficient (faceIndicator D S_bwd) e := by
      simp only [edgeCoefficient, add_mul, Finset.sum_add_distrib]
    rw [hadd, hCoeffFwd e, hCoeffBwd e, he1, he2]
    have hUnivCoeff : edgeCoefficient (faceIndicator D Finset.univ) e =
        if ∃ j : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D j) then 1 else 0 := by
      by_cases h1 : edgeCoefficient (faceIndicator D Finset.univ) e = 1
      · rw [h1]; symm
        refine ite_eq_left ?_
        rcases (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1.mp h1 with hd | hd
        · rw [hfull] at hd; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd
          exact ⟨j, Subtype.ext (by
            rw [e.val_eq, show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm,
              show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; rfl)⟩
        · rw [hfull] at hd; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd
          exact ⟨j, Subtype.ext (by
            rw [e.val_eq, Finset.pair_comm,
              show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm,
              show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; rfl)⟩
      · have h0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := zmod2_eq_zero_of_ne_one h1
        rw [h0]; symm
        refine ite_eq_right ?_
        rintro ⟨j, rfl⟩
        have hout : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈
            directedBoundaryOf D Finset.univ := by
          rw [hfull]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        exact h1 ((edgeCoefficient_faceIndicator_iff D Finset.univ _
          (boundary_next_adjacent D j).1 rfl).1.mpr (Or.inl hout))
    rw [hUnivCoeff]
    by_cases hp12 : e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2
    · have hnotB : ¬ ∃ j : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D j) := by
        rintro ⟨j, rfl⟩
        rcases hp12 with h | h <;>
        · have hm : p ∈ (edgeOfAdjacent (boundary_next_adjacent D j)).val := by
            rw [h]; simp [edgeOfAdjacent]
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h1 <;>
            exact (mem_interiorSites_iff D p).mp hpInt (h1 ▸ D.boundary.owner_boundary _)
      have hl1 : e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
          ∃ t : Fin H, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val k0)) := by tauto
      have hl2 : e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj1 ∨
          ∃ t : Fin (D.B - H), e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val kLast)) := by tauto
      rw [ite_eq_left hl1, ite_eq_left hl2, ite_eq_right hnotB]
      exact (rfl : (1 : ZMod 2) + 1 = 0)
    · by_cases hb : ∃ j : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D j)
      · obtain ⟨j, rfl⟩ := hb
        conv_rhs => rw [ite_eq_left ⟨j, rfl⟩]
        let d := (j.val + D.B - k0.val) % D.B
        have hd_lt : d < D.B := Nat.mod_lt _ D.boundary.count_pos
        have hd_st : ownerStep D d k0 = j := by
          apply Fin.ext; rw [ownerStep_val]
          have h1 := k0.isLt; have h2 := j.isLt
          dsimp [d]; rw [Nat.add_mod_mod,
            show k0.val + (j.val + D.B - k0.val) = j.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        by_cases hdH : d < H
        · have hin1 : edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj1 ∨
              edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj2 ∨
              ∃ t : Fin H, edgeOfAdjacent (boundary_next_adjacent D j) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val k0)) :=
            Or.inr (Or.inr ⟨⟨d, hdH⟩, by rw [hd_st]⟩)
          have hnot2 : ¬ (edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj2 ∨
              edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj1 ∨
              ∃ t : Fin (D.B - H), edgeOfAdjacent (boundary_next_adjacent D j) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val kLast))) := by
            rintro (h | h | ⟨t, htEq⟩)
            · exact hp12 (Or.inr h)
            · exact hp12 (Or.inl h)
            · have hjEq := hEdgeInj j (ownerStep D t.val kLast) htEq
              rw [← hd_st, ← hH_step, ownerStep_add, ownerStep_eq_boundaryShift,
                ownerStep_eq_boundaryShift] at hjEq
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hjEq
              omega
          rw [ite_eq_left hin1, ite_eq_right hnot2, add_zero]
        · have hin2 : edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj2 ∨
              edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj1 ∨
              ∃ t : Fin (D.B - H), edgeOfAdjacent (boundary_next_adjacent D j) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val kLast)) := by
            right; right; refine ⟨⟨d - H, by omega⟩, ?_⟩
            have hst : ownerStep D (d - H) kLast = j := by
              rw [← hH_step, ownerStep_add, show H + (d - H) = d by omega, hd_st]
            rw [hst]
          have hnot1 : ¬ (edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj1 ∨
              edgeOfAdjacent (boundary_next_adjacent D j) = edgeOfAdjacent hadj2 ∨
              ∃ t : Fin H, edgeOfAdjacent (boundary_next_adjacent D j) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val k0))) := by
            rintro (h | h | ⟨t, htEq⟩)
            · exact hp12 (Or.inl h)
            · exact hp12 (Or.inr h)
            · have hjEq := hEdgeInj j (ownerStep D t.val k0) htEq
              rw [← hd_st, ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hjEq
              have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp hjEq
              omega
          rw [ite_eq_right hnot1, ite_eq_left hin2, zero_add]
      · conv_rhs => rw [ite_eq_right hb]
        have hnot1 : ¬ (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
            ∃ t : Fin H, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val k0))) := by
          rintro (h | h | ⟨t, ht⟩); exact hp12 (Or.inl h); exact hp12 (Or.inr h); exact hb ⟨_, ht⟩
        have hnot2 : ¬ (e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj1 ∨
            ∃ t : Fin (D.B - H), e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val kLast))) := by
          rintro (h | h | ⟨t, ht⟩); exact hp12 (Or.inr h); exact hp12 (Or.inl h); exact hb ⟨_, ht⟩
        rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
  ext f; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  have h := congrFun hEq f
  by_cases h1 : f ∈ S_fwd <;> by_cases h2 : f ∈ S_bwd <;> simp [faceIndicator, h1, h2] at h ⊢

private theorem attachedLeaf_cap_exists {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (hT : ResidualTarget D) (st : AttachedLeafStarData D x) :
    Nonempty (AttachedLeafCapData D x st) := by
  have hk4 := st.hk4
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  let kLast := st.idx ⟨st.k - 2, by omega⟩
  have hIntCard : 11 ≤ D.interiorSites.card := by
    have hbi := Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
    rcases hT.2.2.1 with h29 | h30
    · have h := hT.2.2.2.1 h29; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
    · have h := hT.2.2.2.2 h30; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
  let C : Fin (st.k - 2) → Finset D.Face := fun t => (attachedLeaf_chord_cap_one hT st t).choose
  have hC_spec (t : Fin (st.k - 2)) := (attachedLeaf_chord_cap_one hT st t).choose_spec
  let P : ℕ → ℕ := fun m => ∑ t : Fin (st.k - 2), if t.val < m then st.r t else 0
  have hP0 : P 0 = 0 := by simp [P]
  have hP_succ (m : ℕ) (hm : m < st.k - 2) : P (m + 1) = P m + st.r ⟨m, hm⟩ := by
    dsimp only [P]
    have hsplit (t : Fin (st.k - 2)) :
        (if t.val < m + 1 then st.r t else 0) =
        (if t.val < m then st.r t else 0) + (if t.val = m then st.r t else 0) := by
      by_cases h1 : t.val < m
      · have h2 : t.val < m + 1 := by omega
        have h3 : t.val ≠ m := by omega
        simp [h1, h2, h3]
      · by_cases h2 : t.val = m
        · simp [h2]
        · have h3 : ¬ t.val < m + 1 := by omega
          simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨m, hm⟩ (fun t _ hne => by
      have : t.val ≠ m := fun h => hne (Fin.ext h); simp [this])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have hP_step (m : ℕ) (hm : m ≤ st.k - 2) : ownerStep D (P m) k0 = st.idx ⟨m, by omega⟩ := by
    induction m with
    | zero => rw [hP0]; change ownerStep D 0 (st.idx ⟨0, by omega⟩) = st.idx ⟨0, by omega⟩; rfl
    | succ m ih =>
      rw [hP_succ m (by omega), ← ownerStep_add, ih (by omega)]
      exact (st.hr_spec ⟨m, by omega⟩).2.2
  have hP_mono {m1 m2 : ℕ} (h12 : m1 ≤ m2) : P m1 ≤ P m2 :=
    Finset.sum_le_sum fun t _ => by
      by_cases h : t.val < m1
      · have h' : t.val < m2 := by omega
        simp [h, h']
      · simp [h]
  let H : ℕ := P (st.k - 2)
  have hH_ge : st.k - 2 ≤ H := by
    have h1 : (∑ _t : Fin (st.k - 2), 1) ≤ H :=
      Finset.sum_le_sum fun t _ => by simp [t.isLt, (st.hr_spec t).1]
    simpa using h1
  have hH_lt_B : H < D.B := by
    by_contra hge; push Not at hge
    have hex : ∃ m : ℕ, m < st.k - 2 ∧ D.B ≤ P (m + 1) :=
      ⟨st.k - 3, by omega, by rwa [show st.k - 3 + 1 = st.k - 2 by omega]⟩
    let m0 := Nat.find hex
    have hm0_spec := Nat.find_spec hex
    have hm0_lt : m0 < st.k - 2 := hm0_spec.1
    have hPm0_lt : P m0 < D.B := by
      by_cases h0 : m0 = 0
      · rw [h0, hP0]; exact D.boundary.count_pos
      · by_contra hge2; push Not at hge2
        exact Nat.find_min hex (show m0 - 1 < m0 by omega)
          ⟨by omega, by rwa [show m0 - 1 + 1 = m0 by omega]⟩
    have hPm1_ne : P (m0 + 1) ≠ D.B := by
      intro hEqB
      have hst := hP_step (m0 + 1) (by omega)
      rw [hEqB] at hst
      have hB0 : ownerStep D D.B k0 = k0 := by
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
      rw [hB0] at hst
      have hv : 0 = m0 + 1 := congrArg Fin.val (st.hidx_inj hst)
      omega
    have hPm1_gt : D.B < P m0 + st.r ⟨m0, hm0_lt⟩ := by
      have hm0_ge : D.B ≤ P (m0 + 1) := hm0_spec.2
      have := hP_succ m0 hm0_lt; omega
    let j : Fin (st.r ⟨m0, hm0_lt⟩ - 1) := ⟨D.B - P m0 - 1, by omega⟩
    have hj_eq : ownerStep D (j.val + 1) (st.idx ⟨m0, by omega⟩) = k0 := by
      rw [← hP_step m0 (by omega), ownerStep_add,
        show P m0 + (j.val + 1) = D.B by dsimp [j]; omega]
      apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
    have hf0Mem : D.boundary.owner k0 ∈ (st.F ⟨0, by omega⟩).val.val := by
      rw [st.hF_val ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega),
        ← st.hidx_spec ⟨0, by omega⟩]; simp [k0]
    have hf0C : (st.F ⟨0, by omega⟩).val ∈ C ⟨m0, hm0_lt⟩ :=
      (hC_spec ⟨m0, hm0_lt⟩).2.2.2.1 j (st.F ⟨0, by omega⟩).val (by rwa [hj_eq])
    obtain ⟨jB, hjB⟩ := (mem_BoundarySites_iff D x).mp
      ((hC_spec ⟨m0, hm0_lt⟩).2.2.1 (st.F ⟨0, by omega⟩).val hf0C (st.F ⟨0, by omega⟩).property)
    exact (mem_interiorSites_iff D x).mp st.hxInt (hjB ▸ D.boundary.owner_boundary jB)
  have hH_step : ownerStep D H k0 = kLast := hP_step (st.k - 2) le_rfl
  have hadj2 : VoronoiAdjacent D.center st.p (D.boundary.owner (ownerStep D H k0)) := by
    rw [hH_step]; exact st.hadj2_last
  have hDisjXC (t : Fin (st.k - 2)) : Disjoint (incidentFaces D x) (C t) := by
    rw [Finset.disjoint_left]; intro f hfX hfC
    obtain ⟨jB, hjB⟩ := (mem_BoundarySites_iff D x).mp ((hC_spec t).2.2.1 f hfC (Finset.mem_filter.mp hfX).2)
    exact (mem_interiorSites_iff D x).mp st.hxInt (hjB ▸ D.boundary.owner_boundary jB)
  have hDisjCC_lt (t1 t2 : Fin (st.k - 2)) (hlt : t1.val < t2.val) : Disjoint (C t1) (C t2) := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    have hsub1 := (hC_spec t1).2.1 f hf1
    have hsub2 := (hC_spec t2).2.1 f hf2
    have hsubSing : f.val ⊆ {D.boundary.owner (ownerStep D (P t2.val) k0)} := by
      intro v hv
      obtain ⟨s1, _, hs1⟩ := Finset.mem_image.mp (hsub1 hv)
      obtain ⟨s2, _, hs2⟩ := Finset.mem_image.mp (hsub2 hv)
      have h1' : ownerStep D (P t1.val + s1.val) k0 = ownerStep D (P t2.val + s2.val) k0 := by
        rw [← ownerStep_add, ← ownerStep_add, hP_step t1.val (by omega), hP_step t2.val (by omega)]
        exact D.owner_injective (hs1.trans hs2.symm)
      have hle1 : P t1.val + s1.val ≤ P (t1.val + 1) := by
        have hp1 := hP_succ t1.val t1.isLt; change P (t1.val + 1) = P t1.val + st.r t1 at hp1
        have := s1.isLt; omega
      have hle12 : P (t1.val + 1) ≤ P t2.val := hP_mono (by omega)
      have hle2 : P t2.val + s2.val ≤ H := by
        have hp2 := hP_succ t2.val t2.isLt; change P (t2.val + 1) = P t2.val + st.r t2 at hp2
        have := s2.isLt; have := hP_mono (show t2.val + 1 ≤ st.k - 2 by omega); omega
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1'
      have heq := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1'
      have hs2_0 : s2.val = 0 := by omega
      rw [← hs2, ← hP_step t2.val (by omega), hs2_0]
      simp [ownerStep]
    have hc3 := f.card
    have hle1 : f.val.card ≤ 1 := (Finset.card_le_card hsubSing).trans (by rw [Finset.card_singleton])
    omega
  have hDisjCC : (↑(Finset.univ : Finset (Fin (st.k - 2))) : Set (Fin (st.k - 2))).PairwiseDisjoint C := by
    intro t1 _ t2 _ hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact hDisjCC_lt t1 t2 h
    · exact (hDisjCC_lt t2 t1 h).symm
  let S_tot : Finset D.Face := incidentFaces D x ∪ Finset.univ.biUnion C
  have hInd_tot : faceIndicator D S_tot = fun f =>
      faceIndicator D (incidentFaces D x) f + ∑ t : Fin (st.k - 2), faceIndicator D (C t) f := by
    funext f
    by_cases hfx : f ∈ incidentFaces D x
    · have hnotC : ∀ t : Fin (st.k - 2), f ∉ C t := fun t ht =>
        Finset.disjoint_left.mp (hDisjXC t) hfx ht
      have hsum0 : (∑ t : Fin (st.k - 2), faceIndicator D (C t) f) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [faceIndicator, hnotC t]
      rw [hsum0, add_zero]; simp [S_tot, faceIndicator, hfx]
    · by_cases hfU : f ∈ Finset.univ.biUnion C
      · obtain ⟨t0, _, hft0⟩ := Finset.mem_biUnion.mp hfU
        have hnotOther : ∀ t : Fin (st.k - 2), t ≠ t0 → f ∉ C t := fun t hne ht =>
          Finset.disjoint_left.mp
            (hDisjCC (Finset.mem_coe.mpr (Finset.mem_univ t0))
              (Finset.mem_coe.mpr (Finset.mem_univ t)) hne.symm) hft0 ht
        have hsum1 : (∑ t : Fin (st.k - 2), faceIndicator D (C t) f) = 1 := by
          rw [Finset.sum_eq_single t0 (fun t _ hne => by simp [faceIndicator, hnotOther t hne])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp [faceIndicator, hft0]
        rw [hsum1]; simp [S_tot, faceIndicator, hfx, hfU]
      · have hnotC : ∀ t : Fin (st.k - 2), f ∉ C t := fun t ht =>
          hfU (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ht⟩)
        have hsum0 : (∑ t : Fin (st.k - 2), faceIndicator D (C t) f) = 0 :=
          Finset.sum_eq_zero fun t _ => by simp [faceIndicator, hnotC t]
        rw [hsum0, add_zero]; simp [S_tot, faceIndicator, hfx, hfU]
  have hCoeff_tot (e : Edge D.center) :
      edgeCoefficient (faceIndicator D S_tot) e =
      edgeCoefficient (faceIndicator D (incidentFaces D x)) e +
      ∑ t : Fin (st.k - 2), edgeCoefficient (faceIndicator D (C t)) e := by
    simp only [edgeCoefficient, hInd_tot, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S_fwd, hSubFwd, _, _, _, hMidFwd, hDirFwd, _, hCoeffFwd⟩ :=
    bridge_cap_structure D k0 (h := H) (by omega) (by omega) st.hpInt st.hadj1 hadj2
  have hTot_eq_Fwd : S_tot = S_fwd :=
    attachedLeaf_tot_eq_fwd st C (fun t => (hC_spec t).1) (fun t => (hC_spec t).2.2.2.2.2.2)
      P hP0 hP_succ hP_step hP_mono hH_lt_B hCoeff_tot S_fwd hadj2 hCoeffFwd
  have hxInFwd : x ∈ (D.interiorSites.erase st.p).filter (fun v => ∃ f ∈ S_fwd, v ∈ f.val) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨st.hpNeX.symm, st.hxInt⟩,
      (st.F ⟨0, by omega⟩).val, ?_, (st.F ⟨0, by omega⟩).property⟩
    rw [← hTot_eq_Fwd]
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨0, by omega⟩).property⟩)
  have hIFwd_eq : (D.interiorSites.erase st.p).filter (fun v => ∃ f ∈ S_fwd, v ∈ f.val) = {x} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hvp, hvInt⟩, f, hfFwd, hvf⟩
      rw [← hTot_eq_Fwd] at hfFwd
      rcases Finset.mem_union.mp hfFwd with hfX | hfU
      · rw [st.hIncX_eq] at hfX
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfX
        rw [st.hF_val i] at hvf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | h1 | h1
        · rfl
        · have hm : v ∈ neighbors D.center x ∩ D.interiorSites :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h1 ▸ (st.nbr i).property), hvInt⟩
          rw [st.hIntEq] at hm; exact (hvp (Finset.mem_singleton.mp hm)).elim
        · have hm : v ∈ neighbors D.center x ∩ D.interiorSites :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h1 ▸ (st.nbr (finRotate st.k i)).property), hvInt⟩
          rw [st.hIntEq] at hm; exact (hvp (Finset.mem_singleton.mp hm)).elim
      · obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hfU
        obtain ⟨jB, hjB⟩ := (mem_BoundarySites_iff D v).mp ((hC_spec t).2.2.1 f hft hvf)
        exact ((mem_interiorSites_iff D v).mp hvInt (hjB ▸ D.boundary.owner_boundary jB)).elim
    · rintro rfl
      have hm := Finset.mem_filter.mp hxInFwd
      exact ⟨Finset.mem_erase.mp hm.1, hm.2⟩
  have hH_le12 : H + 12 ≤ D.B := by
    have hsp := min_le_iff.mp (bridge_short_span_le D hT k0 hH_lt_B st.hadj1 hadj2)
    by_contra hgt; push Not at hgt
    have hrevLe : (D.B - H) + 12 ≤ D.B := by omega
    let H' := D.B - H
    have hH'St : ownerStep D H' kLast = k0 := by
      rw [← hH_step, ownerStep_add, show H + H' = D.B by omega]
      apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
    have hadj1' : VoronoiAdjacent D.center (D.boundary.owner kLast) st.p :=
      ⟨st.hadj2_last.1.symm, st.hadj2_last.2.choose, st.hadj2_last.2.choose_spec.2,
        st.hadj2_last.2.choose_spec.1⟩
    have hadj2' : VoronoiAdjacent D.center st.p (D.boundary.owner (ownerStep D H' kLast)) := by
      rw [hH'St]
      exact ⟨st.hadj1.1.symm, st.hadj1.2.choose, st.hadj1.2.choose_spec.2, st.hadj1.2.choose_spec.1⟩
    obtain ⟨S_bwd, _, _, _, _, _, _, _, hIBwd_le1, _, _, hCoeffBwd⟩ :=
      bridge_insideSites_card_le_one D hT kLast (by omega) hrevLe st.hpInt hadj1' hadj2'
    have hUnionUniv : S_fwd ∪ S_bwd = Finset.univ :=
      bridge_compl_union_univ hH_lt_B hH_step st.hpInt st.hadj1 hadj2 hadj1' hadj2'
        S_fwd S_bwd hCoeffFwd hCoeffBwd
    have hsubInt : D.interiorSites.erase st.p ⊆
        (D.interiorSites.erase st.p).filter (fun v => ∃ f ∈ S_fwd, v ∈ f.val) ∪
        (D.interiorSites.erase st.p).filter (fun v => ∃ f ∈ S_bwd, v ∈ f.val) := by
      intro v hv
      have hvInt := (Finset.mem_erase.mp hv).2
      have hdeg := interior_degree_ge_four D hvInt
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center v).card by omega)
      obtain ⟨f, hfv, hfw⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
        D.normalizedCover D.rho_half (edgeOfAdjacent (mem_neighbors.mp hw))
      have hvf : v ∈ f.val := ((touch_iff f _).mpr ⟨hfv, hfw⟩) (by simp [edgeOfAdjacent])
      rcases Finset.mem_union.mp (hUnionUniv ▸ Finset.mem_univ f) with hf1 | hf2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, f, hf1, hvf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, f, hf2, hvf⟩)
    have hcardLe := (Finset.card_le_card hsubInt).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem st.hpInt, hIFwd_eq, Finset.card_singleton] at hcardLe
    omega
  obtain ⟨S_fwd2, _, _, _, _, _, _, _, _, _, hge4_emp, hCoeffFwd2⟩ :=
    bridge_insideSites_card_le_one D hT k0 (by omega) hH_le12 st.hpInt st.hadj1 hadj2
  have hS2_eq : S_fwd2 = S_fwd := by
    have hEqInd : faceIndicator D S_fwd2 = faceIndicator D S_fwd := by
      apply faceIndicator_eq_of_edgeCoefficient_eq
      intro e; rw [hCoeffFwd2 e, hCoeffFwd e]
    ext f; have h := congrFun hEqInd f
    by_cases h1 : f ∈ S_fwd2 <;> by_cases h2 : f ∈ S_fwd <;> simp [faceIndicator, h1, h2] at h ⊢
  have hH_le3 : H ≤ 3 := by
    by_contra h4; push Not at h4
    have hemp := hge4_emp (Or.inl h4)
    rw [hS2_eq, hIFwd_eq] at hemp
    exact Finset.singleton_ne_empty x hemp
  have hx_bndFace_iff (j : Fin D.B) :
      x ∈ (boundaryEdgeFace D j).val ↔
      ∃ t : Fin (st.k - 2), st.r t = 1 ∧ j = st.idx ⟨t.val, by omega⟩ := by
    constructor
    · intro hxMem
      have hInc : boundaryEdgeFace D j ∈ incidentFaces D x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxMem⟩
      rw [st.hIncX_eq] at hInc
      obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hInc
      have h2Bnd (v : Fin D.m) (hv : v ∈ (st.F i).val.val) : v = x ∨ v ∈ BoundarySites D := by
        rw [hiEq, boundaryEdgeFace_val D j] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | hEq
        · right; exact (mem_BoundarySites_iff D _).mpr ⟨j, rfl⟩
        · right; exact (mem_BoundarySites_iff D _).mpr ⟨D.boundary.next j, rfl⟩
        · left
          have hxM : x ∈ (boundaryEdgeFace D j).val := hxMem
          rw [boundaryEdgeFace_val D j] at hxM
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
          rcases hxM with h | h | h
          · exact ((mem_interiorSites_iff D x).mp st.hxInt (h ▸ D.boundary.owner_boundary _)).elim
          · exact ((mem_interiorSites_iff D x).mp st.hxInt (h ▸ D.boundary.owner_boundary _)).elim
          · exact hEq.trans h.symm
      have hi_ne0 : i.val ≠ 0 := fun h0 => by
        have hpIn : st.p ∈ (st.F i).val.val := by
          rw [show i = ⟨0, by omega⟩ from Fin.ext h0, st.hF_val ⟨0, by omega⟩, st.hnbr0_eq_p]; simp
        rcases h2Bnd st.p hpIn with hpx | hpB
        · exact st.hpNeX hpx
        · obtain ⟨jB, hjB⟩ := (mem_BoundarySites_iff D st.p).mp hpB
          exact (mem_interiorSites_iff D st.p).mp st.hpInt (hjB ▸ D.boundary.owner_boundary jB)
      have hi_neL : i.val ≠ st.k - 1 := fun hL => by
        have hpIn : st.p ∈ (st.F i).val.val := by
          rw [show i = ⟨st.k - 1, by omega⟩ from Fin.ext hL, st.hF_val ⟨st.k - 1, by omega⟩,
            attachedLeaf_star_rot_last st, st.hnbr0_eq_p]; simp
        rcases h2Bnd st.p hpIn with hpx | hpB
        · exact st.hpNeX hpx
        · obtain ⟨jB, hjB⟩ := (mem_BoundarySites_iff D st.p).mp hpB
          exact (mem_interiorSites_iff D st.p).mp st.hpInt (hjB ▸ D.boundary.owner_boundary jB)
      let t : Fin (st.k - 2) := ⟨i.val - 1, by omega⟩
      have hi_eq : i = ⟨t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      have hFi_eq : (st.F i).val = (st.F ⟨t.val + 1, by omega⟩).val :=
        congrArg (fun z => (st.F z).val) hi_eq
      have hfv : (boundaryEdgeFace D j).val =
          {x, D.boundary.owner (st.idx ⟨t.val, by omega⟩),
           D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩)} := by
        rw [← hiEq, hFi_eq, st.hF_val ⟨t.val + 1, by omega⟩,
          attachedLeaf_star_rot_succ st (t.val + 1) (by omega),
          ← st.hidx_spec ⟨t.val, by omega⟩, ← st.hidx_spec ⟨t.val + 1, by omega⟩]
      have h1 : D.boundary.owner j ∈ ({D.boundary.owner (st.idx ⟨t.val, by omega⟩),
          D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩)} : Finset _) := by
        have hm := boundaryEdgeFace_mem_left D j
        rw [hfv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        exact hm.resolve_left (fun h => (mem_interiorSites_iff D x).mp st.hxInt (h ▸ D.boundary.owner_boundary j))
      have h2 : D.boundary.owner (D.boundary.next j) ∈ ({D.boundary.owner (st.idx ⟨t.val, by omega⟩),
          D.boundary.owner (st.idx ⟨t.val + 1, by omega⟩)} : Finset _) := by
        have hm := boundaryEdgeFace_mem_right D j
        rw [hfv] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        exact hm.resolve_left (fun h => (mem_interiorSites_iff D x).mp st.hxInt (h ▸ D.boundary.owner_boundary _))
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hrt_le := (hC_spec t).1
      rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
      · exact ((boundary_next_adjacent D j).1 (h1'.trans h2'.symm)).elim
      · have hjEq : j = st.idx ⟨t.val, by omega⟩ := D.owner_injective h1'
        have hstep1 : ownerStep D 1 (st.idx ⟨t.val, by omega⟩) =
            ownerStep D (st.r t) (st.idx ⟨t.val, by omega⟩) := by
          rw [(st.hr_spec t).2.2, ← hjEq]; exact D.owner_injective h2'
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hstep1
        have hr1 : st.r t = 1 := ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp hstep1).symm
        exact ⟨t, hr1, hjEq⟩
      · have hjEq : j = st.idx ⟨t.val + 1, by omega⟩ := D.owner_injective h1'
        have hnext : D.boundary.next (st.idx ⟨t.val + 1, by omega⟩) = st.idx ⟨t.val, by omega⟩ :=
          hjEq ▸ D.owner_injective h2'
        have hsum : ownerStep D (st.r t + 1) (st.idx ⟨t.val, by omega⟩) =
            ownerStep D 0 (st.idx ⟨t.val, by omega⟩) := by
          rw [← ownerStep_add, (st.hr_spec t).2.2]; exact hnext
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at hsum
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D _ (by omega) (by omega)).mp hsum) (by omega)
      · exact ((boundary_next_adjacent D j).1 (h1'.trans h2'.symm)).elim
    · rintro ⟨t, hrt1, rfl⟩
      have hfv := st.hF_val ⟨t.val + 1, by omega⟩
      rw [attachedLeaf_star_rot_succ st (t.val + 1) (by omega),
        ← st.hidx_spec ⟨t.val, by omega⟩, ← st.hidx_spec ⟨t.val + 1, by omega⟩] at hfv
      have hnextEq : D.boundary.next (st.idx ⟨t.val, by omega⟩) = st.idx ⟨t.val + 1, by omega⟩ := by
        have hs := (st.hr_spec t).2.2; rw [hrt1] at hs; exact hs
      have hfEq : (st.F ⟨t.val + 1, by omega⟩).val = boundaryEdgeFace D (st.idx ⟨t.val, by omega⟩) :=
        boundaryEdgeFace_unique D (st.idx ⟨t.val, by omega⟩)
          (by rw [hfv]; simp) (by rw [hfv, hnextEq]; simp)
      rw [← hfEq]; exact (st.F ⟨t.val + 1, by omega⟩).property
  have hEarCap_eq (t : Fin (st.k - 2)) (hrt2 : st.r t = 2) :
      let a := st.idx ⟨t.val, by omega⟩
      let b := ownerStep D 1 a
      let c := ownerStep D 2 a
      isSingleEar D b ∧ C t = {boundaryEdgeFace D b} ∧
      (boundaryEdgeFace D b).val = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} ∧
      0 < orient (D.center (D.boundary.owner a)) (D.center (D.boundary.owner b)) (D.center (D.boundary.owner c)) := by
    intro a b c
    have hc_eq : c = st.idx ⟨t.val + 1, by omega⟩ := by
      have hs := (st.hr_spec t).2.2; rw [hrt2] at hs; exact hs
    have hmem0 : boundaryEdgeFace D a ∈ C t := (hC_spec t).2.2.2.2.1 ⟨0, by omega⟩ (by omega)
    have hmem1 : boundaryEdgeFace D b ∈ C t := (hC_spec t).2.2.2.2.1 ⟨1, by omega⟩ (by omega)
    have hval3 (f : D.Face) (hf : f ∈ C t) :
        f.val = {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} := by
      have hsub := (hC_spec t).2.1 f hf
      have himg : (Finset.univ : Finset (Fin (st.r t + 1))).image
          (fun s => D.boundary.owner (ownerStep D s.val a)) =
          {D.boundary.owner a, D.boundary.owner b, D.boundary.owner c} := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨s, rfl⟩
          have hs := s.isLt
          rcases (show s.val = 0 ∨ s.val = 1 ∨ s.val = 2 by omega) with h | h | h
          · left; rw [h]; rfl
          · right; left; rw [h]
          · right; right; rw [h]
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨0, by omega⟩, rfl⟩
          · exact ⟨⟨1, by omega⟩, rfl⟩
          · exact ⟨⟨2, by omega⟩, rfl⟩
      rw [himg] at hsub
      exact Finset.eq_of_subset_of_card_le hsub (by rw [f.card]; exact Finset.card_le_three)
    have hraw : isRawOOOEars D b := by
      change boundaryEdgeFace D (boundaryPrev D b) = boundaryEdgeFace D b
      have hpa : boundaryPrev D b = a := by rw [boundaryPrev_eq_ownerPrev]; exact ownerPrev_ownerNext D a
      rw [hpa]; exact Subtype.ext ((hval3 _ hmem0).trans (hval3 _ hmem1).symm)
    have hCt_eq : C t = {boundaryEdgeFace D b} := by
      ext f; simp only [Finset.mem_singleton]
      exact ⟨fun hf => Subtype.ext ((hval3 f hf).trans (hval3 _ hmem1).symm), fun h => h ▸ hmem1⟩
    have hfInt : (st.F ⟨t.val + 1, by omega⟩).val.val = {x, D.boundary.owner a, D.boundary.owner c} := by
      rw [st.hF_val ⟨t.val + 1, by omega⟩, attachedLeaf_star_rot_succ st (t.val + 1) (by omega),
        ← st.hidx_spec ⟨t.val, by omega⟩, ← st.hidx_spec ⟨t.val + 1, by omega⟩, ← hc_eq]
    have hSE := singleEar_of_interior_chord_face D st.hxInt hraw (st.F ⟨t.val + 1, by omega⟩).val hfInt
    have hdirEar := (ear_face_structure D hraw).1
    have hpa : ownerPrev D b = a := ownerPrev_ownerNext D a
    rw [hpa] at hdirEar
    have horEar := (face_dir_from_edge_and_val_loc D (boundaryEdgeFace D b)
      (hval3 _ hmem1) (by rw [hdirEar]; simp [b])).2
    exact ⟨hSE, hCt_eq, hval3 _ hmem1, horEar⟩
  exact ⟨⟨C, fun t => (hC_spec t).1, fun t => (hC_spec t).2.1, fun t => (hC_spec t).2.2.1,
    fun t => (hC_spec t).2.2.2.2.1, fun t => (hC_spec t).2.2.2.2.2.1,
    P, hP0, hP_succ, H, rfl, hH_ge, hH_le3, hH_step, S_fwd, hTot_eq_Fwd, hDisjXC,
    fun f hf => by rw [← hIFwd_eq]; exact hSubFwd f hf, hMidFwd, hDirFwd, hx_bndFace_iff, hEarCap_eq⟩⟩

private theorem attachedLeaf_cap_dir3 {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    {st : AttachedLeafStarData D x} (cp : AttachedLeafCapData D x st) (hH3 : cp.H = 3) :
    let k0 := st.idx ⟨0, by have := st.hk4; omega⟩
    directedBoundaryOf D cp.S_fwd =
      {(D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0)),
       (D.boundary.owner (ownerStep D 1 k0), D.boundary.owner (ownerStep D 2 k0)),
       (D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)),
       (D.boundary.owner (ownerStep D 3 k0), st.p),
       (st.p, D.boundary.owner k0)} := by
  intro k0
  rw [cp.hDirFwd]
  ext e; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · have ht := t.isLt
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; left; rw [h]; rfl
    · right; right; right; left; rw [hH3]
    · right; right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · left; exact ⟨⟨0, by omega⟩, rfl⟩
    · left; exact ⟨⟨1, by omega⟩, rfl⟩
    · left; exact ⟨⟨2, by omega⟩, rfl⟩
    · right; left; rw [hH3]
    · right; right; rfl

private theorem attachedLeaf_cap_sub3 {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    {st : AttachedLeafStarData D x} (cp : AttachedLeafCapData D x st) (hH3 : cp.H = 3) :
    let k0 := st.idx ⟨0, by have := st.hk4; omega⟩
    ∀ f ∈ cp.S_fwd, f.val ⊆
      {st.p, x, D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0),
       D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)} := by
  intro k0 f hf v hv
  have hm := cp.hSubFwd f hf hv
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at hm ⊢
  rcases hm with (rfl | ⟨t, rfl⟩) | rfl
  · left; rfl
  · have ht := t.isLt
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 by omega) with h | h | h | h
    · right; right; left; rw [h]; rfl
    · right; right; right; left; rw [h]
    · right; right; right; right; left; rw [h]
    · right; right; right; right; right; rw [h]
  · right; left; rfl

private theorem orient_cyclic_loc {p q r : Point} : orient q r p = orient p q r := by
  dsimp [orient, cross, vsub]; ring

private theorem faceVertexAngle_eq_zero_of_ne3 {D : RadialStrictVoronoiCover 30 radius}
    {f : D.Face} {v a b c : Fin D.m} (hf : f.val = {a, b, c})
    (ha : v ≠ a) (hb : v ≠ b) (hc : v ≠ c) : faceVertexAngle f v = 0 := by
  have hnm : v ∉ f.val := by
    rw [hf]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb, hc⟩
  simp only [faceVertexAngle, hnm, ↓reduceDIte]

private theorem triple_perm_231 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem triple_perm_312 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem faceVertexAngle_eq_scaled_triple {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) (f : D.Face) {v u w : Fin D.m}
    (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) (hval : f.val = {v, u, w}) :
    faceVertexAngle f v = angle (vsub (scaledCenter D u) (scaledCenter D v))
      (vsub (scaledCenter D w) (scaledCenter D v)) := by
  have hm : v ∈ f.val := by rw [hval]; simp
  simp only [faceVertexAngle, hm, ↓reduceDIte]
  rw [faceAngle_eq_of_vertices ⟨f, hm⟩ hvu.symm hvw.symm huw hval]
  exact scaled_angle_eq_loc D hU v u w

/-- Branch 1 builder (`k = 4, H = 2`): `PhysicalLeaf4 D`. -/
private noncomputable def attachedLeaf_build_leaf4 {D : RadialStrictVoronoiCover 30 radius} {x : Fin D.m}
    (st : AttachedLeafStarData D x) (cp : AttachedLeafCapData D x st)
    (hk4eq : st.k = 4) (hH2 : cp.H = 2) : AttachedLeafKind D x := by
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  have hH_sum : cp.H = st.r ⟨0, by omega⟩ + st.r ⟨1, by omega⟩ := by
    have h1 := cp.hP_succ 1 (by omega); have h2 := cp.hP_succ 0 (by omega)
    rw [cp.hP0, zero_add] at h2
    have h0 : cp.H = cp.P 2 := cp.hH_def.trans (congrArg cp.P (by omega))
    rw [h0, h1, h2, zero_add]
  have hr0 : st.r ⟨0, by omega⟩ = 1 := by
    have := (st.hr_spec ⟨0, by omega⟩).1; have := (st.hr_spec ⟨1, by omega⟩).1; omega
  have hr1 : st.r ⟨1, by omega⟩ = 1 := by
    have := (st.hr_spec ⟨0, by omega⟩).1; have := (st.hr_spec ⟨1, by omega⟩).1; omega
  have hk1 : st.idx ⟨1, by omega⟩ = D.boundary.next k0 := by
    have := (st.hr_spec ⟨0, by omega⟩).2.2; rw [hr0] at this; exact this.symm
  have hk2 : st.idx ⟨2, by omega⟩ = ownerStep D 2 k0 := by
    have := (st.hr_spec ⟨1, by omega⟩).2.2; rw [hr1, hk1] at this; exact this.symm
  have hF_list : incidentFaces D x =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨1, by omega⟩).val,
       (st.F ⟨2, by omega⟩).val, (st.F ⟨3, by omega⟩).val} := by
    rw [st.hIncX_eq]; ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
      · left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; right; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  have hf1_val : (st.F ⟨0, by omega⟩).val.val = {st.p, D.boundary.owner k0, x} := by
    rw [st.hF_val ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]
    ext z; simp [k0]; tauto
  have hf2_val : (st.F ⟨1, by omega⟩).val.val =
      {x, D.boundary.owner k0, D.boundary.owner (D.boundary.next k0)} := by
    rw [st.hF_val ⟨1, by omega⟩, attachedLeaf_star_rot_succ st 1 (by omega),
      ← st.hidx_spec ⟨0, by omega⟩, ← st.hidx_spec ⟨1, by omega⟩, hk1]
  have hf3_val : (st.F ⟨2, by omega⟩).val.val =
      {x, D.boundary.owner (D.boundary.next k0), D.boundary.owner (ownerStep D 2 k0)} := by
    rw [st.hF_val ⟨2, by omega⟩, attachedLeaf_star_rot_succ st 2 (by omega),
      ← st.hidx_spec ⟨1, by omega⟩, ← st.hidx_spec ⟨2, by omega⟩, hk1, hk2]
  have h3L : (⟨3, by omega⟩ : Fin st.k) = ⟨st.k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hnbr3 : (st.nbr ⟨st.k - 1, by omega⟩).val = D.boundary.owner (st.idx ⟨2, by omega⟩) := by
    rw [show (⟨st.k - 1, by omega⟩ : Fin st.k) = ⟨2 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
    exact (st.hidx_spec ⟨2, by omega⟩).symm
  have hf4_val : (st.F ⟨3, by omega⟩).val.val = {x, D.boundary.owner (ownerStep D 2 k0), st.p} := by
    rw [st.hF_val ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk2]
  have hf1_dir : (st.p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle (st.F ⟨0, by omega⟩).val) := by
    rw [st.hF_edges ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; simp [k0]
  have hf2_dir : (D.boundary.owner k0, D.boundary.owner (D.boundary.next k0)) ∈
      directedEdges (positiveTriangle (st.F ⟨1, by omega⟩).val) := by
    rw [st.hF_edges ⟨1, by omega⟩, attachedLeaf_star_rot_succ st 1 (by omega),
      ← st.hidx_spec ⟨0, by omega⟩, ← st.hidx_spec ⟨1, by omega⟩, hk1]; simp [k0]
  have hf3_dir : (D.boundary.owner (D.boundary.next k0), D.boundary.owner (ownerStep D 2 k0)) ∈
      directedEdges (positiveTriangle (st.F ⟨2, by omega⟩).val) := by
    rw [st.hF_edges ⟨2, by omega⟩, attachedLeaf_star_rot_succ st 2 (by omega),
      ← st.hidx_spec ⟨1, by omega⟩, ← st.hidx_spec ⟨2, by omega⟩, hk1, hk2]; simp
  have hf4_dir : (D.boundary.owner (ownerStep D 2 k0), st.p) ∈
      directedEdges (positiveTriangle (st.F ⟨3, by omega⟩).val) := by
    rw [st.hF_edges ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk2]; simp
  have hIncB : incidentFaces D (D.boundary.owner (D.boundary.next k0)) =
      {(st.F ⟨1, by omega⟩).val, (st.F ⟨2, by omega⟩).val} := by
    have hU0 : Finset.univ.biUnion cp.C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hf
      have ht := t.isLt
      rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
      · rw [cp.hC_emp1 t (by rwa [show t = ⟨0, by omega⟩ from Fin.ext h])] at hft; exact Finset.notMem_empty f hft
      · rw [cp.hC_emp1 t (by rwa [show t = ⟨1, by omega⟩ from Fin.ext h])] at hft; exact Finset.notMem_empty f hft
    have hS_eq : cp.S_fwd = incidentFaces D x := by rw [← cp.hTot_eq_Fwd, hU0, Finset.union_empty]
    have hsubB : incidentFaces D (D.boundary.owner (D.boundary.next k0)) ⊆ incidentFaces D x := fun f hf => by
      rw [← hS_eq]; exact cp.hMidFwd ⟨0, by omega⟩ f (Finset.mem_filter.mp hf).2
    have hne01 : D.boundary.owner (D.boundary.next k0) ≠ D.boundary.owner k0 :=
      D.owner_injective.ne (fun h => by
        have h1 : ownerStep D 1 k0 = ownerStep D 0 k0 := h
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1) (by omega))
    have hne12 : D.boundary.owner (D.boundary.next k0) ≠ D.boundary.owner (ownerStep D 2 k0) :=
      D.owner_injective.ne (fun h => by
        have h1 : ownerStep D 1 k0 = ownerStep D 2 k0 := h
        rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
        exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1) (by omega))
    have hneB_p : D.boundary.owner (D.boundary.next k0) ≠ st.p :=
      fun h => (mem_interiorSites_iff D st.p).mp st.hpInt (h ▸ D.boundary.owner_boundary _)
    have hneB_x : D.boundary.owner (D.boundary.next k0) ≠ x :=
      fun h => (mem_interiorSites_iff D x).mp st.hxInt (h ▸ D.boundary.owner_boundary _)
    ext f; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hf
      have hfx := hsubB hf; rw [hF_list] at hfx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfx
      have hm := (Finset.mem_filter.mp hf).2
      rcases hfx with rfl | rfl | rfl | rfl
      · rw [hf1_val] at hm; simp [hneB_p, hne01, hneB_x] at hm
      · left; rfl
      · right; rfl
      · rw [hf4_val] at hm; simp [hneB_x, hne12, hneB_p] at hm
    · rintro (rfl | rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf2_val]; simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf3_val]; simp⟩
  have hfan2 : fanDegree D x = 2 := by
    have hne01 : k0 ≠ D.boundary.next k0 := fun h => by
      have h1 : ownerStep D 0 k0 = ownerStep D 1 k0 := h
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
      exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1) (by omega)
    rw [fanDegree_eq_of_boundary_faces D st.hxInt {k0, D.boundary.next k0} (fun j => by
      rw [cp.hx_bndFace_iff j]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨t, _, rfl⟩
        have ht := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
        · left; congr 1; exact Fin.ext h
        · right; rw [show (⟨t.val, _⟩ : Fin (st.k - 1)) = ⟨1, by omega⟩ from Fin.ext h, hk1]
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, hr0, rfl⟩
        · exact ⟨⟨1, by omega⟩, hr1, hk1.symm⟩), Finset.card_pair hne01]
  exact AttachedLeafKind.leaf4
    ⟨x, st.p, k0, st.hxSh, st.hpInt, st.hpNeX,
      (st.F ⟨0, by omega⟩).val, (st.F ⟨1, by omega⟩).val, (st.F ⟨2, by omega⟩).val, (st.F ⟨3, by omega⟩).val,
      hf1_val, hf2_val, hf3_val, hf4_val, hf1_dir, hf2_dir, hf3_dir, hf4_dir, hF_list, hIncB⟩
    rfl hfan2

/-- Branch 2 builder (`k = 4, H = 3, r 0 = 2, r 1 = 1`): `cm4LeftEar`. -/
private noncomputable def attachedLeaf_build_cm4LeftEar {D : RadialStrictVoronoiCover 30 radius}
    {x : Fin D.m} (hU : D.rho < upperRadius)
    (st : AttachedLeafStarData D x) (cp : AttachedLeafCapData D x st)
    (hk4eq : st.k = 4) (hH3 : cp.H = 3)
    (hr0_2 : st.r ⟨0, by omega⟩ = 2) (hr1_1 : st.r ⟨1, by omega⟩ = 1) :
    AttachedLeafKind D x := by
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  obtain ⟨hSE1, hC0_eq, hfEar_val, horEar⟩ := cp.hEarCap_eq ⟨0, by omega⟩ hr0_2
  dsimp only at hSE1 hC0_eq hfEar_val horEar
  have hC1_emp : cp.C ⟨1, by omega⟩ = ∅ := cp.hC_emp1 ⟨1, by omega⟩ hr1_1
  have hk2_eq : st.idx ⟨1, by omega⟩ = ownerStep D 2 k0 := by
    have := (st.hr_spec ⟨0, by omega⟩).2.2; rw [hr0_2] at this; exact this.symm
  have hk3_eq : st.idx ⟨2, by omega⟩ = ownerStep D 3 k0 := by
    have h1 := cp.hH_step
    rw [hH3, show (⟨st.k - 2, by have := st.hk4; omega⟩ : Fin (st.k - 1)) = ⟨2, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at h1
    exact h1.symm
  let fEar := boundaryEdgeFace D (ownerStep D 1 k0)
  have hF_list : incidentFaces D x =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨1, by omega⟩).val,
       (st.F ⟨2, by omega⟩).val, (st.F ⟨3, by omega⟩).val} := by
    rw [st.hIncX_eq]; ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
      · left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; right; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  have hSfwd_eq : cp.S_fwd = insert fEar (incidentFaces D x) := by
    rw [← cp.hTot_eq_Fwd]
    have hU' : Finset.univ.biUnion cp.C = {fEar} := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨t, ht⟩
        have htL := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
        · rw [show t = ⟨0, by omega⟩ from Fin.ext h, hC0_eq] at ht; exact Finset.mem_singleton.mp ht
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h, hC1_emp] at ht; exact (Finset.notMem_empty f ht).elim
      · rintro rfl; exact ⟨⟨0, by omega⟩, by rw [hC0_eq]; exact Finset.mem_singleton_self _⟩
    rw [hU', Finset.union_comm, Finset.singleton_union]
  have hfEar_notX : fEar ∉ incidentFaces D x := fun hm =>
    Finset.disjoint_left.mp (cp.hDisjXC ⟨0, by omega⟩) hm (by rw [hC0_eq]; exact Finset.mem_singleton_self _)
  have hCard5 : cp.S_fwd.card = 5 := by
    rw [hSfwd_eq, Finset.card_insert_of_notMem hfEar_notX, st.hIncX_eq,
      Finset.card_image_of_injective _ st.hF_val_inj, Finset.card_univ, Fintype.card_fin]; omega
  have h3L : (⟨3, by omega⟩ : Fin st.k) = ⟨st.k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hnbr3 : (st.nbr ⟨st.k - 1, by omega⟩).val = D.boundary.owner (st.idx ⟨2, by omega⟩) := by
    rw [show (⟨st.k - 1, by omega⟩ : Fin st.k) = ⟨2 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
    exact (st.hidx_spec ⟨2, by omega⟩).symm
  have hf1_val : (st.F ⟨0, by omega⟩).val.val = {st.p, D.boundary.owner k0, x} := by
    rw [st.hF_val ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; ext z; simp [k0]; tauto
  have hf2_val : (st.F ⟨1, by omega⟩).val.val =
      {x, D.boundary.owner k0, D.boundary.owner (ownerStep D 2 k0)} := by
    rw [st.hF_val ⟨1, by omega⟩, attachedLeaf_star_rot_succ st 1 (by omega),
      ← st.hidx_spec ⟨0, by omega⟩, ← st.hidx_spec ⟨1, by omega⟩, hk2_eq]
  have hf3_val : (st.F ⟨2, by omega⟩).val.val =
      {x, D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)} := by
    rw [st.hF_val ⟨2, by omega⟩, attachedLeaf_star_rot_succ st 2 (by omega),
      ← st.hidx_spec ⟨1, by omega⟩, ← st.hidx_spec ⟨2, by omega⟩, hk2_eq, hk3_eq]
  have hf4_val : (st.F ⟨3, by omega⟩).val.val = {x, D.boundary.owner (ownerStep D 3 k0), st.p} := by
    rw [st.hF_val ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq]
  have hf1_dir : (st.p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle (st.F ⟨0, by omega⟩).val) := by
    rw [st.hF_edges ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; simp [k0]
  have hf4_dir : (D.boundary.owner (ownerStep D 3 k0), st.p) ∈
      directedEdges (positiveTriangle (st.F ⟨3, by omega⟩).val) := by
    rw [st.hF_edges ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq]; simp
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (j : Fin D.B) : v ≠ D.boundary.owner j :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary j)
  have hneB {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
      D.boundary.owner (ownerStep D a k0) ≠ D.boundary.owner (ownerStep D b k0) := fun h => by
    have h1 := D.owner_injective h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
    exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1)
  have hne01 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 1 k0) :=
    hneB (a := 0) (b := 1) (by omega) (by omega) (by omega)
  have hne02 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have hne03 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have hne12 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have hne13 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 1) (b := 3) (by omega) (by omega) (by omega)
  have hne23 : D.boundary.owner (ownerStep D 2 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 2) (b := 3) (by omega) (by omega) (by omega)
  have hIncP : cp.S_fwd.filter (fun f => st.p ∈ f.val) =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨3, by omega⟩).val} := by
    ext f; simp only [Finset.mem_filter, hSfwd_eq, hF_list, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hpIn⟩
      · rw [hfEar_val] at hpIn; simp [hnb st.p st.hpInt] at hpIn
      · left; rfl
      · rw [hf2_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · rw [hf3_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [hf1_val]; simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hf4_val]; simp⟩
  have hF_ne (a b : Fin st.k) (hab : a ≠ b) : (st.F a).val ≠ (st.F b).val := st.hF_val_inj.ne hab
  have hSum5 (v : Fin D.m) :
      (∑ f ∈ cp.S_fwd, faceVertexAngle f v) =
      faceVertexAngle fEar v + faceVertexAngle (st.F ⟨0, by omega⟩).val v +
      faceVertexAngle (st.F ⟨1, by omega⟩).val v + faceVertexAngle (st.F ⟨2, by omega⟩).val v +
      faceVertexAngle (st.F ⟨3, by omega⟩).val v := by
    rw [hSfwd_eq, Finset.sum_insert hfEar_notX, hF_list,
      Finset.sum_insert (by simp [hF_ne]), Finset.sum_insert (by simp [hF_ne]),
      Finset.sum_pair (hF_ne ⟨2, by omega⟩ ⟨3, by omega⟩ (fun h => by
        have hv : (2 : ℕ) = 3 := congrArg Fin.val h; omega))]
    ring
  have hFanA : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 1 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner k0))
        (D.center (vs t.castSucc)) (D.center (vs t.succ))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner k0)) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner k0)))
                (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner k0))) := by
    let vsA : Fin 4 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 1 k0)
      | 1 => D.boundary.owner (ownerStep D 2 k0)
      | 2 => x
      | _ => st.p
    refine ⟨2, vsA, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · exact horEar
      · have h1 := st.hF_orient ⟨1, by omega⟩
        rw [attachedLeaf_star_rot_succ st 1 (by omega), ← st.hidx_spec ⟨0, by omega⟩,
          ← st.hidx_spec ⟨1, by omega⟩, hk2_eq] at h1
        change 0 < orient (D.center (D.boundary.owner k0))
          (D.center (D.boundary.owner (ownerStep D 2 k0))) (D.center x)
        rwa [orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨0, by omega⟩
        rw [attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p, ← st.hidx_spec ⟨0, by omega⟩] at h1
        change 0 < orient (D.center (D.boundary.owner k0)) (D.center x) (D.center st.p)
        rwa [orient_cyclic_loc, orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_three]
      have hz2 := faceVertexAngle_eq_zero_of_ne3 hf3_val (hnb x st.hxInt k0).symm hne02 hne03
      have hz3 := faceVertexAngle_eq_zero_of_ne3 hf4_val (hnb x st.hxInt k0).symm hne03 (hnb st.p st.hpInt k0).symm
      have haEar := faceVertexAngle_eq_scaled_triple hU fEar hne01 hne02 hne12 hfEar_val
      have ha1 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨1, by omega⟩).val
        hne02 (hnb x st.hxInt k0).symm (hnb x st.hxInt (ownerStep D 2 k0)).symm
        (hf2_val.trans (triple_perm_231 _ _ _))
      have ha0 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨0, by omega⟩).val
        (hnb x st.hxInt k0).symm (hnb st.p st.hpInt k0).symm st.hpNeX.symm
        (hf1_val.trans (triple_perm_231 _ _ _))
      have h0 : vsA (0 : Fin 3).castSucc = D.boundary.owner (ownerStep D 1 k0) := rfl
      have h1 : vsA (0 : Fin 3).succ = D.boundary.owner (ownerStep D 2 k0) := rfl
      have h2 : vsA (1 : Fin 3).castSucc = D.boundary.owner (ownerStep D 2 k0) := rfl
      have h3 : vsA (1 : Fin 3).succ = x := rfl
      have h4 : vsA (2 : Fin 3).castSucc = x := rfl
      have h5 : vsA (2 : Fin 3).succ = st.p := rfl
      rw [hz2, hz3, haEar, ha1, ha0, h0, h1, h2, h3, h4, h5]; ring
  have hFanQ : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 2 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
        (D.center (vs t.succ)) (D.center (vs t.castSucc))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner (ownerStep D 3 k0))) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0))))
                (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0)))) := by
    let vsQ : Fin 3 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 2 k0)
      | 1 => x
      | _ => st.p
    refine ⟨1, vsQ, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · have h1 := st.hF_orient ⟨2, by omega⟩
        rw [attachedLeaf_star_rot_succ st 2 (by omega), ← st.hidx_spec ⟨1, by omega⟩,
          ← st.hidx_spec ⟨2, by omega⟩, hk2_eq, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
          (D.center x) (D.center (D.boundary.owner (ownerStep D 2 k0)))
        rwa [orient_cyclic_loc, orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨3, by omega⟩
        rw [h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0))) (D.center st.p) (D.center x)
        rwa [orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_two]
      have hzE := faceVertexAngle_eq_zero_of_ne3 hfEar_val hne03.symm hne13.symm hne23.symm
      have hz0 := faceVertexAngle_eq_zero_of_ne3 hf1_val
        (hnb st.p st.hpInt (ownerStep D 3 k0)).symm hne03.symm (hnb x st.hxInt (ownerStep D 3 k0)).symm
      have hz1 := faceVertexAngle_eq_zero_of_ne3 hf2_val
        (hnb x st.hxInt (ownerStep D 3 k0)).symm hne03.symm hne23.symm
      have ha2 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨2, by omega⟩).val
        (hnb x st.hxInt (ownerStep D 3 k0)).symm hne23.symm (hnb x st.hxInt (ownerStep D 2 k0))
        (hf3_val.trans (triple_perm_312 _ _ _))
      have ha3 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨3, by omega⟩).val
        (hnb st.p st.hpInt (ownerStep D 3 k0)).symm (hnb x st.hxInt (ownerStep D 3 k0)).symm st.hpNeX
        (hf4_val.trans (triple_perm_231 _ _ _))
      have h0 : vsQ (0 : Fin 2).castSucc = D.boundary.owner (ownerStep D 2 k0) := rfl
      have h1 : vsQ (0 : Fin 2).succ = x := rfl
      have h2 : vsQ (1 : Fin 2).castSucc = x := rfl
      have h3 : vsQ (1 : Fin 2).succ = st.p := rfl
      rw [hzE, hz0, hz1, ha2, ha3, h0, h1, h2, h3]; ring
  have hfan1 : fanDegree D x = 1 := by
    rw [fanDegree_eq_of_boundary_faces D st.hxInt {ownerStep D 2 k0} (fun j => by
      rw [cp.hx_bndFace_iff j]; simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨t, hrt1, rfl⟩
        have ht := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
        · exfalso; rw [show t = ⟨0, by omega⟩ from Fin.ext h] at hrt1; omega
        · rw [show (⟨t.val, _⟩ : Fin (st.k - 1)) = ⟨1, by omega⟩ from Fin.ext h, hk2_eq]
      · rintro rfl; exact ⟨⟨1, by omega⟩, hr1_1, hk2_eq.symm⟩), Finset.card_singleton]
  have hIncX_sub : incidentFaces D x ⊆ cp.S_fwd := by rw [← cp.hTot_eq_Fwd]; exact Finset.subset_union_left
  let lf3 : PhysicalLeaf3Step D :=
    ⟨x, st.p, k0, st.hxSh, st.hpInt, st.hpNeX, cp.S_fwd,
      (st.F ⟨0, by omega⟩).val, (st.F ⟨3, by omega⟩).val,
      hIncX_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨0, by omega⟩).property⟩),
      hIncX_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨3, by omega⟩).property⟩),
      hf1_val, hf4_val, hf1_dir, hf4_dir, hCard5, attachedLeaf_cap_sub3 cp hH3, hIncX_sub,
      fun f hf => cp.hMidFwd ⟨0, by omega⟩ f (Finset.mem_filter.mp hf).2,
      fun f hf => cp.hMidFwd ⟨1, by omega⟩ f (Finset.mem_filter.mp hf).2,
      hIncP, attachedLeaf_cap_dir3 cp hH3, hFanA, hFanQ⟩
  exact AttachedLeafKind.cm4LeftEar lf3 rfl hSE1 hfan1
    (by change fEar ∈ cp.S_fwd; rw [hSfwd_eq]; exact Finset.mem_insert_self _ _)
    (fun f hf hne => by
      change f ∈ cp.S_fwd at hf; rw [hSfwd_eq] at hf
      exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hf).resolve_left hne)).2)

/-- Branch 3 builder (`k = 4, H = 3, r 0 = 1, r 1 = 2`): `cm4RightEar`. -/
private noncomputable def attachedLeaf_build_cm4RightEar {D : RadialStrictVoronoiCover 30 radius}
    {x : Fin D.m} (hU : D.rho < upperRadius)
    (st : AttachedLeafStarData D x) (cp : AttachedLeafCapData D x st)
    (hk4eq : st.k = 4) (hH3 : cp.H = 3)
    (hr0_1 : st.r ⟨0, by omega⟩ = 1) (hr1_2 : st.r ⟨1, by omega⟩ = 2) :
    AttachedLeafKind D x := by
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  have hk1_eq : st.idx ⟨1, by omega⟩ = ownerStep D 1 k0 := by
    have := (st.hr_spec ⟨0, by omega⟩).2.2; rw [hr0_1] at this; exact this.symm
  have hk3_eq : st.idx ⟨2, by omega⟩ = ownerStep D 3 k0 := by
    have h1 := cp.hH_step
    rw [hH3, show (⟨st.k - 2, by have := st.hk4; omega⟩ : Fin (st.k - 1)) = ⟨2, by omega⟩ from
      Fin.ext (by dsimp only; omega)] at h1
    exact h1.symm
  obtain ⟨hSE2_raw, hC1_eq_raw, hfEar_val_raw, horEar_raw⟩ := cp.hEarCap_eq ⟨1, by omega⟩ hr1_2
  dsimp only at hSE2_raw hC1_eq_raw hfEar_val_raw horEar_raw
  have hstep_b : ownerStep D 1 (st.idx ⟨1, by omega⟩) = ownerStep D 2 k0 := by rw [hk1_eq]; rfl
  have hstep_c : ownerStep D 2 (st.idx ⟨1, by omega⟩) = ownerStep D 3 k0 := by rw [hk1_eq]; rfl
  have hSE2 : isSingleEar D (ownerStep D 2 k0) := by rwa [hstep_b] at hSE2_raw
  have hC0_emp : cp.C ⟨0, by omega⟩ = ∅ := cp.hC_emp1 ⟨0, by omega⟩ hr0_1
  let fEar := boundaryEdgeFace D (ownerStep D 2 k0)
  have hC1_eq : cp.C ⟨1, by omega⟩ = {fEar} := by rwa [hstep_b] at hC1_eq_raw
  have hfEar_val : fEar.val = {D.boundary.owner (ownerStep D 1 k0),
      D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)} := by
    rwa [hstep_b, hstep_c, hk1_eq] at hfEar_val_raw
  have horEar : 0 < orient (D.center (D.boundary.owner (ownerStep D 1 k0)))
      (D.center (D.boundary.owner (ownerStep D 2 k0)))
      (D.center (D.boundary.owner (ownerStep D 3 k0))) := by
    rwa [hstep_b, hstep_c, hk1_eq] at horEar_raw
  have hF_list : incidentFaces D x =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨1, by omega⟩).val,
       (st.F ⟨2, by omega⟩).val, (st.F ⟨3, by omega⟩).val} := by
    rw [st.hIncX_eq]; ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
      · left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; right; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  have hSfwd_eq : cp.S_fwd = insert fEar (incidentFaces D x) := by
    rw [← cp.hTot_eq_Fwd]
    have hU' : Finset.univ.biUnion cp.C = {fEar} := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨t, ht⟩
        have htL := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
        · rw [show t = ⟨0, by omega⟩ from Fin.ext h, hC0_emp] at ht; exact (Finset.notMem_empty f ht).elim
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h, hC1_eq] at ht; exact Finset.mem_singleton.mp ht
      · rintro rfl; exact ⟨⟨1, by omega⟩, by rw [hC1_eq]; exact Finset.mem_singleton_self _⟩
    rw [hU', Finset.union_comm, Finset.singleton_union]
  have hfEar_notX : fEar ∉ incidentFaces D x := fun hm =>
    Finset.disjoint_left.mp (cp.hDisjXC ⟨1, by omega⟩) hm (by rw [hC1_eq]; exact Finset.mem_singleton_self _)
  have hCard5 : cp.S_fwd.card = 5 := by
    rw [hSfwd_eq, Finset.card_insert_of_notMem hfEar_notX, st.hIncX_eq,
      Finset.card_image_of_injective _ st.hF_val_inj, Finset.card_univ, Fintype.card_fin]; omega
  have h3L : (⟨3, by omega⟩ : Fin st.k) = ⟨st.k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hnbr3 : (st.nbr ⟨st.k - 1, by omega⟩).val = D.boundary.owner (st.idx ⟨2, by omega⟩) := by
    rw [show (⟨st.k - 1, by omega⟩ : Fin st.k) = ⟨2 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
    exact (st.hidx_spec ⟨2, by omega⟩).symm
  have hf1_val : (st.F ⟨0, by omega⟩).val.val = {st.p, D.boundary.owner k0, x} := by
    rw [st.hF_val ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; ext z; simp [k0]; tauto
  have hf2_val : (st.F ⟨1, by omega⟩).val.val =
      {x, D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0)} := by
    rw [st.hF_val ⟨1, by omega⟩, attachedLeaf_star_rot_succ st 1 (by omega),
      ← st.hidx_spec ⟨0, by omega⟩, ← st.hidx_spec ⟨1, by omega⟩, hk1_eq]
  have hf3_val : (st.F ⟨2, by omega⟩).val.val =
      {x, D.boundary.owner (ownerStep D 1 k0), D.boundary.owner (ownerStep D 3 k0)} := by
    rw [st.hF_val ⟨2, by omega⟩, attachedLeaf_star_rot_succ st 2 (by omega),
      ← st.hidx_spec ⟨1, by omega⟩, ← st.hidx_spec ⟨2, by omega⟩, hk1_eq, hk3_eq]
  have hf4_val : (st.F ⟨3, by omega⟩).val.val = {x, D.boundary.owner (ownerStep D 3 k0), st.p} := by
    rw [st.hF_val ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq]
  have hf1_dir : (st.p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle (st.F ⟨0, by omega⟩).val) := by
    rw [st.hF_edges ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; simp [k0]
  have hf4_dir : (D.boundary.owner (ownerStep D 3 k0), st.p) ∈
      directedEdges (positiveTriangle (st.F ⟨3, by omega⟩).val) := by
    rw [st.hF_edges ⟨3, by omega⟩, h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq]; simp
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (j : Fin D.B) : v ≠ D.boundary.owner j :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary j)
  have hneB {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
      D.boundary.owner (ownerStep D a k0) ≠ D.boundary.owner (ownerStep D b k0) := fun h => by
    have h1 := D.owner_injective h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
    exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1)
  have hne01 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 1 k0) :=
    hneB (a := 0) (b := 1) (by omega) (by omega) (by omega)
  have hne02 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have hne03 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have hne12 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have hne13 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 1) (b := 3) (by omega) (by omega) (by omega)
  have hne23 : D.boundary.owner (ownerStep D 2 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 2) (b := 3) (by omega) (by omega) (by omega)
  have hIncP : cp.S_fwd.filter (fun f => st.p ∈ f.val) =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨3, by omega⟩).val} := by
    ext f; simp only [Finset.mem_filter, hSfwd_eq, hF_list, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hpIn⟩
      · rw [hfEar_val] at hpIn; simp [hnb st.p st.hpInt] at hpIn
      · left; rfl
      · rw [hf2_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · rw [hf3_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by rw [hf1_val]; simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hf4_val]; simp⟩
  have hF_ne (a b : Fin st.k) (hab : a ≠ b) : (st.F a).val ≠ (st.F b).val := st.hF_val_inj.ne hab
  have hSum5 (v : Fin D.m) :
      (∑ f ∈ cp.S_fwd, faceVertexAngle f v) =
      faceVertexAngle fEar v + faceVertexAngle (st.F ⟨0, by omega⟩).val v +
      faceVertexAngle (st.F ⟨1, by omega⟩).val v + faceVertexAngle (st.F ⟨2, by omega⟩).val v +
      faceVertexAngle (st.F ⟨3, by omega⟩).val v := by
    rw [hSfwd_eq, Finset.sum_insert hfEar_notX, hF_list,
      Finset.sum_insert (by simp [hF_ne]), Finset.sum_insert (by simp [hF_ne]),
      Finset.sum_pair (hF_ne ⟨2, by omega⟩ ⟨3, by omega⟩ (fun h => by
        have hv : (2 : ℕ) = 3 := congrArg Fin.val h; omega))]
    ring
  have hFanA : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 1 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner k0))
        (D.center (vs t.castSucc)) (D.center (vs t.succ))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner k0)) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner k0)))
                (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner k0))) := by
    let vsA : Fin 3 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 1 k0)
      | 1 => x
      | _ => st.p
    refine ⟨1, vsA, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · have h1 := st.hF_orient ⟨1, by omega⟩
        rw [attachedLeaf_star_rot_succ st 1 (by omega), ← st.hidx_spec ⟨0, by omega⟩,
          ← st.hidx_spec ⟨1, by omega⟩, hk1_eq] at h1
        change 0 < orient (D.center (D.boundary.owner k0))
          (D.center (D.boundary.owner (ownerStep D 1 k0))) (D.center x)
        rwa [orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨0, by omega⟩
        rw [attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p, ← st.hidx_spec ⟨0, by omega⟩] at h1
        change 0 < orient (D.center (D.boundary.owner k0)) (D.center x) (D.center st.p)
        rwa [orient_cyclic_loc, orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_two]
      have hzE := faceVertexAngle_eq_zero_of_ne3 hfEar_val hne01 hne02 hne03
      have hz2 := faceVertexAngle_eq_zero_of_ne3 hf3_val (hnb x st.hxInt k0).symm hne01 hne03
      have hz3 := faceVertexAngle_eq_zero_of_ne3 hf4_val (hnb x st.hxInt k0).symm hne03 (hnb st.p st.hpInt k0).symm
      have ha1 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨1, by omega⟩).val
        hne01 (hnb x st.hxInt k0).symm (hnb x st.hxInt (ownerStep D 1 k0)).symm
        (hf2_val.trans (triple_perm_231 _ _ _))
      have ha0 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨0, by omega⟩).val
        (hnb x st.hxInt k0).symm (hnb st.p st.hpInt k0).symm st.hpNeX.symm
        (hf1_val.trans (triple_perm_231 _ _ _))
      have h0 : vsA (0 : Fin 2).castSucc = D.boundary.owner (ownerStep D 1 k0) := rfl
      have h1 : vsA (0 : Fin 2).succ = x := rfl
      have h2 : vsA (1 : Fin 2).castSucc = x := rfl
      have h3 : vsA (1 : Fin 2).succ = st.p := rfl
      rw [hzE, hz2, hz3, ha1, ha0, h0, h1, h2, h3]; ring
  have hFanQ : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 2 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
        (D.center (vs t.succ)) (D.center (vs t.castSucc))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner (ownerStep D 3 k0))) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0))))
                (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0)))) := by
    let vsQ : Fin 4 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 2 k0)
      | 1 => D.boundary.owner (ownerStep D 1 k0)
      | 2 => x
      | _ => st.p
    refine ⟨2, vsQ, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
          (D.center (D.boundary.owner (ownerStep D 1 k0)))
          (D.center (D.boundary.owner (ownerStep D 2 k0)))
        rwa [orient_cyclic_loc, orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨2, by omega⟩
        rw [attachedLeaf_star_rot_succ st 2 (by omega), ← st.hidx_spec ⟨1, by omega⟩,
          ← st.hidx_spec ⟨2, by omega⟩, hk1_eq, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
          (D.center x) (D.center (D.boundary.owner (ownerStep D 1 k0)))
        rwa [orient_cyclic_loc, orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨3, by omega⟩
        rw [h3L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr3, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0))) (D.center st.p) (D.center x)
        rwa [orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_three]
      have hz0 := faceVertexAngle_eq_zero_of_ne3 hf1_val
        (hnb st.p st.hpInt (ownerStep D 3 k0)).symm hne03.symm (hnb x st.hxInt (ownerStep D 3 k0)).symm
      have hz1 := faceVertexAngle_eq_zero_of_ne3 hf2_val
        (hnb x st.hxInt (ownerStep D 3 k0)).symm hne03.symm hne13.symm
      have haEar := faceVertexAngle_eq_scaled_triple hU fEar hne13.symm hne23.symm hne12
        (hfEar_val.trans (triple_perm_312 _ _ _))
      have ha2 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨2, by omega⟩).val
        (hnb x st.hxInt (ownerStep D 3 k0)).symm hne13.symm (hnb x st.hxInt (ownerStep D 1 k0))
        (hf3_val.trans (triple_perm_312 _ _ _))
      have ha3 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨3, by omega⟩).val
        (hnb st.p st.hpInt (ownerStep D 3 k0)).symm (hnb x st.hxInt (ownerStep D 3 k0)).symm st.hpNeX
        (hf4_val.trans (triple_perm_231 _ _ _))
      have h0 : vsQ (0 : Fin 3).castSucc = D.boundary.owner (ownerStep D 2 k0) := rfl
      have h1 : vsQ (0 : Fin 3).succ = D.boundary.owner (ownerStep D 1 k0) := rfl
      have h2 : vsQ (1 : Fin 3).castSucc = D.boundary.owner (ownerStep D 1 k0) := rfl
      have h3 : vsQ (1 : Fin 3).succ = x := rfl
      have h4 : vsQ (2 : Fin 3).castSucc = x := rfl
      have h5 : vsQ (2 : Fin 3).succ = st.p := rfl
      rw [hz0, hz1, haEar, ha2, ha3, h0, h1, h2, h3, h4, h5]; ring
  have hfan1 : fanDegree D x = 1 := by
    rw [fanDegree_eq_of_boundary_faces D st.hxInt {k0} (fun j => by
      rw [cp.hx_bndFace_iff j]; simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨t, hrt1, rfl⟩
        have ht := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
        · rw [show (⟨t.val, _⟩ : Fin (st.k - 1)) = ⟨0, by omega⟩ from Fin.ext h]
        · exfalso; rw [show t = ⟨1, by omega⟩ from Fin.ext h] at hrt1; omega
      · rintro rfl; exact ⟨⟨0, by omega⟩, hr0_1, rfl⟩), Finset.card_singleton]
  have hIncX_sub : incidentFaces D x ⊆ cp.S_fwd := by rw [← cp.hTot_eq_Fwd]; exact Finset.subset_union_left
  let lf3 : PhysicalLeaf3Step D :=
    ⟨x, st.p, k0, st.hxSh, st.hpInt, st.hpNeX, cp.S_fwd,
      (st.F ⟨0, by omega⟩).val, (st.F ⟨3, by omega⟩).val,
      hIncX_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨0, by omega⟩).property⟩),
      hIncX_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨3, by omega⟩).property⟩),
      hf1_val, hf4_val, hf1_dir, hf4_dir, hCard5, attachedLeaf_cap_sub3 cp hH3, hIncX_sub,
      fun f hf => cp.hMidFwd ⟨0, by omega⟩ f (Finset.mem_filter.mp hf).2,
      fun f hf => cp.hMidFwd ⟨1, by omega⟩ f (Finset.mem_filter.mp hf).2,
      hIncP, attachedLeaf_cap_dir3 cp hH3, hFanA, hFanQ⟩
  exact AttachedLeafKind.cm4RightEar lf3 rfl hSE2 hfan1
    (by change fEar ∈ cp.S_fwd; rw [hSfwd_eq]; exact Finset.mem_insert_self _ _)
    (fun f hf hne => by
      change f ∈ cp.S_fwd at hf; rw [hSfwd_eq] at hf
      exact (Finset.mem_filter.mp ((Finset.mem_insert.mp hf).resolve_left hne)).2)

/-- Branch 4 builder (`k = 5, H = 3`): pure degree-5 leaf `cm4Deg5`. -/
private noncomputable def attachedLeaf_build_cm4Deg5 {D : RadialStrictVoronoiCover 30 radius}
    {x : Fin D.m} (hU : D.rho < upperRadius)
    (st : AttachedLeafStarData D x) (cp : AttachedLeafCapData D x st)
    (hk5eq : st.k = 5) (hH3 : cp.H = 3) : AttachedLeafKind D x := by
  have h7 := seven_le_boundary D
  let k0 := st.idx ⟨0, by omega⟩
  have hH_sum : cp.H = st.r ⟨0, by omega⟩ + st.r ⟨1, by omega⟩ + st.r ⟨2, by omega⟩ := by
    have h3 := cp.hP_succ 2 (by omega); have h2 := cp.hP_succ 1 (by omega); have h1 := cp.hP_succ 0 (by omega)
    rw [cp.hP0, zero_add] at h1
    have h0 : cp.H = cp.P 3 := cp.hH_def.trans (congrArg cp.P (by omega))
    rw [h0, h3, h2, h1, zero_add]
  have hr0_1 : st.r ⟨0, by omega⟩ = 1 := by
    have := (st.hr_spec ⟨0, by omega⟩).1; have := (st.hr_spec ⟨1, by omega⟩).1
    have := (st.hr_spec ⟨2, by omega⟩).1; omega
  have hr1_1 : st.r ⟨1, by omega⟩ = 1 := by
    have := (st.hr_spec ⟨0, by omega⟩).1; have := (st.hr_spec ⟨1, by omega⟩).1
    have := (st.hr_spec ⟨2, by omega⟩).1; omega
  have hr2_1 : st.r ⟨2, by omega⟩ = 1 := by
    have := (st.hr_spec ⟨0, by omega⟩).1; have := (st.hr_spec ⟨1, by omega⟩).1
    have := (st.hr_spec ⟨2, by omega⟩).1; omega
  have hk1_eq : st.idx ⟨1, by omega⟩ = ownerStep D 1 k0 := by
    have := (st.hr_spec ⟨0, by omega⟩).2.2; rw [hr0_1] at this; exact this.symm
  have hk2_eq : st.idx ⟨2, by omega⟩ = ownerStep D 2 k0 := by
    have := (st.hr_spec ⟨1, by omega⟩).2.2; rw [hr1_1, hk1_eq] at this; exact this.symm
  have hk3_eq : st.idx ⟨3, by omega⟩ = ownerStep D 3 k0 := by
    have := (st.hr_spec ⟨2, by omega⟩).2.2; rw [hr2_1, hk2_eq] at this; exact this.symm
  have hSfwd_eq : cp.S_fwd = incidentFaces D x := by
    have hU0 : Finset.univ.biUnion cp.C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro f hf
      obtain ⟨t, _, hft⟩ := Finset.mem_biUnion.mp hf
      have ht := t.isLt
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · rw [cp.hC_emp1 t (by rwa [show t = ⟨0, by omega⟩ from Fin.ext h])] at hft; exact Finset.notMem_empty f hft
      · rw [cp.hC_emp1 t (by rwa [show t = ⟨1, by omega⟩ from Fin.ext h])] at hft; exact Finset.notMem_empty f hft
      · rw [cp.hC_emp1 t (by rwa [show t = ⟨2, by omega⟩ from Fin.ext h])] at hft; exact Finset.notMem_empty f hft
    rw [← cp.hTot_eq_Fwd, hU0, Finset.union_empty]
  have hCard5 : cp.S_fwd.card = 5 := by
    rw [hSfwd_eq, st.hIncX_eq, Finset.card_image_of_injective _ st.hF_val_inj,
      Finset.card_univ, Fintype.card_fin]; omega
  have hF_list : cp.S_fwd =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨1, by omega⟩).val, (st.F ⟨2, by omega⟩).val,
       (st.F ⟨3, by omega⟩).val, (st.F ⟨4, by omega⟩).val} := by
    rw [hSfwd_eq, st.hIncX_eq]; ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 by omega) with
        h | h | h | h | h
      · left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; right; left; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
      · right; right; right; right; exact congrArg (fun z => (st.F z).val) (Fin.ext h)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
  have h4L : (⟨4, by omega⟩ : Fin st.k) = ⟨st.k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hnbr4 : (st.nbr ⟨st.k - 1, by omega⟩).val = D.boundary.owner (st.idx ⟨3, by omega⟩) := by
    rw [show (⟨st.k - 1, by omega⟩ : Fin st.k) = ⟨3 + 1, by omega⟩ from Fin.ext (by dsimp only; omega)]
    exact (st.hidx_spec ⟨3, by omega⟩).symm
  have hf0_val : (st.F ⟨0, by omega⟩).val.val = {st.p, D.boundary.owner k0, x} := by
    rw [st.hF_val ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; ext z; simp [k0]; tauto
  have hf1_val : (st.F ⟨1, by omega⟩).val.val =
      {x, D.boundary.owner k0, D.boundary.owner (ownerStep D 1 k0)} := by
    rw [st.hF_val ⟨1, by omega⟩, attachedLeaf_star_rot_succ st 1 (by omega),
      ← st.hidx_spec ⟨0, by omega⟩, ← st.hidx_spec ⟨1, by omega⟩, hk1_eq]
  have hf2_val : (st.F ⟨2, by omega⟩).val.val =
      {x, D.boundary.owner (ownerStep D 1 k0), D.boundary.owner (ownerStep D 2 k0)} := by
    rw [st.hF_val ⟨2, by omega⟩, attachedLeaf_star_rot_succ st 2 (by omega),
      ← st.hidx_spec ⟨1, by omega⟩, ← st.hidx_spec ⟨2, by omega⟩, hk1_eq, hk2_eq]
  have hf3_val : (st.F ⟨3, by omega⟩).val.val =
      {x, D.boundary.owner (ownerStep D 2 k0), D.boundary.owner (ownerStep D 3 k0)} := by
    rw [st.hF_val ⟨3, by omega⟩, attachedLeaf_star_rot_succ st 3 (by omega),
      ← st.hidx_spec ⟨2, by omega⟩, ← st.hidx_spec ⟨3, by omega⟩, hk2_eq, hk3_eq]
  have hf4_val : (st.F ⟨4, by omega⟩).val.val = {x, D.boundary.owner (ownerStep D 3 k0), st.p} := by
    rw [st.hF_val ⟨4, by omega⟩, h4L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr4, hk3_eq]
  have hf0_dir : (st.p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle (st.F ⟨0, by omega⟩).val) := by
    rw [st.hF_edges ⟨0, by omega⟩, attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p,
      ← st.hidx_spec ⟨0, by omega⟩]; simp [k0]
  have hf4_dir : (D.boundary.owner (ownerStep D 3 k0), st.p) ∈
      directedEdges (positiveTriangle (st.F ⟨4, by omega⟩).val) := by
    rw [st.hF_edges ⟨4, by omega⟩, h4L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr4, hk3_eq]; simp
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (j : Fin D.B) : v ≠ D.boundary.owner j :=
    fun h => (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary j)
  have hneB {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
      D.boundary.owner (ownerStep D a k0) ≠ D.boundary.owner (ownerStep D b k0) := fun h => by
    have h1 := D.owner_injective h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
    exact hab ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D k0 (by omega) (by omega)).mp h1)
  have hne01 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 1 k0) :=
    hneB (a := 0) (b := 1) (by omega) (by omega) (by omega)
  have hne02 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have hne03 : D.boundary.owner k0 ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have hne12 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 2 k0) :=
    hneB (a := 1) (b := 2) (by omega) (by omega) (by omega)
  have hne13 : D.boundary.owner (ownerStep D 1 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 1) (b := 3) (by omega) (by omega) (by omega)
  have hne23 : D.boundary.owner (ownerStep D 2 k0) ≠ D.boundary.owner (ownerStep D 3 k0) :=
    hneB (a := 2) (b := 3) (by omega) (by omega) (by omega)
  have hIncP : cp.S_fwd.filter (fun f => st.p ∈ f.val) =
      {(st.F ⟨0, by omega⟩).val, (st.F ⟨4, by omega⟩).val} := by
    ext f; simp only [Finset.mem_filter, hF_list, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hpIn⟩
      · left; rfl
      · rw [hf1_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · rw [hf2_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · rw [hf3_val] at hpIn; simp [st.hpNeX, hnb st.p st.hpInt] at hpIn
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hf0_val]; simp⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [hf4_val]; simp⟩
  have hF_ne (a b : Fin st.k) (hab : a ≠ b) : (st.F a).val ≠ (st.F b).val := st.hF_val_inj.ne hab
  have hSum5 (v : Fin D.m) :
      (∑ f ∈ cp.S_fwd, faceVertexAngle f v) =
      faceVertexAngle (st.F ⟨0, by omega⟩).val v + faceVertexAngle (st.F ⟨1, by omega⟩).val v +
      faceVertexAngle (st.F ⟨2, by omega⟩).val v + faceVertexAngle (st.F ⟨3, by omega⟩).val v +
      faceVertexAngle (st.F ⟨4, by omega⟩).val v := by
    rw [hF_list, Finset.sum_insert (by simp [hF_ne]), Finset.sum_insert (by simp [hF_ne]),
      Finset.sum_insert (by simp [hF_ne]),
      Finset.sum_pair (hF_ne ⟨3, by omega⟩ ⟨4, by omega⟩ (fun h => by
        have hv : (3 : ℕ) = 4 := congrArg Fin.val h; omega))]
    ring
  have hFanA : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 1 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner k0))
        (D.center (vs t.castSucc)) (D.center (vs t.succ))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner k0)) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner k0)))
                (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner k0))) := by
    let vsA : Fin 3 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 1 k0)
      | 1 => x
      | _ => st.p
    refine ⟨1, vsA, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · have h1 := st.hF_orient ⟨1, by omega⟩
        rw [attachedLeaf_star_rot_succ st 1 (by omega), ← st.hidx_spec ⟨0, by omega⟩,
          ← st.hidx_spec ⟨1, by omega⟩, hk1_eq] at h1
        change 0 < orient (D.center (D.boundary.owner k0))
          (D.center (D.boundary.owner (ownerStep D 1 k0))) (D.center x)
        rwa [orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨0, by omega⟩
        rw [attachedLeaf_star_rot_succ st 0 (by omega), st.hnbr0_eq_p, ← st.hidx_spec ⟨0, by omega⟩] at h1
        change 0 < orient (D.center (D.boundary.owner k0)) (D.center x) (D.center st.p)
        rwa [orient_cyclic_loc, orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_two]
      have hz2 : faceVertexAngle (st.F ⟨2, by omega⟩).val (D.boundary.owner k0) = 0 := by
        have hnm : D.boundary.owner k0 ∉ (st.F ⟨2, by omega⟩).val.val := by
          rw [hf2_val]; simp [(hnb x st.hxInt k0).symm, hne01, hne02]
        simp [faceVertexAngle, hnm]
      have hz3 : faceVertexAngle (st.F ⟨3, by omega⟩).val (D.boundary.owner k0) = 0 := by
        have hnm : D.boundary.owner k0 ∉ (st.F ⟨3, by omega⟩).val.val := by
          rw [hf3_val]; simp [(hnb x st.hxInt k0).symm, hne02, hne03]
        simp [faceVertexAngle, hnm]
      have hz4 : faceVertexAngle (st.F ⟨4, by omega⟩).val (D.boundary.owner k0) = 0 := by
        have hnm : D.boundary.owner k0 ∉ (st.F ⟨4, by omega⟩).val.val := by
          rw [hf4_val]; simp [(hnb x st.hxInt k0).symm, (hnb st.p st.hpInt k0).symm, hne03]
        simp [faceVertexAngle, hnm]
      have ha1 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨1, by omega⟩).val
        hne01 (hnb x st.hxInt k0).symm (hnb x st.hxInt _).symm
        (by rw [hf1_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have ha0 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨0, by omega⟩).val
        (hnb x st.hxInt k0).symm (hnb st.p st.hpInt k0).symm st.hpNeX.symm
        (by rw [hf0_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have h0 : vsA (0 : Fin 2).castSucc = D.boundary.owner (ownerStep D 1 k0) := rfl
      have h1 : vsA (0 : Fin 2).succ = x := rfl
      have h2 : vsA (1 : Fin 2).castSucc = x := rfl
      have h3 : vsA (1 : Fin 2).succ = st.p := rfl
      rw [hz2, hz3, hz4, ha1, ha0, h0, h1, h2, h3]; ring
  have hFanQ : ∃ (n : ℕ) (vs : Fin (n + 2) → Fin D.m),
      vs 0 = D.boundary.owner (ownerStep D 2 k0) ∧ vs (Fin.last (n + 1)) = st.p ∧
      (∀ t : Fin (n + 1), 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
        (D.center (vs t.succ)) (D.center (vs t.castSucc))) ∧
      (∑ f ∈ cp.S_fwd, faceVertexAngle f (D.boundary.owner (ownerStep D 3 k0))) =
        ∑ t : Fin (n + 1),
          angle (vsub (scaledCenter D (vs t.succ)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0))))
                (vsub (scaledCenter D (vs t.castSucc)) (scaledCenter D (D.boundary.owner (ownerStep D 3 k0)))) := by
    let vsQ : Fin 3 → Fin D.m := fun t => match t.val with
      | 0 => D.boundary.owner (ownerStep D 2 k0)
      | 1 => x
      | _ => st.p
    refine ⟨1, vsQ, rfl, rfl, ?_, ?_⟩
    · intro t; fin_cases t
      · have h1 := st.hF_orient ⟨3, by omega⟩
        rw [attachedLeaf_star_rot_succ st 3 (by omega), ← st.hidx_spec ⟨2, by omega⟩,
          ← st.hidx_spec ⟨3, by omega⟩, hk2_eq, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0)))
          (D.center x) (D.center (D.boundary.owner (ownerStep D 2 k0)))
        rwa [orient_cyclic_loc, orient_cyclic_loc]
      · have h1 := st.hF_orient ⟨4, by omega⟩
        rw [h4L, attachedLeaf_star_rot_last st, st.hnbr0_eq_p, hnbr4, hk3_eq] at h1
        change 0 < orient (D.center (D.boundary.owner (ownerStep D 3 k0))) (D.center st.p) (D.center x)
        rwa [orient_cyclic_loc]
    · rw [hSum5, Fin.sum_univ_two]
      have hz0 : faceVertexAngle (st.F ⟨0, by omega⟩).val (D.boundary.owner (ownerStep D 3 k0)) = 0 := by
        have hnm : D.boundary.owner (ownerStep D 3 k0) ∉ (st.F ⟨0, by omega⟩).val.val := by
          rw [hf0_val]; simp [(hnb st.p st.hpInt _).symm, (hnb x st.hxInt _).symm, hne03.symm]
        simp [faceVertexAngle, hnm]
      have hz1 : faceVertexAngle (st.F ⟨1, by omega⟩).val (D.boundary.owner (ownerStep D 3 k0)) = 0 := by
        have hnm : D.boundary.owner (ownerStep D 3 k0) ∉ (st.F ⟨1, by omega⟩).val.val := by
          rw [hf1_val]; simp [(hnb x st.hxInt _).symm, hne03.symm, hne13.symm]
        simp [faceVertexAngle, hnm]
      have hz2 : faceVertexAngle (st.F ⟨2, by omega⟩).val (D.boundary.owner (ownerStep D 3 k0)) = 0 := by
        have hnm : D.boundary.owner (ownerStep D 3 k0) ∉ (st.F ⟨2, by omega⟩).val.val := by
          rw [hf2_val]; simp [(hnb x st.hxInt _).symm, hne13.symm, hne23.symm]
        simp [faceVertexAngle, hnm]
      have ha3 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨3, by omega⟩).val
        (hnb x st.hxInt (ownerStep D 3 k0)).symm hne23.symm (hnb x st.hxInt (ownerStep D 2 k0))
        (by rw [hf3_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have ha4 := faceVertexAngle_eq_scaled_triple hU (st.F ⟨4, by omega⟩).val
        (hnb st.p st.hpInt (ownerStep D 3 k0)).symm (hnb x st.hxInt (ownerStep D 3 k0)).symm st.hpNeX
        (by rw [hf4_val]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      have h0 : vsQ (0 : Fin 2).castSucc = D.boundary.owner (ownerStep D 2 k0) := rfl
      have h1 : vsQ (0 : Fin 2).succ = x := rfl
      have h2 : vsQ (1 : Fin 2).castSucc = x := rfl
      have h3 : vsQ (1 : Fin 2).succ = st.p := rfl
      rw [hz0, hz1, hz2, ha3, ha4, h0, h1, h2, h3]; ring
  have hfan3 : fanDegree D x = 3 := by
    have h01 : k0 ≠ ownerStep D 1 k0 := fun h =>
      hneB (a := 0) (b := 1) (by omega) (by omega) (by omega) (congrArg D.boundary.owner h)
    have h02 : k0 ≠ ownerStep D 2 k0 := fun h =>
      hneB (a := 0) (b := 2) (by omega) (by omega) (by omega) (congrArg D.boundary.owner h)
    have h12 : ownerStep D 1 k0 ≠ ownerStep D 2 k0 := fun h =>
      hneB (a := 1) (b := 2) (by omega) (by omega) (by omega) (congrArg D.boundary.owner h)
    rw [fanDegree_eq_of_boundary_faces D st.hxInt {k0, ownerStep D 1 k0, ownerStep D 2 k0} (fun j => by
      rw [cp.hx_bndFace_iff j]; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨t, _, rfl⟩
        have ht := t.isLt
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
        · left; congr 1; exact Fin.ext h
        · right; left; rw [show (⟨t.val, _⟩ : Fin (st.k - 1)) = ⟨1, by omega⟩ from Fin.ext h, hk1_eq]
        · right; right; rw [show (⟨t.val, _⟩ : Fin (st.k - 1)) = ⟨2, by omega⟩ from Fin.ext h, hk2_eq]
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, hr0_1, rfl⟩
        · exact ⟨⟨1, by omega⟩, hr1_1, hk1_eq.symm⟩
        · exact ⟨⟨2, by omega⟩, hr2_1, hk2_eq.symm⟩),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  let lf3 : PhysicalLeaf3Step D :=
    ⟨x, st.p, k0, st.hxSh, st.hpInt, st.hpNeX, cp.S_fwd,
      (st.F ⟨0, by omega⟩).val, (st.F ⟨4, by omega⟩).val,
      by rw [hSfwd_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨0, by omega⟩).property⟩,
      by rw [hSfwd_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (st.F ⟨4, by omega⟩).property⟩,
      hf0_val, hf4_val, hf0_dir, hf4_dir, hCard5, attachedLeaf_cap_sub3 cp hH3, hSfwd_eq.symm.subset,
      fun f hf => cp.hMidFwd ⟨0, by omega⟩ f (Finset.mem_filter.mp hf).2,
      fun f hf => cp.hMidFwd ⟨1, by omega⟩ f (Finset.mem_filter.mp hf).2,
      hIncP, attachedLeaf_cap_dir3 cp hH3, hFanA, hFanQ⟩
  exact AttachedLeafKind.cm4Deg5 lf3 rfl hfan3 (fun f hf => by
    change f ∈ cp.S_fwd at hf; rw [hSfwd_eq] at hf; exact (Finset.mem_filter.mp hf).2)

/-- Existence of the exhaustive structural classification for any attached leaf `x`. -/
theorem attachedLeaf_classify_nonempty (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (x : Fin D.m) (hx : x ∈ attachedLeafSites D) :
    Nonempty (AttachedLeafKind D x) := by
  obtain ⟨st⟩ := attachedLeaf_star_exists D hT x hx
  obtain ⟨cp⟩ := attachedLeaf_cap_exists hT st
  have hk4 := st.hk4
  have hH_ge := cp.hH_ge
  have hH_le3 := cp.hH_le3
  by_cases hk4eq : st.k = 4
  · by_cases hH2 : cp.H = 2
    · exact ⟨attachedLeaf_build_leaf4 st cp hk4eq hH2⟩
    · have hH3 : cp.H = 3 := by omega
      have hH_sum : cp.H = st.r ⟨0, by omega⟩ + st.r ⟨1, by omega⟩ := by
        have h1 := cp.hP_succ 1 (by omega); have h2 := cp.hP_succ 0 (by omega)
        rw [cp.hP0, zero_add] at h2
        have h0 : cp.H = cp.P 2 := cp.hH_def.trans (congrArg cp.P (by omega))
        rw [h0, h1, h2, zero_add]
      have hr0_ge1 := (st.hr_spec ⟨0, by omega⟩).1
      have hr1_ge1 := (st.hr_spec ⟨1, by omega⟩).1
      by_cases hr0_2 : st.r ⟨0, by omega⟩ = 2
      · exact ⟨attachedLeaf_build_cm4LeftEar hT.1 st cp hk4eq hH3 hr0_2 (by omega)⟩
      · exact ⟨attachedLeaf_build_cm4RightEar hT.1 st cp hk4eq hH3 (by omega) (by omega)⟩
  · exact ⟨attachedLeaf_build_cm4Deg5 hT.1 st cp (by omega) (by omega)⟩

/-- **Unconditional Exhaustive Classification of Any Attached Leaf (`attachedLeaf_classify`)**:
for ANY prepared strict `30`-disk cover `D` (`ResidualTarget D`) and ANY attached leaf
`x ∈ attachedLeafSites D`, constructs its exact `AttachedLeafKind D x` (`leaf4`,
`cm4LeftEar`, `cm4RightEar`, or `cm4Deg5`) with `fanDegree D x ∈ {1, 2, 3}`. -/
noncomputable def attachedLeaf_classify (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (x : Fin D.m) (hx : x ∈ attachedLeafSites D) :
    AttachedLeafKind D x :=
  Classical.choice (attachedLeaf_classify_nonempty D hT x hx)

/-! ### Full `a = 1` & Unified `a ≤ 1` `K4ExcisedComplex` Constructors -/

/-- **Unconditional `a = 1` Excised Complex Constructor (`k4ExcisedComplex_of_cover_a1`)**:
for ANY prepared strict `30`-disk cover `D` (`ResidualTarget D`) with a unique attached leaf
`x` (`attachedLeafSites D = {x}`) and ANY pad parameters `pp: PadParams`, classifies `x`
via `attachedLeaf_classify` and constructs `E: K4ExcisedComplex D (attachedLeafActiveB0 D x)`
whose blocks excise `{x}` together with all standalone single ears and quad caps, and proves
`ZeroFootprintBalance W` for EVERY block of `E` whenever `W.wL = 0, W.wR = 0` and
`PadMatchesWeights D W (attachedLeaf_classify D hT x hx).pSite (attachedLeaf_classify D hT x hx).kStart
  (attachedLeaf_classify D hT x hx).stepLen pp`. -/
noncomputable def k4ExcisedComplex_of_cover_a1
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (x : Fin D.m) (hx : x ∈ attachedLeafSites D)
    (ha1 : attachedLeafSites D = {x})
    (pp : PadParams) :
    let K := attachedLeaf_classify D hT x hx
    { E : K4ExcisedComplex D (attachedLeafActiveB0 D x) //
      E.excisedLeafSites = {x} ∧
      (∀ (W : GlobalDualWeights D), (∀ k, W.wL k = 0) → (∀ k, W.wR k = 0) →
        PadMatchesWeights D W K.pSite K.kStart K.stepLen pp →
        ∀ i, (E.blocks i).ZeroFootprintBalance W) } := by
  intro K
  have hU : D.rho < upperRadius := hT.1
  have hxInt : x ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp hx).1
  have haCount : attachedLeafCount D = 1 := by unfold attachedLeafCount; rw [ha1, Finset.card_singleton]
  let leafBlk : K4ExcisionBlock D := K.toBlock pp
  -- Choose the set `remEars ⊆ rawOOOEars D` of standalone raw ears not absorbed by `K`
  let remEars : Finset (Fin D.B) :=
    match K with
    | .cm4LeftEar lf _ _ _ _ _ => (rawOOOEars D).erase (ownerStep D 1 lf.k0)
    | .cm4RightEar lf _ _ _ _ _ => (rawOOOEars D).erase (ownerStep D 2 lf.k0)
    | .leaf4 _ _ _ => rawOOOEars D
    | .cm4Deg5 _ _ _ _ => rawOOOEars D
  have hremSub : remEars ⊆ rawOOOEars D := by
    dsimp only [remEars]; cases K <;> [exact Finset.Subset.refl _; exact Finset.erase_subset _ _;
      exact Finset.erase_subset _ _; exact Finset.Subset.refl _]
  have hleaf_step_ge2 : 2 ≤ leafBlk.stepLen := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]; cases K <;> simp [K4ExcisionBlock.stepLen, PhysicalLeaf3Step.toBlock]
  have hleaf_leaves : leafBlk.excisedLeaves = {x} := by
    dsimp only [leafBlk, AttachedLeafKind.toBlock]
    cases K with
    | leaf4 lf hx' _ => simp [K4ExcisionBlock.excisedLeaves, hx']
    | cm4LeftEar lf hx' _ _ _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
    | cm4RightEar lf hx' _ _ _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
    | cm4Deg5 lf hx' _ _ => simp [PhysicalLeaf3Step.toBlock, K4ExcisionBlock.excisedLeaves, hx']
  -- Helper: any boundary edge `j` with `x ∈ (boundaryEdgeFace D j).val` cannot belong to `earOwnedEdges D k`
  have hnot_earOwned_of_x (k : Fin D.B) (hk : k ∈ rawOOOEars D) (j : Fin D.B)
      (hxj : x ∈ (boundaryEdgeFace D j).val) : j ∉ earOwnedEdges D k := fun hj => by
    have hooo := earOwnedEdges_subset_ooo D (Finset.mem_filter.mp hk).2 hj
    have hapB := (Finset.mem_filter.mp hooo).2
    rw [boundaryEdgeFace_val D j] at hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
    rcases hxj with h | h | h
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ D.boundary.owner_boundary _)
    · exact (mem_interiorSites_iff D x).mp hxInt (h ▸ hapB)
  -- Helper: boundary edges and faces of `leafBlk` are disjoint from every `k ∈ remEars`.
  have hDisjLE_bnd (k : Fin D.B) (hk : k ∈ remEars) :
      Disjoint leafBlk.excisedBndEdges (earOwnedEdges D k) := by
    have hkRaw : k ∈ rawOOOEars D := hremSub hk
    rw [Finset.disjoint_left]; intro j hjL hjK
    cases hK : K with
    | leaf4 lf hx' _ =>
      have hjL' : j ∈ ({lf.k0, D.boundary.next lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl
      · have hfEq : lf.f2 = boundaryEdgeFace D lf.k0 :=
          boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)
        exact hnot_earOwned_of_x k hkRaw lf.k0 (by rw [← hfEq, lf.hf2_val, hx']; simp) hjK
      · have hfEq : lf.f3 = boundaryEdgeFace D (D.boundary.next lf.k0) :=
          boundaryEdgeFace_unique D (D.boundary.next lf.k0)
            (by rw [lf.hf3_val]; simp) (by rw [lf.hf3_val]; simp; right; right; rfl)
        exact hnot_earOwned_of_x k hkRaw (D.boundary.next lf.k0)
          (by rw [← hfEq, lf.hf3_val, hx']; simp) hjK
    | cm4LeftEar lf hx' hEar _ hfEar hOther =>
      have hk_ne : k ≠ ownerStep D 1 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk1Raw : ownerStep D 1 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarOwn : earOwnedEdges D (ownerStep D 1 lf.k0) = {lf.k0, ownerStep D 1 lf.k0} := by
        unfold earOwnedEdges; simp only [hnotF, hnotB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          show ownerPrev D (ownerStep D 1 lf.k0) = lf.k0 from ownerPrev_ownerNext D lf.k0]
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · -- `boundaryEdgeFace D (ownerStep D 2 lf.k0) ∈ lf.faces` and `≠ boundaryEdgeFace D (ownerStep D 1 lf.k0)`.
        have hmDir : (D.boundary.owner (ownerStep D 2 lf.k0), D.boundary.owner (ownerStep D 3 lf.k0)) ∈
            directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
        obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
        obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
        have hgEq : g = boundaryEdgeFace D (ownerStep D 2 lf.k0) :=
          boundaryEdgeFace_unique D (ownerStep D 2 lf.k0) hga hgb
        have hgNe : g ≠ boundaryEdgeFace D (ownerStep D 1 lf.k0) := fun hEq => by
          have hval := rawOOOEars_face_val D hEar.1
          rw [boundaryPrev_eq_ownerPrev,
            show ownerPrev D (ownerStep D 1 lf.k0) = lf.k0 from ownerPrev_ownerNext D lf.k0] at hval
          have hm3 : D.boundary.owner (ownerStep D 3 lf.k0) ∈ (boundaryEdgeFace D (ownerStep D 1 lf.k0)).val := by
            rw [← hEq]; exact hgb
          rw [hval] at hm3
          have h7 := seven_le_boundary D
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm3
          rcases hm3 with h | h | h
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 0 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 1 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 3 lf.k0 = ownerStep D 2 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
        exact hnot_earOwned_of_x k hkRaw (ownerStep D 2 lf.k0) (hgEq ▸ hOther g hgF hgNe) hjK
    | cm4RightEar lf hx' hEar _ hfEar hOther =>
      have hk_ne : k ≠ ownerStep D 2 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk2Raw : ownerStep D 2 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarOwn : earOwnedEdges D (ownerStep D 2 lf.k0) = {ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} := by
        unfold earOwnedEdges; simp only [hnotF, hnotB, ↓reduceIte, boundaryPrev_eq_ownerPrev,
          show ownerPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 from ownerPrev_ownerNext D _]
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjL'
      rcases hjL' with rfl | rfl | rfl
      · have hmDir : (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 1 lf.k0)) ∈
            directedBoundaryOf D lf.faces := by rw [lf.hDir]; simp
        obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
        obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
        have hgEq : g = boundaryEdgeFace D lf.k0 := boundaryEdgeFace_unique D lf.k0 hga hgb
        have hgNe : g ≠ boundaryEdgeFace D (ownerStep D 2 lf.k0) := fun hEq => by
          have hval := rawOOOEars_face_val D hEar.1
          rw [boundaryPrev_eq_ownerPrev,
            show ownerPrev D (ownerStep D 2 lf.k0) = ownerStep D 1 lf.k0 from ownerPrev_ownerNext D _] at hval
          have hm0 : D.boundary.owner lf.k0 ∈ (boundaryEdgeFace D (ownerStep D 2 lf.k0)).val := by
            rw [← hEq]; exact hga
          rw [hval] at hm0
          have h7 := seven_le_boundary D
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
          rcases hm0 with h | h | h
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 1 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 2 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
          · have h1 : ownerStep D 0 lf.k0 = ownerStep D 3 lf.k0 := D.owner_injective h
            rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h1
            exact absurd ((DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D lf.k0 (by omega) (by omega)).mp h1) (by omega)
        exact hnot_earOwned_of_x k hkRaw lf.k0 (hgEq ▸ hOther g hgF hgNe) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
      · exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm)
          (by rw [hEarOwn]; simp) hjK
    | cm4Deg5 lf hx' _ hAllX =>
      have hjL' : j ∈ ({lf.k0, ownerStep D 1 lf.k0, ownerStep D 2 lf.k0} : Finset (Fin D.B)) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedBndEdges] using hjL
      have hmDir : (D.boundary.owner j, D.boundary.owner (D.boundary.next j)) ∈ directedBoundaryOf D lf.faces := by
        rw [lf.hDir]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjL' ⊢
        rcases hjL' with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
      obtain ⟨g, hgF, hgE⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hmDir).1
      obtain ⟨_, _, hga, hgb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g hgE
      have hgEq : g = boundaryEdgeFace D j := boundaryEdgeFace_unique D j hga hgb
      exact hnot_earOwned_of_x k hkRaw j (hgEq ▸ hAllX g hgF) hjK
  have hDisjLE_faces (k : Fin D.B) (hk : k ∈ remEars) :
      Disjoint leafBlk.excisedFaces (earQuadBlockOf D k (Finset.mem_filter.mp (hremSub hk)).2).excisedFaces := by
    have hkRaw : k ∈ rawOOOEars D := hremSub hk
    rw [Finset.disjoint_left]; intro f hfL hfK
    obtain ⟨⟨j, hjF⟩, hjOwn⟩ := earQuadBlockOf_faces_owned_edges D (Finset.mem_filter.mp hkRaw).2 hfK
    have hjK : j ∈ earOwnedEdges D k := hjOwn j hjF
    have hnotX : x ∉ f.val := fun hxF => hnot_earOwned_of_x k hkRaw j (hjF ▸ hxF) hjK
    cases hK : K with
    | leaf4 lf hx' _ =>
      have hfL' : f ∈ ({lf.f1, lf.f2, lf.f3, lf.f4} : Finset D.Face) := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.excisedFaces] using hfL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfL'
      rcases hfL' with rfl | rfl | rfl | rfl
      · exact hnotX (by rw [lf.hf1_val, hx']; simp)
      · exact hnotX (by rw [lf.hf2_val, hx']; simp)
      · exact hnotX (by rw [lf.hf3_val, hx']; simp)
      · exact hnotX (by rw [lf.hf4_val, hx']; simp)
    | cm4LeftEar lf hx' hEar _ _ hOther =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      have hfEq : f = boundaryEdgeFace D (ownerStep D 1 lf.k0) := by
        by_contra hne; exact hnotX (hOther f hfL' hne)
      have hk_ne : k ≠ ownerStep D 1 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk1Raw : ownerStep D 1 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 1 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarBlkEq : boundaryEdgeFace D (ownerStep D 1 lf.k0) ∈
          (earQuadBlockOf D (ownerStep D 1 lf.k0) hEar.1).excisedFaces := by
        unfold earQuadBlockOf; simp [hnotF, hnotB, K4ExcisionBlock.excisedFaces]
      have hj1 : j ∈ earOwnedEdges D (ownerStep D 1 lf.k0) :=
        (earQuadBlockOf_faces_owned_edges D hEar.1 hEarBlkEq).2 j (hfEq.symm.trans hjF)
      exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk1Raw hkRaw hk_ne.symm) hj1 hjK
    | cm4RightEar lf hx' hEar _ _ hOther =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      have hfEq : f = boundaryEdgeFace D (ownerStep D 2 lf.k0) := by
        by_contra hne; exact hnotX (hOther f hfL' hne)
      have hk_ne : k ≠ ownerStep D 2 lf.k0 := by
        have : k ∈ (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simpa [remEars, hK] using hk
        exact (Finset.mem_erase.mp this).1
      have hk2Raw : ownerStep D 2 lf.k0 ∈ rawOOOEars D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar.1⟩
      have hnotF : ¬ isForwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inl h)
      have hnotB : ¬ isBackwardQuadCap D (ownerStep D 2 lf.k0) := fun h => hEar.2 (Or.inr h)
      have hEarBlkEq : boundaryEdgeFace D (ownerStep D 2 lf.k0) ∈
          (earQuadBlockOf D (ownerStep D 2 lf.k0) hEar.1).excisedFaces := by
        unfold earQuadBlockOf; simp [hnotF, hnotB, K4ExcisionBlock.excisedFaces]
      have hj2 : j ∈ earOwnedEdges D (ownerStep D 2 lf.k0) :=
        (earQuadBlockOf_faces_owned_edges D hEar.1 hEarBlkEq).2 j (hfEq.symm.trans hjF)
      exact Finset.disjoint_left.mp (earOwnedEdges_pairwiseDisjoint D hk2Raw hkRaw hk_ne.symm) hj2 hjK
    | cm4Deg5 lf hx' _ hAllX =>
      have hfL' : f ∈ lf.faces := by
        simpa [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock,
          K4ExcisionBlock.excisedFaces] using hfL
      exact hnotX (hAllX f hfL')
  -- Assemble `S_blk:= insert leafBlk (earBlks ∪ ordBlks)` and invoke `excisedComplex_of_block_partition`.
  let earBlks : Finset (K4ExcisionBlock D) :=
    remEars.attach.image (fun k => earQuadBlockOf D k.val (Finset.mem_filter.mp (hremSub k.property)).2)
  let earOwned : Finset (Fin D.B) := remEars.biUnion (earOwnedEdges D)
  let owned : Finset (Fin D.B) := leafBlk.excisedBndEdges ∪ earOwned
  let ordBlks : Finset (K4ExcisionBlock D) :=
    (Finset.univ \ owned).image K4ExcisionBlock.ordinary
  let S_blk : Finset (K4ExcisionBlock D) := insert leafBlk (earBlks ∪ ordBlks)
  have hear_leaves (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : b.excisedLeaves = ∅ := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb; unfold earQuadBlockOf; split_ifs <;> rfl
  have hord_leaves (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.excisedLeaves = ∅ := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hleaf_notIn : leafBlk ∉ earBlks ∪ ordBlks := by
    intro hm
    have hemp : leafBlk.excisedLeaves = ∅ := by
      rcases Finset.mem_union.mp hm with h1 | h1
      · exact hear_leaves _ h1
      · exact hord_leaves _ h1
    rw [hleaf_leaves] at hemp; exact Finset.singleton_ne_empty x hemp
  have hear_stepLen (b : K4ExcisionBlock D) (hb : b ∈ earBlks) : 2 ≤ b.stepLen := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    unfold earQuadBlockOf; split_ifs <;> simp [K4ExcisionBlock.stepLen]
  have hord_stepLen (b : K4ExcisionBlock D) (hb : b ∈ ordBlks) : b.stepLen = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb; rfl
  have hDisjEO : Disjoint earBlks ordBlks := by
    rw [Finset.disjoint_left]; intro b hb1 hb2
    have h1 := hear_stepLen b hb1; have h2 := hord_stepLen b hb2; omega
  have hear_inj : Function.Injective
      (fun k : ↥remEars => earQuadBlockOf D k.val (Finset.mem_filter.mp (hremSub k.property)).2) := by
    intro k1 k2 hEq; by_contra hne
    have hval : k1.val ≠ k2.val := fun h => hne (Subtype.ext h)
    have hdisj := earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property) hval
    have heqEdges : earOwnedEdges D k1.val = earOwnedEdges D k2.val := by
      rw [← earQuadBlockOf_bndEdges D k1.val (Finset.mem_filter.mp (hremSub k1.property)).2,
          ← earQuadBlockOf_bndEdges D k2.val (Finset.mem_filter.mp (hremSub k2.property)).2]
      exact congrArg K4ExcisionBlock.excisedBndEdges hEq
    have hc := earOwnedEdges_card D k1.val
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (earOwnedEdges D k1.val).card by split_ifs at hc <;> omega)
    exact Finset.disjoint_left.mp hdisj hj (heqEdges ▸ hj)
  have hord_inj : Function.Injective (K4ExcisionBlock.ordinary (D := D)) := fun _ _ h => by injection h
  have hDisj_leaf_earOwned : Disjoint leafBlk.excisedBndEdges earOwned :=
    Finset.disjoint_left.mpr fun j hjL hjU => by
      obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hjU
      exact Finset.disjoint_left.mp (hDisjLE_bnd k hk) hjL hjk
  -- Exact cardinality `S_blk.card = attachedLeafActiveB0 D x` across all 4 branches.
  have hS_card : S_blk.card = attachedLeafActiveB0 D x := by
    rw [Finset.card_insert_of_notMem hleaf_notIn, Finset.card_union_of_disjoint hDisjEO,
      Finset.card_image_of_injective _ hear_inj, Finset.card_attach,
      Finset.card_image_of_injective _ hord_inj]
    have hownedCard : owned.card = leafBlk.stepLen + earOwned.card := by
      rw [Finset.card_union_of_disjoint hDisj_leaf_earOwned, block_excisedBndEdges_card leafBlk]
    have hownedLe : owned.card ≤ D.B := by
      have := Finset.card_le_univ owned; rwa [Fintype.card_fin] at this
    have hsdiff : (Finset.univ \ owned).card = D.B - owned.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ owned)
      simp only [Finset.card_univ, Fintype.card_fin] at h; omega
    have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
      ext k; simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
      constructor
      · intro hr; by_cases hq : isQuadCap D k; exact Or.inr hq; exact Or.inl ⟨hr, hq⟩
      · rintro (⟨hr, _⟩ | (hF | hB)); exact hr; exact hF.1; exact hB.1
    have hdisjSQ : Disjoint (singleEarIndices D) (quadCapIndices D) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2.2 (Finset.mem_filter.mp hk2).2
    have hrawCard : (rawOOOEars D).card = singleEarCount D + quadCapCount D := by
      rw [hsplit, Finset.card_union_of_disjoint hdisjSQ]; rfl
    have hallOwnedCard : ((rawOOOEars D).biUnion (earOwnedEdges D)).card =
        2 * singleEarCount D + 3 * quadCapCount D := by
      rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D),
        Finset.sum_congr rfl fun k _ => earOwnedEdges_card D k,
        hsplit, Finset.sum_union hdisjSQ]
      have h1 : (∑ k ∈ singleEarIndices D, if isQuadCap D k then 3 else 2) = 2 * singleEarCount D := by
        calc _ = ∑ _k ∈ singleEarIndices D, 2 :=
                Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_filter.mp hk).2.2
          _ = 2 * singleEarCount D := by simp [singleEarCount, mul_comm]
      have h2 : (∑ k ∈ quadCapIndices D, if isQuadCap D k then 3 else 2) = 3 * quadCapCount D := by
        calc _ = ∑ _k ∈ quadCapIndices D, 3 :=
                Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_filter.mp hk).2
          _ = 3 * quadCapCount D := by simp [quadCapCount, mul_comm]
      rw [h1, h2]
    have hEraseOwned {kE : Fin D.B} (hSE : isSingleEar D kE) :
        ((rawOOOEars D).erase kE).card + 1 = singleEarCount D + quadCapCount D ∧
        (((rawOOOEars D).erase kE).biUnion (earOwnedEdges D)).card + 2 =
          2 * singleEarCount D + 3 * quadCapCount D := by
      have hkMem : kE ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSE.1⟩
      have h1 : ((rawOOOEars D).erase kE).card + 1 = (rawOOOEars D).card :=
        Finset.card_erase_add_one hkMem
      have hdisjE : Disjoint (earOwnedEdges D kE)
          (((rawOOOEars D).erase kE).biUnion (earOwnedEdges D)) :=
        Finset.disjoint_left.mpr fun j hjE hjU => by
          obtain ⟨k', hk', hjk'⟩ := Finset.mem_biUnion.mp hjU
          exact Finset.disjoint_left.mp
            (earOwnedEdges_pairwiseDisjoint D hkMem (Finset.mem_of_mem_erase hk')
              (Finset.ne_of_mem_erase hk').symm) hjE hjk'
      have hunionE : (rawOOOEars D).biUnion (earOwnedEdges D) =
          earOwnedEdges D kE ∪ ((rawOOOEars D).erase kE).biUnion (earOwnedEdges D) := by
        conv_lhs => rw [← Finset.insert_erase hkMem, Finset.biUnion_insert]
      have hcE : (earOwnedEdges D kE).card = 2 := by
        rw [earOwnedEdges_card D kE, ite_eq_right hSE.2]
      have h2 := congrArg Finset.card hunionE
      rw [Finset.card_union_of_disjoint hdisjE, hcE, hallOwnedCard] at h2
      exact ⟨by omega, by omega⟩
    rw [hsdiff, hownedCard]
    unfold attachedLeafActiveB0 activeBoundaryCount
    rw [haCount]
    cases hK : K with
    | leaf4 lf _ hfan =>
      have hstep : leafBlk.stepLen = 2 := by simp [leafBlk, hK, AttachedLeafKind.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
      have hEO : earOwned.card = 2 * singleEarCount D + 3 * quadCapCount D := by
        dsimp only [earOwned]; rw [hrem, hallOwnedCard]
      rw [hstep, hrem, hrawCard, hEO, hfan]; simp; omega
    | cm4LeftEar lf _ hSE hfan _ _ =>
      have hstep : leafBlk.stepLen = 3 := by
        simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = (rawOOOEars D).erase (ownerStep D 1 lf.k0) := by simp [remEars, hK]
      obtain ⟨hrc, hEO⟩ := hEraseOwned hSE
      have hEO' : earOwned.card + 2 = 2 * singleEarCount D + 3 * quadCapCount D := by
        dsimp only [earOwned]; rwa [hrem]
      rw [hstep, hrem, hfan]; simp; omega
    | cm4RightEar lf _ hSE hfan _ _ =>
      have hstep : leafBlk.stepLen = 3 := by
        simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = (rawOOOEars D).erase (ownerStep D 2 lf.k0) := by simp [remEars, hK]
      obtain ⟨hrc, hEO⟩ := hEraseOwned hSE
      have hEO' : earOwned.card + 2 = 2 * singleEarCount D + 3 * quadCapCount D := by
        dsimp only [earOwned]; rwa [hrem]
      rw [hstep, hrem, hfan]; simp; omega
    | cm4Deg5 lf _ hfan _ =>
      have hstep : leafBlk.stepLen = 3 := by
        simp [leafBlk, hK, AttachedLeafKind.toBlock, PhysicalLeaf3Step.toBlock, K4ExcisionBlock.stepLen]
      have hrem : remEars = rawOOOEars D := by simp [remEars, hK]
      have hEO : earOwned.card = 2 * singleEarCount D + 3 * quadCapCount D := by
        dsimp only [earOwned]; rw [hrem, hallOwnedCard]
      rw [hstep, hrem, hrawCard, hEO, hfan]; simp; omega
  have hDisjBnd : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedBndEdges := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1 <;> rcases Finset.mem_insert.mp hb2 with rfl | h2
    · exact (hne rfl).elim
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges]; exact hDisjLE_bnd k2.val k2.property
      · obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2'
        rw [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_sdiff.mp hj2).2 (Finset.mem_union_left _ hm)
    · rcases Finset.mem_union.mp h1 with h1' | h1'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'
        rw [earQuadBlockOf_bndEdges]; exact (hDisjLE_bnd k1.val k1.property).symm
      · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1'
        rw [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
        exact fun hm => (Finset.mem_sdiff.mp hj1).2 (Finset.mem_union_left _ hm)
    · rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, earQuadBlockOf_bndEdges]
        exact earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property)
          (fun h => hne (by cases Subtype.ext h; rfl))
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_sdiff.mp hj2).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k1.val, k1.property, hm⟩))
      · obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [earQuadBlockOf_bndEdges, K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton_left]
        exact fun hm => (Finset.mem_sdiff.mp hj1).2
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k2.val, k2.property, hm⟩))
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'
        simp only [K4ExcisionBlock.excisedBndEdges, Finset.disjoint_singleton]
        exact fun h => hne (by rw [h])
  have hCovBnd : S_blk.biUnion K4ExcisionBlock.excisedBndEdges = Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hjL : j ∈ leafBlk.excisedBndEdges
    · exact ⟨leafBlk, Finset.mem_insert_self _ _, hjL⟩
    · by_cases hjE : j ∈ earOwned
      · obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hjE
        refine ⟨earQuadBlockOf D k (Finset.mem_filter.mp (hremSub hk)).2,
          Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩)), ?_⟩
        rwa [earQuadBlockOf_bndEdges]
      · refine ⟨K4ExcisionBlock.ordinary j,
          Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by
              simp [owned, hjL, hjE]⟩, rfl⟩)), by simp [K4ExcisionBlock.excisedBndEdges]⟩
  have hDisjFaces : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedFaces := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1 <;> rcases Finset.mem_insert.mp hb2 with rfl | h2
    · exact (hne rfl).elim
    · rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'; exact hDisjLE_faces k2.val k2.property
      · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'; simp [K4ExcisionBlock.excisedFaces]
    · rcases Finset.mem_union.mp h1 with h1' | h1'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'; exact (hDisjLE_faces k1.val k1.property).symm
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
    · rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp h1'
        obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp h2'
        rw [Finset.disjoint_left]; intro f hf1 hf2
        obtain ⟨⟨j, hj⟩, hown1⟩ := earQuadBlockOf_faces_owned_edges D
          (Finset.mem_filter.mp (hremSub k1.property)).2 hf1
        have hown2 := (earQuadBlockOf_faces_owned_edges D
          (Finset.mem_filter.mp (hremSub k2.property)).2 hf2).2 j hj
        exact Finset.disjoint_left.mp
          (earOwnedEdges_pairwiseDisjoint D (hremSub k1.property) (hremSub k2.property)
            (fun h => hne (by cases Subtype.ext h; rfl)))
          (hown1 j hj) hown2
      · obtain ⟨j2, _, rfl⟩ := Finset.mem_image.mp h2'; simp [K4ExcisionBlock.excisedFaces]
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
      · obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1'; simp [K4ExcisionBlock.excisedFaces]
  have hDisjLeaves : (↑S_blk : Set (K4ExcisionBlock D)).PairwiseDisjoint K4ExcisionBlock.excisedLeaves := by
    intro b1 hb1 b2 hb2 hne
    dsimp only [Function.onFun]
    rcases Finset.mem_insert.mp hb1 with rfl | h1
    · have hemp : b2.excisedLeaves = ∅ := by
        rcases Finset.mem_insert.mp hb2 with rfl | h2
        · exact (hne rfl).elim
        · rcases Finset.mem_union.mp h2 with h2' | h2'
          · exact hear_leaves _ h2'
          · exact hord_leaves _ h2'
      rw [hemp]; exact Finset.disjoint_empty_right _
    · have hemp : b1.excisedLeaves = ∅ := by
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · exact hear_leaves _ h1'
        · exact hord_leaves _ h1'
      rw [hemp]; exact Finset.disjoint_empty_left _
  obtain ⟨E0, hMem, hImg⟩ := excisedComplex_of_block_partition D S_blk hDisjBnd hCovBnd hDisjFaces hDisjLeaves
  let E : K4ExcisedComplex D (attachedLeafActiveB0 D x) := castExcisedComplex hS_card E0
  refine ⟨E, ?_, fun W hwL hwR hPad i => ?_⟩
  · ext v
    simp only [K4ExcisedComplex.excisedLeafSites, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      rw [castExcisedComplex_blocks] at hi
      rcases Finset.mem_insert.mp (hMem (i.cast hS_card.symm)) with hEq | hRest
      · rw [hEq, hleaf_leaves] at hi; exact Finset.mem_singleton.mp hi
      · have hemp : (E0.blocks (i.cast hS_card.symm)).excisedLeaves = ∅ := by
          rcases Finset.mem_union.mp hRest with h1 | h1
          · exact hear_leaves _ h1
          · exact hord_leaves _ h1
        rw [hemp] at hi; exact (Finset.notMem_empty v hi).elim
    · rintro rfl
      have hleafImg : leafBlk ∈ Finset.univ.image E0.blocks := by
        rw [hImg]; exact Finset.mem_insert_self _ _
      obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hleafImg
      refine ⟨i0.cast hS_card, ?_⟩
      rw [castExcisedComplex_blocks, Fin.cast_cast, Fin.cast_eq_self, hi0, hleaf_leaves]
      exact Finset.mem_singleton_self v
  · rw [castExcisedComplex_blocks]
    rcases Finset.mem_insert.mp (hMem (i.cast hS_card.symm)) with hEq | hRest
    · rw [hEq]
      exact K.toBlock_zeroFootprintBalance hU W pp hwL hwR hPad
    · rcases Finset.mem_union.mp hRest with h1 | h1
      · obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp h1
        rw [← hEq]
        exact earQuadBlockOf_zeroFootprintBalance D hU hwL hwR k.val
          (Finset.mem_filter.mp (hremSub k.property)).2
      · obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp h1
        rw [← hEq]
        exact K4ExcisionBlock.zeroFootprintBalance_ordinary hwL hwR j

/-- **Unified `K4ExcisedComplex D cert.B0` + `ZeroFootprintBalance` Constructor (`a ≤ 1`)**:
unifies ALL active `K4` cell regimes (`a ∈ {0, 1}`, all `e_1`, all `e_2`, both standard/complement
and `.v4fCm4` leaf-cut slices):
- When `attachedLeafCount D = 0`: unconditionally builds `E: K4ExcisedComplex D cert.B0`
  (requiring ONLY `cert.B0 = activeBoundaryCount D`, with `excisedLeafSites = ∅` and no pad-matching hypothesis!) and proves `ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)`
  for EVERY `prices`.
- When `attachedLeafCount D = 1` (with unique leaf `x ∈ attachedLeafSites D`): builds
  `E: K4ExcisedComplex D cert.B0` using `k4ExcisedComplex_of_cover_a1` (for any `cert.B0 =
  attachedLeafActiveB0 D x` — automatically matching BOTH standard `leaf4` and `.v4fCm4`
  `singleEarCount ∈ {cert.e1, cert.e1 + 1}`!) and proves `ZeroFootprintBalance` whenever `pp`
  matches `buildK4GlobalDualWeights D cert prices` on the unique leaf pad. -/
noncomputable def k4ExcisedComplex_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (cert : K4SliceCert)
    (haLe : attachedLeafCount D ≤ 1)
    (hB0 : (attachedLeafCount D = 0 → cert.B0 = activeBoundaryCount D) ∧
           (∀ x (_hx : x ∈ attachedLeafSites D), cert.B0 = attachedLeafActiveB0 D x))
    (pp : PadParams) :
    { E : K4ExcisedComplex D cert.B0 //
      E.excisedLeafSites = attachedLeafSites D ∧
      (∀ (prices : K4DualPriceData D cert),
        (∀ x (hx : x ∈ attachedLeafSites D),
          let K := attachedLeaf_classify D hT x hx
          PadMatchesWeights D (buildK4GlobalDualWeights D cert prices) K.pSite K.kStart K.stepLen pp) →
        ∀ i : Fin cert.B0,
          (E.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)) } := by
  by_cases ha0 : attachedLeafCount D = 0
  · obtain ⟨E, hLEmp, hBal⟩ := k4ExcisedComplex_of_cover_a0 D hT.1 ha0 cert (hB0.1 ha0)
    have hLeafEmp : attachedLeafSites D = ∅ := Finset.card_eq_zero.mp ha0
    refine ⟨E, ?_, fun prices _ i => hBal prices i⟩
    rw [hLeafEmp]; unfold K4ExcisedComplex.excisedLeafSites
    ext v; simp [hLEmp]
  · have ha1_card : (attachedLeafSites D).card = 1 := by unfold attachedLeafCount at haLe ha0; omega
    let x := (Finset.card_eq_one.mp ha1_card).choose
    have hxEq : attachedLeafSites D = {x} := (Finset.card_eq_one.mp ha1_card).choose_spec
    have hxMem : x ∈ attachedLeafSites D := hxEq ▸ Finset.mem_singleton_self x
    obtain ⟨E0, hL0, hBal0⟩ := k4ExcisedComplex_of_cover_a1 D hT x hxMem hxEq pp
    have hB0_eq : attachedLeafActiveB0 D x = cert.B0 := (hB0.2 x hxMem).symm
    let E : K4ExcisedComplex D cert.B0 := castExcisedComplex hB0_eq E0
    refine ⟨E, ?_, fun prices hPad i => ?_⟩
    · rw [hxEq, ← hL0]
      ext v
      simp only [K4ExcisedComplex.excisedLeafSites, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩; rw [castExcisedComplex_blocks] at hi; exact ⟨i.cast hB0_eq.symm, hi⟩
      · rintro ⟨i, hi⟩; refine ⟨i.cast hB0_eq, ?_⟩
        rw [castExcisedComplex_blocks, Fin.cast_cast, Fin.cast_eq_self]; exact hi
    · rw [castExcisedComplex_blocks]
      exact hBal0 (buildK4GlobalDualWeights D cert prices)
        (buildK4GlobalDualWeights_wL D cert prices)
        (buildK4GlobalDualWeights_wR D cert prices)
        (hPad x hxMem) _

/-! ## Section 5: Direct Central-Triangulation Extraction from Raw `D` + `CoreBlockCover D` -/

/-- **Unconditional Central-Triangulation Extraction from Raw `D` + `CoreBlockCover D`**:
directly extracts `(deepMap, centralTriFaces)` on `D` satisfying BOTH:
1. `hCentral` (positively oriented actual faces for `k5Leaf_forwardK1Match_of_cover`),
2. `hCentralCover` (exact bijective coverage of `centralFaces D` for `candLeaf_forward_excluded_of_cover`),
3. `centralTriFaces.size + shellCount D + 2 = 2 * (shellCount D + deepCount D)`. -/
noncomputable def extractCentralTriangulation_of_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D) :
    { pair : (Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D}) × Array TriFace //
      let P := extractCentralPatchData D hT hCore
      let rot := (supIdx P ⟨P.size - 1, by
        have := centralPatch_size_pos D hT P; omega⟩).val
      let vK1 := k1VertexEquiv D P pair.1 rot
      pair.2.size + shellCount D + 2 = 2 * (shellCount D + deepCount D) ∧
      (∀ f ∈ pair.2.toList,
        ∀ (ha : D.B + f.1 < D.m) (hb : D.B + f.2.1 < D.m) (hc : D.B + f.2.2 < D.m),
          ∃ df : D.Face,
            vK1 ⟨D.B + f.1, ha⟩ ∈ df.val ∧
            vK1 ⟨D.B + f.2.1, hb⟩ ∈ df.val ∧
            vK1 ⟨D.B + f.2.2, hc⟩ ∈ df.val ∧
            0 ≤ orient (D.center (vK1 ⟨D.B + f.1, ha⟩))
                       (D.center (vK1 ⟨D.B + f.2.1, hb⟩))
                       (D.center (vK1 ⟨D.B + f.2.2, hc⟩))) ∧
      (∀ df ∈ centralFaces D,
        ∃ g ∈ pair.2.toList,
          ∃ (ha : D.B + g.1 < D.m) (hb : D.B + g.2.1 < D.m) (hc : D.B + g.2.2 < D.m),
            df.val = {vK1 ⟨D.B + g.1, ha⟩, vK1 ⟨D.B + g.2.1, hb⟩, vK1 ⟨D.B + g.2.2, hc⟩}) } := by
  let P := extractCentralPatchData D hT hCore
  let rot := (supIdx P ⟨P.size - 1, by have := centralPatch_size_pos D hT P; omega⟩).val
  let deepMap : Fin (deepCount D) ≃ {v : Fin D.m // v ∈ DeepSites D} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let vK1 := k1VertexEquiv D P deepMap rot
  have hvInt_ge_B (v : Fin D.m) (hv : v ∈ D.interiorSites) : D.B ≤ (vK1.symm v).val := by
    by_contra hlt; push Not at hlt
    have hvEq : v = vK1 (vK1.symm v) := (vK1.apply_symm_apply v).symm
    have hbd := k1VertexEquiv_bound D P deepMap rot ⟨(vK1.symm v).val, hlt⟩ (vK1.symm v).isLt
    have hmemB : v ∈ BoundarySites D := by
      rw [hvEq, show vK1 (vK1.symm v) = vK1 ⟨(vK1.symm v).val, (vK1.symm v).isLt⟩ from rfl, hbd]
      exact D.boundary.owner_boundary _
    exact (mem_interiorSites_iff D v).mp hv hmemB
  let faceToTri (df : D.Face) : TriFace :=
    ((vK1.symm (positiveTriangle df).a).val - D.B,
     (vK1.symm (positiveTriangle df).b).val - D.B,
     (vK1.symm (positiveTriangle df).c).val - D.B)
  let centralTriFaces : Array TriFace := ((centralFaces D).toList.map faceToTri).toArray
  have hTriSize : centralTriFaces.size + shellCount D + 2 = 2 * (shellCount D + deepCount D) := by
    have hsize : centralTriFaces.size = (centralFaces D).card := by simp [centralTriFaces]
    rw [hsize]
    exact centralFaces_card_eq D hT hCore P
  have hRec (df : D.Face) (hdf : df ∈ centralFaces D) :
      let g := faceToTri df
      let t := positiveTriangle df
      D.B + g.1 = (vK1.symm t.a).val ∧
      D.B + g.2.1 = (vK1.symm t.b).val ∧
      D.B + g.2.2 = (vK1.symm t.c).val ∧
      t.a ∈ df.val ∧ t.b ∈ df.val ∧ t.c ∈ df.val := by
    have hsub : df.val ⊆ D.interiorSites := (Finset.mem_filter.mp hdf).2
    have hv := positiveTriangle_vertices df
    have haM : (positiveTriangle df).a ∈ df.val := by rw [← hv]; change _ ∈ ({_, _, _} : Finset _); simp
    have hbM : (positiveTriangle df).b ∈ df.val := by rw [← hv]; change _ ∈ ({_, _, _} : Finset _); simp
    have hcM : (positiveTriangle df).c ∈ df.val := by rw [← hv]; change _ ∈ ({_, _, _} : Finset _); simp
    have hga := hvInt_ge_B _ (hsub haM)
    have hgb := hvInt_ge_B _ (hsub hbM)
    have hgc := hvInt_ge_B _ (hsub hcM)
    exact ⟨by dsimp [faceToTri]; omega, by dsimp [faceToTri]; omega,
      by dsimp [faceToTri]; omega, haM, hbM, hcM⟩
  refine ⟨(deepMap, centralTriFaces), hTriSize, ?_, ?_⟩
  · intro f hf ha hb hc
    have hf' : f ∈ (centralFaces D).toList.map faceToTri := by simpa [centralTriFaces] using hf
    obtain ⟨df, hdf, rfl⟩ := List.mem_map.mp hf'
    have hdf' : df ∈ centralFaces D := Finset.mem_toList.mp hdf
    obtain ⟨h1, h2, h3, haM, hbM, hcM⟩ := hRec df hdf'
    let t := positiveTriangle df
    have hA : vK1 ⟨D.B + (faceToTri df).1, ha⟩ = t.a := by
      have : (⟨D.B + (faceToTri df).1, ha⟩ : Fin D.m) = vK1.symm t.a := Fin.ext h1
      rw [this, vK1.apply_symm_apply]
    have hB : vK1 ⟨D.B + (faceToTri df).2.1, hb⟩ = t.b := by
      have : (⟨D.B + (faceToTri df).2.1, hb⟩ : Fin D.m) = vK1.symm t.b := Fin.ext h2
      rw [this, vK1.apply_symm_apply]
    have hC : vK1 ⟨D.B + (faceToTri df).2.2, hc⟩ = t.c := by
      have : (⟨D.B + (faceToTri df).2.2, hc⟩ : Fin D.m) = vK1.symm t.c := Fin.ext h3
      rw [this, vK1.apply_symm_apply]
    refine ⟨df, hA.symm ▸ haM, hB.symm ▸ hbM, hC.symm ▸ hcM, ?_⟩
    rw [hA, hB, hC]
    exact (positiveTriangle_positive D.normalizedCover df).le
  · intro df hdf
    obtain ⟨h1, h2, h3, _, _, _⟩ := hRec df hdf
    let t := positiveTriangle df
    have hgMem : faceToTri df ∈ centralTriFaces.toList := by
      simpa [centralTriFaces] using List.mem_map.mpr ⟨df, Finset.mem_toList.mpr hdf, rfl⟩
    have ha : D.B + (faceToTri df).1 < D.m := h1 ▸ (vK1.symm t.a).isLt
    have hb : D.B + (faceToTri df).2.1 < D.m := h2 ▸ (vK1.symm t.b).isLt
    have hc : D.B + (faceToTri df).2.2 < D.m := h3 ▸ (vK1.symm t.c).isLt
    have hA : vK1 ⟨D.B + (faceToTri df).1, ha⟩ = t.a := by
      have : (⟨D.B + (faceToTri df).1, ha⟩ : Fin D.m) = vK1.symm t.a := Fin.ext h1
      rw [this, vK1.apply_symm_apply]
    have hB : vK1 ⟨D.B + (faceToTri df).2.1, hb⟩ = t.b := by
      have : (⟨D.B + (faceToTri df).2.1, hb⟩ : Fin D.m) = vK1.symm t.b := Fin.ext h2
      rw [this, vK1.apply_symm_apply]
    have hC : vK1 ⟨D.B + (faceToTri df).2.2, hc⟩ = t.c := by
      have : (⟨D.B + (faceToTri df).2.2, hc⟩ : Fin D.m) = vK1.symm t.c := Fin.ext h3
      rw [this, vK1.apply_symm_apply]
    refine ⟨faceToTri df, hgMem, ha, hb, hc, ?_⟩
    rw [hA, hB, hC]
    exact (positiveTriangle_vertices df).symm

/-- **End-to-End Clean-Boundary `K5` Forward Triangulation Match from Raw `D` Alone**:
combines `coreBlockCover_of_cover` and `extractCentralTriangulation_of_cover` with
`Frontend.SkeletonForward.k5Leaf_forwardK1Match_of_cover`, eliminating `CoreBlockCover D`,
`deepMap`, `centralTriFaces`, and `hCentral` completely. -/
theorem k5Leaf_forwardK1Match_of_clean_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    {entryFaces : Array TriFace} {shift : Nat} {mirror : Bool}
    {isoMap isoInv : Array Nat}
    (hIso :
      let hCore := coreBlockCover_of_cover D hT ha0
      let ext := extractCentralTriangulation_of_cover D hT hCore
      checkK1FaceIso D.m D.B
        (k1FullFaces D.B (shellCount D) ext.val.2
          (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))
        entryFaces shift mirror isoMap isoInv = true) :
    let hCore := coreBlockCover_of_cover D hT ha0
    let ext := extractCentralTriangulation_of_cover D hT hCore
    let k1F := k1FullFaces D.B (shellCount D) ext.val.2
      (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore)))
    Nonempty (ForwardK1TriangulationMatch D D.m D.B k1F) ∧
    ∃ e : Fin D.m ≃ Fin D.m,
      (∀ j : Fin D.m, j.val < D.B →
        (e j).val = if mirror then (shift % D.B + D.B - j.val % D.B) % D.B
                    else (shift + j.val) % D.B) ∧
      ∀ f ∈ k1F.toList,
        canonFace (isoMap.getD f.1 D.m, isoMap.getD f.2.1 D.m, isoMap.getD f.2.2 D.m) false ∈
          entryFaces.toList.map (fun g => canonFace g mirror) := by
  let hCore := coreBlockCover_of_cover D hT ha0
  let ext := extractCentralTriangulation_of_cover D hT hCore
  exact k5Leaf_forwardK1Match_of_cover D hT hCore hClean ext.val.1 ext.val.2 ext.property.2.1 hIso

/-- **End-to-End Clean-Boundary `CAND`-Leaf Exclusion from Raw `D` Alone**:
combines `coreBlockCover_of_cover` and `extractCentralTriangulation_of_cover` with
`Frontend.SkeletonForward.candLeaf_forward_excluded_of_cover`, eliminating `CoreBlockCover D`,
`deepMap`, `centralTriFaces`, and `hCentralCover` completely. -/
theorem candLeaf_forward_excluded_of_clean_cover
    (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha0 : attachedLeafCount D = 0)
    (hClean : oooBoundaryEdges D = ∅)
    (hm : D.m = 30) (hB : D.B = 16)
    (k : Fin 21) (shift : Nat) (isoMap isoInv : Array Nat)
    (hEdgesOk :
      let hCore := coreBlockCover_of_cover D hT ha0
      let ext := extractCentralTriangulation_of_cover D hT hCore
      checkFacesEdgesInCandidateLeafIso k
        (k1FullFaces D.B (shellCount D) ext.val.2
          (extractedShellWord D (shellRing (extractCentralPatchData D hT hCore))))
        shift isoMap isoInv = true) :
    False := by
  let hCore := coreBlockCover_of_cover D hT ha0
  let ext := extractCentralTriangulation_of_cover D hT hCore
  exact candLeaf_forward_excluded_of_cover D hT hCore hClean hm hB ext.val.1 ext.val.2
    ext.property.2.2 k shift isoMap isoInv hEdgesOk

end DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
