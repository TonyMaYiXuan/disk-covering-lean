module

public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Energy.FlowDuality
public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
import Mathlib.Tactic

@[expose] public section

/-!
Forward physical realization bridge for flow-duality certificates directly on
any prepared strict `30`-disk Voronoi competitor
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`:

1. **Parameter & Box Matching (`matchesK4Family_of_domainBox`)**:
   Extracts all header, kind, flag, and dual-sign invariants from
   `FlowDuality.checkK4Slice cert = true` and constructs
   `FlowAndDPRealization.MatchesK4Family D cert` unconditionally from
   `VoronoiGraphExtraction`'s extracted `(m, B, K, d, e1, e2, a, c1, c2, f)`
   and `CoveragePartition.extractDomainPoint D ∈ box` across all three active
   slice kinds (standard, complement-peeled, and leaf-cut `cut_mult = 4`),
   including exact active boundary count `B0 = B - a - e1 - 2 * e2`.

2. **Multi-Site Physical Boundary Excision & Eq. (17) Cancellation**:
   Proves exact geometric conservation directly on `D` for simultaneous
   excision of single `OOO` ears (`e1`, `D_cut`), quadrilateral `OOO` caps
   (`e2`, `C_e2`, both forward and backward orientations), degree-4 attached
   leaves (`a`, virtual pad `T_pad` in both CCW and CW orientations plus
   `C_leaf`), and ear-adjacent `cut_mult = 4` leaves (`B + 1 = BFull`),
   together with exact pointwise Eq. (17) cut-indicator footprint cancellation
   around the surviving `B0`-edge boundary cycle.

3. **Deep-Core Layering & Cyclic `DSS` Run-Length `(n_2, n_3)` Dual Slack**:
   Decomposes every deep site's incident faces into `DSS`, `DDS`, and `DDD`
   layers directly on `D`, proves `deepDdsCount D v = 2 * deepBranchCount D v`
   and `deepDegree D v = deepDddCount D v + deepBranchCount D v` via
   `VoronoiFullStar.exists_cycle`, derives `|ddsFaces D| = 2 d - 2 - f` from
   the deep-edge Euler relation, and proves exact cyclic `DSS`-run bounds
   `t - b ≤ n_2 ≤ t - 1` and `t - 2 b ≤ n_3 ≤ t - 2` yielding nonnegative
   dual slack against `FlowDuality.evalN23Term`.

4. **Forward `K4PhysicalRealization` & Unconditional Exclusion**:
   Constructs `GlobalDualWeights D`, certified `K4PhysicalOracleCert D cert`
   from `Oracles.PhysicalBridge` bounds, `K4CoreWitness` across all core modes
   (generic `condB`/`condC`, `d = 1`, and integer deep-core rows with optional
   per-role `mTau` and excluded tuples), `K4PsiPathWitness` /
   `K4FactoredC6PathWitness` bounds, and `dual_decomposition` from scratch,
   exporting `k4PhysicalRealization_of_cover` and `k4_cover_excluded_of_slices`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face
   interior_degree_ge_four interior_edge_second_face_of_mem site_decomposition)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledNormRadius
   scaledFootprintHalfAngle scaledPolarGap scaledFaceArea scaledSectorArea
   scaledSectorArea_eq_half_cross lemma_B4_ccw_order starAngleLeft starAngleRight
   angle_smul_of_pos cross_smul)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (BoxTree)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary alphaMax)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec PadSpec checkFaceTree autoCheckFace checkPadTree autoCheckPad)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_partition_card
   incidentFaces_card_eq_degree_of_interior deep_site_degree_split
   boundaryPrev boundaryNext_prev boundaryPrev_next boundaryShift
   boundaryShift_one boundaryShift_add seven_le_boundary
   boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique isRawOOOEars isForwardQuadCap isBackwardQuadCap
   isQuadCap rawOOOEars_face_val forwardQuadCap_face_val backwardQuadCap_face_val
   oooBoundaryEdges fanDegree zeroFanCount maxFanDegree
   singleEarCount quadCapCount attachedLeafCount
   singlePocketSites singlePocketCount doublePocketCount
   ear_cap_leaf_le_B one_deep_degree_bounds)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 alphaMax_Q0_eq scaledFootprintHalfAngle_mem
   star_angle_sum_eq_pi scaled_voronoiAdjacent_sqDist_lt scaled_two_step_sqDist_lt
   physicalBoundaryWeight boundaryEdgeWeight ownerStep chain_polar_span_eq
   physicalTriangleWeight physicalFaceWeight IsSymmetricFaceSpec
   physicalPadWeight leaf_pad_shoelace_replacement
   ownerPrev ownerNext_ownerPrev ownerPrev_ownerNext sum_ownerNext sum_ownerPrev
   faceVertexAngle sum_faceVertexAngle_over_faces sum_faceVertexAngle_over_vertices
   boundary_owner_angle_sum GlobalDualWeights dualFaceWeight dualBoundaryWeight
   dualFaceWeight_eq_physicalFaceWeight dualBoundaryWeight_eq_boundaryEdgeWeight
   global_telescoping_conservation global_telescoping_zero_of_balanced
   global_telescoping_nonneg)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind IntCoreTuple K4PsiBlock K4FactoredC6Cert K4CondB K4CondC K4DeepSpec
   K4IntCoreRow K4EdgeKind K4TransEdge K4SliceCert K4OracleValid K4CoreWitness
   matGet checkK4PsiBlock checkK4FactoredC6 checkK4CondB checkK4CondC
   checkK4IntCoreRow checkK4Edge checkK4Slice checkCoreUnion
   checkK4Slice_header_invariants checkK4Slice_B0_le
   evalN23Term evalK4BudgetReal evalK4BudgetReal_B0_expanded evalK4EdgeReal
   evalK4CondBReal evalK4CondCReal evalK4IntCoreRowReal)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces mem_dddFaces_iff
   face_layers_disjoint sum_faces_by_layer dddFaces_empty_of_deepCount_le_two
   global_telescoping_nonneg_layer_split
   PhysicalFaceSlot PhysicalBoundarySlot PadParams PhysicalPadSlot
   K4PhysicalOracleCert activeBoundaryCount activeBoundaryCount_add_excised
   MatchesK4Family K4PsiPathWitness K4FactoredC6PathWitness K4PhysicalRealization
   k4_physical_slice_excluded k4_physical_complement_excluded
   k4_physical_union_excluded k4_physical_family_excluded)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (IntInterval RegimeSet FanRegime DomainPoint DomainBox
   checkBoxUnionCovers checkBoxUnionCovers_sound
   dddFaceCount maxCoreFanDegree maxTipFanDegree extractFanRegime extractDomainPoint
   checkNo00Immune zeroFanCount_le_one_of_budget)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (boundaryPrev_eq_ownerPrev ownerStep_two_ownerPrev
   ear_face_structure ear_excision_geometric_identities dualCutBoundaryWeight)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation (outer_edge_face)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq length_vsub_swap sqDist_eq sqNorm vsub)
open DiskCovering.Geometry.Basic.VectorAngle
  (angle angle_symm angle_mem_Icc angle_pos_lt_pi_of_cross_pos angle_add_of_cross_pos
   cross_eq_of_nonneg cross_eq_of_nonpos lengths_pos_of_cross_pos gram)
open DiskCovering.Geometry.Basic.SignedAngle (second_endpoint_phase)
open DiskCovering.Geometry.Basic.TriangleChordAngles (triangle_angle_sum)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Wheel.PolarChordDistance (polarPoint)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   positiveTriangle_positive directedEdges directed_or_swap_iff
   directed_edge_owners directed_edge_unique face_vertices_of_three
   orient_rotate)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
  (IncidentFace faceAngle)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar
  (step faceAngle_eq_of_vertices angle_sum_eq_two_pi)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle)
open scoped BigOperators Classical

/-! ## Section 1: Checked Slice Guards & Unconditional `MatchesK4Family` Construction -/

/-- Complete bundle of header, flag, kind, and dual-sign invariants implied by
`FlowDuality.checkK4Slice cert = true`. -/
structure K4SliceGuards (cert : K4SliceCert) : Prop where
  den_pos : 0 < cert.den
  d_pos : 1 ≤ cert.d
  fLo_le_fHi : cert.fLo ≤ cert.fHi
  sMin_le_two : cert.sMin ≤ 2
  B0_le : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B
  kind_standard : cert.kind = .v4f → cert.exclCoreTuples = [] ∧ cert.B = cert.BFull
  kind_complement : cert.kind = .v5Excl → cert.useIntCore = true ∧ cert.B = cert.BFull
  kind_leafCut : cert.kind = .v4fCm4 →
    cert.exclCoreTuples = [] ∧ cert.mOrig = 3 ∧ cert.a = 1 ∧ cert.e2 = 0 ∧
    cert.B + 1 = cert.BFull ∧ cert.K + cert.d + cert.a + cert.BFull = cert.nTarget
  d1_guard : cert.d = 1 →
    cert.fLo = 0 ∧ cert.fHi = 0 ∧ cert.useIntCore = false ∧ cert.condB.isEmpty = true
  no00_guard : cert.no00 = true →
    cert.allowS1 = false ∧ cert.maxC2 = false ∧ cert.a = 0 ∧ cert.e2 = 0 ∧ cert.e1 ≤ 2
  mTau_true : cert.mTau = true →
    cert.useIntCore = true ∧ cert.e1 = 1 ∧ cert.e2 = 0 ∧ cert.a = 0 ∧
    cert.maxC2 = false ∧ cert.M = 0 ∧ cert.mAlphaList.isEmpty = false
  mTau_false : cert.mTau = false → cert.mAlphaList.isEmpty = true
  mu2Lo_nonneg : 0 ≤ cert.mu2Lo
  mu2Hi_nonneg : 0 ≤ cert.mu2Hi
  mu3Lo_nonneg : 0 ≤ cert.mu3Lo
  mu3Hi_nonneg : 0 ≤ cert.mu3Hi
  exactS_true : cert.exactS = true → cert.sMin = 1
  exactS_false : cert.exactS = false → 0 ≤ cert.lamEar
  gThr_zero : cert.gThrPrice = 0 → cert.lamG = 0
  gThr_pos : 0 < cert.gThrPrice → 0 ≤ cert.lamG
  maxC2_false : cert.maxC2 = false → cert.M2 = 0
  e1_zero : cert.e1 = 0 → cert.M = 0
  a_zero : cert.a = 0 → cert.Leaf = 0
  e2_zero : cert.e2 = 0 → cert.Me2 = 0
  mu3_requires_useN3 : (0 < cert.mu3Lo ∨ 0 < cert.mu3Hi) → cert.useN3 = true
  n23_requires_d2 : (0 < cert.mu2Lo ∨ 0 < cert.mu2Hi ∨ 0 < cert.mu3Lo ∨ 0 < cert.mu3Hi) →
    2 ≤ cert.d
  intCore_guard : cert.useIntCore = true →
    cert.kOff ≤ 4 ∧ cert.fHi - cert.fLo + 1 ≤ cert.dCoreByF.size
  psi_all : cert.psiBlocks.toList.all checkK4PsiBlock = true
  fc6_all : cert.fc6Certs.toList.all checkK4FactoredC6 = true

/-- Extract all header, kind, flag, and dual-sign invariants directly from
`checkK4Slice cert = true`. -/
theorem checkK4Slice_full_guards {cert : K4SliceCert} (hchk : checkK4Slice cert = true) :
    K4SliceGuards cert := by
  unfold checkK4Slice at hchk
  simp only [Bool.and_eq_true, and_assoc] at hchk
  rcases hchk with
    ⟨hden, hd1, hf, hsMin, hB0, hKind, hD1, hNo00, hMTau,
     hMu2L, hMu2H, hMu3L, hMu3H, hExactS, hGThr, hMaxC2,
     hE1z, hAz, hE2z, hMu3N3, hN23D2, hICg, hPsi, hFc6, _⟩
  refine
    { den_pos := of_decide_eq_true hden
      d_pos := of_decide_eq_true hd1
      fLo_le_fHi := of_decide_eq_true hf
      sMin_le_two := of_decide_eq_true hsMin
      B0_le := of_decide_eq_true hB0
      kind_standard := fun hk => by
        rw [hk] at hKind
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hKind
        exact hKind
      kind_complement := fun hk => by
        rw [hk] at hKind
        simp only [Bool.and_eq_true, beq_iff_eq] at hKind
        exact hKind
      kind_leafCut := fun hk => by
        rw [hk] at hKind
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_assoc] at hKind
        exact hKind
      d1_guard := fun hd => by
        simp only [hd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true', and_assoc] at hD1
        exact hD1
      no00_guard := fun hn => by
        simp only [hn, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          decide_eq_true_eq, and_assoc] at hNo00
        exact hNo00
      mTau_true := fun hm => by
        simp only [hm, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          and_assoc] at hMTau
        exact hMTau
      mTau_false := fun hm => by
        simpa [hm] using hMTau
      mu2Lo_nonneg := of_decide_eq_true hMu2L
      mu2Hi_nonneg := of_decide_eq_true hMu2H
      mu3Lo_nonneg := of_decide_eq_true hMu3L
      mu3Hi_nonneg := of_decide_eq_true hMu3H
      exactS_true := fun he => by simpa [he] using hExactS
      exactS_false := fun he => by simpa [he] using hExactS
      gThr_zero := fun hz => by simpa [hz] using hGThr
      gThr_pos := fun hp => by
        have hne : (cert.gThrPrice == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
        simpa [hne] using hGThr
      maxC2_false := fun hf2 => by simpa [hf2] using hMaxC2
      e1_zero := fun hz => by simpa [hz] using hE1z
      a_zero := fun hz => by simpa [hz] using hAz
      e2_zero := fun hz => by simpa [hz] using hE2z
      mu3_requires_useN3 := fun hor => by
        have hcond : (decide (0 < cert.mu3Lo) || decide (0 < cert.mu3Hi)) = true := by
          rcases hor with h | h <;> simp [h]
        simpa [hcond] using hMu3N3
      n23_requires_d2 := fun hor => by
        have hcond : (decide (0 < cert.mu2Lo) || decide (0 < cert.mu2Hi) ||
            decide (0 < cert.mu3Lo) || decide (0 < cert.mu3Hi)) = true := by
          rcases hor with h | h | h | h <;> simp [h]
        simpa [hcond] using hN23D2
      intCore_guard := fun hic => by
        simp only [hic, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hICg
        exact hICg
      psi_all := hPsi
      fc6_all := hFc6 }

/-- For `d = 1`, `checkK4Slice` forces all four `(n_2, n_3)` dual prices to zero. -/
theorem K4SliceGuards.d1_mu_zero {cert : K4SliceCert} (g : K4SliceGuards cert)
    (hd1 : cert.d = 1) :
    cert.mu2Lo = 0 ∧ cert.mu2Hi = 0 ∧ cert.mu3Lo = 0 ∧ cert.mu3Hi = 0 := by
  have h1 := g.mu2Lo_nonneg
  have h2 := g.mu2Hi_nonneg
  have h3 := g.mu3Lo_nonneg
  have h4 := g.mu3Hi_nonneg
  have hnot : ¬ (0 < cert.mu2Lo ∨ 0 < cert.mu2Hi ∨ 0 < cert.mu3Lo ∨ 0 < cert.mu3Hi) := by
    intro hor
    have h2d := g.n23_requires_d2 hor
    omega
  push Not at hnot
  omega

/-- Exact identity between `FlowAndDPRealization.dddFaces D` and
`CoveragePartition.dddFaces D`. -/
theorem dddFaces_eq_coverage {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    dddFaces D = DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces D := by
  ext f
  rw [mem_dddFaces_iff]
  simp [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.dddFaces, actualDelaunayFaces]

theorem dddFaces_card_eq_dddFaceCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (dddFaces D).card = dddFaceCount D := by
  rw [dddFaces_eq_coverage D]; rfl

/-- Computable compatibility check certifying that a 13-axis `DomainBox` matches
a `K4SliceCert` across all three active slice kinds (standard, complement-peeled,
and leaf-cut), including `c1` (`sMin`/`exactS`/`allowS1`), `c2` (`maxC2`),
`gThrPrice`, and `f`. -/
def checkK4SliceMatchesBox (cert : K4SliceCert) (box : DomainBox) : Bool :=
  box.m == IntInterval.point (cert.nTarget : Int) &&
  box.B == IntInterval.point (cert.BFull : Int) &&
  box.K == IntInterval.point ((cert.K + cert.a : Nat) : Int) &&
  box.d == IntInterval.point (cert.d : Int) &&
  (match cert.kind with
   | .v4fCm4 =>
       box.e1.lo == (cert.e1 : Int) &&
       box.e1.hi ≤ (cert.e1 + 1 : Int)
   | _ => box.e1 == IntInterval.point (cert.e1 : Int)) &&
  box.e2 == IntInterval.point (cert.e2 : Int) &&
  box.a == IntInterval.point (cert.a : Int) &&
  (cert.fLo : Int) ≤ box.f.lo && box.f.hi ≤ (cert.fHi : Int) &&
  (if cert.maxC2 then box.c2.hi ≤ 1 else box.c2.hi ≤ 0) &&
  (cert.sMin : Int) ≤ box.c1.lo &&
  (if cert.exactS then box.c1 == IntInterval.point 1 else true) &&
  (if !cert.allowS1 then box.c1.hi ≤ 0 else true) &&
  (if 0 < cert.gThrPrice then
     (cert.gThrPrice : Int) ≤ box.gCore.lo ||
     (1 ≤ box.c1.lo && (cert.gThrPrice : Int) ≤ box.gTip.lo)
   else true)

/-- Direct `doublePocketCount D = 0` extraction from `checkK4SliceMatchesBox` + `extractDomainPoint D ∈ box`
whenever `cert.maxC2 = false` (works for BOTH `a = 0` and `a = 1`). -/
theorem c2_zero_of_domainBox {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {box : DomainBox}
    (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (hMaxC2 : cert.maxC2 = false) :
    doublePocketCount D = 0 := by
  unfold checkK4SliceMatchesBox at hBox
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hBox
  rcases hBox with ⟨_, _, _, _, _, _, _, _, _, hc2B, _, _, _, _⟩
  simp only [hMaxC2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc2B
  rw [DomainBox.mem_iff] at hMem
  simp only [IntInterval.mem_iff, extractDomainPoint] at hMem
  rcases hMem with ⟨_, _, _, _, _, _, _, _, hc2M, _, _, _, _⟩
  omega

/-- **Unconditional `MatchesK4Family` Construction from `DomainBox`**:
directly from `checkK4Slice cert = true`, `checkK4SliceMatchesBox cert box = true`,
and `extractDomainPoint D ∈ box`, constructs `FlowAndDPRealization.MatchesK4Family D cert`
together with all extracted pocket, active-boundary, fan-threshold, and `d = 1`
invariants directly on raw `D`. -/
theorem matchesK4Family_of_domainBox (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert} {box : DomainBox}
    (hchk : checkK4Slice cert = true)
    (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box) :
    MatchesK4Family D cert ∧
    cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2 ∧
    (cert.kind ≠ .v4fCm4 → cert.B0 = activeBoundaryCount D) ∧
    (cert.kind = .v4fCm4 → cert.B0 + 1 + cert.a + cert.e1 + 2 * cert.e2 = D.B) ∧
    cert.sMin ≤ singlePocketCount D ∧
    (cert.exactS = true → singlePocketCount D = 1) ∧
    (cert.allowS1 = false → singlePocketCount D = 0) ∧
    (0 < cert.gThrPrice → ∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s) ∧
    (cert.d = 1 → (dddFaces D).card = 0 ∧
      ∀ v0 ∈ DeepSites D, 5 ≤ siteDegree D v0 ∧ siteDegree D v0 ≤ shellCount D) := by
  have hG := checkK4Slice_full_guards hchk
  have hInv := checkK4Slice_header_invariants hchk
  unfold checkK4SliceMatchesBox at hBox
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hBox
  rcases hBox with
    ⟨hmB, hBB, hKB, hdB, he1B, he2B, haB, hfLoB, hfHiB, hc2B, hsMinB, hexSB, hallowB, hgThrB⟩
  rw [DomainBox.mem_iff] at hMem
  simp only [IntInterval.mem_iff, extractDomainPoint] at hMem
  rcases hMem with ⟨hmM, hBM, hKM, hdM, he1M, he2M, haM, hc1M, hc2M, hgCoreM, hgTipM, hfM, _⟩
  rw [hmB] at hmM; simp only [IntInterval.point] at hmM
  rw [hBB] at hBM; simp only [IntInterval.point] at hBM
  rw [hKB] at hKM; simp only [IntInterval.point] at hKM
  rw [hdB] at hdM; simp only [IntInterval.point] at hdM
  rw [he2B] at he2M; simp only [IntInterval.point] at he2M
  rw [haB] at haM; simp only [IntInterval.point] at haM
  have hm_eq : D.m = cert.nTarget := by omega
  have hBF_eq : D.B = cert.BFull := by omega
  have hK_eq : shellCount D = cert.K + cert.a := by omega
  have hd_eq : deepCount D = cert.d := by omega
  have he2_eq : quadCapCount D = cert.e2 := by omega
  have ha_eq : attachedLeafCount D = cert.a := by omega
  have hB_eq : if cert.kind = .v4fCm4 then cert.B + 1 = D.B else cert.B = D.B := by
    by_cases hk : cert.kind = .v4fCm4
    · simp only [hk, ↓reduceIte]
      have h1 := (hInv.2.2.1 hk).1
      omega
    · simp only [hk, ↓reduceIte]
      have h1 := hInv.2.2.2 hk
      omega
  have he1_eq : if cert.kind = .v4fCm4 then
      singleEarCount D = cert.e1 ∨ singleEarCount D = cert.e1 + 1
    else singleEarCount D = cert.e1 := by
    cases hk : cert.kind with
    | v4fCm4 =>
      rw [hk] at he1B
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he1B
      simp only [↓reduceIte]
      omega
    | v4f =>
      rw [hk] at he1B
      simp only [beq_iff_eq] at he1B
      rw [he1B] at he1M; simp only [IntInterval.point] at he1M
      simp only [reduceCtorEq, ↓reduceIte]
      omega
    | v5Excl =>
      rw [hk] at he1B
      simp only [beq_iff_eq] at he1B
      rw [he1B] at he1M; simp only [IntInterval.point] at he1M
      simp only [reduceCtorEq, ↓reduceIte]
      omega
  have hf_ge : cert.fLo ≤ (dddFaces D).card := by
    rw [dddFaces_card_eq_dddFaceCount]; omega
  have hf_le : (dddFaces D).card ≤ cert.fHi := by
    rw [dddFaces_card_eq_dddFaceCount]; omega
  have hc2_zero : cert.maxC2 = false → doublePocketCount D = 0 := by
    intro hf2
    simp only [hf2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc2B
    omega
  have hc2_le : cert.maxC2 = true → doublePocketCount D ≤ 1 := by
    intro ht2
    simp only [ht2, ↓reduceIte, decide_eq_true_eq] at hc2B
    omega
  let hMatch : MatchesK4Family D cert :=
    { m_eq := hm_eq
      BFull_eq := hBF_eq
      B_eq := hB_eq
      d_eq := hd_eq
      e1_eq := he1_eq
      e2_eq := he2_eq
      a_eq := ha_eq
      K_eq := hK_eq
      f_ge := hf_ge
      f_le := hf_le
      c2_zero := fun hf _ => hc2_zero hf
      c2_le_one := hc2_le }
  have hAct := hMatch.activeB_conservation hG.B0_le
  have hsMin_le : cert.sMin ≤ singlePocketCount D := by omega
  have hexS : cert.exactS = true → singlePocketCount D = 1 := by
    intro ht
    simp only [ht, ↓reduceIte, beq_iff_eq] at hexSB
    rw [hexSB] at hc1M; simp only [IntInterval.point] at hc1M
    omega
  have hall0 : cert.allowS1 = false → singlePocketCount D = 0 := by
    intro hf0
    simp only [hf0, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hallowB
    omega
  have hgWit : 0 < cert.gThrPrice → ∃ s ∈ ShellSites D, cert.gThrPrice ≤ fanDegree D s := by
    intro hpos
    simp only [hpos, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgThrB
    rcases hgThrB with hcore | ⟨hc1pos, htip⟩
    · have hle : cert.gThrPrice ≤ maxCoreFanDegree D := by omega
      have hne : (ShellSites D \ singlePocketSites D).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hz : maxCoreFanDegree D = 0 := by simp [maxCoreFanDegree, hemp]
        omega
      obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fanDegree D)
      exact ⟨s, (Finset.mem_sdiff.mp hs).1, by rw [← hsup]; exact hle⟩
    · have hle : cert.gThrPrice ≤ maxTipFanDegree D := by omega
      have hc1ne : (singlePocketSites D).Nonempty :=
        Finset.card_pos.mp (by change 0 < singlePocketCount D; omega)
      obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup _ hc1ne (fanDegree D)
      have hsShell : s ∈ ShellSites D :=
        (Finset.filter_subset _ _) ((Finset.filter_subset _ _) hs)
      exact ⟨s, hsShell, by rw [← hsup]; exact hle⟩
  have hd1_inv : cert.d = 1 → (dddFaces D).card = 0 ∧
      ∀ v0 ∈ DeepSites D, 5 ≤ siteDegree D v0 ∧ siteDegree D v0 ≤ shellCount D := by
    intro hd1
    have hdd1 : deepCount D = 1 := hd_eq.trans hd1
    have hempty := dddFaces_empty_of_deepCount_le_two D (by omega)
    exact ⟨by simp [hempty], fun v0 hv0 => one_deep_degree_bounds D hT hdd1 hv0⟩
  exact ⟨hMatch, hAct.1, hAct.2.2.2.1, hAct.2.2.2.2, hsMin_le, hexS, hall0, hgWit, hd1_inv⟩

/-- Direct constructor of `MatchesK4Family D cert` from raw extracted
`VoronoiGraphExtraction` counts (for summary cells dispatched without a
multi-deep `DomainBox`). -/
theorem matchesK4Family_of_extracted (D : RadialStrictVoronoiCover 30 radius)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (hm : D.m = cert.nTarget)
    (hBF : D.B = cert.BFull)
    (hd : deepCount D = cert.d)
    (he1 : if cert.kind = .v4fCm4 then
        singleEarCount D = cert.e1 ∨ singleEarCount D = cert.e1 + 1
      else singleEarCount D = cert.e1)
    (he2 : quadCapCount D = cert.e2)
    (ha : attachedLeafCount D = cert.a)
    (hK : shellCount D = cert.K + cert.a)
    (hfLo : cert.fLo ≤ (dddFaces D).card)
    (hfHi : (dddFaces D).card ≤ cert.fHi)
    (hc2z : cert.maxC2 = false → doublePocketCount D = 0)
    (hc2o : cert.maxC2 = true → doublePocketCount D ≤ 1) :
    MatchesK4Family D cert where
  m_eq := hm
  BFull_eq := hBF
  B_eq := by
    have hInv := checkK4Slice_header_invariants hchk
    by_cases hk : cert.kind = .v4fCm4
    · simp only [hk, ↓reduceIte]; have := (hInv.2.2.1 hk).1; omega
    · simp only [hk, ↓reduceIte]; have := hInv.2.2.2 hk; omega
  d_eq := hd
  e1_eq := he1
  e2_eq := he2
  a_eq := ha
  K_eq := hK
  f_ge := hfLo
  f_le := hfHi
  c2_zero := fun hf _ => hc2z hf
  c2_le_one := hc2o

/-! ## Section 2: General `r`-Step Boundary Chords & Multi-Site Excision Conservation -/

noncomputable section

/-- Dual boundary weight of a general `r`-step boundary chord `(O_k, O_{k+r})`
(`1 ≤ r ≤ 3`) under global dual weights `W` and explicit endpoint footprint
weights `(wL, wR)`. -/
def dualStepBoundaryWeight {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) (r : ℕ) (wL wR : ℝ) : ℝ :=
  let i := D.boundary.owner k
  let j := D.boundary.owner (ownerStep D r k)
  let p := scaledCenter D i
  let q := scaledCenter D j
  let si := scaledNormRadius D i
  let sj := scaledNormRadius D j
  let δ := Geometry.Basic.SignedAngle.value p q
  let ηi := angle (vsub (0, 0) p) (vsub q p)
  let ηj := angle (vsub p q) (vsub (0, 0) q)
  let area := cross p q / (2 * upperRadius ^ 2)
  let ang := W.L * δ - W.p i * ηi - W.p j * ηj
  let edge := W.lx (i, j) * (sqDist p q / (4 * upperRadius ^ 2)) +
    W.le (i, j) * (length (vsub q p) / (2 * upperRadius))
  let phiI := W.phi1 i * si + W.phi2 i * si ^ 2
  let phiJ := W.phi1 j * sj + W.phi2 j * sj ^ 2
  let psiI := wL * (scaledFootprintHalfAngle D i - alphaMax Q0)
  let psiJ := wR * (scaledFootprintHalfAngle D j - alphaMax Q0)
  ((ang - area - edge) + (phiI - phiJ)) + (psiI + psiJ)

theorem dualStepBoundaryWeight_one {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) :
    dualStepBoundaryWeight W k 1 (W.wL k) (W.wR k) = dualBoundaryWeight W k := by
  unfold dualStepBoundaryWeight dualBoundaryWeight
  have h1 : ownerStep D 1 k = D.boundary.next k := rfl
  rw [h1, scaledSectorArea_eq_half_cross, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
  rfl

theorem dualStepBoundaryWeight_two {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) (wL wR : ℝ) :
    dualStepBoundaryWeight W k 2 wL wR = dualCutBoundaryWeight W k wL wR := rfl

theorem dualStepBoundaryWeight_eq_boundaryEdgeWeight {n : ℕ} {R : ℝ}
    {D : RadialStrictVoronoiCover n R}
    (W : GlobalDualWeights D) (k : Fin D.B) (r : ℕ) (wL wR : ℝ) (sp : BoundarySpec)
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D r k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (ownerStep D r k)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (ownerStep D r k)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D r k)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D r k)))
    (hwi : (sp.wi : ℝ) = wL) (hwj : (sp.wj : ℝ) = wR) :
    dualStepBoundaryWeight W k r wL wR =
      boundaryEdgeWeight sp D k (ownerStep D r k) := by
  unfold dualStepBoundaryWeight boundaryEdgeWeight physicalBoundaryWeight
  rw [alphaMax_Q0_eq, hL, hpi, hpj, hlx, hle, hp1i, hp1j, hp2i, hp2j, hwi, hwj]
  rfl

/-! ### Polar-Phase & Triangle-Angle Helpers -/

private theorem exists_polar_rep {u : Point} (hu : 0 < length u) :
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

private theorem eq_zero_of_cos_eq_one_Ico {x : ℝ}
    (hx0 : 0 ≤ x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hpi : x ≤ Real.pi
  · have h := congrArg Real.arccos hc
    rwa [Real.arccos_cos hx0 hpi, Real.arccos_one] at h
  · have h2 : Real.cos (2 * Real.pi - x) = 1 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith
    have h := congrArg Real.arccos h2
    rw [Real.arccos_cos (by linarith) (by linarith), Real.arccos_one] at h
    linarith

private theorem cos_eq_one_Ioo_neg_two_pi_two_pi {x : ℝ}
    (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) (hc : Real.cos x = 1) : x = 0 := by
  by_cases hx0 : 0 ≤ x
  · exact eq_zero_of_cos_eq_one_Ico hx0 hhi hc
  · have hneg := eq_zero_of_cos_eq_one_Ico (x := -x) (by linarith) (by linarith)
      (by rwa [Real.cos_neg])
    linarith

private theorem cos_eq_one_Ioo_neg_pi_three_pi {x : ℝ}
    (hlo : -Real.pi < x) (hhi : x < 3 * Real.pi) (hc : Real.cos x = 1) :
    x = 0 ∨ x = 2 * Real.pi := by
  by_cases hlt : x < 2 * Real.pi
  · exact Or.inl (cos_eq_one_Ioo_neg_two_pi_two_pi (by linarith [Real.pi_pos]) hlt hc)
  · right
    have hshift : Real.cos (x - 2 * Real.pi) = 1 := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; linarith
    have h0 := eq_zero_of_cos_eq_one_Ico (x := x - 2 * Real.pi) (by linarith)
      (by linarith [Real.pi_pos]) hshift
    linarith

private theorem polar_step_pos {u v : Point} {α : ℝ}
    (hcr : 0 < cross u v) (hu : u = polarPoint (length u) α) :
    v = polarPoint (length v) (α + angle u v) := by
  have hlen := (lengths_pos_of_cross_pos hcr).1
  have hval : Geometry.Basic.SignedAngle.value u v = angle u v := by
    unfold Geometry.Basic.SignedAngle.value; simp [hcr.le]
  rw [← hval]
  exact second_endpoint_phase hlen hu

private theorem polar_step_neg {u v : Point} {α : ℝ}
    (hcr : 0 < cross v u) (hu : u = polarPoint (length u) α) :
    v = polarPoint (length v) (α - angle u v) := by
  have hlenV := (lengths_pos_of_cross_pos hcr).1
  have hlenU := (lengths_pos_of_cross_pos hcr).2
  have hcrNeg : cross u v < 0 := by
    have : cross u v = -cross v u := by dsimp [cross]; ring
    linarith
  have hval : Geometry.Basic.SignedAngle.value u v = -angle u v := by
    unfold Geometry.Basic.SignedAngle.value
    rw [ite_eq_right (not_le.mpr hcrNeg)]
  have h := second_endpoint_phase hlenU hu (q := v)
  rw [hval] at h
  simpa [sub_eq_add_neg] using h

private theorem polar_cos_sub_eq_one {u : Point} {r α β : ℝ}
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

private theorem cross_polar (r1 r2 α β : ℝ) :
    cross (polarPoint r1 α) (polarPoint r2 β) = r1 * r2 * Real.sin (β - α) := by
  dsimp [cross, polarPoint]
  rw [Real.sin_sub]
  ring

private theorem dot_polar (r1 r2 α β : ℝ) :
    dot (polarPoint r1 α) (polarPoint r2 β) = r1 * r2 * Real.cos (β - α) := by
  dsimp [dot, polarPoint]
  rw [Real.cos_sub]
  ring

private theorem scaled_angle_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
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

private theorem orient_scaled_pos {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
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

private lemma finset_triple_rot1 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_swap12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem face_dir_from_edge_and_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) {a b c : Fin D.m}
    (_hab : a ≠ b) (_hbc : b ≠ c) (_hca : c ≠ a)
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
    rw [h1, h2, ← htc]
    exact ⟨rfl, hpos⟩
  · have hta : t.a = c := by
      have hm : t.a ∈ ({a, b, c} : Finset (Fin D.m)) := by rw [← htv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (ht.1.1 (h.trans h1)).elim
      · exact (ht.2.2.1 (h2.symm.trans h.symm)).elim
      · exact h
    rw [h1, h2, ← hta]
    refine ⟨?_, ?_⟩
    · ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [orient_rotate]; exact hpos
  · have htb : t.b = c := by
      have hm : t.b ∈ ({a, b, c} : Finset (Fin D.m)) := by rw [← htv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (ht.2.1.1 (h.trans h1)).elim
      · exact (ht.1.1 (h2.symm.trans h.symm)).elim
      · exact h
    rw [h1, h2, ← htb]
    refine ⟨?_, ?_⟩
    · ext x; simp only [directedEdges, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [orient_rotate (D.center t.b), orient_rotate (D.center t.a)]; exact hpos

private theorem dualFaceWeight_three_verts {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (W : GlobalDualWeights D) (f : D.Face) {a b c : Fin D.m}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hval : f.val = {a, b, c})
    (hdir : directedEdges (positiveTriangle f) = {(a, b), (b, c), (c, a)}) :
    let flux : Fin D.m × Fin D.m → ℝ := fun e =>
      W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
      W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
    dualFaceWeight W f =
      W.p a * faceVertexAngle f a + W.p b * faceVertexAngle f b + W.p c * faceVertexAngle f c +
      (cross (scaledCenter D a) (scaledCenter D b) +
        cross (scaledCenter D b) (scaledCenter D c) +
        cross (scaledCenter D c) (scaledCenter D a)) / (2 * upperRadius ^ 2) +
      (flux (a, b) + flux (b, c) + flux (c, a)) := by
  intro flux
  have he1 : (a, b) ≠ (b, c) := fun h => hab (congrArg Prod.fst h)
  have he2 : (a, b) ≠ (c, a) := fun h => hca (congrArg Prod.fst h).symm
  have he3 : (b, c) ≠ (c, a) := fun h => hbc (congrArg Prod.fst h)
  have hang : (∑ v : Fin D.m, W.p v * faceVertexAngle f v) =
      W.p a * faceVertexAngle f a + W.p b * faceVertexAngle f b + W.p c * faceVertexAngle f c := by
    have hsub : (∑ v : Fin D.m, W.p v * faceVertexAngle f v) =
        ∑ v ∈ ({a, b, c} : Finset (Fin D.m)), W.p v * faceVertexAngle f v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      rw [← hval] at hv
      simp [faceVertexAngle, hv]
    rw [hsub]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hab, hbc, hca.symm, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  have hsum3 (g : Fin D.m × Fin D.m → ℝ) :
      (∑ e ∈ directedEdges (positiveTriangle f), g e) = g (a, b) + g (b, c) + g (c, a) := by
    rw [hdir]
    rw [Finset.sum_insert (by simp [he1, he2]), Finset.sum_insert (by simp [he3]),
      Finset.sum_singleton]
    ring
  have harea : scaledFaceArea D f / upperRadius ^ 2 =
      (cross (scaledCenter D a) (scaledCenter D b) +
        cross (scaledCenter D b) (scaledCenter D c) +
        cross (scaledCenter D c) (scaledCenter D a)) / (2 * upperRadius ^ 2) := by
    unfold scaledFaceArea
    rw [hsum3 (fun e => cross (scaledCenter D e.1) (scaledCenter D e.2)), div_div]
  unfold dualFaceWeight
  rw [hang, harea, hsum3 flux]

private theorem flux_swap_neg {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (W : GlobalDualWeights D) (a b : Fin D.m) :
    (W.lx (b, a) * (sqDist (scaledCenter D b) (scaledCenter D a) / (4 * upperRadius ^ 2)) +
      W.le (b, a) * (length (vsub (scaledCenter D a) (scaledCenter D b)) / (2 * upperRadius))) =
    -(W.lx (a, b) * (sqDist (scaledCenter D a) (scaledCenter D b) / (4 * upperRadius ^ 2)) +
      W.le (a, b) * (length (vsub (scaledCenter D b) (scaledCenter D a)) / (2 * upperRadius))) := by
  have hlx := W.lx_antisymm (a, b)
  have hle := W.le_antisymm (a, b)
  dsimp [Prod.swap] at hlx hle
  rw [hlx, hle, sqDist_swap, length_vsub_swap]
  ring

private theorem boundary_four_distinct {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k0 : Fin D.B) :
    let k1 := ownerStep D 1 k0
    let k2 := ownerStep D 2 k0
    let k3 := ownerStep D 3 k0
    k0 ≠ k1 ∧ k0 ≠ k2 ∧ k0 ≠ k3 ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 := by
  have h7 := seven_le_boundary D
  intro k1 k2 k3
  have hiter (m : ℕ) : (ownerStep D m k0).val = (k0.val + m) % D.B := by
    induction m with
    | zero => simp [ownerStep, Nat.mod_eq_of_lt k0.isLt]
    | succ m ih =>
      have hsucc : ownerStep D (m + 1) k0 = D.boundary.next (ownerStep D m k0) :=
        Function.iterate_succ_apply' D.boundary.next m k0
      rw [hsucc]
      change ((ownerStep D m k0).val + 1) % D.B = _
      rw [ih, Nat.mod_add_mod, Nat.add_assoc]
  have hne {a b : ℕ} (ha : a < 4) (hb : b < 4) (hab : a ≠ b) :
      ownerStep D a k0 ≠ ownerStep D b k0 := by
    intro heq
    have hv := congrArg Fin.val heq
    rw [hiter a, hiter b] at hv
    have hk := k0.isLt
    have hmod (m : ℕ) (hm : m < 4) :
        (k0.val + m) % D.B = if k0.val + m < D.B then k0.val + m else k0.val + m - D.B := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [← Nat.mod_eq_of_lt (show k0.val + m - D.B < D.B by omega),
          ← Nat.add_mod_right (k0.val + m - D.B) D.B,
          show k0.val + m - D.B + D.B = k0.val + m by omega]
    rw [hmod a ha, hmod b hb] at hv
    split_ifs at hv <;> omega
  exact ⟨hne (a := 0) (b := 1) (by omega) (by omega) (by omega),
    hne (a := 0) (b := 2) (by omega) (by omega) (by omega),
    hne (a := 0) (b := 3) (by omega) (by omega) (by omega),
    hne (a := 1) (b := 2) (by omega) (by omega) (by omega),
    hne (a := 1) (b := 3) (by omega) (by omega) (by omega),
    hne (a := 2) (b := 3) (by omega) (by omega) (by omega)⟩

/-! ### Excision 1: Single `OOO` Ear Exact Dual Difference -/

/-- Exact dual weight replacement for excising a single raw `OOO` ear `kEar`:
`dualCut - (dualFace fEar + dualBnd kPrev + dualBnd kEar)` equals ONLY the
footprint-excess term difference at `(kPrev, kEar, kNext)`. -/
theorem singleEar_dual_difference {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hEar : isRawOOOEars D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) :
    let kPrev := ownerPrev D kEar
    let kNext := D.boundary.next kEar
    let fEar := boundaryEdgeFace D kEar
    let exc (k : Fin D.B) : ℝ := scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0
    dualStepBoundaryWeight W kPrev 2 wCutL wCutR -
      (dualFaceWeight W fEar + dualBoundaryWeight W kPrev + dualBoundaryWeight W kEar) =
      (wCutL - W.wL kPrev) * exc kPrev +
      (wCutR - W.wR kEar) * exc kNext -
      (W.wL kEar + W.wR kPrev) * exc kEar := by
  intro kPrev kNext fEar exc
  have hd := boundary_four_distinct D kPrev
  have hk1 : ownerStep D 1 kPrev = kEar := ownerNext_ownerPrev D kEar
  have hk2 : ownerStep D 2 kPrev = kNext := ownerStep_two_ownerPrev D kEar
  have hi01 : D.boundary.owner kPrev ≠ D.boundary.owner kEar :=
    D.owner_injective.ne (hk1 ▸ hd.1)
  have hi12 : D.boundary.owner kEar ≠ D.boundary.owner kNext :=
    D.owner_injective.ne (hk1 ▸ hk2 ▸ hd.2.2.2.1)
  have hi20 : D.boundary.owner kNext ≠ D.boundary.owner kPrev :=
    D.owner_injective.ne (hk2 ▸ hd.2.1).symm
  obtain ⟨hdir, _, _⟩ := ear_face_structure D hEar
  obtain ⟨hArea, hGap, hAngL, hAngR, hAngE⟩ := ear_excision_geometric_identities D hU hEar
  have hfVal : fEar.val = {D.boundary.owner kPrev, D.boundary.owner kEar, D.boundary.owner kNext} := by
    rw [rawOOOEars_face_val D hEar, boundaryPrev_eq_ownerPrev]
  have hFace := dualFaceWeight_three_verts D W fEar hi01 hi12 hi20 hfVal hdir
  have hFlx := flux_swap_neg D W (D.boundary.owner kPrev) (D.boundary.owner kNext)
  have hAreaDiv :
      (cross (scaledCenter D (D.boundary.owner kPrev)) (scaledCenter D (D.boundary.owner kEar)) +
       cross (scaledCenter D (D.boundary.owner kEar)) (scaledCenter D (D.boundary.owner kNext)) +
       cross (scaledCenter D (D.boundary.owner kNext)) (scaledCenter D (D.boundary.owner kPrev))) /
       (2 * upperRadius ^ 2) -
      (scaledSectorArea D kPrev / upperRadius ^ 2 + scaledSectorArea D kEar / upperRadius ^ 2) =
      -(cross (scaledCenter D (D.boundary.owner kPrev)) (scaledCenter D (D.boundary.owner kNext)) /
        (2 * upperRadius ^ 2)) := by
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
      ownerNext_ownerPrev, div_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
    have hswap : cross (scaledCenter D (D.boundary.owner kNext)) (scaledCenter D (D.boundary.owner kPrev)) =
        -cross (scaledCenter D (D.boundary.owner kPrev)) (scaledCenter D (D.boundary.owner kNext)) := by
      dsimp [cross]; ring
    rw [hswap]; ring
  unfold dualStepBoundaryWeight dualBoundaryWeight
  rw [hk2, hFace, ownerNext_ownerPrev]
  dsimp only [exc, fEar, kNext, kPrev] at hAreaDiv hGap hAngL hAngR hAngE hFlx ⊢
  linear_combination
    W.L * hGap - W.p (D.boundary.owner (ownerPrev D kEar)) * hAngL -
    W.p (D.boundary.owner kEar) * hAngE - W.p (D.boundary.owner (D.boundary.next kEar)) * hAngR -
    hAreaDiv - hFlx

/-! ### Excision 2: Quadrilateral `OOO` Cap (`e_2`, Forward & Backward) Exact Dual Difference -/

/-- Exact dual weight replacement for excising a forward quadrilateral `OOO` cap
at `kEar`: removes `f1 = boundaryEdgeFace D kEar` and
`f2 = boundaryEdgeFace D (next kEar)` plus the `3` outer edges
`(kPrev, kEar, kNext)` and inserts the `3`-step quad chord `(kPrev, kNext2)`
with `VoronoiAdjacent D.center O_{kPrev} O_{kNext2}`. -/
theorem forwardQuadCap_excision {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hQ : isForwardQuadCap D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) :
    let k0 := ownerPrev D kEar
    let k1 := kEar
    let k2 := D.boundary.next kEar
    let k3 := ownerStep D 3 k0
    let f1 := boundaryEdgeFace D k1
    let f2 := boundaryEdgeFace D k2
    let exc (k : Fin D.B) : ℝ := scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0
    f1 ≠ f2 ∧
    VoronoiAdjacent D.center (D.boundary.owner k0) (D.boundary.owner k3) ∧
    dualStepBoundaryWeight W k0 3 wCutL wCutR -
      (dualFaceWeight W f1 + dualFaceWeight W f2 +
       dualBoundaryWeight W k0 + dualBoundaryWeight W k1 + dualBoundaryWeight W k2) =
      (wCutL - W.wL k0) * exc k0 +
      (wCutR - W.wR k2) * exc k3 -
      (W.wL k1 + W.wR k0) * exc k1 -
      (W.wL k2 + W.wR k1) * exc k2 := by
  intro k0 k1 k2 k3 f1 f2 exc
  have hd := boundary_four_distinct D k0
  have hk1 : ownerStep D 1 k0 = k1 := ownerNext_ownerPrev D kEar
  have hk2 : ownerStep D 2 k0 = k2 := ownerStep_two_ownerPrev D kEar
  have hk3_eq : k3 = D.boundary.next k2 := by
    change D.boundary.next (ownerStep D 2 k0) = D.boundary.next k2; rw [hk2]
  have hk3_sh : k3 = boundaryShift D kEar 2 := by
    rw [hk3_eq, show D.boundary.next k2 = boundaryShift D k2 1 from (boundaryShift_one D k2).symm,
      show k2 = boundaryShift D kEar 1 from (boundaryShift_one D kEar).symm, boundaryShift_add]
  let i0 := D.boundary.owner k0
  let i1 := D.boundary.owner k1
  let i2 := D.boundary.owner k2
  let i3 := D.boundary.owner k3
  have hi01 : i0 ≠ i1 := D.owner_injective.ne (hk1 ▸ hd.1)
  have hi02 : i0 ≠ i2 := D.owner_injective.ne (hk2 ▸ hd.2.1)
  have hi03 : i0 ≠ i3 := D.owner_injective.ne hd.2.2.1
  have hi12 : i1 ≠ i2 := D.owner_injective.ne (hk1 ▸ hk2 ▸ hd.2.2.2.1)
  have hi13 : i1 ≠ i3 := D.owner_injective.ne (hk1 ▸ hd.2.2.2.2.1)
  have hi23 : i2 ≠ i3 := D.owner_injective.ne (hk2 ▸ hd.2.2.2.2.2)
  have hf1_val : f1.val = {i0, i1, i2} := by
    rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev]
  have hf2_val : f2.val = {i0, i2, i3} := by
    rw [forwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, ← hk3_sh]
  have hf1_ne_f2 : f1 ≠ f2 := by
    intro heq
    have hm : i1 ∈ f2.val := by rw [← heq, hf1_val]; simp
    rw [hf2_val] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact hi01 h.symm
    · exact hi12 h
    · exact hi13 h
  have hadj03 : VoronoiAdjacent D.center i0 i3 :=
    adjacent_of_face D f2 hi03 (by rw [hf2_val]; simp) (by rw [hf2_val]; simp)
  obtain ⟨hdir1, _, _⟩ := ear_face_structure D hQ.1
  obtain ⟨hArea1, hGap1, hAngL1, hAngR1, hAngE1⟩ := ear_excision_geometric_identities D hU hQ.1
  -- Positive orientation and directed edges of f2 = (i2, i3, i0)
  obtain ⟨g2, hg2⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half k2
  obtain ⟨_, _, hg2a, hg2b, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g2 hg2
  have hg2_eq : g2 = f2 := boundaryEdgeFace_unique D k2 hg2a hg2b
  rw [hg2_eq, ← hk3_eq] at hg2
  obtain ⟨hdir2', hor2_unsc⟩ := face_dir_from_edge_and_val D f2 hi23 hi03.symm hi02
    (by rw [hf2_val]; ext x; simp; tauto) hg2
  have hdir2 : directedEdges (positiveTriangle f2) = {(i0, i2), (i2, i3), (i3, i0)} := by
    rw [hdir2']; ext x; simp; tauto
  have hor2_unsc' : 0 < orient (D.center i0) (D.center i2) (D.center i3) := by
    have hrot : orient (D.center i0) (D.center i2) (D.center i3) =
        orient (D.center i2) (D.center i3) (D.center i0) := by
      dsimp [orient, cross, vsub]; ring
    rwa [hrot]
  have hor2_sc : 0 < orient (scaledCenter D i0) (scaledCenter D i2) (scaledCenter D i3) :=
    orient_scaled_pos D hU hor2_unsc'
  -- Chain polar spans for r = 2 and r = 3
  have hch2 := chain_polar_span_eq D hU k0 (r := 2) (by omega) (by omega)
  have hch3 := chain_polar_span_eq D hU k0 (r := 3) (by omega) (by omega)
  rw [hk2] at hch2
  have hB4 := lemma_B4_ccw_order D hU
  have hcr02 : 0 < cross (scaledCenter D i0) (scaledCenter D i2) := hch2.1
  have hcr03 : 0 < cross (scaledCenter D i0) (scaledCenter D i3) := hch3.1
  have hcr23 : 0 < cross (scaledCenter D i2) (scaledCenter D i3) := by
    have := hB4.2.1 k2; rwa [← hk3_eq] at this
  have hGap3 : Geometry.Basic.SignedAngle.value (scaledCenter D i0) (scaledCenter D i3) =
      scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2 := by
    have hv := hch3.2.1
    change _ = ∑ t : Fin 3, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_three] at hv
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hv
    have hs0 : ownerStep D 0 k0 = k0 := rfl
    rw [hs0, hk1, hk2] at hv
    linarith
  -- Compute faceVertexAngle of f2 at i0, i2, i3
  let P0 := scaledCenter D i0
  let P1 := scaledCenter D i1
  let P2 := scaledCenter D i2
  let P3 := scaledCenter D i3
  have hfa2_0 : faceVertexAngle f2 i0 = angle (vsub P2 P0) (vsub P3 P0) := by
    have hm : i0 ∈ f2.val := by rw [hf2_val]; simp only [Finset.mem_insert, true_or]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi02.symm hi03.symm hi23 hf2_val]
    exact scaled_angle_eq D hU i0 i2 i3
  have hfa2_2 : faceVertexAngle f2 i2 = angle (vsub P3 P2) (vsub P0 P2) := by
    have hm : i2 ∈ f2.val := by rw [hf2_val]; simp only [Finset.mem_insert, true_or, or_true]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    have hv : f2.val = {i2, i3, i0} := by rw [hf2_val, finset_triple_rot1]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi23.symm hi02 hi03.symm hv]
    exact scaled_angle_eq D hU i2 i3 i0
  have hfa2_3 : faceVertexAngle f2 i3 = angle (vsub P0 P3) (vsub P2 P3) := by
    have hm : i3 ∈ f2.val := by rw [hf2_val]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    have hv : f2.val = {i3, i0, i2} := by rw [hf2_val, finset_triple_rot2]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi03 hi23 hi02 hv]
    exact scaled_angle_eq D hU i3 i0 i2
  have hfa2_1 : faceVertexAngle f2 i1 = 0 := by
    have hnm : i1 ∉ f2.val := by
      rw [hf2_val]; simp [hi01.symm, hi12, hi13]
    simp [faceVertexAngle, hnm]
  have hfa1_3 : faceVertexAngle f1 i3 = 0 := by
    have hnm : i3 ∉ f1.val := by
      rw [hf1_val]; simp [hi03.symm, hi13.symm, hi23.symm]
    simp [faceVertexAngle, hnm]
  -- Angle identities at i0, i3, i2
  have hAng0 : faceVertexAngle f1 i0 + faceVertexAngle f2 i0 +
      angle (vsub (0, 0) P0) (vsub P3 P0) = starAngleLeft D k0 := by
    have hc1 : 0 < cross (vsub P2 P0) (vsub P3 P0) := hor2_sc
    have hc2 : 0 < cross (vsub P3 P0) (vsub (0, 0) P0) := by
      have hid : cross (vsub P3 P0) (vsub (0, 0) P0) = cross P0 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub P2 P0) (vsub (0, 0) P0) := by
      have hid : cross (vsub P2 P0) (vsub (0, 0) P0) = cross P0 P2 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfa2_0]
    rw [angle_symm (vsub P3 P0) (vsub (0, 0) P0),
      angle_symm (vsub P2 P0) (vsub (0, 0) P0)] at hadd
    dsimp only [P0, P2, i0, i2, k0, k2] at hadd hAngL1 ⊢
    linear_combination hAngL1 + hadd
  have hAng3 : angle (vsub P0 P3) (vsub (0, 0) P3) + faceVertexAngle f2 i3 =
      starAngleRight D k2 := by
    have hc1 : 0 < cross (vsub (0, 0) P3) (vsub P0 P3) := by
      have hid : cross (vsub (0, 0) P3) (vsub P0 P3) = cross P0 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc2 : 0 < cross (vsub P0 P3) (vsub P2 P3) := by
      have hid : cross (vsub P0 P3) (vsub P2 P3) = orient P0 P2 P3 := by
        dsimp [orient, cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub (0, 0) P3) (vsub P2 P3) := by
      have hid : cross (vsub (0, 0) P3) (vsub P2 P3) = cross P2 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfa2_3]
    rw [angle_symm (vsub (0, 0) P3) (vsub P0 P3)] at hadd
    have hsym3 : angle (vsub (0, 0) P3) (vsub P2 P3) = starAngleRight D k2 := by
      unfold starAngleRight; rw [← hk3_eq]; exact angle_symm _ _
    linear_combination hadd + hsym3
  have hAng2 : faceVertexAngle f1 i2 + faceVertexAngle f2 i2 =
      starAngleLeft D k2 + starAngleRight D k1 := by
    have htri2 : faceVertexAngle f2 i0 + faceVertexAngle f2 i2 + faceVertexAngle f2 i3 = Real.pi := by
      rw [hfa2_0, hfa2_2, hfa2_3]
      exact triangle_angle_sum (ne_of_gt hor2_sc)
    have hpos_sq (p q : Point) (hcr : 0 < cross p q) : 0 < sqDist p q := by
      by_contra! h0
      have hz : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
      have heq : p = q := by apply Prod.ext <;> dsimp [sqDist] at hz <;> nlinarith only [hz]
      rw [heq] at hcr; dsimp [cross] at hcr; linarith only [hcr]
    have hlen0 : 0 < length P0 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k0
    have hlen2 : 0 < length P2 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k2
    have hlen3 : 0 < length P3 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k3
    have hs02 := star_angle_sum_eq_pi hlen0 hlen2 (hpos_sq P0 P2 hcr02)
    have hs23 := star_angle_sum_eq_pi hlen2 hlen3 (hpos_sq P2 P3 hcr23)
    have hs03 := star_angle_sum_eq_pi hlen0 hlen3 (hpos_sq P0 P3 hcr03)
    have hg02 : angle P0 P2 = Geometry.Basic.SignedAngle.value P0 P2 := by
      unfold Geometry.Basic.SignedAngle.value
      symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr02.le h
    have hg03 : angle P0 P3 = Geometry.Basic.SignedAngle.value P0 P3 := by
      unfold Geometry.Basic.SignedAngle.value
      symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr03.le h
    have hg23 : angle P2 P3 = scaledPolarGap D k2 := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value
      rw [← hk3_eq]; symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr23.le h
    have hL23 : angle (vsub (0, 0) P2) (vsub P3 P2) = starAngleLeft D k2 := by
      unfold starAngleLeft; rw [← hk3_eq]
    have hR23 : angle (vsub P2 P3) (vsub (0, 0) P3) = starAngleRight D k2 := by
      unfold starAngleRight; rw [← hk3_eq]
    rw [hg02] at hs02
    rw [hg03] at hs03
    rw [hg23, hL23, hR23] at hs23
    dsimp only [P0, P2, P3, i0, i2, i3, k0, k1, k2, k3, f1, f2] at hGap1 hGap3 hAngL1 hAngR1 hAng0 hAng3 htri2 hs02 hs23 hs03 ⊢
    linear_combination htri2 + hs03 - hs02 - hs23 + hGap1 - hGap3 + hAngL1 + hAngR1 - hAng0 - hAng3
  -- Assemble the full dual difference
  refine ⟨hf1_ne_f2, hadj03, ?_⟩
  have hF1 := dualFaceWeight_three_verts D W f1 hi01 hi12 hi02.symm hf1_val hdir1
  have hF2 := dualFaceWeight_three_verts D W f2 hi02 hi23 hi03.symm hf2_val hdir2
  have hFlx02 := flux_swap_neg D W i0 i2
  have hFlx03 := flux_swap_neg D W i0 i3
  have hAreaSum :
      (cross P0 P1 + cross P1 P2 + cross P2 P0) / (2 * upperRadius ^ 2) +
      (cross P0 P2 + cross P2 P3 + cross P3 P0) / (2 * upperRadius ^ 2) -
      (scaledSectorArea D k0 / upperRadius ^ 2 + scaledSectorArea D k1 / upperRadius ^ 2 +
        scaledSectorArea D k2 / upperRadius ^ 2) =
      -(cross P0 P3 / (2 * upperRadius ^ 2)) := by
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
      scaledSectorArea_eq_half_cross, ownerNext_ownerPrev, ← hk3_eq,
      div_div, div_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
    have hs1 : cross P2 P0 = -cross P0 P2 := by dsimp [cross]; ring
    have hs2 : cross P3 P0 = -cross P0 P3 := by dsimp [cross]; ring
    rw [hs1, hs2]; ring
  dsimp only [dualStepBoundaryWeight, dualBoundaryWeight]
  rw [hF1, hF2, ownerNext_ownerPrev, ← hk3_eq]
  dsimp only [P0, P1, P2, P3, i0, i1, i2, i3, k0, k1, k2, k3, f1, f2, exc] at hAreaSum hGap3 hAng0 hAngE1 hAng2 hAng3 hFlx02 hFlx03 ⊢
  linear_combination (W.L * hGap3 - W.p (D.boundary.owner (ownerPrev D kEar)) * hAng0 - W.p (D.boundary.owner kEar) * hAngE1 - W.p (D.boundary.owner (D.boundary.next kEar)) * hAng2 - W.p (D.boundary.owner (ownerStep D 3 (ownerPrev D kEar))) * hAng3 - hAreaSum - hFlx02 - hFlx03)

/-- Exact dual weight replacement for excising a backward quadrilateral `OOO` cap
at `kEar`: removes `f1 = boundaryEdgeFace D kEar` and
`f2 = boundaryEdgeFace D (ownerPrev (ownerPrev kEar))` plus the `3` outer edges
`(k0, k1, k2)` and inserts the `3`-step quad chord `(k0, k3)` with
`VoronoiAdjacent D.center O_{k0} O_{k3}`. -/
theorem backwardQuadCap_excision {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    {kEar : Fin D.B} (hQ : isBackwardQuadCap D kEar)
    (W : GlobalDualWeights D) (wCutL wCutR : ℝ) :
    let k0 := ownerPrev D (ownerPrev D kEar)
    let k1 := ownerPrev D kEar
    let k2 := kEar
    let k3 := D.boundary.next kEar
    let f1 := boundaryEdgeFace D k2
    let f2 := boundaryEdgeFace D k0
    let exc (k : Fin D.B) : ℝ := scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0
    f1 ≠ f2 ∧
    ownerStep D 3 k0 = k3 ∧
    VoronoiAdjacent D.center (D.boundary.owner k0) (D.boundary.owner k3) ∧
    dualStepBoundaryWeight W k0 3 wCutL wCutR -
      (dualFaceWeight W f1 + dualFaceWeight W f2 +
       dualBoundaryWeight W k0 + dualBoundaryWeight W k1 + dualBoundaryWeight W k2) =
      (wCutL - W.wL k0) * exc k0 +
      (wCutR - W.wR k2) * exc k3 -
      (W.wL k1 + W.wR k0) * exc k1 -
      (W.wL k2 + W.wR k1) * exc k2 := by
  intro k0 k1 k2 k3 f1 f2 exc
  have hk1 : ownerStep D 1 k0 = k1 := ownerNext_ownerPrev D k1
  have hk2 : ownerStep D 2 k0 = k2 := by
    change D.boundary.next (ownerStep D 1 k0) = k2; rw [hk1]; exact ownerNext_ownerPrev D kEar
  have hk3 : ownerStep D 3 k0 = k3 := by
    change D.boundary.next (ownerStep D 2 k0) = k3; rw [hk2]
  have hd := boundary_four_distinct D k0
  let i0 := D.boundary.owner k0
  let i1 := D.boundary.owner k1
  let i2 := D.boundary.owner k2
  let i3 := D.boundary.owner k3
  have hi01 : i0 ≠ i1 := D.owner_injective.ne (hk1 ▸ hd.1)
  have hi02 : i0 ≠ i2 := D.owner_injective.ne (hk2 ▸ hd.2.1)
  have hi03 : i0 ≠ i3 := D.owner_injective.ne (hk3 ▸ hd.2.2.1)
  have hi12 : i1 ≠ i2 := D.owner_injective.ne (hk1 ▸ hk2 ▸ hd.2.2.2.1)
  have hi13 : i1 ≠ i3 := D.owner_injective.ne (hk1 ▸ hk3 ▸ hd.2.2.2.2.1)
  have hi23 : i2 ≠ i3 := D.owner_injective.ne (hk2 ▸ hk3 ▸ hd.2.2.2.2.2)
  have hf1_val : f1.val = {i1, i2, i3} := by
    rw [rawOOOEars_face_val D hQ.1, boundaryPrev_eq_ownerPrev]
  have hf2_val : f2.val = {i0, i1, i3} := by
    dsimp only [f2, k0]
    rw [← boundaryPrev_eq_ownerPrev, ← boundaryPrev_eq_ownerPrev,
      backwardQuadCap_face_val D hQ, boundaryPrev_eq_ownerPrev, boundaryPrev_eq_ownerPrev]
  have hf1_ne_f2 : f1 ≠ f2 := by
    intro heq
    have hm : i2 ∈ f2.val := by rw [← heq, hf1_val]; simp
    rw [hf2_val] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact hi02 h.symm
    · exact hi12 h.symm
    · exact hi23 h
  have hadj03 : VoronoiAdjacent D.center i0 i3 :=
    adjacent_of_face D f2 hi03 (by rw [hf2_val]; simp) (by rw [hf2_val]; simp)
  obtain ⟨hdir1, _, _⟩ := ear_face_structure D hQ.1
  obtain ⟨_, hGap1, hAngL1, hAngR1, hAngE1⟩ := ear_excision_geometric_identities D hU hQ.1
  obtain ⟨g2, hg2⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half k0
  obtain ⟨_, _, hg2a, hg2b, _, _, _, _⟩ := directed_edge_owners D.normalizedCover g2 hg2
  have hg2_eq : g2 = f2 := boundaryEdgeFace_unique D k0 hg2a hg2b
  rw [hg2_eq, ownerNext_ownerPrev] at hg2
  obtain ⟨hdir2, hor2_unsc⟩ := face_dir_from_edge_and_val D f2 hi01 hi13 hi03.symm hf2_val hg2
  have hor2_sc : 0 < orient (scaledCenter D i0) (scaledCenter D i1) (scaledCenter D i3) :=
    orient_scaled_pos D hU hor2_unsc
  have hch13 := chain_polar_span_eq D hU k1 (r := 2) (by omega) (by omega)
  have hch03 := chain_polar_span_eq D hU k0 (r := 3) (by omega) (by omega)
  rw [ownerStep_two_ownerPrev] at hch13
  rw [hk3] at hch03
  have hB4 := lemma_B4_ccw_order D hU
  have hcr01 : 0 < cross (scaledCenter D i0) (scaledCenter D i1) := by
    have := hB4.2.1 k0; rwa [ownerNext_ownerPrev] at this
  have hcr13 : 0 < cross (scaledCenter D i1) (scaledCenter D i3) := hch13.1
  have hcr03 : 0 < cross (scaledCenter D i0) (scaledCenter D i3) := hch03.1
  have hGap3 : Geometry.Basic.SignedAngle.value (scaledCenter D i0) (scaledCenter D i3) =
      scaledPolarGap D k0 + scaledPolarGap D k1 + scaledPolarGap D k2 := by
    have hv := hch03.2.1
    change _ = ∑ t : Fin 3, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_three] at hv
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hv
    have hs0 : ownerStep D 0 k0 = k0 := rfl
    rw [hs0, hk1, hk2] at hv
    linarith
  let P0 := scaledCenter D i0
  let P1 := scaledCenter D i1
  let P2 := scaledCenter D i2
  let P3 := scaledCenter D i3
  have hfa2_0 : faceVertexAngle f2 i0 = angle (vsub P1 P0) (vsub P3 P0) := by
    have hm : i0 ∈ f2.val := by rw [hf2_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi01.symm hi03.symm hi13 hf2_val]
    exact scaled_angle_eq D hU i0 i1 i3
  have hfa2_1 : faceVertexAngle f2 i1 = angle (vsub P3 P1) (vsub P0 P1) := by
    have hm : i1 ∈ f2.val := by rw [hf2_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi13.symm hi01 hi03.symm
      (by rw [hf2_val]; ext x; simp; tauto)]
    exact scaled_angle_eq D hU i1 i3 i0
  have hfa2_3 : faceVertexAngle f2 i3 = angle (vsub P0 P3) (vsub P1 P3) := by
    have hm : i3 ∈ f2.val := by rw [hf2_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨f2, hm⟩ hi03 hi13 hi01
      (by rw [hf2_val]; ext x; simp; tauto)]
    exact scaled_angle_eq D hU i3 i0 i1
  have hAng0 : faceVertexAngle f2 i0 + angle (vsub (0, 0) P0) (vsub P3 P0) =
      starAngleLeft D k0 := by
    have hc1 : 0 < cross (vsub P1 P0) (vsub P3 P0) := hor2_sc
    have hc2 : 0 < cross (vsub P3 P0) (vsub (0, 0) P0) := by
      have hid : cross (vsub P3 P0) (vsub (0, 0) P0) = cross P0 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub P1 P0) (vsub (0, 0) P0) := by
      have hid : cross (vsub P1 P0) (vsub (0, 0) P0) = cross P0 P1 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfa2_0]
    rw [angle_symm (vsub P3 P0) (vsub (0, 0) P0)] at hadd
    have hsym0 : angle (vsub P1 P0) (vsub (0, 0) P0) = starAngleLeft D k0 := by
      unfold starAngleLeft; rw [ownerNext_ownerPrev]; exact angle_symm _ _
    linear_combination hadd + hsym0
  have hAng3 : angle (vsub P0 P3) (vsub (0, 0) P3) + faceVertexAngle f2 i3 +
      faceVertexAngle f1 i3 = starAngleRight D k2 := by
    have hc1 : 0 < cross (vsub (0, 0) P3) (vsub P0 P3) := by
      have hid : cross (vsub (0, 0) P3) (vsub P0 P3) = cross P0 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc2 : 0 < cross (vsub P0 P3) (vsub P1 P3) := by
      have hid : cross (vsub P0 P3) (vsub P1 P3) = orient P0 P1 P3 := by
        dsimp [orient, cross, vsub]; ring
      rwa [hid]
    have hc3 : 0 < cross (vsub (0, 0) P3) (vsub P1 P3) := by
      have hid : cross (vsub (0, 0) P3) (vsub P1 P3) = cross P1 P3 := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hadd := angle_add_of_cross_pos hc1 hc2 hc3
    rw [hfa2_3]
    rw [angle_symm (vsub (0, 0) P3) (vsub P0 P3),
      angle_symm (vsub (0, 0) P3) (vsub P1 P3)] at hadd
    dsimp only [P1, P3, i1, i3, k1, k3] at hadd hAngR1 ⊢
    linear_combination hAngR1 + hadd
  have hAng1 : faceVertexAngle f1 i1 + faceVertexAngle f2 i1 =
      starAngleLeft D k1 + starAngleRight D k0 := by
    have htri2 : faceVertexAngle f2 i0 + faceVertexAngle f2 i1 + faceVertexAngle f2 i3 = Real.pi := by
      rw [hfa2_0, hfa2_1, hfa2_3]
      exact triangle_angle_sum (ne_of_gt hor2_sc)
    have hpos_sq (p q : Point) (hcr : 0 < cross p q) : 0 < sqDist p q := by
      by_contra! h0
      have hz : sqDist p q = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
      have heq : p = q := by apply Prod.ext <;> dsimp [sqDist] at hz <;> nlinarith only [hz]
      rw [heq] at hcr; dsimp [cross] at hcr; linarith only [hcr]
    have hlen0 : 0 < length P0 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k0
    have hlen1 : 0 < length P1 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k1
    have hlen3 : 0 < length P3 := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k3
    have hs01 := star_angle_sum_eq_pi hlen0 hlen1 (hpos_sq P0 P1 hcr01)
    have hs13 := star_angle_sum_eq_pi hlen1 hlen3 (hpos_sq P1 P3 hcr13)
    have hs03 := star_angle_sum_eq_pi hlen0 hlen3 (hpos_sq P0 P3 hcr03)
    have hg01 : angle P0 P1 = scaledPolarGap D k0 := by
      unfold scaledPolarGap Geometry.Basic.SignedAngle.value
      rw [ownerNext_ownerPrev]; symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr01.le h
    have hg13 : angle P1 P3 = Geometry.Basic.SignedAngle.value P1 P3 := by
      unfold Geometry.Basic.SignedAngle.value
      symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr13.le h
    have hg03 : angle P0 P3 = Geometry.Basic.SignedAngle.value P0 P3 := by
      unfold Geometry.Basic.SignedAngle.value
      symm; rw [ite_eq_left_iff]; intro h; exact absurd hcr03.le h
    have hL01 : angle (vsub (0, 0) P0) (vsub P1 P0) = starAngleLeft D k0 := by
      unfold starAngleLeft; rw [ownerNext_ownerPrev]
    have hR01 : angle (vsub P0 P1) (vsub (0, 0) P1) = starAngleRight D k0 := by
      unfold starAngleRight; rw [ownerNext_ownerPrev]
    rw [hg01, hL01, hR01] at hs01
    rw [hg13] at hs13
    rw [hg03] at hs03
    dsimp only [P0, P1, P3, i0, i1, i3, k0, k1, k2, k3, f1, f2] at hGap1 hGap3 hAngL1 hAngR1 hAng0 hAng3 htri2 hs01 hs13 hs03 ⊢
    linear_combination htri2 + hs03 - hs01 - hs13 + hGap1 - hGap3 + hAngL1 + hAngR1 - hAng0 - hAng3
  refine ⟨hf1_ne_f2, hk3, hadj03, ?_⟩
  have hF1 := dualFaceWeight_three_verts D W f1 hi12 hi23 hi13.symm hf1_val hdir1
  have hF2 := dualFaceWeight_three_verts D W f2 hi01 hi13 hi03.symm hf2_val hdir2
  have hFlx13 := flux_swap_neg D W i1 i3
  have hFlx03 := flux_swap_neg D W i0 i3
  have hAreaSum :
      (cross P1 P2 + cross P2 P3 + cross P3 P1) / (2 * upperRadius ^ 2) +
      (cross P0 P1 + cross P1 P3 + cross P3 P0) / (2 * upperRadius ^ 2) -
      (scaledSectorArea D k0 / upperRadius ^ 2 + scaledSectorArea D k1 / upperRadius ^ 2 +
        scaledSectorArea D k2 / upperRadius ^ 2) =
      -(cross P0 P3 / (2 * upperRadius ^ 2)) := by
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
      scaledSectorArea_eq_half_cross, ownerNext_ownerPrev, ownerNext_ownerPrev,
      div_div, div_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
    have hs1 : cross P3 P1 = -cross P1 P3 := by dsimp [cross]; ring
    have hs2 : cross P3 P0 = -cross P0 P3 := by dsimp [cross]; ring
    rw [hs1, hs2]; ring
  dsimp only [dualStepBoundaryWeight, dualBoundaryWeight]
  rw [hk3, hF1, hF2, ownerNext_ownerPrev, ownerNext_ownerPrev]
  dsimp only [P0, P1, P2, P3, i0, i1, i2, i3, k0, k1, k2, k3, f1, f2, exc] at hAreaSum hGap3 hAng0 hAng1 hAngE1 hAng3 hFlx13 hFlx03 ⊢
  linear_combination (W.L * hGap3 - W.p (D.boundary.owner (ownerPrev D (ownerPrev D kEar))) * hAng0 - W.p (D.boundary.owner (ownerPrev D kEar)) * hAng1 - W.p (D.boundary.owner kEar) * hAngE1 - W.p (D.boundary.owner (D.boundary.next kEar)) * hAng3 - hAreaSum - hFlx13 - hFlx03)

/-! ### Excision 3: Degree-4 Attached Leaf (`a = 1`, `T_pad` CCW/CW & `C_leaf`) -/

/-- Concrete geometric degree-4 attached leaf on `D`: a shell site `x` with
unique interior neighbor `p` and three consecutive boundary owners
`(O_{k0}, O_{k1}, O_{k2})`, surrounded by four positively oriented Delaunay
faces `f1 = (p, a, x)`, `f2 = (x, a, b)`, `f3 = (x, b, q)`, `f4 = (x, q, p)`. -/
structure PhysicalLeaf4 {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  x : Fin D.m
  p : Fin D.m
  k0 : Fin D.B
  x_shell : x ∈ ShellSites D
  p_int : p ∈ D.interiorSites
  p_ne_x : p ≠ x
  f1 : D.Face
  f2 : D.Face
  f3 : D.Face
  f4 : D.Face
  hf1_val : f1.val = {p, D.boundary.owner k0, x}
  hf2_val : f2.val = {x, D.boundary.owner k0, D.boundary.owner (D.boundary.next k0)}
  hf3_val : f3.val = {x, D.boundary.owner (D.boundary.next k0), D.boundary.owner (ownerStep D 2 k0)}
  hf4_val : f4.val = {x, D.boundary.owner (ownerStep D 2 k0), p}
  hf1_dir : (p, D.boundary.owner k0) ∈ directedEdges (positiveTriangle f1)
  hf2_dir : (D.boundary.owner k0, D.boundary.owner (D.boundary.next k0)) ∈
    directedEdges (positiveTriangle f2)
  hf3_dir : (D.boundary.owner (D.boundary.next k0), D.boundary.owner (ownerStep D 2 k0)) ∈
    directedEdges (positiveTriangle f3)
  hf4_dir : (D.boundary.owner (ownerStep D 2 k0), p) ∈ directedEdges (positiveTriangle f4)
  hIncX : incidentFaces D x = {f1, f2, f3, f4}
  hIncB : incidentFaces D (D.boundary.owner (D.boundary.next k0)) = {f2, f3}

theorem PhysicalLeaf4.sites_distinct {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (lf : PhysicalLeaf4 D) :
    let a := D.boundary.owner lf.k0
    let b := D.boundary.owner (D.boundary.next lf.k0)
    let q := D.boundary.owner (ownerStep D 2 lf.k0)
    lf.p ≠ a ∧ lf.p ≠ b ∧ lf.p ≠ q ∧ lf.x ≠ a ∧ lf.x ≠ b ∧ lf.x ≠ q ∧
    a ≠ b ∧ b ≠ q ∧ a ≠ q := by
  intro a b q
  have hd := boundary_four_distinct D lf.k0
  have hk1 : ownerStep D 1 lf.k0 = D.boundary.next lf.k0 := rfl
  have hab : a ≠ b := D.owner_injective.ne (hk1 ▸ hd.1)
  have hbq : b ≠ q := D.owner_injective.ne (hk1 ▸ hd.2.2.2.1)
  have haq : a ≠ q := D.owner_injective.ne hd.2.1
  have hnb (v : Fin D.m) (hv : v ∈ D.interiorSites) (k : Fin D.B) : v ≠ D.boundary.owner k := by
    intro h; exact (mem_interiorSites_iff D v).mp hv (h ▸ D.boundary.owner_boundary k)
  have hx_int : lf.x ∈ D.interiorSites := ShellSites_subset_interior D lf.x_shell
  exact ⟨hnb lf.p lf.p_int lf.k0, hnb lf.p lf.p_int _, hnb lf.p lf.p_int _,
    hnb lf.x hx_int lf.k0, hnb lf.x hx_int _, hnb lf.x hx_int _, hab, hbq, haq⟩

theorem PhysicalLeaf4.faces_distinct {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (lf : PhysicalLeaf4 D) :
    lf.f1 ≠ lf.f2 ∧ lf.f1 ≠ lf.f3 ∧ lf.f1 ≠ lf.f4 ∧
    lf.f2 ≠ lf.f3 ∧ lf.f2 ≠ lf.f4 ∧ lf.f3 ≠ lf.f4 := by
  obtain ⟨hpa, hpb, hpq, hxa, hxb, hxq, hab, hbq, haq⟩ := lf.sites_distinct
  have hnot (f g : D.Face) (v : Fin D.m) (hv : v ∈ f.val) (hnv : v ∉ g.val) : f ≠ g :=
    fun h => hnv (h ▸ hv)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hnot lf.f1 lf.f2 lf.p (by rw [lf.hf1_val]; simp)
      (by rw [lf.hf2_val]; simp [lf.p_ne_x, hpa, hpb])
  · exact hnot lf.f1 lf.f3 lf.p (by rw [lf.hf1_val]; simp)
      (by rw [lf.hf3_val]; simp [lf.p_ne_x, hpb, hpq])
  · exact hnot lf.f1 lf.f4 (D.boundary.owner lf.k0) (by rw [lf.hf1_val]; simp)
      (by rw [lf.hf4_val]; simp [hxa.symm, haq, hpa.symm])
  · exact hnot lf.f2 lf.f3 (D.boundary.owner lf.k0) (by rw [lf.hf2_val]; simp)
      (by rw [lf.hf3_val]; simp [hxa.symm, hab, haq])
  · exact hnot lf.f2 lf.f4 (D.boundary.owner lf.k0) (by rw [lf.hf2_val]; simp)
      (by rw [lf.hf4_val]; simp [hxa.symm, haq, hpa.symm])
  · exact (hnot lf.f4 lf.f3 lf.p (by rw [lf.hf4_val]; simp)
      (by rw [lf.hf3_val]; simp [lf.p_ne_x, hpb, hpq])).symm

theorem PhysicalLeaf4.adjacencies {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    (lf : PhysicalLeaf4 D) :
    VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) ∧
    VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 2 lf.k0)) ∧
    VoronoiAdjacent D.center (D.boundary.owner lf.k0) lf.x ∧
    VoronoiAdjacent D.center lf.x (D.boundary.owner (ownerStep D 2 lf.k0)) := by
  obtain ⟨hpa, _, hpq, hxa, _, hxq, _, _, _⟩ := lf.sites_distinct
  exact ⟨adjacent_of_face D lf.f1 hpa (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp),
    adjacent_of_face D lf.f4 hpq (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp),
    adjacent_of_face D lf.f1 hxa.symm (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp),
    adjacent_of_face D lf.f3 hxq (by rw [lf.hf3_val]; simp) (by rw [lf.hf3_val]; simp)⟩

/-- Exact CCW and CW angle conservation identities for excising a degree-4
attached leaf `lf: PhysicalLeaf4 D` into the virtual triangle `T_pad(P, A, Q)`
and virtual leaf chord `C_leaf(A, Q)`. -/
theorem leaf4_pad_angle_identities {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (lf : PhysicalLeaf4 D) :
    let k0 := lf.k0
    let k1 := D.boundary.next k0
    let k2 := ownerStep D 2 k0
    let P := scaledCenter D lf.p
    let A := scaledCenter D (D.boundary.owner k0)
    let Q := scaledCenter D (D.boundary.owner k2)
    let θ := angle (vsub A P) (vsub Q P)
    let θA := angle (vsub P A) (vsub Q A)
    let θD := Real.pi - θ - θA
    let padP := if 0 ≤ orient P A Q then θ else 2 * Real.pi - θ
    let padA := if 0 ≤ orient P A Q then θA else -θA
    let padQ := if 0 ≤ orient P A Q then θD else -θD
    let ηL := angle (vsub (0, 0) A) (vsub Q A)
    let ηR := angle (vsub A Q) (vsub (0, 0) Q)
    faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p = padP ∧
    faceVertexAngle lf.f1 (D.boundary.owner k0) + faceVertexAngle lf.f2 (D.boundary.owner k0) -
      starAngleLeft D k0 = padA - ηL ∧
    faceVertexAngle lf.f3 (D.boundary.owner k2) + faceVertexAngle lf.f4 (D.boundary.owner k2) -
      starAngleRight D k1 = padQ - ηR ∧
    faceVertexAngle lf.f1 lf.x + faceVertexAngle lf.f2 lf.x +
      faceVertexAngle lf.f3 lf.x + faceVertexAngle lf.f4 lf.x = 2 * Real.pi ∧
    faceVertexAngle lf.f2 (D.boundary.owner k1) + faceVertexAngle lf.f3 (D.boundary.owner k1) =
      starAngleLeft D k1 + starAngleRight D k0 := by
  intro k0 k1 k2 P A Q θ θA θD padP padA padQ ηL ηR
  obtain ⟨hpa, hpb, hpq, hxa, hxb, hxq, hab, hbq, haq⟩ := lf.sites_distinct
  obtain ⟨hf12, hf13, hf14, hf23, hf24, hf34⟩ := lf.faces_distinct
  let ia := D.boundary.owner k0
  let ib := D.boundary.owner k1
  let iq := D.boundary.owner k2
  let B := scaledCenter D ib
  let X := scaledCenter D lf.x
  -- Extract positive orientations of all four faces
  obtain ⟨_, hor1_u⟩ := face_dir_from_edge_and_val D lf.f1 hpa hxa.symm lf.p_ne_x.symm
    lf.hf1_val lf.hf1_dir
  obtain ⟨_, hor2_u⟩ := face_dir_from_edge_and_val D lf.f2 hab hxb.symm hxa
    (by rw [lf.hf2_val]; ext z; simp; tauto) lf.hf2_dir
  obtain ⟨_, hor3_u⟩ := face_dir_from_edge_and_val D lf.f3 hbq hxq.symm hxb
    (by rw [lf.hf3_val]; ext z; simp; tauto) lf.hf3_dir
  obtain ⟨_, hor4_u⟩ := face_dir_from_edge_and_val D lf.f4 hpq.symm lf.p_ne_x hxq
    (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
  have hor1 : 0 < orient P A X := orient_scaled_pos D hU hor1_u
  have hor2 : 0 < orient A B X := orient_scaled_pos D hU hor2_u
  have hor3 : 0 < orient B Q X := orient_scaled_pos D hU hor3_u
  have hor4 : 0 < orient Q P X := orient_scaled_pos D hU hor4_u
  -- Express all relevant faceVertexAngles on scaled centers
  have hf1_p : faceVertexAngle lf.f1 lf.p = angle (vsub A P) (vsub X P) := by
    have hm : lf.p ∈ lf.f1.val := by rw [lf.hf1_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨lf.f1, hm⟩ hpa.symm lf.p_ne_x.symm hxa.symm lf.hf1_val]
    exact scaled_angle_eq D hU lf.p ia lf.x
  have hf4_p : faceVertexAngle lf.f4 lf.p = angle (vsub X P) (vsub Q P) := by
    have hm : lf.p ∈ lf.f4.val := by rw [lf.hf4_val]; simp
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨lf.f4, hm⟩ lf.p_ne_x.symm hpq.symm hxq
      (by rw [lf.hf4_val]; ext z; simp; tauto)]
    exact scaled_angle_eq D hU lf.p lf.x iq
  have hf1_a : faceVertexAngle lf.f1 ia = angle (vsub X A) (vsub P A) := by
    have hm : ia ∈ lf.f1.val := by rw [lf.hf1_val]; simp [ia, k0]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    rw [faceAngle_eq_of_vertices ⟨lf.f1, hm⟩ hxa hpa lf.p_ne_x.symm
      (by rw [lf.hf1_val]; ext z; simp only [ia, k0, Finset.mem_insert, Finset.mem_singleton]; tauto)]
    exact scaled_angle_eq D hU ia lf.x lf.p
  have hf2_a : faceVertexAngle lf.f2 ia = angle (vsub B A) (vsub X A) := by
    have hm : ia ∈ lf.f2.val := by rw [lf.hf2_val]; simp [ia, k0]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    have hv : lf.f2.val = {ia, ib, lf.x} := by rw [lf.hf2_val, finset_triple_rot1]
    rw [faceAngle_eq_of_vertices ⟨lf.f2, hm⟩ hab.symm hxa hxb.symm hv]
    exact scaled_angle_eq D hU ia ib lf.x
  have hf3_q : faceVertexAngle lf.f3 iq = angle (vsub X Q) (vsub B Q) := by
    have hm : iq ∈ lf.f3.val := by rw [lf.hf3_val]; simp [iq, k2, k0]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    have hv : lf.f3.val = {iq, lf.x, ib} := by rw [lf.hf3_val, finset_triple_rot2]
    rw [faceAngle_eq_of_vertices ⟨lf.f3, hm⟩ hxq hbq hxb hv]
    exact scaled_angle_eq D hU iq lf.x ib
  have hf4_q : faceVertexAngle lf.f4 iq = angle (vsub P Q) (vsub X Q) := by
    have hm : iq ∈ lf.f4.val := by rw [lf.hf4_val]; simp [iq, k2, k0]
    simp only [faceVertexAngle, hm, ↓reduceDIte]
    have hv : lf.f4.val = {iq, lf.p, lf.x} := by rw [lf.hf4_val, finset_triple_rot1]
    rw [faceAngle_eq_of_vertices ⟨lf.f4, hm⟩ hpq hxq lf.p_ne_x hv]
    exact scaled_angle_eq D hU iq lf.p lf.x
  -- 1. Full 2π around x and boundary sum around b
  have hSumX : faceVertexAngle lf.f1 lf.x + faceVertexAngle lf.f2 lf.x +
      faceVertexAngle lf.f3 lf.x + faceVertexAngle lf.f4 lf.x = 2 * Real.pi := by
    have hfull := angle_sum_eq_two_pi D.normalizedCover
      ((mem_interiorSites_iff D lf.x).mp (ShellSites_subset_interior D lf.x_shell))
    rw [← sum_faceVertexAngle_over_faces lf.x] at hfull
    have hfilt : (∑ f : D.Face, faceVertexAngle f lf.x) =
        ∑ f ∈ incidentFaces D lf.x, faceVertexAngle f lf.x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
      have hnm : lf.x ∉ f.val := by
        simpa [incidentFaces, actualDelaunayFaces] using hf
      simp [faceVertexAngle, hnm]
    rw [hfilt, lf.hIncX] at hfull
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hf12, hf13, hf14, hf23, hf24, hf34, or_self, not_false_eq_true,
      Finset.sum_singleton] at hfull
    linarith
  have hSumB : faceVertexAngle lf.f2 ib + faceVertexAngle lf.f3 ib =
      starAngleLeft D k1 + starAngleRight D k0 := by
    have hfull := boundary_owner_angle_sum D hU k1
    rw [ownerPrev_ownerNext, ← sum_faceVertexAngle_over_faces ib] at hfull
    have hfilt : (∑ f : D.Face, faceVertexAngle f ib) =
        ∑ f ∈ incidentFaces D ib, faceVertexAngle f ib := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
      have hnm : ib ∉ f.val := by
        simpa [incidentFaces, actualDelaunayFaces] using hf
      simp [faceVertexAngle, hnm]
    rw [hfilt, lf.hIncB] at hfull
    simp only [Finset.sum_insert, Finset.mem_singleton, hf23, not_false_eq_true,
      Finset.sum_singleton] at hfull
    exact hfull
  -- 2. Vertex P identity (both CCW and CW, including orient = 0)
  have hcrP1 : 0 < cross (vsub A P) (vsub X P) := hor1
  have hcrP2 : 0 < cross (vsub X P) (vsub Q P) := by
    have hid : cross (vsub X P) (vsub Q P) = orient Q P X := by dsimp [orient, cross, vsub]; ring
    rwa [hid]
  have hlenAP : 0 < length (vsub A P) := (lengths_pos_of_cross_pos hcrP1).1
  have hlenQP : 0 < length (vsub Q P) := (lengths_pos_of_cross_pos hcrP2).2
  have hAngP : faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p = padP := by
    obtain ⟨α, hα⟩ := exists_polar_rep hlenAP
    have hX := polar_step_pos hcrP1 hα
    have hQ := polar_step_pos hcrP2 hX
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
        rw [dot_polar]; ring_nf
      have hmul : length (vsub A P) * length (vsub Q P) ≠ 0 := (mul_pos hlenAP hlenQP).ne'
      exact mul_left_cancel₀ hmul (by linarith only [hgm, hdp])
    have hsin : orient P A Q = length (vsub A P) * length (vsub Q P) * Real.sin φ := by
      change cross (vsub A P) (vsub Q P) = _
      conv_lhs => rw [hα, hQ']
      rw [cross_polar]; ring_nf
    rw [hf1_p, hf4_p]
    change φ = padP
    unfold padP
    by_cases hor : 0 ≤ orient P A Q
    · simp only [hor, ↓reduceIte]
      have hsin_nn : 0 ≤ Real.sin φ := by
        have hpos := mul_pos hlenAP hlenQP
        nlinarith only [hpos, hsin, hor]
      have hφ_le_pi : φ ≤ Real.pi := by
        by_contra hgt
        have hsp := Real.sin_pos_of_pos_of_lt_pi (x := φ - Real.pi)
          (by linarith only [lt_of_not_ge hgt]) (by linarith only [hφ_lt])
        rw [Real.sin_sub_pi] at hsp
        linarith only [hsin_nn, hsp]
      have h := congrArg Real.arccos hcos
      rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
        Real.arccos_cos hφ_pos.le hφ_le_pi] at h
      exact h.symm
    · simp only [hor, ↓reduceIte]
      have horNeg : orient P A Q < 0 := lt_of_not_ge hor
      have hsin_neg : Real.sin φ < 0 := by
        have hpos := mul_pos hlenAP hlenQP
        nlinarith only [hpos, hsin, horNeg]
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
  -- 3. Sum identity e_A + e_Q = 0 from total triangle & star angle sums
  have hB4 := lemma_B4_ccw_order D hU
  have hch2 := chain_polar_span_eq D hU k0 (r := 2) (by omega) (by omega)
  have hcrAB : 0 < cross A B := hB4.2.1 k0
  have hcrBQ : 0 < cross B Q := hB4.2.1 k1
  have hcrAQ : 0 < cross A Q := hch2.1
  have hGap2 : Geometry.Basic.SignedAngle.value A Q = scaledPolarGap D k0 + scaledPolarGap D k1 := by
    have hv := hch2.2.1
    change _ = ∑ t : Fin 2, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_two] at hv
    simp only [Fin.val_zero, Fin.val_one] at hv
    exact hv
  have hpos_sq (u v : Point) (hcr : 0 < cross u v) : 0 < sqDist u v := by
    by_contra! h0
    have hz : sqDist u v = 0 := le_antisymm h0 (by dsimp [sqDist]; positivity)
    have heq : u = v := by apply Prod.ext <;> dsimp [sqDist] at hz <;> nlinarith only [hz]
    rw [heq] at hcr; dsimp [cross] at hcr; linarith only [hcr]
  have hlenA : 0 < length A := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k0
  have hlenB : 0 < length B := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k1
  have hlenQ : 0 < length Q := DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaled_owner_length_pos D hU k2
  have hsAB := star_angle_sum_eq_pi hlenA hlenB (hpos_sq A B hcrAB)
  have hsBQ := star_angle_sum_eq_pi hlenB hlenQ (hpos_sq B Q hcrBQ)
  have hsAQ := star_angle_sum_eq_pi hlenA hlenQ (hpos_sq A Q hcrAQ)
  have hgAB : angle A B = scaledPolarGap D k0 := by
    unfold scaledPolarGap Geometry.Basic.SignedAngle.value
    symm; rw [ite_eq_left_iff]; intro h; exact absurd hcrAB.le h
  have hgBQ : angle B Q = scaledPolarGap D k1 := by
    unfold scaledPolarGap Geometry.Basic.SignedAngle.value
    have hk2_eq : D.boundary.next k1 = k2 := rfl
    rw [hk2_eq]; symm; rw [ite_eq_left_iff]; intro h; exact absurd hcrBQ.le h
  have hgAQ : angle A Q = Geometry.Basic.SignedAngle.value A Q := by
    unfold Geometry.Basic.SignedAngle.value
    symm; rw [ite_eq_left_iff]; intro h; exact absurd hcrAQ.le h
  have htri_sum (f : D.Face) : (∑ v : Fin D.m, faceVertexAngle f v) = Real.pi := by
    have h := sum_faceVertexAngle_over_vertices D (fun _ => 1) f
    simp only [one_mul] at h
    rw [h]
    exact triangle_angle_sum (ne_of_gt (positiveTriangle_positive D.normalizedCover f))
  have h3sum (f : D.Face) {u v w : Fin D.m} (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
      (hval : f.val = {u, v, w}) :
      faceVertexAngle f u + faceVertexAngle f v + faceVertexAngle f w = Real.pi := by
    have h := htri_sum f
    have hsub : (∑ z : Fin D.m, faceVertexAngle f z) =
        ∑ z ∈ ({u, v, w} : Finset (Fin D.m)), faceVertexAngle f z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      rw [← hval] at hz; simp [faceVertexAngle, hz]
    rw [hsub] at h
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      huv, hvw, hwu.symm, or_self, not_false_eq_true, Finset.sum_singleton] at h
    linarith
  have ht1 := h3sum lf.f1 hpa hxa.symm lf.p_ne_x.symm lf.hf1_val
  have ht2 := h3sum lf.f2 hxa hab hxb.symm lf.hf2_val
  have ht3 := h3sum lf.f3 hxb hbq hxq.symm lf.hf3_val
  have ht4 := h3sum lf.f4 hxq hpq.symm lf.p_ne_x lf.hf4_val
  have hPadSum : padP + padA + padQ = Real.pi := by
    unfold padP padA padQ
    split_ifs <;> dsimp [θD] <;> ring
  set eA : ℝ := (faceVertexAngle lf.f1 ia + faceVertexAngle lf.f2 ia - starAngleLeft D k0) -
    (padA - ηL)
  set eQ : ℝ := (faceVertexAngle lf.f3 iq + faceVertexAngle lf.f4 iq - starAngleRight D k1) -
    (padQ - ηR)
  have heSum : eA + eQ = 0 := by
    dsimp [eA, eQ]
    have hLA : angle (vsub (0, 0) A) (vsub B A) = starAngleLeft D k0 := rfl
    have hRA : angle (vsub A B) (vsub (0, 0) B) = starAngleRight D k0 := rfl
    have hLB : angle (vsub (0, 0) B) (vsub Q B) = starAngleLeft D k1 := rfl
    have hRB : angle (vsub B Q) (vsub (0, 0) Q) = starAngleRight D k1 := rfl
    rw [hgAB, hLA, hRA] at hsAB
    rw [hgBQ, hLB, hRB] at hsBQ
    rw [hgAQ] at hsAQ
    dsimp only [A, B, Q, ia, ib, iq, k0, k1, k2, ηL, ηR] at ht1 ht2 ht3 ht4 hSumX hSumB hAngP hPadSum hsAB hsBQ hsAQ hGap2 ⊢
    linear_combination ht1 + ht2 + ht3 + ht4 - hSumX - hSumB - hAngP - hPadSum - hsAB - hsBQ + hsAQ - hGap2
  -- 4. Bounds on δ1 at A and γ1 at Q via `boundary_owner_angle_sum`
  have hA_le : faceVertexAngle lf.f1 ia + faceVertexAngle lf.f2 ia ≤
      starAngleLeft D k0 + starAngleRight D (ownerPrev D k0) := by
    have hfull := boundary_owner_angle_sum D hU k0
    rw [← sum_faceVertexAngle_over_faces ia] at hfull
    rw [← hfull]
    have hsub : (∑ f ∈ ({lf.f1, lf.f2} : Finset D.Face), faceVertexAngle f ia) ≤
        ∑ f ∈ (Finset.univ : Finset D.Face), faceVertexAngle f ia :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ => by
        unfold faceVertexAngle; split_ifs
        · exact (angle_mem_Icc _ _).1
        · exact le_rfl)
    simpa [Finset.sum_pair hf12] using hsub
  have hQ_le : faceVertexAngle lf.f3 iq + faceVertexAngle lf.f4 iq ≤
      starAngleLeft D k2 + starAngleRight D k1 := by
    have hfull := boundary_owner_angle_sum D hU k2
    have hprev2 : ownerPrev D k2 = k1 := ownerPrev_ownerNext D k1
    rw [hprev2, ← sum_faceVertexAngle_over_faces iq] at hfull
    rw [← hfull]
    have hsub : (∑ f ∈ ({lf.f3, lf.f4} : Finset D.Face), faceVertexAngle f iq) ≤
        ∑ f ∈ (Finset.univ : Finset D.Face), faceVertexAngle f iq :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _ => by
        unfold faceVertexAngle; split_ifs
        · exact (angle_mem_Icc _ _).1
        · exact le_rfl)
    simpa [Finset.sum_pair hf34] using hsub
  have hStarLtPi (k : Fin D.B) : 0 < starAngleLeft D k ∧ starAngleLeft D k < Real.pi ∧
      0 < starAngleRight D k ∧ starAngleRight D k < Real.pi := by
    have hcr := hB4.2.1 k
    have hc1 : 0 < cross (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
        (scaledCenter D (D.boundary.owner k))) (vsub (0, 0) (scaledCenter D (D.boundary.owner k))) := by
      have hid : cross (vsub (scaledCenter D (D.boundary.owner (D.boundary.next k)))
          (scaledCenter D (D.boundary.owner k)))
          (vsub (0, 0) (scaledCenter D (D.boundary.owner k))) =
          cross (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hc2 : 0 < cross (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))
        (vsub (scaledCenter D (D.boundary.owner k))
          (scaledCenter D (D.boundary.owner (D.boundary.next k)))) := by
      have hid : cross (vsub (0, 0) (scaledCenter D (D.boundary.owner (D.boundary.next k))))
          (vsub (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k)))) =
          cross (scaledCenter D (D.boundary.owner k))
            (scaledCenter D (D.boundary.owner (D.boundary.next k))) := by dsimp [cross, vsub]; ring
      rwa [hid]
    have h1 := angle_pos_lt_pi_of_cross_pos hc1
    have h2 := angle_pos_lt_pi_of_cross_pos hc2
    rw [angle_symm] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hηL_pos : 0 < ηL ∧ ηL < Real.pi := by
    have hc : 0 < cross (vsub Q A) (vsub (0, 0) A) := by
      have hid : cross (vsub Q A) (vsub (0, 0) A) = cross A Q := by dsimp [cross, vsub]; ring
      rwa [hid]
    have h := angle_pos_lt_pi_of_cross_pos hc
    rwa [angle_symm] at h
  have hηR_pos : 0 < ηR ∧ ηR < Real.pi := by
    have hc : 0 < cross (vsub (0, 0) Q) (vsub A Q) := by
      have hid : cross (vsub (0, 0) Q) (vsub A Q) = cross A Q := by dsimp [cross, vsub]; ring
      rwa [hid]
    have h := angle_pos_lt_pi_of_cross_pos hc
    rwa [angle_symm] at h
  -- 5. Polar-phase cosine identity at vertex A: cos eA = 1
  have hcrA_B0 : 0 < cross (vsub B A) (vsub (0, 0) A) := by
    have hid : cross (vsub B A) (vsub (0, 0) A) = cross A B := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hcrA_Q0 : 0 < cross (vsub Q A) (vsub (0, 0) A) := by
    have hid : cross (vsub Q A) (vsub (0, 0) A) = cross A Q := by dsimp [cross, vsub]; ring
    rwa [hid]
  have hcrA_BX : 0 < cross (vsub B A) (vsub X A) := hor2
  have hcrA_XP : 0 < cross (vsub X A) (vsub P A) := by
    have hid : cross (vsub X A) (vsub P A) = orient P A X := by dsimp [orient, cross, vsub]; ring
    rwa [hid]
  have hf1_a_pos : 0 < faceVertexAngle lf.f1 ia := by
    rw [hf1_a]; exact (angle_pos_lt_pi_of_cross_pos hcrA_XP).1
  have hf2_a_pos : 0 < faceVertexAngle lf.f2 ia := by
    rw [hf2_a]; exact (angle_pos_lt_pi_of_cross_pos hcrA_BX).1
  have hcos_eA : Real.cos eA = 1 := by
    have hlen0A : 0 < length (vsub (0, 0) A) := (lengths_pos_of_cross_pos hcrA_B0).2
    have hlenPA : 0 < length (vsub P A) := (lengths_pos_of_cross_pos hcrA_XP).2
    obtain ⟨α0, hα0⟩ := exists_polar_rep hlen0A
    have hB_pol : vsub B A = polarPoint (length (vsub B A)) (α0 - starAngleLeft D k0) :=
      polar_step_neg hcrA_B0 hα0
    have hX_pol := polar_step_pos hcrA_BX hB_pol
    have hP_pol1 := polar_step_pos hcrA_XP hX_pol
    rw [← hf2_a, ← hf1_a] at hP_pol1
    have hQ_pol : vsub Q A = polarPoint (length (vsub Q A)) (α0 - ηL) :=
      polar_step_neg hcrA_Q0 hα0
    have hP_pol2 : vsub P A = polarPoint (length (vsub P A)) (α0 + (padA - ηL)) := by
      have hcrQP : cross (vsub Q A) (vsub P A) = orient P A Q := by
        dsimp [orient, cross, vsub]; ring
      unfold padA
      by_cases hor : 0 < orient P A Q
      · simp only [hor.le, ↓reduceIte]
        have h := polar_step_pos (hcrQP.symm ▸ hor) hQ_pol
        rw [angle_symm (vsub Q A) (vsub P A)] at h
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
      · by_cases hor0 : orient P A Q = 0
        · simp only [hor0, le_refl, ↓reduceIte]
          -- When orient P A Q = 0, P - A is collinear with Q - A; since φ_P = π,
          -- P lies strictly on segment AQ, so P - A is in the SAME direction as Q - A (θA = 0).
          have hP_phi : faceVertexAngle lf.f1 lf.p + faceVertexAngle lf.f4 lf.p = θ := by
            rw [hAngP]; unfold padP; simp [hor0]
          have hsin0 : Real.sin θ = 0 := by
            have h := cross_eq_of_nonneg (u := vsub A P) (v := vsub Q P) (le_of_eq hor0.symm)
            change orient P A Q = length (vsub A P) * length (vsub Q P) * Real.sin θ at h
            rw [hor0] at h
            exact (mul_eq_zero.mp h.symm).resolve_left (mul_pos hlenAP hlenQP).ne'
          have hθ_pi : θ = Real.pi := by
            have hθ_pos : 0 < θ := by
              rw [← hP_phi, hf1_p, hf4_p]
              linarith only [(angle_pos_lt_pi_of_cross_pos hcrP1).1,
                (angle_pos_lt_pi_of_cross_pos hcrP2).1]
            have hcos2 : Real.cos θ ^ 2 = 1 := by
              have := Real.sin_sq_add_cos_sq θ; rw [hsin0] at this; linarith only [this]
            rcases sq_eq_one_iff.mp hcos2 with hc1 | hcM1
            · have := congrArg Real.arccos hc1
              rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
                Real.arccos_one] at this
              linarith only [hθ_pos, this]
            · have := congrArg Real.arccos hcM1
              rw [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
                Real.arccos_neg_one] at this
              exact this
          have hcos_neg : Real.cos θ = -1 := by rw [hθ_pi, Real.cos_pi]
          have hdot_neg : dot (vsub A P) (vsub Q P) = -(length (vsub A P) * length (vsub Q P)) := by
            rw [gram, hcos_neg]; ring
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
          have hcosA : Real.cos θA = 1 := by
            have hgm := gram (vsub P A) (vsub Q A)
            have hlenQA : 0 < length (vsub Q A) := by linarith only [hlenAP, hlenQP, hlen_aq]
            exact mul_left_cancel₀ (mul_pos hlenPA hlenQA).ne' (by linarith only [hgm, hdot_pa_qa])
          have hθA0 : θA = 0 := by
            have h := congrArg Real.arccos hcosA
            rwa [Real.arccos_cos (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2,
              Real.arccos_one] at h
          rw [hθA0, zero_sub]
          -- Show vsub P A = (|P-A|/|Q-A|) • vsub Q A, hence same polar phase α0 - ηL
          have hlenQA : 0 < length (vsub Q A) := by linarith only [hlenAP, hlenQP, hlen_aq]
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
              linear_combination (length (vsub Q A) ^ 2 * h1 + length (vsub P A) ^ 2 * h2 - 2 * length (vsub P A) * length (vsub Q A) * h3)
            have h1 : length (vsub Q A) * (vsub P A).1 = length (vsub P A) * (vsub Q A).1 := by
              have hs1 := sq_nonneg (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1)
              have hs2 := sq_nonneg (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2)
              have hz : (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1) ^ 2 = 0 := by
                linarith only [hsq0, hs1, hs2]
              linarith only [sq_eq_zero_iff.mp hz]
            have h2 : length (vsub Q A) * (vsub P A).2 = length (vsub P A) * (vsub Q A).2 := by
              have hs1 := sq_nonneg (length (vsub Q A) * (vsub P A).1 - length (vsub P A) * (vsub Q A).1)
              have hs2 := sq_nonneg (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2)
              have hz : (length (vsub Q A) * (vsub P A).2 - length (vsub P A) * (vsub Q A).2) ^ 2 = 0 := by
                linarith only [hsq0, hs1, hs2]
              linarith only [sq_eq_zero_iff.mp hz]
            apply Prod.ext <;> dsimp [Prod.smul_mk]
            · rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ hlenQA.ne']
            · rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ hlenQA.ne']
          conv_lhs => rw [hdir_eq]; arg 2; rw [hQ_pol]
          rw [show α0 + -ηL = α0 - ηL by ring]
          apply Prod.ext <;> dsimp [polarPoint, Prod.smul_mk]
          · field_simp [hlenQA.ne']
          · field_simp [hlenQA.ne']
        · have horNeg : orient P A Q < 0 := lt_of_le_of_ne (le_of_not_gt hor) hor0
          simp only [not_le.mpr horNeg, ↓reduceIte]
          have hcrPQ : 0 < cross (vsub P A) (vsub Q A) := by
            have : cross (vsub P A) (vsub Q A) = -orient P A Q := by
              dsimp [orient, cross, vsub]; ring
            linarith
          have h := polar_step_neg hcrPQ hQ_pol
          rw [angle_symm (vsub Q A) (vsub P A)] at h
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have hdiff : (α0 - starAngleLeft D k0 + faceVertexAngle lf.f2 ia + faceVertexAngle lf.f1 ia) -
        (α0 + (padA - ηL)) = eA := by dsimp [eA]; ring
    rw [← hdiff]
    exact polar_cos_sub_eq_one hlenPA hP_pol1 hP_pol2
  -- 6. Decide eA = 0 and eQ = 0 in both CCW and CW cases.
  by_cases hor : 0 ≤ orient P A Q
  · have hpadA : padA = θA := by unfold padA; simp [hor]
    have hθA_mem := angle_mem_Icc (vsub P A) (vsub Q A)
    have hlo : -(2 * Real.pi) < eA := by
      dsimp [eA]; rw [hpadA]
      linarith only [hf1_a_pos, hf2_a_pos, (hStarLtPi k0).2.1, hθA_mem.2, hηL_pos.1]
    have hhi : eA < 2 * Real.pi := by
      dsimp [eA]; rw [hpadA]
      linarith only [hA_le, (hStarLtPi (ownerPrev D k0)).2.2.2, hθA_mem.1, hηL_pos.2]
    have heA0 : eA = 0 := cos_eq_one_Ioo_neg_two_pi_two_pi hlo hhi hcos_eA
    have heQ0 : eQ = 0 := by linarith only [heSum, heA0]
    exact ⟨hAngP, by dsimp [eA] at heA0; linarith only [heA0],
      by dsimp [eQ] at heQ0; linarith only [heQ0], hSumX, hSumB⟩
  · have horNeg : orient P A Q < 0 := lt_of_not_ge hor
    have hpadA : padA = -θA := by unfold padA; simp [hor]
    have hpadQ : padQ = -θD := by unfold padQ; simp [hor]
    -- Also prove cos eQ = 1 at vertex Q.
    have hcrQ_0B : 0 < cross (vsub (0, 0) Q) (vsub B Q) := by
      have hid : cross (vsub (0, 0) Q) (vsub B Q) = cross B Q := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hcrQ_0A : 0 < cross (vsub (0, 0) Q) (vsub A Q) := by
      have hid : cross (vsub (0, 0) Q) (vsub A Q) = cross A Q := by dsimp [cross, vsub]; ring
      rwa [hid]
    have hcrQ_XB : 0 < cross (vsub X Q) (vsub B Q) := by
      have hid : cross (vsub X Q) (vsub B Q) = orient B Q X := by dsimp [orient, cross, vsub]; ring
      rwa [hid]
    have hcrQ_PX : 0 < cross (vsub P Q) (vsub X Q) := hor4
    have hf3_q_pos : 0 < faceVertexAngle lf.f3 iq := by
      rw [hf3_q]; exact (angle_pos_lt_pi_of_cross_pos hcrQ_XB).1
    have hf4_q_pos : 0 < faceVertexAngle lf.f4 iq := by
      rw [hf4_q]; exact (angle_pos_lt_pi_of_cross_pos hcrQ_PX).1
    have hθD_eq : θD = angle (vsub A Q) (vsub P Q) := by
      have htri := triangle_angle_sum (ne_of_lt horNeg)
      rw [angle_symm (vsub Q A) (vsub P A), angle_symm (vsub P Q) (vsub A Q)] at htri
      dsimp [θD, θ, θA]
      linarith only [htri]
    have hcos_eQ : Real.cos eQ = 1 := by
      have hlen0Q : 0 < length (vsub (0, 0) Q) := (lengths_pos_of_cross_pos hcrQ_0B).1
      have hlenPQ : 0 < length (vsub P Q) := (lengths_pos_of_cross_pos hcrQ_PX).1
      obtain ⟨β0, hβ0⟩ := exists_polar_rep hlen0Q
      have hB_pol : vsub B Q = polarPoint (length (vsub B Q)) (β0 + starAngleRight D k1) := by
        have h := polar_step_pos hcrQ_0B hβ0
        rw [angle_symm] at h; exact h
      have hX_pol := polar_step_neg hcrQ_XB hB_pol
      have hP_pol1 := polar_step_neg hcrQ_PX hX_pol
      rw [angle_symm (vsub B Q) (vsub X Q), ← hf3_q,
        angle_symm (vsub X Q) (vsub P Q), ← hf4_q] at hP_pol1
      have hA_pol : vsub A Q = polarPoint (length (vsub A Q)) (β0 + ηR) := by
        have h := polar_step_pos hcrQ_0A hβ0
        rw [angle_symm] at h; exact h
      have hcrQ_AP : 0 < cross (vsub A Q) (vsub P Q) := by
        have hid : cross (vsub A Q) (vsub P Q) = -orient P A Q := by
          dsimp [orient, cross, vsub]; ring
        linarith only [hid, horNeg]
      have hP_pol2 := polar_step_pos hcrQ_AP hA_pol
      rw [← hθD_eq] at hP_pol2
      have hdiff : (β0 + ηR + θD) - (β0 + starAngleRight D k1 - faceVertexAngle lf.f3 iq -
          faceVertexAngle lf.f4 iq) = eQ := by dsimp [eQ]; rw [hpadQ]; ring
      rw [← hdiff]
      exact polar_cos_sub_eq_one hlenPQ hP_pol2 hP_pol1
    have hθA_mem := angle_mem_Icc (vsub P A) (vsub Q A)
    have hθD_mem : 0 ≤ θD ∧ θD ≤ Real.pi := by rw [hθD_eq]; exact angle_mem_Icc _ _
    have heA_cases := cos_eq_one_Ioo_neg_pi_three_pi
      (by dsimp [eA]; rw [hpadA]; linarith only [hf1_a_pos, hf2_a_pos, (hStarLtPi k0).2.1, hθA_mem.1, hηL_pos.1])
      (by dsimp [eA]; rw [hpadA]; linarith only [hA_le, (hStarLtPi (ownerPrev D k0)).2.2.2, hθA_mem.2, hηL_pos.2])
      hcos_eA
    have heQ_cases := cos_eq_one_Ioo_neg_pi_three_pi
      (by dsimp [eQ]; rw [hpadQ]; linarith only [hf3_q_pos, hf4_q_pos, (hStarLtPi k1).2.2.2, hθD_mem.1, hηR_pos.1])
      (by dsimp [eQ]; rw [hpadQ]; linarith only [hQ_le, (hStarLtPi k2).2.1, hθD_mem.2, hηR_pos.2])
      hcos_eQ
    have heA0 : eA = 0 := by rcases heA_cases with h1 | h1 <;> rcases heQ_cases with h2 | h2 <;> linarith only [h1, h2, heSum, Real.pi_pos]
    have heQ0 : eQ = 0 := by linarith only [heSum, heA0]
    exact ⟨hAngP, by dsimp [eA] at heA0; linarith only [heA0],
      by dsimp [eQ] at heQ0; linarith only [heQ0], hSumX, hSumB⟩

/-- Exact dual weight replacement for excising a degree-4 attached leaf
`lf: PhysicalLeaf4 D` into virtual pad `T_pad(P, A, Q)` (`physicalPadWeight`)
and 2-step leaf chord `C_leaf(A, Q)` (`dualStepBoundaryWeight ... 2`). -/
theorem leaf4_dual_difference {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (lf : PhysicalLeaf4 D) (W : GlobalDualWeights D) (pp : PadParams)
    (wLeafL wLeafR : ℝ)
    (hpP : (pp.pP : ℝ) = W.p lf.p)
    (hpA : (pp.pA : ℝ) = W.p (D.boundary.owner lf.k0))
    (hpD : (pp.pD : ℝ) = W.p (D.boundary.owner (ownerStep D 2 lf.k0)))
    (hlxAD : (pp.lxAD : ℝ) = W.lx (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 2 lf.k0)))
    (hleAD : (pp.leAD : ℝ) = W.le (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 2 lf.k0)))
    (hlxD : (pp.lxD : ℝ) = W.lx (D.boundary.owner (ownerStep D 2 lf.k0), lf.p))
    (hleD : (pp.leD : ℝ) = W.le (D.boundary.owner (ownerStep D 2 lf.k0), lf.p))
    (hlxA : (pp.lxA : ℝ) = W.lx (lf.p, D.boundary.owner lf.k0))
    (hleA : (pp.leA : ℝ) = W.le (lf.p, D.boundary.owner lf.k0)) :
    let k0 := lf.k0
    let k1 := D.boundary.next k0
    let k2 := ownerStep D 2 k0
    let exc (k : Fin D.B) : ℝ := scaledFootprintHalfAngle D (D.boundary.owner k) - alphaMax Q0
    physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
      (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner k0))
      (scaledCenter D (D.boundary.owner k2)) +
      dualStepBoundaryWeight W k0 2 wLeafL wLeafR -
      (dualFaceWeight W lf.f1 + dualFaceWeight W lf.f2 +
       dualFaceWeight W lf.f3 + dualFaceWeight W lf.f4 +
       dualBoundaryWeight W k0 + dualBoundaryWeight W k1 -
       2 * Real.pi * W.p lf.x) =
      (wLeafL - W.wL k0) * exc k0 +
      (wLeafR - W.wR k1) * exc k2 -
      (W.wL k1 + W.wR k0) * exc k1 := by
  intro k0 k1 k2 exc
  obtain ⟨hpa, hpb, hpq, hxa, hxb, hxq, hab, hbq, haq⟩ := lf.sites_distinct
  let ia := D.boundary.owner k0
  let ib := D.boundary.owner k1
  let iq := D.boundary.owner k2
  obtain ⟨hdir1, _⟩ := face_dir_from_edge_and_val D lf.f1 hpa hxa.symm lf.p_ne_x.symm
    lf.hf1_val lf.hf1_dir
  obtain ⟨hdir2, _⟩ := face_dir_from_edge_and_val D lf.f2 hab hxb.symm hxa
    (by rw [lf.hf2_val]; ext z; simp; tauto) lf.hf2_dir
  obtain ⟨hdir3, _⟩ := face_dir_from_edge_and_val D lf.f3 hbq hxq.symm hxb
    (by rw [lf.hf3_val]; ext z; simp; tauto) lf.hf3_dir
  obtain ⟨hdir4, _⟩ := face_dir_from_edge_and_val D lf.f4 hpq.symm lf.p_ne_x hxq
    (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
  have hF1 := dualFaceWeight_three_verts D W lf.f1 hpa hxa.symm lf.p_ne_x.symm lf.hf1_val hdir1
  have hF2 := dualFaceWeight_three_verts D W lf.f2 hab hxb.symm hxa
    (by rw [lf.hf2_val]; ext z; simp; tauto) hdir2
  have hF3 := dualFaceWeight_three_verts D W lf.f3 hbq hxq.symm hxb
    (by rw [lf.hf3_val]; ext z; simp; tauto) hdir3
  have hF4 := dualFaceWeight_three_verts D W lf.f4 hpq.symm lf.p_ne_x hxq
    (by rw [lf.hf4_val]; ext z; simp; tauto) hdir4
  obtain ⟨hAngP, hAngA, hAngQ, hAngX, hAngB⟩ := leaf4_pad_angle_identities D hU lf
  have hch2 := chain_polar_span_eq D hU k0 (r := 2) (by omega) (by omega)
  have hGap2 : Geometry.Basic.SignedAngle.value (scaledCenter D ia) (scaledCenter D iq) =
      scaledPolarGap D k0 + scaledPolarGap D k1 := by
    have hv := hch2.2.1
    change _ = ∑ t : Fin 2, scaledPolarGap D (ownerStep D t.val k0) at hv
    rw [Fin.sum_univ_two] at hv
    simp only [Fin.val_zero, Fin.val_one] at hv
    exact hv
  have hFlxXA := flux_swap_neg D W ia lf.x
  have hFlxXB := flux_swap_neg D W ib lf.x
  have hFlxXQ := flux_swap_neg D W iq lf.x
  have hFlxXP := flux_swap_neg D W lf.p lf.x
  have hAreaEq :
      orient (scaledCenter D lf.p) (scaledCenter D ia) (scaledCenter D iq) / (2 * upperRadius ^ 2) -
      cross (scaledCenter D ia) (scaledCenter D iq) / (2 * upperRadius ^ 2) -
      ((cross (scaledCenter D lf.p) (scaledCenter D ia) +
        cross (scaledCenter D ia) (scaledCenter D lf.x) +
        cross (scaledCenter D lf.x) (scaledCenter D lf.p)) / (2 * upperRadius ^ 2) +
       (cross (scaledCenter D ia) (scaledCenter D ib) +
        cross (scaledCenter D ib) (scaledCenter D lf.x) +
        cross (scaledCenter D lf.x) (scaledCenter D ia)) / (2 * upperRadius ^ 2) +
       (cross (scaledCenter D ib) (scaledCenter D iq) +
        cross (scaledCenter D iq) (scaledCenter D lf.x) +
        cross (scaledCenter D lf.x) (scaledCenter D ib)) / (2 * upperRadius ^ 2) +
       (cross (scaledCenter D iq) (scaledCenter D lf.p) +
        cross (scaledCenter D lf.p) (scaledCenter D lf.x) +
        cross (scaledCenter D lf.x) (scaledCenter D iq)) / (2 * upperRadius ^ 2) -
       (scaledSectorArea D k0 / upperRadius ^ 2 + scaledSectorArea D k1 / upperRadius ^ 2)) = 0 := by
    rw [scaledSectorArea_eq_half_cross, scaledSectorArea_eq_half_cross,
      div_div, div_div, mul_comm (2 : ℝ) (upperRadius ^ 2)]
    have hk2_eq : D.boundary.next k1 = k2 := rfl
    rw [hk2_eq]
    dsimp [orient, cross, vsub, ia, ib, iq]; ring
  have hLenEq (u v : Point) : (length (vsub v u) / (2 * upperRadius)) ^ 2 =
      sqDist u v / (4 * upperRadius ^ 2) := by
    rw [div_pow, length_sq]
    have hsn : sqNorm (vsub v u) = sqDist u v := by dsimp [sqNorm, vsub, sqDist]; ring
    rw [hsn]; ring
  have hLenSwapP : length (vsub (scaledCenter D iq) (scaledCenter D lf.p)) =
      length (vsub (scaledCenter D lf.p) (scaledCenter D iq)) := length_vsub_swap _ _
  have hSqSwapP : sqDist (scaledCenter D lf.p) (scaledCenter D iq) =
      sqDist (scaledCenter D iq) (scaledCenter D lf.p) := sqDist_swap _ _
  dsimp only at hF1 hF2 hF3 hF4
  dsimp only [physicalPadWeight, dualStepBoundaryWeight, dualBoundaryWeight]
  rw [hpP, hpA, hpD, hlxAD, hleAD, hlxD, hleD, hlxA, hleA,
    hLenEq, hLenEq, hLenEq, hLenSwapP, hSqSwapP, hF1, hF2, hF3, hF4]
  have hk2_eq : D.boundary.next k1 = k2 := rfl
  rw [hk2_eq]
  dsimp only [ia, ib, iq, k0, k1, k2, exc] at hAreaEq hGap2 hAngP hAngA hAngQ hAngX hAngB hFlxXA hFlxXB hFlxXQ hFlxXP ⊢
  by_cases hor : 0 ≤ orient (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
      (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0)))
  · simp only [hor, ↓reduceIte] at hAngP hAngA hAngQ ⊢
    linear_combination (hAreaEq + W.L * hGap2 - W.p lf.p * hAngP - W.p (D.boundary.owner lf.k0) * hAngA - W.p (D.boundary.owner (ownerStep D 2 lf.k0)) * hAngQ - W.p lf.x * hAngX - W.p (D.boundary.owner (D.boundary.next lf.k0)) * hAngB - hFlxXA - hFlxXB - hFlxXQ - hFlxXP)
  · simp only [hor, ↓reduceIte] at hAngP hAngA hAngQ ⊢
    linear_combination (hAreaEq + W.L * hGap2 - W.p lf.p * hAngP - W.p (D.boundary.owner lf.k0) * hAngA - W.p (D.boundary.owner (ownerStep D 2 lf.k0)) * hAngQ - W.p lf.x * hAngX - W.p (D.boundary.owner (D.boundary.next lf.k0)) * hAngB - hFlxXA - hFlxXB - hFlxXQ - hFlxXP)

/-! ### Excision 4: Eq. (17) Cut-Indicator Cancellation & Master Multi-Excision Conservation -/

/-- Exact Eq. (17) left endpoint footprint weight `(b_i - b_{i-1}) * cp`. -/
def eq17LeftWeight {B0 : ℕ} (cutBit : Fin B0 → Bool) (cp : ℝ) (i : Fin B0) : ℝ :=
  ((if cutBit i then (1 : ℝ) else 0) -
    (if cutBit ((finRotate B0).symm i) then 1 else 0)) * cp

/-- Exact Eq. (17) right endpoint footprint weight `(b_i - b_{i+1}) * cp`. -/
def eq17RightWeight {B0 : ℕ} (cutBit : Fin B0 → Bool) (cp : ℝ) (i : Fin B0) : ℝ :=
  ((if cutBit i then (1 : ℝ) else 0) -
    (if cutBit (finRotate B0 i) then 1 else 0)) * cp

/-- **Pointwise Eq. (17) Cut-Indicator Cancellation**: at every vertex `i: Fin B0`
around the surviving boundary cycle, `wL(i) + wR(prev i) = 0` identically. -/
theorem eq17_pointwise_cancel {B0 : ℕ} (cutBit : Fin B0 → Bool) (cp : ℝ) (i : Fin B0) :
    eq17LeftWeight cutBit cp i + eq17RightWeight cutBit cp ((finRotate B0).symm i) = 0 := by
  unfold eq17LeftWeight eq17RightWeight
  rw [(finRotate B0).apply_symm_apply i]
  ring

/-- Cyclic telescoping of Eq. (17) footprint-excess weights around any surviving
boundary vertex vector `v: Fin B0 → Fin D.B`. -/
theorem eq17_cycle_sum_zero {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {B0 : ℕ} (v : Fin B0 → Fin D.B) (cutBit : Fin B0 → Bool) (cp : ℝ) :
    (∑ i : Fin B0,
      (eq17LeftWeight cutBit cp i *
        (scaledFootprintHalfAngle D (D.boundary.owner (v i)) - alphaMax Q0) +
       eq17RightWeight cutBit cp i *
        (scaledFootprintHalfAngle D (D.boundary.owner (v (finRotate B0 i))) - alphaMax Q0))) = 0 := by
  rw [Finset.sum_add_distrib]
  have hR : (∑ i : Fin B0, eq17RightWeight cutBit cp i *
      (scaledFootprintHalfAngle D (D.boundary.owner (v (finRotate B0 i))) - alphaMax Q0)) =
      ∑ i : Fin B0, eq17RightWeight cutBit cp ((finRotate B0).symm i) *
        (scaledFootprintHalfAngle D (D.boundary.owner (v i)) - alphaMax Q0) := by
    rw [← Equiv.sum_comp (finRotate B0).symm]
    refine Finset.sum_congr rfl fun i _ => by rw [(finRotate B0).apply_symm_apply i]
  rw [hR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc := eq17_pointwise_cancel cutBit cp i
  linear_combination hc * (scaledFootprintHalfAngle D (D.boundary.owner (v i)) - alphaMax Q0)

/-- One surviving boundary arc on `D` after excising `e1` ears, `e2` quad caps,
and `a` attached leaves (or a `cut_mult = 4` ear-adjacent leaf). -/
inductive K4ExcisionBlock (D : RadialStrictVoronoiCover 30 radius) where
  | ordinary (k : Fin D.B)
  | singleEar (kEar : Fin D.B) (hEar : isRawOOOEars D kEar)
  | forwardQuad (kEar : Fin D.B) (hQ : isForwardQuadCap D kEar)
  | backwardQuad (kEar : Fin D.B) (hQ : isBackwardQuadCap D kEar)
  | leaf4 (lf : PhysicalLeaf4 D) (pp : PadParams)
  | leaf4Cm4 (kStart : Fin D.B) (uMid : Fin D.m) (leafSite : Fin D.m) (leafShell : leafSite ∈ ShellSites D)
      (padV : Fin D.m × Fin D.m × Fin D.m) (pp : PadParams)
      (hPA : VoronoiAdjacent D.center padV.1 padV.2.1)
      (hPD : VoronoiAdjacent D.center padV.1 padV.2.2)
      (hAu : VoronoiAdjacent D.center (D.boundary.owner kStart) uMid)
      (hUb : VoronoiAdjacent D.center uMid (D.boundary.owner (ownerStep D 3 kStart)))
      (excFaces : Finset D.Face)

def K4ExcisionBlock.startIdx {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Fin D.B
  | .ordinary k => k
  | .singleEar kEar _ => ownerPrev D kEar
  | .forwardQuad kEar _ => ownerPrev D kEar
  | .backwardQuad kEar _ => ownerPrev D (ownerPrev D kEar)
  | .leaf4 lf _ => lf.k0
  | .leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ _ => kStart

def K4ExcisionBlock.stepLen {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → ℕ
  | .ordinary _ => 1
  | .singleEar _ _ => 2
  | .forwardQuad _ _ => 3
  | .backwardQuad _ _ => 3
  | .leaf4 _ _ => 2
  | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ _ => 3

def K4ExcisionBlock.isCut {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Bool
  | .ordinary _ => false
  | _ => true

def K4ExcisionBlock.excisedBndEdges {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Finset (Fin D.B)
  | .ordinary k => {k}
  | .singleEar kEar _ => {ownerPrev D kEar, kEar}
  | .forwardQuad kEar _ => {ownerPrev D kEar, kEar, D.boundary.next kEar}
  | .backwardQuad kEar _ => {ownerPrev D (ownerPrev D kEar), ownerPrev D kEar, kEar}
  | .leaf4 lf _ => {lf.k0, D.boundary.next lf.k0}
  | .leaf4Cm4 kStart _ _ _ _ _ _ _ _ _ _ => {kStart, ownerStep D 1 kStart, ownerStep D 2 kStart}

def K4ExcisionBlock.excisedFaces {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Finset D.Face
  | .ordinary _ => ∅
  | .singleEar kEar _ => {boundaryEdgeFace D kEar}
  | .forwardQuad kEar _ => {boundaryEdgeFace D kEar, boundaryEdgeFace D (D.boundary.next kEar)}
  | .backwardQuad kEar _ => {boundaryEdgeFace D kEar, boundaryEdgeFace D (ownerPrev D (ownerPrev D kEar))}
  | .leaf4 lf _ => {lf.f1, lf.f2, lf.f3, lf.f4}
  | .leaf4Cm4 _ _ _ _ _ _ _ _ _ _ fs => fs

def K4ExcisionBlock.excisedLeaves {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → Finset (Fin D.m)
  | .leaf4 lf _ => {lf.x}
  | .leaf4Cm4 _ _ x _ _ _ _ _ _ _ _ => {x}
  | _ => ∅

def K4ExcisionBlock.padWeight {D : RadialStrictVoronoiCover 30 radius} :
    K4ExcisionBlock D → ℝ
  | .leaf4 lf pp =>
      physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
        (scaledCenter D lf.p) (scaledCenter D (D.boundary.owner lf.k0))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 lf.k0)))
  | .leaf4Cm4 _ _ _ _ padV pp _ _ _ _ _ =>
      physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
        (scaledCenter D padV.1) (scaledCenter D padV.2.1) (scaledCenter D padV.2.2)
  | _ => 0

/-- Exact zero-footprint dual difference condition for one excision block:
for `.ordinary`, `.singleEar`, `.forwardQuad`, `.backwardQuad`, and `.leaf4`,
this holds unconditionally by `singleEar_dual_difference`,
`forwardQuadCap_excision`, `backwardQuadCap_excision`, and `leaf4_dual_difference`. -/
def K4ExcisionBlock.ZeroFootprintBalance {D : RadialStrictVoronoiCover 30 radius}
    (W : GlobalDualWeights D) (blk : K4ExcisionBlock D) : Prop :=
  blk.padWeight + dualStepBoundaryWeight W blk.startIdx blk.stepLen 0 0 =
    (∑ f ∈ blk.excisedFaces, dualFaceWeight W f) +
    (∑ k ∈ blk.excisedBndEdges, dualBoundaryWeight W k) -
    2 * Real.pi * (∑ x ∈ blk.excisedLeaves, W.p x)

/-- Automatic discharge of `ZeroFootprintBalance` for `.ordinary`, `.singleEar`,
`.forwardQuad`, `.backwardQuad`, and `.leaf4` when `W.wL = 0` and `W.wR = 0`. -/
theorem K4ExcisionBlock.zeroFootprintBalance_ordinary {D : RadialStrictVoronoiCover 30 radius}
    {W : GlobalDualWeights D} (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0) (k : Fin D.B) :
    (K4ExcisionBlock.ordinary k).ZeroFootprintBalance W := by
  unfold K4ExcisionBlock.ZeroFootprintBalance K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx
    K4ExcisionBlock.stepLen K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges
    K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_empty, Finset.sum_singleton, mul_zero, sub_zero, zero_add]
  have := dualStepBoundaryWeight_one W k
  rwa [hwL k, hwR k] at this

theorem K4ExcisionBlock.zeroFootprintBalance_singleEar {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {W : GlobalDualWeights D}
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (kEar : Fin D.B) (hEar : isRawOOOEars D kEar) :
    (K4ExcisionBlock.singleEar kEar hEar).ZeroFootprintBalance W := by
  have hd := singleEar_dual_difference D hU hEar W 0 0
  have hne : ownerPrev D kEar ≠ kEar := by
    have h4 := boundary_four_distinct D (ownerPrev D kEar)
    have h1 : ownerStep D 1 (ownerPrev D kEar) = kEar := ownerNext_ownerPrev D kEar
    conv_rhs => rw [← h1]
    exact h4.1
  unfold K4ExcisionBlock.ZeroFootprintBalance K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx
    K4ExcisionBlock.stepLen K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges
    K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair hne, mul_zero, sub_zero,
    zero_add]
  simp only [hwL, hwR, sub_self, zero_mul, add_zero] at hd
  linarith

theorem K4ExcisionBlock.zeroFootprintBalance_forwardQuad {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {W : GlobalDualWeights D}
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (kEar : Fin D.B) (hQ : isForwardQuadCap D kEar) :
    (K4ExcisionBlock.forwardQuad kEar hQ).ZeroFootprintBalance W := by
  obtain ⟨hfne, _, hd⟩ := forwardQuadCap_excision D hU hQ W 0 0
  have h4 := boundary_four_distinct D (ownerPrev D kEar)
  have h1 : ownerStep D 1 (ownerPrev D kEar) = kEar := ownerNext_ownerPrev D kEar
  have h2 : ownerStep D 2 (ownerPrev D kEar) = D.boundary.next kEar := ownerStep_two_ownerPrev D kEar
  have h01 : ownerPrev D kEar ≠ kEar := by
    conv_rhs => rw [← h1]
    exact h4.1
  have h02 : ownerPrev D kEar ≠ D.boundary.next kEar := by
    conv_rhs => rw [← h2]
    exact h4.2.1
  have h12 : kEar ≠ D.boundary.next kEar := by
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h2]
    exact h4.2.2.2.1
  unfold K4ExcisionBlock.ZeroFootprintBalance K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx
    K4ExcisionBlock.stepLen K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges
    K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_empty, Finset.sum_pair hfne, mul_zero, sub_zero, zero_add]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  simp only [hwL, hwR, sub_self, zero_mul, add_zero] at hd
  linarith

theorem K4ExcisionBlock.zeroFootprintBalance_backwardQuad {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {W : GlobalDualWeights D}
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (kEar : Fin D.B) (hQ : isBackwardQuadCap D kEar) :
    (K4ExcisionBlock.backwardQuad kEar hQ).ZeroFootprintBalance W := by
  obtain ⟨hfne, _, _, hd⟩ := backwardQuadCap_excision D hU hQ W 0 0
  let k0 := ownerPrev D (ownerPrev D kEar)
  have h1 : ownerStep D 1 k0 = ownerPrev D kEar := ownerNext_ownerPrev D (ownerPrev D kEar)
  have h2 : ownerStep D 2 k0 = kEar := by
    change D.boundary.next (ownerStep D 1 k0) = kEar; rw [h1]; exact ownerNext_ownerPrev D kEar
  have h4 := boundary_four_distinct D k0
  have h01 : k0 ≠ ownerPrev D kEar := by rw [← h1]; exact h4.1
  have h02 : k0 ≠ kEar := by rw [← h2]; exact h4.2.1
  have h12 : ownerPrev D kEar ≠ kEar := by rw [← h1, ← h2]; exact h4.2.2.2.1
  unfold K4ExcisionBlock.ZeroFootprintBalance K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx
    K4ExcisionBlock.stepLen K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges
    K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_empty, Finset.sum_pair hfne, mul_zero, sub_zero, zero_add]
  have hmem : ownerPrev D (ownerPrev D kEar) ∉ ({ownerPrev D kEar, kEar} : Finset (Fin D.B)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
  rw [Finset.sum_insert hmem, Finset.sum_pair h12]
  simp only [hwL, hwR, sub_self, zero_mul, add_zero] at hd
  linarith

theorem K4ExcisionBlock.zeroFootprintBalance_leaf4 {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {W : GlobalDualWeights D}
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (lf : PhysicalLeaf4 D) (pp : PadParams)
    (hpP : (pp.pP : ℝ) = W.p lf.p)
    (hpA : (pp.pA : ℝ) = W.p (D.boundary.owner lf.k0))
    (hpD : (pp.pD : ℝ) = W.p (D.boundary.owner (ownerStep D 2 lf.k0)))
    (hlxAD : (pp.lxAD : ℝ) = W.lx (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 2 lf.k0)))
    (hleAD : (pp.leAD : ℝ) = W.le (D.boundary.owner lf.k0, D.boundary.owner (ownerStep D 2 lf.k0)))
    (hlxD : (pp.lxD : ℝ) = W.lx (D.boundary.owner (ownerStep D 2 lf.k0), lf.p))
    (hleD : (pp.leD : ℝ) = W.le (D.boundary.owner (ownerStep D 2 lf.k0), lf.p))
    (hlxA : (pp.lxA : ℝ) = W.lx (lf.p, D.boundary.owner lf.k0))
    (hleA : (pp.leA : ℝ) = W.le (lf.p, D.boundary.owner lf.k0)) :
    (K4ExcisionBlock.leaf4 lf pp).ZeroFootprintBalance W := by
  have hd := leaf4_dual_difference D hU lf W pp 0 0
    hpP hpA hpD hlxAD hleAD hlxD hleD hlxA hleA
  obtain ⟨hf12, hf13, hf14, hf23, hf24, hf34⟩ := lf.faces_distinct
  have h4 := boundary_four_distinct D lf.k0
  have h01 : lf.k0 ≠ D.boundary.next lf.k0 := h4.1
  unfold K4ExcisionBlock.ZeroFootprintBalance K4ExcisionBlock.padWeight K4ExcisionBlock.startIdx
    K4ExcisionBlock.stepLen K4ExcisionBlock.excisedFaces K4ExcisionBlock.excisedBndEdges
    K4ExcisionBlock.excisedLeaves
  simp only [Finset.sum_singleton, Finset.sum_pair h01]
  rw [Finset.sum_insert (by simp [hf12, hf13, hf14]),
    Finset.sum_insert (by simp [hf23, hf24]),
    Finset.sum_pair hf34]
  simp only [hwL, hwR, sub_self, zero_mul, add_zero] at hd
  linarith

/-- Cyclic excised complex on `D` of active boundary length `B0`:
partitions `Fin D.B` into `B0` pairwise-disjoint excision blocks chained around
the outer boundary (`ownerStep D (blk i).stepLen (blk i).startIdx = (blk (next i)).startIdx`),
removing disjoint face sets and leaf sites. -/
structure K4ExcisedComplex (D : RadialStrictVoronoiCover 30 radius) (B0 : ℕ) where
  blocks : Fin B0 → K4ExcisionBlock D
  chained : ∀ i : Fin B0,
    ownerStep D (blocks i).stepLen (blocks i).startIdx = (blocks (finRotate B0 i)).startIdx
  bnd_disjoint : (↑(Finset.univ : Finset (Fin B0)) : Set (Fin B0)).PairwiseDisjoint
    (fun i => (blocks i).excisedBndEdges)
  bnd_cover : (Finset.univ : Finset (Fin B0)).biUnion
    (fun i => (blocks i).excisedBndEdges) = Finset.univ
  faces_disjoint : (↑(Finset.univ : Finset (Fin B0)) : Set (Fin B0)).PairwiseDisjoint
    (fun i => (blocks i).excisedFaces)
  leaves_disjoint : (↑(Finset.univ : Finset (Fin B0)) : Set (Fin B0)).PairwiseDisjoint
    (fun i => (blocks i).excisedLeaves)
  leaves_subset_shell : ∀ i : Fin B0, (blocks i).excisedLeaves ⊆ ShellSites D

def K4ExcisedComplex.excisedFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset D.Face :=
  Finset.univ.biUnion fun i => (E.blocks i).excisedFaces

def K4ExcisedComplex.survivingFaces {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset D.Face :=
  Finset.univ \ E.excisedFaces

def K4ExcisedComplex.excisedLeafSites {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  Finset.univ.biUnion fun i => (E.blocks i).excisedLeaves

def K4ExcisedComplex.survivingShell {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) : Finset (Fin D.m) :=
  ShellSites D \ E.excisedLeafSites

def K4ExcisedComplex.cutBit {D : RadialStrictVoronoiCover 30 radius} {B0 : ℕ}
    (E : K4ExcisedComplex D B0) (i : Fin B0) : Bool :=
  (E.blocks i).isCut

/-- **Master Multi-Excision & Eq. (17) Conservation Theorem on Raw `D`**:
given ANY balanced zero-footprint `W: GlobalDualWeights D` (`W.wL = 0, W.wR = 0`)
and ANY cyclic excised complex `E: K4ExcisedComplex D B0` whose blocks satisfy
`ZeroFootprintBalance W`, the excised sum of surviving faces, virtual leaf pads,
and `B0` surviving boundary chords equipped with Eq. (17) footprint weights
`wL(i) = (b_i - b_{i-1}) * cp`, `wR(i) = (b_i - b_{i+1}) * cp` equals
exactly the full telescoping sum on `D`, which equals `0`. -/
theorem multi_excision_telescoping_conservation
    (D : RadialStrictVoronoiCover 30 radius) (hU : D.rho < upperRadius)
    {B0 : ℕ} (E : K4ExcisedComplex D B0) (W : GlobalDualWeights D) (cp : ℝ)
    (hwL : ∀ k, W.wL k = 0) (hwR : ∀ k, W.wR k = 0)
    (hBal : ∀ i : Fin B0, (E.blocks i).ZeroFootprintBalance W) :
    (∑ f ∈ E.survivingFaces, dualFaceWeight W f) +
    (∑ i : Fin B0, (E.blocks i).padWeight) +
    (∑ i : Fin B0, dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen
      (eq17LeftWeight E.cutBit cp i) (eq17RightWeight E.cutBit cp i)) -
    2 * Real.pi * W.L -
    2 * Real.pi * (∑ s ∈ E.survivingShell, W.p s) -
    2 * Real.pi * (∑ v ∈ DeepSites D, W.p v) =
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ∧
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) = 0 := by
  have hZero : (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) = 0 :=
    global_telescoping_zero_of_balanced D hU W
      (fun k => by rw [hwL k, hwR (ownerPrev D k), add_zero])
  -- 1. Strip Eq. (17) footprint weights from the B0 boundary chords using `eq17_cycle_sum_zero`
  have hEq17 :
      (∑ i : Fin B0, dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit cp i) (eq17RightWeight E.cutBit cp i)) =
      ∑ i : Fin B0, dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen 0 0 := by
    have hsplit (i : Fin B0) :
        dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen
          (eq17LeftWeight E.cutBit cp i) (eq17RightWeight E.cutBit cp i) =
        dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen 0 0 +
        (eq17LeftWeight E.cutBit cp i *
          (scaledFootprintHalfAngle D (D.boundary.owner (E.blocks i).startIdx) - alphaMax Q0) +
         eq17RightWeight E.cutBit cp i *
          (scaledFootprintHalfAngle D (D.boundary.owner ((E.blocks (finRotate B0 i)).startIdx)) -
            alphaMax Q0)) := by
      unfold dualStepBoundaryWeight
      rw [E.chained i]
      ring
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib,
      eq17_cycle_sum_zero D (fun i => (E.blocks i).startIdx) E.cutBit cp, add_zero]
  -- 2. Sum block balance identities across `Fin B0`
  have hBlockSum :
      (∑ i : Fin B0, (E.blocks i).padWeight) +
      (∑ i : Fin B0, dualStepBoundaryWeight W (E.blocks i).startIdx (E.blocks i).stepLen 0 0) =
      (∑ f ∈ E.excisedFaces, dualFaceWeight W f) +
      (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * (∑ x ∈ E.excisedLeafSites, W.p x) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hBal i,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hF : (∑ i : Fin B0, ∑ f ∈ (E.blocks i).excisedFaces, dualFaceWeight W f) =
        ∑ f ∈ E.excisedFaces, dualFaceWeight W f :=
      (Finset.sum_biUnion E.faces_disjoint).symm
    have hB : (∑ i : Fin B0, ∑ k ∈ (E.blocks i).excisedBndEdges, dualBoundaryWeight W k) =
        ∑ k : Fin D.B, dualBoundaryWeight W k := by
      rw [← Finset.sum_biUnion E.bnd_disjoint, E.bnd_cover]
    have hL : (∑ i : Fin B0, ∑ x ∈ (E.blocks i).excisedLeaves, W.p x) =
        ∑ x ∈ E.excisedLeafSites, W.p x :=
      (Finset.sum_biUnion E.leaves_disjoint).symm
    rw [hF, hB, hL]
  -- 3. Combine surviving + excised faces and surviving + excised shell sites
  have hFacePart : (∑ f ∈ E.survivingFaces, dualFaceWeight W f) +
      (∑ f ∈ E.excisedFaces, dualFaceWeight W f) = ∑ f : D.Face, dualFaceWeight W f := by
    rw [← Finset.sum_union disjoint_sdiff_self_left]
    have hu : E.survivingFaces ∪ E.excisedFaces = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    rw [hu]
  have hLeafSub : E.excisedLeafSites ⊆ ShellSites D := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact E.leaves_subset_shell i hxi
  have hShellPart : (∑ s ∈ E.survivingShell, W.p s) + (∑ x ∈ E.excisedLeafSites, W.p x) =
      ∑ s ∈ ShellSites D, W.p s := by
    rw [← Finset.sum_union disjoint_sdiff_self_left]
    have hu : E.survivingShell ∪ E.excisedLeafSites = ShellSites D :=
      Finset.sdiff_union_of_subset hLeafSub
    rw [hu]
  have hIntPart : (∑ s ∈ ShellSites D, W.p s) + (∑ v ∈ DeepSites D, W.p v) =
      ∑ v ∈ D.interiorSites, W.p v := by
    rw [← Finset.sum_union (disjoint_shell_deep D), shell_union_deep_eq_interior D]
  refine ⟨?_, hZero⟩
  rw [hEq17, ← hIntPart, ← hShellPart, ← hFacePart]
  linarith [hBlockSum]

/-! ## Section 3: Deep-Core Face Decomposition, Euler `2d - 2 - f` & Cyclic `(n_2, n_3)` Dual Slack -/

/-- Number of `DSS` faces incident to deep site `v` (`t_v`). -/
def deepDssCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (incidentFaces D v ∩ dssFaces D).card

/-- Number of `DDS` faces incident to deep site `v` (`2 * b_v`). -/
def deepDdsCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (incidentFaces D v ∩ ddsFaces D).card

/-- Number of `DDD` faces incident to deep site `v` (`r_v`). -/
def deepDddCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (incidentFaces D v ∩ dddFaces D).card

/-- Deep-boundary branch count `b_v = deepDdsCount D v / 2` (equivalently
`deepDegree D v - deepDddCount D v`). -/
def deepBranchCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  deepDdsCount D v / 2

/-- Every deep site's incident faces partition disjointly into `DSS`, `DDS`, and `DDD` layers. -/
theorem deep_incident_face_partition {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    siteDegree D v = deepDssCount D v + deepDdsCount D v + deepDddCount D v := by
  have hinc := incidentFaces_card_eq_degree_of_interior D (DeepSites_subset_interior D hv)
  have hpart : incidentFaces D v =
      (incidentFaces D v ∩ dssFaces D) ∪ (incidentFaces D v ∩ ddsFaces D) ∪
      (incidentFaces D v ∩ dddFaces D) := by
    ext f
    have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq f.card)
    simp only [Finset.mem_union, Finset.mem_inter, incidentFaces, dssFaces, ddsFaces, dddFaces,
      actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hvf
      have hpos : 1 ≤ (f.val ∩ DeepSites D).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvf, hv⟩⟩
      rcases (show (f.val ∩ DeepSites D).card = 1 ∨ (f.val ∩ DeepSites D).card = 2 ∨
          (f.val ∩ DeepSites D).card = 3 by omega) with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hvf, h1⟩)
      · exact Or.inl (Or.inr ⟨hvf, h2⟩)
      · exact Or.inr ⟨hvf, h3⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd := face_layers_disjoint D
  have hd1 : Disjoint (incidentFaces D v ∩ dssFaces D) (incidentFaces D v ∩ ddsFaces D) :=
    hd.2.2.2.1.symm.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : Disjoint ((incidentFaces D v ∩ dssFaces D) ∪ (incidentFaces D v ∩ ddsFaces D))
      (incidentFaces D v ∩ dddFaces D) :=
    Finset.disjoint_union_left.mpr
      ⟨hd.2.1.symm.mono Finset.inter_subset_right Finset.inter_subset_right,
       hd.1.symm.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  rw [← hinc, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rfl

/-- Exact cyclic transition balance on `Fin k`: the number of `true → false`
transitions equals the number of `false → true` transitions on any `mark: Fin k → Bool`. -/
private theorem cyclic_transitions_balanced {k : ℕ} (mark : Fin k → Bool) :
    (Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = false).card =
    (Finset.univ.filter fun i : Fin k => mark i = false ∧ mark (finRotate k i) = true).card := by
  let A := Finset.univ.filter fun i : Fin k => mark i = true
  let B := Finset.univ.filter fun i : Fin k => mark (finRotate k i) = true
  let TT := Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = true
  let TF := Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = false
  let FT := Finset.univ.filter fun i : Fin k => mark i = false ∧ mark (finRotate k i) = true
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun i _ => (finRotate k).symm i)
    · intro i hi
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [(finRotate k).apply_symm_apply i]
    · intro i _ j _ h; exact (finRotate k).symm.injective h
    · intro j hj
      refine ⟨finRotate k j, ?_, (finRotate k).symm_apply_apply j⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
  have hA : A = TT ∪ TF := by
    ext i; simp only [A, TT, TF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases mark i <;> cases mark (finRotate k i) <;> simp
  have hB : B = TT ∪ FT := by
    ext i; simp only [B, TT, FT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases mark i <;> cases mark (finRotate k i) <;> simp
  have hd1 : Disjoint TT TF := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.2] at h2; cases h2.2
  have hd2 : Disjoint TT FT := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; cases h2.1
  rw [hA, Finset.card_union_of_disjoint hd1, hB, Finset.card_union_of_disjoint hd2] at hAB
  change TF.card = FT.card
  omega

/-- **Unconditional Deep-Site Layer & Cyclic `DSS`-Run `(n_2, n_3)` Theorem on Raw `D`**:
around EVERY deep site `v ∈ DeepSites D`, extracting the cyclic link of `v` via
`VoronoiFullStar.exists_cycle` proves:
1. `deepDdsCount D v = 2 * deepBranchCount D v` (always even!) and
   `deepDegree D v = deepDddCount D v + deepBranchCount D v` and
   `siteDegree D v = deepDssCount D v + 2 * deepBranchCount D v + deepDddCount D v`;
2. Whenever `1 ≤ deepBranchCount D v`, there exist canonical cyclic `DSS`-run
   counts `(n2, n3)` on `v`'s link (counting consecutive `DSS` pairs and triples,
   i.e., `xb = 0` shell sites and consecutive `(xb = 0, xb = 0)` pairs around `v`)
   satisfying `t - b ≤ n2 ≤ t - 1` and `t - 2 b ≤ n3 ≤ t - 2`
   (`t = deepDssCount D v`, `b = deepBranchCount D v`), and therefore
   nonnegative dual slack against `FlowDuality.evalN23Term` for all
   nonnegative `(mu2Lo, mu2Hi, mu3Lo, mu3Hi)`. -/
theorem deep_dss_run_n2_n3_on_cover {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    deepDdsCount D v = 2 * deepBranchCount D v ∧
    deepDegree D v = deepDddCount D v + deepBranchCount D v ∧
    siteDegree D v = deepDssCount D v + 2 * deepBranchCount D v + deepDddCount D v ∧
    (1 ≤ deepBranchCount D v →
      ∃ n2 n3 : ℕ,
        let t := deepDssCount D v
        let b := deepBranchCount D v
        t - b ≤ n2 ∧ n2 ≤ t - 1 ∧ t - 2 * b ≤ n3 ∧ n3 ≤ t - 2 ∧
        ∀ mu2Lo mu2Hi mu3Lo mu3Hi : Int,
          0 ≤ mu2Lo → 0 ≤ mu2Hi → 0 ≤ mu3Lo → 0 ≤ mu3Hi →
          0 ≤ (mu2Lo - mu2Hi) * (n2 : Int) + (mu3Lo - mu3Hi) * (n3 : Int) +
              evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b) := by
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hv_nb rfl
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hu_eq : u i = u j := Subtype.ext hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hu_eq]
    exact F.injective hF
  have hF_inj : Function.Injective (fun i : Fin k => (F i).val) :=
    fun i j h => F.injective (Subtype.ext h)
  have hu_image : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  have hverts (i : Fin k) : (F i).val.val = {v, (u i).val, (u (finRotate k i)).val} := by
    rw [(hcyc i).2, (step D.normalizedCover hv_nb (u i)).complete_faces, (hcyc i).1]
  have hne_u (i : Fin k) : (u i).val ≠ v := (u i).property.1.symm
  have hne_next (i : Fin k) : (u i).val ≠ (u (finRotate k i)).val := by
    intro h
    have hi := hu_inj h
    have hval := congrArg Fin.val hi
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hval
    have hilt := i.isLt
    by_cases h1 : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  let mark : Fin k → Bool := fun i => decide ((u i).val ∈ DeepSites D)
  have hF_inter_card (i : Fin k) :
      ((F i).val.val ∩ DeepSites D).card =
        1 + (if mark i then 1 else 0) + (if mark (finRotate k i) then 1 else 0) := by
    rw [hverts i]
    set j : Fin k := finRotate k i
    have h1 : v ≠ (u i).val := (hne_u i).symm
    have h2 : v ≠ (u j).val := (hne_u j).symm
    have h3 : (u i).val ≠ (u j).val := hne_next i
    have hset : ({v, (u i).val, (u j).val} : Finset (Fin D.m)) ∩ DeepSites D =
        ({v} : Finset (Fin D.m)) ∪
        (if mark i then {(u i).val} else ∅) ∪
        (if mark j then {(u j).val} else ∅) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        mark, decide_eq_true_eq]
      by_cases hm1 : (u i).val ∈ DeepSites D <;> by_cases hm2 : (u j).val ∈ DeepSites D
      · simp only [hm1, hm2, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, _⟩ <;> tauto
        · rintro ((rfl | rfl) | rfl) <;> simp [hv, hm1, hm2]
      · simp only [hm1, hm2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hm2 hx).elim
        · rintro (rfl | rfl) <;> simp [hv, hm1]
      · simp only [hm1, hm2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · exact Or.inl rfl
          · exact (hm1 hx).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp [hv, hm2]
      · simp only [hm1, hm2, ↓reduceIte, Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rfl
          · exact (hm1 hx).elim
          · exact (hm2 hx).elim
        · rintro rfl; exact ⟨Or.inl rfl, hv⟩
    rw [hset]
    have hd1 : Disjoint ({v} : Finset (Fin D.m)) (if mark i then {(u i).val} else ∅) := by
      split_ifs <;> simp [h1]
    have hd2 : Disjoint (({v} : Finset (Fin D.m)) ∪ (if mark i then {(u i).val} else ∅))
        (if mark j then {(u j).val} else ∅) := by
      by_cases hmi : mark i = true <;> by_cases hmj : mark j = true
      · simp only [hmi, hmj, ↓reduceIte, Finset.disjoint_union_left, Finset.disjoint_singleton]
        exact ⟨h2, h3⟩
      · simp only [hmj, Bool.false_eq_true, ↓reduceIte, Finset.disjoint_empty_right]
      · simp only [hmi, hmj, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
          Finset.disjoint_singleton]
        exact h2
      · simp only [hmj, Bool.false_eq_true, ↓reduceIte, Finset.disjoint_empty_right]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton]
    split_ifs <;> simp [Finset.card_singleton]
  -- Count DDD, DDS, DSS faces via F
  have hF_img_eq (p : Fin k → Prop) [DecidablePred p] (P : D.Face → Prop) [DecidablePred P]
      (hiff : ∀ i : Fin k, p i ↔ P (F i).val) :
      (Finset.univ.filter p).card = ((incidentFaces D v).filter P).card := by
    have himg : (Finset.univ.filter p).image (fun i => (F i).val) =
        (incidentFaces D v).filter P := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        incidentFaces, actualDelaunayFaces]
      constructor
      · rintro ⟨i, hpi, rfl⟩
        exact ⟨(F i).property, (hiff i).mp hpi⟩
      · rintro ⟨hvf, hPf⟩
        let i : Fin k := F.symm ⟨f, hvf⟩
        have hFi : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hvf⟩)
        exact ⟨i, (hiff i).mpr (hFi.symm ▸ hPf), hFi⟩
    rw [← himg, Finset.card_image_of_injective _ hF_inj]
  have hDdd_eq : deepDddCount D v =
      (Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = true).card := by
    have h1 := hF_img_eq (fun i => mark i = true ∧ mark (finRotate k i) = true)
      (fun f => f ∈ dddFaces D) (fun i => by
        simp only [dddFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
          hF_inter_card i]
        cases mark i <;> cases mark (finRotate k i) <;> simp)
    unfold deepDddCount
    have h2 : incidentFaces D v ∩ dddFaces D = (incidentFaces D v).filter (fun f => f ∈ dddFaces D) := by
      ext f; simp [Finset.mem_inter]
    rw [h2]
    exact h1.symm
  have hDds_eq : deepDdsCount D v =
      (Finset.univ.filter fun i : Fin k =>
        (mark i = true ∧ mark (finRotate k i) = false) ∨
        (mark i = false ∧ mark (finRotate k i) = true)).card := by
    have h1 := hF_img_eq (fun i => (mark i = true ∧ mark (finRotate k i) = false) ∨
        (mark i = false ∧ mark (finRotate k i) = true))
      (fun f => f ∈ ddsFaces D) (fun i => by
        simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
          hF_inter_card i]
        cases mark i <;> cases mark (finRotate k i) <;> simp)
    unfold deepDdsCount
    have h2 : incidentFaces D v ∩ ddsFaces D = (incidentFaces D v).filter (fun f => f ∈ ddsFaces D) := by
      ext f; simp [Finset.mem_inter]
    rw [h2]
    exact h1.symm
  have hDss_eq : deepDssCount D v =
      (Finset.univ.filter fun i : Fin k => mark i = false ∧ mark (finRotate k i) = false).card := by
    have h1 := hF_img_eq (fun i => mark i = false ∧ mark (finRotate k i) = false)
      (fun f => f ∈ dssFaces D) (fun i => by
        simp only [dssFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
          hF_inter_card i]
        cases mark i <;> cases mark (finRotate k i) <;> simp)
    unfold deepDssCount
    have h2 : incidentFaces D v ∩ dssFaces D = (incidentFaces D v).filter (fun f => f ∈ dssFaces D) := by
      ext f; simp [Finset.mem_inter]
    rw [h2]
    exact h1.symm
  let TF := Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = false
  let FT := Finset.univ.filter fun i : Fin k => mark i = false ∧ mark (finRotate k i) = true
  let TT := Finset.univ.filter fun i : Fin k => mark i = true ∧ mark (finRotate k i) = true
  have hBal := cyclic_transitions_balanced mark
  have hDds_union : (Finset.univ.filter fun i : Fin k =>
      (mark i = true ∧ mark (finRotate k i) = false) ∨
      (mark i = false ∧ mark (finRotate k i) = true)) = TF ∪ FT := by
    ext i; simp [TF, FT]
  have hDisjTF : Disjoint TF FT := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; cases h2.1
  have hDds_twice : deepDdsCount D v = 2 * TF.card := by
    rw [hDds_eq, hDds_union, Finset.card_union_of_disjoint hDisjTF]
    have hbal' : TF.card = FT.card := hBal
    omega
  have hBr_eq : deepBranchCount D v = TF.card := by
    unfold deepBranchCount; rw [hDds_twice]; omega
  have hDds_even : deepDdsCount D v = 2 * deepBranchCount D v := by rw [hDds_twice, hBr_eq]
  have hDeepDeg_mark : deepDegree D v = (Finset.univ.filter fun i : Fin k => mark i = true).card := by
    have himg : (Finset.univ.filter fun i : Fin k => mark i = true).image (fun i => (u i).val) =
        neighbors D.center v ∩ DeepSites D := by
      ext w
      rw [Finset.mem_image, Finset.mem_inter, ← hu_image, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmi : (u i).val ∈ DeepSites D := by
          have := (Finset.mem_filter.mp hi).2; simpa [mark] using this
        exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hmi⟩
      · rintro ⟨⟨i, _, rfl⟩, hd⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [mark, hd]⟩, rfl⟩
    unfold deepDegree
    rw [← himg, Finset.card_image_of_injective _ hu_inj]
  have hDeepSplit : (Finset.univ.filter fun i : Fin k => mark i = true) = TT ∪ TF := by
    ext i; simp only [TT, TF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases mark i <;> cases mark (finRotate k i) <;> simp
  have hDisjTT : Disjoint TT TF := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.2] at h2; cases h2.2
  have hDegEq : deepDegree D v = deepDddCount D v + deepBranchCount D v := by
    rw [hDeepDeg_mark, hDeepSplit, Finset.card_union_of_disjoint hDisjTT, hDdd_eq, hBr_eq]
  have hPart := deep_incident_face_partition D hv
  rw [hDds_even] at hPart
  refine ⟨hDds_even, hDegEq, hPart, ?_⟩
  -- Cyclic DSS-run (n2, n3) bounds on S i:= (mark i = false ∧ mark (finRotate k i) = false)
  intro hb_pos
  let S_dss : Fin k → Bool := fun i => !mark i && !mark (finRotate k i)
  let prevK : Fin k → Fin k := (finRotate k).symm
  let nextK : Fin k → Fin k := finRotate k
  let Tset := Finset.univ.filter fun i : Fin k => S_dss i = true
  let StartSet := Finset.univ.filter fun i : Fin k => S_dss (prevK i) = false ∧ S_dss i = true
  let EndSet := Finset.univ.filter fun i : Fin k => S_dss i = true ∧ S_dss (nextK i) = false
  let N2Set := Finset.univ.filter fun i : Fin k => S_dss (prevK i) = true ∧ S_dss i = true
  let N3Set := Finset.univ.filter fun i : Fin k =>
    S_dss (prevK i) = true ∧ S_dss i = true ∧ S_dss (nextK i) = true
  let N2EndSet := Finset.univ.filter fun i : Fin k =>
    S_dss (prevK i) = true ∧ S_dss i = true ∧ S_dss (nextK i) = false
  have hT_card : Tset.card = deepDssCount D v := by
    rw [hDss_eq]
    have heq : Tset = Finset.univ.filter fun i : Fin k =>
        mark i = false ∧ mark (finRotate k i) = false := by
      ext i; simp [Tset, S_dss]
    rw [heq]
  have hT_part : Tset = StartSet ∪ N2Set := by
    ext i; simp only [Tset, StartSet, N2Set, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases S_dss (prevK i) <;> cases S_dss i <;> simp
  have hDisjSN2 : Disjoint StartSet N2Set := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; cases h2.1
  have ht_eq : deepDssCount D v = StartSet.card + N2Set.card := by
    rw [← hT_card, hT_part, Finset.card_union_of_disjoint hDisjSN2]
  have hN2_part : N2Set = N3Set ∪ N2EndSet := by
    ext i; simp only [N2Set, N3Set, N2EndSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases S_dss (prevK i) <;> cases S_dss i <;> cases S_dss (nextK i) <;> simp
  have hDisjN3E : Disjoint N3Set N2EndSet := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.2.2] at h2; cases h2.2.2
  have hn2_eq : N2Set.card = N3Set.card + N2EndSet.card := by
    rw [hN2_part, Finset.card_union_of_disjoint hDisjN3E]
  -- StartSet.card = EndSet.card
  have hStart_eq_End : StartSet.card = EndSet.card := by
    have hbalS := cyclic_transitions_balanced S_dss
    have hStart_bij : StartSet.card =
        (Finset.univ.filter fun i : Fin k => S_dss i = false ∧ S_dss (nextK i) = true).card := by
      apply Finset.card_bij (fun i _ => prevK i)
      · intro i hi
        simp only [StartSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨hi.1, ?_⟩
        rw [show nextK (prevK i) = i from (finRotate k).apply_symm_apply i]
        exact hi.2
      · intro i _ j _ h; exact (finRotate k).symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨nextK j, ?_, (finRotate k).symm_apply_apply j⟩
        simp only [StartSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show prevK (nextK j) = j from (finRotate k).symm_apply_apply j]
        exact hj
    rw [hStart_bij, ← hbalS]
  -- StartSet.card ≤ deepBranchCount D v (each start of a DSS run forces mark (prevK i) = true ∧ mark i = false)
  have hStart_le_b : StartSet.card ≤ deepBranchCount D v := by
    rw [hBr_eq]
    have hsub : StartSet.image prevK ⊆ TF := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simp only [StartSet, Finset.mem_filter, Finset.mem_univ, true_and, S_dss,
        Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hi
      have hmi : mark i = false := hi.2.1
      have hnp : finRotate k (prevK i) = i := (finRotate k).apply_symm_apply i
      simp only [TF, Finset.mem_filter, Finset.mem_univ, true_and, hnp, hmi, and_true]
      rcases hi.1 with hp | hpi
      · exact hp
      · rw [hnp, hmi] at hpi; cases hpi
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (finRotate k).symm.injective] at hcard
  have hN2End_le_End : N2EndSet.card ≤ EndSet.card :=
    Finset.card_le_card (fun i hi => by
      simp only [N2EndSet, EndSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.2.1, hi.2.2⟩)
  -- Since 1 ≤ b = TF.card, there exists some j0 with S_dss j0 = false
  have hexFalse : ∃ j0 : Fin k, S_dss j0 = false := by
    have hne : TF.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0⟩ := hne
    have hm := (Finset.mem_filter.mp hj0).2.1
    exact ⟨j0, by simp [S_dss, hm]⟩
  -- Helper: walking backward/forward along finRotate hits a transition when both true and false exist
  have hHasStart : Tset.Nonempty → 1 ≤ StartSet.card := by
    rintro ⟨i0, hi0⟩
    have ht0 : S_dss i0 = true := (Finset.mem_filter.mp hi0).2
    obtain ⟨j0, hj0⟩ := hexFalse
    have hwalk : ∀ m : ℕ, ∀ x : Fin k, S_dss x = true →
        (∃ r ≤ m, S_dss (prevK^[r] x) = false) → ∃ y ∈ StartSet, True := by
      intro m
      induction m with
      | zero =>
        intro x hx ⟨r, hr, hf⟩
        have hr0 : r = 0 := by omega
        subst hr0; simp [hx] at hf
      | succ m ih =>
        intro x hx ⟨r, hr, hf⟩
        by_cases hp : S_dss (prevK x) = false
        · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp, hx⟩, trivial⟩
        · have hpt : S_dss (prevK x) = true := Bool.eq_true_of_not_eq_false hp
          have hr_pos : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; simp [hx] at hf
          refine ih (prevK x) hpt ⟨r - 1, by omega, ?_⟩
          have hr1 : r = (r - 1) + 1 := by omega
          rw [hr1, Function.iterate_succ_apply prevK (r - 1) x] at hf
          exact hf
    -- Every Fin k is reachable by iterating prevK at most k times
    have hreach : ∃ r ≤ k, prevK^[r] i0 = j0 := by
      have hiter (r : ℕ) (z : Fin k) : (nextK^[r] z).val = (z.val + r) % k := by
        induction r generalizing z with
        | zero => simp [Nat.mod_eq_of_lt z.isLt]
        | succ r ih =>
          rw [Function.iterate_succ_apply, ih,
            show (nextK z).val = (z.val + 1) % k from
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val z,
            Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]
      let r : ℕ := (i0.val + k - j0.val) % k
      have hr_le : r ≤ k := le_of_lt (Nat.mod_lt _ (by omega))
      have hnext_r : nextK^[r] j0 = i0 := by
        apply Fin.ext
        rw [hiter r j0]
        have hi := i0.isLt; have hj := j0.isLt
        dsimp [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hle : j0.val ≤ i0.val
        · rw [show j0.val + (i0.val + k - j0.val) = i0.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show j0.val + (i0.val + k - j0.val) = i0.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hinv_iter : ∀ m (z : Fin k), prevK^[m] (nextK^[m] z) = z := by
        intro m
        induction m with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih,
            show prevK (nextK z) = z from (finRotate k).symm_apply_apply z]
      exact ⟨r, hr_le, by rw [← hnext_r, hinv_iter r j0]⟩
    obtain ⟨r, hr, hreq⟩ := hreach
    obtain ⟨y, hy, _⟩ := hwalk k i0 ht0 ⟨r, hr, hreq.symm ▸ hj0⟩
    exact Finset.card_pos.mpr ⟨y, hy⟩
  have hHasN2End : N3Set.Nonempty → 1 ≤ N2EndSet.card := by
    rintro ⟨i0, hi0⟩
    have h0 := (Finset.mem_filter.mp hi0).2
    obtain ⟨j0, hj0⟩ := hexFalse
    have hwalk : ∀ m : ℕ, ∀ x : Fin k, S_dss (prevK x) = true → S_dss x = true →
        (∃ r ≤ m, S_dss (nextK^[r] x) = false) → ∃ y ∈ N2EndSet, True := by
      intro m
      induction m with
      | zero =>
        intro x _ hx ⟨r, hr, hf⟩
        have hr0 : r = 0 := by omega
        subst hr0; simp [hx] at hf
      | succ m ih =>
        intro x hpx hx ⟨r, hr, hf⟩
        by_cases hn : S_dss (nextK x) = false
        · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx, hx, hn⟩, trivial⟩
        · have hnt : S_dss (nextK x) = true := Bool.eq_true_of_not_eq_false hn
          have hr_pos : 1 ≤ r := by
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; simp [hx] at hf
          refine ih (nextK x) (by rw [show prevK (nextK x) = x from (finRotate k).symm_apply_apply x]; exact hx) hnt ⟨r - 1, by omega, ?_⟩
          have hr1 : r = (r - 1) + 1 := by omega
          rw [hr1, Function.iterate_succ_apply nextK (r - 1) x] at hf
          exact hf
    have hreach : ∃ r ≤ k, nextK^[r] i0 = j0 := by
      have hiter (r : ℕ) (z : Fin k) : (nextK^[r] z).val = (z.val + r) % k := by
        induction r generalizing z with
        | zero => simp [Nat.mod_eq_of_lt z.isLt]
        | succ r ih =>
          rw [Function.iterate_succ_apply, ih,
            show (nextK z).val = (z.val + 1) % k from
              DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val z,
            Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r]
      let r : ℕ := (j0.val + k - i0.val) % k
      refine ⟨r, le_of_lt (Nat.mod_lt _ (by omega)), ?_⟩
      apply Fin.ext; rw [hiter r i0]
      have hi := i0.isLt; have hj := j0.isLt
      dsimp [r]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i0.val + (j0.val + k - i0.val) = j0.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    obtain ⟨r, hr, hreq⟩ := hreach
    obtain ⟨y, hy, _⟩ := hwalk k i0 h0.1 h0.2.1 ⟨r, hr, hreq.symm ▸ hj0⟩
    exact Finset.card_pos.mpr ⟨y, hy⟩
  refine ⟨N2Set.card, N3Set.card, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · by_cases ht0 : deepDssCount D v = 0
    · omega
    · have h1 := hHasStart (Finset.card_pos.mp (by omega))
      omega
  · omega
  · by_cases hn30 : N3Set.card = 0
    · omega
    · have h1 := hHasStart (Finset.card_pos.mp (by omega))
      have h2 := hHasN2End (Finset.card_pos.mp (by omega))
      omega
  · intro mu2Lo mu2Hi mu3Lo mu3Hi h2l h2h h3l h3h
    have hl2 : ((deepDssCount D v - deepBranchCount D v : ℕ) : Int) ≤ (N2Set.card : Int) := by
      exact_mod_cast (show deepDssCount D v - deepBranchCount D v ≤ N2Set.card by omega)
    have hu2 : (N2Set.card : Int) ≤ ((deepDssCount D v - 1 : ℕ) : Int) := by
      have : N2Set.card ≤ deepDssCount D v - 1 := by
        by_cases ht0 : deepDssCount D v = 0
        · omega
        · have h1 := hHasStart (Finset.card_pos.mp (by omega)); omega
      exact_mod_cast this
    have hl3 : ((deepDssCount D v - 2 * deepBranchCount D v : ℕ) : Int) ≤ (N3Set.card : Int) := by
      exact_mod_cast (show deepDssCount D v - 2 * deepBranchCount D v ≤ N3Set.card by omega)
    have hu3 : (N3Set.card : Int) ≤ ((deepDssCount D v - 2 : ℕ) : Int) := by
      have : N3Set.card ≤ deepDssCount D v - 2 := by
        by_cases hn30 : N3Set.card = 0
        · omega
        · have h1 := hHasStart (Finset.card_pos.mp (by omega))
          have h2 := hHasN2End (Finset.card_pos.mp (by omega)); omega
      exact_mod_cast this
    unfold evalN23Term DiskCovering.N30.Lower.Energy.FlowDuality.n23Bounds
    dsimp only
    have hterm2 : 0 ≤ mu2Lo * ((N2Set.card : Int) - ((deepDssCount D v - deepBranchCount D v : ℕ) : Int)) +
        mu2Hi * (((deepDssCount D v - 1 : ℕ) : Int) - (N2Set.card : Int)) := by
      nlinarith only [h2l, h2h, hl2, hu2]
    have hterm3 : 0 ≤ mu3Lo * ((N3Set.card : Int) - ((deepDssCount D v - 2 * deepBranchCount D v : ℕ) : Int)) +
        mu3Hi * (((deepDssCount D v - 2 : ℕ) : Int) - (N3Set.card : Int)) := by
      nlinarith only [h3l, h3h, hl3, hu3]
    linarith only [hterm2, hterm3]

/-- Sum of `deepDddCount` over all deep sites equals `3 * |dddFaces D|`. -/
theorem sum_deepDddCount_eq_three_f {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ v ∈ DeepSites D, deepDddCount D v) = 3 * (dddFaces D).card := by
  calc
    (∑ v ∈ DeepSites D, deepDddCount D v)
        = ∑ v ∈ DeepSites D, ∑ f ∈ dddFaces D, if v ∈ f.val then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            unfold deepDddCount
            rw [← Finset.card_filter]
            congr 1; ext f
            simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
    _ = ∑ f ∈ dddFaces D, ∑ v ∈ DeepSites D, if v ∈ f.val then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ f ∈ dddFaces D, 3 := by
            refine Finset.sum_congr rfl fun f hf => ?_
            rw [← Finset.card_filter]
            have hsub : f.val ⊆ DeepSites D := (mem_dddFaces_iff D f).mp hf
            have heq : (DeepSites D).filter (fun v => v ∈ f.val) = f.val := by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [heq, f.card]
    _ = 3 * (dddFaces D).card := by simp [Nat.mul_comm]

/-- Sum of `deepBranchCount` over all deep sites equals `|ddsFaces D|`. -/
theorem sum_deepBranchCount_eq_ddsFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ v ∈ DeepSites D, deepBranchCount D v) = (ddsFaces D).card := by
  have hdouble : (∑ v ∈ DeepSites D, deepDdsCount D v) = 2 * (ddsFaces D).card := by
    calc
      (∑ v ∈ DeepSites D, deepDdsCount D v)
          = ∑ v ∈ DeepSites D, ∑ f ∈ ddsFaces D, if v ∈ f.val then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              unfold deepDdsCount
              rw [← Finset.card_filter]
              congr 1; ext f
              simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
      _ = ∑ f ∈ ddsFaces D, ∑ v ∈ DeepSites D, if v ∈ f.val then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ f ∈ ddsFaces D, 2 := by
              refine Finset.sum_congr rfl fun f hf => ?_
              rw [← Finset.card_filter]
              have hc : (f.val ∩ DeepSites D).card = 2 := (Finset.mem_filter.mp hf).2
              have heq : (DeepSites D).filter (fun v => v ∈ f.val) = f.val ∩ DeepSites D := by
                ext v; simp [Finset.mem_inter, and_comm]
              rw [heq, hc]
      _ = 2 * (ddsFaces D).card := by simp [Nat.mul_comm]
  have heven : (∑ v ∈ DeepSites D, deepDdsCount D v) =
      2 * (∑ v ∈ DeepSites D, deepBranchCount D v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v hv => (deep_dss_run_n2_n3_on_cover D hv).1
  omega

/-- Sum of `deepDssCount` over all deep sites equals `|dssFaces D|`. -/
theorem sum_deepDssCount_eq_dssFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ v ∈ DeepSites D, deepDssCount D v) = (dssFaces D).card := by
  calc
    (∑ v ∈ DeepSites D, deepDssCount D v)
        = ∑ v ∈ DeepSites D, ∑ f ∈ dssFaces D, if v ∈ f.val then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            unfold deepDssCount
            rw [← Finset.card_filter]
            congr 1; ext f
            simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
    _ = ∑ f ∈ dssFaces D, ∑ v ∈ DeepSites D, if v ∈ f.val then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ f ∈ dssFaces D, 1 := by
            refine Finset.sum_congr rfl fun f hf => ?_
            rw [← Finset.card_filter]
            have hc : (f.val ∩ DeepSites D).card = 1 := (Finset.mem_filter.mp hf).2
            have heq : (DeepSites D).filter (fun v => v ∈ f.val) = f.val ∩ DeepSites D := by
              ext v; simp [Finset.mem_inter, and_comm]
            rw [heq, hc]
    _ = (dssFaces D).card := by simp

/-- Deep-deep Voronoi edge set on `D`. -/
def deepVoronoiEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Finset (Finset (Fin D.m)) :=
  (voronoiEdges D.center).filter (fun e => e ⊆ DeepSites D)

/-- **Exact Deep-Edge Double Counting on Raw `D`**:
`2 * |deepVoronoiEdges D| = 3 * |dddFaces D| + |ddsFaces D|`.
Consequently, whenever the deep subgraph satisfies the planar Euler relation
`|deepVoronoiEdges D| + 1 = deepCount D + |dddFaces D|`, we unconditionally
have `|ddsFaces D| = 2 * deepCount D - 2 - |dddFaces D|`. -/
theorem deep_edge_face_double_count {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    2 * (deepVoronoiEdges D).card = 3 * (dddFaces D).card + (ddsFaces D).card ∧
    ((deepVoronoiEdges D).card + 1 = deepCount D + (dddFaces D).card →
      (ddsFaces D).card + (dddFaces D).card + 2 = 2 * deepCount D) := by
  have hhand : (∑ v ∈ DeepSites D, deepDegree D v) = 2 * (deepVoronoiEdges D).card := by
    calc
      (∑ v ∈ DeepSites D, deepDegree D v)
          = ∑ v ∈ DeepSites D, ∑ e ∈ deepVoronoiEdges D, if v ∈ e then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun v hv => ?_
              rw [← Finset.card_filter]
              unfold deepDegree
              have himg : (neighbors D.center v ∩ DeepSites D).image
                  (fun w => ({v, w} : Finset (Fin D.m))) =
                  (deepVoronoiEdges D).filter (fun e => v ∈ e) := by
                ext e
                simp only [Finset.mem_image, Finset.mem_inter, mem_neighbors, Finset.mem_filter,
                  deepVoronoiEdges, mem_voronoiEdges_iff]
                constructor
                · rintro ⟨w, ⟨hvw, hw⟩, rfl⟩
                  refine ⟨⟨(mem_voronoiEdges_iff D.center {v, w}).mp
                    ((pair_mem_voronoiEdges_iff D.center v w).mpr hvw), ?_⟩, by simp⟩
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                · rintro ⟨⟨⟨hcard, hp⟩, hsub⟩, hve⟩
                  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hve
                  rcases hve with rfl | rfl
                  · refine ⟨b, ⟨(pair_mem_voronoiEdges_iff D.center v b).mp
                      ((mem_voronoiEdges_iff D.center {v, b}).mpr ⟨hcard, hp⟩),
                      hsub (by simp)⟩, rfl⟩
                  · refine ⟨a, ⟨(pair_mem_voronoiEdges_iff D.center v a).mp
                      ((mem_voronoiEdges_iff D.center {v, a}).mpr
                        ⟨by simpa only [Finset.pair_comm] using hcard,
                          by simpa only [Finset.pair_comm] using hp⟩),
                      hsub (by simp)⟩, Finset.pair_comm v a⟩
              rw [← himg, Finset.card_image_of_injOn]
              intro w1 hw1 w2 hw2 heq
              dsimp only at heq
              have hne1 : v ≠ w1 := (mem_neighbors.mp (Finset.mem_inter.mp hw1).1).1
              have hm : w1 ∈ ({v, w2} : Finset (Fin D.m)) := by rw [← heq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.resolve_left hne1.symm
      _ = ∑ e ∈ deepVoronoiEdges D, ∑ v ∈ DeepSites D, if v ∈ e then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ e ∈ deepVoronoiEdges D, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [← Finset.card_filter]
              obtain ⟨heE, hsub⟩ := Finset.mem_filter.mp he
              have hc : e.card = 2 := ((mem_voronoiEdges_iff D.center e).mp heE).1
              have heq : (DeepSites D).filter (fun v => v ∈ e) = e := by
                ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
              rw [heq, hc]
      _ = 2 * (deepVoronoiEdges D).card := by simp [Nat.mul_comm]
  have hsum : (∑ v ∈ DeepSites D, deepDegree D v) =
      (∑ v ∈ DeepSites D, deepDddCount D v) + (∑ v ∈ DeepSites D, deepBranchCount D v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => (deep_dss_run_n2_n3_on_cover D hv).2.1
  rw [sum_deepDddCount_eq_three_f, sum_deepBranchCount_eq_ddsFaces] at hsum
  refine ⟨by omega, fun heul => by omega⟩

/-- For `deepCount D = 1`, `ddsFaces D = ∅`, `dddFaces D = ∅`, and
`|ddsFaces D| = 0 = 2 * 1 - 2 - 0` unconditionally. -/
theorem ddsFaces_empty_of_deepCount_eq_one {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hd1 : deepCount D = 1) :
    ddsFaces D = ∅ := by
  ext f
  simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hc
  have hle : (f.val ∩ DeepSites D).card ≤ (DeepSites D).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [DeepSites_card, hd1] at hle
  omega

/-! ## Section 4: Dual Weight Assignment, Certified Slot Oracle & Deep-Core Witness -/

/-- Rational-backed dual price assignment on `D` aligned with a flow-duality
slice certificate `cert`: deep vertex angle potentials come directly from
`cert.pTau[tauOf v] / cert.den`, the outer-boundary polar multiplier is
`cert.L / cert.den`, and `wL = wR = 0` (Eq. (17) cut-indicator footprint
weights live on the surviving `B0`-arc cycle and telescope identically to zero
via `eq17_cycle_sum_zero`). -/
structure K4DualPriceData (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert) where
  tauOf : Fin D.m → Nat
  tau_lt : ∀ v ∈ DeepSites D,
    tauOf v < cert.pTau.size ∧ tauOf v < cert.X.size ∧
    tauOf v < cert.Y.size ∧ tauOf v < cert.Z.size
  pShell : Fin D.m → ℝ
  pBnd : Fin D.B → ℝ
  lx : Fin D.m × Fin D.m → ℝ
  lx_antisymm : ∀ e, lx e.swap = -lx e
  le : Fin D.m × Fin D.m → ℝ
  le_antisymm : ∀ e, le e.swap = -le e
  phi1 : Fin D.m → ℝ
  phi2 : Fin D.m → ℝ
  cp : ℝ

/-- Build `GlobalDualWeights D` directly from `cert` and `P: K4DualPriceData D cert`. -/
def buildK4GlobalDualWeights (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) : GlobalDualWeights D where
  L := (cert.L : ℝ) / (cert.den : ℝ)
  p := fun v =>
    if v ∈ DeepSites D then (cert.pTau.getD (P.tauOf v) 0 : ℝ) / (cert.den : ℝ)
    else if v ∈ ShellSites D then P.pShell v
    else if h : ∃ k : Fin D.B, D.boundary.owner k = v then P.pBnd h.choose
    else 0
  lx := P.lx
  lx_antisymm := P.lx_antisymm
  le := P.le
  le_antisymm := P.le_antisymm
  phi1 := P.phi1
  phi2 := P.phi2
  wL := fun _ => 0
  wR := fun _ => 0

theorem buildK4GlobalDualWeights_L (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) :
    (buildK4GlobalDualWeights D cert P).L = (cert.L : ℝ) / (cert.den : ℝ) := rfl

theorem buildK4GlobalDualWeights_p_deep (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) {v : Fin D.m} (hv : v ∈ DeepSites D) :
    (buildK4GlobalDualWeights D cert P).p v =
      (cert.pTau.getD (P.tauOf v) 0 : ℝ) / (cert.den : ℝ) := by
  simp [buildK4GlobalDualWeights, hv]

theorem buildK4GlobalDualWeights_p_shell (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) {s : Fin D.m} (hs : s ∈ ShellSites D) :
    (buildK4GlobalDualWeights D cert P).p s = P.pShell s := by
  have hnd : s ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hs
  simp [buildK4GlobalDualWeights, hnd, hs]

theorem buildK4GlobalDualWeights_p_bnd (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) (k : Fin D.B) :
    (buildK4GlobalDualWeights D cert P).p (D.boundary.owner k) = P.pBnd k := by
  have hni : D.boundary.owner k ∉ D.interiorSites := by
    rw [mem_interiorSites_iff]; exact not_not.mpr (D.boundary.owner_boundary k)
  have hnd : D.boundary.owner k ∉ DeepSites D := fun h => hni (DeepSites_subset_interior D h)
  have hns : D.boundary.owner k ∉ ShellSites D := fun h => hni (ShellSites_subset_interior D h)
  have hex : ∃ k' : Fin D.B, D.boundary.owner k' = D.boundary.owner k := ⟨k, rfl⟩
  simp only [buildK4GlobalDualWeights, hnd, hns, ↓reduceIte, hex, ↓reduceDIte]
  congr 1
  exact D.boundary.owner_injective hex.choose_spec

theorem buildK4GlobalDualWeights_wL (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) (k : Fin D.B) :
    (buildK4GlobalDualWeights D cert P).wL k = 0 := rfl

theorem buildK4GlobalDualWeights_wR (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) (k : Fin D.B) :
    (buildK4GlobalDualWeights D cert P).wR k = 0 := rfl

/-- Zero-footprint balance (`wL + wR ≤ 0`) holds unconditionally for
`buildK4GlobalDualWeights`. -/
theorem buildK4GlobalDualWeights_hpsi (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (P : K4DualPriceData D cert) :
    ∀ k : Fin D.B,
      (buildK4GlobalDualWeights D cert P).wL k +
      (buildK4GlobalDualWeights D cert P).wR (ownerPrev D k) ≤ 0 := by
  intro k; simp [buildK4GlobalDualWeights]

/-! ### Section 4B: Certified Physical Slot Oracle Construction (`K4PhysicalOracleCert`) -/

/-- Helper transferring `dualFaceWeight` directly to `PhysicalFaceSlot.ofPositiveTriangle`
via `Oracles.PhysicalBridge.dualFaceWeight_eq_physicalFaceWeight`. -/
theorem dualFaceWeight_eq_ofPositiveTriangle_weight (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D) (f : D.Face) (sp : FaceSpec)
    (hp0 : (sp.p0 : ℝ) = W.p (positiveTriangle f).a)
    (hp1 : (sp.p1 : ℝ) = W.p (positiveTriangle f).b)
    (hp2 : (sp.p2 : ℝ) = W.p (positiveTriangle f).c)
    (hl0 : (sp.l0 : ℝ) = W.lx ((positiveTriangle f).b, (positiveTriangle f).c))
    (hl1 : (sp.l1 : ℝ) = W.lx ((positiveTriangle f).c, (positiveTriangle f).a))
    (hl2 : (sp.l2 : ℝ) = W.lx ((positiveTriangle f).a, (positiveTriangle f).b))
    (hm0 : (sp.m0 : ℝ) = W.le ((positiveTriangle f).b, (positiveTriangle f).c))
    (hm1 : (sp.m1 : ℝ) = W.le ((positiveTriangle f).c, (positiveTriangle f).a))
    (hm2 : (sp.m2 : ℝ) = W.le ((positiveTriangle f).a, (positiveTriangle f).b)) :
    dualFaceWeight W f = (PhysicalFaceSlot.ofPositiveTriangle D sp f).weight := by
  rw [DiskCovering.N30.Lower.Residual.FlowDuality.Realization.PhysicalFaceSlot.ofPositiveTriangle_weight]
  exact dualFaceWeight_eq_physicalFaceWeight hU W f sp hp0 hp1 hp2 hl0 hl1 hl2 hm0 hm1 hm2

/-- Helper transferring `dualStepBoundaryWeight` directly to any matching
`PhysicalBoundarySlot` (`ordinary`, `cut1Skip`, `quad2Skip`, or `leafChord`). -/
theorem dualStepBoundaryWeight_eq_slot_weight {D : RadialStrictVoronoiCover 30 radius}
    (W : GlobalDualWeights D) {sp : BoundarySpec}
    (k : Fin D.B) (r : ℕ) (wL wR : ℝ)
    (slot : PhysicalBoundarySlot D sp)
    (hSlotEq : slot.weight = boundaryEdgeWeight sp D k (ownerStep D r k))
    (hL : (sp.L : ℝ) = W.L)
    (hpi : (sp.pi : ℝ) = W.p (D.boundary.owner k))
    (hpj : (sp.pj : ℝ) = W.p (D.boundary.owner (ownerStep D r k)))
    (hlx : (sp.lx : ℝ) = W.lx (D.boundary.owner k, D.boundary.owner (ownerStep D r k)))
    (hle : (sp.le : ℝ) = W.le (D.boundary.owner k, D.boundary.owner (ownerStep D r k)))
    (hp1i : (sp.p1i : ℝ) = W.phi1 (D.boundary.owner k))
    (hp1j : (sp.p1j : ℝ) = W.phi1 (D.boundary.owner (ownerStep D r k)))
    (hp2i : (sp.p2i : ℝ) = W.phi2 (D.boundary.owner k))
    (hp2j : (sp.p2j : ℝ) = W.phi2 (D.boundary.owner (ownerStep D r k)))
    (hwi : (sp.wi : ℝ) = wL) (hwj : (sp.wj : ℝ) = wR) :
    dualStepBoundaryWeight W k r wL wR = slot.weight := by
  rw [hSlotEq]
  exact dualStepBoundaryWeight_eq_boundaryEdgeWeight W k r wL wR sp
    hL hpi hpj hlx hle hp1i hp1j hp2i hp2j hwi hwj

/-- Certified physical oracle table binding every surviving face, every
surviving boundary arc (ordinary, single-ear cut, quad cap, or virtual leaf
chord with Eq. (17) footprint weights), and every virtual leaf pad triangle on
`D`'s excised complex `E` directly to certified `FaceSpec`, `BoundarySpec`, and
`PadParams` bounds from `Oracles.PhysicalBridge`. -/
structure K4CertifiedSlotOracle (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) where
  faceSpec : Nat → FaceSpec
  face_ord : ∀ idx < cert.faceBounds.size,
    (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx)
  face_cert : ∀ idx < cert.faceBounds.size,
    (∃ t : BoxTree 2, checkFaceTree (faceSpec idx) (cert.faceBounds.getD idx 0) t = true) ∨
    (∃ depth : Nat, autoCheckFace (faceSpec idx) (cert.faceBounds.getD idx 0) depth = true)
  faceIdxOf : D.Face → Nat
  faceIdx_lt : ∀ f ∈ E.survivingFaces, faceIdxOf f < cert.faceBounds.size
  faceSlot : (f : D.Face) → PhysicalFaceSlot D (faceSpec (faceIdxOf f))
  faceSlot_weight : ∀ f ∈ E.survivingFaces,
    dualFaceWeight (buildK4GlobalDualWeights D cert P) f = (faceSlot f).weight
  bndSpec : Nat → BoundarySpec
  bnd_scale : ∀ idx < cert.bndBounds.size, AtScaleU30 (bndSpec idx)
  bnd_cert : ∀ idx < cert.bndBounds.size,
    (∃ t : BoxTree 3, checkBoundaryTree (bndSpec idx) (cert.bndBounds.getD idx 0) t = true) ∨
    (∃ depth : Nat, autoCheckBoundary (bndSpec idx) (cert.bndBounds.getD idx 0) depth = true)
  bndIdxOf : Fin cert.B0 → Nat
  bndIdx_lt : ∀ i : Fin cert.B0, bndIdxOf i < cert.bndBounds.size
  bndSlot : (i : Fin cert.B0) → PhysicalBoundarySlot D (bndSpec (bndIdxOf i))
  bndSlot_weight : ∀ i : Fin cert.B0,
    dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
      (E.blocks i).startIdx (E.blocks i).stepLen
      (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i) =
    (bndSlot i).weight
  padParams : Nat → PadParams
  pad_cert : ∀ idx < cert.padBounds.size,
    (∃ tCCW tCW : BoxTree 3,
      checkPadTree ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) tCCW = true ∧
      checkPadTree ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) tCW = true) ∨
    (∃ depth : Nat,
      autoCheckPad ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) depth = true ∧
      autoCheckPad ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) depth = true)
  padBlocks : Finset (Fin cert.B0)
  pad_zero_outside : ∀ i : Fin cert.B0, i ∉ padBlocks → (E.blocks i).padWeight = 0
  padIdxOf : Fin cert.B0 → Nat
  padIdx_lt : ∀ i ∈ padBlocks, padIdxOf i < cert.padBounds.size
  padSlot : (i : Fin cert.B0) → PhysicalPadSlot D (padParams (padIdxOf i))
  padSlot_weight : ∀ i ∈ padBlocks, (E.blocks i).padWeight = (padSlot i).weight

namespace K4CertifiedSlotOracle

variable {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
  {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}

/-- Physical face-slot valuation: maximum actual `dualFaceWeight` on `D` across
all surviving faces mapped to slot `idx` (falling back to the certified bound
only when slot `idx` is unoccupied on `D`). -/
def faceVal (O : K4CertifiedSlotOracle D cert E P) (idx : Nat) : ℝ :=
  let s := E.survivingFaces.filter (fun f => O.faceIdxOf f = idx)
  if h : s.Nonempty then s.sup' h (dualFaceWeight (buildK4GlobalDualWeights D cert P))
  else (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Physical boundary-slot valuation: maximum actual excised chord weight on `D`
across all `Fin cert.B0` arcs mapped to slot `idx`. -/
def bndVal (O : K4CertifiedSlotOracle D cert E P) (idx : Nat) : ℝ :=
  let s := (Finset.univ : Finset (Fin cert.B0)).filter (fun i => O.bndIdxOf i = idx)
  if h : s.Nonempty then
    s.sup' h (fun i =>
      dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
        (E.blocks i).startIdx (E.blocks i).stepLen
        (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i))
  else (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Physical virtual-pad valuation: maximum actual `padWeight` on `D` across
all excised leaf blocks mapped to slot `idx`. -/
def padVal (O : K4CertifiedSlotOracle D cert E P) (idx : Nat) : ℝ :=
  let s := O.padBlocks.filter (fun i => O.padIdxOf i = idx)
  if h : s.Nonempty then s.sup' h (fun i => (E.blocks i).padWeight)
  else (cert.padBounds.getD idx 0 : ℝ) / (S : ℝ)

theorem dualFaceWeight_le_faceVal (O : K4CertifiedSlotOracle D cert E P)
    {f : D.Face} (hf : f ∈ E.survivingFaces) :
    dualFaceWeight (buildK4GlobalDualWeights D cert P) f ≤ O.faceVal (O.faceIdxOf f) := by
  let s := E.survivingFaces.filter (fun g => O.faceIdxOf g = O.faceIdxOf f)
  have hmem : f ∈ s := Finset.mem_filter.mpr ⟨hf, rfl⟩
  have hne : s.Nonempty := ⟨f, hmem⟩
  dsimp only [faceVal]
  simp only [show (E.survivingFaces.filter fun g => O.faceIdxOf g = O.faceIdxOf f).Nonempty from hne,
    ↓reduceDIte]
  exact Finset.le_sup' (dualFaceWeight (buildK4GlobalDualWeights D cert P)) hmem

theorem dualStepBoundaryWeight_le_bndVal (O : K4CertifiedSlotOracle D cert E P)
    (i : Fin cert.B0) :
    dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
      (E.blocks i).startIdx (E.blocks i).stepLen
      (eq17LeftWeight E.cutBit P.cp i) (eq17RightWeight E.cutBit P.cp i) ≤
      O.bndVal (O.bndIdxOf i) := by
  let s := (Finset.univ : Finset (Fin cert.B0)).filter (fun j => O.bndIdxOf j = O.bndIdxOf i)
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hne : s.Nonempty := ⟨i, hmem⟩
  dsimp only [bndVal]
  simp only [show ((Finset.univ : Finset (Fin cert.B0)).filter fun j =>
      O.bndIdxOf j = O.bndIdxOf i).Nonempty from hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j =>
    dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
      (E.blocks j).startIdx (E.blocks j).stepLen
      (eq17LeftWeight E.cutBit P.cp j) (eq17RightWeight E.cutBit P.cp j)) hmem

theorem padWeight_le_padVal (O : K4CertifiedSlotOracle D cert E P)
    {i : Fin cert.B0} (hi : i ∈ O.padBlocks) :
    (E.blocks i).padWeight ≤ O.padVal (O.padIdxOf i) := by
  let s := O.padBlocks.filter (fun j => O.padIdxOf j = O.padIdxOf i)
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hne : s.Nonempty := ⟨i, hmem⟩
  dsimp only [padVal]
  simp only [show (O.padBlocks.filter fun j => O.padIdxOf j = O.padIdxOf i).Nonempty from hne,
    ↓reduceDIte]
  exact Finset.le_sup' (fun j => (E.blocks j).padWeight) hmem

/-- Construct `FlowAndDPRealization.K4PhysicalOracleCert D cert` directly from
`O: K4CertifiedSlotOracle D cert E P`, using the concrete maximizing physical
slot on `D` for every occupied face/boundary/pad index. -/
def toPhysicalOracleCert (O : K4CertifiedSlotOracle D cert E P) :
    K4PhysicalOracleCert D cert where
  faceSpec := O.faceSpec
  faceVal := O.faceVal
  face_sound := by
    intro idx hlt
    let s := E.survivingFaces.filter (fun f => O.faceIdxOf f = idx)
    by_cases hne : s.Nonempty
    · left
      obtain ⟨f, hf, hsup⟩ :=
        Finset.exists_mem_eq_sup' hne (dualFaceWeight (buildK4GlobalDualWeights D cert P))
      have hfs : f ∈ E.survivingFaces := (Finset.mem_filter.mp hf).1
      have hfi : O.faceIdxOf f = idx := (Finset.mem_filter.mp hf).2
      let hslot : PhysicalFaceSlot D (O.faceSpec idx) := hfi ▸ O.faceSlot f
      have hwt : hslot.weight = (O.faceSlot f).weight := by
        dsimp only [hslot]; cases hfi; rfl
      refine ⟨hslot, ?_, O.face_ord idx hlt, O.face_cert idx hlt⟩
      dsimp only [faceVal]
      simp only [show (E.survivingFaces.filter fun g => O.faceIdxOf g = idx).Nonempty from hne,
        ↓reduceDIte]
      change s.sup' hne (dualFaceWeight (buildK4GlobalDualWeights D cert P)) ≤ hslot.weight
      rw [hsup, hwt, O.faceSlot_weight f hfs]
    · right
      dsimp only [faceVal]
      simp only [show ¬(E.survivingFaces.filter fun g => O.faceIdxOf g = idx).Nonempty from hne,
        ↓reduceDIte]
      exact le_rfl
  bndSpec := O.bndSpec
  bndVal := O.bndVal
  bnd_sound := by
    intro idx hlt
    let s := (Finset.univ : Finset (Fin cert.B0)).filter (fun i => O.bndIdxOf i = idx)
    by_cases hne : s.Nonempty
    · left
      obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup' hne (fun j =>
        dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
          (E.blocks j).startIdx (E.blocks j).stepLen
          (eq17LeftWeight E.cutBit P.cp j) (eq17RightWeight E.cutBit P.cp j))
      have hii : O.bndIdxOf i = idx := (Finset.mem_filter.mp hi).2
      let hslot : PhysicalBoundarySlot D (O.bndSpec idx) := hii ▸ O.bndSlot i
      have hwt : hslot.weight = (O.bndSlot i).weight := by
        dsimp only [hslot]; cases hii; rfl
      refine ⟨hslot, ?_, O.bnd_scale idx hlt, O.bnd_cert idx hlt⟩
      dsimp only [bndVal]
      simp only [show ((Finset.univ : Finset (Fin cert.B0)).filter fun j =>
          O.bndIdxOf j = idx).Nonempty from hne, ↓reduceDIte]
      change s.sup' hne (fun j =>
        dualStepBoundaryWeight (buildK4GlobalDualWeights D cert P)
          (E.blocks j).startIdx (E.blocks j).stepLen
          (eq17LeftWeight E.cutBit P.cp j) (eq17RightWeight E.cutBit P.cp j)) ≤ hslot.weight
      rw [hsup, hwt, O.bndSlot_weight i]
    · right
      dsimp only [bndVal]
      simp only [show ¬((Finset.univ : Finset (Fin cert.B0)).filter fun j =>
          O.bndIdxOf j = idx).Nonempty from hne, ↓reduceDIte]
      exact le_rfl
  padParams := O.padParams
  padVal := O.padVal
  pad_sound := by
    intro idx hlt
    let s := O.padBlocks.filter (fun i => O.padIdxOf i = idx)
    by_cases hne : s.Nonempty
    · left
      obtain ⟨i, hi, hsup⟩ :=
        Finset.exists_mem_eq_sup' hne (fun j => (E.blocks j).padWeight)
      have hip : i ∈ O.padBlocks := (Finset.mem_filter.mp hi).1
      have hii : O.padIdxOf i = idx := (Finset.mem_filter.mp hi).2
      let hslot : PhysicalPadSlot D (O.padParams idx) := hii ▸ O.padSlot i
      have hwt : hslot.weight = (O.padSlot i).weight := by
        dsimp only [hslot]; cases hii; rfl
      refine ⟨hslot, ?_, O.pad_cert idx hlt⟩
      dsimp only [padVal]
      simp only [show (O.padBlocks.filter fun j => O.padIdxOf j = idx).Nonempty from hne,
        ↓reduceDIte]
      change s.sup' hne (fun j => (E.blocks j).padWeight) ≤ hslot.weight
      rw [hsup, hwt, O.padSlot_weight i hip]
    · right
      dsimp only [padVal]
      simp only [show ¬(O.padBlocks.filter fun j => O.padIdxOf j = idx).Nonempty from hne,
        ↓reduceDIte]
      exact le_rfl

theorem toOracleValid (hU : D.rho < upperRadius) (O : K4CertifiedSlotOracle D cert E P) :
    K4OracleValid cert O.faceVal O.bndVal O.padVal :=
  O.toPhysicalOracleCert.toOracleValid hU

end K4CertifiedSlotOracle

/-! ### Section 4C: Deep-Core Witness Construction (`condB`/`condC`, `d = 1`, `intCore`, `mTau`) -/

/-- Deep-core witness binding `D`'s `DDD` faces and deep sites `(t_v, b_v, r_v)`
to either `cert.condB`/`cert.condC` (`useIntCore = false`, including `d = 1`)
or `cert.intCoreRows` (`useIntCore = true`, including per-role `mTau` and
complement-peeled `exclCoreTuples`). -/
inductive K4DeepCoreBinding (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (O : K4CertifiedSlotOracle D cert E P) where
  | condBC
      (hNoIC : cert.useIntCore = false)
      (hDddSurv : dddFaces D ⊆ E.survivingFaces)
      (bRowOf : D.Face → K4CondB)
      (hbMem : ∀ f ∈ dddFaces D, bRowOf f ∈ cert.condB.toList)
      (hbFace : ∀ f ∈ dddFaces D, (bRowOf f).faceIdx = O.faceIdxOf f)
      (hbVerts : ∀ f ∈ dddFaces D,
        ∃ v0 v1 v2 : Fin D.m, v0 ≠ v1 ∧ v1 ≠ v2 ∧ v2 ≠ v0 ∧ f.val = {v0, v1, v2} ∧
          (bRowOf f).t0 = P.tauOf v0 ∧ (bRowOf f).t1 = P.tauOf v1 ∧ (bRowOf f).t2 = P.tauOf v2)
      (cRowOf : Fin D.m → K4CondC)
      (hcMem : ∀ v ∈ DeepSites D, cRowOf v ∈ cert.condC.toList)
      (hcSpec : ∀ v ∈ DeepSites D,
        (cRowOf v).tauIdx = P.tauOf v ∧
        (cRowOf v).tVal = deepDssCount D v ∧
        (cRowOf v).bVal = deepBranchCount D v ∧
        (cRowOf v).rVal = deepDddCount D v)
  | intCore
      (hIC : cert.useIntCore = true)
      (hDddSurv : dddFaces D ⊆ E.survivingFaces)
      (coreTuple : IntCoreTuple)
      (row : K4IntCoreRow)
      (alphaIdx : Option Nat)
      (hRowF : row.fVal = (dddFaces D).card)
      (hRowMem : coreTuple ∉ cert.exclCoreTuples → row ∈ cert.intCoreRows.toList)
      (hAlpha : cert.mTau = true → ∃ ai, alphaIdx = some ai ∧ ai ∈ row.admAlphas.toList)
      (hDddPerm : row.dddFaces.toList.Perm ((dddFaces D).toList.map O.faceIdxOf))
      (hDeepPerm : row.deepSpecs.toList.Perm
        ((DeepSites D).toList.map fun v =>
          ⟨P.tauOf v, deepDssCount D v, deepBranchCount D v⟩))

namespace K4DeepCoreBinding

variable {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
  {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
  {O : K4CertifiedSlotOracle D cert E P}

theorem dddSurv (DC : K4DeepCoreBinding D cert E P O) : dddFaces D ⊆ E.survivingFaces := by
  cases DC with
  | condBC _ h _ _ _ _ _ _ _ => exact h
  | intCore _ h _ _ _ _ _ _ _ _ => exact h

private theorem finset_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

def coreTuple : K4DeepCoreBinding D cert E P O → Option IntCoreTuple
  | .condBC .. => none
  | .intCore _ _ ct .. => some ct

def alphaIdx : K4DeepCoreBinding D cert E P O → Option Nat
  | .condBC .. => none
  | .intCore _ _ _ _ ai .. => ai

/-- Single-cut `e1` dual budget term across both global (`mTau = false`) and
per-role (`mTau = true`, `e1 = 1`) modes. -/
def mBudget (DC : K4DeepCoreBinding D cert E P O) : Int :=
  if cert.mTau then
    match DC.alphaIdx with
    | some ai => cert.mAlphaList.getD ai 0
    | none => 0
  else (cert.e1 : Int) * cert.M

/-- Construct the concrete `FlowDuality.K4CoreWitness` from `DC`. -/
def toCoreWitness (DC : K4DeepCoreBinding D cert E P O) :
    K4CoreWitness cert O.faceVal (dddFaces D).card DC.coreTuple :=
  match DC with
  | .condBC hNoIC _ bRowOf hbMem _ _ cRowOf hcMem _ =>
      K4CoreWitness.ofCondBC hNoIC
        ((dddFaces D).toList.map bRowOf)
        (fun r hr => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
          exact hbMem f (Finset.mem_toList.mp hf))
        ((DeepSites D).toList.map cRowOf)
        (fun r hr => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          exact hcMem v (Finset.mem_toList.mp hv))
  | .intCore hIC _ _ row alphaIdx _ hRowMem hAlpha _ _ =>
      K4CoreWitness.ofIntCore hIC row alphaIdx hRowMem hAlpha

/-- Helper lemma: double-counting `Z[tauOf v]` over `DDD` faces equals
`∑ v ∈ DeepSites D, deepDddCount D v * Z[tauOf v]`. -/
private theorem sum_ddd_Z_eq_sum_deep_r_Z (g : Fin D.m → ℝ)
    (bRowOf : D.Face → K4CondB) (zOf : Nat → ℝ)
    (hZ : ∀ v ∈ DeepSites D, zOf (P.tauOf v) = g v)
    (hbVerts : ∀ f ∈ dddFaces D,
      ∃ v0 v1 v2 : Fin D.m, v0 ≠ v1 ∧ v1 ≠ v2 ∧ v2 ≠ v0 ∧ f.val = {v0, v1, v2} ∧
        (bRowOf f).t0 = P.tauOf v0 ∧ (bRowOf f).t1 = P.tauOf v1 ∧ (bRowOf f).t2 = P.tauOf v2) :
    (∑ f ∈ dddFaces D,
      (zOf (bRowOf f).t0 + zOf (bRowOf f).t1 + zOf (bRowOf f).t2)) =
    ∑ v ∈ DeepSites D, (deepDddCount D v : ℝ) * g v := by
  have hface (f : D.Face) (hf : f ∈ dddFaces D) :
      zOf (bRowOf f).t0 + zOf (bRowOf f).t1 + zOf (bRowOf f).t2 =
        ∑ v ∈ DeepSites D, if v ∈ f.val then g v else 0 := by
    obtain ⟨v0, v1, v2, h01, h12, h20, hval, ht0, ht1, ht2⟩ := hbVerts f hf
    have hsub : f.val ⊆ DeepSites D := (mem_dddFaces_iff D f).mp hf
    have hv0 : v0 ∈ DeepSites D := hsub (by rw [hval]; simp)
    have hv1 : v1 ∈ DeepSites D := hsub (by rw [hval]; simp)
    have hv2 : v2 ∈ DeepSites D := hsub (by rw [hval]; simp)
    rw [ht0, ht1, ht2, hZ v0 hv0, hZ v1 hv1, hZ v2 hv2]
    have hfilt : (∑ v ∈ DeepSites D, if v ∈ f.val then g v else 0) =
        ∑ v ∈ ({v0, v1, v2} : Finset (Fin D.m)), g v := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp only [Finset.mem_filter, hval, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨hsub (by rw [hval]; simpa using h), h⟩⟩
    rw [hfilt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      h01, h12, h20.symm, or_self, not_false_eq_true, Finset.sum_singleton]
    ring
  rw [Finset.sum_congr rfl hface, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold deepDddCount
  have heq : (dddFaces D).filter (fun f => v ∈ f.val) = incidentFaces D v ∩ dddFaces D := by
    ext f; simp [incidentFaces, actualDelaunayFaces, Finset.mem_inter, and_comm]
  rw [heq]

/-- **Unified Deep-Core Budget + Residual Reduction Theorem**:
across ALL core modes (`condB`/`condC` with `d ≥ 2` or `d = 1`, `fHi = 0` or
`0 < fHi`, and `intCore` with `mTau = false` or `mTau = true`),
`evalK4BudgetReal cert (dddFaces D).card + DC.toCoreWitness.residual` cancels
`Fd`, `Dd`, `Z`, and `dCoreByF` identically and exposes the exact deep-site
angle, `(t, b)` incidence, `evalN23Term`, and macro-budget terms. -/
theorem budget_add_residual_eq (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert) (DC : K4DeepCoreBinding D cert E P O) :
    let W := buildK4GlobalDualWeights D cert P
    evalK4BudgetReal cert (dddFaces D).card + DC.toCoreWitness.residual =
      (∑ f ∈ dddFaces D, O.faceVal (O.faceIdxOf f)) -
      2 * Real.pi * W.L -
      2 * Real.pi * (∑ v ∈ DeepSites D, W.p v) +
      (∑ v ∈ DeepSites D,
        ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
         (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ))) +
      (cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
      (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) +
      (2 * (cert.d : ℝ) - 2 - ((dddFaces D).card : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
      (DC.mBudget : ℝ) / (S : ℝ) +
      (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
      (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
      (if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0) -
      (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) -
      (cert.lamG : ℝ) / (S : ℝ) := by
  intro W
  have hG := checkK4Slice_full_guards hchk
  have hDeepPi : (∑ v ∈ DeepSites D,
      ((-2 * (cert.pTau.getD (P.tauOf v) 0 : ℝ)) / (cert.den : ℝ)) * Real.pi) =
      -(2 * Real.pi * (∑ v ∈ DeepSites D, W.p v)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [buildK4GlobalDualWeights_p_deep D cert P hv]
    ring
  have hLPi : ((-2 * (cert.L : ℝ)) / (cert.den : ℝ)) * Real.pi = -(2 * Real.pi * W.L) := by
    rw [buildK4GlobalDualWeights_L]; ring
  cases DC with
  | condBC hNoIC hDddSurv bRowOf hbMem hbFace hbVerts cRowOf hcMem hcSpec =>
    have hmTauF : cert.mTau = false := by
      cases hm : cert.mTau with
      | false => rfl
      | true => exact absurd ((hG.mTau_true hm).1) (by simp [hNoIC])
    have hmBud : (K4DeepCoreBinding.condBC hNoIC hDddSurv bRowOf hbMem hbFace hbVerts
        cRowOf hcMem hcSpec).mBudget = (cert.e1 : Int) * cert.M := by
      simp [K4DeepCoreBinding.mBudget, hmTauF]
    -- Convert list sums in `ofCondBC` to Finset sums
    have hBsum : (((dddFaces D).toList.map bRowOf).map (evalK4CondBReal cert O.faceVal)).sum =
        (∑ f ∈ dddFaces D, O.faceVal (O.faceIdxOf f)) -
        (if 0 < cert.fHi then ((dddFaces D).card : ℝ) * ((cert.Fd : ℝ) / (S : ℝ)) else 0) -
        ∑ v ∈ DeepSites D, (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) := by
      rw [List.map_map, finset_toList_map_sum]
      have hterm (f : D.Face) (hf : f ∈ dddFaces D) :
          (evalK4CondBReal cert O.faceVal ∘ bRowOf) f =
            O.faceVal (O.faceIdxOf f) -
            (if 0 < cert.fHi then (cert.Fd : ℝ) / (S : ℝ) else (cert.Cs : ℝ) / (S : ℝ)) -
            ((cert.Z.getD (bRowOf f).t0 0 : ℝ) / (S : ℝ) +
             (cert.Z.getD (bRowOf f).t1 0 : ℝ) / (S : ℝ) +
             (cert.Z.getD (bRowOf f).t2 0 : ℝ) / (S : ℝ)) := by
        simp only [Function.comp_apply, evalK4CondBReal, hbFace f hf]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hZ := sum_ddd_Z_eq_sum_deep_r_Z (P := P)
        (fun v => (cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) bRowOf
        (fun idx => (cert.Z.getD idx 0 : ℝ) / (S : ℝ)) (fun _ _ => rfl) hbVerts
      rw [hZ]
      by_cases hfh : 0 < cert.fHi
      · simp only [hfh, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      · have hf0 : (dddFaces D).card = 0 := by have := hMatch.f_le; omega
        have hEmp : dddFaces D = ∅ := Finset.card_eq_zero.mp hf0
        simp only [hfh, ↓reduceIte, hEmp, Finset.sum_empty, sub_zero]
    have hCsum : (((DeepSites D).toList.map cRowOf).map (evalK4CondCReal cert)).sum =
        -(2 * Real.pi * (∑ v ∈ DeepSites D, W.p v)) +
        (∑ v ∈ DeepSites D,
          ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ))) +
        (∑ v ∈ DeepSites D,
          (deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ))) -
        (cert.d : ℝ) * ((cert.Dd : ℝ) / (S : ℝ)) := by
      rw [List.map_map, finset_toList_map_sum]
      have hterm (v : Fin D.m) (hv : v ∈ DeepSites D) :
          (evalK4CondCReal cert ∘ cRowOf) v =
            (((-2 * (cert.pTau.getD (P.tauOf v) 0 : ℝ)) / (cert.den : ℝ)) * Real.pi) +
            ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ)) +
            ((deepDddCount D v : ℝ) * ((cert.Z.getD (P.tauOf v) 0 : ℝ) / (S : ℝ))) -
            ((cert.Dd : ℝ) / (S : ℝ)) := by
        obtain ⟨h1, h2, h3, h4⟩ := hcSpec v hv
        simp only [Function.comp_apply, evalK4CondCReal, h1, h2, h3, h4]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, hDeepPi, Finset.sum_const, nsmul_eq_mul,
        DeepSites_card, hMatch.d_eq]
    have hRes : (K4DeepCoreBinding.condBC hNoIC hDddSurv bRowOf hbMem hbFace hbVerts
        cRowOf hcMem hcSpec).toCoreWitness.residual =
        (((dddFaces D).toList.map bRowOf).map (evalK4CondBReal cert O.faceVal)).sum +
        (((DeepSites D).toList.map cRowOf).map (evalK4CondCReal cert)).sum := rfl
    rw [hRes, hBsum, hCsum, hmBud]
    dsimp only [evalK4BudgetReal]
    rw [hLPi]
    simp only [hNoIC, hmTauF, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast,
      mul_div_assoc]
    ring
  | intCore hIC hDddSurv ct row ai hRowF hRowMem hAlpha hDddPerm hDeepPerm =>
    have hFsum : (row.dddFaces.toList.map O.faceVal).sum =
        ∑ f ∈ dddFaces D, O.faceVal (O.faceIdxOf f) := by
      rw [(hDddPerm.map O.faceVal).sum_eq, List.map_map, finset_toList_map_sum]
      rfl
    have hDsum : (row.deepSpecs.toList.map fun ds =>
        ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
          (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : ℝ) / (S : ℝ)).sum =
        -(2 * Real.pi * (∑ v ∈ DeepSites D, W.p v)) +
        ∑ v ∈ DeepSites D,
          ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
           (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ)) := by
      let g : K4DeepSpec → ℝ := fun ds =>
        ((-2 * (cert.pTau.getD ds.tauIdx 0 : ℝ)) / (cert.den : ℝ)) * Real.pi +
          (ds.tVal : ℝ) * ((cert.X.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          2 * (ds.bVal : ℝ) * ((cert.Y.getD ds.tauIdx 0 : ℝ) / (S : ℝ)) +
          (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi ds.tVal ds.bVal : ℝ) / (S : ℝ)
      change (row.deepSpecs.toList.map g).sum = _
      rw [(hDeepPerm.map g).sum_eq, List.map_map, finset_toList_map_sum]
      have hsplit : (∑ v ∈ DeepSites D,
          (g ∘ fun v => ⟨P.tauOf v, deepDssCount D v, deepBranchCount D v⟩) v) =
          (∑ v ∈ DeepSites D,
            ((-2 * (cert.pTau.getD (P.tauOf v) 0 : ℝ)) / (cert.den : ℝ)) * Real.pi) +
          (∑ v ∈ DeepSites D,
            ((deepDssCount D v : ℝ) * ((cert.X.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (P.tauOf v) 0 : ℝ) / (S : ℝ)) +
             (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => by dsimp only [Function.comp_apply, g]; ring
      rw [hsplit, hDeepPi]
    have hRes : (K4DeepCoreBinding.intCore hIC hDddSurv ct row ai hRowF hRowMem hAlpha
        hDddPerm hDeepPerm).toCoreWitness.residual =
        evalK4IntCoreRowReal cert O.faceVal row ai := rfl
    rw [hRes]
    dsimp only [evalK4IntCoreRowReal, evalK4BudgetReal, K4DeepCoreBinding.mBudget,
      K4DeepCoreBinding.alphaIdx]
    rw [hFsum, hDsum, hRowF, hLPi]
    by_cases hm : cert.mTau = true
    · cases ai with
      | none =>
        simp only [hIC, hm, ↓reduceIte, Int.cast_zero, zero_div]
        ring
      | some a0 =>
        simp only [hIC, hm, ↓reduceIte]
        ring
    · have hmf : cert.mTau = false := Bool.eq_false_iff.mpr hm
      cases ai <;>
        simp only [hIC, hmf, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast,
          mul_div_assoc] <;>
        ring

end K4DeepCoreBinding

/-! ## Section 5: Macro-Flow Corridor Cycle Decomposition & Proof of `dual_decomposition` -/

/-- Block witness attached to one macro-flow transition edge `e`:
- `.plain` for ordinary `A1` / `A2(xb=0,1)` / `A3` / `A3_ear` / unfactored `A3_ear2` edges,
- `.psi` wrapping a concrete `K4PsiPathWitness` for `.a2Psi blkIdx a b` edges,
- `.fc6` wrapping a concrete `K4FactoredC6PathWitness` for `.a3Ear2 (some fc6Idx)` edges. -/
inductive K4EdgeBlockWitness (cert : K4SliceCert) : K4EdgeKind → Type where
  | plain {k : K4EdgeKind}
      (hNotPsi : ∀ blkIdx a b, k ≠ .a2Psi blkIdx a b)
      (hNotFc6 : ∀ fc6Idx, k ≠ .a3Ear2 (some fc6Idx)) :
      K4EdgeBlockWitness cert k
  | psi {blkIdx a b : Nat} (hlt : blkIdx < cert.psiBlocks.size)
      (pw : K4PsiPathWitness (cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩) a b) :
      K4EdgeBlockWitness cert (.a2Psi blkIdx a b)
  | fc6 {fc6Idx : Nat} (hlt : fc6Idx < cert.fc6Certs.size)
      (cw : K4FactoredC6PathWitness (cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩)) :
      K4EdgeBlockWitness cert (.a3Ear2 (some fc6Idx))

def K4EdgeBlockWitness.weight {cert : K4SliceCert} {k : K4EdgeKind} :
    K4EdgeBlockWitness cert k → Int
  | .plain _ _ => 0
  | .psi _ pw => pw.weight
  | .fc6 _ cw => cw.weight

def K4EdgeBlockWitness.psiWeightAt {cert : K4SliceCert} {k : K4EdgeKind}
    (blkIdx a b : Nat) : K4EdgeBlockWitness cert k → Option Int
  | .psi (blkIdx := bi) (a := ai) (b := bi') _ pw =>
      if bi = blkIdx ∧ ai = a ∧ bi' = b then some pw.weight else none
  | _ => none

def K4EdgeBlockWitness.fc6WeightAt {cert : K4SliceCert} {k : K4EdgeKind}
    (fc6Idx : Nat) : K4EdgeBlockWitness cert k → Option Int
  | .fc6 (fc6Idx := fi) _ cw => if fi = fc6Idx then some cw.weight else none
  | _ => none

/-- Concrete physical trace for one transition edge `edge ∈ cert.edges` in the
cyclic shell-boundary corridor decomposition of `D`, binding its direct
face/boundary/pad slots and any `Psi` / factored-`C6` block faces/arcs. -/
structure K4CycleEdgeTrace (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) (E : K4ExcisedComplex D cert.B0)
    (P : K4DualPriceData D cert) (O : K4CertifiedSlotOracle D cert E P) where
  edge : K4TransEdge
  edge_mem : edge ∈ cert.edges.toList
  directFaces : List D.Face
  directFaces_idx : directFaces.map O.faceIdxOf = edge.faceIdxs.toList
  directBnds : List (Fin cert.B0)
  directBnds_idx : directBnds.map O.bndIdxOf = edge.bndIdxs.toList
  directPads : List (Fin cert.B0)
  directPads_idx : directPads.map O.padIdxOf = edge.padIdxs.toList
  blockFaces : List D.Face
  blockBnds : List (Fin cert.B0)
  blockConst : Int
  blockWitness : K4EdgeBlockWitness cert edge.kind
  block_bound :
    (blockFaces.map fun f => O.faceVal (O.faceIdxOf f)).sum +
    (blockBnds.map fun i => O.bndVal (O.bndIdxOf i)).sum +
    (blockConst : ℝ) / (S : ℝ) ≤
      (blockWitness.weight : ℝ) / (S : ℝ)

/-- Maximum physical `Psi` witness weight observed across `traces` at `(blkIdx, a, b)`,
falling back to `matD[a][b] / S` for unused `(blkIdx, a, b)`. -/
def psiValOfTraces {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P}
    (traces : List (K4CycleEdgeTrace D cert E P O)) (blkIdx a b : Nat) : ℝ :=
  let ws := (traces.filterMap fun tr => tr.blockWitness.psiWeightAt blkIdx a b).toFinset
  if h : ws.Nonempty then ((ws.sup' h id : Int) : ℝ) / (S : ℝ)
  else
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ)

/-- Maximum physical factored-`C6` witness weight observed across `traces` at
`fc6Idx`, falling back to `fc.outMax / S` for unused `fc6Idx`. -/
def fc6ValOfTraces {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P}
    (traces : List (K4CycleEdgeTrace D cert E P O)) (fc6Idx : Nat) : ℝ :=
  let ws := (traces.filterMap fun tr => tr.blockWitness.fc6WeightAt fc6Idx).toFinset
  if h : ws.Nonempty then ((ws.sup' h id : Int) : ℝ) / (S : ℝ)
  else
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    (fc.outMax : ℝ) / (S : ℝ)

theorem psiValOfTraces_paths {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P}
    (traces : List (K4CycleEdgeTrace D cert E P O))
    (blkIdx a b : Nat) (_hlt : blkIdx < cert.psiBlocks.size) :
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
    (∃ pw : K4PsiPathWitness blk a b, psiValOfTraces traces blkIdx a b ≤ (pw.weight : ℝ) / (S : ℝ)) ∨
    psiValOfTraces traces blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ) := by
  intro blk _ _ _
  let ws := (traces.filterMap fun tr => tr.blockWitness.psiWeightAt blkIdx a b).toFinset
  by_cases hne : ws.Nonempty
  · left
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup' hne id
    have hwList : w ∈ traces.filterMap (fun tr => tr.blockWitness.psiWeightAt blkIdx a b) :=
      List.mem_toFinset.mp hw
    obtain ⟨tr, _, htr⟩ := List.mem_filterMap.mp hwList
    rcases tr with ⟨⟨_, _, kind, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, bw, _⟩
    cases bw with
    | plain _ _ => simp [K4EdgeBlockWitness.psiWeightAt] at htr
    | fc6 _ _ => simp [K4EdgeBlockWitness.psiWeightAt] at htr
    | @psi bi ai bi' hbi pw =>
      simp only [K4EdgeBlockWitness.psiWeightAt] at htr
      split_ifs at htr with heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      simp only [Option.some.injEq] at htr
      refine ⟨pw, ?_⟩
      dsimp only [psiValOfTraces]
      simp only [show (traces.filterMap fun tr => tr.blockWitness.psiWeightAt bi ai bi').toFinset.Nonempty
        from hne, ↓reduceDIte]
      change ((ws.sup' hne id : Int) : ℝ) / (S : ℝ) ≤ (pw.weight : ℝ) / (S : ℝ)
      rw [hsup, id_eq, htr]
  · right
    dsimp only [psiValOfTraces]
    simp only [show ¬(traces.filterMap fun tr => tr.blockWitness.psiWeightAt blkIdx a b).toFinset.Nonempty
      from hne, ↓reduceDIte]
    exact le_rfl

theorem fc6ValOfTraces_paths {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    {E : K4ExcisedComplex D cert.B0} {P : K4DualPriceData D cert}
    {O : K4CertifiedSlotOracle D cert E P}
    (traces : List (K4CycleEdgeTrace D cert E P O))
    (fc6Idx : Nat) (_hlt : fc6Idx < cert.fc6Certs.size) :
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    (∃ cw : K4FactoredC6PathWitness fc, fc6ValOfTraces traces fc6Idx ≤ (cw.weight : ℝ) / (S : ℝ)) ∨
    fc6ValOfTraces traces fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ) := by
  intro fc
  let ws := (traces.filterMap fun tr => tr.blockWitness.fc6WeightAt fc6Idx).toFinset
  by_cases hne : ws.Nonempty
  · left
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup' hne id
    have hwList : w ∈ traces.filterMap (fun tr => tr.blockWitness.fc6WeightAt fc6Idx) :=
      List.mem_toFinset.mp hw
    obtain ⟨tr, _, htr⟩ := List.mem_filterMap.mp hwList
    rcases tr with ⟨⟨_, _, kind, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, _, bw, _⟩
    cases bw with
    | plain _ _ => simp [K4EdgeBlockWitness.fc6WeightAt] at htr
    | psi _ _ => simp [K4EdgeBlockWitness.fc6WeightAt] at htr
    | @fc6 fi hfi cw =>
      simp only [K4EdgeBlockWitness.fc6WeightAt] at htr
      split_ifs at htr with heq
      subst heq
      simp only [Option.some.injEq] at htr
      refine ⟨cw, ?_⟩
      dsimp only [fc6ValOfTraces]
      simp only [show (traces.filterMap fun tr => tr.blockWitness.fc6WeightAt fi).toFinset.Nonempty
        from hne, ↓reduceDIte]
      change ((ws.sup' hne id : Int) : ℝ) / (S : ℝ) ≤ (cw.weight : ℝ) / (S : ℝ)
      rw [hsup, id_eq, htr]
  · right
    dsimp only [fc6ValOfTraces]
    simp only [show ¬(traces.filterMap fun tr => tr.blockWitness.fc6WeightAt fc6Idx).toFinset.Nonempty
      from hne, ↓reduceDIte]
    exact le_rfl

/-- Pointwise trace lower bound on `evalK4EdgeReal` for every `tr ∈ traces`. -/
theorem K4CycleEdgeTrace.le_evalK4EdgeReal {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} {E : K4ExcisedComplex D cert.B0}
    {P : K4DualPriceData D cert} {O : K4CertifiedSlotOracle D cert E P}
    {traces : List (K4CycleEdgeTrace D cert E P O)}
    {tr : K4CycleEdgeTrace D cert E P O} (htr : tr ∈ traces) :
    ((tr.directFaces ++ tr.blockFaces).map fun f => O.faceVal (O.faceIdxOf f)).sum +
    ((tr.directBnds ++ tr.blockBnds).map fun i => O.bndVal (O.bndIdxOf i)).sum +
    (tr.directPads.map fun i => O.padVal (O.padIdxOf i)).sum +
    ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi +
    ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ) +
    (if tr.edge.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) +
    (if cert.useN3 && tr.edge.pbIn && tr.edge.cXb0 then
      ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0) ≤
    evalK4EdgeReal cert O.faceVal O.bndVal O.padVal
      (psiValOfTraces traces) (fc6ValOfTraces traces) tr.edge := by
  have hFaceDir : (tr.edge.faceIdxs.toList.map O.faceVal).sum =
      (tr.directFaces.map fun f => O.faceVal (O.faceIdxOf f)).sum := by
    rw [← tr.directFaces_idx, List.map_map]; rfl
  have hBndDir : (tr.edge.bndIdxs.toList.map O.bndVal).sum =
      (tr.directBnds.map fun i => O.bndVal (O.bndIdxOf i)).sum := by
    rw [← tr.directBnds_idx, List.map_map]; rfl
  have hPadDir : (tr.edge.padIdxs.toList.map O.padVal).sum =
      (tr.directPads.map fun i => O.padVal (O.padIdxOf i)).sum := by
    rw [← tr.directPads_idx, List.map_map]; rfl
  have hAng : (if tr.edge.piAngleNum == 0 then 0
      else ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) =
      ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi := by
    by_cases hz : tr.edge.piAngleNum = 0
    · simp [hz]
    · have hbf : (tr.edge.piAngleNum == 0) = false := beq_false_of_ne hz
      simp [hbf]
  have hBlk := tr.block_bound
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
    Int.cast_add, add_div]
  unfold evalK4EdgeReal
  rw [hFaceDir, hBndDir, hPadDir, hAng]
  rcases tr with ⟨⟨src, dst, kind, fIdxs, bIdxs, pIdxs, piAng, exC, cXb0, pbIn⟩,
    eMem, dF, dFIdx, dB, dBIdx, dP, dPIdx, bF, bB, bC, bw, bBnd⟩
  dsimp only at hBlk ⊢
  cases bw with
  | plain hNotPsi hNotFc6 =>
    simp only [K4EdgeBlockWitness.weight, Int.cast_zero, zero_div] at hBlk
    cases kind with
    | a2Psi blkIdx a b => exact (hNotPsi blkIdx a b rfl).elim
    | a3Ear2 optFc =>
      cases optFc with
      | none => linarith only [hBlk]
      | some fc6Idx => exact (hNotFc6 fc6Idx rfl).elim
    | a1 | a2Xb0 | a2Xb1 | a3 | a3Ear => linarith only [hBlk]
  | psi hlt pw =>
    rename_i blkIdx a b
    simp only [K4EdgeBlockWitness.weight] at hBlk
    have hPsiLe : (pw.weight : ℝ) / (S : ℝ) ≤ psiValOfTraces traces blkIdx a b := by
      let ws := (traces.filterMap fun t => t.blockWitness.psiWeightAt blkIdx a b).toFinset
      have hmem : pw.weight ∈ ws := by
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨_, htr, by simp [K4EdgeBlockWitness.psiWeightAt]⟩
      have hne : ws.Nonempty := ⟨pw.weight, hmem⟩
      dsimp only [psiValOfTraces]
      simp only [show (traces.filterMap fun t => t.blockWitness.psiWeightAt blkIdx a b).toFinset.Nonempty
        from hne, ↓reduceDIte]
      have hle : pw.weight ≤ ws.sup' hne id := Finset.le_sup' id hmem
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le
    linarith only [hBlk, hPsiLe]
  | fc6 hlt cw =>
    rename_i fc6Idx
    simp only [K4EdgeBlockWitness.weight] at hBlk
    have hFc6Le : (cw.weight : ℝ) / (S : ℝ) ≤ fc6ValOfTraces traces fc6Idx := by
      let ws := (traces.filterMap fun t => t.blockWitness.fc6WeightAt fc6Idx).toFinset
      have hmem : cw.weight ∈ ws := by
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨_, htr, by simp [K4EdgeBlockWitness.fc6WeightAt]⟩
      have hne : ws.Nonempty := ⟨cw.weight, hmem⟩
      dsimp only [fc6ValOfTraces]
      simp only [show (traces.filterMap fun t => t.blockWitness.fc6WeightAt fc6Idx).toFinset.Nonempty
        from hne, ↓reduceDIte]
      have hle : cw.weight ≤ ws.sup' hne id := Finset.le_sup' id hmem
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le
    linarith only [hBlk, hFc6Le]

/-- Complete combinatorial, excision, oracle, deep-core, and cyclic macro-flow
corridor binding directly on raw `D: RadialStrictVoronoiCover 30 radius`
against a checked slice `cert: K4SliceCert`.
Does NOT assume `dual_decomposition`, `K4Realization`, or `telescoping`;
`k4_dual_decomposition_of_binding` proves `dual_decomposition` from scratch
via `multi_excision_telescoping_conservation` and exact 18-multiplier
cancellation. -/
structure K4CorridorBinding (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert) where
  excised : K4ExcisedComplex D cert.B0
  prices : K4DualPriceData D cert
  block_balance : ∀ i : Fin cert.B0,
    (excised.blocks i).ZeroFootprintBalance (buildK4GlobalDualWeights D cert prices)
  oracle : K4CertifiedSlotOracle D cert excised prices
  coreBinding : K4DeepCoreBinding D cert excised prices oracle
  startState : Nat
  traces : List (K4CycleEdgeTrace D cert excised prices oracle)
  cycle_closed :
    (traces.map (·.edge)).foldl (fun cur e => if cur == some e.src then some e.dst else none)
      (some startState) = some startState
  -- Exact bijective coverage of all surviving non-DDD faces, B0 boundary arcs, and leaf pads
  faces_perm :
    (traces.flatMap fun tr => tr.directFaces ++ tr.blockFaces).Perm
      (excised.survivingFaces \ dddFaces D).toList
  bnds_perm :
    (traces.flatMap fun tr => tr.directBnds ++ tr.blockBnds).Perm
      (Finset.univ : Finset (Fin cert.B0)).toList
  pads_perm :
    (traces.flatMap fun tr => tr.directPads).Perm oracle.padBlocks.toList
  -- Exact surviving-shell 2π angle accounting across the closed cycle
  shell_angle_sum :
    (traces.map fun tr => (tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)).sum =
      -2 * (∑ s ∈ excised.survivingShell, (buildK4GlobalDualWeights D cert prices).p s)
  -- Per-deep-site cyclic DSS-run (n2, n3) accounting (automatically discharged by
  -- `deep_dss_run_n2_n3_on_cover` for `b_v ≥ 1` and `K4SliceGuards.d1_mu_zero` for `d = 1`)
  n2Of : Fin D.m → ℕ
  n3Of : Fin D.m → ℕ
  n2_count_eq : (cert.mu2Lo ≠ 0 ∨ cert.mu2Hi ≠ 0) →
    (traces.filter fun tr => tr.edge.cXb0).length = ∑ v ∈ DeepSites D, n2Of v
  n3_count_eq : (cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0) →
    (traces.filter fun tr => cert.useN3 && tr.edge.pbIn && tr.edge.cXb0).length =
      ∑ v ∈ DeepSites D, n3Of v
  n23_slack : ∀ v ∈ DeepSites D,
    0 ≤ (cert.mu2Lo - cert.mu2Hi) * (n2Of v : Int) +
        (cert.mu3Lo - cert.mu3Hi) * (n3Of v : Int) +
        evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
          (deepDssCount D v) (deepBranchCount D v)
  -- Exact integer 18-multiplier constant accounting across the cycle
  nTrig : ℕ
  sCount : ℕ
  c2Count : ℕ
  c2_le_one : cert.maxC2 = true → c2Count ≤ 1
  ear_count_guard :
    if cert.exactS then sCount = cert.sMin else cert.sMin ≤ sCount
  trig_count_guard : 0 < cert.gThrPrice → 1 ≤ nTrig
  c2_price_guard : cert.maxC2 = true → c2Count = 0 → 0 ≤ cert.M2
  const_balance :
    (traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum =
      -((cert.K : Int) * cert.A +
        (cert.B0 : Int) * cert.Bp +
        (2 * (cert.d : Int) - 2 - ((dddFaces D).card : Int)) * cert.Cs +
        coreBinding.mBudget +
        (cert.a : Int) * cert.Leaf +
        (cert.e2 : Int) * cert.Me2 +
        (if cert.maxC2 then (c2Count : Int) * cert.M2 else 0) +
        ∑ v ∈ DeepSites D,
          ((deepDssCount D v : Int) * cert.X.getD (prices.tauOf v) 0 +
           2 * (deepBranchCount D v : Int) * cert.Y.getD (prices.tauOf v) 0)) +
      (sCount : Int) * cert.lamEar +
      (nTrig : Int) * cert.lamG

/-- Automatic discharger of `n23_slack` at `d = 1` from `checkK4Slice cert = true`. -/
theorem deepN23_slack_of_d1 {D : RadialStrictVoronoiCover 30 radius} {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true) (hd1 : cert.d = 1) (n2Of n3Of : Fin D.m → ℕ) :
    ∀ v ∈ DeepSites D,
      0 ≤ (cert.mu2Lo - cert.mu2Hi) * (n2Of v : Int) +
          (cert.mu3Lo - cert.mu3Hi) * (n3Of v : Int) +
          evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
            (deepDssCount D v) (deepBranchCount D v) := by
  obtain ⟨h1, h2, h3, h4⟩ := (checkK4Slice_full_guards hchk).d1_mu_zero hd1
  intro v _
  simp [h1, h2, h3, h4, evalN23Term]

/-- Automatic discharger of `n23_slack` at any deep site `v` with `1 ≤ deepBranchCount D v`
unconditionally from `deep_dss_run_n2_n3_on_cover` and `checkK4Slice cert = true`. -/
theorem exists_deepN23_slack_of_branch_pos {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hb : 1 ≤ deepBranchCount D v) :
    ∃ n2 n3 : ℕ,
      deepDssCount D v - deepBranchCount D v ≤ n2 ∧ n2 ≤ deepDssCount D v - 1 ∧
      deepDssCount D v - 2 * deepBranchCount D v ≤ n3 ∧ n3 ≤ deepDssCount D v - 2 ∧
      0 ≤ (cert.mu2Lo - cert.mu2Hi) * (n2 : Int) +
          (cert.mu3Lo - cert.mu3Hi) * (n3 : Int) +
          evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
            (deepDssCount D v) (deepBranchCount D v) := by
  have hG := checkK4Slice_full_guards hchk
  obtain ⟨n2, n3, h1, h2, h3, h4, hslack⟩ := (deep_dss_run_n2_n3_on_cover D hv).2.2.2 hb
  exact ⟨n2, n3, h1, h2, h3, h4, hslack cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
    hG.mu2Lo_nonneg hG.mu2Hi_nonneg hG.mu3Lo_nonneg hG.mu3Hi_nonneg⟩

/-- Helper: guarded `no00` zero-fan immunity (`zeroFanCount D ≤ 1`) directly on
raw `D` whenever `CoveragePartition.checkNo00Immune` passes for `(shellCount D,
D.B - |oooBoundaryEdges D|, maxFanDegree D)`. -/
theorem k4_no00_immunity_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hImm : checkNo00Immune (shellCount D) (D.B - (oooBoundaryEdges D).card)
      (maxFanDegree D) = true) :
    zeroFanCount D ≤ 1 :=
  zeroFanCount_le_one_of_budget D (fun _ hs => DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.fanDegree_le_maxFanDegree D hs) hImm

private theorem list_sum_if_const {α : Type*} (l : List α) (p : α → Bool) (c : ℝ) :
    (l.map fun x => if p x then c else 0).sum = ((l.filter p).length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x with
    | false => simp [hp, ih]
    | true =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, ↓reduceIte,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [ih]

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle x List.mem_cons_self
    have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    linarith only [h1, h2]

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]

private theorem list_flatMap_map_sum {α β : Type*} (l : List α) (s : α → List β) (g : β → ℝ) :
    (l.map fun x => ((s x).map g).sum).sum = ((l.flatMap s).map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    linarith only [ih]

private theorem finset_toList_map_sum_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- **Master Forward `dual_decomposition` Proof on Raw `D`**:
proves `K4PhysicalRealization.dual_decomposition` from scratch by combining:
1. `multi_excision_telescoping_conservation` (excising `e1` ears, `e2` quad caps,
   `a` attached leaves / `cut_mult = 4` ear-leaves + exact Eq. (17) cancellation),
2. `K4CertifiedSlotOracle` pointwise physical-slot dominance (`Oracles.PhysicalBridge`),
3. `K4DeepCoreBinding.budget_add_residual_eq` (exact cancellation of `Fd`, `Dd`, `Z`, `dCoreByF`),
4. `K4CycleEdgeTrace.le_evalK4EdgeReal` (including `Psi` and factored `C6` path witnesses),
5. exact cancellation of all `18` dual multipliers + nonnegative ear, fan-threshold,
   double-pocket, and `(n_2, n_3)` slacks. -/
theorem k4_dual_decomposition_of_binding (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true) (hMatch : MatchesK4Family D cert)
    (B : K4CorridorBinding D cert) :
    (∑ f : D.Face, dualFaceWeight (buildK4GlobalDualWeights D cert B.prices) f) +
      (∑ k : Fin D.B, dualBoundaryWeight (buildK4GlobalDualWeights D cert B.prices) k) -
      2 * Real.pi * (buildK4GlobalDualWeights D cert B.prices).L -
      2 * Real.pi * (∑ v ∈ D.interiorSites, (buildK4GlobalDualWeights D cert B.prices).p v) ≤
    evalK4BudgetReal cert (dddFaces D).card +
      B.coreBinding.toCoreWitness.residual +
      ((B.traces.map (·.edge)).map
        (evalK4EdgeReal cert B.oracle.faceVal B.oracle.bndVal B.oracle.padVal
          (psiValOfTraces B.traces) (fc6ValOfTraces B.traces))).sum := by
  let W := buildK4GlobalDualWeights D cert B.prices
  change (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤ _
  have hG := checkK4Slice_full_guards hchk
  -- 1. Multi-excision + Eq. (17) exact conservation on raw D
  have hCons := (multi_excision_telescoping_conservation D hU B.excised W B.prices.cp
    (buildK4GlobalDualWeights_wL D cert B.prices)
    (buildK4GlobalDualWeights_wR D cert B.prices) B.block_balance).1
  -- 2. Pointwise oracle dominance on surviving faces, B0 boundary arcs, and virtual leaf pads
  have hFaceDom : (∑ f ∈ B.excised.survivingFaces, dualFaceWeight W f) ≤
      ∑ f ∈ B.excised.survivingFaces, B.oracle.faceVal (B.oracle.faceIdxOf f) :=
    Finset.sum_le_sum fun f hf => B.oracle.dualFaceWeight_le_faceVal hf
  have hBndDom :
      (∑ i : Fin cert.B0, dualStepBoundaryWeight W (B.excised.blocks i).startIdx
        (B.excised.blocks i).stepLen
        (eq17LeftWeight B.excised.cutBit B.prices.cp i)
        (eq17RightWeight B.excised.cutBit B.prices.cp i)) ≤
      ∑ i : Fin cert.B0, B.oracle.bndVal (B.oracle.bndIdxOf i) :=
    Finset.sum_le_sum fun i _ => B.oracle.dualStepBoundaryWeight_le_bndVal i
  have hPadDom : (∑ i : Fin cert.B0, (B.excised.blocks i).padWeight) ≤
      ∑ i ∈ B.oracle.padBlocks, B.oracle.padVal (B.oracle.padIdxOf i) := by
    have hsub : (∑ i : Fin cert.B0, (B.excised.blocks i).padWeight) =
        ∑ i ∈ B.oracle.padBlocks, (B.excised.blocks i).padWeight := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      exact B.oracle.pad_zero_outside i hi
    rw [hsub]
    exact Finset.sum_le_sum fun i hi => B.oracle.padWeight_le_padVal hi
  -- 3. Sum `K4CycleEdgeTrace.le_evalK4EdgeReal` across all `tr ∈ B.traces`
  have hCycleLe :
      (B.traces.map fun tr =>
        ((tr.directFaces ++ tr.blockFaces).map fun f => B.oracle.faceVal (B.oracle.faceIdxOf f)).sum +
        ((tr.directBnds ++ tr.blockBnds).map fun i => B.oracle.bndVal (B.oracle.bndIdxOf i)).sum +
        (tr.directPads.map fun i => B.oracle.padVal (B.oracle.padIdxOf i)).sum +
        ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi +
        ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ) +
        (if tr.edge.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) +
        (if cert.useN3 && tr.edge.pbIn && tr.edge.cXb0 then
          ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0)).sum ≤
      ((B.traces.map (·.edge)).map
        (evalK4EdgeReal cert B.oracle.faceVal B.oracle.bndVal B.oracle.padVal
          (psiValOfTraces B.traces) (fc6ValOfTraces B.traces))).sum := by
    rw [List.map_map]
    exact list_map_sum_le B.traces _ _ fun tr htr => tr.le_evalK4EdgeReal htr
  -- Split the LHS trace sum into its 7 additive channels
  have hFaceCycle :
      (B.traces.map fun tr =>
        ((tr.directFaces ++ tr.blockFaces).map fun f => B.oracle.faceVal (B.oracle.faceIdxOf f)).sum).sum =
      ∑ f ∈ B.excised.survivingFaces \ dddFaces D, B.oracle.faceVal (B.oracle.faceIdxOf f) := by
    rw [list_flatMap_map_sum B.traces (fun tr => tr.directFaces ++ tr.blockFaces),
      (B.faces_perm.map _).sum_eq, finset_toList_map_sum_real]
  have hBndCycle :
      (B.traces.map fun tr =>
        ((tr.directBnds ++ tr.blockBnds).map fun i => B.oracle.bndVal (B.oracle.bndIdxOf i)).sum).sum =
      ∑ i : Fin cert.B0, B.oracle.bndVal (B.oracle.bndIdxOf i) := by
    rw [list_flatMap_map_sum B.traces (fun tr => tr.directBnds ++ tr.blockBnds),
      (B.bnds_perm.map _).sum_eq, finset_toList_map_sum_real]
  have hPadCycle :
      (B.traces.map fun tr =>
        (tr.directPads.map fun i => B.oracle.padVal (B.oracle.padIdxOf i)).sum).sum =
      ∑ i ∈ B.oracle.padBlocks, B.oracle.padVal (B.oracle.padIdxOf i) := by
    rw [list_flatMap_map_sum B.traces (fun tr => tr.directPads),
      (B.pads_perm.map _).sum_eq, finset_toList_map_sum_real]
  have hAngCycle :
      (B.traces.map fun tr => ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi).sum =
      -(2 * Real.pi * (∑ s ∈ B.excised.survivingShell, W.p s)) := by
    have hmul : ∀ (l : List (K4CycleEdgeTrace D cert B.excised B.prices B.oracle)) (f : _ → ℝ),
        (l.map fun x => f x * Real.pi).sum = (l.map f).sum * Real.pi := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith only [ih]
    rw [hmul, B.shell_angle_sum]
    ring
  have hConstCycle :
      (B.traces.map fun tr => ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ)).sum =
      (((B.traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) := by
    have hdiv : ∀ (l : List (K4CycleEdgeTrace D cert B.excised B.prices B.oracle)) (f : _ → Int),
        (l.map fun x => (f x : ℝ) / (S : ℝ)).sum = (((l.map f).sum : Int) : ℝ) / (S : ℝ) := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith only [ih]
    exact hdiv B.traces (fun tr => tr.edge.extraConst + tr.blockConst)
  have hN2Cycle :
      (B.traces.map fun tr =>
        if tr.edge.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0).sum =
      ((∑ v ∈ DeepSites D, (cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) : Int) : ℝ) / (S : ℝ) := by
    rw [list_sum_if_const]
    by_cases hmu : cert.mu2Lo ≠ 0 ∨ cert.mu2Hi ≠ 0
    · rw [B.n2_count_eq hmu, Nat.cast_sum, Finset.sum_mul]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by ring
    · push Not at hmu
      simp [hmu.1, hmu.2]
  have hN3Cycle :
      (B.traces.map fun tr =>
        if cert.useN3 && tr.edge.pbIn && tr.edge.cXb0 then
          ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0).sum =
      ((∑ v ∈ DeepSites D, (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) : Int) : ℝ) / (S : ℝ) := by
    rw [list_sum_if_const]
    by_cases hmu : cert.mu3Lo ≠ 0 ∨ cert.mu3Hi ≠ 0
    · rw [B.n3_count_eq hmu, Nat.cast_sum, Finset.sum_mul]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by ring
    · push Not at hmu
      simp [hmu.1, hmu.2]
  -- Combine `DDD` faces + surviving non-`DDD` faces = all surviving faces
  have hFaceUnion :
      (∑ f ∈ dddFaces D, B.oracle.faceVal (B.oracle.faceIdxOf f)) +
      (∑ f ∈ B.excised.survivingFaces \ dddFaces D, B.oracle.faceVal (B.oracle.faceIdxOf f)) =
      ∑ f ∈ B.excised.survivingFaces, B.oracle.faceVal (B.oracle.faceIdxOf f) := by
    rw [add_comm, ← Finset.sum_union disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset B.coreBinding.dddSurv]
  -- 4. Nonnegativity of all four residual dual slacks
  have hSlackEar : 0 ≤ (((B.sCount : Int) - (cert.sMin : Int)) * cert.lamEar : Int) := by
    have h := B.ear_count_guard
    cases hex : cert.exactS with
    | true =>
      simp only [hex, ↓reduceIte] at h
      rw [h]; simp
    | false =>
      simp only [hex, Bool.false_eq_true, ↓reduceIte] at h
      have hlam : 0 ≤ cert.lamEar := hG.exactS_false hex
      have hdiff : (0 : Int) ≤ (B.sCount : Int) - (cert.sMin : Int) := by omega
      exact mul_nonneg hdiff hlam
  have hSlackG : 0 ≤ (((B.nTrig : Int) - 1) * cert.lamG : Int) := by
    by_cases hg : cert.gThrPrice = 0
    · have hlam0 : cert.lamG = 0 := hG.gThr_zero hg
      simp [hlam0]
    · have hgPos : 0 < cert.gThrPrice := Nat.pos_of_ne_zero hg
      have hlam : 0 ≤ cert.lamG := hG.gThr_pos hgPos
      have h1 : 1 ≤ B.nTrig := B.trig_count_guard hgPos
      have hdiff : (0 : Int) ≤ (B.nTrig : Int) - 1 := by omega
      exact mul_nonneg hdiff hlam
  have hSlackC2 : 0 ≤ (if cert.maxC2 then (1 - (B.c2Count : Int)) * cert.M2 else 0 : Int) := by
    cases hmc : cert.maxC2 with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hle1 : B.c2Count ≤ 1 := B.c2_le_one hmc
      by_cases hc0 : B.c2Count = 0
      · rw [hc0]; simp [B.c2_price_guard hmc hc0]
      · have hc1 : B.c2Count = 1 := by omega
        rw [hc1]; simp
  have hSlackN23 :
      0 ≤ (∑ v ∈ DeepSites D,
        ((cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) +
         (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) +
         evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (deepDssCount D v) (deepBranchCount D v)) : Int) :=
    Finset.sum_nonneg fun v hv => B.n23_slack v hv
  -- 5. Put `DC.budget_add_residual_eq` + trace sum together and cancel all 18 multipliers.
  have hBud := B.coreBinding.budget_add_residual_eq hchk hMatch
  have hTraceSplit :
      (B.traces.map fun tr =>
        ((tr.directFaces ++ tr.blockFaces).map fun f => B.oracle.faceVal (B.oracle.faceIdxOf f)).sum +
        ((tr.directBnds ++ tr.blockBnds).map fun i => B.oracle.bndVal (B.oracle.bndIdxOf i)).sum +
        (tr.directPads.map fun i => B.oracle.padVal (B.oracle.padIdxOf i)).sum +
        ((tr.edge.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi +
        ((tr.edge.extraConst + tr.blockConst : Int) : ℝ) / (S : ℝ) +
        (if tr.edge.cXb0 then ((cert.mu2Lo - cert.mu2Hi : Int) : ℝ) / (S : ℝ) else 0) +
        (if cert.useN3 && tr.edge.pbIn && tr.edge.cXb0 then
          ((cert.mu3Lo - cert.mu3Hi : Int) : ℝ) / (S : ℝ) else 0)).sum =
      (∑ f ∈ B.excised.survivingFaces \ dddFaces D, B.oracle.faceVal (B.oracle.faceIdxOf f)) +
      (∑ i : Fin cert.B0, B.oracle.bndVal (B.oracle.bndIdxOf i)) +
      (∑ i ∈ B.oracle.padBlocks, B.oracle.padVal (B.oracle.padIdxOf i)) -
      2 * Real.pi * (∑ s ∈ B.excised.survivingShell, W.p s) +
      (((B.traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) +
      ((∑ v ∈ DeepSites D, (cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) : Int) : ℝ) / (S : ℝ) +
      ((∑ v ∈ DeepSites D, (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) : Int) : ℝ) / (S : ℝ) := by
    rw [list_map_add_sum B.traces, list_map_add_sum B.traces, list_map_add_sum B.traces,
      list_map_add_sum B.traces, list_map_add_sum B.traces, list_map_add_sum B.traces,
      hFaceCycle, hBndCycle, hPadCycle, hAngCycle, hConstCycle, hN2Cycle, hN3Cycle]
    ring
  -- Exact cancellation of the 18 multipliers into the 4 nonnegative integer slacks over S
  have hCancel :
      (∑ v ∈ DeepSites D,
        ((deepDssCount D v : ℝ) * ((cert.X.getD (B.prices.tauOf v) 0 : ℝ) / (S : ℝ)) +
         2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (B.prices.tauOf v) 0 : ℝ) / (S : ℝ)) +
         (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
           (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ))) +
      (cert.K : ℝ) * ((cert.A : ℝ) / (S : ℝ)) +
      (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) +
      (2 * (cert.d : ℝ) - 2 - ((dddFaces D).card : ℝ)) * ((cert.Cs : ℝ) / (S : ℝ)) +
      (B.coreBinding.mBudget : ℝ) / (S : ℝ) +
      (cert.a : ℝ) * ((cert.Leaf : ℝ) / (S : ℝ)) +
      (cert.e2 : ℝ) * ((cert.Me2 : ℝ) / (S : ℝ)) +
      (if cert.maxC2 then (cert.M2 : ℝ) / (S : ℝ) else 0) -
      (cert.sMin : ℝ) * ((cert.lamEar : ℝ) / (S : ℝ)) -
      (cert.lamG : ℝ) / (S : ℝ) +
      (((B.traces.map fun tr => tr.edge.extraConst + tr.blockConst).sum : Int) : ℝ) / (S : ℝ) +
      ((∑ v ∈ DeepSites D, (cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) : Int) : ℝ) / (S : ℝ) +
      ((∑ v ∈ DeepSites D, (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) : Int) : ℝ) / (S : ℝ) =
      ((((((B.sCount : Int) - (cert.sMin : Int)) * cert.lamEar +
          ((B.nTrig : Int) - 1) * cert.lamG +
          (if cert.maxC2 then (1 - (B.c2Count : Int)) * cert.M2 else 0) +
          ∑ v ∈ DeepSites D,
            ((cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) +
             (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) +
             evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (deepDssCount D v) (deepBranchCount D v))) : Int) : ℝ) / (S : ℝ)) := by
    rw [B.const_balance]
    have hDeepSplit :
        (∑ v ∈ DeepSites D,
          ((deepDssCount D v : ℝ) * ((cert.X.getD (B.prices.tauOf v) 0 : ℝ) / (S : ℝ)) +
           2 * (deepBranchCount D v : ℝ) * ((cert.Y.getD (B.prices.tauOf v) 0 : ℝ) / (S : ℝ)) +
           (evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v) : ℝ) / (S : ℝ))) =
        (((∑ v ∈ DeepSites D,
            ((deepDssCount D v : Int) * cert.X.getD (B.prices.tauOf v) 0 +
             2 * (deepBranchCount D v : Int) * cert.Y.getD (B.prices.tauOf v) 0) : Int) : ℝ) / (S : ℝ)) +
        (((∑ v ∈ DeepSites D,
            evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
              (deepDssCount D v) (deepBranchCount D v) : Int) : ℝ) / (S : ℝ)) := by
      push_cast
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hDeepSplit]
    have hN23Split :
        (∑ v ∈ DeepSites D,
          ((cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) +
           (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) +
           evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v))) =
        (∑ v ∈ DeepSites D, (cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int)) +
        (∑ v ∈ DeepSites D, (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int)) +
        (∑ v ∈ DeepSites D,
          evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
            (deepDssCount D v) (deepBranchCount D v)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hN23Split]
    cases cert.maxC2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_sub, Int.cast_neg,
        Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero,
        add_div, neg_div, mul_div_assoc, zero_div] <;>
      ring
  have hSlackInt :
      (0 : Int) ≤ (((B.sCount : Int) - (cert.sMin : Int)) * cert.lamEar +
        ((B.nTrig : Int) - 1) * cert.lamG +
        (if cert.maxC2 then (1 - (B.c2Count : Int)) * cert.M2 else 0) +
        ∑ v ∈ DeepSites D,
          ((cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) +
           (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) +
           evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
             (deepDssCount D v) (deepBranchCount D v))) :=
    add_nonneg (add_nonneg (add_nonneg hSlackEar hSlackG) hSlackC2) hSlackN23
  have hSlackNonneg :
      0 ≤ ((((((B.sCount : Int) - (cert.sMin : Int)) * cert.lamEar +
          ((B.nTrig : Int) - 1) * cert.lamG +
          (if cert.maxC2 then (1 - (B.c2Count : Int)) * cert.M2 else 0) +
          ∑ v ∈ DeepSites D,
            ((cert.mu2Lo - cert.mu2Hi) * (B.n2Of v : Int) +
             (cert.mu3Lo - cert.mu3Hi) * (B.n3Of v : Int) +
             evalN23Term cert.mu2Lo cert.mu2Hi cert.mu3Lo cert.mu3Hi
               (deepDssCount D v) (deepBranchCount D v))) : Int) : ℝ) / (S : ℝ)) :=
    div_nonneg (by exact_mod_cast hSlackInt) S_pos_real.le
  rw [← hCons]
  linarith only [hFaceDom, hBndDom, hPadDom, hCycleLe, hBud, hTraceSplit, hFaceUnion, hCancel, hSlackNonneg]

/-! ## Section 6: Exported Forward Realization & Unconditional Exclusion Theorems -/

/-- **Forward `K4PhysicalRealization` Constructor (Given `MatchesK4Family`)**:
constructs a complete `FlowAndDPRealization.K4PhysicalRealization D cert`
directly from raw `D`, `checkK4Slice cert = true`, `MatchesK4Family D cert`,
and `B: K4CorridorBinding D cert`, discharging `W`, `hpsi`, `oracle`,
`psi_le`, `fc6_le`, `core`, `cycle_mem`, `cycle_closed`, and
`dual_decomposition` automatically. -/
def k4PhysicalRealization_of_match (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (B : K4CorridorBinding D cert) :
    K4PhysicalRealization D cert :=
  let cycleEdges : List K4TransEdge := B.traces.map (·.edge)
  K4PhysicalRealization.ofCertifiedPaths hT.1 hchk hMatch
    (buildK4GlobalDualWeights D cert B.prices)
    (buildK4GlobalDualWeights_hpsi D cert B.prices)
    B.oracle.toPhysicalOracleCert
    (psiValOfTraces B.traces)
    (fc6ValOfTraces B.traces)
    (fun blkIdx a b hlt => psiValOfTraces_paths B.traces blkIdx a b hlt)
    (fun fc6Idx hlt => fc6ValOfTraces_paths B.traces fc6Idx hlt)
    B.coreBinding.coreTuple
    B.coreBinding.toCoreWitness
    B.startState
    cycleEdges
    (fun e he => by
      obtain ⟨tr, _, rfl⟩ := List.mem_map.mp he
      exact tr.edge_mem)
    B.cycle_closed
    (by
      dsimp only [K4CertifiedSlotOracle.toPhysicalOracleCert, cycleEdges]
      exact k4_dual_decomposition_of_binding D hT.1 hchk hMatch B)

theorem k4PhysicalRealization_of_match_coreTuple (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (hMatch : MatchesK4Family D cert)
    (B : K4CorridorBinding D cert) :
    (k4PhysicalRealization_of_match D hT hchk hMatch B).coreTuple = B.coreBinding.coreTuple := rfl

/-- **Master Forward Realization Theorem (`k4PhysicalRealization_of_cover`)**:
given ANY prepared strict 30-disk cover `D: RadialStrictVoronoiCover 30 radius`
(`ResidualTarget D`), ANY checked flow-duality slice `cert` (`checkK4Slice cert = true`),
a matching `DomainBox` (`checkK4SliceMatchesBox cert box = true`,
`extractDomainPoint D ∈ box`), and `B: K4CorridorBinding D cert`, directly
constructs `K4PhysicalRealization D cert` (including `MatchesK4Family D cert`
and active boundary count `B0 = B - a - e1 - 2 * e2`) across ALL slice kinds. -/
def k4PhysicalRealization_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (B : K4CorridorBinding D cert) :
    K4PhysicalRealization D cert :=
  k4PhysicalRealization_of_match D hT hchk
    (matchesK4Family_of_domainBox D hT hchk hBox hMem).1 B

theorem k4PhysicalRealization_of_cover_coreTuple (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (B : K4CorridorBinding D cert) :
    (k4PhysicalRealization_of_cover D hT hchk hBox hMem B).coreTuple =
      B.coreBinding.coreTuple := rfl

/-- **Unconditional Single-Box Forward Exclusion Theorem**:
refutes any raw strict competitor `D` falling in a checked slice box whose
core tuple lies outside `cert.exclCoreTuples`. -/
theorem k4_cover_excluded_of_box (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (B : K4CorridorBinding D cert)
    (hNotExcl : ∀ ct, B.coreBinding.coreTuple = some ct → ct ∉ cert.exclCoreTuples) : False :=
  k4_physical_slice_excluded D hT hchk
    (k4PhysicalRealization_of_cover D hT hchk hBox hMem B) hNotExcl

/-- **Unconditional Complement-Set Forward Exclusion Theorem**:
combines a checked complement-peeled slice on `D` with separate refutations
for every excluded core tuple `ct ∈ cert.exclCoreTuples`. -/
theorem k4_cover_excluded_of_complement (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    {box : DomainBox} (hBox : checkK4SliceMatchesBox cert box = true)
    (hMem : extractDomainPoint D ∈ box)
    (B : K4CorridorBinding D cert)
    {ct : IntCoreTuple} (hCore : B.coreBinding.coreTuple = some ct)
    (hExcl : ct ∈ cert.exclCoreTuples → False) : False :=
  k4_physical_complement_excluded D hT hchk
    (k4PhysicalRealization_of_cover D hT hchk hBox hMem B) hCore hExcl

/-- **Master Forward Complement-Union Exclusion Theorem (`k4_cover_excluded_of_slices`)**:
directly invokes `FlowAndDPRealization.k4_physical_union_excluded` on raw `D`
using `k4PhysicalRealization_of_cover` for every peeled core tuple in `peeled`
and external refutation on `excl`, proving `False`. -/
theorem k4_cover_excluded_of_slices (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {parent peeled excl : List IntCoreTuple}
    (hUnion : checkCoreUnion parent peeled excl = true)
    {ct : IntCoreTuple} (hInParent : ct ∈ parent)
    (hPeeledSlices : ct ∈ peeled →
      ∃ cert : K4SliceCert, ∃ box : DomainBox,
        checkK4Slice cert = true ∧
        checkK4SliceMatchesBox cert box = true ∧
        extractDomainPoint D ∈ box ∧
        ct ∉ cert.exclCoreTuples ∧
        ∃ B : K4CorridorBinding D cert, B.coreBinding.coreTuple = some ct)
    (hExcl : ct ∈ excl → False) : False := by
  refine k4_physical_union_excluded D hT hUnion hInParent ?_ hExcl
  intro hInPeeled
  obtain ⟨cert, box, hchk, hBox, hMem, hNotEx, B, hCore⟩ := hPeeledSlices hInPeeled
  exact ⟨cert, hchk, hNotEx, k4PhysicalRealization_of_cover D hT hchk hBox hMem B, hCore⟩

/-- **Forward Multi-Box Union Exclusion Theorem**:
given `checkBoxUnionCovers parentBox (slices.map Prod.fst) = true` and
`extractDomainPoint D ∈ parentBox`, routes raw `D` via
`CoveragePartition.checkBoxUnionCovers_sound` into its covering slice
`(box, cert) ∈ slices` and invokes `FlowAndDPRealization.k4_physical_family_excluded`
to conclude `False`. -/
theorem k4_cover_excluded_of_box_union (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {parentBox : DomainBox}
    {slices : List (DomainBox × K4SliceCert)}
    (hCover : checkBoxUnionCovers parentBox (slices.map Prod.fst) = true)
    (hAllSlices : (slices.map Prod.snd).all checkK4Slice = true)
    (hAllMatch : slices.all (fun p => checkK4SliceMatchesBox p.2 p.1) = true)
    (hInParent : extractDomainPoint D ∈ parentBox)
    (hRealize : ∀ p ∈ slices, extractDomainPoint D ∈ p.1 →
      ∃ B : K4CorridorBinding D p.2,
        ∀ ct, B.coreBinding.coreTuple = some ct → ct ∉ p.2.exclCoreTuples) : False := by
  obtain ⟨b, hbMem, hInB⟩ := checkBoxUnionCovers_sound hCover (extractDomainPoint D) hInParent
  obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hbMem
  have hchk : checkK4Slice p.2 = true :=
    List.all_eq_true.mp hAllSlices p.2 (List.mem_map.mpr ⟨p, hpMem, rfl⟩)
  have hBox : checkK4SliceMatchesBox p.2 p.1 = true :=
    List.all_eq_true.mp hAllMatch p hpMem
  obtain ⟨B, hNotExcl⟩ := hRealize p hpMem hInB
  exact k4_physical_family_excluded D hT hAllSlices
    ⟨p.2, List.mem_map.mpr ⟨p, hpMem, rfl⟩,
      k4PhysicalRealization_of_cover D hT hchk hBox hInB B, hNotExcl⟩

/-! ## Section 7: Pure-Kernel Self-Checks (`decide +kernel`) -/

/-- Sample `DomainBox` matching `FlowDuality.sampleK4Cert` (`B = 17, K = 11, d = 2,
e1 = e2 = a = c1 = c2 = f = 0`). -/
def sampleK4Box : DomainBox where
  m := IntInterval.point 30
  B := IntInterval.point 17
  K := IntInterval.point 11
  d := IntInterval.point 2
  e1 := IntInterval.point 0
  e2 := IntInterval.point 0
  a := IntInterval.point 0
  c1 := IntInterval.point 0
  c2 := IntInterval.point 0
  gCore := ⟨0, 4⟩
  gTip := ⟨0, 4⟩
  f := IntInterval.point 0
  regime := RegimeSet.all

theorem sampleK4Box_matches :
    checkK4SliceMatchesBox DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4Cert sampleK4Box = true := by
  decide +kernel

/-- Sample excised `DomainBox` matching `FlowDuality.sampleK4ExcisedCert`
(`B = 17, K_total = 11 = 10 + 1, d = 2, e1 = 1, e2 = 1, a = 1`, active `B0 = 13`). -/
def sampleK4ExcisedBox : DomainBox where
  m := IntInterval.point 30
  B := IntInterval.point 17
  K := IntInterval.point 11
  d := IntInterval.point 2
  e1 := IntInterval.point 1
  e2 := IntInterval.point 1
  a := IntInterval.point 1
  c1 := IntInterval.point 0
  c2 := IntInterval.point 0
  gCore := ⟨0, 4⟩
  gTip := ⟨0, 4⟩
  f := IntInterval.point 0
  regime := RegimeSet.all

theorem sampleK4ExcisedBox_matches :
    checkK4SliceMatchesBox DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4ExcisedCert sampleK4ExcisedBox = true := by
  decide +kernel

end
end DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization
