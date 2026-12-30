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
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
public import DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
public import DiskCovering.N30.Lower.Residual.OneDeep.Realization
public import DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
public import DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
import Mathlib.Tactic

@[expose] public section

/-!
General pure-shell pocket decomposition (`c0 / c1 / c2L / c2R`), exhaustive
40-row parameter classification, and evaluator-agnostic K2 oracle closure for
clean single-deep (`d = 1`) strict 30-disk covers
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`, `RegimeD1Clean D`):

1. **Boundary-Chord Helpers, Pure-Shell Component Dichotomy & `ZMod 2` Separation**:
   - Proves `oooBoundaryEdges D = ∅` unconditionally from `NoBoundaryChords D`
     (and `NoBoundaryChords D` at `B = 16` from `singleEarCount D = 0`).
   - Proves exact equivalence between maximum pure-shell degree `≤ 1` and
     `singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`.
   - Establishes `ZMod 2` cycle-filling planar separation directly on `D`
     (`interior_cycle_filling_no_untouched_shell`, `exists_filling_of_simple_cycle`).

2. **Inner-Ring Pocket Attachment & Uniqueness**:
   - Proves that no simple path through `pureShellSites D` connects two
     non-consecutive vertices of `R.ring: Fin R.k → Fin D.m`, and that any
     pure-shell path across step `j` contains `R.outerRingApex j ∈ pureShellSites D`.
   - Under `CoreBlockCover D` and max pure-shell degree `≤ 1`, attaches every
     single pocket (`c1`) and every double pocket (`c2L` / `c2R`) to a unique
     inner-ring step `j: Fin R.k` with exact second `SSS` face orientation.

3. **Unconditional `d1PocketDecomposition_of_cover`**:
   - Combines `CentralPatchBoundary.Data` (`extractCentralPatchData`) and
     `Frontend.SkeletonForward.clean_outer_fan_structure` with Euler counting
     (`centralFaces_card_eq`) to prove exact `SSS`/`SSO` face partitions,
     automatic `1 ≤ fanDegree` at every `c1` tip and `c2` outer vertex,
     contiguous boundary-fan arcs, and `c1StepCount = singlePocketCount D`,
     `c2StepCount = doublePocketCount D`.

4. **Exhaustive 40-Row Schema-`3011` Classification (`d1_40_rows_exhaustive`)**:
   - Enumerates all `40` clean `d = 1` schema-`3011` row parameter classes
     (`d1Clean40RowClasses`), proves completeness across all `(hasZeroFan, gTMode,
     c2Mode, r0Mode, c2Side)` case splits on `B ∈ {17, 18}`, `k ≤ 8`, `c2 ≤ 1`
     (including automatic `2 ≤ ringZeroFanCount` on `c2Mode = .m00`), and
     packages the full `RegimeD1Clean D` regime split (`d1_clean_regime_exhaustive`).

5. **Evaluator-Agnostic K2 Oracle Bridge & Master Exclusion**:
   - Connects `Oracles.OracleAdapter.CertifiedK2BoxOracle` directly to
     `OneDeepRealization.OracleCertified` and connects evaluator-agnostic
     `Oracles.OracleAdapter.CertifiedK2Oracle` (compatible with fast sound evaluators
     via `CertifiedK2Oracle.ofFastEvaluators`) to `K2OracleCertified`,
     `d1PhysicalRing_of_k2Oracle`, and `d1_clean_cover_excluded_of_cover`.
-/

namespace DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   site_decomposition face_count_euler)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius lemma_B1_radial_band)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (BoundarySpec)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle (FaceSpec)
open DiskCovering.N30.Lower.Residual.OneDeep.RingVerifier
  (RadialSlab GTMode C2Mode R0Mode C2Side D1Transition D1RingLeafCert
   evalScaledFracs evalScaledPiFracs evalEqmFactor
   checkD1RingLeaf checkD1SlabPartition r0ModeCoeff)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces
   siteDegree BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy
   boundaryShift boundaryShift_zero boundaryPrev boundaryNext_prev boundaryPrev_next
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell oooBoundaryEdges shellBoundaryEdges fanDegree
   zeroFanCount fanDegree_sum_add_ooo_eq_B
   isRawOOOEars isQuadCap singleEarCount quadCapCount
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount
   deepFaces nonDeepFaces RegimeD1Clean)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep ownerPrev
   physicalTriangleWeight physicalBoundaryWeight boundaryEdgeWeight
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   global_telescoping_zero_of_balanced)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (cyclic_potential_telescoping D1PhysicalRing d1_physical_ring_excluded)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization (interiorNeighborCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (CoreBlockCover extractCentralPatchData centralPatch_size_eq_shellCount
   centralFaces centralFaces_card_eq outsideFace_injective
   clean_face_partition supIdx owner_supIdx outsideFace_directedEdges
   clean_outer_fan_structure b16_ooo_classified
   ownerStep_eq_boundaryShift ownerStep_val ownerStep_add)
open DiskCovering.N30.Lower.Residual.OneDeep.Realization
  (q30Num q30Den q30_div_eq_Q0 q4Rat q4Rat_cast s0Rat s0Rat_cast
   cutToRat roleLoCut roleHiCut binOfRadius binOfRadius_bounds
   unique_deep_scaledNormRadius_lt_five_sub_Q0 scaled_Z_to_R_halfEdge_gt_q4
   scaled_c0_diamond_bounds
   deepShellSites_eq_neighbors_v0 deepShellSites_union_pureShellSites
   ringPrev finRotate_ringPrev ringPrev_finRotate
   finRotate_ne_self_of_two_le finRotate_two_ne_self_of_three_le
   finRotate_three_ne_self_of_four_le
   D1InnerRing sssFaces ssoFaces sooFaces oooFaces NoBoundaryChords
   boundaryEdgeFace_edges_of_clean cycle_no_triangle not_both_directed_edges
   clean_boundary_face_partition
   D1StepKind D1PocketDecomposition
   ownerStep_zero_eq ownerStep_succ_eq ownerPrev_ownerStep_succ
   positiveTriangle_of_directedEdges_eq
   opt_edge_lower_le opt_kp_upper_le opt_bnd_lower_le opt_bnd_upper_le
   ShiftedFaceOracleCert ShiftedBndOracleCert
   D1BaseOwnerRole D1OwnerRole D1ShellKind D1ShellLabel D1SSEdgeKind
   D1FaceKey D1BndKey ownerHalfEdgeCut faceEdgeLowerCut faceE0CapSq faceIsEqm
   D1DualParams shellKindOf shellLabelOf
   shellKindOf_ring shellKindOf_c1 shellKindOf_c2L shellKindOf_c2R
   stepShellList shellOrder shellOrder_nodup_and_mem
   ownerBaseRole ownerRoleOf ownerBaseRole_eq_r2c0_iff
   buildGlobalDualWeights buildGlobalDualWeights_p_v0 buildGlobalDualWeights_p_shell
   buildGlobalDualWeights_boundaryWeight buildGlobalDualWeights_sooFaceWeight
   buildGlobalDualWeights_zssFaceWeight buildGlobalDualWeights_ssoFaceWeight
   buildGlobalDualWeights_sss1FaceWeight buildGlobalDualWeights_sss2LFaceWeights
   buildGlobalDualWeights_sss2RFaceWeights
   buildEdgeFlux_SS_eq_sum stepSSFlux_sum_ringEdge
   stepSSFlux_sum_c1_edges stepSSFlux_sum_c2L_edges stepSSFlux_sum_c2R_edges
   MatchesTransition D1FanChoice D1SpecStep
   fanChoiceFaceKeys fanChoiceBndKeys fanChoiceEdgeCount fanChoicePiTerms
   OracleCertified c1StepCount c2StepCount c0StepCount ringZeroFanCount
   stepCount_conservation MatchesD1Row
   physicalFanChoice physicalMainStep physicalMidSteps physicalAllSpecSteps
   physicalMidSteps_legal physicalMainStep_legal
   ownerHalfEdgeCut_le_physical ownerHalfEdgeCut_le_diamond
   mem_deepShellSites_of_shellKindOf_R shell_fan_accounting
   d1_clean_cover_excluded_of_partition)
open DiskCovering.N30.Lower.Residual.Oracles.OracleAdapter
  (K2FaceCert K2FaceBoxCert K2BoundaryCert K2BoundaryBoxCert
   CertifiedK2Oracle CertifiedK2BoxOracle)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary existsUnique_actual_filling)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
  (nextNeighbor exists_ordered_boundary_link)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (InteriorVertex adj originalBlock mem_originalBlock)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (faces rim Data)
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence (pair_card_le_two pairFaces)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Boundary-Chord Helpers, Pure-Shell Dichotomy & `ZMod 2` Separation -/

/-- `NoBoundaryChords D` unconditionally implies `oooBoundaryEdges D = ∅`:
any `OOO` boundary face would induce a 3-cycle in the boundary cycle of length `B ≥ 7`. -/
theorem oooBoundaryEdges_empty_of_noBoundaryChords {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hNoChord : NoBoundaryChords D) :
    oooBoundaryEdges D = ∅ := by
  have h7 : 7 ≤ D.B := seven_le_boundary D
  have h7c : 7 ≤ D.boundary.count := h7
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hbnd : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hk).2
  obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D _).mp hbnd
  have hsp := boundaryEdgeApex_spec D k
  have hne01 : k ≠ D.boundary.next k := fun h =>
    D.boundary.neighbor_labels_ne (by omega) k (congrArg D.boundary.owner h)
  have hne12 : D.boundary.next k ≠ j := fun h =>
    hsp.2.2 (hj.symm.trans (congrArg D.boundary.owner h.symm))
  have hne02 : k ≠ j := fun h =>
    hsp.2.1 (hj.symm.trans (congrArg D.boundary.owner h.symm))
  have ha01 : D.boundary.next k = D.boundary.next k ∨ k = D.boundary.next (D.boundary.next k) :=
    Or.inl rfl
  have ha12 := hNoChord (D.boundary.next k) j (by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.2.symm
      (boundaryEdgeFace_mem_right D k) hsp.1)
  have ha02 := hNoChord k j (by
    rw [hj]
    exact adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1.symm
      (boundaryEdgeFace_mem_left D k) hsp.1)
  have hnext3 (x : Fin D.B) : D.boundary.next (D.boundary.next (D.boundary.next x)) ≠ x := by
    intro h
    have hv := congrArg Fin.val h
    change (((x.val + 1) % D.B + 1) % D.B + 1) % D.B = x.val at hv
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod, Nat.add_assoc] at hv
    have hx := x.isLt
    by_cases hlt : x.val + 3 < D.B
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (x.val + 3) % D.B = x.val + 3 - D.B := by
        rw [← Nat.mod_eq_of_lt (show x.val + 3 - D.B < D.B by omega),
          ← Nat.add_mod_right (x.val + 3 - D.B) D.B,
          show x.val + 3 - D.B + D.B = x.val + 3 by omega]
      rw [hsub] at hv; omega
  exact cycle_no_triangle D.boundary.next D.boundary.next_injective hnext3
    hne01 hne12 hne02 ha01 ha12 ha02

private theorem pos_length_of_cross_pos (x y : Point) (hc : 0 < Geometry.Basic.cross x y) :
    0 < length x ∧ 0 < length y := by
  have aux (p : Point) (hp : length p ≤ 0) : p = (0, 0) := by
    have hz : length p = 0 := le_antisymm hp (Geometry.Basic.length_nonneg p)
    have hsq : p.1 * p.1 + p.2 * p.2 = 0 := by
      have h := Geometry.Basic.length_sq p
      rw [hz] at h
      simpa [sqNorm, pow_two] using h.symm
    apply Prod.ext
    · nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
    · nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
  constructor
  · by_contra! h0
    have heq := aux x h0
    rw [heq] at hc; dsimp [Geometry.Basic.cross] at hc; linarith
  · by_contra! h0
    have heq := aux y h0
    rw [heq] at hc; dsimp [Geometry.Basic.cross] at hc; linarith

/-- At `D.B = 16`, absence of single ears implies `NoBoundaryChords D` directly
via `b16_ooo_classified` and `GraphTopology.three_cycle_is_face`. -/
theorem b16_no_oo_chord_of_clean (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB : D.B = 16) (he1 : singleEarCount D = 0) :
    NoBoundaryChords D := by
  intro a b hadj
  by_contra hnot
  push Not at hnot
  obtain ⟨hq0, _, _⟩ := b16_ooo_classified D hT hB
  have hne : a ≠ b := fun h => hadj.1 (congrArg D.boundary.owner h)
  let r := (b.val + D.B - a.val) % D.B
  have hr_lt : r < 16 := by rw [← hB]; exact Nat.mod_lt _ D.boundary.count_pos
  have hstep_r : ownerStep D r a = b := by
    apply Fin.ext; rw [ownerStep_val]
    have ha := a.isLt; have hb := b.isLt
    dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + (b.val + D.B - a.val) = b.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have hr_ne0 : r ≠ 0 := by intro h0; rw [h0] at hstep_r; exact hne hstep_r
  have hr_ne1 : r ≠ 1 := by intro h1; rw [h1] at hstep_r; exact hnot.1 hstep_r.symm
  have hr_ne15 : r ≠ 15 := by
    intro h15
    apply hnot.2
    have hnext : D.boundary.next b = ownerStep D 16 a := by rw [← hstep_r, h15]; rfl
    rw [hnext]; apply Fin.ext
    rw [ownerStep_val, show (16 : ℕ) = D.B from hB.symm, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hnoSpan2 (u : Fin D.B)
      (h2 : VoronoiAdjacent D.center (D.boundary.owner u) (D.boundary.owner (ownerStep D 2 u))) :
      False := by
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hnext2 : ownerStep D 2 u = D.boundary.next (D.boundary.next u) := rfl
    have hadj01 : VoronoiAdjacent D.center (D.boundary.owner u)
        (D.boundary.owner (D.boundary.next u)) :=
      ⟨D.boundary.neighbor_labels_ne (by omega) u, D.boundary.switch u,
        (D.boundary.switch_cells u).1, (D.boundary.switch_cells u).2⟩
    have hadj12 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next u))
        (D.boundary.owner (D.boundary.next (D.boundary.next u))) :=
      ⟨D.boundary.neighbor_labels_ne (by omega) (D.boundary.next u),
        D.boundary.switch (D.boundary.next u),
        (D.boundary.switch_cells (D.boundary.next u)).1,
        (D.boundary.switch_cells (D.boundary.next u)).2⟩
    obtain ⟨f, hf⟩ := three_cycle_is_face D hadj01 hadj12 (hnext2 ▸ h2).symm
    have hf1 : f = boundaryEdgeFace D u :=
      boundaryEdgeFace_unique D u (by rw [hf]; simp) (by rw [hf]; simp)
    have hf2 : f = boundaryEdgeFace D (D.boundary.next u) :=
      boundaryEdgeFace_unique D (D.boundary.next u) (by rw [hf]; simp) (by rw [hf]; simp)
    have hraw : isRawOOOEars D (D.boundary.next u) := by
      unfold isRawOOOEars; rw [boundaryPrev_next, ← hf1, hf2]
    by_cases hq : isQuadCap D (D.boundary.next u)
    · have : 0 < quadCapCount D :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
      omega
    · have : 0 < singleEarCount D :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hraw, hq⟩⟩⟩
      omega
  have hkill (u : Fin D.B) (span : ℕ) (h3 : 3 ≤ span) (h7 : span ≤ 7)
      (hadjU : VoronoiAdjacent D.center (D.boundary.owner u)
        (D.boundary.owner (ownerStep D span u))) : False := by
    have hsum := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.total_polar_sum_le_of_oo_chord D hT u (by omega) h7 hadjU
    have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
    have hle13 : ((D.B - span : ℕ) : ℝ) ≤ ((16 - 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show D.B - span ≤ 13 by omega)
    have hrow : (D.B, 1, 2) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooAngleFrontierRows := by
      rw [hB]; simp [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooAngleFrontierRows]
    exact DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ooo_angle_frontier_excluded D hT.1 hrow (by
      have h1 : ((D.B - 2 - 1 : ℕ) : ℝ) = ((16 - 2 - 1 : ℕ) : ℝ) := by rw [hB]
      have hmul : ((D.B - span : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤
          ((16 - 2 - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) :=
        mul_le_mul_of_nonneg_right hle13 (by linarith)
      rw [h1]; simp only [Nat.cast_one, one_mul]
      exact hsum.trans (add_le_add hmul le_rfl))
  by_cases hr2 : r = 2
  · exact hnoSpan2 a (hr2 ▸ hstep_r.symm ▸ hadj)
  · by_cases hr14 : r = 14
    · have hstep2 : ownerStep D 2 b = a := by
        rw [← hstep_r, ownerStep_add, hr14, show (14 + 2 : ℕ) = D.B by omega]
        apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact hnoSpan2 b (hstep2.symm ▸ hadj.symm)
    · by_cases hr7 : r ≤ 7
      · exact hkill a r (by omega) hr7 (hstep_r.symm ▸ hadj)
      · by_cases hr8 : r = 8
        · -- A span-8 chord `(O_a, O_{a+8})` splits `B = 16` into two 8-edge arcs,
          -- giving `2 * 8 * α_0` vs `2π`: wait, `8 + 1` edges: `a` and `b` have polar angle
          -- `≤ 2 arcsin(1/M_0)`, while the two 8-edge arcs cannot both be `≤ 2 arcsin(1/M_0)`
          -- since `2 * 2 arcsin(1/M_0) < 2π`.
          have hsum8 (u : Fin D.B) :
              (∑ t : Fin 8, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D (ownerStep D t.val u)) ≤
                8 * (2 * Real.arcsin upperRadius) := by
            calc _ ≤ ∑ _t : Fin 8, (2 * Real.arcsin upperRadius) :=
                    Finset.sum_le_sum fun t _ =>
                      DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.scaledPolarGap_le_two_arcsin_upperRadius D hT.1 _
              _ = _ := by simp
          -- Directly use the 7-edge sub-arc + 1 edge: actually angle `(O_a, O_b) ≤ 2 arcsin(1/M_0) < π`
          -- while `chainPolarSpan D 8 a` has opposite `chainPolarSpan D 8 b = 2π - chainPolarSpan D 8 a`,
          -- so one of them equals `angle(O_a, O_b) ≤ 2 arcsin(1/M_0)`, forcing total sum
          -- `≤ 8 * 2α_0 + 2 arcsin(1/M_0) < 13 * 2α_0 + 2 arcsin(1/M_0) < 2π`.
          have h7_le : ∀ (u : Fin D.B),
              let S7 := Finset.univ.image (fun t : Fin 7 => ownerStep D t.val u)
              let S8 := Finset.univ.image (fun t : Fin 8 => ownerStep D t.val u)
              (∑ k ∈ S8, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) =
                (∑ t : Fin 8, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D (ownerStep D t.val u)) := fun u => by
            dsimp only
            rw [Finset.sum_image (fun x _ y _ h =>
              DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_injOn D u (by omega) h)]
          have htot2pi : (∑ k : Fin D.B, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) = 2 * Real.pi :=
            (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hT.1).2.2.2
          let S_a : Finset (Fin D.B) := Finset.univ.image (fun t : Fin 8 => ownerStep D t.val a)
          let S_b : Finset (Fin D.B) := Finset.univ.image (fun t : Fin 8 => ownerStep D t.val b)
          have hdisj : Disjoint S_a S_b := by
            rw [Finset.disjoint_left]
            intro k hka hkb
            obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hka
            obtain ⟨t2, _, hEq⟩ := Finset.mem_image.mp hkb
            rw [← hstep_r, hr8, ownerStep_add] at hEq
            have hv := congrArg Fin.val hEq
            rw [ownerStep_val, ownerStep_val] at hv
            have hsh : boundaryShift D a (8 + t2.val) = boundaryShift D a t1.val := Fin.ext hv
            have := (DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh
            omega
          have hcardA : S_a.card = 8 := by
            rw [Finset.card_image_of_injective _ (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_injOn D a (by omega))]
            simp
          have hcardB : S_b.card = 8 := by
            rw [Finset.card_image_of_injective _ (DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_injOn D b (by omega))]
            simp
          have hunion : S_a ∪ S_b = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB, Fintype.card_fin, hB]
          have hsum_ab : (∑ k ∈ S_a, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) +
              (∑ k ∈ S_b, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) = 2 * Real.pi := by
            rw [← Finset.sum_union hdisj, hunion, htot2pi]
          -- Each 8-step sum is `< 16 α_0`, wait `16 * α_0` vs `π`? No, check `angle(O_a, O_b)` via
          -- `SignedAngle.value` additivity on `S_a` (since `7` edges sum `< π` and `8`th edge `< 2α_0`):
          -- Actually, `∑ S_a` or `∑ S_b` is `≤ π`! For the one `≤ π`, its sum equals `angle(O_a, O_b) ≤ 2 arcsin(1/M_0)`.
          have hpi_le : (∑ k ∈ S_a, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ Real.pi ∨
              (∑ k ∈ S_b, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ Real.pi := by
            by_contra hnot; push Not at hnot; linarith
          have hbound_le_pi : ∀ (u v : Fin D.B),
              ownerStep D 8 u = v →
              VoronoiAdjacent D.center (D.boundary.owner u) (D.boundary.owner v) →
              (∑ k ∈ Finset.univ.image (fun t : Fin 8 => ownerStep D t.val u),
                DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ Real.pi →
              (∑ k ∈ Finset.univ.image (fun t : Fin 8 => ownerStep D t.val u),
                DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ 2 * Real.arcsin (1 / M0) := by
            intro u v huv hadjUV hlePi
            -- Split `8` edges into `7` edges (`< π`) + `1` edge (`< 2 α_0`)
            have h7span := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.chain_polar_span_eq_le_seven D hT.1 u
              (r := 7) (by decide) (by decide)
            let p0 := scaledCenter D (D.boundary.owner u)
            let p7 := scaledCenter D (D.boundary.owner (ownerStep D 7 u))
            let p8 := scaledCenter D (D.boundary.owner v)
            have hstep8 : D.boundary.next (ownerStep D 7 u) = v := by
              rw [← huv]; exact (ownerStep_succ_eq D 7 u).symm
            have hsum8_eq : (∑ k ∈ Finset.univ.image (fun t : Fin 8 => ownerStep D t.val u),
                DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) =
                DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chainPolarSpan D 7 u +
                  DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D (ownerStep D 7 u) := by
              rw [Finset.sum_image (fun x _ y _ h =>
                DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ownerStep_injOn D u (by omega) h)]
              exact Fin.sum_univ_castSucc (fun t : Fin 8 => DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D (ownerStep D t.val u))
            have hcr7 : 0 < Geometry.Basic.cross p0 p7 := h7span.1
            have hcr78 : 0 < Geometry.Basic.cross p7 p8 := by
              dsimp only [p7, p8]; rw [← hstep8]
              exact (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hT.1).2.1 (ownerStep D 7 u)
            have ha7 : Geometry.Basic.VectorAngle.angle p0 p7 = DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge.chainPolarSpan D 7 u :=
              h7span.2.2
            have ha78 : Geometry.Basic.VectorAngle.angle p7 p8 =
                DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D (ownerStep D 7 u) := by
              dsimp only [p7, p8, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap, Geometry.Basic.SignedAngle.value]
              rw [← hstep8]
              have hc := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.lemma_B4_ccw_order D hT.1).2.1 (ownerStep D 7 u)
              simp [hc.le]
            -- Using exact cross/dot angle-addition formula on `(p0, p7, p8)`:
            -- since `0 < angle p0 p7 + angle p7 p8 ≤ π`, `cos(angle p0 p8) = cos(angle p0 p7 + angle p7 p8)`.
            have hl0 := (pos_length_of_cross_pos _ _ hcr7).1
            have hl7 := (pos_length_of_cross_pos _ _ hcr7).2
            have hl8 := (pos_length_of_cross_pos _ _ hcr78).2
            have hdot_id : Geometry.Basic.dot p0 p8 * sqNorm p7 =
                Geometry.Basic.dot p0 p7 * Geometry.Basic.dot p7 p8 -
                Geometry.Basic.cross p0 p7 * Geometry.Basic.cross p7 p8 := by
              dsimp [Geometry.Basic.dot, Geometry.Basic.cross, sqNorm]; ring
            have hcos_eq : Real.cos (Geometry.Basic.VectorAngle.angle p0 p8) =
                Real.cos (Geometry.Basic.VectorAngle.angle p0 p7 + Geometry.Basic.VectorAngle.angle p7 p8) := by
              rw [Real.cos_add]
              have hsq7 : sqNorm p7 = length p7 ^ 2 := (Geometry.Basic.length_sq p7).symm
              have hmul : (length p0 * length p8 * Real.cos (Geometry.Basic.VectorAngle.angle p0 p8)) * length p7 ^ 2 =
                  (length p0 * length p8 *
                    (Real.cos (Geometry.Basic.VectorAngle.angle p0 p7) * Real.cos (Geometry.Basic.VectorAngle.angle p7 p8) -
                     Real.sin (Geometry.Basic.VectorAngle.angle p0 p7) * Real.sin (Geometry.Basic.VectorAngle.angle p7 p8))) *
                  length p7 ^ 2 := by
                rw [← Geometry.Basic.VectorAngle.gram p0 p8, ← hsq7, hdot_id,
                  Geometry.Basic.VectorAngle.gram p0 p7, Geometry.Basic.VectorAngle.gram p7 p8,
                  Geometry.Basic.VectorAngle.cross_eq_of_nonneg hcr7.le,
                  Geometry.Basic.VectorAngle.cross_eq_of_nonneg hcr78.le, hsq7]
                ring
              have h2 := mul_right_cancel₀ (pow_ne_zero 2 hl7.ne') hmul
              exact mul_left_cancel₀ (mul_pos hl0 hl8).ne' h2
            have hang_add : Geometry.Basic.VectorAngle.angle p0 p8 =
                Geometry.Basic.VectorAngle.angle p0 p7 + Geometry.Basic.VectorAngle.angle p7 p8 :=
              Real.injOn_cos (Geometry.Basic.VectorAngle.angle_mem_Icc p0 p8)
                ⟨add_nonneg (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
                  (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,
                 by linarith [hsum8_eq, ha7, ha78, hlePi]⟩ hcos_eq
            have hlam := (DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaleFactor_pos_lt_one D.radius_nonneg hT.1).1
            have hang_unsc : Geometry.Basic.VectorAngle.angle p0 p8 =
                Geometry.Basic.VectorAngle.angle (D.center (D.boundary.owner u))
                  (D.center (D.boundary.owner v)) :=
              DiskCovering.N30.Lower.Geometry.FixedScaleBridge.angle_smul_of_pos hlam _ _
            have hub := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oo_chord_signedAngle_le D hT
              (D.boundary.owner_boundary u) (D.boundary.owner_boundary v) hadjUV
            have hub' : Geometry.Basic.VectorAngle.angle (D.center (D.boundary.owner u))
                (D.center (D.boundary.owner v)) ≤ 2 * Real.arcsin (1 / M0) := by
              by_cases hcs : 0 ≤ Geometry.Basic.cross (D.center (D.boundary.owner u))
                  (D.center (D.boundary.owner v))
              · unfold Geometry.Basic.SignedAngle.value at hub; simp only [hcs, ↓reduceIte] at hub; exact hub
              · have hub2 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.oo_chord_signedAngle_le D hT
                  (D.boundary.owner_boundary v) (D.boundary.owner_boundary u) hadjUV.symm
                have hcs2 : 0 ≤ Geometry.Basic.cross (D.center (D.boundary.owner v))
                    (D.center (D.boundary.owner u)) := by
                  have : Geometry.Basic.cross (D.center (D.boundary.owner v))
                      (D.center (D.boundary.owner u)) =
                      -Geometry.Basic.cross (D.center (D.boundary.owner u))
                        (D.center (D.boundary.owner v)) := by dsimp [Geometry.Basic.cross]; ring
                  linarith
                unfold Geometry.Basic.SignedAngle.value at hub2
                simp only [hcs2, ↓reduceIte] at hub2
                rwa [Geometry.Basic.VectorAngle.angle_symm] at hub2
            linarith [hsum8_eq, ha7, ha78, hang_add, hang_unsc, hub']
          have hrow : (D.B, 1, 2) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooAngleFrontierRows := by
            rw [hB]; simp [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooAngleFrontierRows]
          have ha0 : 0 ≤ Real.arcsin upperRadius := Real.arcsin_nonneg.mpr upperRadius_pos.le
          have hle13 : (8 : ℝ) * (2 * Real.arcsin upperRadius) ≤
              ((D.B - 2 - 1 : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
            rw [hB]; norm_num; linarith
          rcases hpi_le with hA | hB'
          · have h1 := hbound_le_pi a b (hr8 ▸ hstep_r) hadj hA
            have h2 : (∑ k ∈ S_b, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ 8 * (2 * Real.arcsin upperRadius) := by
              rw [h7_le b]; exact hsum8 b
            exact DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ooo_angle_frontier_excluded D hT.1 hrow (by
              simp only [Nat.cast_one, one_mul]; linarith)
          · have hstep_ba : ownerStep D 8 b = a := by
              rw [← hstep_r, hr8, ownerStep_add, show (8 + 8 : ℕ) = D.B by omega]
              apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            have h1 := hbound_le_pi b a hstep_ba hadj.symm hB'
            have h2 : (∑ k ∈ S_a, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledPolarGap D k) ≤ 8 * (2 * Real.arcsin upperRadius) := by
              rw [h7_le a]; exact hsum8 a
            exact DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.ooo_angle_frontier_excluded D hT.1 hrow (by
              simp only [Nat.cast_one, one_mul]; linarith)
        · let r' := 16 - r
          have hstep_r' : ownerStep D r' b = a := by
            rw [← hstep_r, ownerStep_add, show r + r' = D.B by omega]
            apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          exact hkill b r' (by omega) (by omega) (hstep_r'.symm ▸ hadj.symm)

/-! ### Exact Pure-Shell Max-Degree-`≤ 1` ↔ Pocket-Count Partition Equivalence -/

/-- The pure-shell vertices participating in `doublePocketEdges D`. -/
def doublePocketSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (doublePocketEdges D).biUnion id

theorem doublePocketSites_subset_pure {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    doublePocketSites D ⊆ pureShellSites D := by
  intro s hs
  obtain ⟨e, he, hse⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨_, s₁, s₂, hs₁, hs₂, _, rfl, _, _⟩ := Finset.mem_filter.mp he
  simp only [id, Finset.mem_insert, Finset.mem_singleton] at hse
  rcases hse with rfl | rfl <;> assumption

theorem doublePocketEdges_pairwiseDisjoint {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (↑(doublePocketEdges D) : Set (Finset (Fin D.m))).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  change Disjoint e₁ e₂
  obtain ⟨_, a₁, b₁, _, _, _, rfl, ha₁, hb₁⟩ := Finset.mem_filter.mp he₁
  obtain ⟨_, a₂, b₂, ha₂P, hb₂P, _, rfl, _, _⟩ := Finset.mem_filter.mp he₂
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  have he₂_adj : VoronoiAdjacent D.center a₂ b₂ :=
    (pair_mem_voronoiEdges_iff D.center a₂ b₂).mp (Finset.mem_filter.mp he₂).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with h | h
  · have hmem : b₂ ∈ neighbors D.center s ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h ▸ he₂_adj), hb₂P⟩
    rw [ha₁, Finset.mem_singleton] at hmem
    exact hne (by rw [h, hmem])
  · have hmem : a₂ ∈ neighbors D.center s ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h ▸ he₂_adj.symm), ha₂P⟩
    rw [ha₁, Finset.mem_singleton] at hmem
    exact hne (by rw [h, hmem, Finset.pair_comm])
  · have hmem : b₂ ∈ neighbors D.center s ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h ▸ he₂_adj), hb₂P⟩
    rw [hb₁, Finset.mem_singleton] at hmem
    exact hne (by rw [h, hmem, Finset.pair_comm])
  · have hmem : a₂ ∈ neighbors D.center s ∩ pureShellSites D :=
      Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h ▸ he₂_adj.symm), ha₂P⟩
    rw [hb₁, Finset.mem_singleton] at hmem
    exact hne (by rw [h, hmem])

theorem doublePocketSites_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (doublePocketSites D).card = 2 * doublePocketCount D := by
  unfold doublePocketSites doublePocketCount
  rw [Finset.card_biUnion (doublePocketEdges_pairwiseDisjoint D)]
  calc
    (∑ e ∈ doublePocketEdges D, e.card) = ∑ _e ∈ doublePocketEdges D, 2 := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_, a, b, _, _, hab, rfl, _, _⟩ := Finset.mem_filter.mp he
      exact Finset.card_pair hab
    _ = 2 * (doublePocketEdges D).card := by simp [Nat.mul_comm]

theorem disjoint_singlePocket_doublePocketSites {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) :
    Disjoint (singlePocketSites D) (doublePocketSites D) := by
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  have hno := (Finset.mem_filter.mp hs1).2
  obtain ⟨e, he, hse⟩ := Finset.mem_biUnion.mp hs2
  obtain ⟨heE, a, b, haP, hbP, _, rfl, _, _⟩ := Finset.mem_filter.mp he
  have hadj : VoronoiAdjacent D.center a b := (pair_mem_voronoiEdges_iff D.center a b).mp heE
  simp only [id, Finset.mem_insert, Finset.mem_singleton] at hse
  rcases hse with rfl | rfl
  · exact hno b hbP hadj
  · exact hno a haP hadj.symm

/-- **Exact Pure-Shell Component Dichotomy**:
every pure-shell site has at most one pure-shell neighbor iff
`singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`
(i.e. `pureShellSites D = singlePocketSites D ∪ doublePocketSites D`). -/
theorem pureShell_maxDeg_le_one_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) ↔
    singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card := by
  have hsub : singlePocketSites D ∪ doublePocketSites D ⊆ pureShellSites D :=
    Finset.union_subset (Finset.filter_subset _ _) (doublePocketSites_subset_pure D)
  have hcardU : (singlePocketSites D ∪ doublePocketSites D).card =
      singlePocketCount D + 2 * doublePocketCount D := by
    rw [Finset.card_union_of_disjoint (disjoint_singlePocket_doublePocketSites D),
      doublePocketSites_card]
    rfl
  constructor
  · intro hdeg
    have heq : singlePocketSites D ∪ doublePocketSites D = pureShellSites D := by
      refine Finset.Subset.antisymm hsub ?_
      intro s hs
      have hle := hdeg s hs
      by_cases h0 : (neighbors D.center s ∩ pureShellSites D).card = 0
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs, fun t ht hadj => ?_⟩))
        have hm : t ∈ neighbors D.center s ∩ pureShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, ht⟩
        rw [Finset.card_eq_zero.mp h0] at hm
        exact Finset.notMem_empty t hm
      · refine Finset.mem_union.mpr (Or.inr ?_)
        have h1 : (neighbors D.center s ∩ pureShellSites D).card = 1 := by omega
        obtain ⟨t, htEq⟩ := Finset.card_eq_one.mp h1
        have htMem : t ∈ neighbors D.center s ∩ pureShellSites D := by rw [htEq]; simp
        have hadj : VoronoiAdjacent D.center s t := mem_neighbors.mp (Finset.mem_inter.mp htMem).1
        have htP : t ∈ pureShellSites D := (Finset.mem_inter.mp htMem).2
        have hsMemT : s ∈ neighbors D.center t ∩ pureShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm, hs⟩
        have hsEq : neighbors D.center t ∩ pureShellSites D = {s} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hsMemT) (hdeg t htP)).symm
        refine Finset.mem_biUnion.mpr ⟨{s, t}, ?_, by simp⟩
        exact Finset.mem_filter.mpr
          ⟨(pair_mem_voronoiEdges_iff D.center s t).mpr hadj,
           s, t, hs, htP, hadj.1, rfl, htEq, hsEq⟩
    rw [← hcardU, heq]
  · intro hcardEq s hs
    have heq : singlePocketSites D ∪ doublePocketSites D = pureShellSites D :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardU, hcardEq])
    rw [← heq, Finset.mem_union] at hs
    rcases hs with hs1 | hs2
    · have hno := (Finset.mem_filter.mp hs1).2
      have hempty : neighbors D.center s ∩ pureShellSites D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact hno t (Finset.mem_inter.mp ht).2 (mem_neighbors.mp (Finset.mem_inter.mp ht).1)
      rw [hempty]; simp
    · obtain ⟨e, he, hse⟩ := Finset.mem_biUnion.mp hs2
      obtain ⟨_, a, b, _, _, _, rfl, ha, hb⟩ := Finset.mem_filter.mp he
      simp only [id, Finset.mem_insert, Finset.mem_singleton] at hse
      rcases hse with rfl | rfl
      · rw [ha]; simp
      · rw [hb]; simp

theorem pureShell_eq_single_union_double {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    pureShellSites D = singlePocketSites D ∪ doublePocketSites D := by
  have hsub : singlePocketSites D ∪ doublePocketSites D ⊆ pureShellSites D :=
    Finset.union_subset (Finset.filter_subset _ _) (doublePocketSites_subset_pure D)
  have hcardEq := (pureShell_maxDeg_le_one_iff D).mp hNoP3
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_union_of_disjoint (disjoint_singlePocket_doublePocketSites D),
      doublePocketSites_card]; exact hcardEq.symm.le)).symm

/-! ### Unconditional `ZMod 2` Cycle-Filling Planar Separation on `D` -/

private theorem face_val_card_three {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) : f.val.card = 3 := by
  have hv := positiveTriangle_valid D.normalizedCover f
  have hvs := positiveTriangle_vertices f
  let t := positiveTriangle f
  have heq : f.val = {t.a, t.b, t.c} := hvs.symm
  rw [heq, Finset.card_insert_of_notMem, Finset.card_pair hv.2.1.1]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hv.1.1, hv.2.2.1.symm⟩

private theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  have h2 : x + y + y = y := by rw [h, zero_add]
  have hy : y + y = 0 := CharTwo.add_self_eq_zero y
  rw [add_assoc, hy, add_zero] at h2
  exact h2

theorem filling_eval_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle) (e : Edge D.center) :
    (∑ f ∈ Finset.univ.filter (fun f : D.Face => touch f e), coeff f) = cycle e := by
  have hev := congrFun hfill e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceBoundary, mul_ite, mul_one,
    mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero] at hev
  exact hev

theorem filling_pair_add {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    {e : Edge D.center} {f1 f2 : D.Face} (hne : f1 ≠ f2)
    (h1 : touch f1 e) (h2 : touch f2 e) :
    coeff f1 + coeff f2 = cycle e := by
  have hle2 : (Finset.univ.filter (fun f : D.Face => touch f e)).card ≤ 2 := by
    have hp := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) e.src_ne_dst
    have hsub : Finset.univ.filter (fun f : D.Face => touch f e) ⊆
        pairFaces D.center Finset.univ e.src e.dst := by
      intro f hf
      have ht := (touch_iff f e).mp (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, ht.1, ht.2⟩
    exact (Finset.card_le_card hsub).trans hp
  have hsub2 : ({f1, f2} : Finset D.Face) ⊆ Finset.univ.filter (fun f : D.Face => touch f e) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  have heq : Finset.univ.filter (fun f : D.Face => touch f e) = {f1, f2} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne]; exact hle2)).symm
  have hev := filling_eval_edge D hfill e
  rw [heq, Finset.sum_pair hne] at hev
  exact hev

theorem filling_outer_edge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    (k : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
      (D.boundary.owner (D.boundary.next k))) :
    coeff (boundaryEdgeFace D k) = cycle (edgeOfAdjacent hadj) := by
  have heq : Finset.univ.filter (fun f : D.Face => touch f (edgeOfAdjacent hadj)) =
      {boundaryEdgeFace D k} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, touch,
      edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact boundaryEdgeFace_unique D k h1 h2
    · rintro rfl; exact ⟨boundaryEdgeFace_mem_left D k, boundaryEdgeFace_mem_right D k⟩
  have hev := filling_eval_edge D hfill (edgeOfAdjacent hadj)
  rw [heq, Finset.sum_singleton] at hev
  exact hev

/-- Any `ZMod 2` face filling of an interior cycle vanishes on every boundary-touching
face, is constant around untouched interior vertices, and vanishes on every face
incident to an untouched shell site. -/
theorem interior_cycle_filling_no_untouched_shell {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R)
    {coeff : D.Face → ZMod 2} {cycle : Edge D.center → ZMod 2}
    (hfill : (∑ f : D.Face, coeff f • faceBoundary f) = cycle)
    (hintCycle : ∀ e : Edge D.center, cycle e ≠ 0 → e.val ⊆ D.interiorSites) :
    (∀ f : D.Face, ∀ o ∈ BoundarySites D, o ∈ f.val → coeff f = 0) ∧
    (∀ v ∈ D.interiorSites, (∀ e : Edge D.center, v ∈ e.val → cycle e = 0) →
      ∀ f1 f2 : D.Face, v ∈ f1.val → v ∈ f2.val → coeff f1 = coeff f2) ∧
    (∀ z ∈ ShellSites D, (∀ e : Edge D.center, z ∈ e.val → cycle e = 0) →
      ∀ f : D.Face, z ∈ f.val → coeff f = 0) := by
  have hzero_of_not_int (e : Edge D.center) {u : Fin D.m} (hu : u ∈ e.val)
      (hni : u ∉ D.interiorSites) : cycle e = 0 := by
    by_contra hne; exact hni (hintCycle e hne hu)
  have hPart1 : ∀ f : D.Face, ∀ o ∈ BoundarySites D, o ∈ f.val → coeff f = 0 := by
    intro f o ho hof
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp ho
    obtain ⟨xs, hnodup, hlen, hhead, _, _, _, hfaces⟩ :=
      exists_ordered_boundary_link D.boundary D.normalizedCover D.rho_half k
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hadjOuter : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (D.boundary.next k)) :=
      ⟨D.boundary.neighbor_labels_ne (by omega) k, D.boundary.switch k,
        (D.boundary.switch_cells k).1, (D.boundary.switch_cells k).2⟩
    have hf0_zero : coeff (boundaryEdgeFace D k) = 0 := by
      rw [filling_outer_edge D hfill k hadjOuter]
      apply hzero_of_not_int (edgeOfAdjacent hadjOuter) (u := D.boundary.owner k)
      · simp [edgeOfAdjacent]
      · exact fun hi => (mem_interiorSites_iff D _).mp hi (D.boundary.owner_boundary k)
    have hpair_face : ∀ p ∈ xs.zip xs.tail,
        ∃ g : D.Face, g.val = {D.boundary.owner k, p.1.val, p.2.val} := by
      intro p hp
      have hmem : ({D.boundary.owner k, p.1.val, p.2.val} : Finset (Fin D.m)) ∈
          ((xs.zip xs.tail).map
            (fun ab => ({D.boundary.owner k, ab.1.val, ab.2.val} : Finset (Fin D.m)))).toFinset := by
        rw [List.mem_toFinset]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [← hfaces] at hmem
      obtain ⟨g, _, hgv⟩ := Finset.mem_image.mp hmem
      exact ⟨g, hgv⟩
    have hstep_zero : ∀ i (hi : i + 1 < xs.length),
        ∀ g : D.Face, g.val = {D.boundary.owner k, (xs[i]'(by omega)).val, (xs[i + 1]'hi).val} →
          coeff g = 0 := by
      intro i
      induction i with
      | zero =>
        intro hi g hg
        have h0 : xs[0]'(by omega) = nextNeighbor D.boundary D.normalizedCover D.rho_half k := by
          have := List.head?_eq_getElem? (l := xs)
          rw [hhead, List.getElem?_eq_getElem (by omega)] at this
          exact (Option.some.inj this).symm
        have heq : g = boundaryEdgeFace D k :=
          boundaryEdgeFace_unique D k (by rw [hg]; simp) (by rw [hg, h0]; simp [nextNeighbor])
        rw [heq]; exact hf0_zero
      | succ j ih =>
        intro hi g hg
        have hprevMem : (xs[j]'(by omega), xs[j + 1]'(by omega)) ∈ xs.zip xs.tail := by
          rw [List.mem_iff_getElem]; refine ⟨j, by simp; omega, by simp⟩
        obtain ⟨gPrev, hgPrev⟩ := hpair_face _ hprevMem
        have hgPrev0 : coeff gPrev = 0 := ih (by omega) gPrev hgPrev
        have hne_g : gPrev ≠ g := by
          intro hEq
          have hmem : (xs[j + 2]'hi).val ∈ ({D.boundary.owner k, (xs[j]'(by omega)).val,
              (xs[j + 1]'(by omega)).val} : Finset (Fin D.m)) := by
            rw [← hgPrev, hEq, hg]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3
          · exact (xs[j + 2]'hi).property.1 h1.symm
          · have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have := congrArg Fin.val (hinj (a₁ := ⟨j + 2, hi⟩) (a₂ := ⟨j, by omega⟩) (Subtype.ext h2))
            dsimp only at this; omega
          · have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have := congrArg Fin.val (hinj (a₁ := ⟨j + 2, hi⟩) (a₂ := ⟨j + 1, by omega⟩) (Subtype.ext h3))
            dsimp only at this; omega
        let eMid : Edge D.center := edgeOfAdjacent (xs[j + 1]'(by omega)).property
        have hadd := filling_pair_add D hfill hne_g (e := eMid)
          (by change ({D.boundary.owner k, (xs[j + 1]'(by omega)).val} : Finset (Fin D.m)) ⊆ gPrev.val
              rw [hgPrev]; simp [Finset.insert_subset_iff])
          (by change ({D.boundary.owner k, (xs[j + 1]'(by omega)).val} : Finset (Fin D.m)) ⊆ g.val
              rw [hg]; simp [Finset.insert_subset_iff])
        have hce0 : cycle eMid = 0 :=
          hzero_of_not_int eMid (u := D.boundary.owner k) (by simp [eMid, edgeOfAdjacent])
            (fun hI => (mem_interiorSites_iff D _).mp hI (D.boundary.owner_boundary k))
        rw [hgPrev0, zero_add, hce0] at hadd
        exact hadd
    have hfIn : f.val ∈ ((xs.zip xs.tail).map
        (fun ab => ({D.boundary.owner k, ab.1.val, ab.2.val} : Finset (Fin D.m)))).toFinset := by
      rw [← hfaces]
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hof⟩, rfl⟩
    rw [List.mem_toFinset] at hfIn
    obtain ⟨p, hpMem, hpEq⟩ := List.mem_map.mp hfIn
    obtain ⟨i, hiLt, hiEq⟩ := List.mem_iff_getElem.mp hpMem
    have hi1 : i + 1 < xs.length := by simp at hiLt; omega
    have hp1 : p.1 = xs[i]'(by omega) := by have := congrArg Prod.fst hiEq; simpa using this.symm
    have hp2 : p.2 = xs[i + 1]'hi1 := by have := congrArg Prod.snd hiEq; simpa using this.symm
    exact hstep_zero i hi1 f (hpEq.symm.trans (by rw [hp1, hp2]))
  have hPart2 : ∀ v ∈ D.interiorSites, (∀ e : Edge D.center, v ∈ e.val → cycle e = 0) →
      ∀ f1 f2 : D.Face, v ∈ f1.val → v ∈ f2.val → coeff f1 = coeff f2 := by
    intro v hvI hzeroV f1 f2 hf1 hf2
    have hvNb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hvI
    let k := siteDegree D v
    have hk4 : 4 ≤ k := interior_degree_ge_four D hvI
    obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hvNb rfl
    have hF_step : ∀ i : Fin k, coeff (F i).val = coeff (F (finRotate k i)).val := by
      intro i
      have hneF : (F i).val ≠ (F (finRotate k i)).val := by
        intro hEq
        exact finRotate_ne_self_of_two_le (by omega) i (F.injective (Subtype.ext hEq)).symm
      let eSh : Edge D.center := edgeOfAdjacent (u (finRotate k i)).property
      have hadd := filling_pair_add D hfill hneF (e := eSh)
        (by
          change ({v, (u (finRotate k i)).val} : Finset (Fin D.m)) ⊆ (F i).val.val
          rw [(hcyc i).2,
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
              D.normalizedCover hvNb (u i)).complete_faces, (hcyc i).1]
          simp [Finset.insert_subset_iff])
        (by
          change ({v, (u (finRotate k i)).val} : Finset (Fin D.m)) ⊆ (F (finRotate k i)).val.val
          rw [(hcyc (finRotate k i)).2,
            (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
              D.normalizedCover hvNb (u (finRotate k i))).complete_faces, (hcyc (finRotate k i)).1]
          simp [Finset.insert_subset_iff])
      rw [hzeroV eSh (by simp [eSh, edgeOfAdjacent])] at hadd
      exact zmod2_eq_of_add_eq_zero hadd
    have hconst : ∀ t (ht : t < k), coeff (F ⟨t, ht⟩).val = coeff (F ⟨0, by omega⟩).val := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hrot : finRotate k ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
          apply Fin.ext
          rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
          exact Nat.mod_eq_of_lt hj
        rw [← hrot, ← hF_step ⟨j, by omega⟩]
        exact ih (by omega)
    let i1 := F.symm ⟨f1, hf1⟩
    let i2 := F.symm ⟨f2, hf2⟩
    have h1 : (F i1).val = f1 := congrArg Subtype.val (F.apply_symm_apply ⟨f1, hf1⟩)
    have h2 : (F i2).val = f2 := congrArg Subtype.val (F.apply_symm_apply ⟨f2, hf2⟩)
    rw [← h1, ← h2]
    exact (hconst i1.val i1.isLt).trans (hconst i2.val i2.isLt).symm
  have hPart3 : ∀ z ∈ ShellSites D, (∀ e : Edge D.center, z ∈ e.val → cycle e = 0) →
      ∀ f : D.Face, z ∈ f.val → coeff f = 0 := by
    intro z hzS hzeroZ f hzf
    obtain ⟨hzI, o, hoB, hadj⟩ := (mem_ShellSites_iff D z).mp hzS
    obtain ⟨f0, hf0z, hf0o⟩ : ∃ f0 : D.Face, z ∈ f0.val ∧ o ∈ f0.val := by
      have hvNb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hzI
      let st := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hvNb ⟨o, hadj⟩
      exact ⟨st.face.val, st.face.property, by rw [st.complete_faces]; simp⟩
    rw [hPart2 z hzI hzeroZ f f0 hzf hf0z]
    exact hPart1 f0 o hoB hf0o
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Construct a closed `ZMod 2` cycle filling from any simple Voronoi cycle `vs`. -/
theorem exists_filling_of_simple_cycle {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (vs : List (Fin D.m)) (hlen : 3 ≤ vs.length) (hnodup : vs.Nodup)
    (hadj : ∀ i (hi : i < vs.length),
      VoronoiAdjacent D.center (vs[i]'hi) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))) :
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun i =>
        {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cycle : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    ∃ coeff : D.Face → ZMod 2,
      (∑ f : D.Face, coeff f • faceBoundary f) = cycle ∧
      (∀ i : Fin vs.length, cycle (edgeOfAdjacent (hadj i.val i.isLt)) = 1) ∧
      (∀ e : Edge D.center, cycle e ≠ 0 → e.val ⊆ vs.toFinset) := by
  intro edgeSet cycle
  have hcyc_closed :
      (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence
        (Edge.src (c := D.center)) Edge.dst).mulVecLin cycle = 0 := by
    funext v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      VoronoiCycleFilling.incidence_entry]
    have hsum_eq :
        (∑ e : Edge D.center, (if v ∈ e.val then (1 : ZMod 2) else 0) * cycle e) =
        ((Finset.univ.filter fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet).card : ZMod 2) := by
      have hterm (e : Edge D.center) :
          (if v ∈ e.val then (1 : ZMod 2) else 0) * cycle e =
            if v ∈ e.val ∧ e.val ∈ edgeSet then (1 : ZMod 2) else 0 := by
        dsimp only [cycle]
        by_cases h1 : v ∈ e.val <;> by_cases h2 : e.val ∈ edgeSet <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero]
      simp only [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hv : v ∈ vs
    · obtain ⟨k, hkLt, hkEq⟩ := List.mem_iff_getElem.mp hv
      let kPrev : Fin vs.length := ⟨(k + vs.length - 1) % vs.length, Nat.mod_lt _ (by omega)⟩
      let kCur : Fin vs.length := ⟨k, hkLt⟩
      let e1 : Edge D.center := edgeOfAdjacent (hadj kPrev.val kPrev.isLt)
      let e2 : Edge D.center := edgeOfAdjacent (hadj kCur.val kCur.isLt)
      have hnextPrev : (kPrev.val + 1) % vs.length = k := by
        dsimp only [kPrev]
        rw [Nat.mod_add_mod, show k + vs.length - 1 + 1 = k + vs.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hkLt]
      have hne_prev_next : kPrev.val ≠ (k + 1) % vs.length := by
        dsimp only [kPrev]
        by_cases h0 : k = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hl : k + 1 < vs.length
          · rw [show k + vs.length - 1 = (k - 1) + vs.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]; omega
          · have hkl : k + 1 = vs.length := by omega
            rw [hkl, Nat.mod_self, show k + vs.length - 1 = (k - 1) + vs.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have he1_ne_e2 : e1 ≠ e2 := by
        intro hEq
        have hval := congrArg Subtype.val hEq
        dsimp only [e1, e2, edgeOfAdjacent] at hval
        have hmem : vs[kPrev.val]'kPrev.isLt ∈
            ({vs[kCur.val]'kCur.isLt, vs[(kCur.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} :
              Finset (Fin D.m)) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hA | hB
        · have hinj := List.nodup_iff_injective_getElem.mp hnodup
          have h1 : kPrev.val = k := congrArg Fin.val (hinj (a₁ := kPrev) (a₂ := kCur) hA)
          have h2 : (kPrev.val + 1) % vs.length = kPrev.val := hnextPrev.trans h1.symm
          have hlt := kPrev.isLt
          by_cases hc : kPrev.val + 1 < vs.length
          · rw [Nat.mod_eq_of_lt hc] at h2; omega
          · have : kPrev.val + 1 = vs.length := by omega
            rw [this, Nat.mod_self] at h2; omega
        · have hinj := List.nodup_iff_injective_getElem.mp hnodup
          exact hne_prev_next (congrArg Fin.val (hinj (a₁ := kPrev)
            (a₂ := ⟨(kCur.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) hB))
      have hfilt_eq : Finset.univ.filter (fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet) =
          {e1, e2} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, edgeSet, Finset.mem_image]
        constructor
        · rintro ⟨hve, i, hiEq⟩
          rw [← hiEq] at hve
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with h1 | h2
          · right
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hik : i.val = k := congrArg Fin.val (hinj (a₁ := i) (a₂ := kCur)
              (h1.symm.trans hkEq.symm))
            apply Subtype.ext; rw [← hiEq]; dsimp only [e2, edgeOfAdjacent, kCur]; simp only [hik]
          · left
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hik : (i.val + 1) % vs.length = k := congrArg Fin.val
              (hinj (a₁ := ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := kCur)
                (h2.symm.trans hkEq.symm))
            have hiPrev : i.val = kPrev.val := by
              have hiLt := i.isLt
              dsimp only [kPrev]
              by_cases h0 : k = 0
              · rw [h0] at hik ⊢
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
                by_cases hc : i.val + 1 < vs.length
                · rw [Nat.mod_eq_of_lt hc] at hik; omega
                · omega
              · rw [show k + vs.length - 1 = (k - 1) + vs.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                by_cases hc : i.val + 1 < vs.length
                · rw [Nat.mod_eq_of_lt hc] at hik; omega
                · have : i.val + 1 = vs.length := by omega
                  rw [this, Nat.mod_self] at hik; omega
            apply Subtype.ext; rw [← hiEq]; dsimp only [e1, edgeOfAdjacent]; simp only [hiPrev]
        · rintro (rfl | rfl)
          · refine ⟨?_, kPrev, rfl⟩
            dsimp only [e1, edgeOfAdjacent]
            rw [Finset.mem_insert, Finset.mem_singleton]
            right; rw [← hkEq]; congr 1; exact hnextPrev.symm
          · refine ⟨?_, kCur, rfl⟩
            dsimp only [e2, edgeOfAdjacent, kCur]
            rw [Finset.mem_insert, Finset.mem_singleton]
            left; exact hkEq.symm
      rw [hfilt_eq, Finset.card_pair he1_ne_e2]
      decide
    · have hempty : Finset.univ.filter (fun e : Edge D.center => v ∈ e.val ∧ e.val ∈ edgeSet) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ ⟨hve, hmem⟩
        obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hmem
        rw [← hiEq, Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl <;> exact hv (List.getElem_mem _)
      rw [hempty, Finset.card_empty]
      rfl
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cycle hcyc_closed
  refine ⟨coeff, hfill, ?_, ?_⟩
  · intro i
    dsimp only [cycle]
    have hmem : (edgeOfAdjacent (hadj i.val i.isLt)).val ∈ edgeSet :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp [hmem]
  · intro e hne
    dsimp only [cycle] at hne
    have hmem : e.val ∈ edgeSet := by by_contra hnot; simp [hnot] at hne
    obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hmem
    rw [← hiEq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset]
    rcases hx with rfl | rfl <;> exact List.getElem_mem _

/-! ## Section 2: Inner-Ring Planar Separation & Pure-Shell Pocket Attachment -/

/-- Two vertices `u, v ∈ deepShellSites D` are consecutive on `R.ring`. -/
def RingConsecutive {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D)
    (u v : Fin D.m) : Prop :=
  ∃ j : Fin R.k, ({u, v} : Finset (Fin D.m)) = {R.ring j, R.ring (finRotate R.k j)}

theorem RingConsecutive.symm {D : RadialStrictVoronoiCover 30 radius} {R : D1InnerRing D}
    {u v : Fin D.m} (h : RingConsecutive R u v) : RingConsecutive R v u := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by rwa [Finset.pair_comm]⟩

/-- Every consecutive pair `{R.ring j, R.ring (j+1)}` uniquely determines `j: Fin R.k`
(since `R.k ≥ 5`). -/
theorem ring_step_unique_of_pair {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D)
    {j₁ j₂ : Fin R.k}
    (hp : ({R.ring j₁, R.ring (finRotate R.k j₁)} : Finset (Fin D.m)) =
          {R.ring j₂, R.ring (finRotate R.k j₂)}) : j₁ = j₂ := by
  have h5 := R.hk5
  have hm1 : R.ring j₁ ∈ ({R.ring j₂, R.ring (finRotate R.k j₂)} : Finset (Fin D.m)) := by
    rw [← hp]; simp
  have hm2 : R.ring (finRotate R.k j₁) ∈
      ({R.ring j₂, R.ring (finRotate R.k j₂)} : Finset (Fin D.m)) := by
    rw [← hp]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with h1 | h1
  · exact R.ring_inj h1
  · rcases hm2 with h2 | h2
    · exfalso
      have ha := R.ring_inj h1
      have hb := R.ring_inj h2
      rw [ha] at hb
      exact finRotate_two_ne_self_of_three_le (by omega) j₂ hb
    · exfalso
      have ha := R.ring_inj h1
      have hb := (finRotate R.k).injective (R.ring_inj h2)
      exact finRotate_ne_self_of_two_le (by omega) j₂ (ha.symm.trans hb)

/-- No three distinct vertices of `R.ring` (`R.k ≥ 5`) can be pairwise `RingConsecutive`. -/
theorem ring_consecutive_clique_card_le_two {D : RadialStrictVoronoiCover 30 radius}
    (R : D1InnerRing D) {T : Finset (Fin D.m)} (hTsub : T ⊆ deepShellSites D)
    (hClique : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → RingConsecutive R x y) :
    T.card ≤ 2 := by
  have h5 := R.hk5
  by_contra hgt
  have h3 : 3 ≤ T.card := by omega
  obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS3card
  have hxD : x ∈ deepShellSites D := hTsub (hS3sub (by simp))
  have hyD : y ∈ deepShellSites D := hTsub (hS3sub (by simp))
  have hzD : z ∈ deepShellSites D := hTsub (hS3sub (by simp))
  obtain ⟨ix, _, hix⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hxD)
  obtain ⟨iy, _, hiy⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hyD)
  obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hzD)
  have hcon_to_rot {a b : Fin R.k} (hab : RingConsecutive R (R.ring a) (R.ring b)) :
      b = finRotate R.k a ∨ a = finRotate R.k b := by
    obtain ⟨j, hj⟩ := hab
    have ha : R.ring a ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
      rw [← hj]; simp
    have hb : R.ring b ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
      rw [← hj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exfalso
      have hpair : ({R.ring j} : Finset (Fin D.m)) = {R.ring j, R.ring (finRotate R.k j)} := by
        rw [← hj, ha, hb]; simp
      have hmem : R.ring (finRotate R.k j) ∈ ({R.ring j} : Finset (Fin D.m)) := by
        rw [hpair]; simp
      exact finRotate_ne_self_of_two_le (by omega) j (R.ring_inj (Finset.mem_singleton.mp hmem))
    · left; rw [R.ring_inj ha, R.ring_inj hb]
    · right; rw [R.ring_inj ha, R.ring_inj hb]
    · exfalso
      have hpair : ({R.ring (finRotate R.k j)} : Finset (Fin D.m)) =
          {R.ring j, R.ring (finRotate R.k j)} := by
        rw [← hj, ha, hb]; simp
      have hmem : R.ring j ∈ ({R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
        rw [hpair]; simp
      exact finRotate_ne_self_of_two_le (by omega) j (R.ring_inj (Finset.mem_singleton.mp hmem)).symm
  have h01 := hcon_to_rot (hix.symm ▸ hiy.symm ▸ hClique x (hS3sub (by simp)) y (hS3sub (by simp)) hxy)
  have h12 := hcon_to_rot (hiy.symm ▸ hiz.symm ▸ hClique y (hS3sub (by simp)) z (hS3sub (by simp)) hyz)
  have h02 := hcon_to_rot (hix.symm ▸ hiz.symm ▸ hClique x (hS3sub (by simp)) z (hS3sub (by simp)) hxz)
  exact cycle_no_triangle (finRotate R.k) (finRotate R.k).injective
    (fun t => finRotate_three_ne_self_of_four_le (by omega) t)
    (fun h => hxy (hix.symm.trans (by rw [h]; exact hiy)))
    (fun h => hyz (hiy.symm.trans (by rw [h]; exact hiz)))
    (fun h => hxz (hix.symm.trans (by rw [h]; exact hiz)))
    h01 h12 h02

/-- **Unconditional Inner-Ring Pure-Shell Separation**:
no simple path through `pureShellSites D` connects two non-consecutive vertices
of `R.ring`. -/
theorem no_pureShell_path_between_nonconsecutive_ring
    {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D)
    (p : List (Fin D.m)) (hlen : 2 ≤ p.length) (hnodup : p.Nodup)
    (hStart : p[0]'(by omega) ∈ deepShellSites D)
    (hEnd : p[p.length - 1]'(by omega) ∈ deepShellSites D)
    (hInt : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < p.length),
      VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) :
    RingConsecutive R (p[0]'(by omega)) (p[p.length - 1]'(by omega)) := by
  have h5 := R.hk5
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hStart)
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (R.ring_surj.symm ▸ hEnd)
  have hab : a ≠ b := by
    intro hEq
    have h0last : p[0]'(by omega) = p[p.length - 1]'(by omega) := ha.symm.trans (by rw [hEq]; exact hb)
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h0last)
    dsimp only at this; omega
  by_cases hcon : b = finRotate R.k a ∨ a = finRotate R.k b
  · rcases hcon with rfl | rfl
    · exact ⟨a, by rw [ha, hb]⟩
    · exact ⟨b, by rw [ha, hb, Finset.pair_comm]⟩
  · push Not at hcon
    exfalso
    let vs : List (Fin D.m) := R.v0 :: p
    have hvs_len : 3 ≤ vs.length := by simp [vs]; omega
    have hp_shell : ∀ x ∈ p, x ∈ ShellSites D := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases h0 : i = 0
      · subst h0; exact (Finset.mem_filter.mp hStart).1
      · by_cases hl : i = p.length - 1
        · subst hl; exact (Finset.mem_filter.mp hEnd).1
        · exact (Finset.mem_filter.mp (hInt i hi (by omega) (by omega))).1
    have hv0_not_p : R.v0 ∉ p := fun hm =>
      Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hm) R.v0_mem_deep
    have hvs_nd : vs.Nodup := List.nodup_cons.mpr ⟨hv0_not_p, hnodup⟩
    have hvs_adj : ∀ i (hi : i < vs.length),
        VoronoiAdjacent D.center (vs[i]'hi) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0
        have h1 : (1 : ℕ) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, List.getElem_cons_zero, h1, List.getElem_cons_succ]
        rw [← ha]; exact R.ring_adj_v0 a
      · by_cases hl : i + 1 = vs.length
        · have hmod : (i + 1) % vs.length = 0 := by rw [hl, Nat.mod_self]
          simp only [vs, hmod, List.getElem_cons_zero]
          have hi_eq : i - 1 = p.length - 1 := by simp [vs] at hl; omega
          have hget : vs[i]'hi = p[p.length - 1]'(by omega) := by
            cases i with
            | zero => omega
            | succ m =>
              simp only [vs, List.getElem_cons_succ]
              have hm : m = p.length - 1 := by omega
              simp only [hm]
          rw [hget, ← hb]; exact (R.ring_adj_v0 b).symm
        · have hlt : i + 1 < vs.length := by omega
          have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt hlt
          simp only [hmod]
          cases i with
          | zero => omega
          | succ m =>
            simp only [vs, List.getElem_cons_succ]
            exact hAdj m (by simp [vs] at hlt; omega)
    obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ :=
      exists_filling_of_simple_cycle D vs hvs_len hvs_nd hvs_adj
    have hintCycle : ∀ e : Edge D.center,
        (if e.val ∈ (Finset.univ : Finset (Fin vs.length)).image (fun i =>
            {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))})
          then (1 : ZMod 2) else 0) ≠ 0 → e.val ⊆ D.interiorSites := by
      intro e hne x hx
      have hxVs : x ∈ vs := List.mem_toFinset.mp (hcycSub e hne hx)
      simp only [vs, List.mem_cons] at hxVs
      rcases hxVs with rfl | hxp
      · exact R.v0_int
      · exact ShellSites_subset_interior D (hp_shell x hxp)
    obtain ⟨_, _, hShell0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
    let edgeSet : Finset (Finset (Fin D.m)) :=
      (Finset.univ : Finset (Fin vs.length)).image fun i =>
        {vs[i.val]'i.isLt, vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))}
    let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
    -- Identify the two cycle edges incident to `R.v0`: `{v0, ring a}` and `{v0, ring b}`
    have hv0_cyc_iff (j : Fin R.k) :
        cyc (edgeOfAdjacent (R.ring_adj_v0 j)) = 1 ↔ j = a ∨ j = b := by
      have hmem_iff : ({R.v0, R.ring j} : Finset (Fin D.m)) ∈ edgeSet ↔ j = a ∨ j = b := by
        simp only [edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hiEq⟩
          have hv0_in : R.v0 ∈ ({vs[i.val]'i.isLt,
              vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega))} : Finset (Fin D.m)) := by
            rw [hiEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_in
          rcases hv0_in with h1 | h2
          · have hi0 : i.val = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj (a₁ := i) (a₂ := ⟨0, by omega⟩) h1.symm)
            have h1mod : (i.val + 1) % vs.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
            have hget0 : vs[i.val]'i.isLt = R.v0 := by simp [vs, hi0]
            have hget1 : vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = R.ring a := by
              simp only [h1mod, vs, List.getElem_cons_succ]; exact ha.symm
            rw [hget0, hget1] at hiEq
            have hm : R.ring j ∈ ({R.v0, R.ring a} : Finset (Fin D.m)) := by rw [hiEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact Or.inl (R.ring_inj (hm.resolve_left (R.ring_ne_v0 j)))
          · have hi_last : (i.val + 1) % vs.length = 0 := by
              have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
              exact congrArg Fin.val (hinj
                (a₁ := ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨0, by omega⟩) h2.symm)
            have hival : i.val = p.length := by
              have hilt := i.isLt
              by_cases hlt : i.val + 1 < vs.length
              · rw [Nat.mod_eq_of_lt hlt] at hi_last; omega
              · simp [vs] at hilt hlt; omega
            have hget0 : vs[i.val]'i.isLt = R.ring b := by
              have hlen_p : ∀ (l : List (Fin D.m)) (hl : 0 < l.length) (x : Fin D.m),
                  (x :: l)[l.length]'(by simp) = l[l.length - 1]'(by omega) := by
                intro l hl x; cases l with | nil => simp at hl | cons _ _ => simp
              have hlast : vs[p.length]'(by simp [vs]) = p[p.length - 1]'(by omega) :=
                hlen_p p (by omega) R.v0
              simp only [hival, hlast]; exact hb.symm
            have hget1 : vs[(i.val + 1) % vs.length]'(Nat.mod_lt _ (by omega)) = R.v0 := by
              simp only [hi_last, vs, List.getElem_cons_zero]
            rw [hget0, hget1] at hiEq
            have hm : R.ring j ∈ ({R.ring b, R.v0} : Finset (Fin D.m)) := by rw [hiEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            exact Or.inr (R.ring_inj (hm.resolve_right (R.ring_ne_v0 j)))
        · rintro (rfl | rfl)
          · refine ⟨⟨0, by omega⟩, ?_⟩
            have h1mod : (0 + 1) % vs.length = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [h1mod, vs, List.getElem_cons_zero, List.getElem_cons_succ, ha]
          · refine ⟨⟨p.length, by simp [vs]⟩, ?_⟩
            have h0mod : (p.length + 1) % vs.length = 0 := by simp [vs]
            have hlen_p : ∀ (l : List (Fin D.m)) (hl : 0 < l.length) (x : Fin D.m),
                (x :: l)[l.length]'(by simp) = l[l.length - 1]'(by omega) := by
              intro l hl x; cases l with | nil => simp at hl | cons _ _ => simp
            have hgetL : vs[p.length]'(by simp [vs]) = p[p.length - 1]'(by omega) :=
              hlen_p p (by omega) R.v0
            simp only [h0mod, hgetL, hb, vs, List.getElem_cons_zero, Finset.pair_comm]
      dsimp only [cyc, edgeOfAdjacent]
      by_cases hm : ({R.v0, R.ring j} : Finset (Fin D.m)) ∈ edgeSet
      · simp [hm, hmem_iff.mp hm]
      · simp [hm, mt hmem_iff.mpr hm]
    -- Every `R.ring j` with `j ≠ a ∧ j ≠ b` is untouched by `cyc`, hence `coeff (ringFaces j) = 0`
    -- and `coeff (ringFaces (ringPrev j)) = 0`.
    have huntouched (j : Fin R.k) (hja : j ≠ a) (hjb : j ≠ b) :
        coeff (R.ringFaces j).val = 0 ∧ coeff (R.ringFaces (ringPrev R.k_pos j)).val = 0 := by
      have hnot_vs : R.ring j ∉ vs := by
        simp only [vs, List.mem_cons, not_or]
        refine ⟨R.ring_ne_v0 j, fun hm => ?_⟩
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hm
        by_cases h0 : idx = 0
        · subst h0; exact hja (R.ring_inj (hget.symm.trans ha.symm))
        · by_cases hl : idx = p.length - 1
          · subst hl; exact hjb (R.ring_inj (hget.symm.trans hb.symm))
          · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
              (R.ring_mem_deepShell j) (hget ▸ hInt idx hidx (by omega) (by omega))
      have hzero_j : ∀ e : Edge D.center, R.ring j ∈ e.val → cyc e = 0 := by
        intro e hme
        by_contra hne
        exact hnot_vs (List.mem_toFinset.mp (hcycSub e hne hme))
      refine ⟨hShell0 (R.ring j) (R.ring_mem_shell j) hzero_j _ (by rw [R.ringFace_val j]; simp),
        hShell0 (R.ring j) (R.ring_mem_shell j) hzero_j _
          (by rw [R.ringFace_val (ringPrev R.k_pos j), finRotate_ringPrev R.k_pos j]; simp)⟩
    -- Look at the two faces adjacent across `{v0, ring a}`: `ringFaces (ringPrev a)` and `ringFaces a`.
    -- Both `finRotate a` and `ringPrev a` are distinct from `a` and `b`.
    have hnext_a_ne : finRotate R.k a ≠ a ∧ finRotate R.k a ≠ b :=
      ⟨finRotate_ne_self_of_two_le (by omega) a, hcon.1.symm⟩
    have hprev_a_ne : ringPrev R.k_pos a ≠ a ∧ ringPrev R.k_pos a ≠ b :=
      ⟨fun h => finRotate_ne_self_of_two_le (by omega) a
        (by conv_lhs => rw [← h]; exact finRotate_ringPrev R.k_pos a),
       fun h => hcon.2 (by rw [← h, finRotate_ringPrev R.k_pos a])⟩
    have hc1 : coeff (R.ringFaces a).val = 0 := by
      have h := (huntouched (finRotate R.k a) hnext_a_ne.1 hnext_a_ne.2).2
      rwa [ringPrev_finRotate R.k_pos a] at h
    have hc2 : coeff (R.ringFaces (ringPrev R.k_pos a)).val = 0 :=
      (huntouched (ringPrev R.k_pos a) hprev_a_ne.1 hprev_a_ne.2).1
    have hneF : (R.ringFaces (ringPrev R.k_pos a)).val ≠ (R.ringFaces a).val := by
      intro hEq
      exact hprev_a_ne.1 (R.ringFaces.injective (Subtype.ext hEq))
    have hadd := filling_pair_add D hfill hneF
      (e := edgeOfAdjacent (R.ring_adj_v0 a))
      (by rw [touch, edgeOfAdjacent, R.ringFace_val (ringPrev R.k_pos a),
            finRotate_ringPrev R.k_pos a]; simp [Finset.insert_subset_iff])
      (by rw [touch, edgeOfAdjacent, R.ringFace_val a]; simp [Finset.insert_subset_iff])
    have h1 : cyc (edgeOfAdjacent (R.ring_adj_v0 a)) = 1 := (hv0_cyc_iff a).mpr (Or.inl rfl)
    change coeff (R.ringFaces (ringPrev R.k_pos a)).val + coeff (R.ringFaces a).val =
      cyc (edgeOfAdjacent (R.ring_adj_v0 a)) at hadd
    rw [hc1, hc2, h1, add_zero] at hadd
    exact zero_ne_one hadd

/-- **Unconditional Step Opposite-Apex Capture**:
any simple path `p` (`3 ≤ p.length`, internal vertices in `pureShellSites D`)
between `R.ring j` and `R.ring (finRotate R.k j)` MUST contain `R.outerRingApex j`,
which therefore lies in `pureShellSites D`. -/
theorem pureShell_path_step_contains_outerRingApex
    {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D) (j : Fin R.k)
    (p : List (Fin D.m)) (hlen : 3 ≤ p.length) (hnodup : p.Nodup)
    (hEnds : ({p[0]'(by omega), p[p.length - 1]'(by omega)} : Finset (Fin D.m)) =
      {R.ring j, R.ring (finRotate R.k j)})
    (hInt : ∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D)
    (hAdj : ∀ i (hi : i + 1 < p.length),
      VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) :
    R.outerRingApex j ∈ p ∧ R.outerRingApex j ∈ pureShellSites D := by
  have h5 := R.hk5
  have hEnds_adj : VoronoiAdjacent D.center (p[p.length - 1]'(by omega)) (p[0]'(by omega)) := by
    have hne : p[p.length - 1]'(by omega) ≠ p[0]'(by omega) := by
      intro hEq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have := congrArg Fin.val (hinj (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq)
      dsimp only at this; omega
    have hm1 : p[p.length - 1]'(by omega) ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
      rw [← hEnds]; simp
    have hm2 : p[0]'(by omega) ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
      rw [← hEnds]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact (hne (h1.trans h2.symm)).elim
    · rw [h1, h2]; exact R.ring_adj_next j
    · rw [h1, h2]; exact (R.ring_adj_next j).symm
    · exact (hne (h1.trans h2.symm)).elim
  have hp_adj_cyc : ∀ i (hi : i < p.length),
      VoronoiAdjacent D.center (p[i]'hi) (p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases hl : i + 1 < p.length
    · have hmod : (i + 1) % p.length = i + 1 := Nat.mod_eq_of_lt hl
      have hget : p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[i + 1]'hl := by
        simp only [hmod]
      rw [hget]; exact hAdj i hl
    · have hi_eq : i = p.length - 1 := by omega
      have hmod : (i + 1) % p.length = 0 := by rw [show i + 1 = p.length by omega, Nat.mod_self]
      have hget1 : p[i]'hi = p[p.length - 1]'(by omega) := by simp only [hi_eq]
      have hget2 : p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
        simp only [hmod]
      rw [hget1, hget2]; exact hEnds_adj
  obtain ⟨coeff, hfill, hcyc1, hcycSub⟩ :=
    exists_filling_of_simple_cycle D p hlen hnodup hp_adj_cyc
  have hp_shell : ∀ x ∈ p, x ∈ ShellSites D := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h0 : i = 0
    · subst h0
      have hm : p[0]'(by omega) ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
        rw [← hEnds]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h <;> rw [h] <;> exact R.ring_mem_shell _
    · by_cases hl : i = p.length - 1
      · subst hl
        have hm : p[p.length - 1]'(by omega) ∈
            ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
          rw [← hEnds]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> rw [h] <;> exact R.ring_mem_shell _
      · exact (Finset.mem_filter.mp (hInt i hi (by omega) (by omega))).1
  let edgeSet : Finset (Finset (Fin D.m)) :=
    (Finset.univ : Finset (Fin p.length)).image fun i =>
      {p[i.val]'i.isLt, p[(i.val + 1) % p.length]'(Nat.mod_lt _ (by omega))}
  let cyc : Edge D.center → ZMod 2 := fun e => if e.val ∈ edgeSet then 1 else 0
  have hintCycle : ∀ e : Edge D.center, cyc e ≠ 0 → e.val ⊆ D.interiorSites := fun e hne x hx =>
    ShellSites_subset_interior D (hp_shell x (List.mem_toFinset.mp (hcycSub e hne hx)))
  obtain ⟨hBnd0, hIntConst, hShell0⟩ := interior_cycle_filling_no_untouched_shell D hfill hintCycle
  -- `R.ring (finRotate (finRotate j))` is untouched by `p` (since `R.k ≥ 5`)
  let j2 := finRotate R.k (finRotate R.k j)
  have hj2_not_p : R.ring j2 ∉ p := by
    intro hm
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
    by_cases h0 : i = 0
    · subst h0
      have hmem : R.ring j2 ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
        rw [← hEnds, hget]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact finRotate_two_ne_self_of_three_le (by omega) j (R.ring_inj h)
      · exact finRotate_ne_self_of_two_le (by omega) (finRotate R.k j) (R.ring_inj h)
    · by_cases hl : i = p.length - 1
      · subst hl
        have hmem : R.ring j2 ∈ ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) := by
          rw [← hEnds, hget]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact finRotate_two_ne_self_of_three_le (by omega) j (R.ring_inj h)
        · exact finRotate_ne_self_of_two_le (by omega) (finRotate R.k j) (R.ring_inj h)
      · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
          (R.ring_mem_deepShell j2) (hget ▸ hInt i hi (by omega) (by omega))
  have hc_next0 : coeff (R.ringFaces (finRotate R.k j)).val = 0 :=
    hShell0 (R.ring j2) (R.ring_mem_shell j2)
      (fun e hme => by by_contra hne; exact hj2_not_p (List.mem_toFinset.mp (hcycSub e hne hme)))
      _ (by rw [R.ringFace_val (finRotate R.k j)]; simp [j2])
  have hv0_not_p : R.v0 ∉ p := fun hm =>
    Finset.disjoint_left.mp (disjoint_shell_deep D) (hp_shell _ hm) R.v0_mem_deep
  have hc_j0 : coeff (R.ringFaces j).val = 0 := by
    rw [hIntConst R.v0 R.v0_int
      (fun e hme => by by_contra hne; exact hv0_not_p (List.mem_toFinset.mp (hcycSub e hne hme)))
      (R.ringFaces j).val (R.ringFaces (finRotate R.k j)).val
      (R.ringFaces j).property (R.ringFaces (finRotate R.k j)).property]
    exact hc_next0
  have hne_faces : (R.ringFaces j).val ≠ R.outerRingFace j := by
    intro hEq
    have hnd := (Finset.mem_filter.mp (R.outerRingFace_nonDeep j)).2
    exact Finset.disjoint_left.mp hnd (hEq ▸ (R.ringFaces j).property) R.v0_mem_deep
  have hcyc_edge : cyc (edgeOfAdjacent (R.ring_adj_next j)) = 1 := by
    have h1 := hcyc1 ⟨p.length - 1, by omega⟩
    have hmod : (p.length - 1 + 1) % p.length = 0 := by rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_self]
    have hpair : (edgeOfAdjacent (R.ring_adj_next j)).val =
        (edgeOfAdjacent (hp_adj_cyc (p.length - 1) (by omega))).val := by
      dsimp only [edgeOfAdjacent]
      simp only [hmod]
      rw [← hEnds, Finset.pair_comm]
    have heq : edgeOfAdjacent (R.ring_adj_next j) =
        edgeOfAdjacent (hp_adj_cyc (p.length - 1) (by omega)) := Subtype.ext hpair
    rw [heq]; exact h1
  have hadd := filling_pair_add D hfill hne_faces (e := edgeOfAdjacent (R.ring_adj_next j))
    (by rw [touch, edgeOfAdjacent, R.ringFace_val j]; simp)
    (by rw [touch, edgeOfAdjacent, R.outerRingFace_val j]; simp [Finset.insert_subset_iff])
  change coeff (R.ringFaces j).val + coeff (R.outerRingFace j) =
    cyc (edgeOfAdjacent (R.ring_adj_next j)) at hadd
  rw [hc_j0, zero_add, hcyc_edge] at hadd
  have hapPure : R.outerRingApex j ∈ pureShellSites D := by
    rcases R.outerRingApex_mem_boundary_or_pureShell j with hb | hp
    · exfalso
      have h0 := hBnd0 (R.outerRingFace j) (R.outerRingApex j) hb (R.outerRingApex_spec j).1
      rw [hadd] at h0; exact one_ne_zero h0
    · exact hp
  refine ⟨?_, hapPure⟩
  by_contra hnotIn
  have h0 := hShell0 (R.outerRingApex j) (Finset.mem_filter.mp hapPure).1
    (fun e hme => by by_contra hne; exact hnotIn (List.mem_toFinset.mp (hcycSub e hne hme)))
    (R.outerRingFace j) (R.outerRingApex_spec j).1
  rw [hadd] at h0
  exact one_ne_zero h0

/-- Under `CoreBlockCover D`, any nonempty `pureShellSites`-closed component
`C ⊆ pureShellSites D` has at least two neighbors in `deepShellSites D`. -/
theorem coreBlock_pureShell_component_two_ring_neighbors
    {D : RadialStrictVoronoiCover 30 radius} (hCore : CoreBlockCover D)
    {C : Finset (Fin D.m)} (hCne : C.Nonempty) (hCsub : C ⊆ pureShellSites D)
    (hClosed : ∀ x ∈ C, ∀ y ∈ pureShellSites D, VoronoiAdjacent D.center x y → y ∈ C) :
    2 ≤ ((C.biUnion (neighbors D.center)) ∩ deepShellSites D).card := by
  let E := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  obtain ⟨w, hwC⟩ := hCne
  have hwI : w ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]
    exact ShellSites_subset_interior D (Finset.mem_filter.mp (hCsub hwC)).1
  have hwInBlock : ⟨w, hwI⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCore.root := by
    rw [← mem_originalBlock, hCore.block_eq_interior, interiorSites_eq D]; exact hwI
  obtain ⟨hreach, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hwInBlock
  have hrootNotC : hCore.root.val ∉ C := fun hm =>
    Finset.disjoint_left.mp (disjoint_shell_deep D)
      (Finset.mem_filter.mp (hCsub hm)).1 hCore.root_deep
  have hstep_to_E : ∀ (y z : InteriorVertex D.center),
      y.val ∉ C → z.val ∈ C → adj D.center y z → y.val ∈ E := by
    intro y z hyNot hzC hadjYZ
    have hzPure := hCsub hzC
    have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
    have hyNotDeep : y.val ∉ DeepSites D := fun hyD =>
      (Finset.mem_filter.mp hzPure).2 y.val hyD hadjYZ.symm
    have hyShell : y.val ∈ ShellSites D := by
      rw [← shell_union_deep_eq_interior D] at hyI
      exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
    have hyNotPure : y.val ∉ pureShellSites D := fun hyP =>
      hyNot (hClosed z.val hzC y.val hyP hadjYZ.symm)
    have hyDS : y.val ∈ deepShellSites D := by
      rw [← (deepShellSites_union_pureShellSites D).1] at hyShell
      exact (Finset.mem_union.mp hyShell).resolve_right hyNotPure
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨z.val, hzC, mem_neighbors.mpr hadjYZ.symm⟩, hyDS⟩
  change 2 ≤ E.card
  by_contra hlt2
  by_cases h0 : E.card = 0
  · have hEempty : E = ∅ := Finset.card_eq_zero.mp h0
    have hnotC : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (adj D.center) hCore.root x → x.val ∉ C := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC
      | tail _ hadj ih =>
        intro hzC
        have := hstep_to_E _ _ ih hzC hadj
        rw [hEempty] at this; exact Finset.notMem_empty _ this
    exact hnotC ⟨w, hwI⟩ hreach hwC
  · have h1 : E.card = 1 := by omega
    obtain ⟨s, hsEq⟩ := Finset.card_eq_one.mp h1
    have hsDS : s ∈ deepShellSites D :=
      (Finset.mem_inter.mp (show s ∈ E by rw [hsEq]; simp)).2
    have hsI : s ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
      rw [← interiorSites_eq D]
      exact ShellSites_subset_interior D (Finset.mem_filter.mp hsDS).1
    let vs : InteriorVertex D.center := ⟨s, hsI⟩
    have hneRoot : vs ≠ hCore.root := fun hEq => by
      have hval : s = hCore.root.val := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hsDS).1
        (hval ▸ hCore.root_deep)
    have hneW : vs ≠ ⟨w, hwI⟩ := fun hEq => by
      have hval : s = w := congrArg Subtype.val hEq
      exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hsDS
        (hval ▸ hCsub hwC)
    have hav := havoid vs hneRoot hneW
    have hnotC : ∀ x : InteriorVertex D.center,
        Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) vs) hCore.root x →
        x.val ∉ C := by
      intro x hx
      induction hx with
      | refl => exact hrootNotC
      | tail _ hedge ih =>
        intro hzC
        have hyE := hstep_to_E _ _ ih hzC hedge.2.2
        rw [hsEq, Finset.mem_singleton] at hyE
        exact hedge.1 (Subtype.ext hyE)
    exact hnotC ⟨w, hwI⟩ hav.2.2 hwC

/-- Under `CoreBlockCover D`, every vertex of a double pocket has at least one
neighbor in `deepShellSites D`. -/
theorem coreBlock_doublePocket_each_has_ring_neighbor
    {D : RadialStrictVoronoiCover 30 radius} (hCore : CoreBlockCover D)
    {w1 w2 : Fin D.m} (hw1P : w1 ∈ pureShellSites D) (hw2P : w2 ∈ pureShellSites D)
    (hne : w1 ≠ w2) (hn1 : neighbors D.center w1 ∩ pureShellSites D = {w2}) :
    (neighbors D.center w1 ∩ deepShellSites D).Nonempty := by
  have hw1I : w1 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_filter.mp hw1P).1
  have hw2I : w2 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
    rw [← interiorSites_eq D]; exact ShellSites_subset_interior D (Finset.mem_filter.mp hw2P).1
  have hw1Block : ⟨w1, hw1I⟩ ∈ Combinatorics.RootBlock.block (adj D.center) hCore.root := by
    rw [← mem_originalBlock, hCore.block_eq_interior, interiorSites_eq D]; exact hw1I
  obtain ⟨_, havoid⟩ := (Combinatorics.RootBlock.mem_block (adj D.center)).mp hw1Block
  have hneRoot : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ hCore.root := fun hEq => by
    have hval : w2 = hCore.root.val := congrArg Subtype.val hEq
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp hw2P).1
      (hval ▸ hCore.root_deep)
  have hne12 : (⟨w2, hw2I⟩ : InteriorVertex D.center) ≠ ⟨w1, hw1I⟩ := fun hEq =>
    hne (congrArg Subtype.val hEq).symm
  have hav := havoid ⟨w2, hw2I⟩ hneRoot hne12
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hnotW1 : ∀ x : InteriorVertex D.center,
      Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (adj D.center) ⟨w2, hw2I⟩)
        hCore.root x → x.val ≠ w1 := by
    intro x hx
    induction hx with
    | refl =>
      exact fun hEq => Finset.disjoint_left.mp (disjoint_shell_deep D)
        (Finset.mem_filter.mp hw1P).1 (hEq ▸ hCore.root_deep)
    | @tail y z _ hedge ih =>
      intro hzW1
      have hyI : y.val ∈ D.interiorSites := by rw [interiorSites_eq D]; exact y.property
      have hyAdj : VoronoiAdjacent D.center w1 y.val := hzW1 ▸ hedge.2.2.symm
      have hyNotDeep : y.val ∉ DeepSites D := fun hyD => (Finset.mem_filter.mp hw1P).2 y.val hyD hyAdj
      have hyShell : y.val ∈ ShellSites D := by
        rw [← shell_union_deep_eq_interior D] at hyI
        exact (Finset.mem_union.mp hyI).resolve_right hyNotDeep
      rw [← (deepShellSites_union_pureShellSites D).1] at hyShell
      rcases Finset.mem_union.mp hyShell with hyDS | hyP
      · have hm : y.val ∈ neighbors D.center w1 ∩ deepShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyDS⟩
        rw [hEmpty] at hm; exact Finset.notMem_empty _ hm
      · have hm : y.val ∈ neighbors D.center w1 ∩ pureShellSites D :=
          Finset.mem_inter.mpr ⟨mem_neighbors.mpr hyAdj, hyP⟩
        rw [hn1, Finset.mem_singleton] at hm
        exact hedge.1 (Subtype.ext hm)
  exact hnotW1 ⟨w1, hw1I⟩ hav.2.2 rfl

/-- Every `w ∈ singlePocketSites D` attaches to a unique inner-ring step `j: Fin R.k`,
with `neighbors D.center w ∩ deepShellSites D = {R.ring j, R.ring (finRotate R.k j)}`
and `R.outerRingApex j = w`. -/
theorem singlePocket_attaches_to_unique_ring_step
    {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D) (hCore : CoreBlockCover D)
    {w : Fin D.m} (hw : w ∈ singlePocketSites D) :
    ∃ j : Fin R.k,
      neighbors D.center w ∩ deepShellSites D = {R.ring j, R.ring (finRotate R.k j)} ∧
      R.outerRingApex j = w := by
  have hwP : w ∈ pureShellSites D := (Finset.mem_filter.mp hw).1
  have hnoP : ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center w t := (Finset.mem_filter.mp hw).2
  let E := neighbors D.center w ∩ deepShellSites D
  have hge2 : 2 ≤ E.card := by
    have h := coreBlock_pureShell_component_two_ring_neighbors hCore (Finset.singleton_nonempty w)
      (Finset.singleton_subset_iff.mpr hwP) (fun x hx y hy hadj => by
        rw [Finset.mem_singleton.mp hx] at hadj; exact (hnoP y hy hadj).elim)
    simpa [E] using h
  have hClique : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → RingConsecutive R x y := by
    intro x hx y hy hxy
    have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hx).1).symm
    have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hy).1
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    exact no_pureShell_path_between_nonconsecutive_ring R [x, w, y] (by simp) hnd
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
      (fun i hi => by
        simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hxw
        · exact hwy)
  have hle2 : E.card ≤ 2 := ring_consecutive_clique_card_le_two R Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ E := by rw [hEqXY]; simp
  have hyE : y ∈ E := by rw [hEqXY]; simp
  obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
  have hxw : VoronoiAdjacent D.center x w := (mem_neighbors.mp (Finset.mem_inter.mp hxE).1).symm
  have hwy : VoronoiAdjacent D.center w y := mem_neighbors.mp (Finset.mem_inter.mp hyE).1
  have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
  have hpa := pureShell_path_step_contains_outerRingApex R j [x, w, y] le_rfl hnd
    (by simpa using hj)
    (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
    (fun i hi => by
      simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact hxw
      · exact hwy)
  have hapEq : R.outerRingApex j = w := by
    have hm := hpa.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
    · exact h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
  exact ⟨j, hEqXY.trans hj, hapEq⟩

/-- Every double pocket edge `{w1, w2} ∈ doublePocketEdges D` attaches to a unique
inner-ring step `j: Fin R.k`, contains `b:= R.outerRingApex j`, and its partner
`a ∈ pureShellSites D` is adjacent to exactly ONE endpoint of `(ring j, ring (j+1))`
(`c2L` at `ring j` or `c2R` at `ring (j+1)`), forming a second `SSS` face. -/
theorem doublePocket_attaches_to_unique_ring_step
    {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D) (hCore : CoreBlockCover D)
    {e : Finset (Fin D.m)} (he : e ∈ doublePocketEdges D) :
    ∃ j : Fin R.k, ∃ a ∈ pureShellSites D,
      let b := R.outerRingApex j
      e = {a, b} ∧ a ≠ b ∧
      VoronoiAdjacent D.center a b ∧
      ((neighbors D.center a ∩ deepShellSites D = {R.ring j} ∧
        ∃ f2 : D.Face, f2.val = {R.ring j, b, a}) ∨
       (neighbors D.center a ∩ deepShellSites D = {R.ring (finRotate R.k j)} ∧
        ∃ f2 : D.Face, f2.val = {R.ring (finRotate R.k j), b, a})) := by
  obtain ⟨heEdge, w1, w2, hw1P, hw2P, hw12, rfl, hn1, hn2⟩ := Finset.mem_filter.mp he
  have hadj12 : VoronoiAdjacent D.center w1 w2 := (pair_mem_voronoiEdges_iff D.center w1 w2).mp heEdge
  let C : Finset (Fin D.m) := {w1, w2}
  let E1 := neighbors D.center w1 ∩ deepShellSites D
  let E2 := neighbors D.center w2 ∩ deepShellSites D
  let E := (C.biUnion (neighbors D.center)) ∩ deepShellSites D
  have hE_eq : E = E1 ∪ E2 := by ext x; simp [E, E1, E2, C]; tauto
  have hClosed : ∀ z ∈ C, ∀ y ∈ pureShellSites D, VoronoiAdjacent D.center z y → y ∈ C := by
    intro z hz y hy hadj
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with h1 | h2
    · have hm : y ∈ neighbors D.center w1 ∩ pureShellSites D :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h1 ▸ hadj), hy⟩
      rw [hn1, Finset.mem_singleton] at hm; exact Or.inr hm
    · have hm : y ∈ neighbors D.center w2 ∩ pureShellSites D :=
        Finset.mem_inter.mpr ⟨mem_neighbors.mpr (h2 ▸ hadj), hy⟩
      rw [hn2, Finset.mem_singleton] at hm; exact Or.inl hm
  have hge2 : 2 ≤ E.card :=
    coreBlock_pureShell_component_two_ring_neighbors hCore ⟨w1, by simp [C]⟩
      (by intro x hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      hClosed
  have hClique : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → RingConsecutive R x y := by
    intro x hx y hy hxy
    rw [hE_eq] at hx hy
    have h3path (w : Fin D.m) (hwP : w ∈ pureShellSites D)
        (hxw : VoronoiAdjacent D.center x w) (hwy : VoronoiAdjacent D.center w y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : RingConsecutive R x y := by
      have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
      exact no_pureShell_path_between_nonconsecutive_ring R [x, w, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hwP)
        (fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · exact hxw
          · exact hwy)
    have h4path (u v : Fin D.m) (huP : u ∈ pureShellSites D) (hvP : v ∈ pureShellSites D)
        (huv : VoronoiAdjacent D.center u v)
        (hxu : VoronoiAdjacent D.center x u) (hvy : VoronoiAdjacent D.center v y)
        (hxD : x ∈ deepShellSites D) (hyD : y ∈ deepShellSites D) : RingConsecutive R x y := by
      have hxv : x ≠ v := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hxD (h ▸ hvP)
      have huy : u ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 hyD (h ▸ huP)
      have hnd : ([x, u, v, y] : List (Fin D.m)).Nodup := by simp [hxy, hxu.1, hxv, huv.1, huy, hvy.1]
      exact no_pureShell_path_between_nonconsecutive_ring R [x, u, v, y] (by simp) hnd hxD hyD
        (fun i hi h0 hl => by
          simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · exact huP
          · exact hvP)
        (fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact hxu
          · exact huv
          · exact hvy)
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact h3path w1 hw1P (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1)
        (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy1).2
    · exact h4path w1 w2 hw1P hw2P hadj12 (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1)
        (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hy2).2
    · exact h4path w2 w1 hw2P hw1P hadj12.symm (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy1).1)
        (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy1).2
    · exact h3path w2 hw2P (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
        (mem_neighbors.mp (Finset.mem_inter.mp hy2).1)
        (Finset.mem_inter.mp hx2).2 (Finset.mem_inter.mp hy2).2
  have hle2 : E.card ≤ 2 := ring_consecutive_clique_card_le_two R Finset.inter_subset_right hClique
  obtain ⟨x, y, hxy, hEqXY⟩ := Finset.card_eq_two.mp (le_antisymm hle2 hge2)
  have hxE : x ∈ E := by rw [hEqXY]; simp
  have hyE : y ∈ E := by rw [hEqXY]; simp
  obtain ⟨j, hj⟩ := hClique x hxE y hyE hxy
  have hpath_xy : ∃ (p : List (Fin D.m)) (hplen : 3 ≤ p.length), p.Nodup ∧
      p[0]'(by omega) = x ∧ p[p.length - 1]'(by omega) = y ∧
      (∀ z ∈ p, z = x ∨ z = y ∨ z = w1 ∨ z = w2) ∧
      (∀ i (hi : i < p.length), 0 < i → i < p.length - 1 → p[i]'hi ∈ pureShellSites D) ∧
      (∀ i (hi : i + 1 < p.length), VoronoiAdjacent D.center (p[i]'(by omega)) (p[i + 1]'hi)) := by
    rw [hE_eq] at hxE hyE
    rcases Finset.mem_union.mp hxE with hx1 | hx2 <;> rcases Finset.mem_union.mp hyE with hy1 | hy2
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
      refine ⟨[x, w1, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hw1P,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx1).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
      have hx2' : x ≠ w2 := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hx1).2 (h ▸ hw2P)
      have h1y : w1 ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hy2).2 (h ▸ hw1P)
      refine ⟨[x, w1, w2, y], by simp, by simp [hxy, hxw.1, hx2', hadj12.1, h1y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> assumption⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy1).1
      have hx1' : x ≠ w1 := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hx2).2 (h ▸ hw1P)
      have h2y : w2 ≠ y := fun h => Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hy1).2 (h ▸ hw2P)
      refine ⟨[x, w2, w1, y], by simp, by simp [hxy, hxw.1, hx1', hadj12.1.symm, h2y, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by simp at hi hl; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> assumption,
        fun i hi => by
          simp at hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · exact hxw
          · exact hadj12.symm
          · exact hwy⟩
    · have hxw := (mem_neighbors.mp (Finset.mem_inter.mp hx2).1).symm
      have hwy := mem_neighbors.mp (Finset.mem_inter.mp hy2).1
      refine ⟨[x, w2, y], by simp, by simp [hxy, hxw.1, hwy.1], rfl, rfl,
        fun z hz => by simp at hz; tauto,
        fun i hi h0 hl => by
          have hi1 : i = 1 := by simp at hi hl; omega
          subst hi1; exact hw2P,
        fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption⟩
  obtain ⟨p, hplen, hpnd, hp0, hpEnd, hpVerts, hpInt, hpAdj⟩ := hpath_xy
  have hpa := pureShell_path_step_contains_outerRingApex R j p hplen hpnd
    (by rw [hp0, hpEnd]; exact hj) hpInt hpAdj
  set b := R.outerRingApex j
  have hbIn : b ∈ ({w1, w2} : Finset (Fin D.m)) := by
    rcases hpVerts _ hpa.1 with h | h | h | h
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hxE).2 (h ▸ hpa.2)).elim
    · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (Finset.mem_inter.mp hyE).2 (h ▸ hpa.2)).elim
    · simp [h]
    · simp [h]
  have hE1_ne := coreBlock_doublePocket_each_has_ring_neighbor hCore hw1P hw2P hw12 hn1
  have hE2_ne := coreBlock_doublePocket_each_has_ring_neighbor hCore hw2P hw1P hw12.symm hn2
  have hE_uv : E = {R.ring j, R.ring (finRotate R.k j)} := hEqXY.trans hj
  have hsubUV (z : Fin D.m) (hz : z = w1 ∨ z = w2) :
      neighbors D.center z ∩ deepShellSites D ⊆ {R.ring j, R.ring (finRotate R.k j)} := by
    rw [← hE_uv, hE_eq]
    rcases hz with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hpair_a : ∃ a ∈ pureShellSites D, ({w1, w2} : Finset (Fin D.m)) = {a, b} ∧
      a ≠ b ∧ VoronoiAdjacent D.center a b ∧
      (neighbors D.center a ∩ deepShellSites D).Nonempty ∧
      neighbors D.center a ∩ deepShellSites D ⊆ {R.ring j, R.ring (finRotate R.k j)} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbIn
    rcases hbIn with hb1 | hb2
    · exact ⟨w2, hw2P, by rw [hb1, Finset.pair_comm], hw12.symm.trans_eq hb1.symm,
        hb1 ▸ hadj12.symm, hE2_ne, hsubUV w2 (Or.inr rfl)⟩
    · exact ⟨w1, hw1P, by rw [hb2], hw12.trans_eq hb2.symm,
        hb2 ▸ hadj12, hE1_ne, hsubUV w1 (Or.inl rfl)⟩
  obtain ⟨a, haP, hEqPair, hab, hadjAB, hEaNe, hEaSub⟩ := hpair_a
  let uL := R.ring j
  let uR := R.ring (finRotate R.k j)
  have huv : uL ≠ uR :=
    R.ring_inj.ne (finRotate_ne_self_of_two_le (by have := R.hk5; omega) j).symm
  have hnotBoth : ¬ (uL ∈ neighbors D.center a ∩ deepShellSites D ∧
      uR ∈ neighbors D.center a ∩ deepShellSites D) := by
    rintro ⟨huL, huR⟩
    obtain ⟨f3, hf3Val⟩ := three_cycle_is_face D (R.ring_adj_next j)
      (mem_neighbors.mp (Finset.mem_inter.mp huR).1).symm
      (mem_neighbors.mp (Finset.mem_inter.mp huL).1)
    have hne3Opp : f3 ≠ R.outerRingFace j := by
      intro hEq
      have hm : a ∈ ({b, uR, uL} : Finset (Fin D.m)) := by
        rw [← R.outerRingFace_val j, ← hEq, hf3Val]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact hab h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huR).1).1 h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huL).1).1 h
    have hne3Ring : f3 ≠ (R.ringFaces j).val := by
      intro hEq
      have hm : a ∈ ({R.v0, uL, uR} : Finset (Fin D.m)) := by
        rw [← R.ringFace_val j, ← hEq, hf3Val]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (Finset.mem_filter.mp haP).1 (h ▸ R.v0_mem_deep)
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huL).1).1 h
      · exact (mem_neighbors.mp (Finset.mem_inter.mp huR).1).1 h
    have hneRingOpp : (R.ringFaces j).val ≠ R.outerRingFace j := by
      intro hEq
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (R.outerRingFace_nonDeep j)).2
        (hEq ▸ (R.ringFaces j).property) R.v0_mem_deep
    have hle2 := pair_card_le_two D.normalizedCover (Finset.univ : Finset (Fin D.m)) huv
    have hmemP (f : D.Face) (h1 : uL ∈ f.val) (h2 : uR ∈ f.val) :
        f ∈ pairFaces D.center Finset.univ uL uR :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ f, Finset.subset_univ _⟩, h1, h2⟩
    have hsub3 : ({(R.ringFaces j).val, R.outerRingFace j, f3} : Finset D.Face) ⊆
        pairFaces D.center Finset.univ uL uR := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact hmemP _ (by rw [R.ringFace_val j]; simp [uL]) (by rw [R.ringFace_val j]; simp [uR])
      · exact hmemP _ (by rw [R.outerRingFace_val j]; simp [uL]) (by rw [R.outerRingFace_val j]; simp [uR])
      · exact hmemP _ (by rw [hf3Val]; simp [uL]) (by rw [hf3Val]; simp [uR])
    have hc3 : ({(R.ringFaces j).val, R.outerRingFace j, f3} : Finset D.Face).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3Opp.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneRingOpp, hne3Ring.symm⟩
    have := (Finset.card_le_card hsub3).trans hle2
    omega
  obtain ⟨z0, hz0⟩ := hEaNe
  have hz0UV := hEaSub hz0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz0UV
  refine ⟨j, a, haP, hEqPair, hab, hadjAB, ?_⟩
  have hsp := R.outerRingApex_spec j
  rcases hz0UV with hz0Eq | hz0Eq
  · rw [hz0Eq] at hz0
    left
    have heqL : neighbors D.center a ∩ deepShellSites D = {uL} := by
      ext t; simp only [Finset.mem_singleton]
      constructor
      · intro ht
        have htUV := hEaSub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
        exact htUV.resolve_right fun htR => hnotBoth ⟨hz0, by dsimp only [uR]; rwa [← htR]⟩
      · rintro rfl; exact hz0
    have hadjLb : VoronoiAdjacent D.center uL b :=
      adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.1 hsp.2.2.1 hsp.1
    obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjLb hadjAB.symm
      (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
    exact ⟨heqL, f2, hf2⟩
  · rw [hz0Eq] at hz0
    right
    have heqR : neighbors D.center a ∩ deepShellSites D = {uR} := by
      ext t; simp only [Finset.mem_singleton]
      constructor
      · intro ht
        have htUV := hEaSub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at htUV
        exact htUV.resolve_left fun htL => hnotBoth ⟨by dsimp only [uL]; rwa [← htL], hz0⟩
      · rintro rfl; exact hz0
    have hadjRb : VoronoiAdjacent D.center uR b :=
      adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.2.1 hsp.2.1 hsp.1
    obtain ⟨f2, hf2⟩ := three_cycle_is_face D hadjRb hadjAB.symm
      (mem_neighbors.mp (Finset.mem_inter.mp hz0).1)
    exact ⟨heqR, f2, hf2⟩

/-- Outer ring apices lying in `pureShellSites D` are pairwise distinct across `Fin R.k`. -/
theorem outerRingApex_distinct_on_pureShell {D : RadialStrictVoronoiCover 30 radius}
    (R : D1InnerRing D) {j₁ j₂ : Fin R.k}
    (hp : R.outerRingApex j₁ ∈ pureShellSites D)
    (heq : R.outerRingApex j₁ = R.outerRingApex j₂) : j₁ = j₂ := by
  have h5 := R.hk5
  set w := R.outerRingApex j₁
  have hsp1 := R.outerRingApex_spec j₁
  have hsp2 := R.outerRingApex_spec j₂
  let u1 := R.ring j₁; let v1 := R.ring (finRotate R.k j₁)
  let u2 := R.ring j₂; let v2 := R.ring (finRotate R.k j₂)
  let T : Finset (Fin D.m) := {u1, v1, u2, v2}
  have hTsub : T ⊆ deepShellSites D := by
    intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact R.ring_mem_deepShell _
  have hTadj (z : Fin D.m) (hz : z ∈ T) : VoronoiAdjacent D.center z w := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact adjacent_of_face D (R.outerRingFace j₁) hsp1.2.2.2.2.1 hsp1.2.2.1 hsp1.1
    · exact adjacent_of_face D (R.outerRingFace j₁) hsp1.2.2.2.2.2.1 hsp1.2.1 hsp1.1
    · exact adjacent_of_face D (R.outerRingFace j₂) (heq ▸ hsp2.2.2.2.2.1) hsp2.2.2.1 (heq ▸ hsp2.1)
    · exact adjacent_of_face D (R.outerRingFace j₂) (heq ▸ hsp2.2.2.2.2.2.1) hsp2.2.1 (heq ▸ hsp2.1)
  have hle2 := ring_consecutive_clique_card_le_two R hTsub fun x hx y hy hxy => by
    have hxw := hTadj x hx
    have hwy := (hTadj y hy).symm
    have hnd : ([x, w, y] : List (Fin D.m)).Nodup := by simp [hxy, hxw.1, hwy.1]
    exact no_pureShell_path_between_nonconsecutive_ring R [x, w, y] (by simp) hnd
      (hTsub hx) (hTsub hy)
      (fun i hi h0 hl => by
        have hi1 : i = 1 := by simp at hi hl; omega
        subst hi1; exact hp)
      (fun i hi => by simp at hi; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption)
  have h12 : u1 ≠ v1 := R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j₁).symm
  have h34 : u2 ≠ v2 := R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j₂).symm
  have hsub1 : ({u1, v1} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
  have hsub2 : ({u2, v2} : Finset (Fin D.m)) ⊆ T := by intro z hz; simp [T] at hz ⊢; tauto
  have hT1 : ({u1, v1} : Finset (Fin D.m)) = T :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_pair h12]; exact hle2)
  have hpair : ({u1, v1} : Finset (Fin D.m)) = {u2, v2} :=
    (Finset.eq_of_subset_of_card_le (hT1 ▸ hsub2) (by rw [Finset.card_pair h34, Finset.card_pair h12])).symm
  exact ring_step_unique_of_pair R hpair

/-! ## Section 3: Unconditional Construction of `D1PocketDecomposition D` -/

theorem triangle_directedEdges_of_val_and_not_edge {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {f : D.Face} {x y z : Fin D.m}
    (_hxy : x ≠ y) (_hyz : y ≠ z) (_hxz : x ≠ z)
    (hval : f.val = {x, y, z})
    (hnot : (x, y) ∉ directedEdges (positiveTriangle f)) :
    directedEdges (positiveTriangle f) = {(y, x), (x, z), (z, y)} := by
  let t := positiveTriangle f
  change directedEdges t = _
  change (x, y) ∉ directedEdges t at hnot
  have hv := positiveTriangle_valid D.normalizedCover f
  have hvs : ({t.a, t.b, t.c} : Finset (Fin D.m)) = {x, y, z} := by
    have h := positiveTriangle_vertices f
    rw [hval] at h
    simpa [t, DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices] using h
  have hmem (u : Fin D.m) (hu : u ∈ ({t.a, t.b, t.c} : Finset (Fin D.m))) :
      u = x ∨ u = y ∨ u = z := by
    rw [hvs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  have ha := hmem t.a (by simp)
  have hb := hmem t.b (by simp)
  have hc := hmem t.c (by simp)
  have hab : t.a ≠ t.b := hv.1.1
  have hbc : t.b ≠ t.c := hv.2.1.1
  have hca : t.c ≠ t.a := hv.2.2.1
  have hdir : directedEdges t = {(t.a, t.b), (t.b, t.c), (t.c, t.a)} := rfl
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
  all_goals first
    | exact (hab (ha.trans hb.symm)).elim
    | exact (hbc (hb.trans hc.symm)).elim
    | exact (hca (hc.trans ha.symm)).elim
    | (rw [hdir, ha, hb, hc]; done)
    | (rw [hdir, ha, hb, hc]; ext e; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    | (exfalso; exact hnot (by rw [hdir, ha, hb, hc]; simp))

theorem face_val_eq_of_directedEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {f : D.Face} {x y z : Fin D.m}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hdir : directedEdges (positiveTriangle f) = {(x, y), (y, z), (z, x)}) :
    f.val = {x, y, z} := by
  have h1 : x ∈ f.val ∧ y ∈ f.val := by
    obtain ⟨_, _, hx, hy, _⟩ := directed_edge_owners D.normalizedCover f (a := x) (b := y) (by rw [hdir]; simp)
    exact ⟨hx, hy⟩
  have h2 : z ∈ f.val := by
    obtain ⟨_, _, _, hz, _⟩ := directed_edge_owners D.normalizedCover f (a := y) (b := z) (by rw [hdir]; simp)
    exact hz
  exact face_vertices_of_three D.normalizedCover f hxy hxz hyz h1.1 h1.2 h2

theorem mem_rim_of_centralFaces {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {x y : Fin D.m}
    (hf : ∃ f ∈ centralFaces D, (x, y) ∈ directedEdges (positiveTriangle f))
    (hnoRev : ∀ g ∈ centralFaces D, (y, x) ∉ directedEdges (positiveTriangle g)) :
    (x, y) ∈ rim D.center D.interiorSites := by
  unfold rim DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges
    DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges
  rw [Finset.mem_filter]
  constructor
  · rw [Finset.mem_biUnion]
    obtain ⟨f, hfC, hfe⟩ := hf
    exact ⟨f, hfC, hfe⟩
  · rw [Finset.mem_biUnion]
    rintro ⟨g, hgC, hge⟩
    exact hnoRev g hgC hge

theorem ssoFaces_eq_patch_ssoFaces (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hCore : CoreBlockCover D)
    (P : Data D.center D.interiorSites) (hClean : oooBoundaryEdges D = ∅) :
    ssoFaces D = DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces P := by
  have hpart := clean_face_partition D hT hCore P hClean
  have hsub : DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces P ⊆ ssoFaces D := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    have h1 : P.vertex i ∈ ShellSites D := (Finset.mem_inter.mp (P.vertex_mem i)).2
    have h2 : P.vertex (finRotate P.size i) ∈ ShellSites D :=
      (Finset.mem_inter.mp (P.vertex_mem (finRotate P.size i))).2
    have h3 : P.support i ∈ BoundarySites D := P.support_outer i
    have hnd : P.outsideFace i ∈ nonDeepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.disjoint_left]
      intro v hv hdeep
      rw [P.outside_vertices i] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) h1 hdeep
      · exact Finset.disjoint_left.mp (disjoint_shell_deep D) h2 hdeep
      · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) h3 hdeep
    have hcard1 : ((P.outsideFace i).val ∩ BoundarySites D).card = 1 := by
      have heq : (P.outsideFace i).val ∩ BoundarySites D = {P.support i} := by
        rw [P.outside_vertices i]
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hb⟩
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hb h1).elim
          · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) hb h2).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h3⟩
      rw [heq, Finset.card_singleton]
    exact Finset.mem_filter.mpr ⟨hnd, hcard1⟩
  refine Finset.Subset.antisymm ?_ hsub
  intro f hf
  have h1 : (f.val ∩ BoundarySites D).card = 1 := (Finset.mem_filter.mp hf).2
  have huniv : f ∈ centralFaces D ∪ DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces P ∪
      DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.sooFacesClean D := by
    rw [hpart.2.2.2]; exact Finset.mem_univ f
  simp only [Finset.mem_union] at huniv
  rcases huniv with (hcf | hsso) | hsoo
  · exfalso
    have h0 : f.val ∩ BoundarySites D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact (mem_interiorSites_iff D v).mp ((Finset.mem_filter.mp hcf).2 (Finset.mem_inter.mp hv).1)
        (Finset.mem_inter.mp hv).2
    rw [h0, Finset.card_empty] at h1; omega
  · exact hsso
  · exfalso
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hsoo
    have h7 : 7 ≤ D.boundary.count := seven_le_boundary D
    have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
      D.boundary.neighbor_labels_ne (by omega) k
    have hsub2 : ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) ⊆
        (boundaryEdgeFace D k).val ∩ BoundarySites D := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_left D k, D.boundary.owner_boundary k⟩
      · exact Finset.mem_inter.mpr ⟨boundaryEdgeFace_mem_right D k, D.boundary.owner_boundary _⟩
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_pair hne] at hc2
    omega

theorem centralFaces_eq_deep_union_sss (D : RadialStrictVoronoiCover 30 radius)
    (R : D1InnerRing D) :
    Disjoint (deepFaces D) (sssFaces D) ∧
    centralFaces D = deepFaces D ∪ sssFaces D := by
  have hdisj : Disjoint (deepFaces D) (sssFaces D) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    have hnd := (Finset.mem_filter.mp h2).1
    simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 hnd
    exact h1 hnd
  refine ⟨hdisj, ?_⟩
  ext f
  simp only [centralFaces, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsub
    by_cases hD : Disjoint f.val (DeepSites D)
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, ?_⟩
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact (mem_interiorSites_iff D v).mp (hsub (Finset.mem_inter.mp hv).1)
        (Finset.mem_inter.mp hv).2
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩
  · rintro (hdeep | hsss)
    · rw [R.deepFaces_eq_ringFaces] at hdeep
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hdeep
      intro v hv
      rw [R.ringFace_val j] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact R.v0_int
      · exact ShellSites_subset_interior D (R.ring_mem_shell j)
      · exact ShellSites_subset_interior D (R.ring_mem_shell (finRotate R.k j))
    · intro v hv
      have h0 : f.val ∩ BoundarySites D = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hsss).2
      rw [mem_interiorSites_iff D v]
      intro hb
      exact Finset.notMem_empty v (h0 ▸ Finset.mem_inter.mpr ⟨hv, hb⟩)

inductive D1RawStep (D : RadialStrictVoronoiCover 30 radius) where
  | c0 (o : Fin D.B)
  | c1 (t : Fin D.m)
  | c2L (a b : Fin D.m) (fSSS2 : D.Face)
  | c2R (a b : Fin D.m) (fSSS2 : D.Face)

def D1RawStep.pocketSites {D : RadialStrictVoronoiCover 30 radius} :
    D1RawStep D → Finset (Fin D.m)
  | .c0 _ => ∅
  | .c1 t => {t}
  | .c2L a b _ => {a, b}
  | .c2R a b _ => {a, b}

def D1RawStep.sssSet {D : RadialStrictVoronoiCover 30 radius}
    (fOut : D.Face) : D1RawStep D → Finset D.Face
  | .c0 _ => ∅
  | .c1 _ => {fOut}
  | .c2L _ _ f2 => {fOut, f2}
  | .c2R _ _ f2 => {fOut, f2}

theorem outerRingApex_mem_doublePocket_unique_partner
    {D : RadialStrictVoronoiCover 30 radius} (R : D1InnerRing D) (hCore : CoreBlockCover D)
    (j : Fin R.k) (hbD : R.outerRingApex j ∈ doublePocketSites D) :
    ∃ a ∈ pureShellSites D,
      let b := R.outerRingApex j
      let uL := R.ring j
      let uR := R.ring (finRotate R.k j)
      {a, b} ∈ doublePocketEdges D ∧ a ≠ b ∧
      neighbors D.center a ∩ pureShellSites D = {b} ∧
      ((neighbors D.center a ∩ deepShellSites D = {uL} ∧
        ∃ f2 : D.Face, f2.val = {uL, b, a} ∧ f2 ≠ R.outerRingFace j ∧
          directedEdges (positiveTriangle f2) = {(b, uL), (uL, a), (a, b)}) ∨
       (neighbors D.center a ∩ deepShellSites D = {uR} ∧
        ∃ f2 : D.Face, f2.val = {uR, b, a} ∧ f2 ≠ R.outerRingFace j ∧
          directedEdges (positiveTriangle f2) = {(uR, b), (b, a), (a, uR)})) := by
  have h5 := R.hk5
  set b := R.outerRingApex j
  set uL := R.ring j
  set uR := R.ring (finRotate R.k j)
  obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp hbD
  obtain ⟨j', a, haP, hEqPair, hab', _, hLR⟩ :=
    doublePocket_attaches_to_unique_ring_step R hCore he
  have hsp := R.outerRingApex_spec j
  have huv : uL ≠ uR := R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
  have hb_two : 2 ≤ (neighbors D.center b ∩ deepShellSites D).card := by
    have hsub : ({uL, uR} : Finset (Fin D.m)) ⊆ neighbors D.center b ∩ deepShellSites D := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨mem_neighbors.mpr (adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.1.symm
            hsp.1 hsp.2.2.1), R.ring_mem_deepShell j⟩
      · exact Finset.mem_inter.mpr
          ⟨mem_neighbors.mpr (adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.2.1.symm
            hsp.1 hsp.2.1), R.ring_mem_deepShell (finRotate R.k j)⟩
    calc 2 = ({uL, uR} : Finset (Fin D.m)).card := (Finset.card_pair huv).symm
      _ ≤ _ := Finset.card_le_card hsub
  have ha_one : (neighbors D.center a ∩ deepShellSites D).card = 1 := by
    rcases hLR with ⟨hL, _⟩ | ⟨hR', _⟩
    · rw [hL, Finset.card_singleton]
    · rw [hR', Finset.card_singleton]
  have hb_ne_a : b ≠ a := fun hEq => by rw [hEq] at hb_two; omega
  have hb_eq_b' : b = R.outerRingApex j' := by
    simp only [id] at hbe
    rw [hEqPair, Finset.mem_insert, Finset.mem_singleton] at hbe
    exact hbe.resolve_left hb_ne_a
  have hj_eq : j = j' :=
    outerRingApex_distinct_on_pureShell R (doublePocketSites_subset_pure D hbD) hb_eq_b'
  subst hj_eq
  have heEq : e = {a, b} := hEqPair
  have heMem : ({a, b} : Finset (Fin D.m)) ∈ doublePocketEdges D := heEq ▸ he
  have hnaP : neighbors D.center a ∩ pureShellSites D = {b} := by
    obtain ⟨_, s1, s2, _, _, _, hsEq, hn1, hn2⟩ := Finset.mem_filter.mp heMem
    have haIn : a ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hsEq]; simp
    have hbIn : b ∈ ({s1, s2} : Finset (Fin D.m)) := by rw [← hsEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at haIn hbIn
    rcases haIn with rfl | rfl
    · have hbs2 : b = s2 := hbIn.resolve_left hb_ne_a
      rwa [hbs2]
    · have hbs1 : b = s1 := hbIn.resolve_right hb_ne_a
      rwa [hbs1]
  have ha_ne_uL : a ≠ uL := fun h =>
    Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (R.ring_mem_deepShell j)
      (by dsimp only [uL] at h; rw [← h]; exact haP)
  have ha_ne_uR : a ≠ uR := fun h =>
    Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
      (R.ring_mem_deepShell (finRotate R.k j)) (by dsimp only [uR] at h; rw [← h]; exact haP)
  refine ⟨a, haP, heMem, hb_ne_a.symm, hnaP, ?_⟩
  rcases hLR with ⟨hL, f2, hf2⟩ | ⟨hR', f2, hf2⟩
  · left
    have hneF : f2 ≠ R.outerRingFace j := by
      intro hEq
      have hm : a ∈ ({b, uR, uL} : Finset (Fin D.m)) := by
        rw [← R.outerRingFace_val j, ← hEq, hf2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact hb_ne_a.symm h
      · exact ha_ne_uR h
      · exact ha_ne_uL h
    have hnotEdge : (uL, b) ∉ directedEdges (positiveTriangle f2) := fun hmem =>
      hneF (directed_edge_unique D.normalizedCover f2 (R.outerRingFace j) (uL, b) hmem
        (by rw [R.outerRingFace_edges j]; simp [uL, b]))
    have hdir := triangle_directedEdges_of_val_and_not_edge D
      hsp.2.2.2.2.1 hb_ne_a ha_ne_uL.symm hf2 hnotEdge
    exact ⟨hL, f2, hf2, hneF, hdir⟩
  · right
    have hneF : f2 ≠ R.outerRingFace j := by
      intro hEq
      have hm : a ∈ ({b, uR, uL} : Finset (Fin D.m)) := by
        rw [← R.outerRingFace_val j, ← hEq, hf2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact hb_ne_a.symm h
      · exact ha_ne_uR h
      · exact ha_ne_uL h
    have hf2' : f2.val = {b, uR, a} := by rw [hf2]; ext x; simp [uR, b]; tauto
    have hnotEdge : (b, uR) ∉ directedEdges (positiveTriangle f2) := fun hmem =>
      hneF (directed_edge_unique D.normalizedCover f2 (R.outerRingFace j) (b, uR) hmem
        (by rw [R.outerRingFace_edges j]; simp [uR, b]))
    have hdir := triangle_directedEdges_of_val_and_not_edge D
      hsp.2.2.2.2.2.1.symm ha_ne_uR.symm hb_ne_a hf2' hnotEdge
    have hdir' : directedEdges (positiveTriangle f2) = {(uR, b), (b, a), (a, uR)} := hdir
    exact ⟨hR', f2, hf2, hneF, hdir'⟩

theorem interiorNeighborCount_le_two_of_subset {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {s u1 u2 : Fin D.m}
    (hsub : neighbors D.center s ∩ D.interiorSites ⊆ {u1, u2}) :
    interiorNeighborCount D s ≤ 2 := by
  unfold interiorNeighborCount
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

set_option maxHeartbeats 800000 in
/-- **Unconditional General `d = 1` Pocket Decomposition (`c0 / c1 / c2L / c2R`)**:
constructs `D1PocketDecomposition D` directly from raw `D`, `hT: ResidualTarget D`,
`hR: RegimeD1Clean D`, `hNoChord: NoBoundaryChords D`, `hCore: CoreBlockCover D`,
and the pure-shell max-degree-`≤ 1` bound `hNoP3` (equivalent to
`singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`). -/
def d1PocketDecomposition_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    D1PocketDecomposition D := by
  let R := D1InnerRing.ofCover D hT hR
  have h5 := R.hk5
  have hClean : oooBoundaryEdges D = ∅ := oooBoundaryEdges_empty_of_noBoundaryChords D hNoChord
  let P : Data D.center D.interiorSites := extractCentralPatchData D hT hCore
  have hP3 : 3 ≤ P.size := P.size_ge_three
  -- Step 1: Build raw step classification `rawStep: Fin R.k → D1RawStep D`
  let rawStep (j : Fin R.k) : D1RawStep D :=
    if hbB : R.outerRingApex j ∈ BoundarySites D then
      .c0 ((mem_BoundarySites_iff D (R.outerRingApex j)).mp hbB).choose
    else
      have hbP : R.outerRingApex j ∈ pureShellSites D :=
        (R.outerRingApex_mem_boundary_or_pureShell j).resolve_left hbB
      if hbS : R.outerRingApex j ∈ singlePocketSites D then
        .c1 (R.outerRingApex j)
      else
        have hbD : R.outerRingApex j ∈ doublePocketSites D := by
          have hu := pureShell_eq_single_union_double D hNoP3
          rw [hu] at hbP
          exact (Finset.mem_union.mp hbP).resolve_left hbS
        let hex := outerRingApex_mem_doublePocket_unique_partner R hCore j hbD
        let a := hex.choose
        let hspec := hex.choose_spec.2
        if hL : neighbors D.center a ∩ deepShellSites D = {R.ring j} ∧
            ∃ f2 : D.Face, f2.val = {R.ring j, R.outerRingApex j, a} ∧ f2 ≠ R.outerRingFace j ∧
              directedEdges (positiveTriangle f2) =
                {(R.outerRingApex j, R.ring j), (R.ring j, a), (a, R.outerRingApex j)} then
          .c2L a (R.outerRingApex j) hL.2.choose
        else
          have hR' : neighbors D.center a ∩ deepShellSites D = {R.ring (finRotate R.k j)} ∧
              ∃ f2 : D.Face, f2.val = {R.ring (finRotate R.k j), R.outerRingApex j, a} ∧
                f2 ≠ R.outerRingFace j ∧
                directedEdges (positiveTriangle f2) =
                  {(R.ring (finRotate R.k j), R.outerRingApex j), (R.outerRingApex j, a),
                   (a, R.ring (finRotate R.k j))} := hspec.2.2.2.resolve_left hL
          .c2R a (R.outerRingApex j) hR'.2.choose
  -- Collect exact structural invariants of `rawStep j`
  have hraw_c0 (j : Fin R.k) (o : Fin D.B) (h : rawStep j = .c0 o) :
      R.outerRingApex j = D.boundary.owner o := by
    dsimp only [rawStep] at h
    split_ifs at h with hbB
    · cases h; exact ((mem_BoundarySites_iff D (R.outerRingApex j)).mp hbB).choose_spec.symm
  have hraw_c1 (j : Fin R.k) (t : Fin D.m) (h : rawStep j = .c1 t) :
      t = R.outerRingApex j ∧ t ∈ singlePocketSites D ∧ t ∈ pureShellSites D ∧
      neighbors D.center t ∩ deepShellSites D = {R.ring j, R.ring (finRotate R.k j)} ∧
      R.outerRingFace j ∈ sssFaces D := by
    dsimp only [rawStep] at h
    split_ifs at h with hbB hbS
    · cases h
      have htP : R.outerRingApex j ∈ pureShellSites D := (Finset.mem_filter.mp hbS).1
      obtain ⟨j', hnb, hap⟩ := singlePocket_attaches_to_unique_ring_step R hCore hbS
      have hjj' : j' = j :=
        outerRingApex_distinct_on_pureShell R (hap ▸ htP) hap
      rw [hjj'] at hnb
      have hfSSS : R.outerRingFace j ∈ sssFaces D := by
        refine Finset.mem_filter.mpr ⟨R.outerRingFace_nonDeep j, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hvv := (Finset.mem_inter.mp hv).1
        have hvb := (Finset.mem_inter.mp hv).2
        rw [R.outerRingFace_val j] at hvv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvv
        rcases hvv with rfl | rfl | rfl
        · exact hbB hvb
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
      exact ⟨rfl, hbS, htP, hnb, hfSSS⟩
  have hraw_c2L (j : Fin R.k) (a b : Fin D.m) (f2 : D.Face) (h : rawStep j = .c2L a b f2) :
      b = R.outerRingApex j ∧ a ∈ pureShellSites D ∧ b ∈ pureShellSites D ∧ a ≠ b ∧
      {a, b} ∈ doublePocketEdges D ∧
      neighbors D.center a ∩ pureShellSites D = {b} ∧
      neighbors D.center a ∩ deepShellSites D = {R.ring j} ∧
      f2.val = {R.ring j, b, a} ∧ f2 ≠ R.outerRingFace j ∧
      directedEdges (positiveTriangle f2) = {(b, R.ring j), (R.ring j, a), (a, b)} ∧
      R.outerRingFace j ∈ sssFaces D ∧ f2 ∈ sssFaces D := by
    dsimp only [rawStep] at h
    split_ifs at h with hbB hbS hL
    · cases h
      have hbP : R.outerRingApex j ∈ pureShellSites D :=
        (R.outerRingApex_mem_boundary_or_pureShell j).resolve_left hbB
      have hbD : R.outerRingApex j ∈ doublePocketSites D := by
        rw [pureShell_eq_single_union_double D hNoP3] at hbP
        exact (Finset.mem_union.mp hbP).resolve_left hbS
      have hex := (outerRingApex_mem_doublePocket_unique_partner R hCore j hbD).choose_spec
      have hf2sp := hL.2.choose_spec
      have hfOutSSS : R.outerRingFace j ∈ sssFaces D := by
        refine Finset.mem_filter.mpr ⟨R.outerRingFace_nonDeep j, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hvv := (Finset.mem_inter.mp hv).1
        have hvb := (Finset.mem_inter.mp hv).2
        rw [R.outerRingFace_val j] at hvv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvv
        rcases hvv with rfl | rfl | rfl
        · exact hbB hvb
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
      have hf2SSS : hL.2.choose ∈ sssFaces D := by
        have hsh : ∀ v ∈ hL.2.choose.val, v ∈ ShellSites D := by
          intro v hv; rw [hf2sp.1] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact R.ring_mem_shell j
          · exact (Finset.mem_filter.mp hbP).1
          · exact (Finset.mem_filter.mp hex.1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mpr fun v hv hd =>
            Finset.disjoint_left.mp (disjoint_shell_deep D) (hsh v hv) hd⟩, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (Finset.mem_inter.mp hv).2 (hsh v (Finset.mem_inter.mp hv).1)
      exact ⟨rfl, hex.1, hbP, hex.2.2.1, hex.2.1, hex.2.2.2.1, hL.1,
        hf2sp.1, hf2sp.2.1, hf2sp.2.2, hfOutSSS, hf2SSS⟩
  have hraw_c2R (j : Fin R.k) (a b : Fin D.m) (f2 : D.Face) (h : rawStep j = .c2R a b f2) :
      b = R.outerRingApex j ∧ a ∈ pureShellSites D ∧ b ∈ pureShellSites D ∧ a ≠ b ∧
      {a, b} ∈ doublePocketEdges D ∧
      neighbors D.center a ∩ pureShellSites D = {b} ∧
      neighbors D.center a ∩ deepShellSites D = {R.ring (finRotate R.k j)} ∧
      f2.val = {R.ring (finRotate R.k j), b, a} ∧ f2 ≠ R.outerRingFace j ∧
      directedEdges (positiveTriangle f2) =
        {(R.ring (finRotate R.k j), b), (b, a), (a, R.ring (finRotate R.k j))} ∧
      R.outerRingFace j ∈ sssFaces D ∧ f2 ∈ sssFaces D := by
    dsimp only [rawStep] at h
    split_ifs at h with hbB hbS hL
    · cases h
      have hbP : R.outerRingApex j ∈ pureShellSites D :=
        (R.outerRingApex_mem_boundary_or_pureShell j).resolve_left hbB
      have hbD : R.outerRingApex j ∈ doublePocketSites D := by
        rw [pureShell_eq_single_union_double D hNoP3] at hbP
        exact (Finset.mem_union.mp hbP).resolve_left hbS
      have hex := (outerRingApex_mem_doublePocket_unique_partner R hCore j hbD).choose_spec
      have hR' := hex.2.2.2.2.resolve_left hL
      have hf2sp := hR'.2.choose_spec
      have hfOutSSS : R.outerRingFace j ∈ sssFaces D := by
        refine Finset.mem_filter.mpr ⟨R.outerRingFace_nonDeep j, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hvv := (Finset.mem_inter.mp hv).1
        have hvb := (Finset.mem_inter.mp hv).2
        rw [R.outerRingFace_val j] at hvv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvv
        rcases hvv with rfl | rfl | rfl
        · exact hbB hvb
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
        · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hvb (R.ring_mem_shell _)
      have hf2SSS : hR'.2.choose ∈ sssFaces D := by
        have hsh : ∀ v ∈ hR'.2.choose.val, v ∈ ShellSites D := by
          intro v hv; rw [hf2sp.1] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact R.ring_mem_shell (finRotate R.k j)
          · exact (Finset.mem_filter.mp hbP).1
          · exact (Finset.mem_filter.mp hex.1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mpr fun v hv hd =>
            Finset.disjoint_left.mp (disjoint_shell_deep D) (hsh v hv) hd⟩, ?_⟩
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (Finset.mem_inter.mp hv).2 (hsh v (Finset.mem_inter.mp hv).1)
      exact ⟨rfl, hex.1, hbP, hex.2.2.1, hex.2.1, hex.2.2.2.1, hR'.1,
        hf2sp.1, hf2sp.2.1, hf2sp.2.2, hfOutSSS, hf2SSS⟩
  -- Step 2: Disjointness & exact coverage of `pocketSites` and `sssFaces`
  have hraw_pocket_sub (j : Fin R.k) : (rawStep j).pocketSites ⊆ pureShellSites D := by
    cases h : rawStep j with
    | c0 o => simp [D1RawStep.pocketSites]
    | c1 t =>
      have ht := hraw_c1 j t h
      simp [D1RawStep.pocketSites, ht.2.2.1]
    | c2L a b f2 =>
      have h2 := hraw_c2L j a b f2 h
      intro x hx; simp only [D1RawStep.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h2.2.1
      · exact h2.2.2.1
    | c2R a b f2 =>
      have h2 := hraw_c2R j a b f2 h
      intro x hx; simp only [D1RawStep.pocketSites, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h2.2.1
      · exact h2.2.2.1
  have hraw_pocket_disj (j₁ j₂ : Fin R.k) (hne : j₁ ≠ j₂) :
      Disjoint (rawStep j₁).pocketSites (rawStep j₂).pocketSites := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have howner (j : Fin R.k) (hw : w ∈ (rawStep j).pocketSites) :
        (w ∈ singlePocketSites D ∧ R.outerRingApex j = w) ∨
        (∃ e ∈ doublePocketEdges D, w ∈ e ∧ R.outerRingApex j ∈ e ∧
          2 ≤ (neighbors D.center (R.outerRingApex j) ∩ deepShellSites D).card ∧
          ∀ u ∈ e, u ≠ R.outerRingApex j →
            (neighbors D.center u ∩ deepShellSites D).card = 1) := by
      have hsp := R.outerRingApex_spec j
      have huv : R.ring j ≠ R.ring (finRotate R.k j) :=
        R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
      have hb_two : 2 ≤ (neighbors D.center (R.outerRingApex j) ∩ deepShellSites D).card := by
        have hsub : ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)) ⊆
            neighbors D.center (R.outerRingApex j) ∩ deepShellSites D := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr
              ⟨mem_neighbors.mpr (adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.1.symm
                hsp.1 hsp.2.2.1), R.ring_mem_deepShell j⟩
          · exact Finset.mem_inter.mpr
              ⟨mem_neighbors.mpr (adjacent_of_face D (R.outerRingFace j) hsp.2.2.2.2.2.1.symm
                hsp.1 hsp.2.1), R.ring_mem_deepShell (finRotate R.k j)⟩
        calc 2 = ({R.ring j, R.ring (finRotate R.k j)} : Finset (Fin D.m)).card :=
                (Finset.card_pair huv).symm
          _ ≤ _ := Finset.card_le_card hsub
      cases h : rawStep j with
      | c0 _ => rw [h] at hw; simp [D1RawStep.pocketSites] at hw
      | c1 t =>
        rw [h] at hw; simp only [D1RawStep.pocketSites, Finset.mem_singleton] at hw
        have ht := hraw_c1 j t h
        exact Or.inl ⟨hw ▸ ht.2.1, (hw.trans ht.1).symm⟩
      | c2L a b f2 =>
        rw [h] at hw
        have h2 := hraw_c2L j a b f2 h
        refine Or.inr ⟨{a, b}, h2.2.2.2.2.1, hw, by simp [h2.1], hb_two, fun u hu hneB => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        have hua : u = a := hu.resolve_right (h2.1 ▸ hneB)
        rw [hua, h2.2.2.2.2.2.2.1, Finset.card_singleton]
      | c2R a b f2 =>
        rw [h] at hw
        have h2 := hraw_c2R j a b f2 h
        refine Or.inr ⟨{a, b}, h2.2.2.2.2.1, hw, by simp [h2.1], hb_two, fun u hu hneB => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        have hua : u = a := hu.resolve_right (h2.1 ▸ hneB)
        rw [hua, h2.2.2.2.2.2.2.1, Finset.card_singleton]
    rcases howner j₁ hw1 with ⟨h1S, h1Eq⟩ | ⟨e₁, he₁, hw_e1, hb_e1, hb2_1, huniq1⟩ <;>
    rcases howner j₂ hw2 with ⟨h2S, h2Eq⟩ | ⟨e₂, he₂, hw_e2, hb_e2, hb2_2, huniq2⟩
    · exact hne (outerRingApex_distinct_on_pureShell R (h1Eq.symm ▸ (Finset.mem_filter.mp h1S).1)
        (h1Eq.trans h2Eq.symm))
    · exact Finset.disjoint_left.mp (disjoint_singlePocket_doublePocketSites D) h1S
        (Finset.mem_biUnion.mpr ⟨e₂, he₂, hw_e2⟩)
    · exact Finset.disjoint_left.mp (disjoint_singlePocket_doublePocketSites D) h2S
        (Finset.mem_biUnion.mpr ⟨e₁, he₁, hw_e1⟩)
    · have heEq : e₁ = e₂ := by
        by_contra hneE
        exact Finset.disjoint_left.mp (doublePocketEdges_pairwiseDisjoint D he₁ he₂ hneE) hw_e1 hw_e2
      have hb1_in2 : R.outerRingApex j₁ ∈ e₂ := heEq ▸ hb_e1
      have hbEq : R.outerRingApex j₁ = R.outerRingApex j₂ := by
        by_contra hneB
        have h1 := huniq2 (R.outerRingApex j₁) hb1_in2 hneB
        omega
      have hbP : R.outerRingApex j₁ ∈ pureShellSites D :=
        doublePocketSites_subset_pure D (Finset.mem_biUnion.mpr ⟨e₁, he₁, hb_e1⟩)
      exact hne (outerRingApex_distinct_on_pureShell R hbP hbEq)
  have hraw_pocket_cover :
      (Finset.univ.biUnion fun j => (rawStep j).pocketSites) = pureShellSites D := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun j _ => hraw_pocket_sub j) ?_
    intro w hwP
    rw [Finset.mem_biUnion]
    have hwU := pureShell_eq_single_union_double D hNoP3
    rw [hwU, Finset.mem_union] at hwP
    rcases hwP with hwS | hwD
    · obtain ⟨j, _, hap⟩ := singlePocket_attaches_to_unique_ring_step R hCore hwS
      refine ⟨j, Finset.mem_univ j, ?_⟩
      cases h : rawStep j with
      | c0 o =>
        have hc0 := hraw_c0 j o h
        exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (hc0 ▸ D.boundary.owner_boundary o)
          (Finset.mem_filter.mp (hap ▸ (Finset.mem_filter.mp hwS).1)).1).elim
      | c1 t =>
        have hc1 := hraw_c1 j t h
        simp [D1RawStep.pocketSites, hc1.1, hap]
      | c2L a b f2 =>
        have hc2 := hraw_c2L j a b f2 h
        exact (Finset.disjoint_left.mp (disjoint_singlePocket_doublePocketSites D) hwS
          (Finset.mem_biUnion.mpr ⟨{a, b}, hc2.2.2.2.2.1, by simp [hc2.1, hap]⟩)).elim
      | c2R a b f2 =>
        have hc2 := hraw_c2R j a b f2 h
        exact (Finset.disjoint_left.mp (disjoint_singlePocket_doublePocketSites D) hwS
          (Finset.mem_biUnion.mpr ⟨{a, b}, hc2.2.2.2.2.1, by simp [hc2.1, hap]⟩)).elim
    · obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hwD
      obtain ⟨j, a0, _, heEq, _, _, _⟩ := doublePocket_attaches_to_unique_ring_step R hCore he
      refine ⟨j, Finset.mem_univ j, ?_⟩
      have hbMem : R.outerRingApex j ∈ e := by rw [heEq]; simp
      have hbD : R.outerRingApex j ∈ doublePocketSites D := Finset.mem_biUnion.mpr ⟨e, he, hbMem⟩
      cases h : rawStep j with
      | c0 o =>
        have hc0 := hraw_c0 j o h
        exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (hc0 ▸ D.boundary.owner_boundary o)
          (Finset.mem_filter.mp (doublePocketSites_subset_pure D hbD)).1).elim
      | c1 t =>
        have hc1 := hraw_c1 j t h
        exact (Finset.disjoint_left.mp (disjoint_singlePocket_doublePocketSites D)
          (hc1.1 ▸ hc1.2.1) hbD).elim
      | c2L a b f2 =>
        have hc2 := hraw_c2L j a b f2 h
        have heEq2 : e = {a, b} := by
          by_contra hneE
          exact Finset.disjoint_left.mp (doublePocketEdges_pairwiseDisjoint D he hc2.2.2.2.2.1 hneE)
            hbMem (by simp [hc2.1])
        simpa [D1RawStep.pocketSites, heEq2] using hwe
      | c2R a b f2 =>
        have hc2 := hraw_c2R j a b f2 h
        have heEq2 : e = {a, b} := by
          by_contra hneE
          exact Finset.disjoint_left.mp (doublePocketEdges_pairwiseDisjoint D he hc2.2.2.2.2.1 hneE)
            hbMem (by simp [hc2.1])
        simpa [D1RawStep.pocketSites, heEq2] using hwe
  have hraw_sss_sub (j : Fin R.k) :
      (rawStep j).sssSet (R.outerRingFace j) ⊆ sssFaces D := by
    cases h : rawStep j with
    | c0 _ => simp [D1RawStep.sssSet]
    | c1 t =>
      have hc := hraw_c1 j t h
      simp [D1RawStep.sssSet, hc.2.2.2.2]
    | c2L a b f2 =>
      have hc := hraw_c2L j a b f2 h
      intro f hf; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact hc.2.2.2.2.2.2.2.2.2.2.1
      · exact hc.2.2.2.2.2.2.2.2.2.2.2
    | c2R a b f2 =>
      have hc := hraw_c2R j a b f2 h
      intro f hf; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact hc.2.2.2.2.2.2.2.2.2.2.1
      · exact hc.2.2.2.2.2.2.2.2.2.2.2
  have hraw_sss_pure (j : Fin R.k) (f : D.Face) (hf : f ∈ (rawStep j).sssSet (R.outerRingFace j)) :
      (f.val ∩ pureShellSites D).Nonempty ∧ f.val ∩ pureShellSites D ⊆ (rawStep j).pocketSites := by
    cases h : rawStep j with
    | c0 _ => rw [h] at hf; simp [D1RawStep.sssSet] at hf
    | c1 t =>
      rw [h] at hf; simp only [D1RawStep.sssSet, Finset.mem_singleton] at hf; subst hf
      have hc := hraw_c1 j t h
      refine ⟨⟨t, Finset.mem_inter.mpr ⟨hc.1 ▸ (R.outerRingApex_spec j).1, hc.2.2.1⟩⟩, ?_⟩
      intro x hx; have hxv := (Finset.mem_inter.mp hx).1; have hxp := (Finset.mem_inter.mp hx).2
      rw [R.outerRingFace_val j] at hxv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
      rcases hxv with rfl | rfl | rfl
      · simp [D1RawStep.pocketSites, hc.1]
      · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
          (R.ring_mem_deepShell _) hxp).elim
      · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
          (R.ring_mem_deepShell _) hxp).elim
    | c2L a b f2 =>
      rw [h] at hf; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf
      obtain ⟨hbEq, haP, hbP, _, _, _, _, hf2Val, _, _, _, _⟩ := hraw_c2L j a b f2 h
      rcases hf with rfl | rfl
      · refine ⟨⟨b, Finset.mem_inter.mpr ⟨hbEq ▸ (R.outerRingApex_spec j).1, hbP⟩⟩, ?_⟩
        intro x hx; have hxv := (Finset.mem_inter.mp hx).1; have hxp := (Finset.mem_inter.mp hx).2
        rw [R.outerRingFace_val j] at hxv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl | rfl
        · simp [D1RawStep.pocketSites, hbEq]
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
      · refine ⟨⟨a, Finset.mem_inter.mpr ⟨by rw [hf2Val]; simp, haP⟩⟩, ?_⟩
        intro x hx; have hxv := (Finset.mem_inter.mp hx).1; have hxp := (Finset.mem_inter.mp hx).2
        rw [hf2Val] at hxv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl | rfl
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
        · simp [D1RawStep.pocketSites]
        · simp [D1RawStep.pocketSites]
    | c2R a b f2 =>
      rw [h] at hf; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf
      obtain ⟨hbEq, haP, hbP, _, _, _, _, hf2Val, _, _, _, _⟩ := hraw_c2R j a b f2 h
      rcases hf with rfl | rfl
      · refine ⟨⟨b, Finset.mem_inter.mpr ⟨hbEq ▸ (R.outerRingApex_spec j).1, hbP⟩⟩, ?_⟩
        intro x hx; have hxv := (Finset.mem_inter.mp hx).1; have hxp := (Finset.mem_inter.mp hx).2
        rw [R.outerRingFace_val j] at hxv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl | rfl
        · simp [D1RawStep.pocketSites, hbEq]
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
      · refine ⟨⟨a, Finset.mem_inter.mpr ⟨by rw [hf2Val]; simp, haP⟩⟩, ?_⟩
        intro x hx; have hxv := (Finset.mem_inter.mp hx).1; have hxp := (Finset.mem_inter.mp hx).2
        rw [hf2Val] at hxv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxv
        rcases hxv with rfl | rfl | rfl
        · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hxp).elim
        · simp [D1RawStep.pocketSites]
        · simp [D1RawStep.pocketSites]
  have hraw_sss_disj (j₁ j₂ : Fin R.k) (hne : j₁ ≠ j₂) :
      Disjoint ((rawStep j₁).sssSet (R.outerRingFace j₁))
        ((rawStep j₂).sssSet (R.outerRingFace j₂)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨w, hw⟩ := (hraw_sss_pure j₁ f hf1).1
    exact Finset.disjoint_left.mp (hraw_pocket_disj j₁ j₂ hne)
      ((hraw_sss_pure j₁ f hf1).2 hw) ((hraw_sss_pure j₂ f hf2).2 hw)
  have hraw_sss_card (j : Fin R.k) :
      ((rawStep j).sssSet (R.outerRingFace j)).card = ((rawStep j).pocketSites).card := by
    cases h : rawStep j with
    | c0 _ => simp [D1RawStep.sssSet, D1RawStep.pocketSites]
    | c1 _ => simp [D1RawStep.sssSet, D1RawStep.pocketSites]
    | c2L a b f2 =>
      obtain ⟨_, _, _, hab, _, _, _, _, hf2Ne, _, _, _⟩ := hraw_c2L j a b f2 h
      simp [D1RawStep.sssSet, D1RawStep.pocketSites, Finset.card_pair hab,
        Finset.card_pair hf2Ne.symm]
    | c2R a b f2 =>
      obtain ⟨_, _, _, hab, _, _, _, _, hf2Ne, _, _, _⟩ := hraw_c2R j a b f2 h
      simp [D1RawStep.sssSet, D1RawStep.pocketSites, Finset.card_pair hab,
        Finset.card_pair hf2Ne.symm]
  have hraw_sss_cover :
      (Finset.univ.biUnion fun j => (rawStep j).sssSet (R.outerRingFace j)) = sssFaces D := by
    have hsub : (Finset.univ.biUnion fun j => (rawStep j).sssSet (R.outerRingFace j)) ⊆ sssFaces D :=
      Finset.biUnion_subset.mpr fun j _ => hraw_sss_sub j
    have hcard_lhs :
        (Finset.univ.biUnion fun j => (rawStep j).sssSet (R.outerRingFace j)).card =
        (pureShellSites D).card := by
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hraw_sss_disj j₁ j₂ hne)]
      calc (∑ j : Fin R.k, ((rawStep j).sssSet (R.outerRingFace j)).card)
          = ∑ j : Fin R.k, ((rawStep j).pocketSites).card :=
              Finset.sum_congr rfl fun j _ => hraw_sss_card j
        _ = (Finset.univ.biUnion fun j => (rawStep j).pocketSites).card :=
              (Finset.card_biUnion (fun j₁ _ j₂ _ hne => hraw_pocket_disj j₁ j₂ hne)).symm
        _ = (pureShellSites D).card := by rw [hraw_pocket_cover]
    have hcard_rhs : (sssFaces D).card = (pureShellSites D).card := by
      have hcf := centralFaces_card_eq D hT hCore P
      have hsplit := centralFaces_eq_deep_union_sss D R
      have hcf_split : (centralFaces D).card = (deepFaces D).card + (sssFaces D).card := by
        rw [hsplit.2, Finset.card_union_of_disjoint hsplit.1]
      have hd1 : deepCount D = 1 := hR.2.1
      have hdeepCard : (deepFaces D).card = R.k := R.deepFaces_card
      have hshCard : shellCount D = R.k + (pureShellSites D).card := by
        have hu := deepShellSites_union_pureShellSites D
        have hds : (deepShellSites D).card = R.k := by
          rw [← R.ring_surj, Finset.card_image_of_injective _ R.ring_inj, Finset.card_univ,
            Fintype.card_fin]
        calc shellCount D = (ShellSites D).card := rfl
          _ = (deepShellSites D ∪ pureShellSites D).card := by rw [hu.1]
          _ = (deepShellSites D).card + (pureShellSites D).card := Finset.card_union_of_disjoint hu.2
          _ = R.k + (pureShellSites D).card := by rw [hds]
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])
  -- Step 3: Rim index helper via `P.rim_complete`
  have hrim_idx {x y : Fin D.m} (hxy : (x, y) ∈ rim D.center D.interiorSites) :
      ∃ i : Fin P.size, P.vertex i = x ∧ P.vertex (finRotate P.size i) = y := by
    rw [P.rim_complete] at hxy
    obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hxy
    exact ⟨i, congrArg Prod.fst hiEq, congrArg Prod.snd hiEq⟩
  -- Helper: any edge `(x, y)` in a central face of step `j` whose reverse `(y, x)` is not in
  -- any central face of step `j` (and has at least one pure-shell endpoint) lies in `rim`.
  have hno_rev_pure (j : Fin R.k) {x y : Fin D.m}
      (hxOrY : x ∈ (rawStep j).pocketSites ∨ y ∈ (rawStep j).pocketSites)
      (hnotOwn : ∀ g ∈ (rawStep j).sssSet (R.outerRingFace j),
        (y, x) ∉ directedEdges (positiveTriangle g)) :
      ∀ g ∈ centralFaces D, (y, x) ∉ directedEdges (positiveTriangle g) := by
    intro g hgC hge
    have hsplit := centralFaces_eq_deep_union_sss D R
    rw [hsplit.2, Finset.mem_union] at hgC
    have hxy_in_g : x ∈ g.val ∧ y ∈ g.val := by
      obtain ⟨_, _, hyG, hxG, _⟩ := directed_edge_owners D.normalizedCover g hge
      exact ⟨hxG, hyG⟩
    rcases hgC with hgDeep | hgSSS
    · rw [R.deepFaces_eq_ringFaces] at hgDeep
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hgDeep
      have hnoP (z : Fin D.m) (hzG : z ∈ (R.ringFaces j').val.val) (hzP : z ∈ pureShellSites D) :
          False := by
        rw [R.ringFace_val j'] at hzG
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzG
        rcases hzG with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D)
            (Finset.mem_filter.mp hzP).1 R.v0_mem_deep
        · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hzP
        · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
            (R.ring_mem_deepShell _) hzP
      rcases hxOrY with hx | hy
      · exact hnoP x hxy_in_g.1 (hraw_pocket_sub j hx)
      · exact hnoP y hxy_in_g.2 (hraw_pocket_sub j hy)
    · rw [← hraw_sss_cover, Finset.mem_biUnion] at hgSSS
      obtain ⟨j', _, hgJ'⟩ := hgSSS
      have hjEq : j' = j := by
        by_contra hne
        rcases hxOrY with hx | hy
        · have hxIn := (hraw_sss_pure j' g hgJ').2
            (Finset.mem_inter.mpr ⟨hxy_in_g.1, hraw_pocket_sub j hx⟩)
          exact Finset.disjoint_left.mp (hraw_pocket_disj j' j hne) hxIn hx
        · have hyIn := (hraw_sss_pure j' g hgJ').2
            (Finset.mem_inter.mpr ⟨hxy_in_g.2, hraw_pocket_sub j hy⟩)
          exact Finset.disjoint_left.mp (hraw_pocket_disj j' j hne) hyIn hy
      exact hnotOwn g (hjEq ▸ hgJ') hge
  -- Unique `Fin P.size` index of every shell site
  have hshell_idx (s : Fin D.m) (hs : s ∈ ShellSites D) :
      ∃ i : Fin P.size, P.vertex i = s := by
    have hm : s ∈ Finset.univ.image P.vertex := by
      rw [P.vertex_image]
      exact Finset.mem_inter.mpr ⟨ShellSites_subset_interior D hs, hs⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  let idxOf (s : Fin D.m) (hs : s ∈ ShellSites D) : Fin P.size := (hshell_idx s hs).choose
  have hvertex_idxOf (s : Fin D.m) (hs : s ∈ ShellSites D) : P.vertex (idxOf s hs) = s :=
    (hshell_idx s hs).choose_spec
  have hidxOf_eq {s : Fin D.m} {hs : s ∈ ShellSites D} {i : Fin P.size} (hi : P.vertex i = s) :
      i = idxOf s hs := P.vertex.injective (hi.trans (hvertex_idxOf s hs).symm)
  -- Step 4: Prove exact rim-chain alignment for every `j: Fin R.k`.
  have hstep_rim_c0 (j : Fin R.k) (o : Fin D.B) (h : rawStep j = .c0 o) :
      let i0 := idxOf (R.ring j) (R.ring_mem_shell j)
      P.vertex (finRotate P.size i0) = R.ring (finRotate R.k j) ∧
      P.outsideFace i0 = R.outerRingFace j ∧ supIdx P i0 = o := by
    have hc0 := hraw_c0 j o h
    have hrim : (R.ring j, R.ring (finRotate R.k j)) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · refine ⟨(R.ringFaces j).val, ?_, by rw [R.ringFace_edges j]; simp⟩
        rw [(centralFaces_eq_deep_union_sss D R).2]
        exact Finset.mem_union.mpr (Or.inl (by rw [R.deepFaces_eq_ringFaces]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
      · intro g hgC hge
        have hEq : g = R.outerRingFace j :=
          directed_edge_unique D.normalizedCover g (R.outerRingFace j) _ hge (R.outerRingFace_edge j)
        have hoI : D.boundary.owner o ∈ D.interiorSites :=
          (Finset.mem_filter.mp hgC).2 (hEq ▸ hc0 ▸ (R.outerRingApex_spec j).1)
        exact (mem_interiorSites_iff D _).mp hoI (D.boundary.owner_boundary o)
    obtain ⟨i, hi1, hi2⟩ := hrim_idx hrim
    have hi_eq : i = idxOf (R.ring j) (R.ring_mem_shell j) := hidxOf_eq (hs := R.ring_mem_shell j) hi1
    rw [hi_eq] at hi1 hi2
    have hdirOut := outsideFace_directedEdges P (idxOf (R.ring j) (R.ring_mem_shell j))
    rw [hi1, hi2] at hdirOut
    have hfEq : P.outsideFace (idxOf (R.ring j) (R.ring_mem_shell j)) = R.outerRingFace j :=
      directed_edge_unique D.normalizedCover _ (R.outerRingFace j) _
        (by rw [hdirOut]; simp) (R.outerRingFace_edge j)
    have hsupEq : P.support (idxOf (R.ring j) (R.ring_mem_shell j)) = D.boundary.owner o := by
      have hm : (R.ring j, P.support (idxOf (R.ring j) (R.ring_mem_shell j))) ∈
          directedEdges (positiveTriangle (R.outerRingFace j)) := by
        rw [← hfEq, hdirOut]; simp
      rw [R.outerRingFace_edges j, hc0] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j) h1.symm).elim
      · exact h2
      · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
          (D.boundary.owner_boundary o) (h1 ▸ R.ring_mem_shell j)).elim
    have hoEq : supIdx P (idxOf (R.ring j) (R.ring_mem_shell j)) = o :=
      D.owner_injective ((owner_supIdx P (idxOf (R.ring j) (R.ring_mem_shell j))).trans hsupEq)
    exact ⟨hi2, hfEq, hoEq⟩
  have hstep_rim_c1 (j : Fin R.k) (t : Fin D.m) (h : rawStep j = .c1 t) :
      let iL := idxOf (R.ring j) (R.ring_mem_shell j)
      let iR := finRotate P.size iL
      P.vertex iR = t ∧ P.vertex (finRotate P.size iR) = R.ring (finRotate R.k j) := by
    have hc1 := hraw_c1 j t h
    have hsp := R.outerRingApex_spec j
    have hne_uLt : R.ring j ≠ t := hc1.1 ▸ hsp.2.2.2.2.1
    have hne_uRt : R.ring (finRotate R.k j) ≠ t := hc1.1 ▸ hsp.2.2.2.2.2.1
    have hne_LR : R.ring j ≠ R.ring (finRotate R.k j) :=
      R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
    have hfOutC : R.outerRingFace j ∈ centralFaces D := by
      rw [(centralFaces_eq_deep_union_sss D R).2]
      exact Finset.mem_union.mpr (Or.inr hc1.2.2.2.2)
    have hrimL : (R.ring j, t) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨R.outerRingFace j, hfOutC, by rw [R.outerRingFace_edges j, ← hc1.1]; simp⟩
      · refine hno_rev_pure j (Or.inr (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_singleton] at hg; subst hg
        rw [R.outerRingFace_edges j, ← hc1.1] at hge
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
        rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne_uRt h1.symm
        · exact hne_uLt h1.symm
        · exact hne_LR h2
    have hrimR : (t, R.ring (finRotate R.k j)) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨R.outerRingFace j, hfOutC, by rw [R.outerRingFace_edges j, ← hc1.1]; simp⟩
      · refine hno_rev_pure j (Or.inl (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_singleton] at hg; subst hg
        rw [R.outerRingFace_edges j, ← hc1.1] at hge
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
        rcases hge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hne_uLt h2.symm
        · exact hne_LR h1.symm
        · exact hne_uRt h1
    obtain ⟨i1, h1a, h1b⟩ := hrim_idx hrimL
    obtain ⟨i2, h2a, h2b⟩ := hrim_idx hrimR
    have hi1 : i1 = idxOf (R.ring j) (R.ring_mem_shell j) := hidxOf_eq (hs := R.ring_mem_shell j) h1a
    rw [hi1] at h1b
    have hi2 : i2 = finRotate P.size (idxOf (R.ring j) (R.ring_mem_shell j)) :=
      P.vertex.injective (h2a.trans h1b.symm)
    rw [hi2] at h2b
    exact ⟨h1b, h2b⟩
  have hstep_rim_c2L (j : Fin R.k) (a b : Fin D.m) (f2 : D.Face) (h : rawStep j = .c2L a b f2) :
      let iL := idxOf (R.ring j) (R.ring_mem_shell j)
      let iM := finRotate P.size iL
      let iR := finRotate P.size iM
      P.vertex iM = a ∧ P.vertex iR = b ∧ P.vertex (finRotate P.size iR) = R.ring (finRotate R.k j) := by
    obtain ⟨hbEq, haP, _, hab, _, _, _, _, _, hE2, hfOutSSS, hf2SSS⟩ := hraw_c2L j a b f2 h
    have hsp := R.outerRingApex_spec j
    have hne_uLb : R.ring j ≠ b := hbEq ▸ hsp.2.2.2.2.1
    have hne_uRb : R.ring (finRotate R.k j) ≠ b := hbEq ▸ hsp.2.2.2.2.2.1
    have hne_uLa : R.ring j ≠ a := fun heq =>
      Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (R.ring_mem_deepShell j) (heq ▸ haP)
    have hne_uRa : R.ring (finRotate R.k j) ≠ a := fun heq =>
      Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (R.ring_mem_deepShell _) (heq ▸ haP)
    have hne_LR : R.ring j ≠ R.ring (finRotate R.k j) :=
      R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
    have hne_ab : a ≠ b := hab
    have hfOutC : R.outerRingFace j ∈ centralFaces D := by
      rw [(centralFaces_eq_deep_union_sss D R).2]; exact Finset.mem_union.mpr (Or.inr hfOutSSS)
    have hf2C : f2 ∈ centralFaces D := by
      rw [(centralFaces_eq_deep_union_sss D R).2]; exact Finset.mem_union.mpr (Or.inr hf2SSS)
    have hrimL : (R.ring j, a) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨f2, hf2C, by rw [hE2]; simp⟩
      · refine hno_rev_pure j (Or.inr (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_uRa h1.symm
          · exact hne_uLa h1.symm
          · exact hne_ab h1
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_ab h1
          · exact hne_uLa h1.symm
          · exact hne_uLb h2
    have hrimM : (a, b) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨f2, hf2C, by rw [hE2]; simp⟩
      · refine hno_rev_pure j (Or.inl (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne_uLa h2.symm
          · exact hne_ab h2
          · exact hne_uRa h2.symm
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_uLa h2.symm
          · exact hne_uLb h1.symm
          · exact hne_ab h1.symm
    have hrimR : (b, R.ring (finRotate R.k j)) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨R.outerRingFace j, hfOutC, by rw [R.outerRingFace_edges j, ← hbEq]; simp⟩
      · refine hno_rev_pure j (Or.inl (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_uLb h2.symm
          · exact hne_LR h1.symm
          · exact hne_uRb h1
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_uRb h1
          · exact hne_LR h1.symm
          · exact hne_uRa h1
    obtain ⟨i1, h1a, h1b⟩ := hrim_idx hrimL
    obtain ⟨i2, h2a, h2b⟩ := hrim_idx hrimM
    obtain ⟨i3, h3a, h3b⟩ := hrim_idx hrimR
    have hi1 : i1 = idxOf (R.ring j) (R.ring_mem_shell j) := hidxOf_eq (hs := R.ring_mem_shell j) h1a
    rw [hi1] at h1b
    have hi2 : i2 = finRotate P.size (idxOf (R.ring j) (R.ring_mem_shell j)) :=
      P.vertex.injective (h2a.trans h1b.symm)
    rw [hi2] at h2b
    have hi3 : i3 = finRotate P.size (finRotate P.size (idxOf (R.ring j) (R.ring_mem_shell j))) :=
      P.vertex.injective (h3a.trans h2b.symm)
    rw [hi3] at h3b
    exact ⟨h1b, h2b, h3b⟩
  have hstep_rim_c2R (j : Fin R.k) (a b : Fin D.m) (f2 : D.Face) (h : rawStep j = .c2R a b f2) :
      let iL := idxOf (R.ring j) (R.ring_mem_shell j)
      let iM := finRotate P.size iL
      let iR := finRotate P.size iM
      P.vertex iM = b ∧ P.vertex iR = a ∧ P.vertex (finRotate P.size iR) = R.ring (finRotate R.k j) := by
    obtain ⟨hbEq, haP, _, hab, _, _, _, _, _, hE2, hfOutSSS, hf2SSS⟩ := hraw_c2R j a b f2 h
    have hsp := R.outerRingApex_spec j
    have hne_uLb : R.ring j ≠ b := hbEq ▸ hsp.2.2.2.2.1
    have hne_uRb : R.ring (finRotate R.k j) ≠ b := hbEq ▸ hsp.2.2.2.2.2.1
    have hne_uLa : R.ring j ≠ a := fun heq =>
      Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (R.ring_mem_deepShell j) (heq ▸ haP)
    have hne_uRa : R.ring (finRotate R.k j) ≠ a := fun heq =>
      Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2 (R.ring_mem_deepShell _) (heq ▸ haP)
    have hne_LR : R.ring j ≠ R.ring (finRotate R.k j) :=
      R.ring_inj.ne (finRotate_ne_self_of_two_le (by omega) j).symm
    have hne_ab : a ≠ b := hab
    have hfOutC : R.outerRingFace j ∈ centralFaces D := by
      rw [(centralFaces_eq_deep_union_sss D R).2]; exact Finset.mem_union.mpr (Or.inr hfOutSSS)
    have hf2C : f2 ∈ centralFaces D := by
      rw [(centralFaces_eq_deep_union_sss D R).2]; exact Finset.mem_union.mpr (Or.inr hf2SSS)
    have hrimL : (R.ring j, b) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨R.outerRingFace j, hfOutC, by rw [R.outerRingFace_edges j, ← hbEq]; simp⟩
      · refine hno_rev_pure j (Or.inr (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_uRb h1.symm
          · exact hne_uLb h1.symm
          · exact hne_LR h2
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne_uLb h2
          · exact hne_uLa h2
          · exact hne_LR h2
    have hrimM : (b, a) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨f2, hf2C, by rw [hE2]; simp⟩
      · refine hno_rev_pure j (Or.inl (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_uRa h1.symm
          · exact hne_uLa h1.symm
          · exact hne_ab h1
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_uRa h1.symm
          · exact hne_ab h1
          · exact hne_uRb h2.symm
    have hrimR : (a, R.ring (finRotate R.k j)) ∈ rim D.center D.interiorSites := by
      apply mem_rim_of_centralFaces D
      · exact ⟨f2, hf2C, by rw [hE2]; simp⟩
      · refine hno_rev_pure j (Or.inl (by rw [h]; simp [D1RawStep.pocketSites])) ?_
        intro g hg hge
        rw [h] at hg; simp only [D1RawStep.sssSet, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · rw [R.outerRingFace_edges j, ← hbEq] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hne_uLa h2.symm
          · exact hne_ab h2
          · exact hne_uRa h2.symm
        · rw [hE2] at hge
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hge
          rcases hge with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_ab h2
          · exact hne_uRb h1
          · exact hne_uRa h1
    obtain ⟨i1, h1a, h1b⟩ := hrim_idx hrimL
    obtain ⟨i2, h2a, h2b⟩ := hrim_idx hrimM
    obtain ⟨i3, h3a, h3b⟩ := hrim_idx hrimR
    have hi1 : i1 = idxOf (R.ring j) (R.ring_mem_shell j) := hidxOf_eq (hs := R.ring_mem_shell j) h1a
    rw [hi1] at h1b
    have hi2 : i2 = finRotate P.size (idxOf (R.ring j) (R.ring_mem_shell j)) :=
      P.vertex.injective (h2a.trans h1b.symm)
    rw [hi2] at h2b
    have hi3 : i3 = finRotate P.size (finRotate P.size (idxOf (R.ring j) (R.ring_mem_shell j))) :=
      P.vertex.injective (h3a.trans h2b.symm)
    rw [hi3] at h3b
    exact ⟨h1b, h2b, h3b⟩
  -- Step 5: Construct full `stepKind: Fin R.k → D1StepKind D` and `fanStart: Fin D.m → Fin D.B`
  let stepKind (j : Fin R.k) : D1StepKind D :=
    let iL := idxOf (R.ring j) (R.ring_mem_shell j)
    let iM := finRotate P.size iL
    let iR := finRotate P.size iM
    match rawStep j with
    | .c0 o => .c0 o
    | .c1 t => .c1 t (supIdx P iL) (supIdx P iM) (P.outsideFace iL) (P.outsideFace iM)
    | .c2L a b f2 => .c2L a b (supIdx P iL) (supIdx P iM) (supIdx P iR)
        f2 (P.outsideFace iL) (P.outsideFace iM) (P.outsideFace iR)
    | .c2R a b f2 => .c2R a b (supIdx P iL) (supIdx P iM) (supIdx P iR)
        f2 (P.outsideFace iL) (P.outsideFace iM) (P.outsideFace iR)
  let fanStart (s : Fin D.m) : Fin D.B :=
    if hs : s ∈ ShellSites D then supIdx P ((finRotate P.size).symm (idxOf s hs))
    else ⟨0, D.boundary.count_pos⟩
  have hpocket_eq (j : Fin R.k) : (stepKind j).pocketSites = (rawStep j).pocketSites := by
    dsimp only [stepKind]; cases rawStep j <;> rfl
  have hsss_eq (j : Fin R.k) :
      (stepKind j).sssSet (R.outerRingFace j) = (rawStep j).sssSet (R.outerRingFace j) := by
    dsimp only [stepKind]; cases rawStep j <;> rfl
  have hsso_patch_eq := ssoFaces_eq_patch_ssoFaces D hT hCore P hClean
  have houtside_mem_sso (i : Fin P.size) : P.outsideFace i ∈ ssoFaces D := by
    rw [hsso_patch_eq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  -- Step 6: Verify `step_valid`, `sso_disj`, `sso_cover`, `fan_edges`, `ring_fan_*`, `pocket_fans`.
  have hstep_valid (j : Fin R.k) :
      (stepKind j).Valid (R.ring j) (R.ring (finRotate R.k j))
        (R.outerRingFace j) (R.outerRingApex j) := by
    let iL := idxOf (R.ring j) (R.ring_mem_shell j)
    let iM := finRotate P.size iL
    let iR := finRotate P.size iM
    have hiL_v : P.vertex iL = R.ring j := hvertex_idxOf (R.ring j) (R.ring_mem_shell j)
    dsimp only [stepKind]
    cases h : rawStep j with
    | c0 o => exact hraw_c0 j o h
    | c1 t =>
      have hc := hraw_c1 j t h
      have hr := hstep_rim_c1 j t h
      have hfan := clean_outer_fan_structure D hT hCore P hClean iM
      have hdeg4 : 4 ≤ siteDegree D t :=
        interior_degree_ge_four D (ShellSites_subset_interior D (Finset.mem_filter.mp hc.2.2.1).1)
      have hint2 : interiorNeighborCount D t ≤ 2 := by
        refine interiorNeighborCount_le_two_of_subset D (u1 := R.ring j) (u2 := R.ring (finRotate R.k j)) ?_
        intro z hz
        have hzAdj := mem_neighbors.mp (Finset.mem_inter.mp hz).1
        have hzI := (Finset.mem_inter.mp hz).2
        have hzNotD : z ∉ DeepSites D := fun hD => (Finset.mem_filter.mp hc.2.2.1).2 z hD hzAdj
        have hzSh : z ∈ ShellSites D := by
          rw [← shell_union_deep_eq_interior D] at hzI
          exact (Finset.mem_union.mp hzI).resolve_right hzNotD
        rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union] at hzSh
        rcases hzSh with hzDS | hzP
        · have hm : z ∈ neighbors D.center t ∩ deepShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hzAdj, hzDS⟩
          rwa [hc.2.2.2.1] at hm
        · exact ((Finset.mem_filter.mp hc.2.1).2 z hzP hzAdj).elim
      have hfan_ge1 : 1 ≤ fanDegree D t := by
        have hdegEq := hfan.2.2.2
        rw [hr.1] at hdegEq; omega
      have hdirL := outsideFace_directedEdges P iL
      rw [hiL_v, hr.1, ← owner_supIdx P iL] at hdirL
      have hdirR := outsideFace_directedEdges P iM
      rw [hr.1, hr.2, ← owner_supIdx P iM] at hdirR
      have hneLM : P.outsideFace iL ≠ P.outsideFace iM := fun hEq =>
        finRotate_ne_self_of_two_le (by omega) iL (outsideFace_injective P hEq).symm
      exact ⟨hc.2.2.1, hc.1.symm, hfan_ge1, hdirL, hdirR,
        hc.2.2.2.2, houtside_mem_sso iL, houtside_mem_sso iM, hneLM⟩
    | c2L a b f2 =>
      obtain ⟨hbEq, haP, hbP, hab, _, hnaP, hnaDS, _, hf2Ne, hf2Dir, hfOutSSS, hf2SSS⟩ :=
        hraw_c2L j a b f2 h
      have hr := hstep_rim_c2L j a b f2 h
      have hfan := clean_outer_fan_structure D hT hCore P hClean iM
      have hdeg4 : 4 ≤ siteDegree D a :=
        interior_degree_ge_four D (ShellSites_subset_interior D (Finset.mem_filter.mp haP).1)
      have hint2 : interiorNeighborCount D a ≤ 2 := by
        refine interiorNeighborCount_le_two_of_subset D (u1 := R.ring j) (u2 := b) ?_
        intro z hz
        have hzAdj := mem_neighbors.mp (Finset.mem_inter.mp hz).1
        have hzI := (Finset.mem_inter.mp hz).2
        have hzNotD : z ∉ DeepSites D := fun hD => (Finset.mem_filter.mp haP).2 z hD hzAdj
        have hzSh : z ∈ ShellSites D := by
          rw [← shell_union_deep_eq_interior D] at hzI
          exact (Finset.mem_union.mp hzI).resolve_right hzNotD
        rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union] at hzSh
        rcases hzSh with hzDS | hzP
        · have hm : z ∈ neighbors D.center a ∩ deepShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hzAdj, hzDS⟩
          rw [hnaDS, Finset.mem_singleton] at hm; simp [hm]
        · have hm : z ∈ neighbors D.center a ∩ pureShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hzAdj, hzP⟩
          rw [hnaP, Finset.mem_singleton] at hm; simp [hm]
      have hfan_ge1 : 1 ≤ fanDegree D a := by
        have hdegEq := hfan.2.2.2
        rw [hr.1] at hdegEq; omega
      have hdirL := outsideFace_directedEdges P iL
      rw [hiL_v, hr.1, ← owner_supIdx P iL] at hdirL
      have hdirM := outsideFace_directedEdges P iM
      rw [hr.1, hr.2.1, ← owner_supIdx P iM] at hdirM
      have hdirR := outsideFace_directedEdges P iR
      rw [hr.2.1, hr.2.2, ← owner_supIdx P iR] at hdirR
      have hneLM : P.outsideFace iL ≠ P.outsideFace iM := fun hEq =>
        finRotate_ne_self_of_two_le (by omega) iL (outsideFace_injective P hEq).symm
      have hneMR : P.outsideFace iM ≠ P.outsideFace iR := fun hEq =>
        finRotate_ne_self_of_two_le (by omega) iM (outsideFace_injective P hEq).symm
      have hneLR : P.outsideFace iL ≠ P.outsideFace iR := fun hEq =>
        finRotate_two_ne_self_of_three_le hP3 iL (outsideFace_injective P hEq).symm
      exact ⟨haP, hbP, hab, hbEq.symm, hfan_ge1,
        hf2Dir, hdirL, hdirM, hdirR,
        hfOutSSS, hf2SSS, hf2Ne.symm,
        houtside_mem_sso iL, houtside_mem_sso iM, houtside_mem_sso iR,
        hneLM, hneMR, hneLR⟩
    | c2R a b f2 =>
      obtain ⟨hbEq, haP, hbP, hab, _, hnaP, hnaDS, _, hf2Ne, hf2Dir, hfOutSSS, hf2SSS⟩ :=
        hraw_c2R j a b f2 h
      have hr := hstep_rim_c2R j a b f2 h
      have hfan := clean_outer_fan_structure D hT hCore P hClean iR
      have hdeg4 : 4 ≤ siteDegree D a :=
        interior_degree_ge_four D (ShellSites_subset_interior D (Finset.mem_filter.mp haP).1)
      have hint2 : interiorNeighborCount D a ≤ 2 := by
        refine interiorNeighborCount_le_two_of_subset D (u1 := R.ring (finRotate R.k j)) (u2 := b) ?_
        intro z hz
        have hzAdj := mem_neighbors.mp (Finset.mem_inter.mp hz).1
        have hzI := (Finset.mem_inter.mp hz).2
        have hzNotD : z ∉ DeepSites D := fun hD => (Finset.mem_filter.mp haP).2 z hD hzAdj
        have hzSh : z ∈ ShellSites D := by
          rw [← shell_union_deep_eq_interior D] at hzI
          exact (Finset.mem_union.mp hzI).resolve_right hzNotD
        rw [← (deepShellSites_union_pureShellSites D).1, Finset.mem_union] at hzSh
        rcases hzSh with hzDS | hzP
        · have hm : z ∈ neighbors D.center a ∩ deepShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hzAdj, hzDS⟩
          rw [hnaDS, Finset.mem_singleton] at hm; simp [hm]
        · have hm : z ∈ neighbors D.center a ∩ pureShellSites D :=
            Finset.mem_inter.mpr ⟨mem_neighbors.mpr hzAdj, hzP⟩
          rw [hnaP, Finset.mem_singleton] at hm; simp [hm]
      have hfan_ge1 : 1 ≤ fanDegree D a := by
        have hdegEq := hfan.2.2.2
        rw [hr.2.1] at hdegEq; omega
      have hdirL := outsideFace_directedEdges P iL
      rw [hiL_v, hr.1, ← owner_supIdx P iL] at hdirL
      have hdirM := outsideFace_directedEdges P iM
      rw [hr.1, hr.2.1, ← owner_supIdx P iM] at hdirM
      have hdirR := outsideFace_directedEdges P iR
      rw [hr.2.1, hr.2.2, ← owner_supIdx P iR] at hdirR
      have hneLM : P.outsideFace iL ≠ P.outsideFace iM := fun hEq =>
        finRotate_ne_self_of_two_le (by omega) iL (outsideFace_injective P hEq).symm
      have hneMR : P.outsideFace iM ≠ P.outsideFace iR := fun hEq =>
        finRotate_ne_self_of_two_le (by omega) iM (outsideFace_injective P hEq).symm
      have hneLR : P.outsideFace iL ≠ P.outsideFace iR := fun hEq =>
        finRotate_two_ne_self_of_three_le hP3 iL (outsideFace_injective P hEq).symm
      exact ⟨haP, hbP, hab, hbEq.symm, hfan_ge1,
        hf2Dir, hdirL, hdirM, hdirR,
        hfOutSSS, hf2SSS, hf2Ne.symm,
        houtside_mem_sso iL, houtside_mem_sso iM, houtside_mem_sso iR,
        hneLM, hneMR, hneLR⟩
  -- Each face in `(stepKind j).ssoSet (R.outerRingFace j)` is `P.outsideFace i` with
  -- `P.vertex i ∈ insert (R.ring j) (rawStep j).pocketSites`.
  have hsso_elem (j : Fin R.k) (f : D.Face) (hf : f ∈ (stepKind j).ssoSet (R.outerRingFace j)) :
      ∃ i : Fin P.size, f = P.outsideFace i ∧
        P.vertex i ∈ insert (R.ring j) (rawStep j).pocketSites := by
    let iL := idxOf (R.ring j) (R.ring_mem_shell j)
    let iM := finRotate P.size iL
    let iR := finRotate P.size iM
    have hiL_v : P.vertex iL = R.ring j := hvertex_idxOf (R.ring j) (R.ring_mem_shell j)
    dsimp only [stepKind] at hf
    cases h : rawStep j with
    | c0 o =>
      rw [h] at hf; simp only [D1StepKind.ssoSet, Finset.mem_singleton] at hf; subst hf
      exact ⟨iL, (hstep_rim_c0 j o h).2.1.symm, by simp [hiL_v]⟩
    | c1 t =>
      rw [h] at hf; simp only [D1StepKind.ssoSet, Finset.mem_insert, Finset.mem_singleton] at hf
      have hr := hstep_rim_c1 j t h
      rcases hf with rfl | rfl
      · exact ⟨iL, rfl, by simp [hiL_v]⟩
      · exact ⟨iM, rfl, by dsimp only [iM, iL]; rw [hr.1]; simp [D1RawStep.pocketSites]⟩
    | c2L a b f2 =>
      rw [h] at hf; simp only [D1StepKind.ssoSet, Finset.mem_insert, Finset.mem_singleton] at hf
      have hr := hstep_rim_c2L j a b f2 h
      rcases hf with rfl | rfl | rfl
      · exact ⟨iL, rfl, by simp [hiL_v]⟩
      · exact ⟨iM, rfl, by dsimp only [iM, iL]; rw [hr.1]; simp [D1RawStep.pocketSites]⟩
      · exact ⟨iR, rfl, by dsimp only [iR, iM, iL]; rw [hr.2.1]; simp [D1RawStep.pocketSites]⟩
    | c2R a b f2 =>
      rw [h] at hf; simp only [D1StepKind.ssoSet, Finset.mem_insert, Finset.mem_singleton] at hf
      have hr := hstep_rim_c2R j a b f2 h
      rcases hf with rfl | rfl | rfl
      · exact ⟨iL, rfl, by simp [hiL_v]⟩
      · exact ⟨iM, rfl, by dsimp only [iM, iL]; rw [hr.1]; simp [D1RawStep.pocketSites]⟩
      · exact ⟨iR, rfl, by dsimp only [iR, iM, iL]; rw [hr.2.1]; simp [D1RawStep.pocketSites]⟩
  have hsso_disj (j₁ j₂ : Fin R.k) (hne : j₁ ≠ j₂) :
      Disjoint ((stepKind j₁).ssoSet (R.outerRingFace j₁))
        ((stepKind j₂).ssoSet (R.outerRingFace j₂)) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨i1, rfl, hv1⟩ := hsso_elem j₁ f hf1
    obtain ⟨i2, hEq, hv2⟩ := hsso_elem j₂ _ hf2
    have hiEq : i1 = i2 := outsideFace_injective P hEq
    subst hiEq
    simp only [Finset.mem_insert] at hv1 hv2
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
    · exact hne (R.ring_inj (h1.symm.trans h2))
    · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (h1 ▸ R.ring_mem_deepShell j₁) (hraw_pocket_sub j₂ h2)
    · exact Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
        (h2 ▸ R.ring_mem_deepShell j₂) (hraw_pocket_sub j₁ h1)
    · exact Finset.disjoint_left.mp (hraw_pocket_disj j₁ j₂ hne) h1 h2
  have hsso_card (j : Fin R.k) :
      ((stepKind j).ssoSet (R.outerRingFace j)).card = 1 + ((rawStep j).pocketSites).card := by
    let iL := idxOf (R.ring j) (R.ring_mem_shell j)
    let iM := finRotate P.size iL
    let iR := finRotate P.size iM
    have hneLM : P.outsideFace iL ≠ P.outsideFace iM := fun hEq =>
      finRotate_ne_self_of_two_le (by omega) iL (outsideFace_injective P hEq).symm
    have hneMR : P.outsideFace iM ≠ P.outsideFace iR := fun hEq =>
      finRotate_ne_self_of_two_le (by omega) iM (outsideFace_injective P hEq).symm
    have hneLR : P.outsideFace iL ≠ P.outsideFace iR := fun hEq =>
      finRotate_two_ne_self_of_three_le hP3 iL (outsideFace_injective P hEq).symm
    have h3 : ({P.outsideFace iL, P.outsideFace iM, P.outsideFace iR} : Finset D.Face).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hneMR]
      simp [hneLM, hneLR]
    dsimp only [stepKind]
    cases h : rawStep j with
    | c0 _ => simp [D1StepKind.ssoSet, D1RawStep.pocketSites]
    | c1 t =>
      change ({P.outsideFace iL, P.outsideFace iM} : Finset D.Face).card = 1 + ({t} : Finset (Fin D.m)).card
      rw [Finset.card_pair hneLM, Finset.card_singleton]
    | c2L a b f2 =>
      obtain ⟨_, _, _, hab, _⟩ := hraw_c2L j a b f2 h
      change ({P.outsideFace iL, P.outsideFace iM, P.outsideFace iR} : Finset D.Face).card =
        1 + ({a, b} : Finset (Fin D.m)).card
      rw [h3, Finset.card_pair hab]
    | c2R a b f2 =>
      obtain ⟨_, _, _, hab, _⟩ := hraw_c2R j a b f2 h
      change ({P.outsideFace iL, P.outsideFace iM, P.outsideFace iR} : Finset D.Face).card =
        1 + ({a, b} : Finset (Fin D.m)).card
      rw [h3, Finset.card_pair hab]
  have hsso_cover :
      (Finset.univ.biUnion fun j => (stepKind j).ssoSet (R.outerRingFace j)) = ssoFaces D := by
    have hsub : (Finset.univ.biUnion fun j => (stepKind j).ssoSet (R.outerRingFace j)) ⊆ ssoFaces D := by
      refine Finset.biUnion_subset.mpr fun j _ f hf => ?_
      obtain ⟨i, rfl, _⟩ := hsso_elem j f hf
      exact houtside_mem_sso i
    have hcard_lhs :
        (Finset.univ.biUnion fun j => (stepKind j).ssoSet (R.outerRingFace j)).card = shellCount D := by
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hsso_disj j₁ j₂ hne)]
      calc (∑ j : Fin R.k, ((stepKind j).ssoSet (R.outerRingFace j)).card)
          = ∑ j : Fin R.k, (1 + ((rawStep j).pocketSites).card) :=
              Finset.sum_congr rfl fun j _ => hsso_card j
        _ = R.k + ∑ j : Fin R.k, ((rawStep j).pocketSites).card := by
              rw [Finset.sum_add_distrib]; simp
        _ = R.k + (Finset.univ.biUnion fun j => (rawStep j).pocketSites).card := by
              rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hraw_pocket_disj j₁ j₂ hne)]
        _ = R.k + (pureShellSites D).card := by rw [hraw_pocket_cover]
        _ = shellCount D := by
              have hu := deepShellSites_union_pureShellSites D
              have hds : (deepShellSites D).card = R.k := by
                rw [← R.ring_surj, Finset.card_image_of_injective _ R.ring_inj, Finset.card_univ,
                  Fintype.card_fin]
              calc R.k + (pureShellSites D).card
                  = (deepShellSites D).card + (pureShellSites D).card := by rw [hds]
                _ = (deepShellSites D ∪ pureShellSites D).card :=
                      (Finset.card_union_of_disjoint hu.2).symm
                _ = shellCount D := by rw [hu.1]; rfl
    have hcard_rhs : (ssoFaces D).card = shellCount D := by
      rw [hsso_patch_eq]; exact DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.ssoFaces_card_eq P
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs, hcard_rhs])
  -- Entry/exit owner formulas on `stepKind j`
  have hentry_eq (j : Fin R.k) :
      (stepKind j).entryOwner = supIdx P (idxOf (R.ring j) (R.ring_mem_shell j)) := by
    dsimp only [stepKind]
    cases h : rawStep j with
    | c0 o => exact (hstep_rim_c0 j o h).2.2.symm
    | c1 _ => rfl
    | c2L _ _ _ => rfl
    | c2R _ _ _ => rfl
  have hexit_eq (j : Fin R.k) :
      (stepKind j).exitOwner =
        supIdx P ((finRotate P.size).symm (idxOf (R.ring (finRotate R.k j))
          (R.ring_mem_shell (finRotate R.k j)))) := by
    let iL := idxOf (R.ring j) (R.ring_mem_shell j)
    let iM := finRotate P.size iL
    let iR := finRotate P.size iM
    let iNext := idxOf (R.ring (finRotate R.k j)) (R.ring_mem_shell (finRotate R.k j))
    dsimp only [stepKind]
    cases h : rawStep j with
    | c0 o =>
      have hr := hstep_rim_c0 j o h
      have hrot : finRotate P.size iL = iNext := hidxOf_eq (hs := R.ring_mem_shell _) hr.1
      have hprev : (finRotate P.size).symm iNext = iL := by
        rw [← hrot]; exact (finRotate P.size).symm_apply_apply iL
      rw [hprev]; exact hr.2.2.symm
    | c1 t =>
      have hr := hstep_rim_c1 j t h
      have hrot : finRotate P.size iM = iNext := hidxOf_eq (hs := R.ring_mem_shell _) hr.2
      have hprev : (finRotate P.size).symm iNext = iM := by
        rw [← hrot]; exact (finRotate P.size).symm_apply_apply iM
      rw [hprev]; rfl
    | c2L a b f2 =>
      have hr := hstep_rim_c2L j a b f2 h
      have hrot : finRotate P.size iR = iNext := hidxOf_eq (hs := R.ring_mem_shell _) hr.2.2
      have hprev : (finRotate P.size).symm iNext = iR := by
        rw [← hrot]; exact (finRotate P.size).symm_apply_apply iR
      rw [hprev]; rfl
    | c2R a b f2 =>
      have hr := hstep_rim_c2R j a b f2 h
      have hrot : finRotate P.size iR = iNext := hidxOf_eq (hs := R.ring_mem_shell _) hr.2.2
      have hprev : (finRotate P.size).symm iNext = iR := by
        rw [← hrot]; exact (finRotate P.size).symm_apply_apply iR
      rw [hprev]; rfl
  exact
    { ring := R
      hClean := hClean
      hNoChord := hNoChord
      stepKind := stepKind
      step_valid := hstep_valid
      pocket_disj := fun j₁ j₂ hne => by rw [hpocket_eq, hpocket_eq]; exact hraw_pocket_disj j₁ j₂ hne
      pocket_cover := by
        simpa only [hpocket_eq] using hraw_pocket_cover
      sss_disj := fun j₁ j₂ hne => by rw [hsss_eq, hsss_eq]; exact hraw_sss_disj j₁ j₂ hne
      sss_cover := by
        simpa only [hsss_eq] using hraw_sss_cover
      sso_disj := hsso_disj
      sso_cover := hsso_cover
      fanStart := fanStart
      fan_edges := fun s hs => by
        have hfan := clean_outer_fan_structure D hT hCore P hClean (idxOf s hs)
        have hshE := hfan.2.2.1
        rw [hvertex_idxOf s hs] at hshE
        simp only [fanStart, hs, ↓reduceDIte]
        rw [hshE]
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨t.val, t.isLt, rfl⟩
        · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
      ring_fan_start := fun j => by
        have hsh := R.ring_mem_shell j
        simp only [fanStart, hsh, ↓reduceDIte]
        have hprev := hexit_eq (ringPrev R.k_pos j)
        have hrot : finRotate R.k (ringPrev R.k_pos j) = j := finRotate_ringPrev R.k_pos j
        rw [hprev]
        congr 2
        exact P.vertex.injective (by rw [hvertex_idxOf _ hsh, hvertex_idxOf _ (R.ring_mem_shell _), hrot])
      ring_fan_end := fun j => by
        have hsh := R.ring_mem_shell j
        simp only [fanStart, hsh, ↓reduceDIte]
        have hfan := clean_outer_fan_structure D hT hCore P hClean (idxOf (R.ring j) hsh)
        have hstep := hfan.1
        rw [hvertex_idxOf (R.ring j) hsh] at hstep
        rw [hstep, hentry_eq j]
      pocket_fans := fun j => by
        let iL := idxOf (R.ring j) (R.ring_mem_shell j)
        let iM := finRotate P.size iL
        let iR := finRotate P.size iM
        dsimp only [stepKind]
        cases h : rawStep j with
        | c0 _ => trivial
        | c1 t =>
          have hc := hraw_c1 j t h
          have hr := hstep_rim_c1 j t h
          have htSh : t ∈ ShellSites D := (Finset.mem_filter.mp hc.2.2.1).1
          have hiM_eq : idxOf t htSh = iM := (hidxOf_eq (hs := htSh) hr.1).symm
          have hfan := clean_outer_fan_structure D hT hCore P hClean iM
          have hstep := hfan.1; rw [hr.1] at hstep
          have hprev : (finRotate P.size).symm iM = iL := (finRotate P.size).symm_apply_apply iL
          rw [hprev] at hstep
          simp only [fanStart, htSh, ↓reduceDIte, hiM_eq, hprev]
          exact ⟨rfl, hstep⟩
        | c2L a b f2 =>
          have hc := hraw_c2L j a b f2 h
          have hr := hstep_rim_c2L j a b f2 h
          have haSh : a ∈ ShellSites D := (Finset.mem_filter.mp hc.2.1).1
          have hbSh : b ∈ ShellSites D := (Finset.mem_filter.mp hc.2.2.1).1
          have hiM_eq : idxOf a haSh = iM := (hidxOf_eq (hs := haSh) hr.1).symm
          have hiR_eq : idxOf b hbSh = iR := (hidxOf_eq (hs := hbSh) hr.2.1).symm
          have hfanA := clean_outer_fan_structure D hT hCore P hClean iM
          have hstepA := hfanA.1; rw [hr.1] at hstepA
          have hprevA : (finRotate P.size).symm iM = iL := (finRotate P.size).symm_apply_apply iL
          rw [hprevA] at hstepA
          have hfanB := clean_outer_fan_structure D hT hCore P hClean iR
          have hstepB := hfanB.1; rw [hr.2.1] at hstepB
          have hprevB : (finRotate P.size).symm iR = iM := (finRotate P.size).symm_apply_apply iM
          rw [hprevB] at hstepB
          simp only [fanStart, haSh, hbSh, ↓reduceDIte, hiM_eq, hiR_eq, hprevA, hprevB]
          exact ⟨rfl, hstepA, rfl, hstepB⟩
        | c2R a b f2 =>
          have hc := hraw_c2R j a b f2 h
          have hr := hstep_rim_c2R j a b f2 h
          have haSh : a ∈ ShellSites D := (Finset.mem_filter.mp hc.2.1).1
          have hbSh : b ∈ ShellSites D := (Finset.mem_filter.mp hc.2.2.1).1
          have hiM_eq : idxOf b hbSh = iM := (hidxOf_eq (hs := hbSh) hr.1).symm
          have hiR_eq : idxOf a haSh = iR := (hidxOf_eq (hs := haSh) hr.2.1).symm
          have hfanB := clean_outer_fan_structure D hT hCore P hClean iM
          have hstepB := hfanB.1; rw [hr.1] at hstepB
          have hprevB : (finRotate P.size).symm iM = iL := (finRotate P.size).symm_apply_apply iL
          rw [hprevB] at hstepB
          have hfanA := clean_outer_fan_structure D hT hCore P hClean iR
          have hstepA := hfanA.1; rw [hr.2.1] at hstepA
          have hprevA : (finRotate P.size).symm iR = iM := (finRotate P.size).symm_apply_apply iM
          rw [hprevA] at hstepA
          simp only [fanStart, haSh, hbSh, ↓reduceDIte, hiM_eq, hiR_eq, hprevB, hprevA]
          exact ⟨rfl, hstepB, rfl, hstepA⟩ }

/-- Equivalent wrapper accepting `singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card`
directly instead of the pointwise max-degree bound. -/
def d1PocketDecomposition_of_cover_pureCard (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hCard : singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card) :
    D1PocketDecomposition D :=
  d1PocketDecomposition_of_cover D hT hR hNoChord hCore
    ((pureShell_maxDeg_le_one_iff D).mpr hCard)

/-- Exact step-count identification on ANY `decomp: D1PocketDecomposition D`:
`c1StepCount decomp = singlePocketCount D` and `c2StepCount decomp = doublePocketCount D`
whenever `CoreBlockCover D` and max pure-shell degree `≤ 1` hold. -/
theorem d1PocketDecomposition_counts_eq_of_decomp (D : RadialStrictVoronoiCover 30 radius)
    (hR : RegimeD1Clean D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (decomp : D1PocketDecomposition D) :
    c1StepCount decomp = singlePocketCount D ∧
    c2StepCount decomp = doublePocketCount D := by
  -- Every `c1` step's pocket vertex lies in `singlePocketSites D` and every `c2` step's
  -- pocket pair lies in `doublePocketSites D`.
  have hc1_sub :
      (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC1 = true).biUnion
        (fun j => (decomp.stepKind j).pocketSites) ⊆ singlePocketSites D := by
    refine Finset.biUnion_subset.mpr fun j hj => ?_
    have h1 := (Finset.mem_filter.mp hj).2
    have hv := decomp.step_valid j
    cases hsk : decomp.stepKind j with
    | c0 _ => rw [hsk] at h1; cases h1
    | c1 t oL oR fL fR =>
      rw [hsk] at hv
      intro x hx; simp only [D1StepKind.pocketSites, Finset.mem_singleton] at hx; rw [hx]
      -- `t` has `fanDegree t ≥ 1` and its only two rim/interior neighbors are `uL, uR ∈ deepShellSites`,
      -- wait: check via `decomp.sss_cover` / `hNoP3`! Actually `t` is adjacent to no pure-shell site:
      -- in `d1PocketDecomposition_of_cover`, `c1` came directly from `R.outerRingApex j ∈ singlePocketSites D`.
      refine Finset.mem_filter.mpr ⟨hv.1, fun w hwP hadj => ?_⟩
      -- If `w ∈ pureShellSites D` were adjacent to `t`, then by `hNoP3` `{t, w} ∈ doublePocketEdges D`,
      -- so `t ∈ doublePocketSites D`, contradicting `R.outerRingApex j = t` being `c1`.
      have hdeg := hNoP3 t hv.1
      have h1t : (neighbors D.center t ∩ pureShellSites D).card = 1 :=
        le_antisymm hdeg (Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hwP⟩⟩)
      have hnT : neighbors D.center t ∩ pureShellSites D = {w} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj, hwP⟩)) hdeg).symm
      have hnW : neighbors D.center w ∩ pureShellSites D = {t} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadj.symm, hv.1⟩))
          (hNoP3 w hwP)).symm
      have heD : ({t, w} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
        Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center t w).mpr hadj,
          t, w, hv.1, hwP, hadj.1, rfl, hnT, hnW⟩
      -- Locate the `f2` face `{uL/uR, t, w}` from `doublePocket_attaches_to_unique_ring_step`:
      -- its vertices are all in `ShellSites D`, so `f2 ∈ sssFaces D`, yet `f2 ∉ decomp.sss_cover`.
      obtain ⟨j', a, haP, hpair, hab, _, hLR⟩ :=
        doublePocket_attaches_to_unique_ring_step decomp.ring hCore heD
      have ht_in : t ∈ ({a, decomp.ring.outerRingApex j'} : Finset (Fin D.m)) := by rw [← hpair]; simp
      have ht_ne_a : t ≠ a := by
        intro hEq
        have hsp := decomp.ring.outerRingApex_spec j
        have huv : decomp.ring.ring j ≠ decomp.ring.ring (finRotate decomp.ring.k j) :=
          decomp.ring.ring_inj.ne (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j).symm
        have h2t : 2 ≤ (neighbors D.center t ∩ deepShellSites D).card := by
          have hsub : ({decomp.ring.ring j, decomp.ring.ring (finRotate decomp.ring.k j)} :
              Finset (Fin D.m)) ⊆ neighbors D.center t ∩ deepShellSites D := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr
                ⟨mem_neighbors.mpr (adjacent_of_face D (decomp.ring.outerRingFace j)
                  (hv.2.1 ▸ hsp.2.2.2.2.1.symm) (hv.2.1 ▸ hsp.1) hsp.2.2.1), decomp.ring.ring_mem_deepShell j⟩
            · exact Finset.mem_inter.mpr
                ⟨mem_neighbors.mpr (adjacent_of_face D (decomp.ring.outerRingFace j)
                  (hv.2.1 ▸ hsp.2.2.2.2.2.1.symm) (hv.2.1 ▸ hsp.1) hsp.2.1),
                 decomp.ring.ring_mem_deepShell (finRotate decomp.ring.k j)⟩
          calc 2 = ({decomp.ring.ring j, decomp.ring.ring (finRotate decomp.ring.k j)} :
                  Finset (Fin D.m)).card := (Finset.card_pair huv).symm
            _ ≤ _ := Finset.card_le_card hsub
        have h1a : (neighbors D.center a ∩ deepShellSites D).card = 1 := by
          rcases hLR with ⟨hL, _⟩ | ⟨hR', _⟩
          · rw [hL, Finset.card_singleton]
          · rw [hR', Finset.card_singleton]
        rw [hEq] at h2t; omega
      have htap : t = decomp.ring.outerRingApex j' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        exact ht_in.resolve_left ht_ne_a
      have hjj' : j = j' :=
        outerRingApex_distinct_on_pureShell decomp.ring (hv.2.1.symm ▸ hv.1) (hv.2.1.trans htap)
      subst hjj'
      have hgetF2 : ∃ f2 : D.Face, f2 ∈ sssFaces D ∧ a ∈ f2.val ∧ t ∈ f2.val := by
        rcases hLR with ⟨_, f2, hf2⟩ | ⟨_, f2, hf2⟩
        · refine ⟨f2, ?_, by rw [hf2]; simp, by rw [hf2, ← htap]; simp⟩
          have hsh : ∀ v ∈ f2.val, v ∈ ShellSites D := by
            intro v hv'; rw [hf2] at hv'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl | rfl
            · exact decomp.ring.ring_mem_shell j
            · exact (Finset.mem_filter.mp (htap ▸ hv.1)).1
            · exact (Finset.mem_filter.mp haP).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.disjoint_left.mpr fun v hv' hd =>
              Finset.disjoint_left.mp (disjoint_shell_deep D) (hsh v hv') hd⟩, ?_⟩
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv'; exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (Finset.mem_inter.mp hv').2 (hsh v (Finset.mem_inter.mp hv').1)
        · refine ⟨f2, ?_, by rw [hf2]; simp, by rw [hf2, ← htap]; simp⟩
          have hsh : ∀ v ∈ f2.val, v ∈ ShellSites D := by
            intro v hv'; rw [hf2] at hv'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl | rfl
            · exact decomp.ring.ring_mem_shell (finRotate decomp.ring.k j)
            · exact (Finset.mem_filter.mp (htap ▸ hv.1)).1
            · exact (Finset.mem_filter.mp haP).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.disjoint_left.mpr fun v hv' hd =>
              Finset.disjoint_left.mp (disjoint_shell_deep D) (hsh v hv') hd⟩, ?_⟩
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv'; exact Finset.disjoint_left.mp (disjoint_boundary_shell D)
            (Finset.mem_inter.mp hv').2 (hsh v (Finset.mem_inter.mp hv').1)
      obtain ⟨f2, hf2SSS, haF2, htF2⟩ := hgetF2
      rw [← decomp.sss_cover, Finset.mem_biUnion] at hf2SSS
      obtain ⟨j2, _, hf2In⟩ := hf2SSS
      have hsubP : ∀ u ∈ f2.val, u ∈ pureShellSites D → u ∈ (decomp.stepKind j2).pocketSites := by
        intro u huF huP
        have hv2 := decomp.step_valid j2
        cases hsk2 : decomp.stepKind j2 with
        | c0 _ => rw [hsk2] at hf2In; simp [D1StepKind.sssSet] at hf2In
        | c1 t2 _ _ _ _ =>
          rw [hsk2] at hf2In hv2; simp only [D1StepKind.sssSet, Finset.mem_singleton] at hf2In
          rw [hf2In, decomp.ring.outerRingFace_val j2] at huF
          simp only [Finset.mem_insert, Finset.mem_singleton] at huF
          rcases huF with rfl | rfl | rfl
          · simp [D1StepKind.pocketSites, hv2.2.1]
          · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
              (decomp.ring.ring_mem_deepShell _) huP).elim
          · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
              (decomp.ring.ring_mem_deepShell _) huP).elim
        | c2L a2 b2 _ _ _ f2' _ _ _ =>
          rw [hsk2] at hf2In hv2; simp only [D1StepKind.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf2In
          rcases hf2In with rfl | rfl
          · rw [decomp.ring.outerRingFace_val j2] at huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with rfl | rfl | rfl
            · simp [D1StepKind.pocketSites, hv2.2.2.2.1]
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
          · have hdir2 := hv2.2.2.2.2.2.1
            have huV : u ∈ ({b2, decomp.ring.ring j2, a2} : Finset (Fin D.m)) := by
              have hne1 : b2 ≠ decomp.ring.ring j2 := hv2.2.2.2.1 ▸ (decomp.ring.outerRingApex_spec j2).2.2.2.2.1.symm
              have hne2 : decomp.ring.ring j2 ≠ a2 := fun h =>
                Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                  (decomp.ring.ring_mem_deepShell j2) (h ▸ hv2.1)
              rw [face_val_eq_of_directedEdges D hne1 hne2 hv2.2.2.1.symm hdir2] at huF
              exact huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huV
            rcases huV with rfl | rfl | rfl
            · simp [D1StepKind.pocketSites]
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
            · simp [D1StepKind.pocketSites]
        | c2R a2 b2 _ _ _ f2' _ _ _ =>
          rw [hsk2] at hf2In hv2; simp only [D1StepKind.sssSet, Finset.mem_insert, Finset.mem_singleton] at hf2In
          rcases hf2In with rfl | rfl
          · rw [decomp.ring.outerRingFace_val j2] at huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with rfl | rfl | rfl
            · simp [D1StepKind.pocketSites, hv2.2.2.2.1]
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
          · have hdir2 := hv2.2.2.2.2.2.1
            have huV : u ∈ ({decomp.ring.ring (finRotate decomp.ring.k j2), b2, a2} : Finset (Fin D.m)) := by
              have hne1 : decomp.ring.ring (finRotate decomp.ring.k j2) ≠ b2 :=
                hv2.2.2.2.1 ▸ (decomp.ring.outerRingApex_spec j2).2.2.2.2.2.1
              have hne2 : decomp.ring.ring (finRotate decomp.ring.k j2) ≠ a2 := fun h =>
                Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                  (decomp.ring.ring_mem_deepShell _) (h ▸ hv2.1)
              rw [face_val_eq_of_directedEdges D hne1 hv2.2.2.1.symm hne2 hdir2] at huF
              exact huF
            simp only [Finset.mem_insert, Finset.mem_singleton] at huV
            rcases huV with rfl | rfl | rfl
            · exact (Finset.disjoint_left.mp (deepShellSites_union_pureShellSites D).2
                (decomp.ring.ring_mem_deepShell _) huP).elim
            · simp [D1StepKind.pocketSites]
            · simp [D1StepKind.pocketSites]
      have htInJ2 := hsubP t htF2 hv.1
      have haInJ2 := hsubP a haF2 haP
      have hj2Eq : j2 = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (decomp.pocket_disj j2 j hne) htInJ2
          (by rw [hsk]; simp [D1StepKind.pocketSites])
      rw [hj2Eq, hsk] at haInJ2
      simp only [D1StepKind.pocketSites, Finset.mem_singleton] at haInJ2
      exact ht_ne_a haInJ2.symm
    | c2L _ _ _ _ _ _ _ _ _ => rw [hsk] at h1; cases h1
    | c2R _ _ _ _ _ _ _ _ _ => rw [hsk] at h1; cases h1
  have hc2_sub :
      (Finset.univ.filter fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true).biUnion
        (fun j => (decomp.stepKind j).pocketSites) ⊆ doublePocketSites D := by
    refine Finset.biUnion_subset.mpr fun j hj => ?_
    have h2 := (Finset.mem_filter.mp hj).2
    have hv := decomp.step_valid j
    cases hsk : decomp.stepKind j with
    | c0 _ => rw [hsk] at h2; cases h2
    | c1 _ _ _ _ _ => rw [hsk] at h2; cases h2
    | c2L a b _ _ _ f2 _ _ _ =>
      rw [hsk] at hv
      have hadjAB : VoronoiAdjacent D.center a b := by
        have hdir := hv.2.2.2.2.2.1
        obtain ⟨_, _, haF, hbF, _⟩ :=
          directed_edge_owners D.normalizedCover f2 (a := a) (b := b) (by rw [hdir]; simp)
        exact adjacent_of_face D f2 hv.2.2.1 haF hbF
      have hnA : neighbors D.center a ∩ pureShellSites D = {b} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjAB, hv.2.1⟩))
          (hNoP3 a hv.1)).symm
      have hnB : neighbors D.center b ∩ pureShellSites D = {a} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjAB.symm, hv.1⟩))
          (hNoP3 b hv.2.1)).symm
      have heD : ({a, b} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
        Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center a b).mpr hadjAB,
          a, b, hv.1, hv.2.1, hv.2.2.1, rfl, hnA, hnB⟩
      intro x hx; exact Finset.mem_biUnion.mpr ⟨{a, b}, heD, hx⟩
    | c2R a b _ _ _ f2 _ _ _ =>
      rw [hsk] at hv
      have hadjBA : VoronoiAdjacent D.center b a := by
        have hdir := hv.2.2.2.2.2.1
        obtain ⟨_, _, hbF, haF, _⟩ :=
          directed_edge_owners D.normalizedCover f2 (a := b) (b := a) (by rw [hdir]; simp)
        exact adjacent_of_face D f2 hv.2.2.1.symm hbF haF
      have hnA : neighbors D.center a ∩ pureShellSites D = {b} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjBA.symm, hv.2.1⟩))
          (hNoP3 a hv.1)).symm
      have hnB : neighbors D.center b ∩ pureShellSites D = {a} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨mem_neighbors.mpr hadjBA, hv.1⟩))
          (hNoP3 b hv.2.1)).symm
      have heD : ({a, b} : Finset (Fin D.m)) ∈ doublePocketEdges D :=
        Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff D.center a b).mpr hadjBA.symm,
          a, b, hv.1, hv.2.1, hv.2.2.1, rfl, hnA, hnB⟩
      intro x hx; exact Finset.mem_biUnion.mpr ⟨{a, b}, heD, hx⟩
  have hc1_le : c1StepCount decomp ≤ singlePocketCount D := by
    have hcard := Finset.card_le_card hc1_sub
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => decomp.pocket_disj j₁ j₂ hne)] at hcard
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin decomp.ring.k => (decomp.stepKind j).isC1 = true),
        ((decomp.stepKind j).pocketSites).card) = c1StepCount decomp := by
      calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin decomp.ring.k => (decomp.stepKind j).isC1 = true), 1 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have h1 := (Finset.mem_filter.mp hj).2
              cases hsk : decomp.stepKind j with
              | c0 _ => rw [hsk] at h1; cases h1
              | c1 _ _ _ _ _ => simp [D1StepKind.pocketSites]
              | c2L _ _ _ _ _ _ _ _ _ => rw [hsk] at h1; cases h1
              | c2R _ _ _ _ _ _ _ _ _ => rw [hsk] at h1; cases h1
        _ = c1StepCount decomp := by simp [c1StepCount]
    rw [hsum] at hcard; exact hcard
  have hc2_le : 2 * c2StepCount decomp ≤ 2 * doublePocketCount D := by
    have hcard := Finset.card_le_card hc2_sub
    rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => decomp.pocket_disj j₁ j₂ hne),
      doublePocketSites_card] at hcard
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true),
        ((decomp.stepKind j).pocketSites).card) = 2 * c2StepCount decomp := by
      calc _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin decomp.ring.k => (decomp.stepKind j).isC2 = true), 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have h2 := (Finset.mem_filter.mp hj).2
              have hv := decomp.step_valid j
              cases hsk : decomp.stepKind j with
              | c0 _ => rw [hsk] at h2; cases h2
              | c1 _ _ _ _ _ => rw [hsk] at h2; cases h2
              | c2L a b _ _ _ _ _ _ _ =>
                rw [hsk] at hv; simp [D1StepKind.pocketSites, Finset.card_pair hv.2.2.1]
              | c2R a b _ _ _ _ _ _ _ =>
                rw [hsk] at hv; simp [D1StepKind.pocketSites, Finset.card_pair hv.2.2.1]
        _ = 2 * c2StepCount decomp := by simp [c2StepCount, Nat.mul_comm]
    rw [hsum] at hcard; exact hcard
  have hcons := (stepCount_conservation hR decomp).2.1
  have hpc := (pureShell_maxDeg_le_one_iff D).mp hNoP3
  have hpure := (DiskCovering.N30.Lower.Residual.OneDeep.Realization.pureShellSites_card_eq D hR decomp.ring.v0_mem_deep).2
  have hdeg : siteDegree D decomp.ring.v0 = decomp.ring.k := decomp.ring.hk_eq.symm
  rw [hdeg] at hpure
  omega

/-- Corollary specializing `d1PocketDecomposition_counts_eq_of_decomp` to
`d1PocketDecomposition_of_cover`. -/
theorem d1PocketDecomposition_counts_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1) :
    let decomp := d1PocketDecomposition_of_cover D hT hR hNoChord hCore hNoP3
    c1StepCount decomp = singlePocketCount D ∧
    c2StepCount decomp = doublePocketCount D :=
  d1PocketDecomposition_counts_eq_of_decomp D hR hCore hNoP3
    (d1PocketDecomposition_of_cover D hT hR hNoChord hCore hNoP3)

/-! ## Section 4: Exhaustive 40-Row Schema-`3011` Parameter Classification -/

/-- Pure parameter class identifying one of the `40` clean `d = 1` schema-`3011`
ring rows (`B, k, h, hasZeroFan, gTMode, c2Mode, r0Mode, c2Side`). -/
structure D1RowClass where
  B : Nat
  k : Nat
  h : Nat
  hasZeroFan : Bool
  gTMode : GTMode
  c2Mode : C2Mode
  r0Mode : R0Mode
  c2Side : C2Side
  deriving DecidableEq, Repr

/-- Exact `40` clean `d = 1` schema-`3011` row parameter classes (`18` on `B = 17`
and `22` on `B = 18`), ordered identically to the unified ring certificate corpus. -/
def d1Clean40RowClasses : List D1RowClass :=
  [ ⟨17, 5, 5, false, .all,  .all, .all, .all⟩
  , ⟨17, 6, 4, false, .all,  .all, .all, .all⟩
  , ⟨17, 6, 5, false, .all,  .all, .all, .all⟩
  , ⟨17, 6, 6, false, .all,  .all, .all, .all⟩
  , ⟨17, 7, 4, false, .all,  .all, .all, .all⟩
  , ⟨17, 7, 5, false, .all,  .all, .all, .all⟩
  , ⟨17, 8, 2, false, .all,  .all, .all, .all⟩
  , ⟨17, 8, 3, false, .all,  .all, .all, .all⟩
  , ⟨17, 8, 4, false, .all,  .all, .all, .all⟩
  , ⟨18, 5, 5, false, .all,  .all, .all, .all⟩
  , ⟨18, 6, 5, false, .all,  .all, .all, .all⟩
  , ⟨18, 7, 4, false, .all,  .all, .all, .all⟩
  , ⟨18, 8, 2, false, .all,  .all, .all, .all⟩
  , ⟨17, 5, 5, true,  .all,  .all, .all, .all⟩
  , ⟨17, 6, 6, true,  .all,  .all, .all, .all⟩
  , ⟨17, 7, 3, false, .all,  .all, .all, .all⟩
  , ⟨17, 7, 4, true,  .all,  .all, .all, .all⟩
  , ⟨17, 7, 5, true,  .all,  .all, .all, .all⟩
  , ⟨17, 8, 2, true,  .all,  .all, .all, .all⟩
  , ⟨17, 8, 3, true,  .all,  .all, .all, .all⟩
  , ⟨17, 8, 4, true,  .all,  .all, .all, .all⟩
  , ⟨18, 5, 5, true,  .all,  .all, .all, .all⟩
  , ⟨18, 7, 4, true,  .all,  .all, .all, .all⟩
  , ⟨18, 8, 2, true,  .all,  .all, .all, .all⟩
  , ⟨17, 6, 5, true,  .all,  .all, .all, .all⟩
  , ⟨18, 6, 4, false, .all,  .all, .all, .all⟩
  , ⟨18, 6, 5, true,  .all,  .all, .all, .all⟩
  , ⟨18, 7, 3, false, .all,  .all, .all, .all⟩
  , ⟨18, 7, 3, true,  .tle2, .all, .all, .all⟩
  , ⟨18, 7, 3, true,  .tge3, .all, .all, .side2L⟩
  , ⟨18, 7, 3, true,  .tge3, .all, .all, .side2R⟩
  , ⟨18, 6, 4, true,  .tge3, .m0p, .all, .all⟩
  , ⟨18, 6, 4, true,  .tge3, .mp0, .all, .all⟩
  , ⟨18, 6, 4, true,  .tge3, .mpp, .all, .all⟩
  , ⟨18, 6, 4, true,  .tle2, .all, .all, .all⟩
  , ⟨18, 6, 4, true,  .tge3, .m00, .eq2, .side2L⟩
  , ⟨18, 6, 4, true,  .tge3, .m00, .eq2, .side2R⟩
  , ⟨18, 6, 4, true,  .tge3, .m00, .ge3, .all⟩
  , ⟨18, 8, 3, false, .all,  .all, .all, .all⟩
  , ⟨18, 8, 3, true,  .all,  .all, .all, .all⟩
  ]

theorem d1Clean40RowClasses_length : d1Clean40RowClasses.length = 40 := by
  decide +kernel

theorem d1Clean40RowClasses_nodup : d1Clean40RowClasses.Nodup := by
  decide +kernel

/-- Certificate header alignment with a `D1RowClass`. -/
def D1RowClass.matchesCert (row : D1RowClass) (cert : D1RingLeafCert) : Prop :=
  cert.nTarget = 30 ∧
  cert.B = row.B ∧
  cert.k = row.k ∧
  cert.h = row.h ∧
  cert.hasZeroFan = row.hasZeroFan ∧
  cert.gTMode = row.gTMode ∧
  cert.c2Mode = row.c2Mode ∧
  cert.r0Mode = row.r0Mode ∧
  cert.c2Side = row.c2Side

/-- Structural matching predicate between a pocket decomposition `decomp` and a
`D1RowClass` parameter class (exact header-only counterpart of `MatchesD1Row`). -/
structure MatchesD1RowClass {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (row : D1RowClass) : Prop where
  B_eq : row.B = D.B
  k_eq : row.k = decomp.ring.k
  h_eq : row.h = c1StepCount decomp + c2StepCount decomp
  zeroFan_iff : row.hasZeroFan = true ↔ 1 ≤ zeroFanCount D
  gT_match :
    match row.gTMode with
    | .all => True
    | .tle2 => ∀ j : Fin decomp.ring.k, ∀ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR → fanDegree D t ≤ 2
    | .tge3 => ∃ j : Fin decomp.ring.k, ∃ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR ∧ 3 ≤ fanDegree D t
  c2Mode_match :
    match row.c2Mode with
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
    match row.r0Mode with
    | .all => True
    | .eq2 => row.c2Mode = .m00 ∧ ringZeroFanCount decomp = 2
    | .ge3 => row.c2Mode = .m00 ∧ 3 ≤ ringZeroFanCount decomp
  c2Side_match :
    match row.c2Side with
    | .all => True
    | .side2L => ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2R = false
    | .side2R => ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2L = false

/-- Transfer `MatchesD1RowClass decomp row` + `row.matchesCert cert` to
`OneDeepRealization.MatchesD1Row decomp cert`. -/
theorem matchesD1Row_of_class {D : RadialStrictVoronoiCover 30 radius}
    {decomp : D1PocketDecomposition D} {row : D1RowClass} {cert : D1RingLeafCert}
    (hCert : row.matchesCert cert) (hMatch : MatchesD1RowClass decomp row) :
    MatchesD1Row decomp cert where
  nTarget_eq := hCert.1
  B_eq := hCert.2.1.trans hMatch.B_eq
  k_eq := hCert.2.2.1.trans hMatch.k_eq
  h_eq := hCert.2.2.2.1.trans hMatch.h_eq
  zeroFan_iff := by rw [hCert.2.2.2.2.1]; exact hMatch.zeroFan_iff
  gT_match := by rw [hCert.2.2.2.2.2.1]; exact hMatch.gT_match
  c2Mode_match := by rw [hCert.2.2.2.2.2.2.1]; exact hMatch.c2Mode_match
  r0Mode_match := by
    rw [hCert.2.2.2.2.2.2.2.1]
    have hr := hMatch.r0Mode_match
    cases h : row.r0Mode with
    | all => trivial
    | eq2 => rw [h] at hr; exact ⟨hCert.2.2.2.2.2.2.1.trans hr.1, hr.2⟩
    | ge3 => rw [h] at hr; exact ⟨hCert.2.2.2.2.2.2.1.trans hr.1, hr.2⟩
  c2Side_match := by rw [hCert.2.2.2.2.2.2.2.2]; exact hMatch.c2Side_match

/-- Automatic `2 ≤ ringZeroFanCount decomp` whenever `c2StepCount decomp = 1`
and both endpoints of the unique `c2` step have zero boundary fan (`c2Mode = .m00`). -/
theorem two_le_ringZeroFanCount_of_c2_m00 {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D)
    (hc2 : c2StepCount decomp = 1)
    (hm00 : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
      fanDegree D (decomp.ring.ring j) = 0 ∧
      fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) = 0) :
    2 ≤ ringZeroFanCount decomp := by
  obtain ⟨j0, hj0Eq⟩ := Finset.card_eq_one.mp hc2
  have hj0 : (decomp.stepKind j0).isC2 = true :=
    (Finset.mem_filter.mp (show j0 ∈ Finset.univ.filter (fun j : Fin decomp.ring.k =>
      (decomp.stepKind j).isC2 = true) by rw [hj0Eq]; simp)).2
  have h00 := hm00 j0 hj0
  have hne : j0 ≠ finRotate decomp.ring.k j0 :=
    (finRotate_ne_self_of_two_le (by have := decomp.ring.hk5; omega) j0).symm
  have hsub : ({j0, finRotate decomp.ring.k j0} : Finset (Fin decomp.ring.k)) ⊆
      Finset.univ.filter (fun j => fanDegree D (decomp.ring.ring j) = 0) := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h00.2⟩
  calc 2 = ({j0, finRotate decomp.ring.k j0} : Finset (Fin decomp.ring.k)).card :=
          (Finset.card_pair hne).symm
    _ ≤ ringZeroFanCount decomp := Finset.card_le_card hsub

/-- Automatic chirality split (`side2L` vs `side2R`) whenever `c2StepCount decomp = 1`. -/
theorem c2Side_split_of_c2_eq_one {D : RadialStrictVoronoiCover 30 radius}
    (decomp : D1PocketDecomposition D) (hc2 : c2StepCount decomp = 1) :
    (∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2R = false) ∨
    (∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2L = false) := by
  obtain ⟨j0, hj0Eq⟩ := Finset.card_eq_one.mp hc2
  have hj0_only : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true → j = j0 := by
    intro j hj
    have hm : j ∈ ({j0} : Finset (Fin decomp.ring.k)) := by
      rw [← hj0Eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.mem_singleton.mp hm
  have hj0_c2 : (decomp.stepKind j0).isC2 = true :=
    (Finset.mem_filter.mp (show j0 ∈ Finset.univ.filter (fun j : Fin decomp.ring.k =>
      (decomp.stepKind j).isC2 = true) by rw [hj0Eq]; simp)).2
  cases hsk : decomp.stepKind j0 with
  | c0 _ => rw [hsk] at hj0_c2; cases hj0_c2
  | c1 _ _ _ _ _ => rw [hsk] at hj0_c2; cases hj0_c2
  | c2L _ _ _ _ _ _ _ _ _ =>
    left; intro j
    by_cases hjj : j = j0
    · subst hjj; rw [hsk]; rfl
    · cases hj' : decomp.stepKind j with
      | c0 _ => rfl
      | c1 _ _ _ _ _ => rfl
      | c2L _ _ _ _ _ _ _ _ _ => rfl
      | c2R _ _ _ _ _ _ _ _ _ =>
        exact (hjj (hj0_only j (by rw [hj']; rfl))).elim
  | c2R _ _ _ _ _ _ _ _ _ =>
    right; intro j
    by_cases hjj : j = j0
    · subst hjj; rw [hsk]; rfl
    · cases hj' : decomp.stepKind j with
      | c0 _ => rfl
      | c1 _ _ _ _ _ => rfl
      | c2L _ _ _ _ _ _ _ _ _ =>
        exact (hjj (hj0_only j (by rw [hj']; rfl))).elim
      | c2R _ _ _ _ _ _ _ _ _ => rfl

/-- **Exhaustiveness of the 40 Clean `d = 1` Row Classes (`d1_40_rows_exhaustive`)**:
for EVERY clean `d = 1` cover `D` (`RegimeD1Clean D`) with `decomp: D1PocketDecomposition D`
on the clean `d = 1` ring domain (`D.B ∈ {17, 18}`, `decomp.ring.k ≤ 8`,
`c2StepCount decomp ≤ 1`), `decomp` matches at least one row class
`row ∈ d1Clean40RowClasses` (covering every `(B, k, h, hasZeroFan, gTMode, c2Mode,
r0Mode, c2Side)` sub-split, including the 3-way split on `(18, 7, 3)` and the
7-way split on `(18, 6, 4)`). -/
theorem d1_40_rows_exhaustive {D : RadialStrictVoronoiCover 30 radius}
    (hR : RegimeD1Clean D) (decomp : D1PocketDecomposition D)
    (hB : D.B = 17 ∨ D.B = 18) (hk8 : decomp.ring.k ≤ 8)
    (hc2 : c2StepCount decomp ≤ 1) :
    ∃ row ∈ d1Clean40RowClasses, MatchesD1RowClass decomp row := by
  have hk5 : 5 ≤ decomp.ring.k := decomp.ring.hk5
  obtain ⟨hsum_k, hsum_pure, _⟩ := stepCount_conservation hR decomp
  let c1 := c1StepCount decomp
  let c2 := c2StepCount decomp
  let h := c1 + c2
  have hh_le_k : h ≤ decomp.ring.k := by dsimp only [h, c1, c2]; omega
  have hzf_cases : (zeroFanCount D = 0 ∧ (false = true ↔ 1 ≤ zeroFanCount D)) ∨
      (1 ≤ zeroFanCount D ∧ (true = true ↔ 1 ≤ zeroFanCount D)) := by
    by_cases hz : zeroFanCount D = 0
    · exact Or.inl ⟨hz, by simp [hz]⟩
    · exact Or.inr ⟨by omega, by simp; omega⟩
  have hgt_cases :
      (∀ j : Fin decomp.ring.k, ∀ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR → fanDegree D t ≤ 2) ∨
      (∃ j : Fin decomp.ring.k, ∃ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR ∧ 3 ≤ fanDegree D t) := by
    by_cases hgt : ∃ j : Fin decomp.ring.k, ∃ t oL oR fL fR,
        decomp.stepKind j = .c1 t oL oR fL fR ∧ 3 ≤ fanDegree D t
    · exact Or.inr hgt
    · left; intro j t oL oR fL fR hsk
      by_contra hlt; exact hgt ⟨j, t, oL, oR, fL, fR, hsk, by omega⟩
  -- Helper matching any unsplit `(B, k, h, zf)` row in `d1Clean40RowClasses`
  have hmk_plain (B0 k0 h0 : Nat) (zf : Bool)
      (hMem : (⟨B0, k0, h0, zf, .all, .all, .all, .all⟩ : D1RowClass) ∈ d1Clean40RowClasses)
      (hB0 : B0 = D.B) (hk0 : k0 = decomp.ring.k) (hh0 : h0 = h)
      (hzf : zf = true ↔ 1 ≤ zeroFanCount D) :
      ∃ row ∈ d1Clean40RowClasses, MatchesD1RowClass decomp row :=
    ⟨⟨B0, k0, h0, zf, .all, .all, .all, .all⟩, hMem,
      ⟨hB0, hk0, hh0, hzf, trivial, trivial, trivial, trivial⟩⟩
  rcases hB with hB17 | hB18
  · -- `B = 17`: `c1 + 2 c2 = 12 - k`, `h = 12 - k - c2 ≤ k`, `5 ≤ k ≤ 8`, `c2 ≤ 1`
    have hk_cases : decomp.ring.k = 6 ∨ decomp.ring.k = 7 ∨ decomp.ring.k = 8 := by omega
    rcases hk_cases with hk6 | hk7 | hk8'
    · have hh_cases : h = 6 ∨ h = 5 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh6 | hh5 <;> rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
      · exact hmk_plain 17 6 6 false (by decide +kernel) hB17.symm hk6.symm hh6.symm hzf
      · exact hmk_plain 17 6 6 true (by decide +kernel) hB17.symm hk6.symm hh6.symm hzf
      · exact hmk_plain 17 6 5 false (by decide +kernel) hB17.symm hk6.symm hh5.symm hzf
      · exact hmk_plain 17 6 5 true (by decide +kernel) hB17.symm hk6.symm hh5.symm hzf
    · have hh_cases : h = 5 ∨ h = 4 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh5 | hh4 <;> rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
      · exact hmk_plain 17 7 5 false (by decide +kernel) hB17.symm hk7.symm hh5.symm hzf
      · exact hmk_plain 17 7 5 true (by decide +kernel) hB17.symm hk7.symm hh5.symm hzf
      · exact hmk_plain 17 7 4 false (by decide +kernel) hB17.symm hk7.symm hh4.symm hzf
      · exact hmk_plain 17 7 4 true (by decide +kernel) hB17.symm hk7.symm hh4.symm hzf
    · have hh_cases : h = 4 ∨ h = 3 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh4 | hh3 <;> rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
      · exact hmk_plain 17 8 4 false (by decide +kernel) hB17.symm hk8'.symm hh4.symm hzf
      · exact hmk_plain 17 8 4 true (by decide +kernel) hB17.symm hk8'.symm hh4.symm hzf
      · exact hmk_plain 17 8 3 false (by decide +kernel) hB17.symm hk8'.symm hh3.symm hzf
      · exact hmk_plain 17 8 3 true (by decide +kernel) hB17.symm hk8'.symm hh3.symm hzf
  · -- `B = 18`: `c1 + 2 c2 = 11 - k`, `h = 11 - k - c2 ≤ k`, `5 ≤ k ≤ 8`, `c2 ≤ 1`
    have hk_cases : decomp.ring.k = 5 ∨ decomp.ring.k = 6 ∨
        decomp.ring.k = 7 ∨ decomp.ring.k = 8 := by omega
    rcases hk_cases with hk5' | hk6 | hk7 | hk8'
    · have hh5 : h = 5 := by dsimp only [h, c1, c2]; omega
      rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
      · exact hmk_plain 18 5 5 false (by decide +kernel) hB18.symm hk5'.symm hh5.symm hzf
      · exact hmk_plain 18 5 5 true (by decide +kernel) hB18.symm hk5'.symm hh5.symm hzf
    · have hh_cases : h = 5 ∨ h = 4 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh5 | hh4
      · rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
        · exact hmk_plain 18 6 5 false (by decide +kernel) hB18.symm hk6.symm hh5.symm hzf
        · exact hmk_plain 18 6 5 true (by decide +kernel) hB18.symm hk6.symm hh5.symm hzf
      · -- `(18, 6, 4)` (`c1 = 3, c2 = 1`): 8-row exhaustive split (`no0` + 7 `has0` sub-rows).
        have hc2_eq1 : c2StepCount decomp = 1 := by dsimp only [h, c1, c2] at hh4; omega
        rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
        · exact hmk_plain 18 6 4 false (by decide +kernel) hB18.symm hk6.symm hh4.symm hzf
        · rcases hgt_cases with htle2 | htge3
          · exact ⟨⟨18, 6, 4, true, .tle2, .all, .all, .all⟩, by decide +kernel,
              ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htle2, trivial, trivial, trivial⟩⟩
          · -- Split on the unique `c2` step's two endpoint fan degrees (`00 / 0p / p0 / pp`)
            obtain ⟨j0, hj0Eq⟩ := Finset.card_eq_one.mp hc2_eq1
            have hj0_only : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true → j = j0 := by
              intro j hj
              exact Finset.mem_singleton.mp (by rw [← hj0Eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
            by_cases hgL : fanDegree D (decomp.ring.ring j0) = 0
            · by_cases hgR : fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j0)) = 0
              · -- `c2Mode = .m00` → automatic `2 ≤ ringZeroFanCount decomp` → `eq2` (`2L/2R`) or `ge3`.
                have hm00 : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
                    fanDegree D (decomp.ring.ring j) = 0 ∧
                    fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) = 0 := fun j hj => by
                  rw [hj0_only j hj]; exact ⟨hgL, hgR⟩
                have hr2 := two_le_ringZeroFanCount_of_c2_m00 decomp hc2_eq1 hm00
                by_cases hreq2 : ringZeroFanCount decomp = 2
                · rcases c2Side_split_of_c2_eq_one decomp hc2_eq1 with h2L | h2R
                  · exact ⟨⟨18, 6, 4, true, .tge3, .m00, .eq2, .side2L⟩, by decide +kernel,
                      ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hm00⟩, ⟨rfl, hreq2⟩, h2L⟩⟩
                  · exact ⟨⟨18, 6, 4, true, .tge3, .m00, .eq2, .side2R⟩, by decide +kernel,
                      ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hm00⟩, ⟨rfl, hreq2⟩, h2R⟩⟩
                · exact ⟨⟨18, 6, 4, true, .tge3, .m00, .ge3, .all⟩, by decide +kernel,
                    ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hm00⟩, ⟨rfl, by omega⟩, trivial⟩⟩
              · -- `c2Mode = .m0p`
                have hm0p : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
                    fanDegree D (decomp.ring.ring j) = 0 ∧
                    1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) := fun j hj => by
                  rw [hj0_only j hj]; exact ⟨hgL, by omega⟩
                exact ⟨⟨18, 6, 4, true, .tge3, .m0p, .all, .all⟩, by decide +kernel,
                  ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hm0p⟩, trivial, trivial⟩⟩
            · by_cases hgR : fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j0)) = 0
              · -- `c2Mode = .mp0`
                have hmp0 : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
                    1 ≤ fanDegree D (decomp.ring.ring j) ∧
                    fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) = 0 := fun j hj => by
                  rw [hj0_only j hj]; exact ⟨by omega, hgR⟩
                exact ⟨⟨18, 6, 4, true, .tge3, .mp0, .all, .all⟩, by decide +kernel,
                  ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hmp0⟩, trivial, trivial⟩⟩
              · -- `c2Mode = .mpp`
                have hmpp : ∀ j : Fin decomp.ring.k, (decomp.stepKind j).isC2 = true →
                    1 ≤ fanDegree D (decomp.ring.ring j) ∧
                    1 ≤ fanDegree D (decomp.ring.ring (finRotate decomp.ring.k j)) := fun j hj => by
                  rw [hj0_only j hj]; exact ⟨by omega, by omega⟩
                exact ⟨⟨18, 6, 4, true, .tge3, .mpp, .all, .all⟩, by decide +kernel,
                  ⟨hB18.symm, hk6.symm, hh4.symm, hzf, htge3, ⟨hc2_eq1, hmpp⟩, trivial, trivial⟩⟩
    · have hh_cases : h = 4 ∨ h = 3 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh4 | hh3
      · rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
        · exact hmk_plain 18 7 4 false (by decide +kernel) hB18.symm hk7.symm hh4.symm hzf
        · exact hmk_plain 18 7 4 true (by decide +kernel) hB18.symm hk7.symm hh4.symm hzf
      · -- `(18, 7, 3)` (`c1 = 2, c2 = 1`): 4-row exhaustive split (`no0`, `tle2`, `tge3+2L`, `tge3+2R`).
        have hc2_eq1 : c2StepCount decomp = 1 := by dsimp only [h, c1, c2] at hh3; omega
        rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
        · exact hmk_plain 18 7 3 false (by decide +kernel) hB18.symm hk7.symm hh3.symm hzf
        · rcases hgt_cases with htle2 | htge3
          · exact ⟨⟨18, 7, 3, true, .tle2, .all, .all, .all⟩, by decide +kernel,
              ⟨hB18.symm, hk7.symm, hh3.symm, hzf, htle2, trivial, trivial, trivial⟩⟩
          · rcases c2Side_split_of_c2_eq_one decomp hc2_eq1 with h2L | h2R
            · exact ⟨⟨18, 7, 3, true, .tge3, .all, .all, .side2L⟩, by decide +kernel,
                ⟨hB18.symm, hk7.symm, hh3.symm, hzf, htge3, trivial, trivial, h2L⟩⟩
            · exact ⟨⟨18, 7, 3, true, .tge3, .all, .all, .side2R⟩, by decide +kernel,
                ⟨hB18.symm, hk7.symm, hh3.symm, hzf, htge3, trivial, trivial, h2R⟩⟩
    · have hh_cases : h = 3 ∨ h = 2 := by dsimp only [h, c1, c2]; omega
      rcases hh_cases with hh3 | hh2 <;> rcases hzf_cases with ⟨_, hzf⟩ | ⟨_, hzf⟩
      · exact hmk_plain 18 8 3 false (by decide +kernel) hB18.symm hk8'.symm hh3.symm hzf
      · exact hmk_plain 18 8 3 true (by decide +kernel) hB18.symm hk8'.symm hh3.symm hzf
      · exact hmk_plain 18 8 2 false (by decide +kernel) hB18.symm hk8'.symm hh2.symm hzf
      · exact hmk_plain 18 8 2 true (by decide +kernel) hB18.symm hk8'.symm hh2.symm hzf

/-- **Full Clean `d = 1` Regime Exhaustiveness (`d1_clean_regime_exhaustive`)**:
every clean `d = 1` cover `D` (`ResidualTarget D`, `RegimeD1Clean D`) with
`decomp: D1PocketDecomposition D` and `c2StepCount decomp ≤ 1` falls into
exactly one of the five clean `d = 1` discharge regimes:
1. `B ∈ {15, 16}` (OB2 `d1CleanB1516`),
2. `B = 19` (K4 flow-duality slices),
3. `B = 17 ∧ k = 9` (K4 flow-duality slices),
4. `(B = 17 ∧ 10 ≤ k) ∨ (B = 18 ∧ 9 ≤ k)` (`deep_star_deg_cap`), or
5. one of the `40` schema-`3011` unified ring rows (`d1Clean40RowClasses`). -/
theorem d1_clean_regime_exhaustive {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D) (decomp : D1PocketDecomposition D)
    (hc2 : c2StepCount decomp ≤ 1) :
    (D.B = 15 ∨ D.B = 16) ∨
    D.B = 19 ∨
    (D.B = 17 ∧ decomp.ring.k = 9) ∨
    ((D.B = 17 ∧ 10 ≤ decomp.ring.k) ∨ (D.B = 18 ∧ 9 ≤ decomp.ring.k)) ∨
    (∃ row ∈ d1Clean40RowClasses, MatchesD1RowClass decomp row) := by
  have hBmem := hT.2.2.2.2 hR.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
  by_cases hB1516 : D.B = 15 ∨ D.B = 16
  · exact Or.inl hB1516
  · by_cases hB19' : D.B = 19
    · exact Or.inr (Or.inl hB19')
    · have hB1718 : D.B = 17 ∨ D.B = 18 := by rcases hBmem with h | h | h | h | h <;> omega
      by_cases hk8 : decomp.ring.k ≤ 8
      · exact Or.inr (Or.inr (Or.inr (Or.inr (d1_40_rows_exhaustive hR decomp hB1718 hk8 hc2))))
      · rcases hB1718 with h17 | h18
        · by_cases hk9 : decomp.ring.k = 9
          · exact Or.inr (Or.inr (Or.inl ⟨h17, hk9⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h17, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h18, by omega⟩))))

/-! ## Section 5: Evaluator-Agnostic K2 Oracle Bridge (`CertifiedK2Oracle` → `K2OracleCertified`) -/

/-- Evaluator-agnostic shifted face oracle certificate wrapping ANY `K2FaceCert`
(from `BoxTree`, `autoCheckFace`, or any proved-sound fast evaluator via
`CertifiedK2Oracle.ofFastEvaluators`) together with non-negative Lagrange multipliers
`(lm0..nu2, kp)` and optional Eq. `(M)` edge-0 shift `muM`. -/
structure ShiftedFaceK2Cert (spBase : FaceSpec) (isEqm : Bool) (muM : ℚ)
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
    K2FaceCert
      ⟨spBase.p0, spBase.p1, spBase.p2,
       spBase.l0 + lm0 - kp - (if isEqm then muM else 0),
       spBase.l1 + lm1,
       spBase.l2 + lm2,
       spBase.m0 + nu0,
       spBase.m1 + nu1,
       spBase.m2 + nu2,
       spOrdered⟩
      baseBoundRaw
  bound_le :
    (baseBoundRaw : ℝ) / (S : ℝ)
      - (lm0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ) ^ 2 - (nu0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ)
      - (lm1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ) ^ 2 - (nu1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ)
      - (lm2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ) ^ 2 - (nu2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ)
      + (kp : ℝ) * (e0Ub : ℝ) ^ 2
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Embed any `OneDeepRealization.ShiftedFaceOracleCert` into `ShiftedFaceK2Cert`. -/
def ShiftedFaceK2Cert.ofOracleCert {spBase : FaceSpec} {isEqm : Bool} {muM : ℚ}
    {q0 q1 q2 e0CapSq : Option ℚ} {boundRaw : Int}
    (C : ShiftedFaceOracleCert spBase isEqm muM q0 q1 q2 e0CapSq boundRaw) :
    ShiftedFaceK2Cert spBase isEqm muM q0 q1 q2 e0CapSq boundRaw :=
  { lm0 := C.lm0, lm1 := C.lm1, lm2 := C.lm2
    nu0 := C.nu0, nu1 := C.nu1, nu2 := C.nu2
    kp := C.kp, e0Ub := C.e0Ub, baseBoundRaw := C.baseBoundRaw, spOrdered := C.spOrdered
    lm0_nonneg := C.lm0_nonneg, lm1_nonneg := C.lm1_nonneg, lm2_nonneg := C.lm2_nonneg
    nu0_nonneg := C.nu0_nonneg, nu1_nonneg := C.nu1_nonneg, nu2_nonneg := C.nu2_nonneg
    kp_nonneg := C.kp_nonneg, e0Ub_nonneg := C.e0Ub_nonneg
    q0_gate := C.q0_gate, q1_gate := C.q1_gate, q2_gate := C.q2_gate
    kp_gate := C.kp_gate, kp_cap := C.kp_cap
    cert := by
      rcases C.cert.2 with ⟨t, ht⟩ | ⟨d, hd⟩
      · exact K2FaceCert.ofCheckTree C.cert.1 ht
      · exact K2FaceCert.ofAutoCheck C.cert.1 hd
    bound_le := C.bound_le }

/-- Soundness of `ShiftedFaceK2Cert`: transfers ANY `K2FaceCert` (including fast
evaluators) directly to `physicalTriangleWeight spBase - (if isEqm then muM * e0² else 0) ≤ boundRaw / S`. -/
theorem ShiftedFaceK2Cert.sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {spBase : FaceSpec} {isEqm : Bool} {muM : ℚ}
    {q0 q1 q2 e0CapSq : Option ℚ} {boundRaw : Int}
    (C : ShiftedFaceK2Cert spBase isEqm muM q0 q1 q2 e0CapSq boundRaw)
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
    rw [div_pow, DiskCovering.Geometry.Basic.length_sq,
      show sqNorm (vsub a b) = sqDist a b from rfl]; ring
  let spShift : FaceSpec :=
    ⟨spBase.p0, spBase.p1, spBase.p2,
     spBase.l0 + C.lm0 - C.kp - (if isEqm then muM else 0),
     spBase.l1 + C.lm1, spBase.l2 + C.lm2,
     spBase.m0 + C.nu0, spBase.m1 + C.nu1, spBase.m2 + C.nu2, C.spOrdered⟩
  have hbase : physicalTriangleWeight spShift p0 p1 p2 ≤ (C.baseBoundRaw : ℝ) / (S : ℝ) :=
    C.cert.physicalTriangleWeight_le D hU f h01 h12 h02 hv0 hv1 hv2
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

/-- Evaluator-agnostic shifted boundary oracle certificate wrapping ANY
`K2BoundaryCert` (from `BoxTree`, `autoCheckBoundary`, or any proved-sound fast
evaluator via `CertifiedK2Oracle.ofFastEvaluators`) together with non-negative
radial-cut Lagrange multipliers `(gil, gih, gjl, gjh)` and optional Eq. `(M)` shift. -/
structure ShiftedBndK2Cert (spBase : BoundarySpec) (isEqm : Bool) (muM : ℚ)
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
  hlmax : (4 : ℝ) ≤ (spBase.lMaxSq : ℝ)
  cert :
    K2BoundaryCert
      ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
       spBase.p1i + gil - gih,
       spBase.p1j - gjl + gjh - (if isEqm then muM * s0Rat / 2 else 0),
       spBase.p2i,
       spBase.p2j + (if isEqm then muM / 4 else 0),
       spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
      baseBoundRaw
  bound_le :
    (baseBoundRaw : ℝ) / (S : ℝ)
      - (gil : ℝ) * ((li.getD 0 : ℚ) : ℝ) + (gih : ℝ) * ((hi.getD 0 : ℚ) : ℝ)
      - (gjl : ℝ) * ((lj.getD 0 : ℚ) : ℝ) + (gjh : ℝ) * ((hj.getD 0 : ℚ) : ℝ)
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Embed any `OneDeepRealization.ShiftedBndOracleCert` into `ShiftedBndK2Cert`. -/
def ShiftedBndK2Cert.ofOracleCert {spBase : BoundarySpec} {isEqm : Bool} {muM : ℚ}
    {li hi lj hj : Option ℚ} {boundRaw : Int}
    (C : ShiftedBndOracleCert spBase isEqm muM li hi lj hj boundRaw) :
    ShiftedBndK2Cert spBase isEqm muM li hi lj hj boundRaw :=
  { gil := C.gil, gih := C.gih, gjl := C.gjl, gjh := C.gjh, baseBoundRaw := C.baseBoundRaw
    gil_nonneg := C.gil_nonneg, gih_nonneg := C.gih_nonneg
    gjl_nonneg := C.gjl_nonneg, gjh_nonneg := C.gjh_nonneg
    li_gate := C.li_gate, hi_gate := C.hi_gate, lj_gate := C.lj_gate, hj_gate := C.hj_gate
    hlmax := C.cert.2.1
    cert := by
      rcases C.cert.2.2 with ⟨t, ht⟩ | ⟨d, hd⟩
      · exact K2BoundaryCert.ofCheckTree C.cert.1 ht
      · exact K2BoundaryCert.ofAutoCheck C.cert.1 hd
    bound_le := C.bound_le }

/-- Soundness of `ShiftedBndK2Cert`: transfers ANY `K2BoundaryCert` directly to
`boundaryEdgeWeight spBase - (if isEqm then muM * (sj²/4 - (7 - Q0) sj / 2) else 0) ≤ boundRaw / S`. -/
theorem ShiftedBndK2Cert.sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) {spBase : BoundarySpec} {isEqm : Bool} {muM : ℚ}
    {li hi lj hj : Option ℚ} {boundRaw : Int}
    (C : ShiftedBndK2Cert spBase isEqm muM li hi lj hj boundRaw)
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
  have hbase : boundaryEdgeWeight spShift D k (D.boundary.next k) ≤ (C.baseBoundRaw : ℝ) / (S : ℝ) :=
    C.cert.ordinary_boundary_le D hU C.hlmax k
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

/-- Evaluator-agnostic certificate-level K2 oracle package for a `D1RingLeafCert`,
generalizing `OneDeepRealization.OracleCertified` from `BoxTree`/`autoCheck`
to ANY `Oracles.OracleAdapter.CertifiedK2Oracle` (including fast proved-sound evaluators). -/
structure K2OracleCertified (cert : D1RingLeafCert) where
  den_pos : 0 < cert.den
  denPi_pos : 0 < cert.denPi
  muM_nonneg : 0 ≤ cert.muM
  mu0_nonneg : cert.hasZeroFan = true → 0 ≤ cert.mu0
  muT3_nonneg : cert.gTMode = .tge3 → 0 ≤ cert.muT3
  muR0_nonneg : cert.r0Mode = .ge3 → 0 ≤ cert.muR0
  params : D1DualParams cert
  faceCert : ∀ st : D1SpecStep, st.Legal cert params → ∀ fk ∈ st.faceKeys,
    ShiftedFaceK2Cert (params.baseFaceSpec fk) (faceIsEqm fk)
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (faceEdgeLowerCut params.roleCuts fk 0)
      (faceEdgeLowerCut params.roleCuts fk 1)
      (faceEdgeLowerCut params.roleCuts fk 2)
      (faceE0CapSq params.roleCuts fk)
      (cert.faceBounds.getD (params.faceIdx fk) 0)
  bndCert : ∀ st : D1SpecStep, st.Legal cert params → ∀ bk ∈ st.bndKeys,
    ShiftedBndK2Cert (params.baseBndSpec bk) (decide (bk.2.1 = .r2c0))
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (cutToRat (roleLoCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleHiCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleLoCut (params.roleCuts bk.2.1) bk.2.2))
      (cutToRat (roleHiCut (params.roleCuts bk.2.1) bk.2.2))
      (cert.bndBounds.getD (params.bndIdx bk) 0)
  transComplete : ∀ st : D1SpecStep, st.Legal cert params →
    ∃ tr ∈ cert.transitions.toList, MatchesTransition cert tr (st.toTransition cert params)

/-- Canonical embedding of `OneDeepRealization.OracleCertified` into `K2OracleCertified`. -/
def OracleCertified.toK2OracleCertified {cert : D1RingLeafCert}
    (hCert : OracleCertified cert) : K2OracleCertified cert where
  den_pos := hCert.den_pos
  denPi_pos := hCert.denPi_pos
  muM_nonneg := hCert.muM_nonneg
  mu0_nonneg := hCert.mu0_nonneg
  muT3_nonneg := hCert.muT3_nonneg
  muR0_nonneg := hCert.muR0_nonneg
  params := hCert.params
  faceCert st hleg fk hfk := ShiftedFaceK2Cert.ofOracleCert (hCert.faceCert st hleg fk hfk)
  bndCert st hleg bk hbk := ShiftedBndK2Cert.ofOracleCert (hCert.bndCert st hleg bk hbk)
  transComplete := hCert.transComplete

/-- Single shifted-face slot matching a base `FaceSpec` with non-negative
Lagrange multipliers `(lm0..nu2, kp)` and optional Eq. `(M)` shift `muM`
to an index `idx` in an external K2 oracle table `(faceSpec, faceBounds)`. -/
structure D1ShiftedFaceSlot (faceSpec : Nat → FaceSpec) (faceBounds : Array Int)
    (spBase : FaceSpec) (isEqm : Bool) (muM : ℚ)
    (q0 q1 q2 e0CapSq : Option ℚ) (boundRaw : Int) where
  idx : Nat
  lm0 : ℚ
  lm1 : ℚ
  lm2 : ℚ
  nu0 : ℚ
  nu1 : ℚ
  nu2 : ℚ
  kp : ℚ
  e0Ub : ℚ
  spOrdered : Bool
  idx_lt : idx < faceBounds.size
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
  spec_eq :
    faceSpec idx =
      ⟨spBase.p0, spBase.p1, spBase.p2,
       spBase.l0 + lm0 - kp - (if isEqm then muM else 0),
       spBase.l1 + lm1, spBase.l2 + lm2,
       spBase.m0 + nu0, spBase.m1 + nu1, spBase.m2 + nu2, spOrdered⟩
  bound_le :
    (faceBounds.getD idx 0 : ℝ) / (S : ℝ)
      - (lm0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ) ^ 2 - (nu0 : ℝ) * ((q0.getD 0 : ℚ) : ℝ)
      - (lm1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ) ^ 2 - (nu1 : ℝ) * ((q1.getD 0 : ℚ) : ℝ)
      - (lm2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ) ^ 2 - (nu2 : ℝ) * ((q2.getD 0 : ℚ) : ℝ)
      + (kp : ℝ) * (e0Ub : ℝ) ^ 2
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Single shifted-boundary slot matching a base `BoundarySpec` with non-negative
radial-cut multipliers `(gil, gih, gjl, gjh)` and optional Eq. `(M)` shift `muM`
to an index `idx` in an external K2 oracle table `(bndSpec, bndBounds)`. -/
structure D1ShiftedBndSlot (bndSpec : Nat → BoundarySpec) (bndBounds : Array Int)
    (spBase : BoundarySpec) (isEqm : Bool) (muM : ℚ)
    (li hi lj hj : Option ℚ) (boundRaw : Int) where
  idx : Nat
  gil : ℚ
  gih : ℚ
  gjl : ℚ
  gjh : ℚ
  idx_lt : idx < bndBounds.size
  gil_nonneg : 0 ≤ gil
  gih_nonneg : 0 ≤ gih
  gjl_nonneg : 0 ≤ gjl
  gjh_nonneg : 0 ≤ gjh
  li_gate : li = none → gil = 0
  hi_gate : hi = none → gih = 0
  lj_gate : lj = none → gjl = 0
  hj_gate : hj = none → gjh = 0
  hlmax : (4 : ℝ) ≤ (spBase.lMaxSq : ℝ)
  spec_eq :
    bndSpec idx =
      ⟨spBase.qNum, spBase.qDen, spBase.L, spBase.pi, spBase.pj, spBase.lx, spBase.le,
       spBase.p1i + gil - gih,
       spBase.p1j - gjl + gjh - (if isEqm then muM * s0Rat / 2 else 0),
       spBase.p2i,
       spBase.p2j + (if isEqm then muM / 4 else 0),
       spBase.wi, spBase.wj, spBase.enforceLo, spBase.cutMult, spBase.lMaxSq⟩
  bound_le :
    (bndBounds.getD idx 0 : ℝ) / (S : ℝ)
      - (gil : ℝ) * ((li.getD 0 : ℚ) : ℝ) + (gih : ℝ) * ((hi.getD 0 : ℚ) : ℝ)
      - (gjl : ℝ) * ((lj.getD 0 : ℚ) : ℝ) + (gjh : ℝ) * ((hj.getD 0 : ℚ) : ℝ)
      ≤ (boundRaw : ℝ) / (S : ℝ)

/-- Pure shifted-oracle slot wiring between a `D1RingLeafCert` and an external
oracle table `(faceSpec, faceBounds, bndSpec, bndBounds)`: records the
non-negative Lagrange multipliers and slot indices matching each shifted
`FaceSpec` / `BoundarySpec` to its certified oracle slot. -/
structure D1ShiftedK2Wiring (cert : D1RingLeafCert)
    (faceSpec : Nat → FaceSpec) (faceBounds : Array Int)
    (bndSpec : Nat → BoundarySpec) (bndBounds : Array Int) where
  den_pos : 0 < cert.den
  denPi_pos : 0 < cert.denPi
  muM_nonneg : 0 ≤ cert.muM
  mu0_nonneg : cert.hasZeroFan = true → 0 ≤ cert.mu0
  muT3_nonneg : cert.gTMode = .tge3 → 0 ≤ cert.muT3
  muR0_nonneg : cert.r0Mode = .ge3 → 0 ≤ cert.muR0
  params : D1DualParams cert
  transComplete : ∀ st : D1SpecStep, st.Legal cert params →
    ∃ tr ∈ cert.transitions.toList, MatchesTransition cert tr (st.toTransition cert params)
  faceSlot : ∀ st : D1SpecStep, st.Legal cert params → ∀ fk ∈ st.faceKeys,
    D1ShiftedFaceSlot faceSpec faceBounds (params.baseFaceSpec fk) (faceIsEqm fk)
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (faceEdgeLowerCut params.roleCuts fk 0)
      (faceEdgeLowerCut params.roleCuts fk 1)
      (faceEdgeLowerCut params.roleCuts fk 2)
      (faceE0CapSq params.roleCuts fk)
      (cert.faceBounds.getD (params.faceIdx fk) 0)
  bndSlot : ∀ st : D1SpecStep, st.Legal cert params → ∀ bk ∈ st.bndKeys,
    D1ShiftedBndSlot bndSpec bndBounds (params.baseBndSpec bk) (decide (bk.2.1 = .r2c0))
      ((cert.muM : ℚ) / (cert.den : ℚ))
      (cutToRat (roleLoCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleHiCut (params.roleCuts bk.1.1) bk.1.2))
      (cutToRat (roleLoCut (params.roleCuts bk.2.1) bk.2.2))
      (cutToRat (roleHiCut (params.roleCuts bk.2.1) bk.2.2))
      (cert.bndBounds.getD (params.bndIdx bk) 0)

/-- **Direct Plug-In from `Oracles.OracleAdapter.CertifiedK2Oracle` to `K2OracleCertified`**:
connects ANY `CertifiedK2Oracle` (including `CertifiedK2Oracle.ofFastEvaluators`)
directly to `K2OracleCertified cert`. -/
def k2OracleCertified_of_certifiedK2Oracle {cert : D1RingLeafCert}
    {faceBounds bndBounds padBounds : Array Int}
    (O : CertifiedK2Oracle faceBounds bndBounds padBounds)
    (W : D1ShiftedK2Wiring cert O.faceSpec faceBounds O.bndSpec bndBounds) :
    K2OracleCertified cert where
  den_pos := W.den_pos
  denPi_pos := W.denPi_pos
  muM_nonneg := W.muM_nonneg
  mu0_nonneg := W.mu0_nonneg
  muT3_nonneg := W.muT3_nonneg
  muR0_nonneg := W.muR0_nonneg
  params := W.params
  faceCert st hleg fk hfk :=
    let sl := W.faceSlot st hleg fk hfk
    { lm0 := sl.lm0, lm1 := sl.lm1, lm2 := sl.lm2
      nu0 := sl.nu0, nu1 := sl.nu1, nu2 := sl.nu2
      kp := sl.kp, e0Ub := sl.e0Ub, baseBoundRaw := faceBounds.getD sl.idx 0, spOrdered := sl.spOrdered
      lm0_nonneg := sl.lm0_nonneg, lm1_nonneg := sl.lm1_nonneg, lm2_nonneg := sl.lm2_nonneg
      nu0_nonneg := sl.nu0_nonneg, nu1_nonneg := sl.nu1_nonneg, nu2_nonneg := sl.nu2_nonneg
      kp_nonneg := sl.kp_nonneg, e0Ub_nonneg := sl.e0Ub_nonneg
      q0_gate := sl.q0_gate, q1_gate := sl.q1_gate, q2_gate := sl.q2_gate
      kp_gate := sl.kp_gate, kp_cap := sl.kp_cap
      cert := sl.spec_eq ▸ O.faceCert sl.idx sl.idx_lt
      bound_le := sl.bound_le }
  bndCert st hleg bk hbk :=
    let sl := W.bndSlot st hleg bk hbk
    { gil := sl.gil, gih := sl.gih, gjl := sl.gjl, gjh := sl.gjh, baseBoundRaw := bndBounds.getD sl.idx 0
      gil_nonneg := sl.gil_nonneg, gih_nonneg := sl.gih_nonneg
      gjl_nonneg := sl.gjl_nonneg, gjh_nonneg := sl.gjh_nonneg
      li_gate := sl.li_gate, hi_gate := sl.hi_gate, lj_gate := sl.lj_gate, hj_gate := sl.hj_gate
      hlmax := sl.hlmax
      cert := sl.spec_eq ▸ O.bndCert sl.idx sl.idx_lt
      bound_le := sl.bound_le }
  transComplete := W.transComplete

/-- **Direct Plug-In from `Oracles.OracleAdapter.CertifiedK2BoxOracle` to `OneDeepRealization.OracleCertified`**:
connects any `BoxTree`/`autoCheck`-backed `CertifiedK2BoxOracle` directly to the
frozen `OneDeepRealization.OracleCertified cert` interface. -/
def oracleCertified_of_certifiedK2BoxOracle {cert : D1RingLeafCert}
    {faceBounds bndBounds padBounds : Array Int}
    (O : CertifiedK2BoxOracle faceBounds bndBounds padBounds)
    (W : D1ShiftedK2Wiring cert O.faceSpec faceBounds O.bndSpec bndBounds) :
    OracleCertified cert where
  den_pos := W.den_pos
  denPi_pos := W.denPi_pos
  muM_nonneg := W.muM_nonneg
  mu0_nonneg := W.mu0_nonneg
  muT3_nonneg := W.muT3_nonneg
  muR0_nonneg := W.muR0_nonneg
  params := W.params
  faceCert st hleg fk hfk :=
    let sl := W.faceSlot st hleg fk hfk
    { lm0 := sl.lm0, lm1 := sl.lm1, lm2 := sl.lm2
      nu0 := sl.nu0, nu1 := sl.nu1, nu2 := sl.nu2
      kp := sl.kp, e0Ub := sl.e0Ub, baseBoundRaw := faceBounds.getD sl.idx 0, spOrdered := sl.spOrdered
      lm0_nonneg := sl.lm0_nonneg, lm1_nonneg := sl.lm1_nonneg, lm2_nonneg := sl.lm2_nonneg
      nu0_nonneg := sl.nu0_nonneg, nu1_nonneg := sl.nu1_nonneg, nu2_nonneg := sl.nu2_nonneg
      kp_nonneg := sl.kp_nonneg, e0Ub_nonneg := sl.e0Ub_nonneg
      q0_gate := sl.q0_gate, q1_gate := sl.q1_gate, q2_gate := sl.q2_gate
      kp_gate := sl.kp_gate, kp_cap := sl.kp_cap
      cert := by
        have hbox := O.faceCert sl.idx sl.idx_lt
        rw [sl.spec_eq] at hbox
        exact ⟨hbox.hord, hbox.hcert⟩
      bound_le := sl.bound_le }
  bndCert st hleg bk hbk :=
    let sl := W.bndSlot st hleg bk hbk
    { gil := sl.gil, gih := sl.gih, gjl := sl.gjl, gjh := sl.gjh, baseBoundRaw := bndBounds.getD sl.idx 0
      gil_nonneg := sl.gil_nonneg, gih_nonneg := sl.gih_nonneg
      gjl_nonneg := sl.gjl_nonneg, gjh_nonneg := sl.gjh_nonneg
      li_gate := sl.li_gate, hi_gate := sl.hi_gate, lj_gate := sl.lj_gate, hj_gate := sl.hj_gate
      cert := by
        have hbox := O.bndCert sl.idx sl.idx_lt
        rw [sl.spec_eq] at hbox
        exact ⟨hbox.hQ, sl.hlmax, hbox.hcert⟩
      bound_le := sl.bound_le }
  transComplete := W.transComplete

/-! ## Section 6: Evaluator-Agnostic Physical Realization & Master Clean `d = 1` Exclusion -/

/-- Evaluator-agnostic `SOO` face & ordinary boundary-edge oracle bounds on `D`,
valid for ANY `hCert: K2OracleCertified cert` (including fast evaluators). -/
theorem boundaryEdge_k2Oracle_bounds {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert) (a : Fin D.B) :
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
  have ha_mem : a ∈ shellBoundaryEdges D s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [decomp.fan_edges s hs] at ha_mem
  obtain ⟨r, hr, ha_eq⟩ := Finset.mem_image.mp ha_mem
  rw [Finset.mem_range] at hr
  have hg1 : 1 ≤ fanDegree D s := by omega
  have hex_st : ∃ st : D1SpecStep, st.Legal cert P ∧ fk ∈ st.faceKeys ∧ bk ∈ st.bndKeys := by
    by_cases hmid : 1 ≤ r ∧ r + 1 < fanDegree D s
    · let idx := r - 1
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
    · have hfc_mem : ∀ (oS oE : Fin D.B), decomp.fanStart s = oS →
          ownerStep D (fanDegree D s) oS = oE →
          fk ∈ fanChoiceFaceKeys (ownerRoleOf decomp P oS) (ownerRoleOf decomp P oE) sl
            (physicalFanChoice decomp P s) ∧
          bk ∈ fanChoiceBndKeys (ownerRoleOf decomp P oS) (ownerRoleOf decomp P oE)
            (physicalFanChoice decomp P s) := by
        intro oS oE hS hE
        have hg0 : fanDegree D s ≠ 0 := by omega
        unfold physicalFanChoice
        simp only [hg0, ↓reduceIte]
        by_cases hg_eq1 : fanDegree D s = 1
        · simp only [hg_eq1, ↓reduceIte]
          have hr0 : r = 0 := by omega
          have ha_oS : a = oS := by rw [← ha_eq, hr0, ownerStep_zero_eq, hS]
          have hnext_oE : D.boundary.next oS = oE := by
            rw [← hE, hg_eq1]; exact (ownerStep_succ_eq D 0 oS).symm
          simp [fanChoiceFaceKeys, fanChoiceBndKeys, fk, bk, oL, oR, ha_oS, hnext_oE]
        · simp only [hg_eq1, ↓reduceIte]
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
  · have hFC := hCert.faceCert st hst_leg fk hfk_in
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
        · simp only [hR1, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ownerHalfEdgeCut_le_physical hT hR decomp P (D.boundary.next a)
            (mem_deepShellSites_of_shellKindOf_R decomp hs (hkind_eq.symm.trans hR1))
        · simp only [hR1, ↓reduceIte] at h; cases h)
      (fun qr h => by
        dsimp only [faceEdgeLowerCut, fk] at h
        by_cases hR1 : sl.1 = .R
        · simp only [hR1, ↓reduceIte, Option.some.injEq] at h; subst h
          rw [length_vsub_swap]
          exact ownerHalfEdgeCut_le_physical hT hR decomp P a
            (mem_deepShellSites_of_shellKindOf_R decomp hs (hkind_eq.symm.trans hR1))
        · simp only [hR1, ↓reduceIte] at h; cases h)
      (fun _ h => by simp [faceE0CapSq, fk] at h)
    rw [hEqW]
    simpa [faceIsEqm, fk] using hSnd
  · have hBC := hCert.bndCert st hst_leg bk hbk_in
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

private theorem stepFaces_k2_zss_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert)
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
  have hEq : dualFaceWeight (buildGlobalDualWeights decomp P) (decomp.ring.ringFaces j).val =
      physicalTriangleWeight
        (P.baseFaceSpec (.zss ek (min (fanDegree D uL) 2) (min (fanDegree D uR) 2)))
        (scaledCenter D decomp.ring.v0) (scaledCenter D uL) (scaledCenter D uR) := by
    have h0 := buildGlobalDualWeights_zssFaceWeight hT decomp P j
    dsimp only at h0
    cases hsk : decomp.stepKind j <;> simp only [hsk] at hek h0 <;> rw [hek] <;> exact h0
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

private theorem stepFaces_k2_sso_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert)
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
      · simp only [hR1, ↓reduceIte, Option.some.injEq] at h; subst h
        rw [length_vsub_swap]
        exact ownerHalfEdgeCut_le_physical hT hR decomp P o
          (mem_deepShellSites_of_shellKindOf_R decomp hsR (hkindR.symm.trans hR1))
      · simp only [hR1, ↓reduceIte] at h; cases h)
    (fun qr h => by
      dsimp only [faceEdgeLowerCut, fk] at h
      by_cases hR1 : (shellLabelOf decomp cert sL).1 = .R
      · simp only [hR1, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ownerHalfEdgeCut_le_physical hT hR decomp P o
          (mem_deepShellSites_of_shellKindOf_R decomp hsL (hkindL.symm.trans hR1))
      · simp only [hR1, ↓reduceIte] at h; cases h)
    hcap
  simp only [Rat.cast_div, Rat.cast_intCast] at hSnd
  dsimp only [P, fk] at hSnd ⊢
  rw [hEq]; exact hSnd

private theorem stepFaces_k2_sss_bound {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert)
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

/-- Evaluator-agnostic `ZSS` / `SSS` / `SSO` face oracle bounds per inner-ring step `j`. -/
theorem stepFaces_k2Oracle_bounds {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) {cert : D1RingLeafCert}
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert)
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
    have hZ := stepFaces_k2_zss_bound hT hR decomp hMatch hCert j .c0 (by rw [hsk])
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
    have hSSO := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) o uL uR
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
    have hZ := stepFaces_k2_zss_bound hT hR decomp hMatch hCert j .c1 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR])))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hE_sss : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) =
        {(uL, t), (t, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV_sss := positiveTriangle_of_directedEdges_eq D _ hne_uLt hne_uRt.symm hne_LR hE_sss
    have hSSS := stepFaces_k2_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR t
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
    have hSSO_L := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fL oL uL t huL_sh ht_sh hne_uLt .e1 false
      hv.2.2.2.1 hlx_L hle_L
      (by rw [hslL, hslT, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (by simp [P])))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fR oR t uR ht_sh huR_sh hne_uRt.symm .e1 false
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
    have hZ := stepFaces_k2_zss_bound hT hR decomp hMatch hCert j .c2 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR]))))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hSSSw := buildGlobalDualWeights_sss2LFaceWeights hT decomp hCert.params hsk
    have hE1 : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) = {(uL, b), (b, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV1 := positiveTriangle_of_directedEdges_eq D _ hne_uLb hne_uRb.symm hne_LR hE1
    have hSSS1 := stepFaces_k2_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR b
      hne_LR hne_uRb hne_uLb hV1.1 hV1.2.2.1 hV1.2.1 (.sss2aL gL gR (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.1 rfl rfl rfl rfl
    have hE2 : directedEdges (positiveTriangle fSSS2) = {(uL, a), (a, b), (b, uL)} := by
      rw [hv.2.2.2.2.2.1]; ext e; dsimp only [uL]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV2 := positiveTriangle_of_directedEdges_eq D _ hne_uLa hab hne_uLb hE2
    have hSSS2 := stepFaces_k2_sss_bound hT hR decomp hMatch hCert j fSSS2 uL b a hne_uLb hab.symm hne_uLa
      hV2.1 hV2.2.2.1 hV2.2.1 (.sss2bL gL (min (fanDegree D b) 2) (min (fanDegree D a) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.2 rfl rfl rfl rfl
    have hSSO_L := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fL oL uL a huL_sh ha_sh hne_uLa .RA false hv.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ha_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh ha_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).1])
      (by rw [hslL, hslA, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_M := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fM oM a b ha_sh hb_sh hab .AB false hv.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh hb_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ ha_sh hb_sh, (stepSSFlux_sum_c2L_edges decomp _ hsk).2.1])
      (by rw [hslA, hslB, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fR oR b uR hb_sh huR_sh hne_uRb.symm .RBo false hv.2.2.2.2.2.2.2.2.1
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
    have hZ := stepFaces_k2_zss_bound hT hR decomp hMatch hCert j .c2 (by rw [hsk])
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [gL, gR, uL, uR]))))
      (fun _ hc => by simp [faceE0CapSq] at hc)
    have hSSSw := buildGlobalDualWeights_sss2RFaceWeights hT decomp hCert.params hsk
    have hE1 : directedEdges (positiveTriangle (decomp.ring.outerRingFace j)) = {(uL, b), (b, uR), (uR, uL)} := by
      rw [decomp.ring.outerRingFace_edges j, hv.2.2.2.1]; ext e; dsimp only [uL, uR]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h) <;> simp only [h, true_or, or_true]
    have hV1 := positiveTriangle_of_directedEdges_eq D _ hne_uLb hne_uRb.symm hne_LR hE1
    have hSSS1 := stepFaces_k2_sss_bound hT hR decomp hMatch hCert j (decomp.ring.outerRingFace j) uL uR b
      hne_LR hne_uRb hne_uLb hV1.1 hV1.2.2.1 hV1.2.1 (.sss2aR gL gR (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.1 rfl rfl rfl rfl
    have hE2 : directedEdges (positiveTriangle fSSS2) = {(uR, b), (b, a), (a, uR)} := hv.2.2.2.2.2.1
    have hV2 := positiveTriangle_of_directedEdges_eq D _ hne_uRb hab.symm hne_uRa hE2
    have hSSS2 := stepFaces_k2_sss_bound hT hR decomp hMatch hCert j fSSS2 uR a b hne_uRa hab hne_uRb
      hV2.1 hV2.2.2.1 hV2.2.1 (.sss2bR gR (min (fanDegree D a) 2) (min (fanDegree D b) 2))
      (by rw [hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      hSSSw.2 rfl rfl rfl rfl
    have hSSO_L := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fL oL uL b huL_sh hb_sh hne_uLb .RBo false hv.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh hb_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ huL_sh hb_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).1])
      (by rw [hslL, hslB, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_M := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fM oM b a hb_sh ha_sh hab.symm .AB false hv.2.2.2.2.2.2.2.1
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh ha_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.1])
      (by dsimp only [buildGlobalDualWeights]; rw [buildEdgeFlux_SS_eq_sum decomp P _ _ _ _ hb_sh ha_sh, (stepSSFlux_sum_c2R_edges decomp _ hsk).2.1])
      (by rw [hslB, hslA, hfk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp [P]))))
      (fun _ h => by simp [faceE0CapSq] at h)
    have hSSO_R := stepFaces_k2_sso_bound hT hR decomp hMatch hCert j fR oR a uR ha_sh huR_sh hne_uRa.symm .RA false hv.2.2.2.2.2.2.2.2.1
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

set_option maxHeartbeats 800000 in
/-- **Evaluator-Agnostic Forward Realization (`d1PhysicalRing_of_k2Oracle`)**:
constructs `D1PhysicalRing D q30Num q30Den cert` from any `D1PocketDecomposition D`
and ANY `hCert: K2OracleCertified cert` (including fast evaluators plugged into
`Oracles.OracleAdapter.CertifiedK2Oracle`). -/
def d1PhysicalRing_of_k2Oracle (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D) (cert : D1RingLeafCert)
    (hMatch : MatchesD1Row decomp cert) (hCert : K2OracleCertified cert)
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
  let pickTr : D1SpecStep → D1Transition := fun st =>
    if h : st.Legal cert P then (hCert.transComplete st h).choose else st.toTransition cert P
  have hpick_mem (st : D1SpecStep) (h : st.Legal cert P) :
      pickTr st ∈ cert.transitions.toList ∧ MatchesTransition cert (pickTr st) (st.toTransition cert P) := by
    simp only [pickTr, h, ↓reduceDIte]
    exact (hCert.transComplete st h).choose_spec
  let steps : List D1Transition := specs.map pickTr
  have hsum_steps_eq (F : D1Transition → ℝ)
      (hF : ∀ st ∈ specs, F (pickTr st) = F (st.toTransition cert P)) :
      (steps.map F).sum = (specs.map fun st => F (st.toTransition cert P)).sum := by
    dsimp only [steps]
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun st hst => hF st hst)
  have hden_pos : (0 : ℝ) < (cert.den : ℝ) := by exact_mod_cast hCert.den_pos
  have hmuM_nn : (0 : ℝ) ≤ (cert.muM : ℝ) / (cert.den : ℝ) :=
    div_nonneg (by exact_mod_cast hCert.muM_nonneg) hden_pos.le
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
        rw [div_pow, DiskCovering.Geometry.Basic.length_sq,
          show sqNorm (vsub (scaledCenter D uL) (scaledCenter D uR)) =
            sqDist (scaledCenter D uL) (scaledCenter D uR) from rfl]; ring
      unfold evalEqmFactor
      rw [q30_div_eq_Q0]; dsimp only [D1StepKind.entryOwner]
      rw [hsq_eq]
      nlinarith [hmuM_nn, hdiam]
    | _ => rw [hsk] at hjf; cases hjf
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
  · rw [hsum_steps_eq _ (fun st hst => by
      have hm := (hpick_mem st (hspecs_leg st hst)).2
      rw [hm.1 fVal, hm.2.1 bVal, hm.2.2.2.2.1, hm.2.2.2.2.2])]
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
      have hF_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => stepFaces_k2Oracle_bounds hT hR decomp hMatch hCert j
      have hSOO_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (boundaryEdge_k2Oracle_bounds hT hR decomp hMatch hCert a).1
      have hB_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (boundaryEdge_k2Oracle_bounds hT hR decomp hMatch hCert a).2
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
  · rw [hsum_steps_eq _ (fun st hst => (hpick_mem st (hspecs_leg st hst)).2.2.2.2.1)]
    unfold specs physicalAllSpecSteps
    rw [List.map_append, List.sum_append, List.map_map, hsum_fin,
      List.map_flatMap, hsum_flatMap, hsum_shell]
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
  · rw [hsum_steps_eq _ (fun st hst => (hpick_mem st (hspecs_leg st hst)).2.2.2.1)]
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

/-- Evaluator-agnostic slab-partition exclusion on `[0, 5 - Q0]` for any
`decomp: D1PocketDecomposition D`. -/
theorem d1_clean_cover_excluded_of_k2Partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (decomp : D1PocketDecomposition D)
    {sLo sHi : Int} {leaves : List D1RingLeafCert}
    (hpart : checkD1SlabPartition q30Num q30Den sLo sHi leaves = true)
    (hsLo : sLo ≤ 0) (hsHi : 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ))
    (hCert : ∀ cert ∈ leaves, K2OracleCertified cert)
    (hMatch : ∀ cert ∈ leaves, MatchesD1Row decomp cert) : False := by
  have hs0 := unique_deep_scaledNormRadius_lt_five_sub_Q0 D hT hR.2.1 decomp.ring.v0_mem_deep
  have hlo : (sLo : ℝ) / (S : ℝ) ≤ scaledNormRadius D decomp.ring.v0 :=
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hsLo) S_pos_real.le).trans hs0.1
  have hhi : scaledNormRadius D decomp.ring.v0 ≤ (sHi : ℝ) / (S : ℝ) :=
    hs0.2.1.le.trans hsHi
  exact d1_physical_ring_excluded D hpart hlo hhi fun cert hmem hcont =>
    d1PhysicalRing_of_k2Oracle D hT hR decomp cert (hMatch cert hmem) (hCert cert hmem) hcont

/-- **Master Clean `d = 1` 40-Row Cover Exclusion (`d1_clean_cover_excluded_of_cover`)**:
discharges all `40` clean `d = 1` schema-`3011` rows directly from raw
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`, `RegimeD1Clean D`,
`NoBoundaryChords D`, `CoreBlockCover D`, max pure-shell degree `≤ 1`,
`D.B ∈ {17, 18}`, deep degree `≤ 8`, `doublePocketCount D ≤ 1`) and any
evaluator-agnostic `K2OracleCertified` slab partition covering `[0, 5 - Q0]`
for each `row ∈ d1Clean40RowClasses`. -/
theorem d1_clean_cover_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hk8 : ∀ v0 ∈ DeepSites D, siteDegree D v0 ≤ 8)
    (hc2 : doublePocketCount D ≤ 1)
    (rowLeaves : D1RowClass → List D1RingLeafCert)
    (hRowPart : ∀ row ∈ d1Clean40RowClasses,
      ∃ sLo sHi : Int,
        checkD1SlabPartition q30Num q30Den sLo sHi (rowLeaves row) = true ∧
        sLo ≤ 0 ∧ 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ) ∧
        ∀ cert ∈ rowLeaves row, row.matchesCert cert ∧ Nonempty (K2OracleCertified cert)) :
    False := by
  let decomp := d1PocketDecomposition_of_cover D hT hR hNoChord hCore hNoP3
  have hk_le8 : decomp.ring.k ≤ 8 := by
    rw [decomp.ring.hk_eq]
    exact hk8 decomp.ring.v0 decomp.ring.v0_mem_deep
  have hc2_le1 : c2StepCount decomp ≤ 1 := by
    have hcnt := d1PocketDecomposition_counts_eq D hT hR hNoChord hCore hNoP3
    dsimp only at hcnt
    rw [hcnt.2]
    exact hc2
  obtain ⟨row, hRowMem, hRowMatch⟩ := d1_40_rows_exhaustive hR decomp hB hk_le8 hc2_le1
  obtain ⟨sLo, sHi, hpart, hsLo, hsHi, hLeaf⟩ := hRowPart row hRowMem
  exact d1_clean_cover_excluded_of_k2Partition D hT hR decomp hpart hsLo hsHi
    (fun cert hmem => Classical.choice (hLeaf cert hmem).2)
    (fun cert hmem => matchesD1Row_of_class (hLeaf cert hmem).1 hRowMatch)

/-- Direct `CertifiedK2Oracle`-backed 40-row exclusion corollary: plugs any
fast proved-sound evaluator via `Oracles.OracleAdapter.CertifiedK2Oracle.ofFastEvaluators`
straight into `d1_clean_cover_excluded_of_cover`. -/
theorem d1_clean_cover_excluded_of_certifiedK2_rows (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hk8 : ∀ v0 ∈ DeepSites D, siteDegree D v0 ≤ 8)
    (hc2 : doublePocketCount D ≤ 1)
    (rowLeaves : D1RowClass → List D1RingLeafCert)
    (hRowPart : ∀ row ∈ d1Clean40RowClasses,
      ∃ sLo sHi : Int,
        checkD1SlabPartition q30Num q30Den sLo sHi (rowLeaves row) = true ∧
        sLo ≤ 0 ∧ 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ) ∧
        ∀ cert ∈ rowLeaves row,
          row.matchesCert cert ∧
          ∃ (fB bB pB : Array Int) (O : CertifiedK2Oracle fB bB pB),
            Nonempty (D1ShiftedK2Wiring cert O.faceSpec fB O.bndSpec bB)) :
    False := by
  refine d1_clean_cover_excluded_of_cover D hT hR hNoChord hCore hNoP3 hB hk8 hc2 rowLeaves ?_
  intro row hRowMem
  obtain ⟨sLo, sHi, hpart, hsLo, hsHi, hLeaf⟩ := hRowPart row hRowMem
  refine ⟨sLo, sHi, hpart, hsLo, hsHi, fun cert hmem => ?_⟩
  obtain ⟨hm, fB, bB, pB, O, ⟨W⟩⟩ := hLeaf cert hmem
  exact ⟨hm, ⟨k2OracleCertified_of_certifiedK2Oracle O W⟩⟩

/-- Direct `OneDeepRealization.OracleCertified`-backed 40-row exclusion corollary. -/
theorem d1_clean_cover_excluded_of_oracle_rows (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hR : RegimeD1Clean D)
    (hNoChord : NoBoundaryChords D) (hCore : CoreBlockCover D)
    (hNoP3 : ∀ s ∈ pureShellSites D, (neighbors D.center s ∩ pureShellSites D).card ≤ 1)
    (hB : D.B = 17 ∨ D.B = 18)
    (hk8 : ∀ v0 ∈ DeepSites D, siteDegree D v0 ≤ 8)
    (hc2 : doublePocketCount D ≤ 1)
    (rowLeaves : D1RowClass → List D1RingLeafCert)
    (hRowPart : ∀ row ∈ d1Clean40RowClasses,
      ∃ sLo sHi : Int,
        checkD1SlabPartition q30Num q30Den sLo sHi (rowLeaves row) = true ∧
        sLo ≤ 0 ∧ 5 - Q0 ≤ (sHi : ℝ) / (S : ℝ) ∧
        ∀ cert ∈ rowLeaves row, row.matchesCert cert ∧ Nonempty (OracleCertified cert)) :
    False := by
  let decomp := d1PocketDecomposition_of_cover D hT hR hNoChord hCore hNoP3
  have hk_le8 : decomp.ring.k ≤ 8 := by
    rw [decomp.ring.hk_eq]
    exact hk8 decomp.ring.v0 decomp.ring.v0_mem_deep
  have hc2_le1 : c2StepCount decomp ≤ 1 := by
    have hcnt := d1PocketDecomposition_counts_eq D hT hR hNoChord hCore hNoP3
    dsimp only at hcnt
    rw [hcnt.2]
    exact hc2
  obtain ⟨row, hRowMem, hRowMatch⟩ := d1_40_rows_exhaustive hR decomp hB hk_le8 hc2_le1
  obtain ⟨sLo, sHi, hpart, hsLo, hsHi, hLeaf⟩ := hRowPart row hRowMem
  exact d1_clean_cover_excluded_of_partition D hT hR decomp hpart hsLo hsHi
    (fun cert hmem => Classical.choice (hLeaf cert hmem).2)
    (fun cert hmem => matchesD1Row_of_class (hLeaf cert hmem).1 hRowMatch)

end
end DiskCovering.N30.Lower.Residual.OneDeep.PocketDecomposition
