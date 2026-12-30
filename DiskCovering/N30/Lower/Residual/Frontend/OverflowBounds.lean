module

public import DiskCovering.N30.Lower.Residual.Frontend.Realization
public import DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
Unconditional closure of remaining residual frontend hypotheses directly on any
prepared strict competitor `D: RadialStrictVoronoiCover 30 radius` satisfying
`ResidualTarget D`:

1. **Canonical Maximal `OO`-Chord Cap Decomposition & Full `OOO` Whitelist**:
   Constructs `OOOCapDecomposition D nCut kSum` directly from raw `D` using
   `OuterShellDecomposition.oo_chord_short_span_le` and `oo_chord_insideSites_empty`,
   extends the `OOO` whitelist to `B = 19` (`m = 30`) and `m = 29` (`B ∈ {16, 17, 18}`),
   and unconditionally proves `CleanSingleEarLayout D` whenever `quadCapCount D = 0`
   (and `oooBoundaryEdges D = ∅` on every `m = 29` cover).
2. **Unconditional Attached-Leaf Contiguity & `.b18E21A1D13` Closure**:
   Constructs `HasContiguousAttachedLeaf D` directly from
   `OuterShellDecomposition.attachedLeaf_classify` whenever `singleEarCount D = 0`,
   closing `b18E21A1D13_closed` with zero side hypotheses.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds

open DiskCovering.N30.Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_lt_upperRadius rho_ge_lower rho_pos
   upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem site_decomposition face_count_euler
   edge_count_euler deep_neighbor_mem_interior deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_sq scaleFactor_pos_lt_one scaledCenter scaledWitness
   scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledFaceArea scaledSectorArea scaledSectorArea_normalized
   lemma_B1_radial_band lemma_B3_scaled lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 C1 A0_bounds A0_pos face_area_le_A0)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains residual_graph_conservation)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (fastSqrt fastSqrt_contains u30Num u30Den q30Num q30Den u30Iv q30Iv m30Iv c1Iv
   alpha30Iv beta30Iv u30Iv_contains q30Iv_contains m30Iv_contains c1Iv_contains
   alpha30Iv_contains beta30Iv_contains ownerFnIv capValDerIv)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (Q0_pos Q0_gt_one alphaMax_Q0_eq sqDist_div_U_sq_eq_chordSq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_sqDist_lt ownerStep chainPolarSpan chain_polar_span_eq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree incidentFaces
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_trichotomy boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one
   boundaryShift_add boundaryNext_prev boundaryPrev_next boundaryShift_eq_iff
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   boundaryEdgeApex_mem_boundary_or_shell isOOOBoundaryEdge oooBoundaryEdges
   fanDegree zeroFanSites zeroFanCount maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   earOwnedEdges ear_cap_edges_le_ooo
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_eq_boundaryShift ownerStep_add ownerStep_injOn
   CoreBlockCover extractCentralPatchData shellRing)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (gReqByB fMaxPlanarNonOuterplanar multiDeepFamilyTable
   maxCoreFanDegree maxTipFanDegree OutsideMultiDeepCells)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt_A0 threeEdgeH_le_scaledSectorArea
   capFn capDeriv capFn_le_tangent scaledFaceArea_div_U_sq_le_capFn
   capValDerIv_sound ownerFnIv_sound convex_tangent_le
   taxedOrdFn taxedOrdDeriv ordinary_edge_taxed_lower rawEarBackFace
   CleanSingleEarLayout cleanSingleEarLayout_of_ooo_empty
   OOOCapDecomposition ooo_angle_frontier_excluded_on_cover
   ooo_p0_area_row_excluded_on_cover ooo_whitelist_on_cover
   b19_clean_singleEarCount_le_two HasContiguousAttachedLeaf
   b18_e2_1_a_1_excluded_on_cover m29_polish_201_202_203_on_cover
   deep_star_deg_cap_all8_on_cover inMultiDeepFamilyTable
   topoWrittenConsolidation_excluded_on_cover b18E21A1D13_excluded_on_cover
   outsideMultiDeepCells_excluded_on_cover topoB151719HConn_excluded_on_cover
   topoB18M3SGe1HConn_excluded_on_cover)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf faceIndicator boundary_next_adjacent
   edgeCoefficient_faceIndicator_iff directedBoundaryOf_simple_cycle_forward
   outsideFaces_scaled_area_eq oo_chord_cap_structure oo_chord_short_span_le
   oo_chord_insideSites_empty AttachedLeafKind PhysicalLeaf3Step attachedLeaf_classify)
open DiskCovering.N30.Lower.Residual.FlowDuality.ForwardRealization (PhysicalLeaf4)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqNorm sqDist_eq vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc gram)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary faceBoundary_linearIndependent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient edgeCoefficient_eq_filter touching_faces_card_le_two)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral (boundaryEdges)
open scoped BigOperators Classical

/-! ## Section 0: Shared Small Utilities -/

private lemma ownerStep_zero {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x : Fin D.B) :
    ownerStep D 0 x = x := rfl

private lemma ownerStep_one {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x : Fin D.B) :
    ownerStep D 1 x = D.boundary.next x := rfl

private lemma ownerStep_inj_lt {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x : Fin D.B) {a b : ℕ}
    (ha : a < D.B) (hb : b < D.B)
    (h : ownerStep D a x = ownerStep D b x) : a = b := by
  rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
  exact (boundaryShift_eq_iff D x ha hb).mp h

private lemma ownerStep_B {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x : Fin D.B) :
    ownerStep D D.B x = x := by
  rw [ownerStep_eq_boundaryShift]
  apply Fin.ext
  change (x.val + D.B) % D.B = x.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma boundaryPrev_eq_ownerStep {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x : Fin D.B) :
    boundaryPrev D x = ownerStep D (D.B - 1) x := by
  have h7 := seven_le_boundary D
  have h1 : D.boundary.next (ownerStep D (D.B - 1) x) = x := by
    have hstep : D.boundary.next (ownerStep D (D.B - 1) x) = ownerStep D ((D.B - 1) + 1) x :=
      (Function.iterate_succ_apply' D.boundary.next (D.B - 1) x).symm
    rw [hstep, show D.B - 1 + 1 = D.B by omega, ownerStep_B]
  have h2 := boundaryPrev_next D (ownerStep D (D.B - 1) x)
  rw [h1] at h2
  exact h2

private lemma residualTarget_B_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    (D.m = 29 → D.B ∈ ({16, 17, 18} : Finset ℕ)) ∧
    (D.m = 30 → D.B ∈ ({15, 16, 17, 18, 19} : Finset ℕ)) ∧
    15 ≤ D.B ∧ D.B ≤ 19 := by
  refine ⟨hT.2.2.2.1, hT.2.2.2.2, ?_, ?_⟩
  · rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> omega
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> omega
  · rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> omega
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> omega

private lemma faceIndicator_eq_of_edgeCoeff_eq {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {S₁ S₂ : Finset D.Face}
    (h : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S₁) e = edgeCoefficient (faceIndicator D S₂) e) :
    S₁ = S₂ := by
  have hsum : (∑ f : D.Face, faceIndicator D S₁ f • faceBoundary f) =
      ∑ f : D.Face, faceIndicator D S₂ f • faceBoundary f := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h e
  have hcoeff := Fintype.linearIndependent_iff.mp
    (faceBoundary_linearIndependent D.normalizedCover)
    (fun f => faceIndicator D S₁ f - faceIndicator D S₂ f)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self])
  ext f
  have hf := sub_eq_zero.mp (hcoeff f)
  by_cases h1 : f ∈ S₁ <;> by_cases h2 : f ∈ S₂
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · simp [faceIndicator, h1, h2] at hf
  · simp [faceIndicator, h1, h2] at hf
  · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩

private lemma scaleNat_contains_loc (k : ℕ) {iv : FixedIv} {x : ℝ} (h : iv.Contains x) :
    (FixedIv.scaleInt (k : Int) iv).Contains ((k : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (k : Int) h

private lemma fixedIv_lt_of_hi_lt_lo_loc {iv1 iv2 : FixedIv} {x y : ℝ}
    (h1 : iv1.Contains x) (h2 : iv2.Contains y) (hlt : iv1.hi < iv2.lo) : x < y := by
  have hdiv : (iv1.hi : ℝ) / (S : ℝ) < (iv2.lo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  linarith [h1.2, h2.1]

private lemma S_ne_zero_loc : (S : ℝ) ≠ 0 := S_pos_real.ne'

private lemma halfBeta_lt_two_alpha_loc :
    Real.arcsin (1 / M0) < 2 * Real.arcsin upperRadius := by
  have hb := beta30Iv_contains.2
  have ha := alpha30Iv_contains.1
  have hlt : beta30Iv.hi < 4 * alpha30Iv.lo := by decide +kernel
  have hdiv : (beta30Iv.hi : ℝ) / (S : ℝ) < ((4 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  push_cast at hdiv; rw [mul_div_assoc] at hdiv
  linarith

private lemma beta0_lt_halfPi_loc : 2 * Real.arcsin (1 / M0) < Real.pi / 2 := by
  have hb := beta30Iv_contains.2
  have hpi : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := FixedIv.pi_contains.1
  have hlt : 2 * beta30Iv.hi < piLo := by decide +kernel
  have hdiv : ((2 * beta30Iv.hi : Int) : ℝ) / (S : ℝ) < (piLo : ℝ) / (S : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hlt) S_pos_real
  push_cast at hdiv; rw [mul_div_assoc] at hdiv
  linarith

private lemma cross_eq_length_mul_sin_loc {p q : Point}
    (hcr : 0 < cross p q) :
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

private lemma voronoiAdjacent_symm {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {u v : Fin D.m}
    (h : VoronoiAdjacent D.center u v) : VoronoiAdjacent D.center v u :=
  ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩

private lemma boundary_owner_cyclic_span {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (x y : Fin D.B) :
    ∃ r : ℕ, r < D.B ∧ ownerStep D r x = y := by
  let f : Fin D.B → Fin D.B := fun t => ownerStep D t.val x
  have hinj : Function.Injective f := fun a b h =>
    Fin.ext (ownerStep_inj_lt D x a.isLt b.isLt h)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  obtain ⟨t, ht⟩ := hsurj y
  exact ⟨t.val, t.isLt, ht⟩

private lemma pair_finset_eq_iff {α : Type} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ by simp
    have hb : b ∈ ({c, d} : Finset α) := h ▸ by simp
    have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ by simp
    have hd : d ∈ ({a, b} : Finset α) := h.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

private lemma edgeOfAdjacent_eq_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {a b c d : Fin D.m}
    (h1 : VoronoiAdjacent D.center a b) (h2 : VoronoiAdjacent D.center c d) :
    edgeOfAdjacent h1 = edgeOfAdjacent h2 ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [Subtype.ext_iff]
  exact pair_finset_eq_iff

private lemma touch_edgeOfAdjacent_iff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) {a b : Fin D.m}
    (h : VoronoiAdjacent D.center a b) :
    touch f (edgeOfAdjacent h) ↔ a ∈ f.val ∧ b ∈ f.val := by
  change ({a, b} : Finset (Fin D.m)) ⊆ f.val ↔ _
  simp [Finset.insert_subset_iff]

private lemma edge_faces_at_most_two_loc {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {u v : Fin D.m} (huv : VoronoiAdjacent D.center u v)
    (f1 f2 f3 : D.Face)
    (h1u : u ∈ f1.val) (h1v : v ∈ f1.val)
    (h2u : u ∈ f2.val) (h2v : v ∈ f2.val)
    (h3u : u ∈ f3.val) (h3v : v ∈ f3.val) :
    f1 = f2 ∨ f1 = f3 ∨ f2 = f3 := by
  by_contra h; push Not at h
  have hsub : ({f1, f2, f3} : Finset D.Face) ⊆ Finset.univ.filter (fun f => touch f (edgeOfAdjacent huv)) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (touch_edgeOfAdjacent_iff D f huv).mpr ?_⟩
    rcases hf with rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  have hc := Finset.card_le_card hsub
  have hle2 : (Finset.univ.filter (fun f : D.Face => touch f (edgeOfAdjacent huv))).card ≤ 2 :=
    touching_faces_card_le_two D.normalizedCover (edgeOfAdjacent huv)
  rw [Finset.card_insert_of_notMem (by simp [h.1, h.2.1]), Finset.card_pair h.2.2] at hc
  omega

private lemma scaledSectorArea_eq_half_cross_loc (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (j : Fin D.B) :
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
  have hcr := cross_eq_length_mul_sin_loc (hB4.2.1 j)
  rw [hang] at hcr
  unfold scaledSectorArea
  rw [hcr]; ring

/-! ## Section 1: Canonical Maximal `OO`-Chord Decomposition & Full `OOO` Whitelist -/

/-- Exact structure of a short `OO`-chord cap (`2 ≤ r ≤ D.B - 14`):
every face in `S` has vertices in the contiguous arc `{O_a..., O_{a+r}}`,
every face touching an interior vertex `O_{a+t}` (`1 ≤ t < r`) lies in `S`,
and `S.card = r - 1`. -/
theorem oo_chord_cap_exact (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {r : ℕ} (hr2 : 2 ≤ r) (hr14 : r + 14 ≤ D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a))) :
    ∃ S : Finset D.Face,
      let V_rim : Finset (Fin D.m) :=
        (Finset.univ : Finset (Fin (r + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))
      (∀ f ∈ S, f.val ⊆ V_rim) ∧
      S.card = r - 1 ∧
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
  have hB := (residualTarget_B_bounds D hT).2.2
  obtain ⟨S, hSubB, hArcIn, hOutNot, hMidIn, hDir, hCoeff⟩ :=
    oo_chord_insideSites_empty D hT a hr2 hr14 hadj
  obtain ⟨S', hSubRim, _, _, _, _, _, _, hCoeff'⟩ :=
    oo_chord_cap_structure D a hr2 (by omega) hadj
  have hSS' : S = S' := faceIndicator_eq_of_edgeCoeff_eq D (fun e => by rw [hCoeff, hCoeff'])
  have hI_empty : D.interiorSites.filter (fun v => ∃ f ∈ S', v ∈ f.val) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨hvInt, f, hfS', hvf⟩ := Finset.mem_filter.mp hv
    exact (mem_interiorSites_iff D v).mp hvInt (hSubB f (hSS'.symm ▸ hfS') hvf)
  have hSubV : ∀ f ∈ S, f.val ⊆
      (Finset.univ : Finset (Fin (r + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a)) := by
    intro f hf
    have h1 := hSubRim f (hSS' ▸ hf)
    rwa [hI_empty, Finset.union_empty] at h1
  -- Prove `S.card = r - 1` by strong induction on `r ≥ 2`.
  have hCard_gen : ∀ (m : ℕ), 2 ≤ m → m + 14 ≤ D.B → ∀ (a₀ : Fin D.B)
      (hA : VoronoiAdjacent D.center (D.boundary.owner a₀) (D.boundary.owner (ownerStep D m a₀)))
      (T : Finset D.Face),
      (∀ f ∈ T, f.val ⊆ (Finset.univ : Finset (Fin (m + 1))).image
        (fun t => D.boundary.owner (ownerStep D t.val a₀))) →
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D T) e =
          if e = edgeOfAdjacent hA ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a₀))
          then 1 else 0) →
      T.card = m - 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm2 hm14 a₀ hA T hTsub hTcoeff
      have hneA : D.boundary.owner a₀ ≠ D.boundary.owner (ownerStep D m a₀) := hA.1
      have he0 : edgeCoefficient (faceIndicator D T) (edgeOfAdjacent hA) = 1 := by
        rw [hTcoeff]; simp
      have hcard1 := (edgeCoefficient_faceIndicator_iff D T (edgeOfAdjacent hA) hneA rfl).2.1.mp he0
      obtain ⟨f₀, hf₀Mem⟩ := Finset.card_pos.mp (show 0 < (T.filter (fun f => touch f (edgeOfAdjacent hA))).card by omega)
      obtain ⟨hf₀T, hf₀Touch⟩ := Finset.mem_filter.mp hf₀Mem
      obtain ⟨ha₀f₀, hamf₀⟩ := (touch_edgeOfAdjacent_iff D f₀ hA).mp hf₀Touch
      have hf₀_card : f₀.val.card = 3 := f₀.card
      have hrem_pos : 0 < (f₀.val \ {D.boundary.owner a₀, D.boundary.owner (ownerStep D m a₀)}).card := by
        have hsub2 : ({D.boundary.owner a₀, D.boundary.owner (ownerStep D m a₀)} : Finset (Fin D.m)) ⊆ f₀.val := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub2, hf₀_card, Finset.card_pair hneA]
        decide
      obtain ⟨w, hwSdiff⟩ := Finset.card_pos.mp hrem_pos
      obtain ⟨hwf₀, hwnot⟩ := Finset.mem_sdiff.mp hwSdiff
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hTsub f₀ hf₀T hwf₀)
      set k : ℕ := t.val
      have hk_pos : 0 < k := by
        by_contra h0; push Not at h0
        exact hwnot.1 (by dsimp [k] at *; rw [show t.val = 0 by omega, ownerStep_zero])
      have hk_lt : k < m := by
        have hlt := t.isLt; by_contra hge; push Not at hge
        exact hwnot.2 (by dsimp [k] at *; rw [show t.val = m by omega])
      have hf₀_val : f₀.val =
          {D.boundary.owner a₀, D.boundary.owner (ownerStep D k a₀),
           D.boundary.owner (ownerStep D m a₀)} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [hf₀_card, Finset.card_insert_of_notMem (by
              intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h
              · exact hwnot.1 h.symm
              · exact hneA h),
            Finset.card_pair hwnot.2]
      have hAdjL : VoronoiAdjacent D.center (D.boundary.owner a₀) (D.boundary.owner (ownerStep D k a₀)) :=
        adjacent_of_face D f₀ (Ne.symm hwnot.1) ha₀f₀ hwf₀
      have hAdjR' : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D k a₀))
          (D.boundary.owner (ownerStep D (m - k) (ownerStep D k a₀))) := by
        rw [ownerStep_add, show k + (m - k) = m by omega]
        exact adjacent_of_face D f₀ hwnot.2 hwf₀ hamf₀
      have hSub_L : ∃ T_L : Finset D.Face,
          T_L.card = k - 1 ∧
          (∀ f ∈ T_L, f.val ⊆ (Finset.univ : Finset (Fin (k + 1))).image
            (fun s => D.boundary.owner (ownerStep D s.val a₀))) ∧
          (∀ e : Edge D.center,
            edgeCoefficient (faceIndicator D T_L) e =
              if k = 1 then 0 else
              if e = edgeOfAdjacent hAdjL ∨
                ∃ s : Fin k, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))
              then 1 else 0) := by
        by_cases hk1 : k = 1
        · refine ⟨∅, by simp [hk1], fun f hf => (Finset.notMem_empty f hf).elim, fun e => ?_⟩
          simp [hk1, edgeCoefficient_eq_filter, faceIndicator]
        · have hk2 : 2 ≤ k := by omega
          have hk14 : k + 14 ≤ D.B := by omega
          obtain ⟨TL, hTL_B, _, _, _, _, hTL_c⟩ :=
            oo_chord_insideSites_empty D hT a₀ hk2 hk14 hAdjL
          obtain ⟨TL', hTL'_rim, _, _, _, _, _, _, hTL'_c⟩ :=
            oo_chord_cap_structure D a₀ hk2 (by omega) hAdjL
          have hEq : TL = TL' := faceIndicator_eq_of_edgeCoeff_eq D (fun e => by rw [hTL_c, hTL'_c])
          have hIL_emp : D.interiorSites.filter (fun v => ∃ f ∈ TL', v ∈ f.val) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            obtain ⟨hvI, f, hf, hvf⟩ := Finset.mem_filter.mp hv
            exact (mem_interiorSites_iff D v).mp hvI (hTL_B f (hEq.symm ▸ hf) hvf)
          have hTL_sub : ∀ f ∈ TL, f.val ⊆ (Finset.univ : Finset (Fin (k + 1))).image
              (fun s => D.boundary.owner (ownerStep D s.val a₀)) := by
            intro f hf; have h1 := hTL'_rim f (hEq ▸ hf); rwa [hIL_emp, Finset.union_empty] at h1
          have hTL_card := ih k hk_lt hk2 hk14 a₀ hAdjL TL hTL_sub hTL_c
          exact ⟨TL, hTL_card, hTL_sub, fun e => by simp [hk1, hTL_c e]⟩
      have hSub_R : ∃ T_R : Finset D.Face,
          T_R.card = (m - k) - 1 ∧
          (∀ f ∈ T_R, f.val ⊆ (Finset.univ : Finset (Fin (m - k + 1))).image
            (fun s => D.boundary.owner (ownerStep D s.val (ownerStep D k a₀)))) ∧
          (∀ e : Edge D.center,
            edgeCoefficient (faceIndicator D T_R) e =
              if m - k = 1 then 0 else
              if e = edgeOfAdjacent hAdjR' ∨
                ∃ s : Fin (m - k), e = edgeOfAdjacent (boundary_next_adjacent D
                  (ownerStep D s.val (ownerStep D k a₀)))
              then 1 else 0) := by
        by_cases hmk1 : m - k = 1
        · refine ⟨∅, by simp [hmk1], fun f hf => (Finset.notMem_empty f hf).elim, fun e => ?_⟩
          simp [hmk1, edgeCoefficient_eq_filter, faceIndicator]
        · have hmk2 : 2 ≤ m - k := by omega
          have hmk14 : (m - k) + 14 ≤ D.B := by omega
          obtain ⟨TR, hTR_B, _, _, _, _, hTR_c⟩ :=
            oo_chord_insideSites_empty D hT (ownerStep D k a₀) hmk2 hmk14 hAdjR'
          obtain ⟨TR', hTR'_rim, _, _, _, _, _, _, hTR'_c⟩ :=
            oo_chord_cap_structure D (ownerStep D k a₀) hmk2 (by omega) hAdjR'
          have hEq : TR = TR' := faceIndicator_eq_of_edgeCoeff_eq D (fun e => by rw [hTR_c, hTR'_c])
          have hIR_emp : D.interiorSites.filter (fun v => ∃ f ∈ TR', v ∈ f.val) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            obtain ⟨hvI, f, hf, hvf⟩ := Finset.mem_filter.mp hv
            exact (mem_interiorSites_iff D v).mp hvI (hTR_B f (hEq.symm ▸ hf) hvf)
          have hTR_sub : ∀ f ∈ TR, f.val ⊆ (Finset.univ : Finset (Fin (m - k + 1))).image
              (fun s => D.boundary.owner (ownerStep D s.val (ownerStep D k a₀))) := by
            intro f hf; have h1 := hTR'_rim f (hEq ▸ hf); rwa [hIR_emp, Finset.union_empty] at h1
          have hTR_card := ih (m - k) (by omega) hmk2 hmk14 (ownerStep D k a₀) hAdjR' TR hTR_sub hTR_c
          exact ⟨TR, hTR_card, hTR_sub, fun e => by simp [hmk1, hTR_c e]⟩
      obtain ⟨T_L, hTL_card, hTL_sub, hTL_c⟩ := hSub_L
      obtain ⟨T_R, hTR_card, hTR_sub, hTR_c⟩ := hSub_R
      have hf0_not_L : f₀ ∉ T_L := by
        intro hfL
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hTL_sub f₀ hfL hamf₀)
        have hs_lt := s.isLt
        have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective hs)
        omega
      have hf0_not_R : f₀ ∉ T_R := by
        intro hfR
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hTR_sub f₀ hfR ha₀f₀)
        have hs_lt := s.isLt
        rw [ownerStep_add] at hs
        have := ownerStep_inj_lt D a₀ (by omega) (by omega)
          ((D.owner_injective hs).trans (ownerStep_zero D a₀).symm)
        omega
      have hLR_disj : Disjoint T_L T_R := by
        rw [Finset.disjoint_left]
        intro f hfL hfR
        have hsub1 : f.val ⊆ {D.boundary.owner (ownerStep D k a₀)} := by
          intro z hz
          obtain ⟨sL, _, rfl⟩ := Finset.mem_image.mp (hTL_sub f hfL hz)
          obtain ⟨sR, _, hR⟩ := Finset.mem_image.mp (hTR_sub f hfR hz)
          have hsL_lt := sL.isLt; have hsR_lt := sR.isLt
          rw [ownerStep_add] at hR
          have heq := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective hR)
          have hsL : sL.val = k := by omega
          simp [hsL]
        have hc := Finset.card_le_card hsub1
        rw [f.card, Finset.card_singleton] at hc
        omega
      have hf0_c : ∀ e : Edge D.center,
          edgeCoefficient (faceIndicator D {f₀}) e =
            if e = edgeOfAdjacent hA ∨ e = edgeOfAdjacent hAdjL ∨ e = edgeOfAdjacent hAdjR' then 1 else 0 := by
        intro e
        have htouch_iff_f0 : touch f₀ e ↔
            e = edgeOfAdjacent hA ∨ e = edgeOfAdjacent hAdjL ∨ e = edgeOfAdjacent hAdjR' := by
          have hne_sd : e.src ≠ e.dst := e.src_ne_dst
          have hmk_eq : ownerStep D (m - k) (ownerStep D k a₀) = ownerStep D m a₀ := by
            rw [ownerStep_add, show k + (m - k) = m by omega]
          have hval := e.val_eq
          constructor
          · intro ht
            obtain ⟨hs, hd⟩ := (touch_iff f₀ e).mp ht
            rw [hf₀_val] at hs hd
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
            rcases hs with hs | hs | hs <;> rcases hd with hd | hd | hd
            · exact (hne_sd (hs.trans hd.symm)).elim
            · right; left; apply Subtype.ext; rw [hval, hs, hd]; rfl
            · left; apply Subtype.ext; rw [hval, hs, hd]; rfl
            · right; left; apply Subtype.ext; rw [hval, hs, hd]; exact Finset.pair_comm _ _
            · exact (hne_sd (hs.trans hd.symm)).elim
            · right; right; apply Subtype.ext; rw [hval, hs, hd]; change _ = {_, _}; rw [hmk_eq]
            · left; apply Subtype.ext; rw [hval, hs, hd]; exact Finset.pair_comm _ _
            · right; right; apply Subtype.ext; rw [hval, hs, hd]; change _ = {_, _}; rw [hmk_eq]; exact Finset.pair_comm _ _
            · exact (hne_sd (hs.trans hd.symm)).elim
          · rintro (rfl | rfl | rfl)
            · exact (touch_edgeOfAdjacent_iff D f₀ hA).mpr ⟨ha₀f₀, hamf₀⟩
            · exact (touch_edgeOfAdjacent_iff D f₀ hAdjL).mpr ⟨ha₀f₀, hwf₀⟩
            · rw [touch_edgeOfAdjacent_iff D f₀ hAdjR', hmk_eq]; exact ⟨hwf₀, hamf₀⟩
        rw [edgeCoefficient_eq_filter]
        by_cases ht : touch f₀ e
        · have hfilt : (Finset.univ.filter (fun f => touch f e)).filter (fun f => f ∈ ({f₀} : Finset D.Face)) = {f₀} := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
          have hsum : ∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D {f₀} f = 1 := by
            rw [show ∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D {f₀} f =
                ∑ f ∈ (Finset.univ.filter (fun f => touch f e)).filter (fun f => f ∈ ({f₀} : Finset D.Face)), (1 : ZMod 2) from by
                  symm; rw [Finset.sum_filter]; rfl, hfilt, Finset.sum_singleton]
          rw [hsum, ite_eq_left (htouch_iff_f0.mp ht)]
        · have hsum : ∑ f ∈ Finset.univ.filter (fun f => touch f e), faceIndicator D {f₀} f = 0 := by
            apply Finset.sum_eq_zero; intro f hf
            have hfne : f ≠ f₀ := fun h => ht (h ▸ (Finset.mem_filter.mp hf).2)
            simp [faceIndicator, hfne]
          rw [hsum, ite_eq_right (mt htouch_iff_f0.mpr ht)]
      have hEdge_add : ∀ (A B : Finset D.Face), Disjoint A B → ∀ e : Edge D.center,
          edgeCoefficient (faceIndicator D (A ∪ B)) e =
            edgeCoefficient (faceIndicator D A) e + edgeCoefficient (faceIndicator D B) e := by
        intro A B hD e
        rw [edgeCoefficient_eq_filter, edgeCoefficient_eq_filter, edgeCoefficient_eq_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases h1 : f ∈ A <;> by_cases h2 : f ∈ B
        · exact (Finset.disjoint_left.mp hD h1 h2).elim
        · simp [faceIndicator, h1, h2]
        · simp [faceIndicator, h1, h2]
        · simp [faceIndicator, h1, h2]
      have hT_eq : T = ({f₀} ∪ T_L) ∪ T_R := by
        apply faceIndicator_eq_of_edgeCoeff_eq D
        intro e
        have hd1 : Disjoint ({f₀} : Finset D.Face) T_L := Finset.disjoint_singleton_left.mpr hf0_not_L
        have hd2 : Disjoint ({f₀} ∪ T_L) T_R :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hf0_not_R, hLR_disj⟩
        rw [hEdge_add _ _ hd2, hEdge_add _ _ hd1, hTcoeff, hf0_c, hTL_c, hTR_c]
        have he_ne_AL : edgeOfAdjacent hA ≠ edgeOfAdjacent hAdjL := by
          intro h; rw [edgeOfAdjacent_eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((ownerStep_zero D a₀).trans (D.owner_injective h1)); omega
        have he_ne_AR : edgeOfAdjacent hA ≠ edgeOfAdjacent hAdjR' := by
          intro h; rw [edgeOfAdjacent_eq_iff, ownerStep_add, show k + (m - k) = m by omega] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((ownerStep_zero D a₀).trans (D.owner_injective h1)); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2); omega
        have he_ne_LR : edgeOfAdjacent hAdjL ≠ edgeOfAdjacent hAdjR' := by
          intro h; rw [edgeOfAdjacent_eq_iff, ownerStep_add, show k + (m - k) = m by omega] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((ownerStep_zero D a₀).trans (D.owner_injective h1)); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((ownerStep_zero D a₀).trans (D.owner_injective h1)); omega
        have hstep_ne_A (s : Fin m) : edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) ≠ edgeOfAdjacent hA := by
          intro h; rw [edgeOfAdjacent_eq_iff] at h
          have hnext : D.boundary.next (ownerStep D s.val a₀) = ownerStep D (s.val + 1) a₀ :=
            (Function.iterate_succ_apply' D.boundary.next s.val a₀).symm
          rw [hnext] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have h1' := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((D.owner_injective h1).trans (ownerStep_zero D a₀).symm)
            have h2' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2)
            omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h1); omega
        have hstepL_ne_R (s : Fin k) :
            edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) ≠ edgeOfAdjacent hAdjR' := by
          intro h; rw [edgeOfAdjacent_eq_iff] at h
          have hnext : D.boundary.next (ownerStep D s.val a₀) = ownerStep D (s.val + 1) a₀ :=
            (Function.iterate_succ_apply' D.boundary.next s.val a₀).symm
          rw [hnext, ownerStep_add, show k + (m - k) = m by omega] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h1); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h1); omega
        have hstepR_ne_L (s : Fin (m - k)) :
            edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀))) ≠ edgeOfAdjacent hAdjL := by
          intro h; rw [edgeOfAdjacent_eq_iff, ownerStep_add] at h
          have hnext : D.boundary.next (ownerStep D (k + s.val) a₀) = ownerStep D (k + s.val + 1) a₀ :=
            (Function.iterate_succ_apply' D.boundary.next (k + s.val) a₀).symm
          rw [hnext] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((D.owner_injective h1).trans (ownerStep_zero D a₀).symm); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega)
              ((D.owner_injective h2).trans (ownerStep_zero D a₀).symm); omega
        have hstepL_ne_stepR (sL : Fin k) (sR : Fin (m - k)) :
            edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sL.val a₀)) ≠
              edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sR.val (ownerStep D k a₀))) := by
          intro h; rw [edgeOfAdjacent_eq_iff, ownerStep_add] at h
          have h1 : D.boundary.next (ownerStep D sL.val a₀) = ownerStep D (sL.val + 1) a₀ :=
            (Function.iterate_succ_apply' D.boundary.next sL.val a₀).symm
          have h2 : D.boundary.next (ownerStep D (k + sR.val) a₀) = ownerStep D (k + sR.val + 1) a₀ :=
            (Function.iterate_succ_apply' D.boundary.next (k + sR.val) a₀).symm
          rw [h1, h2] at h
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective ha); omega
          · have := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective ha); omega
        by_cases heA : e = edgeOfAdjacent hA
        · subst heA
          have hnotL : ¬ (∃ s : Fin k, edgeOfAdjacent hA = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))) := by
            rintro ⟨s, hs⟩; exact hstep_ne_A ⟨s.val, by omega⟩ hs.symm
          have hnotR : ¬ (∃ s : Fin (m - k), edgeOfAdjacent hA = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀)))) := by
            rintro ⟨s, hs⟩; rw [ownerStep_add] at hs; exact hstep_ne_A ⟨k + s.val, by omega⟩ hs.symm
          simp [he_ne_AL, he_ne_AR, hnotL, hnotR]
        · by_cases heL : e = edgeOfAdjacent hAdjL
          · subst heL
            have hnotR : ¬ (∃ s : Fin (m - k), edgeOfAdjacent hAdjL = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀)))) := by
              rintro ⟨s, hs⟩; exact hstepR_ne_L s hs.symm
            by_cases hk1 : k = 1
            · have hstep0 : ∃ s : Fin m, edgeOfAdjacent hAdjL = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) := by
                refine ⟨⟨0, by omega⟩, (edgeOfAdjacent_eq_iff D _ _).mpr (Or.inl ?_)⟩
                refine ⟨rfl, ?_⟩
                change D.boundary.owner (ownerStep D k a₀) = D.boundary.owner (D.boundary.next (ownerStep D 0 a₀))
                rw [hk1, ownerStep_zero, ownerStep_one]
              rw [ite_eq_left (Or.inr hstep0), ite_eq_left (Or.inr (Or.inl rfl)),
                ite_eq_left hk1, add_zero]
              have hR0 : (if m - k = 1 then (0 : ZMod 2) else if edgeOfAdjacent hAdjL = edgeOfAdjacent hAdjR' ∨
                  ∃ s : Fin (m - k), edgeOfAdjacent hAdjL = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀)))
                  then 1 else 0) = 0 := by
                split_ifs with h1 h2
                · rfl
                · exfalso; rcases h2 with h2a | h2b
                  · exact he_ne_LR h2a
                  · exact hnotR h2b
                · rfl
              rw [hR0, add_zero]
            · have hnotS : ¬ (∃ s : Fin m, edgeOfAdjacent hAdjL = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))) := by
                rintro ⟨s, hs⟩
                rw [edgeOfAdjacent_eq_iff] at hs
                have hnext : D.boundary.next (ownerStep D s.val a₀) = ownerStep D (s.val + 1) a₀ :=
                  (Function.iterate_succ_apply' D.boundary.next s.val a₀).symm
                rw [hnext] at hs
                rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' := ownerStep_inj_lt D a₀ (by omega) (by omega)
                    ((ownerStep_zero D a₀).trans (D.owner_injective h1))
                  have h2' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2)
                  omega
                · have h1' := ownerStep_inj_lt D a₀ (by omega) (by omega)
                    ((ownerStep_zero D a₀).trans (D.owner_injective h1))
                  have h2' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2)
                  omega
              simp [hk1, heA, he_ne_LR, hnotR, hnotS, CharTwo.add_self_eq_zero]
          · by_cases heR : e = edgeOfAdjacent hAdjR'
            · subst heR
              have hnotL : ¬ (∃ s : Fin k, edgeOfAdjacent hAdjR' = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))) := by
                rintro ⟨s, hs⟩; exact hstepL_ne_R s hs.symm
              by_cases hmk1 : m - k = 1
              · have hstepK : ∃ s : Fin m, edgeOfAdjacent hAdjR' = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) := by
                  refine ⟨⟨k, hk_lt⟩, (edgeOfAdjacent_eq_iff D _ _).mpr (Or.inl ?_)⟩
                  refine ⟨rfl, ?_⟩
                  change D.boundary.owner (ownerStep D (m - k) (ownerStep D k a₀)) =
                    D.boundary.owner (D.boundary.next (ownerStep D k a₀))
                  rw [hmk1, ownerStep_one]
                rw [ite_eq_left (Or.inr hstepK), ite_eq_left (Or.inr (Or.inr rfl)),
                  ite_eq_left hmk1, add_zero]
                have hL0 : (if k = 1 then (0 : ZMod 2) else if edgeOfAdjacent hAdjR' = edgeOfAdjacent hAdjL ∨
                    ∃ s : Fin k, edgeOfAdjacent hAdjR' = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))
                    then 1 else 0) = 0 := by
                  split_ifs with h1 h2
                  · rfl
                  · exfalso; rcases h2 with h2a | h2b
                    · exact he_ne_LR h2a.symm
                    · exact hnotL h2b
                  · rfl
                rw [hL0, add_zero]
              · have hnotS : ¬ (∃ s : Fin m, edgeOfAdjacent hAdjR' = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))) := by
                  rintro ⟨s, hs⟩
                  rw [edgeOfAdjacent_eq_iff] at hs
                  have hnext : D.boundary.next (ownerStep D s.val a₀) = ownerStep D (s.val + 1) a₀ :=
                    (Function.iterate_succ_apply' D.boundary.next s.val a₀).symm
                  rw [hnext, ownerStep_add, show k + (m - k) = m by omega] at hs
                  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have h1' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h1)
                    have h2' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2)
                    omega
                  · have h1' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h1)
                    have h2' := ownerStep_inj_lt D a₀ (by omega) (by omega) (D.owner_injective h2)
                    omega
                simp [hmk1, heA, heL, hnotL, hnotS, CharTwo.add_self_eq_zero]
            · by_cases hSL : ∃ s : Fin k, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀))
              · obtain ⟨s, rfl⟩ := hSL
                have hnotR : ¬ (∃ sR : Fin (m - k),
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) =
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sR.val (ownerStep D k a₀)))) := by
                  rintro ⟨sR, h⟩; exact hstepL_ne_stepR s sR h
                have hk_ne1 : k ≠ 1 := by
                  intro hk1
                  have hs0 : s.val = 0 := by omega
                  apply heL; rw [edgeOfAdjacent_eq_iff]; left; simp [hk1, hs0, ownerStep_zero, ownerStep_one]
                have hInM : ∃ sM : Fin m,
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) =
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sM.val a₀)) := ⟨⟨s.val, by omega⟩, rfl⟩
                have hInL : ∃ sL : Fin k,
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a₀)) =
                    edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sL.val a₀)) := ⟨s, rfl⟩
                simp [heA, heL, heR, hk_ne1, hInM, hInL, hnotR]
              · by_cases hSR : ∃ s : Fin (m - k),
                    e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀)))
                · obtain ⟨s, rfl⟩ := hSR
                  have hmk_ne1 : m - k ≠ 1 := by
                    intro hmk1
                    have hs0 : s.val = 0 := by omega
                    apply heR; rw [edgeOfAdjacent_eq_iff]; left; rw [hs0, hmk1, ownerStep_zero, ownerStep_one]; exact ⟨rfl, rfl⟩
                  have hInM : ∃ sM : Fin m,
                      edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀))) =
                      edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sM.val a₀)) := by
                    refine ⟨⟨k + s.val, by omega⟩, ?_⟩; rw [← ownerStep_add]
                  have hInR : ∃ sR : Fin (m - k),
                      edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val (ownerStep D k a₀))) =
                      edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sR.val (ownerStep D k a₀))) := ⟨s, rfl⟩
                  simp [heA, heL, heR, hmk_ne1, hInM, hSL, hInR]
                · have hnotM : ¬ (∃ sM : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D sM.val a₀))) := by
                    rintro ⟨sM, rfl⟩
                    by_cases hlt : sM.val < k
                    · exact hSL ⟨⟨sM.val, hlt⟩, rfl⟩
                    · refine hSR ⟨⟨sM.val - k, by omega⟩, ?_⟩
                      rw [ownerStep_add, show k + (sM.val - k) = sM.val by omega]
                  simp [heA, heL, heR, hSL, hSR, hnotM]
      rw [hT_eq, Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hf0_not_R, hLR_disj⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hf0_not_L),
        Finset.card_singleton, hTL_card, hTR_card]
      omega
  exact ⟨S, hSubV, hCard_gen r hr2 hr14 a hadj S hSubV hCoeff, hArcIn, hOutNot, hMidIn, hDir, hCoeff⟩

/-- Every `OOO` boundary edge `k ∈ oooBoundaryEdges D` belongs to the short arc of some
`OO` Voronoi chord `(O_a, O_{a+r})` with `2 ≤ r ≤ D.B - 14`. -/
theorem oooBoundaryEdge_in_oo_chord_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {k : Fin D.B} (hk : k ∈ oooBoundaryEdges D) :
    ∃ (a : Fin D.B) (r : ℕ), 2 ≤ r ∧ r + 14 ≤ D.B ∧
      VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D r a)) ∧
      ∃ t : Fin r, ownerStep D t.val a = k := by
  have hB := (residualTarget_B_bounds D hT).2.2
  have hooo : isOOOBoundaryEdge D k := (Finset.mem_filter.mp hk).2
  set w := boundaryEdgeApex D k
  obtain ⟨j, hj⟩ := (mem_BoundarySites_iff D w).mp hooo
  have hspec := boundaryEdgeApex_spec D k
  have hAdj1 : VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner j) :=
    adjacent_of_face D (boundaryEdgeFace D k) (by dsimp [w] at hj; rw [hj]; exact hspec.2.1.symm)
      (boundaryEdgeFace_mem_left D k) (by dsimp [w] at hj; rw [hj]; exact hspec.1)
  have hAdj2 : VoronoiAdjacent D.center (D.boundary.owner (D.boundary.next k)) (D.boundary.owner j) :=
    adjacent_of_face D (boundaryEdgeFace D k) (by dsimp [w] at hj; rw [hj]; exact hspec.2.2.symm)
      (boundaryEdgeFace_mem_right D k) (by dsimp [w] at hj; rw [hj]; exact hspec.1)
  obtain ⟨u, hu_lt, hu_eq⟩ := boundary_owner_cyclic_span D (D.boundary.next k) j
  have hu_pos : 1 ≤ u := by
    by_contra h0; push Not at h0
    rw [show u = 0 by omega, ownerStep_zero] at hu_eq
    exact hAdj2.1 (congrArg D.boundary.owner hu_eq)
  have hu_ltB1 : u < D.B - 1 := by
    by_contra hge; push Not at hge
    rw [show u = D.B - 1 by omega, ← boundaryPrev_eq_ownerStep, boundaryPrev_next] at hu_eq
    exact hAdj1.1 (congrArg D.boundary.owner hu_eq)
  have hAdj1' : VoronoiAdjacent D.center (D.boundary.owner k) (D.boundary.owner (ownerStep D (u + 1) k)) := by
    have hstep : ownerStep D (u + 1) k = ownerStep D u (D.boundary.next k) := by
      rw [show u + 1 = 1 + u by omega, ← ownerStep_add, ownerStep_one]
    rwa [hstep, hu_eq]
  have hspan1 := oo_chord_short_span_le D hT k (r := u + 1) (by omega) (by omega) hAdj1'
  have hspan2 := oo_chord_short_span_le D hT (D.boundary.next k) (r := u) (by omega) (by omega) (hu_eq ▸ hAdj2)
  by_cases hu_short : u + 1 + 14 ≤ D.B
  · exact ⟨k, u + 1, by omega, hu_short, hAdj1', ⟨0, by omega⟩, ownerStep_zero D k⟩
  · have hv_short : (D.B - u) + 14 ≤ D.B := by omega
    have hstepJ : ownerStep D (D.B - u) j = D.boundary.next k := by
      rw [← hu_eq, ownerStep_add, show u + (D.B - u) = D.B by omega, ownerStep_B]
    have hAdjJ : VoronoiAdjacent D.center (D.boundary.owner j)
        (D.boundary.owner (ownerStep D (D.B - u) j)) := by
      rw [hstepJ]; exact voronoiAdjacent_symm D hAdj2
    have hcover : ownerStep D (D.B - u - 1) j = k := by
      have h1 : D.boundary.next (ownerStep D (D.B - u - 1) j) = D.boundary.next k := by
        have hs : D.boundary.next (ownerStep D (D.B - u - 1) j) = ownerStep D ((D.B - u - 1) + 1) j :=
          (Function.iterate_succ_apply' D.boundary.next _ j).symm
        rw [hs, show D.B - u - 1 + 1 = D.B - u by omega, hstepJ]
      have h2 := congrArg (boundaryPrev D) h1
      simpa [boundaryPrev_next] using h2
    exact ⟨j, D.B - u, by omega, hv_short, hAdjJ, ⟨D.B - u - 1, by omega⟩, hcover⟩

private def isShortOOChord (D : RadialStrictVoronoiCover 30 radius) (p : Fin D.B × ℕ) : Prop :=
  2 ≤ p.2 ∧ p.2 + 14 ≤ D.B ∧
    VoronoiAdjacent D.center (D.boundary.owner p.1) (D.boundary.owner (ownerStep D p.2 p.1))

private noncomputable def shortOOChordArc (D : RadialStrictVoronoiCover 30 radius) (p : Fin D.B × ℕ) :
    Finset (Fin D.B) :=
  (Finset.univ : Finset (Fin p.2)).image (fun t => ownerStep D t.val p.1)

private lemma shortOOChord_laminar (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {p q : Fin D.B × ℕ}
    (hp : isShortOOChord D p) (hq : isShortOOChord D q)
    (hInter : (shortOOChordArc D p ∩ shortOOChordArc D q).Nonempty) :
    shortOOChordArc D p ⊆ shortOOChordArc D q ∨ shortOOChordArc D q ⊆ shortOOChordArc D p := by
  have hB := (residualTarget_B_bounds D hT).2.2
  have hp2 : 2 ≤ p.2 := hp.1; have hp14 : p.2 + 14 ≤ D.B := hp.2.1
  have hq2 : 2 ≤ q.2 := hq.1; have hq14 : q.2 + 14 ≤ D.B := hq.2.1
  obtain ⟨e0, he0⟩ := hInter
  obtain ⟨heP, heQ⟩ := Finset.mem_inter.mp he0
  obtain ⟨tp, _, htp⟩ := Finset.mem_image.mp heP
  obtain ⟨tq, _, htq⟩ := Finset.mem_image.mp heQ
  have hno_cross : ∀ (x y : Fin D.B × ℕ), isShortOOChord D x → isShortOOChord D y →
      ∀ (d : ℕ), 0 < d → d < x.2 → x.2 < d + y.2 → y.1 = ownerStep D d x.1 → False := by
    intro x y hx hy d hd0 hdx hdy hy1
    have hx14 : x.2 + 14 ≤ D.B := hx.2.1
    have hy14 : y.2 + 14 ≤ D.B := hy.2.1
    obtain ⟨Sx, hSubX, _, _, _, hMidX, _, _⟩ := oo_chord_cap_exact D hT x.1 hx.1 hx.2.1 hx.2.2
    have hexF : ∃ f : D.Face, D.boundary.owner y.1 ∈ f.val ∧
        D.boundary.owner (ownerStep D y.2 y.1) ∈ f.val := by
      obtain ⟨Sy, _, _, _, _, _, _, hYc⟩ := oo_chord_cap_exact D hT y.1 hy.1 hy.2.1 hy.2.2
      have h1 : edgeCoefficient (faceIndicator D Sy) (edgeOfAdjacent hy.2.2) = 1 := by rw [hYc]; simp
      have hc := (edgeCoefficient_faceIndicator_iff D Sy (edgeOfAdjacent hy.2.2) hy.2.2.1 rfl).2.1.mp h1
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (Sy.filter (fun f => touch f (edgeOfAdjacent hy.2.2))).card)
      exact ⟨f, (touch_edgeOfAdjacent_iff D f hy.2.2).mp (Finset.mem_filter.mp hf).2⟩
    obtain ⟨f, hfy1, hfy2⟩ := hexF
    have hmemX : f ∈ Sx := hMidX ⟨d - 1, by omega⟩ f (by
      rw [show d - 1 + 1 = d by omega, ← hy1]; exact hfy1)
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (hSubX f hmemX hfy2)
    have hs_lt := s.isLt
    rw [hy1, ownerStep_add] at hs
    have := ownerStep_inj_lt D x.1 (by omega) (by omega) (D.owner_injective hs)
    omega
  by_cases hle : tq.val ≤ tp.val
  · set d : ℕ := tp.val - tq.val
    have hq1 : q.1 = ownerStep D d p.1 := by
      have h1 : ownerStep D tq.val (ownerStep D d p.1) = ownerStep D tq.val q.1 := by
        rw [ownerStep_add, show d + tq.val = tp.val by omega, htp, htq]
      have h2 := congrArg (fun z => ownerStep D (D.B - tq.val) z) h1
      have htq_lt : tq.val < D.B := by have := tq.isLt; omega
      rw [ownerStep_add D tq.val (D.B - tq.val) (ownerStep D d p.1),
        ownerStep_add D tq.val (D.B - tq.val) q.1,
        show tq.val + (D.B - tq.val) = D.B by omega, ownerStep_B, ownerStep_B] at h2
      exact h2.symm
    by_cases hd0 : d = 0
    · have hqp : q.1 = p.1 := by rw [hq1, hd0, ownerStep_zero]
      by_cases hlen : p.2 ≤ q.2
      · left; intro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨⟨s.val, by omega⟩, Finset.mem_univ _, by rw [hqp]⟩
      · right; intro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨⟨s.val, by omega⟩, Finset.mem_univ _, by rw [hqp]⟩
    · by_cases hcontain : d + q.2 ≤ p.2
      · right; intro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
        rw [hq1, ownerStep_add]
        exact Finset.mem_image.mpr ⟨⟨d + s.val, by omega⟩, Finset.mem_univ _, rfl⟩
      · exact (hno_cross p q hp hq d (by omega) (by omega) (by omega) hq1).elim
  · set d : ℕ := tq.val - tp.val
    have hp1 : p.1 = ownerStep D d q.1 := by
      have h1 : ownerStep D tp.val (ownerStep D d q.1) = ownerStep D tp.val p.1 := by
        rw [ownerStep_add, show d + tp.val = tq.val by omega, htq, htp]
      have h2 := congrArg (fun z => ownerStep D (D.B - tp.val) z) h1
      have htp_lt : tp.val < D.B := by have := tp.isLt; omega
      rw [ownerStep_add D tp.val (D.B - tp.val) (ownerStep D d q.1),
        ownerStep_add D tp.val (D.B - tp.val) p.1,
        show tp.val + (D.B - tp.val) = D.B by omega, ownerStep_B, ownerStep_B] at h2
      exact h2.symm
    by_cases hcontain : d + p.2 ≤ q.2
    · left; intro z hz; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
      rw [hp1, ownerStep_add]
      exact Finset.mem_image.mpr ⟨⟨d + s.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact (hno_cross q p hq hp d (by omega) (by omega) (by omega) hp1).elim

/-- **Canonical Maximal `OO`-Chord Decomposition Directly on Raw `D`**:
extracts inclusion-maximal short `OO`-chord caps covering ALL of `oooBoundaryEdges D`,
proving every field of `OOOCapDecomposition D nCut kSum` PLUS that every `excisedFaces i`
contains all boundary edge faces along `arcEdges i`, every `excisedFaces i` lies inside
`BoundarySites D`, and every `backFace i` is an `SOO` face (`card = 2`). -/
theorem canonical_ooo_cap_decomposition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ∃ (nCut kSum : ℕ) (dec : OOOCapDecomposition D nCut kSum),
      (Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D) ∧
      (∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
        boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i) ∧
      (∀ i : Fin nCut, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D) ∧
      (∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2) ∧
      (∀ i : Fin nCut, (dec.backFace i).val ∩ BoundarySites D =
        {D.boundary.owner (dec.startIdx i),
         D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))}) := by
  have hB := (residualTarget_B_bounds D hT).2.2
  let allChords : Finset (Fin D.B × ℕ) :=
    (Finset.univ ×ˢ Finset.Icc 2 (D.B - 14)).filter (isShortOOChord D)
  have hall_spec (p : Fin D.B × ℕ) : p ∈ allChords ↔ isShortOOChord D p := by
    simp only [allChords, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_Icc, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by have := h.2.1; omega⟩, h⟩⟩
  let maxChords : Finset (Fin D.B × ℕ) :=
    allChords.filter (fun p => ∀ q ∈ allChords, shortOOChordArc D p ⊆ shortOOChordArc D q →
      shortOOChordArc D q ⊆ shortOOChordArc D p)
  have harc_eq_implies_eq {p q : Fin D.B × ℕ} (hp : isShortOOChord D p) (hq : isShortOOChord D q)
      (hEq : shortOOChordArc D p = shortOOChordArc D q) : p = q := by
    have hp2 : 2 ≤ p.2 := hp.1; have hp14 : p.2 + 14 ≤ D.B := hp.2.1
    have hq2 : 2 ≤ q.2 := hq.1; have hq14 : q.2 + 14 ≤ D.B := hq.2.1
    have hcard : p.2 = q.2 := by
      have hc1 : (shortOOChordArc D p).card = p.2 := by
        unfold shortOOChordArc; rw [Finset.card_image_of_injOn]
        · simp
        · intro a _ b _ hab; have := a.isLt; have := b.isLt
          exact Fin.ext (ownerStep_inj_lt D p.1 (by omega) (by omega) hab)
      have hc2 : (shortOOChordArc D q).card = q.2 := by
        unfold shortOOChordArc; rw [Finset.card_image_of_injOn]
        · simp
        · intro a _ b _ hab; have := a.isLt; have := b.isLt
          exact Fin.ext (ownerStep_inj_lt D q.1 (by omega) (by omega) hab)
      rw [← hc1, ← hc2, hEq]
    have h0mem : p.1 ∈ shortOOChordArc D q := by
      rw [← hEq]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ownerStep_zero D p.1⟩
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h0mem
    have ht_lt := t.isLt
    by_cases ht0 : t.val = 0
    · rw [ht0, ownerStep_zero] at ht; exact Prod.ext ht.symm hcard
    · have hqmem : q.1 ∈ shortOOChordArc D p := by
        rw [hEq]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ownerStep_zero D q.1⟩
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hqmem
      have hs_lt := s.isLt
      rw [← ht, ownerStep_add] at hs
      have := ownerStep_inj_lt D q.1 (by omega) (by omega) (hs.trans (ownerStep_zero D q.1).symm)
      omega
  have hex_max : ∀ p ∈ allChords, ∃ m ∈ maxChords, shortOOChordArc D p ⊆ shortOOChordArc D m := by
    intro p hp
    let supSet := allChords.filter (fun q => shortOOChordArc D p ⊆ shortOOChordArc D q)
    have hne : supSet.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, Finset.Subset.rfl⟩⟩
    obtain ⟨m, hmSup, hmMax⟩ := Finset.exists_max_image supSet (fun q => (shortOOChordArc D q).card) hne
    obtain ⟨hmAll, hpSub⟩ := Finset.mem_filter.mp hmSup
    refine ⟨m, Finset.mem_filter.mpr ⟨hmAll, fun q hq hmq => ?_⟩, hpSub⟩
    exact (Finset.eq_of_subset_of_card_le hmq (hmMax q (Finset.mem_filter.mpr ⟨hq, hpSub.trans hmq⟩))).symm.subset
  have hmax_disj : ∀ p ∈ maxChords, ∀ q ∈ maxChords, p ≠ q →
      Disjoint (shortOOChordArc D p) (shortOOChordArc D q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨hpAll, hpMax⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqAll, hqMax⟩ := Finset.mem_filter.mp hq
    rcases shortOOChord_laminar D hT ((hall_spec p).mp hpAll) ((hall_spec q).mp hqAll)
      (Finset.nonempty_iff_ne_empty.mpr hne) with hsub | hsub
    · exact hpq (harc_eq_implies_eq ((hall_spec p).mp hpAll) ((hall_spec q).mp hqAll)
        (Finset.Subset.antisymm hsub (hpMax q hqAll hsub)))
    · exact hpq (harc_eq_implies_eq ((hall_spec p).mp hpAll) ((hall_spec q).mp hqAll)
        (Finset.Subset.antisymm (hqMax p hpAll hsub) hsub))
  have harc_sub_ooo : ∀ p ∈ allChords, shortOOChordArc D p ⊆ oooBoundaryEdges D := by
    intro p hp k hk
    have hpS := (hall_spec p).mp hp
    obtain ⟨S, hSubV, _, hArcIn, _, _, _, _⟩ := oo_chord_cap_exact D hT p.1 hpS.1 hpS.2.1 hpS.2.2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp
      (hSubV (boundaryEdgeFace D (ownerStep D t.val p.1)) (hArcIn t) (boundaryEdgeApex_spec D (ownerStep D t.val p.1)).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_BoundarySites_iff D _).mpr ⟨ownerStep D s.val p.1, hs⟩⟩
  let nCut := maxChords.card
  let enum := maxChords.equivFin.symm
  let startIdx : Fin nCut → Fin D.B := fun i => (enum i).val.1
  let spanLen : Fin nCut → ℕ := fun i => (enum i).val.2
  let capFaces : Fin nCut → ℕ := fun i => spanLen i - 1
  let kSum : ℕ := ∑ i : Fin nCut, capFaces i
  have hmemMax (i : Fin nCut) : (enum i).val ∈ maxChords := (enum i).property
  have hshort (i : Fin nCut) : isShortOOChord D (enum i).val :=
    (hall_spec _).mp (Finset.mem_filter.mp (hmemMax i)).1
  have hcapPos (i : Fin nCut) : 1 ≤ capFaces i := by have := (hshort i).1; dsimp [capFaces, spanLen]; omega
  have hspanEq (i : Fin nCut) : capFaces i + 1 = spanLen i := by have := (hshort i).1; dsimp [capFaces, spanLen]; omega
  have hexCap (i : Fin nCut) :=
    oo_chord_cap_exact D hT (startIdx i) (hshort i).1 (hshort i).2.1 (hshort i).2.2
  choose excisedFaces hExcSub hExcCard hExcArc hExcOut hExcMid hExcDir hExcCoeff using hexCap
  have hexBack (i : Fin nCut) : ∃ fB : D.Face,
      D.boundary.owner (startIdx i) ∈ fB.val ∧
      D.boundary.owner (ownerStep D (spanLen i) (startIdx i)) ∈ fB.val ∧
      fB ∉ excisedFaces i ∧
      fB.val ∩ BoundarySites D =
        {D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))} := by
    have hAdj := (hshort i).2.2
    -- Edge `{O_{a_i}, O_{a_i + r_i}}` has coefficient 1 in `excisedFaces i` → unique face `fIn ∈ excisedFaces i`.
    have he1 : edgeCoefficient (faceIndicator D (excisedFaces i)) (edgeOfAdjacent hAdj) = 1 := by
      rw [hExcCoeff i]; simp
    have hc1 := (edgeCoefficient_faceIndicator_iff D (excisedFaces i) (edgeOfAdjacent hAdj) hAdj.1 rfl).2.1.mp he1
    obtain ⟨fIn, hfInMem⟩ := Finset.card_pos.mp
      (by omega : 0 < ((excisedFaces i).filter (fun f => touch f (edgeOfAdjacent hAdj))).card)
    obtain ⟨hfInS, hfInTouch⟩ := Finset.mem_filter.mp hfInMem
    obtain ⟨hfIn1, hfIn2⟩ := (touch_edgeOfAdjacent_iff D fIn hAdj).mp hfInTouch
    -- Also `edgeCoefficient (faceIndicator D Finset.univ) (edgeOfAdjacent hAdj) = 0` because the chord is NOT an outer boundary edge.
    have hnot_outer : (D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))) ∉
        directedBoundaryOf D Finset.univ ∧
        (D.boundary.owner (ownerStep D (spanLen i) (startIdx i)), D.boundary.owner (startIdx i)) ∉
        directedBoundaryOf D Finset.univ := by
      have hfull := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer
        D.boundary D.normalizedCover D.rho_half
      have hEqU : directedBoundaryOf D Finset.univ =
          DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary := hfull
      have hnot_bnd (u v : Fin D.B) (huv : (D.boundary.owner u, D.boundary.owner v) ∈
          DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges D.boundary) :
          v = D.boundary.next u := by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp huv
        have h1 := D.owner_injective (congrArg Prod.fst hk)
        have h2 := D.owner_injective (congrArg Prod.snd hk)
        rw [← h1, ← h2]
      have hr2 : 2 ≤ spanLen i := (hshort i).1
      have hr14 : spanLen i + 14 ≤ D.B := (hshort i).2.1
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := hnot_bnd _ _ (hEqU ▸ h)
        rw [← ownerStep_one] at h1
        have := ownerStep_inj_lt D (startIdx i) (by omega) (by omega) h1; omega
      · have h1 := hnot_bnd _ _ (hEqU ▸ h)
        have hstep : D.boundary.next (ownerStep D (spanLen i) (startIdx i)) =
            ownerStep D (spanLen i + 1) (startIdx i) :=
          (Function.iterate_succ_apply' D.boundary.next _ _).symm
        rw [hstep] at h1
        have := ownerStep_inj_lt D (startIdx i) (by omega) (by omega)
          ((ownerStep_zero D _).trans h1); omega
    have heAll0 : edgeCoefficient (faceIndicator D Finset.univ) (edgeOfAdjacent hAdj) = 0 := by
      have hiff := (edgeCoefficient_faceIndicator_iff D Finset.univ (edgeOfAdjacent hAdj) hAdj.1 rfl).1
      cases hval : edgeCoefficient (faceIndicator D Finset.univ) (edgeOfAdjacent hAdj) using Fin.cases with
      | zero => rfl
      | succ k =>
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        rcases hiff.mp hval with h | h
        · exact (hnot_outer.1 h).elim
        · exact (hnot_outer.2 h).elim
    have hcAll2 : (Finset.univ.filter (fun f => touch f (edgeOfAdjacent hAdj))).card = 2 := by
      have h02 := (edgeCoefficient_faceIndicator_iff D Finset.univ (edgeOfAdjacent hAdj) hAdj.1 rfl).2.2.mp heAll0
      have hpos : 0 < (Finset.univ.filter (fun f => touch f (edgeOfAdjacent hAdj))).card :=
        Finset.card_pos.mpr ⟨fIn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfInTouch⟩⟩
      omega
    obtain ⟨fB, hfBMem⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.filter (fun f => touch f (edgeOfAdjacent hAdj))).erase fIn).card by
      rw [Finset.card_erase_of_mem (s := Finset.univ.filter (fun f => touch f (edgeOfAdjacent hAdj)))
        (a := fIn) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfInTouch⟩), hcAll2]; decide)
    obtain ⟨hfBne, hfBTouch⟩ := Finset.mem_erase.mp hfBMem
    have hfBT : touch fB (edgeOfAdjacent hAdj) := (Finset.mem_filter.mp hfBTouch).2
    obtain ⟨hfB1, hfB2⟩ := (touch_edgeOfAdjacent_iff D fB hAdj).mp hfBT
    have hfBnotS : fB ∉ excisedFaces i := by
      intro hfBS
      have hsub : ({fIn, fB} : Finset D.Face) ⊆ (excisedFaces i).filter (fun f => touch f (edgeOfAdjacent hAdj)) := by
        intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hfInS, hfInTouch⟩
        · exact Finset.mem_filter.mpr ⟨hfBS, hfBT⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hfBne.symm, hc1] at hc; omega
    have hfB_soo : fB.val ∩ BoundarySites D =
        {D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))} := by
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨hzfB, hzB⟩ := Finset.mem_inter.mp hz
        by_contra hnot2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot2
        obtain ⟨c, hc⟩ := (mem_BoundarySites_iff D z).mp hzB
        obtain ⟨w, hw_lt, hw_eq⟩ := boundary_owner_cyclic_span D (startIdx i) c
        have hr2 : 2 ≤ spanLen i := (hshort i).1
        have hr14 : spanLen i + 14 ≤ D.B := (hshort i).2.1
        have hw_ne0 : w ≠ 0 := fun h => hnot2.1 (by rw [← hc, ← hw_eq, h, ownerStep_zero])
        have hw_neR : w ≠ spanLen i := fun h => hnot2.2 (by rw [← hc, ← hw_eq, h])
        have hw_gtR : spanLen i < w := by
          by_contra hle; push Not at hle
          exact hfBnotS (hExcMid i ⟨w - 1, by dsimp only [spanLen] at *; omega⟩ fB (by
            rw [show w - 1 + 1 = w by omega, hw_eq, hc]; exact hzfB))
        have hAdjAC : VoronoiAdjacent D.center (D.boundary.owner (startIdx i))
            (D.boundary.owner (ownerStep D w (startIdx i))) :=
          adjacent_of_face D fB (by rw [hw_eq, hc]; exact Ne.symm hnot2.1) hfB1 (by rw [hw_eq, hc]; exact hzfB)
        have hAdjBC : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D (spanLen i) (startIdx i)))
            (D.boundary.owner (ownerStep D (w - spanLen i) (ownerStep D (spanLen i) (startIdx i)))) := by
          rw [ownerStep_add, show spanLen i + (w - spanLen i) = w by omega, hw_eq, hc]
          exact adjacent_of_face D fB (Ne.symm hnot2.2) hfB2 hzfB
        have hspAC := oo_chord_short_span_le D hT (startIdx i) (r := w) (by omega) hw_lt hAdjAC
        have hspBC := oo_chord_short_span_le D hT (ownerStep D (spanLen i) (startIdx i))
          (r := w - spanLen i) (by omega) (by omega) hAdjBC
        rw [min_le_iff] at hspAC hspBC
        by_cases hw_short : w + 14 ≤ D.B
        · have hqAll : (startIdx i, w) ∈ allChords := (hall_spec _).mpr ⟨by omega, hw_short, hAdjAC⟩
          have hsub : shortOOChordArc D (enum i).val ⊆ shortOOChordArc D (startIdx i, w) := by
            intro x hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
            have hs_lt : s.val < spanLen i := s.isLt
            exact Finset.mem_image.mpr ⟨⟨s.val, by omega⟩, Finset.mem_univ _, rfl⟩
          have hrev := (Finset.mem_filter.mp (hmemMax i)).2 _ hqAll hsub
          have hEq := harc_eq_implies_eq (hshort i) ((hall_spec _).mp hqAll) (Finset.Subset.antisymm hsub hrev)
          have : spanLen i = w := congrArg Prod.snd hEq; omega
        · have hbig_short : (D.B - w + spanLen i) + 14 ≤ D.B := by
            rcases hspAC with h1 | h1 <;> rcases hspBC with h2 | h2 <;> omega
          have hstepC : ownerStep D (D.B - w + spanLen i) c = ownerStep D (spanLen i) (startIdx i) := by
            rw [← hw_eq, ownerStep_add,
              show w + (D.B - w + spanLen i) = D.B + spanLen i by omega,
              ← ownerStep_add, ownerStep_B]
          have hAdjCB : VoronoiAdjacent D.center (D.boundary.owner c)
              (D.boundary.owner (ownerStep D (D.B - w + spanLen i) c)) := by
            rw [hstepC, hc]; exact adjacent_of_face D fB hnot2.2 hzfB hfB2
          have hqAll : (c, D.B - w + spanLen i) ∈ allChords :=
            (hall_spec _).mpr ⟨by omega, hbig_short, hAdjCB⟩
          have hsub : shortOOChordArc D (enum i).val ⊆ shortOOChordArc D (c, D.B - w + spanLen i) := by
            intro x hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
            have hs_lt : s.val < spanLen i := s.isLt
            refine Finset.mem_image.mpr ⟨⟨D.B - w + s.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [← hw_eq, ownerStep_add,
              show w + (D.B - w + s.val) = D.B + s.val by omega,
              ← ownerStep_add, ownerStep_B]
          have hrev := (Finset.mem_filter.mp (hmemMax i)).2 _ hqAll hsub
          have hEq := harc_eq_implies_eq (hshort i) ((hall_spec _).mp hqAll) (Finset.Subset.antisymm hsub hrev)
          have : spanLen i = D.B - w + spanLen i := congrArg Prod.snd hEq; omega
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hfB1, D.boundary.owner_boundary _⟩
        · exact Finset.mem_inter.mpr ⟨hfB2, D.boundary.owner_boundary _⟩
    exact ⟨fB, hfB1, hfB2, hfBnotS, hfB_soo⟩
  choose backFace hBackL hBackR hBackNotSelf hBackSOO using hexBack
  have harc_disj : Pairwise fun i j : Fin nCut =>
      Disjoint (shortOOChordArc D (enum i).val) (shortOOChordArc D (enum j).val) := by
    intro i j hij
    exact hmax_disj _ (hmemMax i) _ (hmemMax j) (fun h => hij (enum.injective (Subtype.ext h)))
  have hbiUnion_eq : Finset.univ.biUnion (fun i : Fin nCut => shortOOChordArc D (enum i).val) =
      oooBoundaryEdges D := by
    apply Finset.Subset.antisymm
    · intro k hk; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hk
      exact harc_sub_ooo _ (Finset.mem_filter.mp (hmemMax i)).1 hi
    · intro k hk
      obtain ⟨a, r, hr2, hr14, hadj, t, ht⟩ := oooBoundaryEdge_in_oo_chord_cap D hT hk
      obtain ⟨m, hmMax, hsub⟩ := hex_max (a, r) ((hall_spec _).mpr ⟨hr2, hr14, hadj⟩)
      have hkIn : k ∈ shortOOChordArc D m := hsub (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
      refine Finset.mem_biUnion.mpr ⟨maxChords.equivFin ⟨m, hmMax⟩, Finset.mem_univ _, ?_⟩
      simpa [enum] using hkIn
  have hcap_total_le : kSum + nCut ≤ D.B := by
    have hcard_u : (Finset.univ.biUnion (fun i : Fin nCut => shortOOChordArc D (enum i).val)).card ≤ D.B := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion (fun i : Fin nCut => shortOOChordArc D (enum i).val))
    rw [Finset.card_biUnion (fun i _ j _ hij => harc_disj hij)] at hcard_u
    have hcard_i (i : Fin nCut) : (shortOOChordArc D (enum i).val).card = capFaces i + 1 := by
      unfold shortOOChordArc
      rw [Finset.card_image_of_injOn, Finset.card_univ, Fintype.card_fin, hspanEq i]
      intro a _ b _ hab; have hr14 : (enum i).val.2 + 14 ≤ D.B := (hshort i).2.1
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (ownerStep_inj_lt D (startIdx i) (by omega) (by omega) hab)
    simp_rw [hcard_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hcard_u
    exact hcard_u
  have hcut_short (i : Fin nCut) :
      chainPolarSpan D (capFaces i + 1) (startIdx i) ≤ 2 * Real.arcsin (1 / M0) := by
    rw [hspanEq i]
    have h1 := DiskCovering.N30.Lower.Geometry.OuterShellDecomposition.oo_chord_angle_le D hT.1 (hshort i).2.2
    have hr2 : 2 ≤ spanLen i := (hshort i).1
    have hr14 : spanLen i + 14 ≤ D.B := (hshort i).2.1
    have hle7 : spanLen i ≤ 7 := by omega
    have hch := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.chain_polar_span_eq_le_seven D hT.1 (startIdx i) (r := spanLen i) (by omega) hle7
    rw [← hch.2.2]; exact h1
  have hexc_sub_B (i : Fin nCut) : ∀ f ∈ excisedFaces i, f.val ⊆ BoundarySites D := by
    intro f hf z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hExcSub i f hf hz)
    exact D.boundary.owner_boundary _
  have hexc_disj : Pairwise fun i j : Fin nCut => Disjoint (excisedFaces i) (excisedFaces j) := by
    intro i j hij
    have hri2 : 2 ≤ spanLen i := (hshort i).1
    have hrj2 : 2 ≤ spanLen j := (hshort j).1
    rw [Finset.disjoint_left]
    intro f hfi hfj
    have hsub2 : f.val ⊆ {D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))} := by
      intro z hz
      obtain ⟨ti, _, rfl⟩ := Finset.mem_image.mp (hExcSub i f hfi hz)
      obtain ⟨tj, _, htj⟩ := Finset.mem_image.mp (hExcSub j f hfj hz)
      have hidxEq : ownerStep D ti.val (startIdx i) = ownerStep D tj.val (startIdx j) :=
        (D.owner_injective htj).symm
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hti_pos : 0 < ti.val := by
        by_contra h0; push Not at h0
        exact hnot.1 (by rw [show ti.val = 0 by omega, ownerStep_zero])
      have hti_lt : ti.val < spanLen i := by
        have hlt : ti.val < spanLen i + 1 := ti.isLt
        by_contra hge; push Not at hge
        exact hnot.2 (by rw [show ti.val = spanLen i by omega])
      by_cases htj_lt : tj.val < spanLen j
      · exact Finset.disjoint_left.mp (harc_disj hij)
          (Finset.mem_image.mpr ⟨⟨ti.val, hti_lt⟩, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨⟨tj.val, htj_lt⟩, Finset.mem_univ _, hidxEq.symm⟩)
      · have htj_eq : tj.val = spanLen j := by have hlt : tj.val < spanLen j + 1 := tj.isLt; omega
        have hprevEq : ownerStep D (ti.val - 1) (startIdx i) = ownerStep D (spanLen j - 1) (startIdx j) := by
          have h1 : D.boundary.next (ownerStep D (ti.val - 1) (startIdx i)) =
              D.boundary.next (ownerStep D (spanLen j - 1) (startIdx j)) := by
            have s1 : D.boundary.next (ownerStep D (ti.val - 1) (startIdx i)) = ownerStep D ti.val (startIdx i) := by
              rw [← show (ti.val - 1) + 1 = ti.val by omega]; exact (Function.iterate_succ_apply' D.boundary.next _ _).symm
            have s2 : D.boundary.next (ownerStep D (spanLen j - 1) (startIdx j)) = ownerStep D (spanLen j) (startIdx j) := by
              rw [← show (spanLen j - 1) + 1 = spanLen j by omega]; exact (Function.iterate_succ_apply' D.boundary.next _ _).symm
            rw [s1, s2, hidxEq, htj_eq]
          have h2 := congrArg (boundaryPrev D) h1; simpa [boundaryPrev_next] using h2
        exact Finset.disjoint_left.mp (harc_disj hij)
          (Finset.mem_image.mpr ⟨⟨ti.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨⟨spanLen j - 1, by omega⟩, Finset.mem_univ _, hprevEq.symm⟩)
    have hc := Finset.card_le_card hsub2
    rw [f.card] at hc
    have h2 : ({D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))} :
        Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
    omega
  have hback_not_exc (i j : Fin nCut) : backFace i ∉ excisedFaces j := by
    intro hmem
    have hEq : (backFace i).val ∩ BoundarySites D = (backFace i).val :=
      Finset.inter_eq_left.mpr (hexc_sub_B j (backFace i) hmem)
    have hc := congrArg Finset.card hEq
    rw [(backFace i).card, hBackSOO i, Finset.card_pair (hshort i).2.2.1] at hc
    omega
  have hback_inj : Function.Injective backFace := by
    intro i j hij
    by_contra hne
    have hri2 : 2 ≤ spanLen i := (hshort i).1; have hri14 : spanLen i + 14 ≤ D.B := (hshort i).2.1
    have hrj2 : 2 ≤ spanLen j := (hshort j).1; have hrj14 : spanLen j + 14 ≤ D.B := (hshort j).2.1
    have hSOO_eq : ({D.boundary.owner (startIdx i), D.boundary.owner (ownerStep D (spanLen i) (startIdx i))} : Finset (Fin D.m)) =
        {D.boundary.owner (startIdx j), D.boundary.owner (ownerStep D (spanLen j) (startIdx j))} := by
      rw [← hBackSOO i, ← hBackSOO j, hij]
    rcases pair_finset_eq_iff.mp hSOO_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hS := D.owner_injective h1
      have hE := D.owner_injective h2
      rw [← hS] at hE
      have hrEq : spanLen i = spanLen j :=
        ownerStep_inj_lt D (startIdx i) (by omega) (by omega) hE
      exact hne (enum.injective (Subtype.ext (Prod.ext hS hrEq)))
    · have h1' := D.owner_injective h1
      have h2' := D.owner_injective h2
      rw [← h2', ownerStep_add] at h1'
      have := ownerStep_inj_lt D (startIdx i) (by omega) (by omega)
        (h1'.symm.trans (ownerStep_zero D (startIdx i)).symm)
      omega
  have htel (i : Fin nCut) :
      (∑ j ∈ shortOOChordArc D (enum i).val, scaledSectorArea D j) -
      (∑ f ∈ excisedFaces i, scaledFaceArea D f) =
        cross (scaledCenter D (D.boundary.owner (startIdx i)))
          (scaledCenter D (D.boundary.owner (ownerStep D (capFaces i + 1) (startIdx i)))) / 2 := by
    have hri14 : (enum i).val.2 + 14 ≤ D.B := (hshort i).2.1
    have hU2 : upperRadius ^ 2 ≠ 0 := (sq_pos_of_pos upperRadius_pos).ne'
    have h1 := outsideFaces_scaled_area_eq D (excisedFaces i)
    have htot : (∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2) =
        ∑ k : Fin D.B, scaledSectorArea D k / upperRadius ^ 2 := by
      rw [← Finset.sum_div, ← Finset.sum_div, lemma_B5_area_telescoping D]
    have hsplit : (∑ f ∈ Finset.univ \ excisedFaces i, scaledFaceArea D f / upperRadius ^ 2) +
        (∑ f ∈ excisedFaces i, scaledFaceArea D f / upperRadius ^ 2) =
        ∑ f : D.Face, scaledFaceArea D f / upperRadius ^ 2 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have hS_area : (∑ f ∈ excisedFaces i, scaledFaceArea D f / upperRadius ^ 2) =
        ∑ e ∈ directedBoundaryOf D (excisedFaces i),
          cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2) := by linarith
    rw [hExcDir i] at hS_area
    have hdisjDir : Disjoint
        ((Finset.univ : Finset (Fin (spanLen i))).image (fun t =>
          (D.boundary.owner (ownerStep D t.val (startIdx i)),
           D.boundary.owner (D.boundary.next (ownerStep D t.val (startIdx i))))))
        {(D.boundary.owner (ownerStep D (spanLen i) (startIdx i)), D.boundary.owner (startIdx i))} := by
      rw [Finset.disjoint_singleton_right]; intro hmem
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
      have ht_lt : t.val < (enum i).val.2 := t.isLt
      have hsp_eq : spanLen i = (enum i).val.2 := rfl
      have h1 := D.owner_injective (congrArg Prod.fst ht)
      have := ownerStep_inj_lt D (startIdx i) (by omega) (by omega) h1
      omega
    rw [Finset.sum_union hdisjDir, Finset.sum_singleton] at hS_area
    have harc_sec : (∑ j ∈ shortOOChordArc D (enum i).val, scaledSectorArea D j / upperRadius ^ 2) =
        ∑ e ∈ (Finset.univ : Finset (Fin (spanLen i))).image (fun t =>
          (D.boundary.owner (ownerStep D t.val (startIdx i)),
           D.boundary.owner (D.boundary.next (ownerStep D t.val (startIdx i))))),
          cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2) := by
      unfold shortOOChordArc
      rw [Finset.sum_image (fun a _ b _ h => by have ha : a.val < (enum i).val.2 := a.isLt; have hb : b.val < (enum i).val.2 := b.isLt; exact Fin.ext (ownerStep_inj_lt D (startIdx i) (by omega) (by omega) h)),
          Finset.sum_image (fun a _ b _ h => by have ha : a.val < (enum i).val.2 := a.isLt; have hb : b.val < (enum i).val.2 := b.isLt; exact Fin.ext (ownerStep_inj_lt D (startIdx i) (by omega) (by omega) (D.owner_injective (congrArg Prod.fst h))))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [scaledSectorArea_eq_half_cross_loc D hT.1]; ring
    have hcr_skew : cross (scaledCenter D (D.boundary.owner (ownerStep D (spanLen i) (startIdx i))))
          (scaledCenter D (D.boundary.owner (startIdx i))) =
        - cross (scaledCenter D (D.boundary.owner (startIdx i)))
          (scaledCenter D (D.boundary.owner (ownerStep D (spanLen i) (startIdx i)))) := by
      dsimp [cross]; ring
    rw [hspanEq i]
    have hdiv : ((∑ j ∈ shortOOChordArc D (enum i).val, scaledSectorArea D j) -
        (∑ f ∈ excisedFaces i, scaledFaceArea D f)) / upperRadius ^ 2 =
        (cross (scaledCenter D (D.boundary.owner (startIdx i)))
          (scaledCenter D (D.boundary.owner (ownerStep D (spanLen i) (startIdx i)))) / 2) / upperRadius ^ 2 := by
      rw [sub_div, Finset.sum_div, Finset.sum_div, harc_sec, hS_area, hcr_skew]; ring
    exact (div_left_inj₀ hU2).mp hdiv
  let dec : OOOCapDecomposition D nCut kSum := {
    startIdx := startIdx
    capFaces := capFaces
    capFaces_pos := hcapPos
    capFaces_sum := rfl
    cap_total_le := hcap_total_le
    cut_adj := fun i => by rw [hspanEq i]; exact (hshort i).2.2
    cut_short := hcut_short
    arcEdges := fun i => shortOOChordArc D (enum i).val
    arcEdges_eq := fun i => by unfold shortOOChordArc; rw [hspanEq i]
    arcEdges_disj := harc_disj
    excisedFaces := excisedFaces
    excisedFaces_card := fun i => hExcCard i
    excisedFaces_disj := hexc_disj
    backFace := backFace
    backFace_left := hBackL
    backFace_right := fun i => by rw [hspanEq i]; exact hBackR i
    backFace_not_excised := hback_not_exc
    backFace_inj := hback_inj
    telescope_cap := htel
  }
  refine ⟨nCut, kSum, dec, hbiUnion_eq, fun i t => ?_, hexc_sub_B, fun i => ?_, fun i => ?_⟩
  · exact hExcArc i (t.cast (hspanEq i))
  · rw [hBackSOO i, Finset.card_pair (hshort i).2.2.1]
  · rw [hspanEq i]; exact hBackSOO i

/-! ### Pure-Kernel `OOO` Extension to `B = 19` (`m = 30`) and `m = 29` (`B ∈ {16, 17, 18}`) -/

def oooB19AngleFrontierRows : List (Nat × Nat × Nat) :=
  [(19, 1, 5), (19, 2, 6), (19, 3, 6), (19, 4, 6), (19, 5, 7), (19, 6, 7), (19, 7, 7)]

def oooExtP0Rows : List (Nat × Nat × Nat × Int × Int) :=
  [ ( 7, 6, 33, 420200000, 561700000),
    ( 8, 5, 33, 423600000, 562300000),
    ( 9, 5, 34, 385800000, 555300000),
    (10, 4, 34, 402000000, 558400000),
    (11, 3, 36, 416800000, 561100000),
    (12, 2, 38, 423600000, 562300000),
    (12, 3, 35, 385800000, 555300000),
    (13, 2, 37, 395600000, 557200000),
    (14, 1, 39, 409600000, 559800000),
    (14, 2, 36, 372200000, 552600000),
    (15, 1, 36, 382200000, 554600000) ]

def checkOOOExtP0Row (chordSlopeIv : FixedIv) (row : Nat × Nat × Nat × Int × Int) : Bool :=
  let (nOrd, nCut, fRem, tauN, vN) := row
  let tauIv := FixedIv.ofFrac tauN 1000000000
  let vIv := FixedIv.ofFrac vN 1000000000
  match ownerFnIv q30Iv tauIv with
  | none => false
  | some (_, _, hVal, hpVal) =>
    let zIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sub FixedIv.one (FixedIv.cos vIv)))
    if zIv.lo ≤ 3 * S || 4 * S ≤ zIv.hi then false
    else match capValDerIv zIv with
    | none => false
    | some (capV, capD) =>
      if 0 ≤ capD.hi then false
      else
        let eValIv := FixedIv.sub (FixedIv.add (FixedIv.mul chordSlopeIv vIv) a0Iv) capV
        let eDerIv := FixedIv.sub chordSlopeIv
          (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.mul (FixedIv.sin vIv) capD)))
        let cLo := min hpVal.lo eDerIv.lo
        if cLo ≤ 0 then false
        else
          let lower := FixedIv.add
            (FixedIv.add
              (FixedIv.scaleInt (nOrd : Int) (FixedIv.sub hVal (FixedIv.mul hpVal tauIv)))
              (FixedIv.scaleInt (nCut : Int) (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))))
            (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo))
          let gap := FixedIv.sub lower (FixedIv.scaleInt (fRem : Int) a0Iv)
          0 < gap.lo

def checkB19QuadTaxedBool (chordSlopeIv : FixedIv) : Bool :=
  let zrIv := FixedIv.ofFrac 215 100
  let d0Iv := FixedIv.ofFrac 355 1000
  let vIv := FixedIv.ofFrac 537 1000
  match capValDerIv zrIv, ownerFnIv q30Iv d0Iv with
  | some (capZr, bIv), some (fIv, lpIv, _, _) =>
    if bIv.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bIv.hi then false
    else
      let aIv := FixedIv.sub capZr (FixedIv.mul bIv zrIv)
      let f2 := FixedIv.sq fIv
      let si := FixedIv.sin d0Iv
      let co := FixedIv.cos d0Iv
      let omc := FixedIv.sub FixedIv.one co
      let tOrd := FixedIv.sub (FixedIv.divPosInt (FixedIv.mul f2 si) 2)
        (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.mul f2 omc)))
      let LIv := FixedIv.sub
        (FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add co (FixedIv.mul si lpIv))) 2)
        (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.mul f2 (FixedIv.add si (FixedIv.mul lpIv omc)))))
      let dCutIv := FixedIv.ofFrac 37 200
      let loLHS := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
      let loRHS := FixedIv.mul LIv dCutIv
      if loRHS.lo ≤ loLHS.hi then false
      else
        match capValDerIv (FixedIv.ofFrac 148 100) with
        | none => false
        | some (capLo, _) =>
          let Bhi := FixedIv.sub (FixedIv.sub (FixedIv.mul LIv d0Iv) tOrd) (FixedIv.sub a0Iv aIv)
          let Blo := FixedIv.sub (FixedIv.sub loRHS loLHS) (FixedIv.sub a0Iv capLo)
          let BordHi := max Bhi.hi Blo.hi
          let zIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sub FixedIv.one (FixedIv.cos vIv)))
          if zIv.lo ≤ 3 * S || 4 * S ≤ zIv.hi then false
          else match capValDerIv zIv with
          | none => false
          | some (capV, capD) =>
            if 0 ≤ capD.hi then false
            else
              let eValIv := FixedIv.sub (FixedIv.add (FixedIv.mul chordSlopeIv vIv) a0Iv) capV
              let eDerIv := FixedIv.sub chordSlopeIv
                (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.mul (FixedIv.sin vIv) capD)))
              let cLo := min LIv.lo eDerIv.lo
              if cLo ≤ 0 then false
              else
                let lower := FixedIv.sub
                  (FixedIv.add (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))
                    (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)))
                  (FixedIv.scaleInt 16 (FixedIv.point BordHi))
                let gap := FixedIv.sub lower (FixedIv.scaleInt 37 a0Iv)
                0 < gap.lo
  | _, _ => false

def oooExtAnglePairs : List (Nat × Nat) :=
  [(13, 1), (11, 2), (10, 3), (9, 4), (7, 5), (6, 6), (5, 7), (4, 8), (2, 9)]

def oooExtAngleSumIv (nOrd nCut : Nat) : FixedIv :=
  FixedIv.add (FixedIv.scaleInt (2 * Int.ofNat nOrd) alpha30Iv)
    (FixedIv.scaleInt (Int.ofNat nCut) beta30Iv)

def intLtBool (a b : Int) : Bool := decide (a < b)

private theorem intLtBool_sound {a b : Int} (h : intLtBool a b = true) : a < b := by
  unfold intLtBool at h
  exact of_decide_eq_true h

def checkOOOExtAnglePair (p : Nat × Nat) : Bool :=
  intLtBool (oooExtAngleSumIv p.1 p.2).hi FixedIv.twoPi.lo

def checkOOOExtAnglePairsBool : Bool :=
  oooExtAnglePairs.all checkOOOExtAnglePair

def isOOOAngleImpFast (nOrd nCut : Nat) : Bool :=
  oooExtAnglePairs.any fun (no0, nc0) => nc0 == nCut && nOrd ≤ no0

def checkOOOExtP0Bool : Bool :=
  let m2 := FixedIv.sq m30Iv
  match FixedIv.inv m2 with
  | none => false
  | some invM2 =>
    match fastSqrt (FixedIv.sub FixedIv.one invM2) with
    | none => false
    | some rt =>
      match FixedIv.div (FixedIv.ofInt 2) m30Iv with
      | none => false
      | some twoM =>
        let sinBetaIv := FixedIv.mul twoM rt
        match FixedIv.div (FixedIv.mul m2 sinBetaIv) (FixedIv.scaleInt 2 beta30Iv) with
        | none => false
        | some chordSlopeIv => oooExtP0Rows.all (checkOOOExtP0Row chordSlopeIv)

def checkB19QuadWrapBool : Bool :=
  let m2 := FixedIv.sq m30Iv
  match FixedIv.inv m2 with
  | none => false
  | some invM2 =>
    match fastSqrt (FixedIv.sub FixedIv.one invM2) with
    | none => false
    | some rt =>
      match FixedIv.div (FixedIv.ofInt 2) m30Iv with
      | none => false
      | some twoM =>
        let sinBetaIv := FixedIv.mul twoM rt
        match FixedIv.div (FixedIv.mul m2 sinBetaIv) (FixedIv.scaleInt 2 beta30Iv) with
        | none => false
        | some chordSlopeIv => checkB19QuadTaxedBool chordSlopeIv

def checkOOOB19M29CompBool : Bool :=
  let hasP0 (no nc fr : Nat) : Bool :=
    oooExtP0Rows.any fun (no0, nc0, fr0, _, _) => no0 == no && nc0 == nc && fr ≤ fr0
  let b19Comp := (List.range 9).all fun nc0 =>
    let nc := nc0 + 1
    (List.range (19 - nc + 1)).all fun ks =>
      if ks < nc then true
      else if (nc == 1 && ks == 1) || (nc == 2 && ks == 2) ||
              (nc == 3 && ks == 3) || (nc == 4 && ks == 4) ||
              (nc == 1 && ks == 2) then true
      else hasP0 (19 - nc - ks) nc (58 - 19 - ks) || isOOOAngleImpFast (19 - nc - ks) nc
  let m29Comp := ([16, 17, 18] : List Nat).all fun B =>
    (List.range (B / 2)).all fun nc0 =>
      let nc := nc0 + 1
      (List.range (B - nc + 1)).all fun ks =>
        if ks < nc then true
        else if (B == 17 && nc == 1 && ks == 1) || (B == 18 && nc == 1 && ks == 1) then true
        else hasP0 (B - nc - ks) nc (56 - B - ks) || isOOOAngleImpFast (B - nc - ks) nc
  b19Comp && m29Comp

private theorem checkOOOExtAnglePairs_ok :
    oooExtAnglePairs.all checkOOOExtAnglePair = true := by
  decide +kernel

private theorem checkOOOExtP0_ok : checkOOOExtP0Bool = true := by
  decide +kernel

private theorem checkB19QuadWrap_ok : checkB19QuadWrapBool = true := by
  decide +kernel

private theorem checkOOOB19M29Comp_ok : checkOOOB19M29CompBool = true := by
  decide +kernel

private theorem ooo_p0_cut_chord_lower_loc {sA sB v v0 : ℝ}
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
    dsimp only [b0]; have := Real.arcsin_pos.mpr (div_pos one_pos hM0_pos); linarith
  have hb0_halfPi : b0 < Real.pi / 2 := beta0_lt_halfPi_loc
  have hb0_lt_pi : b0 < Real.pi := by linarith [Real.pi_pos]
  have hsin_conc : (Real.sin b0 / b0) * v ≤ Real.sin v := by
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
        Real.differentiable_sin.differentiableOn
        (by rw [Real.deriv_sin]; exact Real.differentiable_cos.differentiableOn)
      intro x hx; rw [interior_Icc] at hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        Real.deriv_sin, Real.deriv_cos]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le]
    have ht0 : 0 ≤ v / b0 := div_nonneg hv0.le hb0_pos.le
    have ht1 : 0 ≤ 1 - v / b0 := by rw [sub_nonneg, div_le_one hb0_pos]; exact hv_le
    have hcomb := hconc.2 ⟨le_rfl, Real.pi_pos.le⟩ ⟨hb0_pos.le, hb0_lt_pi.le⟩ ht1 ht0 (by ring)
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
  have hz_nn : 0 ≤ z := by
    rw [hz_eq]; have h1 : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    nlinarith [sq_nonneg (sA - sB), mul_pos (by linarith : 0 < sA) (by linarith : 0 < sB)]
  have hcap_tan : capFn z ≤ capFn z0 + capDeriv z0 * (z - z0) :=
    capFn_le_tangent (by linarith) hz0_hi hz_nn hz4
  have hz_ge : 2 * M0 ^ 2 * (1 - Real.cos v) ≤ z := by
    rw [hz_eq]; have h1 : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    have h2 : 2 * M0 ^ 2 * (1 - Real.cos v) ≤ 2 * (sA * sB) * (1 - Real.cos v) :=
      mul_le_mul_of_nonneg_right (by linarith) h1
    linarith [sq_nonneg (sA - sB)]
  have hcap_le_v : capFn z ≤ capFn z0 + capDeriv z0 * (2 * M0 ^ 2 * (1 - Real.cos v) - z0) := by
    have hm := mul_le_mul_of_nonpos_left hz_ge hcapD_neg.le; linarith
  have h1mc_tan : (1 - Real.cos v0) + Real.sin v0 * (v - v0) ≤ 1 - Real.cos v := by
    have hd1 : ∀ t : ℝ, HasDerivAt (fun x => 1 - Real.cos x) (Real.sin t) t := fun t =>
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hderiv_eq : deriv (fun x => 1 - Real.cos x) = Real.sin := funext fun t => (hd1 t).deriv
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.pi / 2)) (fun t => 1 - Real.cos t) := by
      refine convexOn_of_deriv2_nonneg (convex_Icc _ _)
        (continuousOn_const.sub Real.continuous_cos.continuousOn)
        (fun t _ => (hd1 t).differentiableAt.differentiableWithinAt) ?_ ?_
      · rw [hderiv_eq]; exact Real.differentiable_sin.differentiableOn
      · intro x hx; rw [interior_Icc] at hx
        simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
          hderiv_eq, Real.deriv_sin]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
    exact convex_tangent_le hconv ⟨hv0_pos, hv0_le.trans_lt hb0_halfPi⟩
      (hd1 v0) ⟨hv0.le, (hv_le.trans_lt hb0_halfPi).le⟩
  have hcap_lin : capFn z ≤ capFn z0 + 2 * M0 ^ 2 * Real.sin v0 * capDeriv z0 * (v - v0) := by
    have hdiff : 2 * M0 ^ 2 * Real.sin v0 * (v - v0) ≤ 2 * M0 ^ 2 * (1 - Real.cos v) - z0 := by
      dsimp only [z0]; nlinarith [sq_nonneg M0]
    have hm := mul_le_mul_of_nonpos_left hdiff hcapD_neg.le; linarith
  dsimp only [eVal, eDer]; linarith only [hsec_ge, hcap_lin]

private lemma oooExt_angle_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {nCut kSum : ℕ} (dec : OOOCapDecomposition D nCut kSum)
    (hImp : isOOOAngleImpFast (D.B - nCut - kSum) nCut = true) : False := by
  unfold isOOOAngleImpFast at hImp
  obtain ⟨⟨no0, nc0⟩, hmem, hmatch⟩ := List.any_eq_true.mp hImp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨rfl, hno_le⟩
  have hrowOk : (oooExtAngleSumIv no0 nc0).hi < FixedIv.twoPi.lo :=
    intLtBool_sound (List.all_eq_true.mp checkOOOExtAnglePairs_ok (no0, nc0) hmem)
  let cutU : Finset (Fin D.B) := Finset.univ.biUnion dec.arcEdges
  let ordE : Finset (Fin D.B) := Finset.univ \ cutU
  have hpart : (Finset.univ : Finset (Fin D.B)) = ordE ∪ cutU := by
    ext x; simp only [ordE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
  have harc_card (i : Fin nc0) : (dec.arcEdges i).card = dec.capFaces i + 1 := by
    rw [dec.arcEdges_eq i, Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      have hle : dec.capFaces i ≤ kSum :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
      have := i.isLt; have := dec.cap_total_le
      exact Fin.ext (ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) hab)
  have hcutU_card : cutU.card = kSum + nc0 := by
    unfold cutU
    rw [Finset.card_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
    simp_rw [harc_card, Finset.sum_add_distrib, dec.capFaces_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hordE_card : ordE.card = D.B - nc0 - kSum := by
    unfold ordE; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcutU_card]; omega
  have hgap_le (m : Fin D.B) : scaledPolarGap D m ≤ 2 * Real.arcsin upperRadius := by
    have hb3 := (lemma_B3_scaled D hT.1 m).2
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 m).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next m)).2
    rw [alphaMax_Q0_eq] at h1 h2; linarith
  have harc_sum (i : Fin nc0) : (∑ j ∈ dec.arcEdges i, scaledPolarGap D j) =
      chainPolarSpan D (dec.capFaces i + 1) (dec.startIdx i) := by
    rw [dec.arcEdges_eq i, Finset.sum_image]
    · rfl
    · intro a _ b _ hab
      have hle : dec.capFaces i ≤ kSum :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
      have := i.isLt; have := dec.cap_total_le
      exact Fin.ext (ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) hab)
  have hsum_le : 2 * Real.pi ≤
      ((D.B - nc0 - kSum : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) +
        (nc0 : ℝ) * (2 * Real.arcsin (1 / M0)) := by
    rw [← (lemma_B4_ccw_order D hT.1).2.2.2, hpart, Finset.sum_union disjoint_sdiff_self_left]
    have h1 : (∑ j ∈ ordE, scaledPolarGap D j) ≤
        ((D.B - nc0 - kSum : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) := by
      calc _ ≤ ∑ _ ∈ ordE, (2 * Real.arcsin upperRadius) := Finset.sum_le_sum fun j _ => hgap_le j
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hordE_card]
    have h2 : (∑ j ∈ cutU, scaledPolarGap D j) ≤ (nc0 : ℝ) * (2 * Real.arcsin (1 / M0)) := by
      unfold cutU
      rw [Finset.sum_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
      calc _ ≤ ∑ _ : Fin nc0, (2 * Real.arcsin (1 / M0)) := Finset.sum_le_sum fun i _ => by
            rw [harc_sum i]; exact dec.cut_short i
        _ = _ := by simp
    linarith
  have hmon : ((D.B - nc0 - kSum : ℕ) : ℝ) * (2 * Real.arcsin upperRadius) ≤
      (no0 : ℝ) * (2 * Real.arcsin upperRadius) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hno_le)
      (by have := Real.arcsin_nonneg.mpr upperRadius_pos.le; linarith)
  have hrhsC : (oooExtAngleSumIv no0 nc0).Contains
      ((no0 : ℝ) * (2 * Real.arcsin upperRadius) + (nc0 : ℝ) * (2 * Real.arcsin (1 / M0))) := by
    unfold oooExtAngleSumIv
    have h1 := FixedIv.scaleInt_contains (2 * Int.ofNat no0) alpha30Iv_contains
    have h2 := FixedIv.scaleInt_contains (Int.ofNat nc0) beta30Iv_contains
    have h3 := FixedIv.add_contains h1 h2
    have heq : ((2 * Int.ofNat no0 : Int) : ℝ) * Real.arcsin upperRadius +
        ((Int.ofNat nc0 : Int) : ℝ) * (2 * Real.arcsin (1 / M0)) =
        (no0 : ℝ) * (2 * Real.arcsin upperRadius) + (nc0 : ℝ) * (2 * Real.arcsin (1 / M0)) := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rwa [heq] at h3
  have hlt := fixedIv_lt_of_hi_lt_lo_loc hrhsC FixedIv.twoPi_contains hrowOk
  linarith only [hsum_le, hmon, hlt]

private lemma oooExt_p0_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {nCut kSum fMax : ℕ} (dec : OOOCapDecomposition D nCut kSum)
    {tauN vN : Int}
    (hfLe : 2 * D.m - 2 - D.B - kSum ≤ fMax)
    (hRow : (D.B - nCut - kSum, nCut, fMax, tauN, vN) ∈ oooExtP0Rows) : False := by
  have hB := (residualTarget_B_bounds D hT).2.2
  have hp0All := checkOOOExtP0_ok
  unfold checkOOOExtP0Bool at hp0All
  set m2 := FixedIv.sq m30Iv
  cases hinv : FixedIv.inv m2 with
  | none => simp [m2, hinv] at hp0All
  | some invM2 =>
    cases hrt : fastSqrt (FixedIv.sub FixedIv.one invM2) with
    | none => simp [m2, hinv, hrt] at hp0All
    | some rt =>
      cases htwoM : FixedIv.div (FixedIv.ofInt 2) m30Iv with
      | none => simp [m2, hinv, hrt, htwoM] at hp0All
      | some twoM =>
        set sinBetaIv := FixedIv.mul twoM rt
        cases hcs : FixedIv.div (FixedIv.mul m2 sinBetaIv) (FixedIv.scaleInt 2 beta30Iv) with
        | none => simp [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hp0All
        | some chordSlopeIv =>
          simp only [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hp0All
          have hrowOk := List.all_eq_true.mp hp0All _ hRow
          unfold checkOOOExtP0Row at hrowOk
          dsimp only at hrowOk
          set nOrd : ℕ := D.B - nCut - kSum
          set fRem : ℕ := 2 * D.m - 2 - D.B - kSum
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
                  (by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]), Real.cos_arcsin]; ring
              have hcsC : chordSlopeIv.Contains (M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) /
                  (2 * (2 * Real.arcsin (1 / M0)))) :=
                (FixedIv.div_contains hcs (FixedIv.mul_contains hm2C
                  (by rw [hsinBeta_eq]; exact FixedIv.mul_contains htwoMC hrtC))
                  (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 beta30Iv_contains)).1
              have hrowParams : 0 < tauN ∧ tauN < 435000000 ∧ 0 < vN ∧ vN < 565000000 ∧ 7 ≤ nOrd := by
                simp only [oooExtP0Rows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
                rcases hRow with ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ |
                  ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ |
                  ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ |
                  ⟨hno, _, _, rfl, rfl⟩ | ⟨hno, _, _, rfl, rfl⟩ <;> exact ⟨by decide, by decide, by decide, by decide, by omega⟩
              set tauV : ℝ := (tauN : ℝ) / 1000000000
              set vV : ℝ := (vN : ℝ) / 1000000000
              have htauC : tauIv.Contains tauV := FixedIv.ofFrac_contains (by decide)
              have hvC : vIv.Contains vV := FixedIv.ofFrac_contains (by decide)
              have htau_pos : 0 < tauV := div_pos (by exact_mod_cast hrowParams.1) (by norm_num)
              have htau_lt : tauV < 2 * Real.arcsin upperRadius := by
                have h2a := alpha30Iv_contains.1
                have hlt : 435 * S < 2000 * alpha30Iv.lo := by decide +kernel
                have hdiv : ((435 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_loc, mul_div_assoc] at hdiv
                have ht : tauV < 435 / 1000 := by
                  dsimp [tauV]; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
                  exact_mod_cast (show tauN * 1000 < 435 * 1000000000 by omega)
                linarith
              have hv_pos : 0 < vV := div_pos (by exact_mod_cast hrowParams.2.2.1) (by norm_num)
              have hv_le : vV ≤ 2 * Real.arcsin (1 / M0) := by
                have hb := beta30Iv_contains.1
                have hlt : 565 * S < 1000 * beta30Iv.lo := by decide +kernel
                have hdiv : ((565 * S : Int) : ℝ) / (S : ℝ) < ((1000 * beta30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_loc, mul_div_assoc] at hdiv
                have hv' : vV < 565 / 1000 := by
                  dsimp [vV]; rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
                  exact_mod_cast (show vN * 1000 < 565 * 1000000000 by omega)
                linarith
              obtain ⟨_, _, hhC, hhpC, _⟩ := ownerFnIv_sound hown htauC
              set z0 := 2 * M0 ^ 2 * (1 - Real.cos vV)
              have hzC : zIv.Contains z0 := by
                have h := scaleNat_contains_loc 2 (FixedIv.mul_contains hm2C
                  (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hvC)))
                dsimp only [zIv, z0, m2] at h ⊢; convert h using 1; ring
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hzbad
              have hz0_lo : 3 < z0 := by
                have h1 : ((3 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hzbad.1) S_pos_real
                push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_loc] at h1; exact h1.trans_le hzC.1
              have hz0_hi : z0 < 4 := by
                have h1 : (zIv.hi : ℝ) / (S : ℝ) < ((4 * S : Int) : ℝ) / (S : ℝ) :=
                  div_lt_div_of_pos_right (by exact_mod_cast hzbad.2) S_pos_real
                push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_loc] at h1; exact hzC.2.trans_lt h1
              obtain ⟨hcapVC, hcapDC, _, _⟩ := capValDerIv_sound hcvd hzC
              have hcapD_neg : capDeriv z0 < 0 :=
                hcapDC.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast (Int.lt_of_not_ge hcapD_bad)) S_pos_real)
              set chordSlope := M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) / (2 * (2 * Real.arcsin (1 / M0)))
              set eVal := chordSlope * vV + A0 - capFn z0
              set eDer := chordSlope - 2 * M0 ^ 2 * Real.sin vV * capDeriv z0
              have heValC : eValIv.Contains eVal :=
                FixedIv.sub_contains (FixedIv.add_contains (FixedIv.mul_contains hcsC hvC) a0Iv_contains) hcapVC
              have heDerC : eDerIv.Contains eDer := by
                have h := FixedIv.sub_contains hcsC (scaleNat_contains_loc 2
                  (FixedIv.mul_contains hm2C (FixedIv.mul_contains (FixedIv.sin_contains hvC) hcapDC)))
                dsimp only [eDerIv, eDer, m2] at h ⊢; convert h using 1; ring
              set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
              have hc_le_hp : cVal ≤ (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                  (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2)) := by
                have h1 := div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left hpVal.lo eDerIv.lo)) S_pos_real.le
                have hring : (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                    (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2)) =
                    (1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                    (radialLogDeriv upperRadius (tauV / 2) * Real.sin tauV + Real.cos tauV) := by ring
                rw [hring]; exact h1.trans hhpC.1
              have hc_le_eDer : cVal ≤ eDer :=
                (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right hpVal.lo eDerIv.lo)) S_pos_real.le).trans heDerC.1
              let cutU : Finset (Fin D.B) := Finset.univ.biUnion dec.arcEdges
              let ordE : Finset (Fin D.B) := Finset.univ \ cutU
              let E_all : Finset D.Face :=
                (Finset.univ.biUnion dec.excisedFaces) ∪ (Finset.univ.image dec.backFace)
              have harc_card (i : Fin nCut) : (dec.arcEdges i).card = dec.capFaces i + 1 := by
                rw [dec.arcEdges_eq i, Finset.card_image_of_injOn]
                · simp
                · intro a _ b _ hab
                  have hle : dec.capFaces i ≤ kSum :=
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
                  have := i.isLt; have := dec.cap_total_le
                  exact Fin.ext (ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) hab)
              have hcutU_card : cutU.card = kSum + nCut := by
                unfold cutU
                rw [Finset.card_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij)]
                simp_rw [harc_card, Finset.sum_add_distrib, dec.capFaces_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
              have hordE_card : ordE.card = nOrd := by
                unfold ordE nOrd; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, hcutU_card]; omega
              have hE_disj : Disjoint (Finset.univ.biUnion dec.excisedFaces) (Finset.univ.image dec.backFace) := by
                rw [Finset.disjoint_left]; intro f hf1 hf2
                obtain ⟨j, _, hfj⟩ := Finset.mem_biUnion.mp hf1
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf2
                exact dec.backFace_not_excised i j hfj
              have hE_card : E_all.card = kSum + nCut := by
                unfold E_all
                rw [Finset.card_union_of_disjoint hE_disj,
                  Finset.card_biUnion (fun i _ j _ hij => dec.excisedFaces_disj hij),
                  Finset.card_image_of_injective _ dec.backFace_inj]
                simp_rw [dec.excisedFaces_card, dec.capFaces_sum, Finset.card_univ, Fintype.card_fin]
              have hF_card : (Finset.univ \ E_all : Finset D.Face).card = 2 * D.m - 2 - D.B - kSum - nCut := by
                have heul := face_count_euler D
                have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hE_card]
                have := dec.cap_total_le; rcases hT.2.2.1 with hm | hm <;> omega
              have hrest_le : (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) / upperRadius ^ 2 ≤
                  ((2 * D.m - 2 - D.B - kSum - nCut : ℕ) : ℝ) * A0 := by
                rw [Finset.sum_div]
                calc _ ≤ ∑ _ ∈ Finset.univ \ E_all, A0 :=
                      Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hF_card]
              have hsec_eq_face : (∑ j : Fin D.B, scaledSectorArea D j) =
                  (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) +
                  (∑ i : Fin nCut, ∑ f ∈ dec.excisedFaces i, scaledFaceArea D f) +
                  (∑ i : Fin nCut, scaledFaceArea D (dec.backFace i)) := by
                rw [← lemma_B5_area_telescoping D]
                have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ E_all) ∪ E_all := by
                  ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
                conv_lhs => rw [hpartF, Finset.sum_union disjoint_sdiff_self_left]
                unfold E_all
                rw [Finset.sum_union hE_disj, Finset.sum_biUnion (fun i _ j _ hij => dec.excisedFaces_disj hij),
                  Finset.sum_image (fun a _ b _ h => dec.backFace_inj h), add_assoc]
              have hpart_B : (Finset.univ : Finset (Fin D.B)) = ordE ∪ cutU := by
                ext x; simp only [ordE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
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
                have htan := convex_tangent_le DiskCovering.N30.Lower.Residual.Frontend.Realization.threeEdgeH_convexOn ⟨htau_pos, htau_lt⟩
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
                  have hle : dec.capFaces i ≤ kSum :=
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
                  have := i.isLt; have := dec.cap_total_le
                  exact Fin.ext (ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) hab)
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
                rw [dec.telescope_cap i, harc_sum i]
                set v_i := chainPolarSpan D (dec.capFaces i + 1) (dec.startIdx i)
                set p_i := scaledCenter D (D.boundary.owner (dec.startIdx i))
                set q_i := scaledCenter D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i)))
                have hv_pos_i : 0 < v_i := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
                  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                have hv_le_i : v_i ≤ 2 * Real.arcsin (1 / M0) := dec.cut_short i
                have hpos_i := dec.capFaces_pos i
                have hle5 : dec.capFaces i + 1 ≤ 5 := by
                  have hB := (residualTarget_B_bounds D hT).2.2
                  have hle : dec.capFaces i ≤ kSum :=
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq dec.capFaces_sum
                  have hno7 : 7 ≤ D.B - nCut - kSum := hrowParams.2.2.2.2
                  have htot := dec.cap_total_le
                  have hiLt := i.isLt
                  have hsp := oo_chord_short_span_le D hT (dec.startIdx i) (r := dec.capFaces i + 1)
                    (by omega) (by omega) (dec.cut_adj i)
                  rw [min_le_iff] at hsp
                  rcases hsp with h1 | h2 <;> omega
                have hid := DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward.chain_polar_span_eq_le_seven D hT.1
                  (dec.startIdx i) (r := dec.capFaces i + 1) (by omega) (by omega)
                have hang_eq : angle p_i q_i = v_i := hid.2.2
                have hcr_eq : cross p_i q_i / 2 / upperRadius ^ 2 =
                    (1 / 2) * scaledNormRadius D (D.boundary.owner (dec.startIdx i)) *
                      scaledNormRadius D (D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))) *
                      Real.sin v_i := by
                  have hc := cross_eq_length_mul_sin_loc hid.1
                  rw [hc, hang_eq]; dsimp only [p_i, q_i, scaledNormRadius]
                  field_simp [upperRadius_pos.ne']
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
                have hcut_lb := ooo_p0_cut_chord_lower_loc
                  (lemma_B1_radial_band D hT.1 (dec.startIdx i)).1.le
                  (lemma_B1_radial_band D hT.1 (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))).1.le
                  hv_pos_i hv_le_i hv_pos hv_le hsq_eq hz4_i hz0_lo hz0_hi hcapD_neg
                have hc_mono : cVal * v_i ≤ eDer * v_i := mul_le_mul_of_nonneg_right hc_le_eDer hv_pos_i.le
                rw [sub_div, hcr_eq]; linarith
              have hsum_gap : (∑ j ∈ ordE, scaledPolarGap D j) +
                  (∑ i : Fin nCut, ∑ j ∈ dec.arcEdges i, scaledPolarGap D j) = 2 * Real.pi := by
                rw [← Finset.sum_biUnion (fun i _ j _ hij => dec.arcEdges_disj hij),
                  ← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B, (lemma_B4_ccw_order D hT.1).2.2.2]
              have hsum_sec : (∑ j ∈ ordE, scaledSectorArea D j) + (∑ j ∈ cutU, scaledSectorArea D j) =
                  ∑ j : Fin D.B, scaledSectorArea D j := by
                rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B]
              have hgeom_upper : (nOrd : ℝ) *
                    (threeEdgeH upperRadius tauV -
                      ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                        (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) * tauV) +
                  (nCut : ℝ) * (eVal - eDer * vV) + cVal * (2 * Real.pi) ≤ (fRem : ℝ) * A0 := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hordE_card,
                  ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin] at hord_lower hcut_lower
                have hadd := add_le_add hord_lower hcut_lower
                have hmul2pi : cVal * (∑ j ∈ ordE, scaledPolarGap D j) +
                    cVal * (∑ i : Fin nCut, ∑ j ∈ dec.arcEdges i, scaledPolarGap D j) = cVal * (2 * Real.pi) := by
                  rw [← mul_add, hsum_gap]
                have hnat : (2 * D.m - 2 - D.B - kSum - nCut) + nCut = fRem := by
                  have := dec.cap_total_le; rcases hT.2.2.1 with hm | hm <;> dsimp [fRem] <;> omega
                have hf_eq : ((2 * D.m - 2 - D.B - kSum - nCut : ℕ) : ℝ) * A0 + (nCut : ℝ) * A0 =
                    (fRem : ℝ) * A0 := by
                  have hcast : ((2 * D.m - 2 - D.B - kSum - nCut : ℕ) : ℝ) + (nCut : ℝ) = (fRem : ℝ) := by
                    exact_mod_cast hnat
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
              have hhpC' : hpVal.Contains ((1 / 2) * radialRho upperRadius (tauV / 2) ^ 2 *
                  (Real.cos tauV + Real.sin tauV * radialLogDeriv upperRadius (tauV / 2))) := by
                convert hhpC using 1; ring
              have htOrdC := scaleNat_contains_loc nOrd (FixedIv.sub_contains hhC (FixedIv.mul_contains hhpC' htauC))
              have htCutC := scaleNat_contains_loc nCut (FixedIv.sub_contains heValC (FixedIv.mul_contains heDerC hvC))
              have h2piC := FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo)
              have hgapC := FixedIv.sub_contains
                (FixedIv.add_contains (FixedIv.add_contains htOrdC htCutC) h2piC)
                (scaleNat_contains_loc fMax a0Iv_contains)
              have hpos : (0 : ℝ) < ((FixedIv.sub (FixedIv.add (FixedIv.add
                  (FixedIv.scaleInt (nOrd : Int) (FixedIv.sub hVal (FixedIv.mul hpVal tauIv)))
                  (FixedIv.scaleInt (nCut : Int) (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))))
                  (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)))
                  (FixedIv.scaleInt (fMax : Int) a0Iv)).lo : ℝ) / (S : ℝ) :=
                div_pos (Int.cast_pos.mpr hrowOk) S_pos_real
              have hstrict := lt_of_lt_of_le hpos hgapC.1
              have hfMon : (fRem : ℝ) * A0 ≤ (fMax : ℝ) * A0 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hfLe) A0_pos.le
              linarith only [hgeom_upper, hstrict, hfMon]

private lemma b19_quad_cap_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19)
    (dec : OOOCapDecomposition D 1 2)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcB : ∀ i : Fin 1, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D)
    (hBackSOO : ∀ i : Fin 1, (dec.backFace i).val ∩ BoundarySites D =
      {D.boundary.owner (dec.startIdx i),
       D.boundary.owner (ownerStep D (dec.capFaces i + 1) (dec.startIdx i))}) : False := by
  have hp0All := checkB19QuadWrap_ok
  unfold checkB19QuadWrapBool at hp0All
  set m2 := FixedIv.sq m30Iv
  cases hinv : FixedIv.inv m2 with
  | none => simp [m2, hinv] at hp0All
  | some invM2 =>
    cases hrt : fastSqrt (FixedIv.sub FixedIv.one invM2) with
    | none => simp [m2, hinv, hrt] at hp0All
    | some rt =>
      cases htwoM : FixedIv.div (FixedIv.ofInt 2) m30Iv with
      | none => simp [m2, hinv, hrt, htwoM] at hp0All
      | some twoM =>
        set sinBetaIv := FixedIv.mul twoM rt
        cases hcs : FixedIv.div (FixedIv.mul m2 sinBetaIv) (FixedIv.scaleInt 2 beta30Iv) with
        | none => simp [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hp0All
        | some chordSlopeIv =>
          simp only [m2, hinv, hrt, htwoM, sinBetaIv, hcs] at hp0All
          have hqOk := hp0All
          unfold checkB19QuadTaxedBool at hqOk
          set zrIv := FixedIv.ofFrac 215 100
          set d0Iv := FixedIv.ofFrac 355 1000
          set vIv := FixedIv.ofFrac 537 1000
          cases hcvZr : capValDerIv zrIv with
          | none => simp [zrIv, hcvZr] at hqOk
          | some pZr =>
            rcases pZr with ⟨capZr, bIv⟩
            cases hown : ownerFnIv q30Iv d0Iv with
            | none => simp [zrIv, d0Iv, hcvZr, hown] at hqOk
            | some q4 =>
              rcases q4 with ⟨fIv, lpIv, _, _⟩
              simp only [zrIv, d0Iv, hcvZr, hown] at hqOk
              by_cases hbBad : bIv.lo < 0 || (FixedIv.ofFrac 155 1000).lo < bIv.hi
              · simp [hbBad] at hqOk
              simp only [hbBad, Bool.false_eq_true, ↓reduceIte] at hqOk
              set aIv := FixedIv.sub capZr (FixedIv.mul bIv zrIv)
              set f2 := FixedIv.sq fIv
              set si := FixedIv.sin d0Iv
              set co := FixedIv.cos d0Iv
              set omc := FixedIv.sub FixedIv.one co
              set tOrd := FixedIv.sub (FixedIv.divPosInt (FixedIv.mul f2 si) 2)
                (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.mul f2 omc)))
              set LIv := FixedIv.sub
                (FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add co (FixedIv.mul si lpIv))) 2)
                (FixedIv.scaleInt 2 (FixedIv.mul bIv (FixedIv.mul f2 (FixedIv.add si (FixedIv.mul lpIv omc)))))
              set dCutIv := FixedIv.ofFrac 37 200
              set loLHS := FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dCutIv)) 2
              set loRHS := FixedIv.mul LIv dCutIv
              by_cases hloBad : loRHS.lo ≤ loLHS.hi
              · simp [loRHS, loLHS, LIv, f2, si, co, omc, dCutIv, hloBad] at hqOk
              simp only [loRHS, loLHS, LIv, f2, si, co, omc, dCutIv, hloBad, ↓reduceIte] at hqOk
              cases hcvLo : capValDerIv (FixedIv.ofFrac 148 100) with
              | none => simp [hcvLo] at hqOk
              | some pLo =>
                rcases pLo with ⟨capLo, _⟩
                simp only [hcvLo] at hqOk
                set Bhi := FixedIv.sub (FixedIv.sub (FixedIv.mul LIv d0Iv) tOrd) (FixedIv.sub a0Iv aIv)
                set Blo := FixedIv.sub (FixedIv.sub loRHS loLHS) (FixedIv.sub a0Iv capLo)
                set BordHi := max Bhi.hi Blo.hi
                set zIv := FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sub FixedIv.one (FixedIv.cos vIv)))
                by_cases hzBad : zIv.lo ≤ 3 * S || 4 * S ≤ zIv.hi
                · simp [zIv, vIv, hzBad] at hqOk
                simp only [zIv, vIv, hzBad, Bool.false_eq_true, ↓reduceIte] at hqOk
                cases hcvV : capValDerIv zIv with
                | none => simp [zIv, vIv, hcvV] at hqOk
                | some pV =>
                  rcases pV with ⟨capV, capD⟩
                  simp only [zIv, vIv, hcvV] at hqOk
                  by_cases hcdBad : 0 ≤ capD.hi
                  · simp [hcdBad] at hqOk
                  simp only [hcdBad, ↓reduceIte] at hqOk
                  set eValIv := FixedIv.sub (FixedIv.add (FixedIv.mul chordSlopeIv vIv) a0Iv) capV
                  set eDerIv := FixedIv.sub chordSlopeIv
                    (FixedIv.scaleInt 2 (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.mul (FixedIv.sin vIv) capD)))
                  set cLo := min LIv.lo eDerIv.lo
                  by_cases hcBad : cLo ≤ 0
                  · simp [cLo, eDerIv, hcBad] at hqOk
                  simp only [cLo, eDerIv, eValIv, BordHi, Bhi, Blo, tOrd, aIv, hcBad, ↓reduceIte,
                    decide_eq_true_eq] at hqOk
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
                      (by rw [div_le_one hM0_pos]; unfold M0; linarith [Q0_gt_four]), Real.cos_arcsin]; ring
                  have hcsC : chordSlopeIv.Contains (M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) /
                      (2 * (2 * Real.arcsin (1 / M0)))) :=
                    (FixedIv.div_contains hcs (FixedIv.mul_contains hm2C
                      (by rw [hsinBeta_eq]; exact FixedIv.mul_contains htwoMC hrtC))
                      (by simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 beta30Iv_contains)).1
                  have hzrC : zrIv.Contains ((215 : ℝ) / 100) := by
                    simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 215) (den := 100) (by decide)
                  have hd0C : d0Iv.Contains ((355 : ℝ) / 1000) := by
                    simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 355) (den := 1000) (by decide)
                  have hvC : vIv.Contains ((537 : ℝ) / 1000) := by
                    simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 537) (den := 1000) (by decide)
                  have hdCutC : dCutIv.Contains ((37 : ℝ) / 200) := by
                    simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 37) (den := 200) (by decide)
                  obtain ⟨hcapZrC, hbC, _, _⟩ := capValDerIv_sound hcvZr hzrC
                  obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound hown hd0C
                  obtain ⟨hcapLoC, _, _, _⟩ := capValDerIv_sound hcvLo
                    (by simpa only [Int.cast_ofNat] using FixedIv.ofFrac_contains (num := 148) (den := 100) (by decide))
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbBad
                  set bV := capDeriv (215 / 100)
                  set aV := capFn (215 / 100) - bV * (215 / 100)
                  set LV := taxedOrdDeriv bV (355 / 1000)
                  set BhiV := LV * (355 / 1000) - taxedOrdFn bV (355 / 1000) - (A0 - aV)
                  set BloV := LV * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))
                  have hb0 : 0 ≤ bV :=
                    (div_nonneg (by exact_mod_cast hbBad.1) S_pos_real.le).trans hbC.1
                  have hb_var : bV ≤ 155 / 1000 := by
                    have h1 := (FixedIv.ofFrac_contains (num := 155) (den := 1000) (by decide)).1
                    have h2 : (bIv.hi : ℝ) / (S : ℝ) ≤ ((FixedIv.ofFrac 155 1000).lo : ℝ) / (S : ℝ) :=
                      div_le_div_of_nonneg_right (Int.cast_le.mpr hbBad.2) S_pos_real.le
                    norm_num at h1; linarith [hbC.2]
                  have haC : aIv.Contains aV := FixedIv.sub_contains hcapZrC (FixedIv.mul_contains hbC hzrC)
                  have htOrdC : tOrd.Contains (taxedOrdFn bV (355 / 1000)) := by
                    unfold taxedOrdFn
                    have hterm0 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                      (FixedIv.mul_contains (FixedIv.sq_contains hfC) (FixedIv.sin_contains hd0C))
                    have h1 := FixedIv.sub_contains hterm0
                      (scaleNat_contains_loc 2 (FixedIv.mul_contains hbC
                        (FixedIv.mul_contains (FixedIv.sq_contains hfC)
                          (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd0C)))))
                    convert h1 using 1; norm_num; ring
                  have hLC : LIv.Contains LV := by
                    unfold LV taxedOrdDeriv
                    have hterm1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                      (FixedIv.mul_contains (FixedIv.sq_contains hfC)
                        (FixedIv.add_contains (FixedIv.cos_contains hd0C)
                          (FixedIv.mul_contains (FixedIv.sin_contains hd0C) hlpC)))
                    have h1 := FixedIv.sub_contains hterm1
                      (scaleNat_contains_loc 2 (FixedIv.mul_contains hbC
                        (FixedIv.mul_contains (FixedIv.sq_contains hfC)
                          (FixedIv.add_contains (FixedIv.sin_contains hd0C)
                            (FixedIv.mul_contains hlpC
                              (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hd0C)))))))
                    convert h1 using 1; norm_num; ring
                  have hloLHSC : loLHS.Contains ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)) := by
                    have h1 := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                      (FixedIv.mul_contains hm2C (FixedIv.sin_contains hdCutC))
                    convert h1 using 1; norm_num; ring
                  have hloRHSC : loRHS.Contains (LV * (37 / 200)) := FixedIv.mul_contains hLC hdCutC
                  have hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ LV * (37 / 200) :=
                    (fixedIv_lt_of_hi_lt_lo_loc hloLHSC hloRHSC (Int.lt_of_not_ge hloBad)).le
                  have hBhiC : Bhi.Contains BhiV :=
                    FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hLC hd0C) htOrdC)
                      (FixedIv.sub_contains a0Iv_contains haC)
                  have hBloC : Blo.Contains BloV :=
                    FixedIv.sub_contains (FixedIv.sub_contains hloRHSC hloLHSC)
                      (FixedIv.sub_contains a0Iv_contains hcapLoC)
                  have hBord_le : max BhiV BloV ≤ (BordHi : ℝ) / (S : ℝ) := by
                    apply max_le
                    · exact hBhiC.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) S_pos_real.le)
                    · exact hBloC.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) S_pos_real.le)
                  set z0 := 2 * M0 ^ 2 * (1 - Real.cos (537 / 1000))
                  have hzC : zIv.Contains z0 := by
                    have h := scaleNat_contains_loc 2 (FixedIv.mul_contains hm2C
                      (FixedIv.sub_contains FixedIv.one_contains (FixedIv.cos_contains hvC)))
                    dsimp only [zIv, z0, m2] at h ⊢; convert h using 1; ring
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hzBad
                  have hz0_lo : 3 < z0 := by
                    have h1 : ((3 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
                      div_lt_div_of_pos_right (by exact_mod_cast hzBad.1) S_pos_real
                    push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_loc] at h1; exact h1.trans_le hzC.1
                  have hz0_hi : z0 < 4 := by
                    have h1 : (zIv.hi : ℝ) / (S : ℝ) < ((4 * S : Int) : ℝ) / (S : ℝ) :=
                      div_lt_div_of_pos_right (by exact_mod_cast hzBad.2) S_pos_real
                    push_cast at h1; rw [mul_div_cancel_right₀ _ S_ne_zero_loc] at h1; exact hzC.2.trans_lt h1
                  obtain ⟨hcapVC, hcapDC, _, _⟩ := capValDerIv_sound hcvV hzC
                  have hcapD_neg : capDeriv z0 < 0 :=
                    hcapDC.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast (Int.lt_of_not_ge hcdBad)) S_pos_real)
                  set chordSlope := M0 ^ 2 * Real.sin (2 * Real.arcsin (1 / M0)) / (2 * (2 * Real.arcsin (1 / M0)))
                  set eVal := chordSlope * (537 / 1000) + A0 - capFn z0
                  set eDer := chordSlope - 2 * M0 ^ 2 * Real.sin (537 / 1000) * capDeriv z0
                  have heValC : eValIv.Contains eVal :=
                    FixedIv.sub_contains (FixedIv.add_contains (FixedIv.mul_contains hcsC hvC) a0Iv_contains) hcapVC
                  have heDerC : eDerIv.Contains eDer := by
                    have h := FixedIv.sub_contains hcsC (scaleNat_contains_loc 2
                      (FixedIv.mul_contains hm2C (FixedIv.mul_contains (FixedIv.sin_contains hvC) hcapDC)))
                    dsimp only [eDerIv, eDer, m2] at h ⊢; convert h using 1; ring
                  set cVal : ℝ := (cLo : ℝ) / (S : ℝ)
                  have hc_le_L : cVal ≤ LV :=
                    (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) S_pos_real.le).trans hLC.1
                  have hc_le_eDer : cVal ≤ eDer :=
                    (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) S_pos_real.le).trans heDerC.1
                  have hd0_lt_2a : (355 / 1000 : ℝ) < 2 * Real.arcsin upperRadius := by
                    have h2a := alpha30Iv_contains.1
                    have hlt : 355 * S < 2000 * alpha30Iv.lo := by decide +kernel
                    have hdiv : ((355 * S : Int) : ℝ) / (S : ℝ) < ((2000 * alpha30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_loc, mul_div_assoc] at hdiv; linarith
                  have hv_le_b0 : (537 / 1000 : ℝ) ≤ 2 * Real.arcsin (1 / M0) := by
                    have hb := beta30Iv_contains.1
                    have hlt : 537 * S < 1000 * beta30Iv.lo := by decide +kernel
                    have hdiv : ((537 * S : Int) : ℝ) / (S : ℝ) < ((1000 * beta30Iv.lo : Int) : ℝ) / (S : ℝ) :=
                      div_lt_div_of_pos_right (by exact_mod_cast hlt) S_pos_real
                    push_cast at hdiv; rw [mul_div_cancel_right₀ _ S_ne_zero_loc, mul_div_assoc] at hdiv; linarith
                  have hcap0 : dec.capFaces 0 = 2 := by
                    have := dec.capFaces_sum; rw [Fin.sum_univ_one] at this; exact this
                  let cutU : Finset (Fin D.B) := dec.arcEdges 0
                  let ordE : Finset (Fin D.B) := Finset.univ \ cutU
                  have hcutU_eq : cutU = oooBoundaryEdges D := by rw [← hAllOOO]; simp [cutU]
                  have hcutU_card : cutU.card = 3 := by
                    dsimp [cutU]; rw [dec.arcEdges_eq 0, hcap0, Finset.card_image_of_injOn]
                    · simp
                    · intro a _ b _ hab; exact Fin.ext (ownerStep_inj_lt D (dec.startIdx 0) (by omega) (by omega) hab)
                  have hordE_card : ordE.card = 16 := by
                    unfold ordE; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                      Fintype.card_fin, hcutU_card, hB19]
                  have hord_soo (j : Fin D.B) (hj : j ∈ ordE) :
                      (boundaryEdgeFace D j).val ∩ BoundarySites D =
                        {D.boundary.owner j, D.boundary.owner (D.boundary.next j)} := by
                    have hnotOOO : j ∉ oooBoundaryEdges D := by
                      rw [← hcutU_eq]; exact (Finset.mem_sdiff.mp hj).2
                    have hapexSh : boundaryEdgeApex D j ∈ ShellSites D := by
                      rcases boundaryEdgeApex_mem_boundary_or_shell D j with hB' | hSh
                      · exact (hnotOOO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)).elim
                      · exact hSh
                    have hapexNotB : boundaryEdgeApex D j ∉ BoundarySites D :=
                      Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hapexSh
                    rw [boundaryEdgeFace_val D j]
                    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · rintro ⟨rfl | rfl | rfl, hzB⟩
                      · left; rfl
                      · right; rfl
                      · exact (hapexNotB hzB).elim
                    · rintro (rfl | rfl)
                      · exact ⟨Or.inl rfl, D.boundary.owner_boundary _⟩
                      · exact ⟨Or.inr (Or.inl rfl), D.boundary.owner_boundary _⟩
                  have hord_inj : Set.InjOn (boundaryEdgeFace D) (ordE : Set (Fin D.B)) := by
                    intro j1 hj1 j2 hj2 hEq
                    have hpair : ({D.boundary.owner j1, D.boundary.owner (D.boundary.next j1)} : Finset (Fin D.m)) =
                        {D.boundary.owner j2, D.boundary.owner (D.boundary.next j2)} := by
                      rw [← hord_soo j1 hj1, ← hord_soo j2 hj2, hEq]
                    rcases pair_finset_eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
                    · exact D.owner_injective h1
                    · have hj2 : j2 = D.boundary.next j1 := D.owner_injective h2.symm
                      have hj1 : j1 = ownerStep D 2 j1 := by rw [hj2] at h1; exact D.owner_injective h1
                      have := ownerStep_inj_lt D j1 (by omega) (by omega) (hj1.symm.trans (ownerStep_zero D j1).symm)
                      omega
                  let ordFaces : Finset D.Face := ordE.image (boundaryEdgeFace D)
                  let cutFaces : Finset D.Face := dec.excisedFaces 0 ∪ {dec.backFace 0}
                  have hdisj_ord_cut : Disjoint ordFaces cutFaces := by
                    rw [Finset.disjoint_left]
                    intro f hf1 hf2
                    obtain ⟨j, hjOrd, rfl⟩ := Finset.mem_image.mp hf1
                    rcases Finset.mem_union.mp hf2 with hfExc | hfBack
                    · have hEq : (boundaryEdgeFace D j).val ∩ BoundarySites D = (boundaryEdgeFace D j).val :=
                        Finset.inter_eq_left.mpr (hExcB 0 _ hfExc)
                      have hc := congrArg Finset.card hEq
                      rw [(boundaryEdgeFace D j).card, hord_soo j hjOrd,
                        Finset.card_pair (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j)] at hc; omega
                    · rw [Finset.mem_singleton] at hfBack
                      have hpair : ({D.boundary.owner j, D.boundary.owner (D.boundary.next j)} : Finset (Fin D.m)) =
                          {D.boundary.owner (dec.startIdx 0),
                           D.boundary.owner (ownerStep D 3 (dec.startIdx 0))} := by
                        rw [← hord_soo j hjOrd, hfBack, hBackSOO 0, hcap0]
                      rcases pair_finset_eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · have hj : j = dec.startIdx 0 := D.owner_injective h1
                        rw [hj, ← ownerStep_one] at h2
                        have := ownerStep_inj_lt D (dec.startIdx 0) (by omega) (by omega) (D.owner_injective h2); omega
                      · have hj : j = ownerStep D 3 (dec.startIdx 0) := D.owner_injective h1
                        rw [hj] at h2
                        have hstep : D.boundary.next (ownerStep D 3 (dec.startIdx 0)) =
                            ownerStep D 4 (dec.startIdx 0) := (Function.iterate_succ_apply' D.boundary.next _ _).symm
                        rw [hstep] at h2
                        have := ownerStep_inj_lt D (dec.startIdx 0) (by omega) (by omega)
                          ((D.owner_injective h2).trans (ownerStep_zero D _).symm); omega
                  let E_all : Finset D.Face := ordFaces ∪ cutFaces
                  have hE_card : E_all.card = 19 := by
                    have hd2 : Disjoint (dec.excisedFaces 0) {dec.backFace 0} :=
                      Finset.disjoint_singleton_right.mpr (dec.backFace_not_excised 0 0)
                    unfold E_all ordFaces cutFaces
                    rw [Finset.card_union_of_disjoint hdisj_ord_cut,
                      Finset.card_image_of_injOn hord_inj, hordE_card,
                      Finset.card_union_of_disjoint hd2, dec.excisedFaces_card 0, hcap0,
                      Finset.card_singleton]
                  have hrest_card : (Finset.univ \ E_all : Finset D.Face).card = 20 := by
                    have heul := face_count_euler D
                    have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
                    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF, hE_card]
                    omega
                  have hrest_le : (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) / upperRadius ^ 2 ≤ 20 * A0 := by
                    rw [Finset.sum_div]
                    calc _ ≤ ∑ _ ∈ Finset.univ \ E_all, A0 :=
                          Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
                      _ = 20 * A0 := by rw [Finset.sum_const, nsmul_eq_mul, hrest_card]; norm_num
                  have hord_lb : ∑ j ∈ ordE, (cVal * scaledPolarGap D j - (BordHi : ℝ) / (S : ℝ)) ≤
                      (∑ j ∈ ordE, (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j))) / upperRadius ^ 2 +
                        16 * A0 := by
                    rw [Finset.sum_div, show (16 : ℝ) * A0 = ∑ _ ∈ ordE, A0 by rw [Finset.sum_const, nsmul_eq_mul, hordE_card]; norm_num,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun j _ => ?_
                    have hlb := ordinary_edge_taxed_lower D hT.1 j
                      (zr := 215 / 100) (d0 := 355 / 1000) ⟨by norm_num, by norm_num⟩
                      ⟨by norm_num, hd0_lt_2a⟩ hb0 hb_var hL_lo
                    have hd_pos := (lemma_B4_ccw_order D hT.1).2.2.1 j
                    have hc_mono : cVal * scaledPolarGap D j ≤ LV * scaledPolarGap D j :=
                      mul_le_mul_of_nonneg_right hc_le_L hd_pos.le
                    dsimp only at hlb
                    dsimp only [BhiV, BloV, LV, aV, bV] at hBord_le hc_mono
                    rw [sub_div] at hlb ⊢
                    linarith only [hlb, hBord_le, hc_mono]
                  have harc0_sum : (∑ j ∈ cutU, scaledPolarGap D j) = chainPolarSpan D 3 (dec.startIdx 0) := by
                    dsimp [cutU]; rw [dec.arcEdges_eq 0, hcap0, Finset.sum_image]
                    · rfl
                    · intro a _ b _ hab; exact Fin.ext (ownerStep_inj_lt D (dec.startIdx 0) (by omega) (by omega) hab)
                  have hcut_lb : eVal - eDer * (537 / 1000) + cVal * (∑ j ∈ cutU, scaledPolarGap D j) ≤
                      ((∑ j ∈ cutU, scaledSectorArea D j) -
                        (∑ f ∈ dec.excisedFaces 0, scaledFaceArea D f) -
                        scaledFaceArea D (dec.backFace 0)) / upperRadius ^ 2 + A0 := by
                    rw [dec.telescope_cap 0, harc0_sum]
                    set v_0 := chainPolarSpan D 3 (dec.startIdx 0)
                    set p_0 := scaledCenter D (D.boundary.owner (dec.startIdx 0))
                    set q_0 := scaledCenter D (D.boundary.owner (ownerStep D 3 (dec.startIdx 0)))
                    have hv_pos_0 : 0 < v_0 := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
                      ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
                    have hv_le_0 : v_0 ≤ 2 * Real.arcsin (1 / M0) := by
                      have h := dec.cut_short 0; rw [hcap0] at h; exact h
                    have hadj3 : VoronoiAdjacent D.center (D.boundary.owner (dec.startIdx 0))
                        (D.boundary.owner (ownerStep D 3 (dec.startIdx 0))) := by
                      have h := dec.cut_adj 0; rw [hcap0] at h; exact h
                    have hbr3 : D.boundary.owner (ownerStep D 3 (dec.startIdx 0)) ∈ (dec.backFace 0).val := by
                      have h := dec.backFace_right 0; rw [hcap0] at h; exact h
                    have hid := chain_polar_span_eq D hT.1 (dec.startIdx 0) (r := 3) (by decide) (by decide)
                    have hang_eq : angle p_0 q_0 = v_0 := hid.2.2.1
                    have hcr_eq : cross p_0 q_0 / 2 / upperRadius ^ 2 =
                        (1 / 2) * scaledNormRadius D (D.boundary.owner (dec.startIdx 0)) *
                          scaledNormRadius D (D.boundary.owner (ownerStep D 3 (dec.startIdx 0))) *
                          Real.sin v_0 := by
                      have hc := cross_eq_length_mul_sin_loc hid.1
                      rw [hc, hang_eq]; dsimp only [p_0, q_0, scaledNormRadius]
                      field_simp [upperRadius_pos.ne']
                    have hback_le : scaledFaceArea D (dec.backFace 0) / upperRadius ^ 2 ≤
                        capFn (sqDist p_0 q_0 / upperRadius ^ 2) :=
                      scaledFaceArea_div_U_sq_le_capFn D hT.1 (dec.backFace 0) hadj3.1
                        (dec.backFace_left 0) hbr3
                    have hsq_eq : sqDist p_0 q_0 / upperRadius ^ 2 =
                        (scaledNormRadius D (D.boundary.owner (dec.startIdx 0)) -
                          scaledNormRadius D (D.boundary.owner (ownerStep D 3 (dec.startIdx 0)))) ^ 2 +
                        2 * scaledNormRadius D (D.boundary.owner (dec.startIdx 0)) *
                          scaledNormRadius D (D.boundary.owner (ownerStep D 3 (dec.startIdx 0))) *
                          (1 - Real.cos v_0) := by
                      rw [sqDist_div_U_sq_eq_chordSq, hang_eq, chordSq_eq_cos]
                      dsimp only [p_0, q_0, scaledNormRadius]; ring
                    have hz4_0 : sqDist p_0 q_0 / upperRadius ^ 2 ≤ 4 := by
                      rw [div_le_iff₀ (sq_pos_of_pos upperRadius_pos)]
                      exact (scaled_voronoiAdjacent_sqDist_lt D hT.1 hadj3).le
                    have hclb := ooo_p0_cut_chord_lower_loc
                      (lemma_B1_radial_band D hT.1 (dec.startIdx 0)).1.le
                      (lemma_B1_radial_band D hT.1 (ownerStep D 3 (dec.startIdx 0))).1.le
                      hv_pos_0 hv_le_0 (by norm_num) hv_le_b0 hsq_eq hz4_0 hz0_lo hz0_hi hcapD_neg
                    have hc_mono : cVal * v_0 ≤ eDer * v_0 := mul_le_mul_of_nonneg_right hc_le_eDer hv_pos_0.le
                    have hdist : eVal + eDer * (v_0 - 537 / 1000) = eVal - eDer * (537 / 1000) + eDer * v_0 := by ring
                    dsimp only at hclb
                    dsimp only [eVal, eDer, chordSlope, z0] at hdist hc_mono ⊢
                    rw [hcap0, sub_div, hcr_eq]; linarith only [hclb, hback_le, hc_mono, hdist]
                  have hpart_B : (Finset.univ : Finset (Fin D.B)) = ordE ∪ cutU := by
                    ext x; simp only [ordE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
                  have hsum_gap : (∑ j ∈ ordE, scaledPolarGap D j) + (∑ j ∈ cutU, scaledPolarGap D j) = 2 * Real.pi := by
                    rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B, (lemma_B4_ccw_order D hT.1).2.2.2]
                  have hsum_sec : (∑ j ∈ ordE, scaledSectorArea D j) + (∑ j ∈ cutU, scaledSectorArea D j) =
                      ∑ f : D.Face, scaledFaceArea D f := by
                    rw [← Finset.sum_union disjoint_sdiff_self_left, ← hpart_B, ← lemma_B5_area_telescoping D]
                  have hsum_faces : (∑ f : D.Face, scaledFaceArea D f) =
                      (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) +
                      (∑ j ∈ ordE, scaledFaceArea D (boundaryEdgeFace D j)) +
                      (∑ f ∈ dec.excisedFaces 0, scaledFaceArea D f) +
                      scaledFaceArea D (dec.backFace 0) := by
                    have hpartF : (Finset.univ : Finset D.Face) = (Finset.univ \ E_all) ∪ E_all := by
                      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; exact em' _
                    have hd2 : Disjoint (dec.excisedFaces 0) {dec.backFace 0} :=
                      Finset.disjoint_singleton_right.mpr (dec.backFace_not_excised 0 0)
                    conv_lhs => rw [hpartF, Finset.sum_union disjoint_sdiff_self_left]
                    unfold E_all ordFaces cutFaces
                    rw [Finset.sum_union hdisj_ord_cut, Finset.sum_image hord_inj,
                      Finset.sum_union hd2, Finset.sum_singleton]; ring
                  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hordE_card] at hord_lb
                  have hgeom_upper : (eVal - eDer * (537 / 1000)) + 2 * Real.pi * cVal -
                      16 * ((BordHi : ℝ) / (S : ℝ)) ≤ 37 * A0 := by
                    have hadd := add_le_add hord_lb hcut_lb
                    have hrhs : ((∑ j ∈ ordE, scaledSectorArea D j) - ∑ j ∈ ordE, scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
                        16 * A0 + (((∑ j ∈ cutU, scaledSectorArea D j) - (∑ f ∈ dec.excisedFaces 0, scaledFaceArea D f) -
                          scaledFaceArea D (dec.backFace 0)) / upperRadius ^ 2 + A0) =
                        (∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f) / upperRadius ^ 2 + 17 * A0 := by
                      have hnum : ((∑ j ∈ ordE, scaledSectorArea D j) - ∑ j ∈ ordE, scaledFaceArea D (boundaryEdgeFace D j)) +
                          ((∑ j ∈ cutU, scaledSectorArea D j) - (∑ f ∈ dec.excisedFaces 0, scaledFaceArea D f) -
                            scaledFaceArea D (dec.backFace 0)) = ∑ f ∈ Finset.univ \ E_all, scaledFaceArea D f := by
                        linarith [hsum_sec, hsum_faces]
                      calc _ = (((∑ j ∈ ordE, scaledSectorArea D j) - ∑ j ∈ ordE, scaledFaceArea D (boundaryEdgeFace D j)) +
                                ((∑ j ∈ cutU, scaledSectorArea D j) - (∑ f ∈ dec.excisedFaces 0, scaledFaceArea D f) -
                                  scaledFaceArea D (dec.backFace 0))) / upperRadius ^ 2 + 17 * A0 := by ring
                        _ = _ := by rw [hnum]
                    have hlhs : cVal * (∑ j ∈ ordE, scaledPolarGap D j) + cVal * (∑ j ∈ cutU, scaledPolarGap D j) =
                        2 * Real.pi * cVal := by linear_combination cVal * hsum_gap
                    norm_num at hadd; linarith [hadd, hrhs, hlhs, hrest_le]
                  have hgapC := FixedIv.sub_contains
                    (FixedIv.sub_contains
                      (FixedIv.add_contains (FixedIv.sub_contains heValC (FixedIv.mul_contains heDerC hvC))
                        (FixedIv.mul_contains FixedIv.twoPi_contains (FixedIv.point_contains cLo)))
                      (scaleNat_contains_loc 16 (FixedIv.point_contains BordHi)))
                    (scaleNat_contains_loc 37 a0Iv_contains)
                  have hpos : (0 : ℝ) < ((FixedIv.sub (FixedIv.sub
                      (FixedIv.add (FixedIv.sub eValIv (FixedIv.mul eDerIv vIv))
                        (FixedIv.mul FixedIv.twoPi (FixedIv.point cLo)))
                      (FixedIv.scaleInt 16 (FixedIv.point BordHi)))
                      (FixedIv.scaleInt 37 a0Iv)).lo : ℝ) / (S : ℝ) :=
                    div_pos (Int.cast_pos.mpr hqOk) S_pos_real
                  have hstrict := lt_of_lt_of_le hpos hgapC.1
                  norm_num at hstrict; linarith

/-- Whenever `kSum = nCut` in a canonical maximal `OO`-chord decomposition, EVERY
maximal cap is a standalone single `OOO` ear (`capFaces i = 1`), giving
`CleanSingleEarLayout D ∧ singleEarCount D = nCut ∧ quadCapCount D = 0`. -/
private theorem cleanSingleEarLayout_of_canonical_eq (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {nCut : ℕ} (dec : OOOCapDecomposition D nCut nCut)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin nCut, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (hBackCard : ∀ i : Fin nCut, ((dec.backFace i).val ∩ BoundarySites D).card = 2) :
    CleanSingleEarLayout D ∧ singleEarCount D = nCut ∧ quadCapCount D = 0 := by
  have hB := (residualTarget_B_bounds D hT).2.2
  have hcap1 (i : Fin nCut) : dec.capFaces i = 1 := by
    by_contra hne
    have hge2 : 2 ≤ dec.capFaces i := by have := dec.capFaces_pos i; omega
    have hsum : nCut + 1 ≤ ∑ j : Fin nCut, dec.capFaces j := by
      have h1 : ∑ j ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase i, dec.capFaces j :=
        Finset.sum_le_sum fun j _ => dec.capFaces_pos j
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have := i.isLt; omega
    rw [dec.capFaces_sum] at hsum; omega
  have harc_eq2 (i : Fin nCut) :
      dec.arcEdges i = {dec.startIdx i, D.boundary.next (dec.startIdx i)} := by
    rw [dec.arcEdges_eq i, hcap1 i]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      rcases (show t.val = 0 ∨ t.val = 1 by omega) with h | h
      · left; rw [h, ownerStep_zero]
      · right; rw [h, ownerStep_one]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, ownerStep_zero D _⟩
      · exact ⟨⟨1, by decide⟩, ownerStep_one D _⟩
  have hear_at (i : Fin nCut) :
      let k := D.boundary.next (dec.startIdx i)
      ∃ hraw : isRawOOOEars D k, ¬ isQuadCap D k ∧ rawEarBackFace D hraw = dec.backFace i := by
    intro k
    have hadjC : VoronoiAdjacent D.center (D.boundary.owner (dec.startIdx i))
        (D.boundary.owner (D.boundary.next k)) := by
      have h := dec.cut_adj i; rw [hcap1 i] at h; simpa [k, ownerStep] using h
    obtain ⟨fEar, hfEarVal⟩ := three_cycle_is_face D (boundary_next_adjacent D (dec.startIdx i))
      (boundary_next_adjacent D k) (voronoiAdjacent_symm D hadjC)
    have hf1 : boundaryEdgeFace D (dec.startIdx i) = fEar :=
      (boundaryEdgeFace_unique D (dec.startIdx i) (by rw [hfEarVal]; simp) (by rw [hfEarVal]; simp)).symm
    have hf2 : boundaryEdgeFace D k = fEar :=
      (boundaryEdgeFace_unique D k (by rw [hfEarVal]; simp [k]) (by rw [hfEarVal]; simp)).symm
    have hraw : isRawOOOEars D k := by unfold isRawOOOEars; rw [boundaryPrev_next, hf1, hf2]
    have hfEar_ne_back : dec.backFace i ≠ fEar := by
      intro hEq
      have hsub : fEar.val ⊆ BoundarySites D := by
        rw [hfEarVal]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
      have h3 := hBackCard i
      rw [hEq, Finset.inter_eq_left.mpr hsub, fEar.card] at h3; omega
    have hback_eq : rawEarBackFace D hraw = dec.backFace i := by
      have hspec := (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hraw).choose_spec
      have h1 : D.boundary.owner (boundaryPrev D k) ∈ (dec.backFace i).val := by
        rw [boundaryPrev_next]; exact dec.backFace_left i
      have h2 : D.boundary.owner (D.boundary.next k) ∈ (dec.backFace i).val := by
        have h := dec.backFace_right i; rw [hcap1 i] at h; simpa [k, ownerStep] using h
      have hadjPrev : VoronoiAdjacent D.center (D.boundary.owner (boundaryPrev D k))
          (D.boundary.owner (D.boundary.next k)) := by rw [boundaryPrev_next]; exact hadjC
      rcases edge_faces_at_most_two_loc D hadjPrev fEar (rawEarBackFace D hraw) (dec.backFace i)
        (by rw [hfEarVal, boundaryPrev_next]; simp) (by rw [hfEarVal]; simp)
        hspec.2.1 hspec.2.2 h1 h2 with hEq1 | hEq2 | hEq3
      · exact (hspec.1 (show (DiskCovering.N30.Lower.Residual.Frontend.Realization.exists_raw_ear_backFace D hraw).choose =
          boundaryEdgeFace D k from hEq1.symm.trans hf2.symm)).elim
      · exact (hfEar_ne_back hEq2.symm).elim
      · exact hEq3
    have hnotQ : ¬ isQuadCap D k := by
      have hadjPrev : VoronoiAdjacent D.center (D.boundary.owner (boundaryPrev D k))
          (D.boundary.owner (D.boundary.next k)) := by rw [boundaryPrev_next]; exact hadjC
      rintro (⟨_, hfwd⟩ | ⟨_, hbwd⟩)
      · have hfNext_ne_ear : boundaryEdgeFace D (D.boundary.next k) ≠ fEar := by
          intro hEq
          have h3 : D.boundary.owner (D.boundary.next (D.boundary.next k)) ∈ fEar.val :=
            hEq ▸ boundaryEdgeFace_mem_right D (D.boundary.next k)
          rw [hfEarVal] at h3; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          have hs3 : D.boundary.next (D.boundary.next k) = ownerStep D 3 (dec.startIdx i) := rfl
          rw [hs3] at h3
          rcases h3 with h | h | h
          · have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((D.owner_injective h).trans (ownerStep_zero D _).symm); omega
          · have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((D.owner_injective h).trans (ownerStep_one D _).symm); omega
          · have h2s : D.boundary.next k = ownerStep D 2 (dec.startIdx i) := rfl
            rw [h2s] at h
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) (D.owner_injective h); omega
        have hfNext_eq : boundaryEdgeFace D (D.boundary.next k) = dec.backFace i := by
          rcases edge_faces_at_most_two_loc D hadjPrev fEar (boundaryEdgeFace D (D.boundary.next k)) (dec.backFace i)
            (by rw [hfEarVal, boundaryPrev_next]; simp) (by rw [hfEarVal]; simp)
            hfwd (boundaryEdgeFace_mem_left D (D.boundary.next k))
            (by rw [boundaryPrev_next]; exact dec.backFace_left i)
            (by have h := dec.backFace_right i; rw [hcap1 i] at h; simpa [k, ownerStep] using h) with h | h | h
          · exact (hfNext_ne_ear h.symm).elim
          · exact (hfEar_ne_back h.symm).elim
          · exact h
        have hsubB : (boundaryEdgeFace D (D.boundary.next k)).val ⊆ BoundarySites D := by
          have h3ne1 : D.boundary.owner (D.boundary.next k) ≠ D.boundary.owner (D.boundary.next (D.boundary.next k)) :=
            D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) _
          have h3ne3 : D.boundary.owner (boundaryPrev D k) ≠ D.boundary.owner (D.boundary.next (D.boundary.next k)) := by
            intro h; rw [boundaryPrev_next] at h
            have hs3 : D.boundary.next (D.boundary.next k) = ownerStep D 3 (dec.startIdx i) := rfl
            rw [hs3] at h
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((ownerStep_zero D _).trans (D.owner_injective h)); omega
          have hval : (boundaryEdgeFace D (D.boundary.next k)).val =
              {D.boundary.owner (D.boundary.next k),
               D.boundary.owner (D.boundary.next (D.boundary.next k)),
               D.boundary.owner (boundaryPrev D k)} := by
            symm; apply Finset.eq_of_subset_of_card_le
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact boundaryEdgeFace_mem_left D _
              · exact boundaryEdgeFace_mem_right D _
              · exact hfwd
            · rw [(boundaryEdgeFace D _).card,
                Finset.card_insert_of_notMem (by
                  intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h
                  · exact h3ne1 h
                  · exact hadjPrev.1.symm h),
                Finset.card_pair h3ne3.symm]
          rw [hval]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
        have h3 := hBackCard i
        rw [← hfNext_eq, Finset.inter_eq_left.mpr hsubB, (boundaryEdgeFace D _).card] at h3; omega
      · have hfPrev_ne_ear : boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k)) ≠ fEar := by
          intro hEq
          have h3 : D.boundary.owner (boundaryPrev D (boundaryPrev D k)) ∈ fEar.val :=
            hEq ▸ boundaryEdgeFace_mem_left D _
          rw [hfEarVal] at h3; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
          have hpp : boundaryPrev D (boundaryPrev D k) = ownerStep D (D.B - 1) (dec.startIdx i) := by
            rw [boundaryPrev_next, boundaryPrev_eq_ownerStep]
          rw [hpp] at h3
          rcases h3 with h | h | h
          · have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((D.owner_injective h).trans (ownerStep_zero D _).symm); omega
          · have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((D.owner_injective h).trans (ownerStep_one D _).symm); omega
          · have h2s : D.boundary.next k = ownerStep D 2 (dec.startIdx i) := rfl
            rw [h2s] at h
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) (D.owner_injective h); omega
        have hfPrev_eq : boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k)) = dec.backFace i := by
          rcases edge_faces_at_most_two_loc D hadjPrev fEar (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))) (dec.backFace i)
            (by rw [hfEarVal, boundaryPrev_next]; simp) (by rw [hfEarVal]; simp)
            (by have h := boundaryEdgeFace_mem_right D (boundaryPrev D (boundaryPrev D k)); rwa [boundaryNext_prev] at h) hbwd
            (by rw [boundaryPrev_next]; exact dec.backFace_left i)
            (by have h := dec.backFace_right i; rw [hcap1 i] at h; simpa [k, ownerStep] using h) with h | h | h
          · exact (hfPrev_ne_ear h.symm).elim
          · exact (hfEar_ne_back h.symm).elim
          · exact h
        have hsubB : (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val ⊆ BoundarySites D := by
          have hpp : boundaryPrev D (boundaryPrev D k) = ownerStep D (D.B - 1) (dec.startIdx i) := by
            rw [boundaryPrev_next, boundaryPrev_eq_ownerStep]
          have h3ne1 : D.boundary.owner (boundaryPrev D (boundaryPrev D k)) ≠ D.boundary.owner (boundaryPrev D k) := by
            simpa [boundaryNext_prev] using D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega)
              (boundaryPrev D (boundaryPrev D k))
          have h3ne3 : D.boundary.owner (boundaryPrev D (boundaryPrev D k)) ≠ D.boundary.owner (D.boundary.next k) := by
            intro h; rw [hpp] at h
            have h2s : D.boundary.next k = ownerStep D 2 (dec.startIdx i) := rfl
            rw [h2s] at h
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega) (D.owner_injective h); omega
          have hval : (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val =
              {D.boundary.owner (boundaryPrev D (boundaryPrev D k)),
               D.boundary.owner (boundaryPrev D k),
               D.boundary.owner (D.boundary.next k)} := by
            symm; apply Finset.eq_of_subset_of_card_le
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact boundaryEdgeFace_mem_left D _
              · have h := boundaryEdgeFace_mem_right D (boundaryPrev D (boundaryPrev D k))
                rwa [boundaryNext_prev] at h
              · exact hbwd
            · rw [(boundaryEdgeFace D _).card,
                Finset.card_insert_of_notMem (by
                  intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with h | h
                  · exact h3ne1 h
                  · exact h3ne3 h),
                Finset.card_pair hadjPrev.1]
          rw [hval]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact D.boundary.owner_boundary _
        have h3 := hBackCard i
        rw [← hfPrev_eq, Finset.inter_eq_left.mpr hsubB, (boundaryEdgeFace D _).card] at h3; omega
    exact ⟨hraw, hnotQ, hback_eq⟩
  -- Every raw ear `k ∈ rawOOOEars D` must be `next (startIdx i)` for some `i`.
  let tips : Finset (Fin D.B) := Finset.univ.image (fun i : Fin nCut => D.boundary.next (dec.startIdx i))
  have hraw_eq_tips : rawOOOEars D = tips := by
    apply Finset.Subset.antisymm
    · intro k hk
      have hraw : isRawOOOEars D k := (Finset.mem_filter.mp hk).2
      have hkOOO : k ∈ oooBoundaryEdges D := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw
        have hspec := boundaryEdgeApex_spec D k
        have hmem : boundaryEdgeApex D k ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k,
            D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := hval ▸ hspec.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · unfold isOOOBoundaryEdge; rw [h]; exact D.boundary.owner_boundary _
        · exact (hspec.2.1 h).elim
        · exact (hspec.2.2 h).elim
      have hpkOOO : boundaryPrev D k ∈ oooBoundaryEdges D := by
        apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
        have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw
        have hspec := boundaryEdgeApex_spec D (boundaryPrev D k)
        have hmem : boundaryEdgeApex D (boundaryPrev D k) ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k,
            D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
          rw [← hval, ← hraw]; exact hspec.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hspec.2.1 h).elim
        · exact (hspec.2.2 (by rwa [boundaryNext_prev])).elim
        · unfold isOOOBoundaryEdge; rw [h]; exact D.boundary.owner_boundary _
      rw [← hAllOOO] at hkOOO hpkOOO
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hkOOO
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hpkOOO
      rw [harc_eq2 i, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · -- `k = startIdx i`: then `i ≠ j` (else `prev (startIdx i) ∈ {startIdx i, next (startIdx i)}`, impossible since `B ≥ 15`)
        have hij : i ≠ j := by
          intro hEq; subst hEq
          rw [harc_eq2 i, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h
          · have h1 := congrArg D.boundary.next h; rw [boundaryNext_prev, ← ownerStep_one] at h1
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((ownerStep_zero D _).trans h1); omega
          · have h1 := congrArg D.boundary.next h; rw [boundaryNext_prev] at h1
            have h2 : D.boundary.next (D.boundary.next (dec.startIdx i)) = ownerStep D 2 (dec.startIdx i) := rfl
            rw [h2] at h1
            have := ownerStep_inj_lt D (dec.startIdx i) (by omega) (by omega)
              ((ownerStep_zero D _).trans h1); omega
        -- `boundaryEdgeFace D (startIdx i) ∈ excisedFaces i` AND `boundaryEdgeFace D (prev (startIdx i)) ∈ excisedFaces j`,
        -- contradicting `hraw` (`boundaryEdgeFace D (prev k) = boundaryEdgeFace D k`) and `excisedFaces_disj hij`.
        have hf1 : boundaryEdgeFace D (dec.startIdx i) ∈ dec.excisedFaces i := by
          have := hExcArc i ⟨0, by omega⟩; simpa [ownerStep_zero] using this
        have hf2 : boundaryEdgeFace D (boundaryPrev D (dec.startIdx i)) ∈ dec.excisedFaces j := by
          rw [harc_eq2 j, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with h | h
          · rw [h]; have := hExcArc j ⟨0, by omega⟩; simpa [ownerStep_zero] using this
          · rw [h]; have := hExcArc j ⟨1, by rw [hcap1 j]; decide⟩; simpa [ownerStep_one] using this
        rw [hraw] at hf2
        exact (Finset.disjoint_left.mp (dec.excisedFaces_disj hij) hf1 hf2).elim
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro k hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hraw, _, _⟩ := hear_at i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw⟩
  have hsingle_eq_tips : singleEarIndices D = tips := by
    ext k; simp only [singleEarIndices, Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar]
    constructor
    · intro h; rw [← hraw_eq_tips]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩
    · intro hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hraw, hnotQ, _⟩ := hear_at i
      exact ⟨hraw, hnotQ⟩
  have hquad_emp : quadCapIndices D = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hq := (Finset.mem_filter.mp hk).2
    have hraw : isRawOOOEars D k := hq.elim (fun h => h.1) (fun h => h.1)
    have hkt : k ∈ tips := hraw_eq_tips ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkt
    obtain ⟨_, hnotQ, _⟩ := hear_at i
    exact hnotQ hq
  have htips_inj : Function.Injective (fun i : Fin nCut => D.boundary.next (dec.startIdx i)) := by
    intro i j hij
    by_contra hne
    have hstart : dec.startIdx i = dec.startIdx j := by
      have h := congrArg (boundaryPrev D) hij; simpa [boundaryPrev_next] using h
    exact Finset.disjoint_left.mp (dec.arcEdges_disj hne)
      (show dec.startIdx i ∈ dec.arcEdges i by rw [harc_eq2 i]; simp)
      (show dec.startIdx i ∈ dec.arcEdges j by rw [harc_eq2 j, ← hstart]; simp)
  have hclean1 : oooBoundaryEdges D = (singleEarIndices D).biUnion (earOwnedEdges D) := by
    rw [← hAllOOO, hsingle_eq_tips]
    ext x
    simp only [tips, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨D.boundary.next (dec.startIdx i), ⟨i, rfl⟩, ?_⟩
      obtain ⟨_, hnotQ, _⟩ := hear_at i
      unfold isQuadCap at hnotQ; push Not at hnotQ
      unfold earOwnedEdges
      simp only [hnotQ.1, hnotQ.2, ↓reduceIte, boundaryPrev_next]
      rwa [← harc_eq2 i]
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      refine ⟨i, ?_⟩
      obtain ⟨_, hnotQ, _⟩ := hear_at i
      unfold isQuadCap at hnotQ; push Not at hnotQ
      unfold earOwnedEdges at hi
      simp only [hnotQ.1, hnotQ.2, ↓reduceIte, boundaryPrev_next] at hi
      rwa [harc_eq2 i]
  have hclean2 : ∀ (k : Fin D.B) (hk : k ∈ singleEarIndices D),
      ((rawEarBackFace D (Finset.mem_filter.mp hk).2.1).val ∩ BoundarySites D).card = 2 := by
    intro k hk
    have hkt : k ∈ tips := hsingle_eq_tips ▸ hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkt
    obtain ⟨hraw, _, hbackEq⟩ := hear_at i
    rw [hbackEq]; exact hBackCard i
  refine ⟨⟨hclean1, hclean2⟩, ?_, ?_⟩
  · unfold singleEarCount; rw [hsingle_eq_tips, Finset.card_image_of_injective _ htips_inj,
      Finset.card_univ, Fintype.card_fin]
  · unfold quadCapCount; rw [hquad_emp, Finset.card_empty]

/-- Whenever `(nCut, kSum) = (1, 2)` in a canonical maximal `OO`-chord decomposition,
the unique 4-gon cap yields `singleEarCount D = 0 ∧ quadCapCount D = 1`. -/
private theorem quadCap_exact_of_canonical_one_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hB17 : 17 ≤ D.B) (dec : OOOCapDecomposition D 1 2)
    (hAllOOO : Finset.univ.biUnion dec.arcEdges = oooBoundaryEdges D)
    (hExcArc : ∀ i : Fin 1, ∀ t : Fin (dec.capFaces i + 1),
      boundaryEdgeFace D (ownerStep D t.val (dec.startIdx i)) ∈ dec.excisedFaces i)
    (_hExcB : ∀ i : Fin 1, ∀ f ∈ dec.excisedFaces i, f.val ⊆ BoundarySites D) :
    singleEarCount D = 0 ∧ quadCapCount D = 1 := by
  have hB := (residualTarget_B_bounds D hT).2.2
  have hcap0 : dec.capFaces 0 = 2 := by
    have := dec.capFaces_sum; rw [Fin.sum_univ_one] at this; exact this
  set a := dec.startIdx 0
  set k1 := ownerStep D 1 a
  set k2 := ownerStep D 2 a
  set k3 := ownerStep D 3 a
  have hooo_eq : oooBoundaryEdges D = {a, k1, k2} := by
    rw [← hAllOOO]
    have h1 : Finset.univ.biUnion dec.arcEdges = dec.arcEdges 0 := by
      ext x; simp
    rw [h1, dec.arcEdges_eq 0, hcap0]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
      · left; rw [h, ownerStep_zero]
      · right; left; rw [h]
      · right; right; rw [h]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by decide⟩, ownerStep_zero D a⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
  -- Every raw ear `k` has `{prev k, k} ⊆ oooBoundaryEdges D = {a, k1, k2}`, so `k ∈ {k1, k2}`.
  have hraw_sub : rawOOOEars D ⊆ {k1, k2} := by
    intro k hk
    have hraw := (Finset.mem_filter.mp hk).2
    have hval := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw
    have hkOOO : k ∈ oooBoundaryEdges D := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      have hspec := boundaryEdgeApex_spec D k
      have hmem : boundaryEdgeApex D k ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k,
          D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := hval ▸ hspec.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · unfold isOOOBoundaryEdge; rw [h]; exact D.boundary.owner_boundary _
      · exact (hspec.2.1 h).elim
      · exact (hspec.2.2 h).elim
    have hpkOOO : boundaryPrev D k ∈ oooBoundaryEdges D := by
      apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      have hspec := boundaryEdgeApex_spec D (boundaryPrev D k)
      have hmem : boundaryEdgeApex D (boundaryPrev D k) ∈ ({D.boundary.owner (boundaryPrev D k), D.boundary.owner k,
          D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by rw [← hval, ← hraw]; exact hspec.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact (hspec.2.1 h).elim
      · exact (hspec.2.2 (by rwa [boundaryNext_prev])).elim
      · unfold isOOOBoundaryEdge; rw [h]; exact D.boundary.owner_boundary _
    rw [hooo_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hkOOO hpkOOO
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hkOOO with rfl | rfl | rfl
    · exfalso
      rcases hpkOOO with h | h | h
      · have h1 := congrArg D.boundary.next h; rw [boundaryNext_prev, ← ownerStep_one] at h1
        have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans h1); omega
      · have h1 := congrArg D.boundary.next h; rw [boundaryNext_prev] at h1
        have h2 : D.boundary.next k1 = ownerStep D 2 a := rfl; rw [h2] at h1
        have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans h1); omega
      · have h1 := congrArg D.boundary.next h; rw [boundaryNext_prev] at h1
        have h2 : D.boundary.next k2 = ownerStep D 3 a := rfl; rw [h2] at h1
        have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans h1); omega
    · left; rfl
    · right; rfl
  have hf0_in : boundaryEdgeFace D a ∈ dec.excisedFaces 0 := by
    have := hExcArc 0 ⟨0, by rw [hcap0]; decide⟩; simpa [ownerStep_zero] using this
  have hf1_in : boundaryEdgeFace D k1 ∈ dec.excisedFaces 0 := hExcArc 0 ⟨1, by rw [hcap0]; decide⟩
  have hf2_in : boundaryEdgeFace D k2 ∈ dec.excisedFaces 0 := hExcArc 0 ⟨2, by rw [hcap0]; decide⟩
  have hcard2 : (dec.excisedFaces 0).card = 2 := by rw [dec.excisedFaces_card 0, hcap0]
  have hf0_ne_f2 : boundaryEdgeFace D a ≠ boundaryEdgeFace D k2 := by
    intro hEq
    have hsub4 : ({D.boundary.owner a, D.boundary.owner k1, D.boundary.owner k2, D.boundary.owner k3} : Finset (Fin D.m)) ⊆
        (boundaryEdgeFace D a).val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact boundaryEdgeFace_mem_left D a
      · exact boundaryEdgeFace_mem_right D a
      · rw [hEq]; exact boundaryEdgeFace_mem_left D k2
      · rw [hEq]; exact boundaryEdgeFace_mem_right D k2
    have hne (i j : ℕ) (hi : i < 4) (hj : j < 4) (hij : i ≠ j) :
        D.boundary.owner (ownerStep D i a) ≠ D.boundary.owner (ownerStep D j a) := fun h =>
      hij (ownerStep_inj_lt D a (by omega) (by omega) (D.owner_injective h))
    have hc4 : ({D.boundary.owner a, D.boundary.owner k1, D.boundary.owner k2, D.boundary.owner k3} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by
            intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h
            · exact hne 0 1 (by decide) (by decide) (by decide) h
            · exact hne 0 2 (by decide) (by decide) (by decide) h
            · exact hne 0 3 (by decide) (by decide) (by decide) h),
        Finset.card_insert_of_notMem (by
            intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact hne 1 2 (by decide) (by decide) (by decide) h
            · exact hne 1 3 (by decide) (by decide) (by decide) h),
        Finset.card_pair (hne 2 3 (by decide) (by decide) (by decide))]
    have hle := Finset.card_le_card hsub4
    rw [(boundaryEdgeFace D a).card, hc4] at hle; omega
  have h1eq : boundaryEdgeFace D a = boundaryEdgeFace D k1 ∨ boundaryEdgeFace D k1 = boundaryEdgeFace D k2 := by
    by_contra hneither; push Not at hneither
    have hsub3 : ({boundaryEdgeFace D a, boundaryEdgeFace D k1, boundaryEdgeFace D k2} : Finset D.Face) ⊆
        dec.excisedFaces 0 := by
      intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [hneither.1, hf0_ne_f2]),
      Finset.card_pair hneither.2, hcard2] at hle; omega
  have hp1 : boundaryPrev D k1 = a := boundaryPrev_next D a
  have hp2 : boundaryPrev D k2 = k1 := boundaryPrev_next D k1
  have hnext1 : D.boundary.next k1 = k2 := rfl
  have hadj3 : VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (ownerStep D 3 a)) := by
    have h := dec.cut_adj 0; rw [hcap0] at h; exact h
  obtain ⟨S0, _, hS0c, hArc0, _, _, _, hCoeff0⟩ :=
    oo_chord_cap_exact D hT a (r := 3) (by decide) (by omega) hadj3
  have hS0_eq : S0 = {boundaryEdgeFace D a, boundaryEdgeFace D k2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · have := hArc0 ⟨0, by decide⟩; simpa [ownerStep_zero] using this
      · exact hArc0 ⟨2, by decide⟩
    · rw [hS0c, Finset.card_pair hf0_ne_f2]
  rcases h1eq with h01 | h12
  · have hraw1 : isRawOOOEars D k1 := by unfold isRawOOOEars; rw [hp1]; exact h01
    have hnot2 : ¬ isRawOOOEars D k2 := by unfold isRawOOOEars; rw [hp2, ← h01]; exact hf0_ne_f2
    have hOa_in_f2 : D.boundary.owner a ∈ (boundaryEdgeFace D k2).val := by
      have he1 : edgeCoefficient (faceIndicator D S0) (edgeOfAdjacent hadj3) = 1 := by
        rw [hCoeff0]; simp
      have hc1 := (edgeCoefficient_faceIndicator_iff D S0 (edgeOfAdjacent hadj3) hadj3.1 rfl).2.1.mp he1
      obtain ⟨f, hfMem⟩ := Finset.card_pos.mp
        (by omega : 0 < (S0.filter (fun f => touch f (edgeOfAdjacent hadj3))).card)
      obtain ⟨hfS, hfT⟩ := Finset.mem_filter.mp hfMem
      obtain ⟨hfa, hfk3⟩ := (touch_edgeOfAdjacent_iff D f hadj3).mp hfT
      rw [hS0_eq, Finset.mem_insert, Finset.mem_singleton] at hfS
      rcases hfS with rfl | rfl
      · exfalso
        have hval0 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw1
        rw [← h01, hp1, hnext1] at hval0
        rw [hval0] at hfk3; simp only [Finset.mem_insert, Finset.mem_singleton] at hfk3
        rcases hfk3 with h | h | h
        · have := ownerStep_inj_lt D a (by omega) (by omega) ((D.owner_injective h).trans (ownerStep_zero D a).symm); omega
        · have := ownerStep_inj_lt D a (by omega) (by omega) ((D.owner_injective h).trans (ownerStep_one D a).symm); omega
        · have := ownerStep_inj_lt D a (by omega) (by omega) (D.owner_injective h); omega
      · exact hfa
    have hq1 : isQuadCap D k1 := Or.inl ⟨hraw1, by rw [hp1, hnext1]; exact hOa_in_f2⟩
    have hraw_eq : rawOOOEars D = {k1} := by
      apply Finset.Subset.antisymm
      · intro k hk
        have hm := hraw_sub hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl
        · rfl
        · exact (hnot2 (Finset.mem_filter.mp hk).2).elim
      · intro k hk; rw [Finset.mem_singleton] at hk; subst hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw1⟩
    have hse0 : singleEarIndices D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
      have hs := (Finset.mem_filter.mp hk).2
      have hkm : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩
      rw [hraw_eq, Finset.mem_singleton] at hkm; subst hkm; exact hs.2 hq1
    have hqe1 : quadCapIndices D = {k1} := by
      ext k; simp only [quadCapIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        have hkm : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.elim (·.1) (·.1)⟩
        rwa [hraw_eq, Finset.mem_singleton] at hkm
      · rintro rfl; exact hq1
    exact ⟨by unfold singleEarCount; rw [hse0, Finset.card_empty],
           by unfold quadCapCount; rw [hqe1, Finset.card_singleton]⟩
  · have hraw2 : isRawOOOEars D k2 := by unfold isRawOOOEars; rw [hp2]; exact h12
    have hnot1 : ¬ isRawOOOEars D k1 := by unfold isRawOOOEars; rw [hp1, h12]; exact hf0_ne_f2
    have hOk3_in_f0 : D.boundary.owner k3 ∈ (boundaryEdgeFace D a).val := by
      have he1 : edgeCoefficient (faceIndicator D S0) (edgeOfAdjacent hadj3) = 1 := by
        rw [hCoeff0]; simp
      have hc1 := (edgeCoefficient_faceIndicator_iff D S0 (edgeOfAdjacent hadj3) hadj3.1 rfl).2.1.mp he1
      obtain ⟨f, hfMem⟩ := Finset.card_pos.mp
        (by omega : 0 < (S0.filter (fun f => touch f (edgeOfAdjacent hadj3))).card)
      obtain ⟨hfS, hfT⟩ := Finset.mem_filter.mp hfMem
      obtain ⟨hfa, hfk3⟩ := (touch_edgeOfAdjacent_iff D f hadj3).mp hfT
      rw [hS0_eq, Finset.mem_insert, Finset.mem_singleton] at hfS
      rcases hfS with rfl | rfl
      · exact hfk3
      · exfalso
        have hval2 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.rawOOOEars_face_val D hraw2
        rw [hp2] at hval2
        rw [hval2] at hfa; simp only [Finset.mem_insert, Finset.mem_singleton] at hfa
        rcases hfa with h | h | h
        · have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans (D.owner_injective h)); omega
        · have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans (D.owner_injective h)); omega
        · have h3 : D.boundary.next k2 = ownerStep D 3 a := rfl; rw [h3] at h
          have := ownerStep_inj_lt D a (by omega) (by omega) ((ownerStep_zero D a).trans (D.owner_injective h)); omega
    have hq2 : isQuadCap D k2 := Or.inr ⟨hraw2, by rw [hp2, hp1]; exact hOk3_in_f0⟩
    have hraw_eq : rawOOOEars D = {k2} := by
      apply Finset.Subset.antisymm
      · intro k hk
        have hm := hraw_sub hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl
        · exact (hnot1 (Finset.mem_filter.mp hk).2).elim
        · rfl
      · intro k hk; rw [Finset.mem_singleton] at hk; subst hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hraw2⟩
    have hse0 : singleEarIndices D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
      have hs := (Finset.mem_filter.mp hk).2
      have hkm : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1⟩
      rw [hraw_eq, Finset.mem_singleton] at hkm; subst hkm; exact hs.2 hq2
    have hqe1 : quadCapIndices D = {k2} := by
      ext k; simp only [quadCapIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        have hkm : k ∈ rawOOOEars D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.elim (·.1) (·.1)⟩
        rwa [hraw_eq, Finset.mem_singleton] at hkm
      · rintro rfl; exact hq2
    exact ⟨by unfold singleEarCount; rw [hse0, Finset.card_empty],
           by unfold quadCapCount; rw [hqe1, Finset.card_singleton]⟩

/-- **Unconditional `m = 29` Clean Outer Boundary Theorem**:
on EVERY `m = 29` competitor `D` (`ResidualTarget D`), `oooBoundaryEdges D = ∅`
(no `OOO` boundary edges, no single ears, no quad caps). -/
theorem m29_oooBoundaryEdges_empty_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    oooBoundaryEdges D = ∅ ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 := by
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, _, hBackCard, _⟩ :=
    canonical_ooo_cap_decomposition D hT
  have hnc0 : nCut = 0 := by
    by_contra hne
    have hnc1 : 1 ≤ nCut := by omega
    have hks_ge : nCut ≤ kSum := by
      rw [← dec.capFaces_sum]
      calc nCut = ∑ _ : Fin nCut, 1 := by simp
        _ ≤ ∑ i : Fin nCut, dec.capFaces i := Finset.sum_le_sum fun i _ => dec.capFaces_pos i
    have hB_in : D.B ∈ ([16, 17, 18] : List Nat) := by
      have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> simp [h]
    have hchk := checkOOOB19M29Comp_ok
    unfold checkOOOB19M29CompBool at hchk
    simp only [Bool.and_eq_true] at hchk
    have hm29C := hchk.2
    have h1 := List.all_eq_true.mp hm29C D.B hB_in
    have h2 := List.all_eq_true.mp h1 (nCut - 1) (List.mem_range.mpr (by have := dec.cap_total_le; omega))
    have h3 := List.all_eq_true.mp h2 kSum (List.mem_range.mpr (by have := dec.cap_total_le; omega))
    have hncEq : nCut - 1 + 1 = nCut := by omega
    simp only [hncEq, show ¬ kSum < nCut by omega, ↓reduceIte] at h3
    by_cases h1718 : (D.B == 17 && nCut == 1 && kSum == 1) || (D.B == 18 && nCut == 1 && kSum == 1)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1718
      rcases h1718 with ⟨⟨hB17, rfl⟩, rfl⟩ | ⟨⟨hB18, rfl⟩, rfl⟩
      · obtain ⟨hClean, he1, _⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact (m29_polish_201_202_203_on_cover D hT hm29).2.2.2.2.1 hB17 hClean (Or.inl he1)
      · obtain ⟨hClean, he1, _⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact (m29_polish_201_202_203_on_cover D hT hm29).2.2.2.2.2 hB18 hClean (Or.inl he1)
    · simp only [h1718, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h3
      rcases h3 with hp0 | hang
      · obtain ⟨⟨no', nc', fr', tN, vN⟩, hrow, hmatch⟩ := List.any_eq_true.mp hp0
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
        rcases hmatch with ⟨⟨hno, rfl⟩, hfrLe⟩
        rw [hno] at hrow
        exact oooExt_p0_excluded D hT dec (by omega) hrow
      · exact oooExt_angle_excluded D hT dec hang
  subst hnc0
  have hemp : oooBoundaryEdges D = ∅ := by rw [← hAllOOO]; simp
  have hle := ear_cap_edges_le_ooo D
  rw [hemp, Finset.card_empty] at hle
  exact ⟨hemp, by omega, by omega⟩

/-- **Unconditional `m = 30` Full `OOO` Whitelist & Layout Classification (`B ∈ {15..19}`)**:
on EVERY `m = 30` competitor `D` (`ResidualTarget D`), EITHER:
- `CleanSingleEarLayout D ∧ quadCapCount D = 0` with
  `(D.B, singleEarCount D)` in `{15: {0}, 16: {0,1}, 17: {0,1,2}, 18: {0,1,2,3}, 19: {0,1,2}}`, OR
- `D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1`. -/
theorem ooo_whitelist_all_B_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    (CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧
      ((D.B = 15 ∧ singleEarCount D = 0) ∨
       (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
       (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
       (D.B = 18 ∧ singleEarCount D ≤ 3) ∨
       (D.B = 19 ∧ singleEarCount D ≤ 2))) ∨
    (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1) := by
  have hBset := hT.2.2.2.2 hm30
  obtain ⟨nCut, kSum, dec, hAllOOO, hExcArc, hExcB, hBackCard, hBackSOO⟩ :=
    canonical_ooo_cap_decomposition D hT
  by_cases hnc0 : nCut = 0
  · subst hnc0
    have hemp : oooBoundaryEdges D = ∅ := by rw [← hAllOOO]; simp
    obtain ⟨hClean, he1⟩ := cleanSingleEarLayout_of_ooo_empty D hemp
    have hle := ear_cap_edges_le_ooo D
    rw [hemp, Finset.card_empty] at hle
    left; refine ⟨hClean, by omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBset
    rcases hBset with h | h | h | h | h
    · left; exact ⟨h, he1⟩
    · right; left; exact ⟨h, by omega⟩
    · right; right; left; exact ⟨h, by omega⟩
    · right; right; right; left; exact ⟨h, by omega⟩
    · right; right; right; right; exact ⟨h, by omega⟩
  · have hnc1 : 1 ≤ nCut := by omega
    have hks_ge : nCut ≤ kSum := by
      rw [← dec.capFaces_sum]
      calc nCut = ∑ _ : Fin nCut, 1 := by simp
        _ ≤ ∑ i : Fin nCut, dec.capFaces i := Finset.sum_le_sum fun i _ => dec.capFaces_pos i
    by_cases hB18 : D.B ≤ 18
    · have hwl := ooo_whitelist_on_cover D hT hm30 hB18 hnc1 dec
      simp only [DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.oooWhitelist, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at hwl
      rcases hwl with ⟨hB, rfl, rfl⟩ | ⟨hB, rfl, rfl⟩ | ⟨hB, rfl, rfl⟩ | ⟨hB, rfl, rfl⟩ |
          ⟨hB, rfl, rfl⟩ | ⟨hB, rfl, rfl⟩ | ⟨hB, rfl, rfl⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inl ⟨hB, by omega⟩)⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inl ⟨hB, by omega⟩))⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inl ⟨hB, by omega⟩))⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, by omega⟩)))⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, by omega⟩)))⟩
      · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
        exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, by omega⟩)))⟩
      · obtain ⟨he1, he2⟩ := quadCap_exact_of_canonical_one_two D hT (by omega) dec hAllOOO hExcArc hExcB
        exact Or.inr ⟨hB, he1, he2⟩
    · have hB19 : D.B = 19 := by
        have := (residualTarget_B_bounds D hT).2.2; omega
      have hchk := checkOOOB19M29Comp_ok
      unfold checkOOOB19M29CompBool at hchk
      simp only [Bool.and_eq_true] at hchk
      have hb19C := hchk.1
      have h1 := List.all_eq_true.mp hb19C (nCut - 1) (List.mem_range.mpr (by have := dec.cap_total_le; omega))
      have h2 := List.all_eq_true.mp h1 kSum (List.mem_range.mpr (by have := dec.cap_total_le; omega))
      have hncEq : nCut - 1 + 1 = nCut := by omega
      simp only [hncEq, show ¬ kSum < nCut by omega, ↓reduceIte] at h2
      by_cases hkeep : (nCut == 1 && kSum == 1) || (nCut == 2 && kSum == 2) ||
          (nCut == 3 && kSum == 3) || (nCut == 4 && kSum == 4) || (nCut == 1 && kSum == 2)
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hkeep
        rcases hkeep with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
        · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
          exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inr (Or.inr ⟨hB19, by omega⟩)))⟩
        · obtain ⟨hCl, he1, he2⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
          exact Or.inl ⟨hCl, he2, Or.inr (Or.inr (Or.inr (Or.inr ⟨hB19, by omega⟩)))⟩
        · obtain ⟨hCl, he1, _⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
          have hle2 := b19_clean_singleEarCount_le_two D hT hm30 hB19 hCl; omega
        · obtain ⟨hCl, he1, _⟩ := cleanSingleEarLayout_of_canonical_eq D hT dec hAllOOO hExcArc hBackCard
          have hle2 := b19_clean_singleEarCount_le_two D hT hm30 hB19 hCl; omega
        · exact (b19_quad_cap_excluded D hT hm30 hB19 dec hAllOOO hExcB hBackSOO).elim
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h2
        exfalso
        rcases h2 with hp0 | hang
        · obtain ⟨⟨no', nc', fr', tN, vN⟩, hrow, hmatch⟩ := List.any_eq_true.mp hp0
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
          rcases hmatch with ⟨⟨hno, hncEq'⟩, hfrLe⟩
          have hno' : no' = D.B - nCut - kSum := by omega
          rw [hno', hncEq'] at hrow
          exact oooExt_p0_excluded D hT dec (by omega) hrow
        · rw [← hB19] at hang
          exact oooExt_angle_excluded D hT dec hang

/-- **Unconditional `CleanSingleEarLayout D` Constructor**:
for EVERY prepared strict competitor `D` (`ResidualTarget D`), `quadCapCount D = 0`
implies `CleanSingleEarLayout D`. -/
theorem cleanSingleEarLayout_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hq0 : quadCapCount D = 0) :
    CleanSingleEarLayout D := by
  rcases hT.2.2.1 with hm29 | hm30
  · exact (cleanSingleEarLayout_of_ooo_empty D (m29_oooBoundaryEdges_empty_of_cover D hT hm29).1).1
  · rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, _, _⟩ | ⟨_, _, hq1⟩
    · exact hCl
    · omega

/-- **Unconditional Quad-Cap Localization**:
if `1 ≤ quadCapCount D`, then `D.m = 30 ∧ D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1`. -/
theorem quadCap_implies_b18_e1_zero (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hq : 1 ≤ quadCapCount D) :
    D.m = 30 ∧ D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1 := by
  rcases hT.2.2.1 with hm29 | hm30
  · have := (m29_oooBoundaryEdges_empty_of_cover D hT hm29).2.2; omega
  · rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨_, hq0, _⟩ | ⟨hB18, he1, hq1⟩
    · omega
    · exact ⟨hm30, hB18, he1, hq1⟩

/-- **Unconditional `m = 29` Deep-Star & Clean-Boundary Theorem**:
removes ALL `oooBoundaryEdges D = ∅` and `CleanSingleEarLayout D` hypotheses from
`Frontend.Realization.m29_polish_201_202_203_on_cover`. -/
theorem m29_polish_unconditional_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    oooBoundaryEdges D = ∅ ∧ singleEarCount D = 0 ∧ quadCapCount D = 0 ∧
    (D.B = 16 → ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 7) ∧
    (D.B = 17 → ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 7) ∧
    (D.B = 18 → ∀ z ∈ DeepSites D, 5 ≤ siteDegree D z ∧ siteDegree D z ≤ 6) := by
  obtain ⟨hemp, he1, he2⟩ := m29_oooBoundaryEdges_empty_of_cover D hT hm29
  have hm := m29_polish_201_202_203_on_cover D hT hm29
  exact ⟨hemp, he1, he2, fun hB => (hm.1 hB hemp).2, fun hB => hm.2.1 hB hemp,
    fun hB => hm.2.2.1 hB hemp⟩

/-- **Unconditional Deep-Star Degree-Cap Theorem** (no `CleanSingleEarLayout` or
`oooBoundaryEdges = ∅` side hypotheses!). -/
theorem deep_star_deg_cap_unconditional_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    (D.B = 15 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 16 → singleEarCount D = 0 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) ∧
    (D.B = 16 → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
    (D.B = 17 → singleEarCount D = 0 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 9) ∧
    (D.B = 17 → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 17 → singleEarCount D = 2 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 7) ∧
    (D.B = 18 → quadCapCount D = 0 → singleEarCount D = 0 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) ∧
    (D.B = 18 → quadCapCount D = 0 → singleEarCount D = 1 → ∀ z ∈ DeepSites D, siteDegree D z ≤ 8) := by
  have hall := deep_star_deg_cap_all8_on_cover D hT hm30
  have hcl_of_ne18 : D.B ≠ 18 → CleanSingleEarLayout D := fun hne => by
    apply cleanSingleEarLayout_of_cover D hT
    by_contra hq
    have := (quadCap_implies_b18_e1_zero D hT (by omega)).2.1; exact hne this
  have hemp_of_e0 : CleanSingleEarLayout D → singleEarCount D = 0 → oooBoundaryEdges D = ∅ := by
    intro hCl he0
    have hs : singleEarIndices D = ∅ := Finset.card_eq_zero.mp he0
    rw [hCl.1, hs]; simp
  refine ⟨hall.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hB he0; exact hall.2.1 hB (hemp_of_e0 (hcl_of_ne18 (by omega)) he0)
  · intro hB he1; exact hall.2.2.1 hB (hcl_of_ne18 (by omega)) he1
  · intro hB he0; exact hall.2.2.2.1 hB (hemp_of_e0 (hcl_of_ne18 (by omega)) he0)
  · intro hB he1; exact hall.2.2.2.2.1 hB (hcl_of_ne18 (by omega)) he1
  · intro hB he2; exact hall.2.2.2.2.2.1 hB (hcl_of_ne18 (by omega)) he2
  · intro hB hq0 he0; exact hall.2.2.2.2.2.2.1 hB (hemp_of_e0 (cleanSingleEarLayout_of_cover D hT hq0) he0)
  · intro hB hq0 he1; exact hall.2.2.2.2.2.2.2 hB (cleanSingleEarLayout_of_cover D hT hq0) he1

/-! ## Section 2: Unconditional Attached-Leaf Contiguity & `.b18E21A1D13` Closure -/

/-- **Exhaustive Contiguous-Leaf or Single-Ear Dichotomy**:
for EVERY `D` (`ResidualTarget D`) and EVERY attached leaf `x ∈ attachedLeafSites D`,
`OuterShellDecomposition.attachedLeaf_classify` yields EITHER `HasContiguousAttachedLeaf D`
(`leaf4` with `sp = 2`, or `cm4Deg5` with `sp = 3`) OR `1 ≤ singleEarCount D`
(`cm4LeftEar` or `cm4RightEar` with `fanDegree D x = 1`). -/
theorem attachedLeaf_contiguous_or_singleEar (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {x : Fin D.m} (hx : x ∈ attachedLeafSites D) :
    HasContiguousAttachedLeaf D ∨ 1 ≤ singleEarCount D := by
  have horient_cyc : ∀ p q r : Point, orient p q r = orient q r p :=
    fun p q r => by dsimp [orient, cross, vsub]; ring
  have harea_of_dir : ∀ (f : D.Face) (u v w : Fin D.m),
      u ≠ v → u ≠ w → v ≠ w →
      f.val = {u, v, w} →
      (u, v) ∈ directedEdges (positiveTriangle f) →
      scaledFaceArea D f = orient (scaledCenter D u) (scaledCenter D v) (scaledCenter D w) / 2 := by
    intro f u v w _ _ _ hfVal hdir
    set T := positiveTriangle f
    have hTvalid := positiveTriangle_valid D.normalizedCover f
    have hTverts : ({T.a, T.b, T.c} : Finset (Fin D.m)) = {u, v, w} := by
      rw [← hfVal]; exact positiveTriangle_vertices f
    have hab : T.a ≠ T.b := hTvalid.1.1
    have hbc : T.b ≠ T.c := hTvalid.2.1.1
    have hca : T.c ≠ T.a := hTvalid.2.2.1
    have harea_T : scaledFaceArea D f =
        orient (scaledCenter D T.a) (scaledCenter D T.b) (scaledCenter D T.c) / 2 := by
      unfold scaledFaceArea
      have hd1 : (T.a, T.b) ≠ (T.b, T.c) := fun h => hab (congrArg Prod.fst h)
      have hd2 : (T.a, T.b) ≠ (T.c, T.a) := fun h => hca (congrArg Prod.fst h).symm
      have hd3 : (T.b, T.c) ≠ (T.c, T.a) := fun h => hbc (congrArg Prod.fst h)
      change (∑ e ∈ ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _),
        cross (scaledCenter D e.1) (scaledCenter D e.2)) / 2 = _
      rw [Finset.sum_insert (by simp [hd1, hd2]), Finset.sum_insert (by simp [hd3]),
        Finset.sum_singleton]
      dsimp [orient, cross, vsub]; ring
    change (u, v) ∈ ({(T.a, T.b), (T.b, T.c), (T.c, T.a)} : Finset _) at hdir
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hdir
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcw : T.c = w := by
        have hm : T.c ∈ ({T.a, T.b, w} : Finset (Fin D.m)) := by rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hca h).elim
        · exact (hbc h.symm).elim
        · exact h
      rw [harea_T, hcw]
    · have haw : T.a = w := by
        have hm : T.a ∈ ({T.b, T.c, w} : Finset (Fin D.m)) := by rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hab h).elim
        · exact (hca h.symm).elim
        · exact h
      rw [harea_T, haw, horient_cyc]
    · have hbw : T.b = w := by
        have hm : T.b ∈ ({T.c, T.a, w} : Finset (Fin D.m)) := by rw [← hTverts]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hbc h).elim
        · exact (hab h.symm).elim
        · exact h
      rw [harea_T, hbw, horient_cyc, horient_cyc]
  cases attachedLeaf_classify D hT x hx with
  | leaf4 lf hxEq hfan =>
    left
    subst hxEq
    obtain ⟨hpa, hpb, hpq, hxa, hxb, hxq, hab, hbq, haq⟩ := lf.sites_distinct
    obtain ⟨hf12, hf13, hf14, hf23, hf24, hf34⟩ := lf.faces_distinct
    have hf2_eq : boundaryEdgeFace D lf.k0 = lf.f2 :=
      (boundaryEdgeFace_unique D lf.k0 (by rw [lf.hf2_val]; simp) (by rw [lf.hf2_val]; simp)).symm
    have hf3_eq : boundaryEdgeFace D (D.boundary.next lf.k0) = lf.f3 :=
      (boundaryEdgeFace_unique D (D.boundary.next lf.k0) (by rw [lf.hf3_val]; simp)
        (by rw [lf.hf3_val]; simp [ownerStep])).symm
    have hapex_eq : ∀ j : Fin 2, boundaryEdgeApex D (ownerStep D j.val lf.k0) = lf.x := by
      intro j
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
      · rw [h, ownerStep_zero]
        have hspec := boundaryEdgeApex_spec D lf.k0
        rw [hf2_eq, lf.hf2_val] at hspec
        simp only [Finset.mem_insert, Finset.mem_singleton] at hspec
        rcases hspec.1 with ha | hb | hc
        · exact ha
        · exact (hspec.2.1 hb).elim
        · exact (hspec.2.2 hc).elim
      · rw [h, ownerStep_one]
        have hspec := boundaryEdgeApex_spec D (D.boundary.next lf.k0)
        rw [hf3_eq, lf.hf3_val] at hspec
        simp only [Finset.mem_insert, Finset.mem_singleton] at hspec
        rcases hspec.1 with ha | hb | hc
        · exact ha
        · exact (hspec.2.1 hb).elim
        · exact (hspec.2.2 (by simpa [ownerStep] using hc)).elim
    have hpa_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
      adjacent_of_face D lf.f1 hpa (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hpq_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 2 lf.k0)) :=
      adjacent_of_face D lf.f4 hpq (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    refine ⟨lf.x, lf.p, lf.k0, 2, lf.f1, lf.f4, hx, le_rfl, by omega, hapex_eq, hpa_adj, hpq_adj,
      hf14, by rw [lf.hf1_val]; simp, by rw [lf.hf4_val]; simp, ?_, ?_, ?_, ?_⟩
    · intro j; rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
      · rw [h, ownerStep_zero, hf2_eq]; exact hf12
      · rw [h, ownerStep_one, hf3_eq]; exact hf13
    · intro j; rcases (show j.val = 0 ∨ j.val = 1 by omega) with h | h
      · rw [h, ownerStep_zero, hf2_eq]; exact hf24.symm
      · rw [h, ownerStep_one, hf3_eq]; exact hf34.symm
    · have ha := harea_of_dir lf.f1 lf.p (D.boundary.owner lf.k0) lf.x hpa lf.p_ne_x hxa.symm
        lf.hf1_val lf.hf1_dir
      rw [ha, horient_cyc, horient_cyc]
    · have ha := harea_of_dir lf.f4 (D.boundary.owner (ownerStep D 2 lf.k0)) lf.p lf.x
        hpq.symm hxq.symm lf.p_ne_x (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
      rw [ha, horient_cyc, horient_cyc]
  | cm4LeftEar lf _ hEar _ _ _ =>
    right
    exact Finset.card_pos.mpr ⟨ownerStep D 1 lf.k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
  | cm4RightEar lf _ hEar _ _ _ =>
    right
    exact Finset.card_pos.mpr ⟨ownerStep D 2 lf.k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEar⟩⟩
  | cm4Deg5 lf hxEq hfan hAllX =>
    left
    subst hxEq
    obtain ⟨hpa, hpb, hpc, hpq, hxa, hxb, hxc, hxq, hab, hac, haq, hbc, hbq, hcq⟩ := lf.sites_distinct
    have hfBndIn (j : Fin 3) : boundaryEdgeFace D (ownerStep D j.val lf.k0) ∈ lf.faces := by
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with h | h | h
      · apply lf.hIncB; unfold incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h, ownerStep_zero]; exact boundaryEdgeFace_mem_right D lf.k0
      · apply lf.hIncB; unfold incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h]; exact boundaryEdgeFace_mem_left D (ownerStep D 1 lf.k0)
      · apply lf.hIncC; unfold incidentFaces; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [h]; exact boundaryEdgeFace_mem_left D (ownerStep D 2 lf.k0)
    have hapex_eq (j : Fin 3) : boundaryEdgeApex D (ownerStep D j.val lf.k0) = lf.x := by
      have hxIn : lf.x ∈ (boundaryEdgeFace D (ownerStep D j.val lf.k0)).val := hAllX _ (hfBndIn j)
      rw [boundaryEdgeFace_val] at hxIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxIn
      have hxInt : lf.x ∈ D.interiorSites := ShellSites_subset_interior D lf.x_shell
      rcases hxIn with h1 | h2 | h3
      · exact ((mem_interiorSites_iff D lf.x).mp hxInt (h1 ▸ D.boundary.owner_boundary _)).elim
      · exact ((mem_interiorSites_iff D lf.x).mp hxInt (h2 ▸ D.boundary.owner_boundary _)).elim
      · exact h3.symm
    have hf1_ne_f4 : lf.f1 ≠ lf.f4 := by
      intro hEq
      have hm : D.boundary.owner (ownerStep D 3 lf.k0) ∈ lf.f1.val := by rw [hEq, lf.hf4_val]; simp
      rw [lf.hf1_val] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact hpq h.symm
      · exact haq h.symm
      · exact hxq h.symm
    have hpa_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner lf.k0) :=
      adjacent_of_face D lf.f1 hpa (by rw [lf.hf1_val]; simp) (by rw [lf.hf1_val]; simp)
    have hpq_adj : VoronoiAdjacent D.center lf.p (D.boundary.owner (ownerStep D 3 lf.k0)) :=
      adjacent_of_face D lf.f4 hpq (by rw [lf.hf4_val]; simp) (by rw [lf.hf4_val]; simp)
    have hf1_ne_bnd (j : Fin 3) : lf.f1 ≠ boundaryEdgeFace D (ownerStep D j.val lf.k0) := by
      intro hEq
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      have hpIn : lf.p ∈ (boundaryEdgeFace D (ownerStep D j.val lf.k0)).val := by
        rw [← hEq, lf.hf1_val]; simp
      rw [boundaryEdgeFace_val, hapex_eq j] at hpIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpIn
      rcases hpIn with h | h | h
      · exact hnb _ h
      · exact hnb _ h
      · exact lf.p_ne_x h
    have hf4_ne_bnd (j : Fin 3) : lf.f4 ≠ boundaryEdgeFace D (ownerStep D j.val lf.k0) := by
      intro hEq
      have hnb (k : Fin D.B) : lf.p ≠ D.boundary.owner k := fun h =>
        (mem_interiorSites_iff D lf.p).mp lf.p_int (h ▸ D.boundary.owner_boundary k)
      have hpIn : lf.p ∈ (boundaryEdgeFace D (ownerStep D j.val lf.k0)).val := by
        rw [← hEq, lf.hf4_val]; simp
      rw [boundaryEdgeFace_val, hapex_eq j] at hpIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpIn
      rcases hpIn with h | h | h
      · exact hnb _ h
      · exact hnb _ h
      · exact lf.p_ne_x h
    refine ⟨lf.x, lf.p, lf.k0, 3, lf.f1, lf.f4, hx, by decide, by omega, hapex_eq, hpa_adj, hpq_adj,
      hf1_ne_f4, by rw [lf.hf1_val]; simp, by rw [lf.hf4_val]; simp, hf1_ne_bnd, hf4_ne_bnd, ?_, ?_⟩
    · have ha := harea_of_dir lf.f1 lf.p (D.boundary.owner lf.k0) lf.x hpa lf.p_ne_x hxa.symm
        lf.hf1_val lf.hf1_dir
      rw [ha, horient_cyc, horient_cyc]
    · have ha := harea_of_dir lf.f4 (D.boundary.owner (ownerStep D 3 lf.k0)) lf.p lf.x
        hpq.symm hxq.symm lf.p_ne_x (by rw [lf.hf4_val]; ext z; simp; tauto) lf.hf4_dir
      rw [ha, horient_cyc, horient_cyc]

/-- **Unconditional `HasContiguousAttachedLeaf D` Constructor whenever `singleEarCount D = 0`**. -/
theorem hasContiguousAttachedLeaf_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (ha1 : 1 ≤ attachedLeafCount D) (he1 : singleEarCount D = 0) :
    HasContiguousAttachedLeaf D := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (attachedLeafSites D).card from ha1)
  rcases attachedLeaf_contiguous_or_singleEar D hT hx with hLeaf | hEar
  · exact hLeaf
  · omega

/-- **Unconditional Exclusion of `quadCapCount D ≥ 1 ∧ attachedLeafCount D ≥ 1`**:
no side hypotheses! Automatically deduces `D.m = 30`, `D.B = 18`, `singleEarCount D = 0`,
and `HasContiguousAttachedLeaf D` via `quadCap_implies_b18_e1_zero` and
`hasContiguousAttachedLeaf_of_cover`, closing `b18_e2_1_a_1_excluded_on_cover`. -/
theorem b18_e2_1_a_1_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (he2 : 1 ≤ quadCapCount D) (ha : 1 ≤ attachedLeafCount D) :
    False := by
  obtain ⟨hm30, hB18, he1, _⟩ := quadCap_implies_b18_e1_zero D hT he2
  exact b18_e2_1_a_1_excluded_on_cover D hT hm30 hB18 he2
    (hasContiguousAttachedLeaf_of_cover D hT ha he1)

/-- **100% Premise-Free Closure of Summary Cell `.b18E21A1D13` Directly on `D`**:
no side hypotheses beyond `ResidualTarget D`. -/
theorem b18E21A1D13_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .b18E21A1D13)) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  exact b18_e2_1_a_1_closed D hT (by omega) (by omega)

/-- **100% Premise-Free Closure of Summary Cell `.topoWrittenConsolidation` Directly on `D`**. -/
theorem topoWrittenConsolidation_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoWrittenConsolidation)) : False :=
  topoWrittenConsolidation_excluded_on_cover D hT hApp


/-! ## Section 3: Unconditional `OB2` (`d = 1` Excluded at `B ∈ {15, 16}`)

Proves unconditionally on any `D: RadialStrictVoronoiCover 30 radius` with
`ResidualTarget D`, `D.m = 30`, `deepCount D = 1`, and `D.B = 15 ∨ D.B = 16` that
no such cover exists (covering both clean and nonclean `d = 1` configurations,
and closing summary cell `.d1CleanB1516` with zero side hypotheses). -/

section OB2Certificate

@[inline] def ob2Le (a b : Int) : Bool := @decide (a ≤ b) (Int.decLe a b)
@[inline] def ob2Lt (a b : Int) : Bool := @decide (a < b) (Int.decLt a b)
@[inline] def ob2Min (a b : Int) : Int := if ob2Le a b then a else b
@[inline] def ob2Max (a b : Int) : Int := if ob2Le a b then b else a

private theorem ob2Le_sound {a b : Int} (h : ob2Le a b = true) : a ≤ b :=
  of_decide_eq_true h

private theorem ob2Lt_sound {a b : Int} (h : ob2Lt a b = true) : a < b :=
  of_decide_eq_true h

private theorem ob2Min_eq (a b : Int) : ob2Min a b = min a b := by
  unfold ob2Min ob2Le
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_of_not_ge h]

private theorem ob2Max_eq (a b : Int) : ob2Max a b = max a b := by
  unfold ob2Max ob2Le
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, le_of_not_ge h]

@[inline] def ob2DivPos (a b : FixedIv) : FixedIv :=
  let n0 := a.lo * S
  let n1 := a.hi * S
  ⟨ob2Min (fdivPos n0 b.lo) (fdivPos n0 b.hi), ob2Max (cdivPos n1 b.lo) (cdivPos n1 b.hi)⟩

@[inline] def ob2Cos8Hi (x : Int) : Int :=
  let x2Lo := (x * x) / S
  let x2Hi := x2Lo + 1
  let x4Lo := (x2Lo * x2Lo) / S
  let x4Hi := (x2Hi * x2Hi + S - 1) / S
  let x6Lo := (x4Lo * x2Lo) / S
  let x8Hi := (x4Hi * x4Hi + S - 1) / S
  S - x2Lo / 2 + (x4Hi + 23) / 24 - x6Lo / 720 + (x8Hi + 40319) / 40320

@[inline] def ob2CertAcosHi (y hi : Int) : Bool :=
  ob2Le 0 hi && ob2Le hi piLo && ob2Le (ob2Cos8Hi hi) y

def ob2Shift : Int := 1099511627776
def ob2K : Int := 16777216
def ob2K2 : Int := 281474976710656
def ob2K4 : Int := 79228162514264337593543950336

@[inline] def ob2Pt (k : Int) : FixedIv := let v := k * ob2Shift; ⟨v, v⟩
@[inline] def ob2Seg (lo hi : Int) : FixedIv := ⟨lo * ob2Shift, hi * ob2Shift⟩

def ob2Q30 : FixedIv := ⟨84602789066656308369, 84602789066656308370⟩
def ob2Q30Sq : FixedIv := ⟨388016003759614950606, 388016003759614950616⟩
def ob2E30 : FixedIv := ⟨7630931301891449710, 7630931301891449711⟩
def ob2B : FixedIv := ⟨-46670262506485165589, -46670262506485165588⟩
def ob2NegB : FixedIv := ⟨46670262506485165588, 46670262506485165589⟩
def ob2C : FixedIv := ⟨30068192840146569134, 30068192840146569135⟩
def ob2P : FixedIv := ⟨95923069183289668403, 95923069183289668404⟩
def ob2CsLo : Int := 21656477542535013597
def ob2CmLo : Int := 24607956594328541855
def ob2Half : FixedIv := ⟨9223372036854775808, 9223372036854775808⟩
def ob2One : FixedIv := ⟨18446744073709551616, 18446744073709551616⟩
def ob2Two : FixedIv := ⟨36893488147419103232, 36893488147419103232⟩
def ob2Three : FixedIv := ⟨55340232221128654848, 55340232221128654848⟩
def ob2Four : FixedIv := ⟨73786976294838206464, 73786976294838206464⟩
def ob2Eight : FixedIv := ⟨147573952589676412928, 147573952589676412928⟩
def ob2EndHi : Int := 81417907596729656175
def ob2StartK : Int := 60168572

def ob2ConstsOk : Bool :=
  (ob2Q30 == q30Iv) &&
  (ob2Q30Sq == FixedIv.sq q30Iv) &&
  (ob2E30 == FixedIv.sub (FixedIv.ofInt 5) q30Iv) &&
  (ob2B == FixedIv.ofFrac (-253) 100) &&
  (ob2NegB == FixedIv.neg (FixedIv.ofFrac (-253) 100)) &&
  (ob2C == FixedIv.ofFrac 163 100) &&
  (ob2P == FixedIv.ofFrac 26 5) &&
  (ob2CsLo == (FixedIv.ofFrac 587 500).lo) &&
  (ob2CmLo == (FixedIv.ofFrac 667 500).lo) &&
  (ob2Half == FixedIv.ofFrac 1 2) &&
  (ob2One == FixedIv.ofInt 1) &&
  (ob2Two == FixedIv.ofInt 2) &&
  (ob2Three == FixedIv.ofInt 3) &&
  (ob2Four == FixedIv.ofInt 4) &&
  (ob2Eight == FixedIv.ofInt 8) &&
  (ob2EndHi == (FixedIv.sub (FixedIv.ofInt 9) q30Iv).hi) &&
  ob2Le (ob2StartK * ob2Shift) m30Iv.lo &&
  ob2Le (358 * S / 100) (ob2StartK * ob2Shift) &&
  ob2Le ob2EndHi (442 * S / 100) &&
  (ob2K * ob2Shift == S) &&
  (ob2K2 == ob2K * ob2K) &&
  (ob2K4 == ob2K2 * ob2K2)

theorem ob2_consts_ok : ob2ConstsOk = true := by decide +kernel

/-- Exact integer numerator of `800 * s^4 * K^8 * D0(oK/K, sK/K)`. -/
def ob2D0Int (oK sK : Int) : Int :=
  let s2 := sK * sK
  let U := s2 - 8 * ob2K2
  let V := s2 + 8 * ob2K2
  let W := oK - sK
  let T := 4 * ob2K2 * s2 - U * U
  let t1 := -400 * ob2K4 * s2 * V
  let t2 := -(U * V * (-506 * ob2K2 * sK * W + 163 * U * W * W))
  let t3 := T * (506 * ob2K2 * s2 + 163 * (V * W * W - 2 * sK * U * W))
  t1 + t2 + t3

@[inline] def ob2AMono (s : FixedIv) : FixedIv :=
  ⟨(ob2DivPos (FixedIv.sub (FixedIv.sq ⟨s.lo, s.lo⟩) ob2Eight) (FixedIv.mul ob2Two ⟨s.lo, s.lo⟩)).lo,
   (ob2DivPos (FixedIv.sub (FixedIv.sq ⟨s.hi, s.hi⟩) ob2Eight) (FixedIv.mul ob2Two ⟨s.hi, s.hi⟩)).hi⟩

@[inline] def ob2Ap (s : FixedIv) : FixedIv :=
  FixedIv.add ob2Half (ob2DivPos ob2Four (FixedIv.sq s))

@[inline] def ob2App (s : FixedIv) : FixedIv :=
  FixedIv.neg (ob2DivPos ob2Eight (FixedIv.mul s (FixedIv.sq s)))

def ob2DDp0Ok (o s : FixedIv) : Bool :=
  let a := ob2AMono s
  let ap := ob2Ap s
  let app := ob2App s
  let w : FixedIv := ⟨ob2Max (-ob2E30.hi) (FixedIv.sub o s).lo, ob2Min ob2E30.hi (FixedIv.sub o s).hi⟩
  let w2 := FixedIv.sq w
  let P := FixedIv.add (FixedIv.mul ob2B w) (FixedIv.mul ob2C (FixedIv.mul a w2))
  let Pp := FixedIv.add ob2NegB (FixedIv.mul ob2C (FixedIv.sub (FixedIv.mul ap w2) (FixedIv.mul ob2Two (FixedIv.mul a w))))
  let Ppp := FixedIv.mul ob2C (FixedIv.add (FixedIv.sub (FixedIv.mul app w2) (FixedIv.mul ob2Four (FixedIv.mul ap w))) (FixedIv.mul ob2Two a))
  let oma2 := ⟨ob2Max 0 (FixedIv.sub ob2One (FixedIv.sq a)).lo, (FixedIv.sub ob2One (FixedIv.sq a)).hi⟩
  let Dp := FixedIv.add
    (FixedIv.sub (FixedIv.sub (FixedIv.neg app) (FixedIv.mul (FixedIv.add (FixedIv.sq ap) (FixedIv.mul a app)) P))
      (FixedIv.mul ob2Three (FixedIv.mul (FixedIv.mul a ap) Pp)))
    (FixedIv.mul oma2 Ppp)
  ob2Lt Dp.hi 0

def ob2Check2D0 : Nat → Int → Int → Int → Int → Bool
  | 0, _, _, _, _ => false
  | d + 1, oLo, oHi, sLo, sHi =>
    if ob2Lt sHi (oLo - ob2E30.hi) || ob2Lt (oHi + ob2E30.hi) sLo || ob2Lt (4 * S) sLo then true
    else
      let sHiC := ob2Min sHi (4 * S)
      if ob2Lt sHiC sLo then true
      else if ob2DDp0Ok ⟨oLo, oHi⟩ ⟨sLo, sHiC⟩ then true
      else if ob2Le (sHiC - sLo) (oHi - oLo) then
        let m := (oLo + oHi) / 2
        ob2Check2D0 d oLo m sLo sHiC && ob2Check2D0 d m oHi sLo sHiC
      else
        let m := (sLo + sHiC) / 2
        ob2Check2D0 d oLo oHi sLo m && ob2Check2D0 d oLo oHi m sHiC

structure Ob2Row where
  oHi : Int
  betaHi : Int
  sL : Int
  sR : Int
  acHi : Int
  vLo : Int
  vHi : Int

def ob2CheckRows (oCur : Int) : List Ob2Row → Bool
  | [] => ob2Le ob2EndHi (oCur * ob2Shift)
  | r :: rs =>
    if ob2Le r.oHi oCur || ob2Lt (445 * S / 100) (r.oHi * ob2Shift)
      || ob2Lt r.sR r.sL || ob2Lt (r.sL * ob2Shift) (3 * S)
      || ob2Lt (4 * S) (r.sR * ob2Shift) || ob2Lt r.vLo 0 || ob2Lt r.vHi r.vLo then false
    else
      let oHiIv := ob2Pt r.oHi
      let cosB := ob2DivPos (FixedIv.sub (FixedIv.add ob2Q30Sq (FixedIv.sq oHiIv)) ob2One)
        (FixedIv.mul ob2Two (FixedIv.mul ob2Q30 oHiIv))
      if !ob2CertAcosHi cosB.lo (r.betaHi * ob2Shift) then false
      else
        let oIv := ob2Pt oCur
        let sl0Lo := (FixedIv.sub oIv ob2E30).lo
        let sl0Hi := (FixedIv.sub oIv ob2E30).hi
        let sh0Lo := ob2Min (4 * S) (FixedIv.add oIv ob2E30).lo
        let sh0Hi := ob2Min (4 * S) (FixedIv.add oIv ob2E30).hi
        if ob2Lt sh0Lo (r.sL * ob2Shift) || ob2Lt (r.sR * ob2Shift) sl0Hi then false
        else
        let leftOk := ob2Le (r.sL * ob2Shift) sl0Lo || ob2Lt 0 (ob2D0Int oCur r.sL)
        let rightOk := ob2Le sh0Hi (r.sR * ob2Shift) || ob2Le (ob2D0Int oCur r.sR) 0
        if !leftOk || !rightOk then false
        else
          let sIv := ob2Seg r.sL r.sR
          let aIv := ob2AMono sIv
          if !ob2CertAcosHi aIv.lo (r.acHi * ob2Shift) then false
          else
            let oma2 := FixedIv.sub ob2One (FixedIv.sq aIv)
            let vLoS := r.vLo * ob2Shift
            let vHiS := r.vHi * ob2Shift
            if !(ob2Le (vLoS * vLoS) (oma2.lo * S) && ob2Le (oma2.hi * S) (vHiS * vHiS)) then false
            else
              let w := FixedIv.sub oIv sIv
              let w2 := FixedIv.sq w
              let pIv := FixedIv.add (FixedIv.mul ob2B w) (FixedIv.mul ob2C (FixedIv.mul aIv w2))
              let fHi := (FixedIv.add (ob2Pt r.acHi) (FixedIv.mul (ob2Seg r.vLo r.vHi) pIv)).hi
              let bu := (FixedIv.mul ob2P (ob2Pt r.betaHi)).hi
              let fCap := ob2Min (2 * (ob2CsLo - bu)) (ob2CmLo - bu)
              ob2Le fHi fCap && ob2CheckRows r.oHi rs

def ob2Table : List Ob2Row := [
  ⟨61203487, 1418709, 62798896, 62798897, 10714194, 10000637, 10000641⟩,
  ⟨61799918, 1756538, 62984967, 62984968, 10466796, 9800915, 9800919⟩,
  ⟨62198814, 1941220, 63096731, 63096732, 10315992, 9678124, 9678128⟩,
  ⟨62487872, 2060643, 63173294, 63173295, 10211681, 9592732, 9592737⟩,
  ⟨62708507, 2145131, 63229670, 63229671, 10134334, 9529174, 9529178⟩,
  ⟨62883266, 2208459, 63273203, 63273204, 10074286, 9479691, 9479695⟩,
  ⟨63025615, 2257906, 63307989, 63307990, 10026098, 9439894, 9439898⟩,
  ⟨63144146, 2297717, 63336521, 63336522, 9986436, 9407080, 9407084⟩,
  ⟨63244625, 2330547, 63360414, 63360415, 9953126, 9379479, 9379484⟩,
  ⟨63331076, 2358149, 63380763, 63380764, 9924686, 9355886, 9355890⟩,
  ⟨63406400, 2381732, 63398341, 63398342, 9900066, 9335439, 9335444⟩,
  ⟨63472742, 2402153, 63413709, 63413710, 9878501, 9317514, 9317518⟩,
  ⟨63531726, 2420042, 63427284, 63427285, 9859421, 9301641, 9301645⟩,
  ⟨63584606, 2435871, 63439385, 63439386, 9842388, 9287460, 9287464⟩,
  ⟨63632365, 2450000, 63450259, 63450260, 9827061, 9274692, 9274696⟩,
  ⟨63675785, 2462712, 63460100, 63460101, 9813174, 9263117, 9263121⟩,
  ⟨63715498, 2474228, 63469064, 63469065, 9800511, 9252556, 9252560⟩,
  ⟨63752019, 2484726, 63477276, 63477277, 9788898, 9242867, 9242871⟩,
  ⟨63785771, 2494352, 63484840, 63484841, 9778192, 9233930, 9233934⟩,
  ⟨63817109, 2503224, 63491840, 63491841, 9768276, 9225649, 9225654⟩,
  ⟨63846329, 2511440, 63498348, 63498349, 9759049, 9217942, 9217946⟩,
  ⟨63873681, 2519082, 63504424, 63504425, 9750429, 9210738, 9210742⟩,
  ⟨63899379, 2526220, 63510118, 63510119, 9742345, 9203980, 9203984⟩,
  ⟨63923607, 2532912, 63515473, 63515474, 9734737, 9197618, 9197622⟩,
  ⟨63946523, 2539209, 63520527, 63520528, 9727553, 9191609, 9191613⟩,
  ⟨63968265, 2545154, 63525311, 63525312, 9720748, 9185915, 9185920⟩,
  ⟨63988952, 2550784, 63529855, 63529856, 9714281, 9180503, 9180508⟩,
  ⟨64008690, 2556132, 63534181, 63534182, 9708122, 9175347, 9175351⟩,
  ⟨64027571, 2561227, 63538313, 63538314, 9702235, 9170418, 9170422⟩,
  ⟨64045679, 2566092, 63542268, 63542269, 9696598, 9165697, 9165702⟩,
  ⟨64063086, 2570752, 63546064, 63546065, 9691185, 9161163, 9161167⟩,
  ⟨64079858, 2575225, 63549716, 63549717, 9685975, 9156798, 9156802⟩,
  ⟨64096054, 2579528, 63553236, 63553237, 9680951, 9152588, 9152592⟩,
  ⟨64111727, 2583679, 63556638, 63556639, 9676094, 9148517, 9148521⟩,
  ⟨64126925, 2587690, 63559932, 63559933, 9671389, 9144572, 9144577⟩,
  ⟨64141692, 2591575, 63563129, 63563130, 9666821, 9140742, 9140746⟩,
  ⟨64156068, 2595345, 63566236, 63566237, 9662379, 9137018, 9137022⟩,
  ⟨64170090, 2599011, 63569263, 63569264, 9658051, 9133387, 9133391⟩,
  ⟨64183791, 2602582, 63572217, 63572218, 9653825, 9129842, 9129846⟩,
  ⟨64197203, 2606068, 63575105, 63575106, 9649692, 9126374, 9126379⟩,
  ⟨64210355, 2609477, 63577933, 63577934, 9645644, 9122977, 9122981⟩,
  ⟨64223274, 2612816, 63580708, 63580709, 9641670, 9119642, 9119646⟩,
  ⟨64235985, 2616092, 63583436, 63583437, 9637763, 9116362, 9116366⟩,
  ⟨64248513, 2619312, 63586120, 63586121, 9633917, 9113133, 9113137⟩,
  ⟨64260880, 2622483, 63588768, 63588769, 9630121, 9109946, 9109950⟩,
  ⟨64273108, 2625609, 63591382, 63591383, 9626373, 9106798, 9106803⟩,
  ⟨64285218, 2628698, 63593968, 63593969, 9622664, 9103683, 9103687⟩,
  ⟨64297230, 2631753, 63596531, 63596532, 9618987, 9100594, 9100598⟩,
  ⟨64309163, 2634781, 63599074, 63599075, 9615337, 9097528, 9097532⟩,
  ⟨64321036, 2637786, 63601602, 63601603, 9611708, 9094478, 9094482⟩,
  ⟨64332867, 2640773, 63604118, 63604119, 9608095, 9091442, 9091446⟩,
  ⟨64344674, 2643746, 63606626, 63606627, 9604492, 9088414, 9088418⟩,
  ⟨64356476, 2646711, 63609130, 63609131, 9600894, 9085389, 9085393⟩,
  ⟨64368290, 2649671, 63611634, 63611635, 9597295, 9082363, 9082367⟩,
  ⟨64380135, 2652632, 63614142, 63614143, 9593689, 9079331, 9079335⟩,
  ⟨64392029, 2655597, 63616658, 63616659, 9590070, 9076288, 9076292⟩,
  ⟨64403990, 2658572, 63619185, 63619186, 9586434, 9073230, 9073234⟩,
  ⟨64416037, 2661561, 63621727, 63621728, 9582776, 9070152, 9070157⟩,
  ⟨64428189, 2664568, 63624289, 63624290, 9579088, 9067049, 9067054⟩,
  ⟨64440467, 2667598, 63626875, 63626876, 9575364, 9063916, 9063920⟩,
  ⟨64452891, 2670657, 63629488, 63629489, 9571600, 9060748, 9060752⟩,
  ⟨64465483, 2673748, 63632134, 63632135, 9567787, 9057539, 9057543⟩,
  ⟨64478266, 2676879, 63634817, 63634818, 9563920, 9054283, 9054288⟩,
  ⟨64491265, 2680054, 63637542, 63637543, 9559990, 9050975, 9050979⟩,
  ⟨64504505, 2683278, 63640314, 63640315, 9555992, 9047608, 9047613⟩,
  ⟨64518013, 2686559, 63643139, 63643140, 9551916, 9044175, 9044180⟩,
  ⟨64531818, 2689903, 63646023, 63646024, 9547753, 9040669, 9040673⟩,
  ⟨64545952, 2693316, 63648972, 63648973, 9543495, 9037082, 9037086⟩,
  ⟨64560449, 2696807, 63651992, 63651993, 9539132, 9033406, 9033410⟩,
  ⟨64575345, 2700382, 63655092, 63655093, 9534653, 9029631, 9029635⟩,
  ⟨64590681, 2704052, 63658278, 63658279, 9530047, 9025749, 9025753⟩,
  ⟨64606500, 2707825, 63661561, 63661562, 9525300, 9021746, 9021751⟩,
  ⟨64622851, 2711713, 63664949, 63664950, 9520398, 9017613, 9017618⟩,
  ⟨64639786, 2715725, 63668453, 63668454, 9515326, 9013336, 9013341⟩,
  ⟨64657365, 2719875, 63672085, 63672086, 9510067, 9008900, 9008904⟩,
  ⟨64675652, 2724176, 63675857, 63675858, 9504603, 9004290, 9004294⟩,
  ⟨64694721, 2728645, 63679783, 63679784, 9498913, 8999488, 8999492⟩,
  ⟨64714652, 2733296, 63683880, 63683881, 9492972, 8994474, 8994478⟩,
  ⟨64735538, 2738150, 63688166, 63688167, 9486753, 8989224, 8989228⟩,
  ⟨64757482, 2743228, 63692660, 63692661, 9480230, 8983715, 8983719⟩,
  ⟨64780602, 2748553, 63697385, 63697386, 9473367, 8977918, 8977922⟩,
  ⟨64805032, 2754153, 63702368, 63702369, 9466124, 8971799, 8971803⟩,
  ⟨64830926, 2760058, 63707638, 63707639, 9458460, 8965322, 8965326⟩,
  ⟨64858462, 2766304, 63713228, 63713229, 9450325, 8958444, 8958449⟩,
  ⟨64887846, 2772931, 63719179, 63719180, 9441658, 8951115, 8951120⟩,
  ⟨64919319, 2779985, 63725536, 63725537, 9432393, 8943278, 8943282⟩,
  ⟨64953163, 2787521, 63732352, 63732353, 9422450, 8934864, 8934868⟩,
  ⟨64989712, 2795602, 63739690, 63739691, 9411736, 8925794, 8925798⟩,
  ⟨65029365, 2804302, 63747625, 63747626, 9400140, 8915973, 8915977⟩,
  ⟨65072601, 2813711, 63756245, 63756246, 9387529, 8905287, 8905291⟩,
  ⟨65120000, 2823932, 63765657, 63765658, 9373743, 8893601, 8893605⟩,
  ⟨65172275, 2835093, 63775993, 63775994, 9358585, 8880744, 8880748⟩,
  ⟨65230308, 2847349, 63787412, 63787413, 9341815, 8866512, 8866516⟩,
  ⟨65295207, 2860889, 63800112, 63800113, 9323134, 8850647, 8850652⟩,
  ⟨65368379, 2875948, 63814346, 63814347, 9302161, 8832823, 8832827⟩,
  ⟨65451646, 2892824, 63830432, 63830433, 9278411, 8812622, 8812627⟩,
  ⟨65547404, 2911894, 63848785, 63848786, 9251253, 8789501, 8789505⟩,
  ⟨65658874, 2933649, 63869956, 63869957, 9219843, 8762731, 8762735⟩,
  ⟨65790492, 2958736, 63894685, 63894686, 9183041, 8731327, 8731331⟩,
  ⟨65948547, 2988029, 63924001, 63924002, 9139254, 8693907, 8693911⟩,
  ⟨66142280, 3022737, 63959369, 63959370, 9086194, 8648484, 8648488⟩,
  ⟨66385875, 3064581, 64002962, 64002963, 9020438, 8592071, 8592075⟩,
  ⟨66702377, 3116105, 64058144, 64058145, 8936621, 8519973, 8519977⟩,
  ⟨67132204, 3181240, 64130440, 64130441, 8825801, 8424321, 8424325⟩,
  ⟨67754573, 3266432, 64229661, 64229662, 8671769, 8290762, 8290766⟩,
  ⟨68251070, 3327274, 64375326, 64375327, 8441328, 8089649, 8089654⟩,
  ⟨68641824, 3371033, 64493095, 64493096, 8251007, 7922397, 7922401⟩,
  ⟨68956160, 3403739, 64586671, 64586672, 8097039, 7786345, 7786350⟩,
  ⟨69213731, 3428948, 64662469, 64662470, 7970436, 7673981, 7673986⟩,
  ⟨69428169, 3448877, 64724899, 64724900, 7864828, 7579917, 7579922⟩,
  ⟨69609195, 3464971, 64777078, 64777079, 7775599, 7500208, 7500212⟩,
  ⟨69763905, 3478207, 64821261, 64821262, 7699334, 7431911, 7431915⟩,
  ⟨69897586, 3489266, 64859113, 64859114, 7633465, 7372799, 7372804⟩,
  ⟨70014244, 3498635, 64891883, 64891884, 7576030, 7321165, 7321170⟩,
  ⟨70116965, 3506669, 64920525, 64920526, 7525514, 7275679, 7275683⟩,
  ⟨70208157, 3513635, 64945779, 64945780, 7480722, 7235292, 7235297⟩,
  ⟨70289725, 3519734, 64968224, 64968225, 7440712, 7199173, 7199178⟩,
  ⟨70363192, 3525122, 64988318, 64988319, 7404729, 7166655, 7166660⟩,
  ⟨70429789, 3529920, 65006431, 65006432, 7372161, 7137194, 7137199⟩,
  ⟨70490521, 3534225, 65022862, 65022863, 7342505, 7110344, 7110349⟩,
  ⟨70546215, 3538113, 65037854, 65037855, 7315353, 7085742, 7085747⟩,
  ⟨70597558, 3541649, 65051610, 65051611, 7290360, 7063080, 7063084⟩,
  ⟨70645124, 3544882, 65064297, 65064298, 7267241, 7042103, 7042107⟩,
  ⟨70689398, 3547854, 65076056, 65076057, 7245754, 7022595, 7022599⟩,
  ⟨70730791, 3550602, 65087005, 65087006, 7225696, 7004373, 7004378⟩,
  ⟨70769655, 3553154, 65097245, 65097246, 7206892, 6987282, 6987287⟩,
  ⟨70806293, 3555536, 65106862, 65106863, 7189192, 6971186, 6971191⟩,
  ⟨70840966, 3557768, 65115930, 65115931, 7172466, 6955969, 6955974⟩,
  ⟨70873902, 3559869, 65124514, 65124515, 7156601, 6941528, 6941533⟩,
  ⟨70905301, 3561853, 65132670, 65132671, 7141497, 6927775, 6927780⟩,
  ⟨70935340, 3563736, 65140447, 65140448, 7127069, 6914632, 6914637⟩,
  ⟨70964175, 3565529, 65147889, 65147890, 7113237, 6902027, 6902032⟩,
  ⟨70991945, 3567242, 65155034, 65155035, 7099935, 6889901, 6889905⟩,
  ⟨71018776, 3568884, 65161915, 65161916, 7087103, 6878198, 6878203⟩,
  ⟨71044781, 3570463, 65168565, 65168566, 7074681, 6866867, 6866872⟩,
  ⟨71070064, 3571988, 65175012, 65175013, 7062621, 6855861, 6855866⟩,
  ⟨71094720, 3573464, 65181280, 65181281, 7050877, 6845141, 6845146⟩,
  ⟨71118837, 3574898, 65187393, 65187394, 7039407, 6834667, 6834672⟩,
  ⟨71142497, 3576295, 65193374, 65193375, 7028168, 6824402, 6824406⟩,
  ⟨71165777, 3577660, 65199241, 65199242, 7017127, 6814314, 6814319⟩,
  ⟨71188752, 3578999, 65205015, 65205016, 7006247, 6804370, 6804375⟩,
  ⟨71211492, 3580315, 65210715, 65210716, 6995490, 6794537, 6794542⟩,
  ⟨71234066, 3581612, 65216356, 65216357, 6984831, 6784789, 6784794⟩,
  ⟨71256542, 3582895, 65221956, 65221957, 6974234, 6775096, 6775101⟩,
  ⟨71278987, 3584168, 65227533, 65227534, 6963666, 6765427, 6765432⟩,
  ⟨71301469, 3585435, 65233103, 65233104, 6953097, 6755754, 6755759⟩,
  ⟨71324057, 3586699, 65238682, 65238683, 6942497, 6746050, 6746055⟩,
  ⟨71346822, 3587964, 65244287, 65244288, 6931832, 6736284, 6736289⟩,
  ⟨71369839, 3589234, 65249937, 65249938, 6921067, 6726423, 6726428⟩,
  ⟨71393187, 3590513, 65255650, 65255651, 6910166, 6716436, 6716440⟩,
  ⟨71416950, 3591806, 65261446, 65261447, 6899091, 6706285, 6706290⟩,
  ⟨71441218, 3593117, 65267345, 65267346, 6887803, 6695936, 6695941⟩,
  ⟨71466092, 3594450, 65273369, 65273370, 6876258, 6685349, 6685354⟩,
  ⟨71491681, 3595811, 65279545, 65279546, 6864403, 6674475, 6674480⟩,
  ⟨71518109, 3597205, 65285898, 65285899, 6852190, 6663268, 6663272⟩,
  ⟨71545514, 3598638, 65292459, 65292460, 6839556, 6651671, 6651675⟩,
  ⟨71574055, 3600117, 65299264, 65299265, 6826429, 6639618, 6639623⟩,
  ⟨71603914, 3601651, 65306351, 65306352, 6812734, 6627039, 6627044⟩,
  ⟨71635304, 3603247, 65313765, 65313766, 6798381, 6613850, 6613855⟩,
  ⟨71668475, 3604916, 65321559, 65321560, 6783262, 6599953, 6599958⟩,
  ⟨71703725, 3606671, 65329796, 65329797, 6767251, 6585230, 6585235⟩,
  ⟨71741412, 3608524, 65338550, 65338551, 6750196, 6569541, 6569545⟩,
  ⟨71781974, 3610492, 65347908, 65347909, 6731922, 6552722, 6552726⟩,
  ⟨71825953, 3612597, 65357980, 65357981, 6712203, 6534564, 6534569⟩,
  ⟨71874028, 3614861, 65368900, 65368901, 6690763, 6514813, 6514817⟩,
  ⟨71927070, 3617317, 65380837, 65380838, 6667256, 6493143, 6493148⟩,
  ⟨71986213, 3620002, 65394006, 65394007, 6641234, 6469142, 6469146⟩,
  ⟨72052973, 3622965, 65408687, 65408688, 6612114, 6442264, 6442269⟩,
  ⟨72129431, 3626272, 65425257, 65425258, 6579107, 6411775, 6411779⟩,
  ⟨72218545, 3630011, 65444229, 65444230, 6541128, 6376662, 6376667⟩,
  ⟨72324699, 3634302, 65466335, 65466336, 6496619, 6335471, 6335476⟩,
  ⟨72454764, 3639320, 65492654, 65492655, 6443261, 6286031, 6286036⟩,
  ⟨72620345, 3645333, 65524879, 65524880, 6377371, 6224894, 6224898⟩,
  ⟨72851682, 3653035, 65680053, 65680054, 6050877, 5920544, 5920549⟩,
  ⟨73254483, 3664539, 65911390, 65911391, 5531187, 5431527, 5431532⟩,
  ⟨74049156, 3680333, 66314191, 66314192, 4494329, 4440764, 4440769⟩
]

theorem ob2_table_ok : ob2CheckRows ob2StartK ob2Table = true := by decide +kernel

theorem ob2_2d0_ok :
    ob2Check2D0 11 (ob2StartK * ob2Shift) ob2EndHi (ob2StartK * ob2Shift - ob2E30.hi) (4 * S) = true := by
  decide +kernel

end OB2Certificate

section OB2Proof

open DiskCovering.Geometry.Basic (vsmul vadd)
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (boundary_center_far)
open DiskCovering.Geometry.CentralPatch.CentralBarrier (shell_far)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
  (originalBlock deep_bypass block_deep_neighbors origin_mem mem_originalBlock)
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary (exists_data)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (footprintHalfAngle polarGap lemma_B3_unscaled owner_length_bounds owner_length_pos)

/-! #### Part 3A: Analytic Soundness of the `OB2` Kernel Certificate -/

private theorem ob2_min_div_pos {a b c : ℝ} (hc : 0 < c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc.le)]

private theorem ob2_max_div_pos {a b c : ℝ} (hc : 0 < c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]

private theorem ob2_arcsin_eq_arccos_sqrt {x : ℝ} (hx0 : 0 ≤ x) :
    Real.arcsin x = Real.arccos (Real.sqrt (1 - x ^ 2)) := by
  have h0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
  have hpi : Real.arcsin x ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two x).trans (by linarith [Real.pi_pos])
  rw [← Real.arccos_cos h0 hpi, Real.cos_arcsin]

private theorem ob2_sqNorm_vsub_eq_sqDist (a b : Point) : sqNorm (vsub a b) = sqDist a b := by
  dsimp [sqNorm, vsub, sqDist]

private theorem ob2_sqDist_comm (a b : Point) : sqDist a b = sqDist b a := by
  dsimp [sqDist]; ring

private theorem ob2_dot_le (a b : Point) : dot a b ≤ length a * length b := by
  have h1 : dot a b ^ 2 ≤ sqNorm a * sqNorm b := by
    dsimp [dot, sqNorm]; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
  have h2 : (length a * length b) ^ 2 = sqNorm a * sqNorm b := by
    rw [mul_pow, length_sq, length_sq]
  by_contra! h
  have hnn : 0 ≤ length a * length b := mul_nonneg (length_nonneg a) (length_nonneg b)
  have h3 : (length a * length b) ^ 2 < dot a b ^ 2 := sq_lt_sq' (by linarith) h
  linarith

private theorem ob2_triangle_le (a b : Point) : length (vadd a b) ≤ length a + length b := by
  have hcs := ob2_dot_le a b
  have hdec : sqNorm (vadd a b) = sqNorm a + 2 * dot a b + sqNorm b := by
    dsimp [sqNorm, dot, vadd]; ring
  have hsq : sqNorm (vadd a b) ≤ (length a + length b) ^ 2 := by
    rw [hdec, ← length_sq a, ← length_sq b]; nlinarith
  change Real.sqrt (sqNorm (vadd a b)) ≤ length a + length b
  rw [← Real.sqrt_sq (add_nonneg (length_nonneg a) (length_nonneg b))]
  exact Real.sqrt_le_sqrt hsq

private theorem ob2_length_sub_le (a b : Point) : length a ≤ length b + length (vsub a b) := by
  have heq : a = vadd b (vsub a b) := by ext <;> dsimp [vadd, vsub] <;> ring
  conv_lhs => rw [heq]
  exact ob2_triangle_le b (vsub a b)

private theorem ob2_mul_lo_pos {a b : FixedIv}
    (ha0 : 0 < a.lo) (hb0 : 0 < b.lo) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi)
    (hS : S ≤ a.lo * b.lo) : 0 < (FixedIv.mul a b).lo := by
  have hSpos : (0 : Int) < S := by decide
  have h1 : a.lo * b.lo ≤ a.lo * b.hi := by nlinarith
  have h2 : a.lo * b.lo ≤ a.hi * b.lo := by nlinarith
  have h3 : a.lo * b.lo ≤ a.hi * b.hi := by nlinarith
  have hmin : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) = a.lo * b.lo := by
    rw [min_eq_left h1, min_eq_left (le_min h2 h3)]
  have hmul : (FixedIv.mul a b).lo = fdivPos (a.lo * b.lo) S := by
    unfold FixedIv.mul; dsimp; rw [hmin]
  rw [hmul]; unfold fdivPos
  have hq : S * ((a.lo * b.lo) / S) + (a.lo * b.lo) % S = a.lo * b.lo := Int.mul_ediv_add_emod _ _
  have hm : (a.lo * b.lo) % S < S := Int.emod_lt_of_pos _ hSpos
  nlinarith

private theorem cos_le_poly8_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hstep : ∀ (f g : ℝ → ℝ), Continuous f → (∀ t, HasDerivAt f (g t) t) →
      f 0 = 0 → (∀ t, 0 ≤ t → 0 ≤ g t) → ∀ t, 0 ≤ t → 0 ≤ f t := by
    intro f g hfc hfd hf0 hg t ht
    have hm : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hfc.continuousOn
        (fun y _ => (hfd y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Ici] at hy
          rw [(hfd y).deriv]; exact hg y (le_of_lt hy))
    rw [← hf0]
    exact hm (Set.self_mem_Ici) ht ht
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t :=
    hstep (fun t => t - Real.sin t) (fun t => 1 - Real.cos t) (by fun_prop)
      (fun t => by
        have hd := (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        exact hd)
      (by simp) (fun t _ => by linarith [Real.cos_le_one t])
  have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    hstep (fun t => Real.cos t - (1 - t ^ 2 / 2)) (fun t => t - Real.sin t) (by fun_prop)
      (fun t => by
        have hd := (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
        have hd' : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2))
            (-Real.sin t - (0 - (2 : ℝ) * t ^ (2 - 1) / 2)) t := hd
        convert hd' using 1; ring)
      (by simp) h1
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    hstep (fun t => Real.sin t - (t - t ^ 3 / 6)) (fun t => Real.cos t - (1 - t ^ 2 / 2))
      (by fun_prop)
      (fun t => by
        have hd := (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
        have hd' : HasDerivAt (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6))
            (Real.cos t - (1 - (3 : ℝ) * t ^ (3 - 1) / 6)) t := hd
        convert hd' using 1; ring)
      (by simp) h2
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    hstep (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6)) (by fun_prop)
      (fun t => by
        have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        have hd' : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
            (0 - (2 : ℝ) * t ^ (2 - 1) / 2 + (4 : ℝ) * t ^ (4 - 1) / 24 - -Real.sin t) t := hd
        convert hd' using 1; ring)
      (by simp) h3
  have h5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    hstep (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by fun_prop)
      (fun t => by
        have hd := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
        have hd' : HasDerivAt (fun t : ℝ => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
            (1 - (3 : ℝ) * t ^ (3 - 1) / 6 + (5 : ℝ) * t ^ (5 - 1) / 120 - Real.cos t) t := hd
        convert hd' using 1; ring)
      (by simp) h4
  have h6 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    hstep (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by fun_prop)
      (fun t => by
        have hd := (Real.hasDerivAt_cos t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
        have hd' : HasDerivAt (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
            (-Real.sin t - (0 - (2 : ℝ) * t ^ (2 - 1) / 2 + (4 : ℝ) * t ^ (4 - 1) / 24 -
              (6 : ℝ) * t ^ (6 - 1) / 720)) t := hd
        convert hd' using 1; ring)
      (by simp) h5
  have h7 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    hstep (fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by fun_prop)
      (fun t => by
        have hd := (Real.hasDerivAt_sin t).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
        have hd' : HasDerivAt (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
            (Real.cos t - (1 - (3 : ℝ) * t ^ (3 - 1) / 6 + (5 : ℝ) * t ^ (5 - 1) / 120 -
              (7 : ℝ) * t ^ (7 - 1) / 5040)) t := hd
        convert hd' using 1; ring)
      (by simp) h6
  have h8 : ∀ t, 0 ≤ t →
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    hstep (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by fun_prop)
      (fun t => by
        have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
        have hd' : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
            (0 - (2 : ℝ) * t ^ (2 - 1) / 2 + (4 : ℝ) * t ^ (4 - 1) / 24 -
              (6 : ℝ) * t ^ (6 - 1) / 720 + (8 : ℝ) * t ^ (8 - 1) / 40320 - -Real.sin t) t := hd
        convert hd' using 1; ring)
      (by simp) h7
  linarith [h8 x hx]

private theorem int_ediv_le_div {a d : Int} (hd : 0 < d) :
    ((a / d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : (a / d) * d ≤ a := by
    have hm := Int.emod_nonneg a (ne_of_gt hd)
    have hq := Int.mul_ediv_add_emod a d
    nlinarith
  exact_mod_cast h1

private theorem div_le_int_cdiv {a d : Int} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + d - 1) / d : Int) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h1 : a ≤ ((a + d - 1) / d) * d := by
    have hm := Int.emod_lt_of_pos (a + d - 1) hd
    have hq := Int.mul_ediv_add_emod (a + d - 1) d
    nlinarith
  exact_mod_cast h1

private theorem ob2Cos8Hi_sound {hi : Int} (h0 : 0 ≤ hi) :
    Real.cos ((hi : ℝ) / (S : ℝ)) ≤ (ob2Cos8Hi hi : ℝ) / (S : ℝ) := by
  have hS : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set x : ℝ := (hi : ℝ) / (S : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (by exact_mod_cast h0) hSR.le
  set x2Lo : Int := (hi * hi) / S
  set x2Hi : Int := x2Lo + 1
  set x4Lo : Int := (x2Lo * x2Lo) / S
  set x4Hi : Int := (x2Hi * x2Hi + S - 1) / S
  set x6Lo : Int := (x4Lo * x2Lo) / S
  set x8Hi : Int := (x4Hi * x4Hi + S - 1) / S
  have hx2Lo_nn : 0 ≤ x2Lo := Int.ediv_nonneg (mul_nonneg h0 h0) hS.le
  have hx2Hi_nn : 0 ≤ x2Hi := by omega
  have hx4Lo_nn : 0 ≤ x4Lo := Int.ediv_nonneg (mul_nonneg hx2Lo_nn hx2Lo_nn) hS.le
  have hx4Hi_nn : 0 ≤ x4Hi := Int.ediv_nonneg (by nlinarith) hS.le
  have hx2_lo : (x2Lo : ℝ) / (S : ℝ) ≤ x ^ 2 := by
    have h1 := int_ediv_le_div (a := hi * hi) hS
    have h2 : (x2Lo : ℝ) / (S : ℝ) ≤ ((hi * hi : Int) : ℝ) / (S : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right h1 hSR.le
    calc (x2Lo : ℝ) / (S : ℝ) ≤ ((hi * hi : Int) : ℝ) / (S : ℝ) / (S : ℝ) := h2
      _ = x ^ 2 := by dsimp [x]; push_cast; ring
  have hx2_hi : x ^ 2 ≤ (x2Hi : ℝ) / (S : ℝ) := by
    have h1 : hi * hi ≤ x2Hi * S := by
      have hm := Int.emod_lt_of_pos (hi * hi) hS
      have hq := Int.mul_ediv_add_emod (hi * hi) S
      nlinarith
    have h1R : ((hi * hi : Int) : ℝ) ≤ ((x2Hi * S : Int) : ℝ) := by exact_mod_cast h1
    dsimp [x]
    rw [div_pow, div_le_div_iff₀ (pow_pos hSR 2) hSR]
    push_cast at h1R ⊢
    nlinarith
  have hx4_lo : (x4Lo : ℝ) / (S : ℝ) ≤ x ^ 4 := by
    have h1 := int_ediv_le_div (a := x2Lo * x2Lo) hS
    have h2 : (x4Lo : ℝ) / (S : ℝ) ≤ ((x2Lo : ℝ) / (S : ℝ)) ^ 2 := by
      have := div_le_div_of_nonneg_right h1 hSR.le
      convert this using 1; push_cast; ring
    have hnn : (0 : ℝ) ≤ (x2Lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hx2Lo_nn) hSR.le
    calc (x4Lo : ℝ) / (S : ℝ) ≤ ((x2Lo : ℝ) / (S : ℝ)) ^ 2 := h2
      _ ≤ (x ^ 2) ^ 2 := by nlinarith
      _ = x ^ 4 := by ring
  have hx4_hi : x ^ 4 ≤ (x4Hi : ℝ) / (S : ℝ) := by
    have h1 := div_le_int_cdiv (a := x2Hi * x2Hi) hS
    have h2 : ((x2Hi : ℝ) / (S : ℝ)) ^ 2 ≤ (x4Hi : ℝ) / (S : ℝ) := by
      have := div_le_div_of_nonneg_right h1 hSR.le
      convert this using 1; push_cast; ring
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ ≤ ((x2Hi : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [sq_nonneg x]
      _ ≤ (x4Hi : ℝ) / (S : ℝ) := h2
  have hx6_lo : (x6Lo : ℝ) / (S : ℝ) ≤ x ^ 6 := by
    have h1 := int_ediv_le_div (a := x4Lo * x2Lo) hS
    have h2 : (x6Lo : ℝ) / (S : ℝ) ≤ ((x4Lo : ℝ) / (S : ℝ)) * ((x2Lo : ℝ) / (S : ℝ)) := by
      have := div_le_div_of_nonneg_right h1 hSR.le
      convert this using 1; push_cast; ring
    have h4nn : (0 : ℝ) ≤ (x4Lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hx4Lo_nn) hSR.le
    have h2nn : (0 : ℝ) ≤ (x2Lo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hx2Lo_nn) hSR.le
    calc (x6Lo : ℝ) / (S : ℝ) ≤ ((x4Lo : ℝ) / (S : ℝ)) * ((x2Lo : ℝ) / (S : ℝ)) := h2
      _ ≤ x ^ 4 * x ^ 2 := mul_le_mul hx4_lo hx2_lo h2nn (by positivity)
      _ = x ^ 6 := by ring
  have hx8_hi : x ^ 8 ≤ (x8Hi : ℝ) / (S : ℝ) := by
    have h1 := div_le_int_cdiv (a := x4Hi * x4Hi) hS
    have h2 : ((x4Hi : ℝ) / (S : ℝ)) ^ 2 ≤ (x8Hi : ℝ) / (S : ℝ) := by
      have := div_le_div_of_nonneg_right h1 hSR.le
      convert this using 1; push_cast; ring
    calc x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ ≤ ((x4Hi : ℝ) / (S : ℝ)) ^ 2 := by nlinarith [pow_nonneg hx0 4]
      _ ≤ (x8Hi : ℝ) / (S : ℝ) := h2
  have h2d : ((x2Lo / 2 : Int) : ℝ) / (S : ℝ) ≤ x ^ 2 / 2 := by
    have h1 := int_ediv_le_div (a := x2Lo) (d := 2) (by decide)
    have h2 := div_le_div_of_nonneg_right h1 hSR.le
    calc ((x2Lo / 2 : Int) : ℝ) / (S : ℝ) ≤ (x2Lo : ℝ) / 2 / (S : ℝ) := by simpa using h2
      _ = (x2Lo : ℝ) / (S : ℝ) / 2 := by ring
      _ ≤ x ^ 2 / 2 := by linarith
  have h4d : x ^ 4 / 24 ≤ (((x4Hi + 23) / 24 : Int) : ℝ) / (S : ℝ) := by
    have h1 := div_le_int_cdiv (a := x4Hi) (d := 24) (by decide)
    have h2 := div_le_div_of_nonneg_right h1 hSR.le
    calc x ^ 4 / 24 ≤ (x4Hi : ℝ) / (S : ℝ) / 24 := by linarith
      _ = (x4Hi : ℝ) / 24 / (S : ℝ) := by ring
      _ ≤ (((x4Hi + 24 - 1) / 24 : Int) : ℝ) / (S : ℝ) := by simpa using h2
      _ = (((x4Hi + 23) / 24 : Int) : ℝ) / (S : ℝ) := by ring_nf
  have h6d : ((x6Lo / 720 : Int) : ℝ) / (S : ℝ) ≤ x ^ 6 / 720 := by
    have h1 := int_ediv_le_div (a := x6Lo) (d := 720) (by decide)
    have h2 := div_le_div_of_nonneg_right h1 hSR.le
    calc ((x6Lo / 720 : Int) : ℝ) / (S : ℝ) ≤ (x6Lo : ℝ) / 720 / (S : ℝ) := by simpa using h2
      _ = (x6Lo : ℝ) / (S : ℝ) / 720 := by ring
      _ ≤ x ^ 6 / 720 := by linarith
  have h8d : x ^ 8 / 40320 ≤ (((x8Hi + 40319) / 40320 : Int) : ℝ) / (S : ℝ) := by
    have h1 := div_le_int_cdiv (a := x8Hi) (d := 40320) (by decide)
    have h2 := div_le_div_of_nonneg_right h1 hSR.le
    calc x ^ 8 / 40320 ≤ (x8Hi : ℝ) / (S : ℝ) / 40320 := by linarith
      _ = (x8Hi : ℝ) / 40320 / (S : ℝ) := by ring
      _ ≤ (((x8Hi + 40320 - 1) / 40320 : Int) : ℝ) / (S : ℝ) := by simpa using h2
      _ = (((x8Hi + 40319) / 40320 : Int) : ℝ) / (S : ℝ) := by ring_nf
  have hcos := cos_le_poly8_nonneg hx0
  have heq : (ob2Cos8Hi hi : ℝ) / (S : ℝ) =
      1 - ((x2Lo / 2 : Int) : ℝ) / (S : ℝ)
        + (((x4Hi + 23) / 24 : Int) : ℝ) / (S : ℝ)
        - ((x6Lo / 720 : Int) : ℝ) / (S : ℝ)
        + (((x8Hi + 40319) / 40320 : Int) : ℝ) / (S : ℝ) := by
    unfold ob2Cos8Hi
    push_cast
    field_simp [hSR.ne']
    ring
  rw [heq]
  linarith

private theorem ob2CertAcosHi_sound {y hi : Int} {a : ℝ}
    (hcert : ob2CertAcosHi y hi = true) (hy : (y : ℝ) / (S : ℝ) ≤ a) :
    Real.arccos a ≤ (hi : ℝ) / (S : ℝ) := by
  unfold ob2CertAcosHi at hcert
  simp only [Bool.and_eq_true] at hcert
  have h0 : 0 ≤ hi := ob2Le_sound hcert.1.1
  have hpi : hi ≤ piLo := ob2Le_sound hcert.1.2
  have hcy : ob2Cos8Hi hi ≤ y := ob2Le_sound hcert.2
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hhi0 : 0 ≤ (hi : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast h0) hSR.le
  have hpi_le : (piLo : ℝ) / (S : ℝ) ≤ Real.pi := by
    have ht := FixedIv.twoPi_contains.1
    dsimp [FixedIv.twoPi] at ht
    push_cast at ht
    rw [mul_div_assoc] at ht
    linarith
  have hhipi : (hi : ℝ) / (S : ℝ) ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpi) hSR.le).trans hpi_le
  have hcos : Real.cos ((hi : ℝ) / (S : ℝ)) ≤ a :=
    (ob2Cos8Hi_sound h0).trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcy) hSR.le).trans hy)
  calc Real.arccos a ≤ Real.arccos (Real.cos ((hi : ℝ) / (S : ℝ))) :=
        Real.arccos_le_arccos hcos
    _ = (hi : ℝ) / (S : ℝ) := Real.arccos_cos hhi0 hhipi

private theorem ob2DivPos_contains {a b : FixedIv} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (hb0 : 0 < b.lo) :
    (ob2DivPos a b).Contains (x / y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hb0R : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb0
  have hby : (b.lo : ℝ) / (S : ℝ) ≤ y := hy.1
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hb0R hSR) hby
  have hbhi0 : 0 < b.hi := by
    have : (b.lo : ℝ) / (S : ℝ) ≤ (b.hi : ℝ) / (S : ℝ) := hy.1.trans hy.2
    have hle : (b.lo : ℝ) ≤ (b.hi : ℝ) := (div_le_div_iff_of_pos_right hSR).mp this
    exact_mod_cast lt_of_lt_of_le hb0R hle
  have hbhiR : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi0
  constructor
  · dsimp [ob2DivPos]
    rw [ob2Min_eq]
    have h1 : ((min (fdivPos (a.lo * S) b.lo) (fdivPos (a.lo * S) b.hi) : Int) : ℝ) / (S : ℝ) =
        min ((fdivPos (a.lo * S) b.lo : ℝ) / (S : ℝ)) ((fdivPos (a.lo * S) b.hi : ℝ) / (S : ℝ)) := by
      push_cast; exact ob2_min_div_pos hSR
    rw [h1]
    have hlo_div : (a.lo : ℝ) / (S : ℝ) / y ≤ x / y := div_le_div_of_nonneg_right hx.1 hy_pos.le
    refine le_trans ?_ hlo_div
    by_cases ha0 : 0 ≤ a.lo
    · refine le_trans (min_le_right _ _) ?_
      have hf := fdivPos_le_real (a.lo * S) b.hi hbhi0
      have hf2 := div_le_div_of_nonneg_right hf hSR.le
      have h3 : (a.lo : ℝ) / (b.hi : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) / y := by
        rw [div_div, div_le_div_iff₀ hbhiR (mul_pos hSR hy_pos)]
        have hy2 : y * (S : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hSR).mp hy.2
        have ha0R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
        nlinarith
      calc (fdivPos (a.lo * S) b.hi : ℝ) / (S : ℝ) ≤ ((a.lo * S : Int) : ℝ) / (b.hi : ℝ) / (S : ℝ) := by simpa using hf2
        _ = (a.lo : ℝ) / (b.hi : ℝ) := by push_cast; field_simp [hSR.ne', hbhiR.ne']
        _ ≤ (a.lo : ℝ) / (S : ℝ) / y := h3
    · refine le_trans (min_le_left _ _) ?_
      have hf := fdivPos_le_real (a.lo * S) b.lo hb0
      have hf2 := div_le_div_of_nonneg_right hf hSR.le
      have h3 : (a.lo : ℝ) / (b.lo : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) / y := by
        rw [div_div, div_le_div_iff₀ hb0R (mul_pos hSR hy_pos)]
        have hy1 : (b.lo : ℝ) ≤ y * (S : ℝ) := (div_le_iff₀ hSR).mp hy.1
        have ha0R : (a.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp ha0)
        nlinarith
      calc (fdivPos (a.lo * S) b.lo : ℝ) / (S : ℝ) ≤ ((a.lo * S : Int) : ℝ) / (b.lo : ℝ) / (S : ℝ) := by simpa using hf2
        _ = (a.lo : ℝ) / (b.lo : ℝ) := by push_cast; field_simp [hSR.ne', hb0R.ne']
        _ ≤ (a.lo : ℝ) / (S : ℝ) / y := h3
  · dsimp [ob2DivPos]
    rw [ob2Max_eq]
    have h1 : ((max (cdivPos (a.hi * S) b.lo) (cdivPos (a.hi * S) b.hi) : Int) : ℝ) / (S : ℝ) =
        max ((cdivPos (a.hi * S) b.lo : ℝ) / (S : ℝ)) ((cdivPos (a.hi * S) b.hi : ℝ) / (S : ℝ)) := by
      push_cast; exact ob2_max_div_pos hSR
    rw [h1]
    have hhi_div : x / y ≤ (a.hi : ℝ) / (S : ℝ) / y := div_le_div_of_nonneg_right hx.2 hy_pos.le
    refine le_trans hhi_div ?_
    by_cases ha0 : 0 ≤ a.hi
    · refine le_trans ?_ (le_max_left _ _)
      have hc := real_le_cdivPos (a.hi * S) b.lo hb0
      have hc2 := div_le_div_of_nonneg_right hc hSR.le
      have h3 : (a.hi : ℝ) / (S : ℝ) / y ≤ (a.hi : ℝ) / (b.lo : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos hSR hy_pos) hb0R]
        have hy1 : (b.lo : ℝ) ≤ y * (S : ℝ) := (div_le_iff₀ hSR).mp hy.1
        have ha0R : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast ha0
        nlinarith
      calc (a.hi : ℝ) / (S : ℝ) / y ≤ (a.hi : ℝ) / (b.lo : ℝ) := h3
        _ = ((a.hi * S : Int) : ℝ) / (b.lo : ℝ) / (S : ℝ) := by push_cast; field_simp [hSR.ne', hb0R.ne']
        _ ≤ (cdivPos (a.hi * S) b.lo : ℝ) / (S : ℝ) := by simpa using hc2
    · refine le_trans ?_ (le_max_right _ _)
      have hc := real_le_cdivPos (a.hi * S) b.hi hbhi0
      have hc2 := div_le_div_of_nonneg_right hc hSR.le
      have h3 : (a.hi : ℝ) / (S : ℝ) / y ≤ (a.hi : ℝ) / (b.hi : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos hSR hy_pos) hbhiR]
        have hy2 : y * (S : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hSR).mp hy.2
        have ha0R : (a.hi : ℝ) < 0 := by exact_mod_cast (not_le.mp ha0)
        nlinarith
      calc (a.hi : ℝ) / (S : ℝ) / y ≤ (a.hi : ℝ) / (b.hi : ℝ) := h3
        _ = ((a.hi * S : Int) : ℝ) / (b.hi : ℝ) / (S : ℝ) := by push_cast; field_simp [hSR.ne', hbhiR.ne']
        _ ≤ (cdivPos (a.hi * S) b.hi : ℝ) / (S : ℝ) := by simpa using hc2

/-- Helper unpacking all checked equalities from `ob2_consts_ok`. -/
private theorem ob2_consts_spec :
    ob2Q30 = q30Iv ∧ ob2Q30Sq = FixedIv.sq q30Iv ∧
    ob2E30 = FixedIv.sub (FixedIv.ofInt 5) q30Iv ∧
    ob2B = FixedIv.ofFrac (-253) 100 ∧
    ob2NegB = FixedIv.neg (FixedIv.ofFrac (-253) 100) ∧
    ob2C = FixedIv.ofFrac 163 100 ∧ ob2P = FixedIv.ofFrac 26 5 ∧
    ob2CsLo = (FixedIv.ofFrac 587 500).lo ∧ ob2CmLo = (FixedIv.ofFrac 667 500).lo ∧
    ob2Half = FixedIv.ofFrac 1 2 ∧ ob2One = FixedIv.ofInt 1 ∧
    ob2Two = FixedIv.ofInt 2 ∧ ob2Three = FixedIv.ofInt 3 ∧
    ob2Four = FixedIv.ofInt 4 ∧ ob2Eight = FixedIv.ofInt 8 ∧
    ob2EndHi = (FixedIv.sub (FixedIv.ofInt 9) q30Iv).hi ∧
    ob2StartK * ob2Shift ≤ m30Iv.lo ∧
    358 * S / 100 ≤ ob2StartK * ob2Shift ∧
    ob2EndHi ≤ 442 * S / 100 ∧
    ob2K * ob2Shift = S ∧ ob2K2 = ob2K * ob2K ∧ ob2K4 = ob2K2 * ob2K2 := by
  have h := ob2_consts_ok
  unfold ob2ConstsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.2,
    ob2Le_sound h.1.1.1.1.1.2,
    ob2Le_sound h.1.1.1.1.2,
    ob2Le_sound h.1.1.1.2,
    h.1.1.2, h.1.2, h.2⟩

/-- Real definitions for `OB2` transfer density and footprint angle. -/
noncomputable def ob2E0 : ℝ := 5 - Q0
noncomputable def ob2AReal (s : ℝ) : ℝ := (s ^ 2 - 8) / (2 * s)
noncomputable def ob2ApReal (s : ℝ) : ℝ := 1 / 2 + 4 / s ^ 2
noncomputable def ob2AppReal (s : ℝ) : ℝ := -(8 / s ^ 3)
noncomputable def ob2PReal (o s y : ℝ) : ℝ :=
  let w := (o ^ 2 - y - s ^ 2) / (2 * s)
  (-253 / 100) * w + (163 / 100) * ob2AReal s * (2 * w ^ 2 - y)
noncomputable def ob2P0Real (o s : ℝ) : ℝ :=
  (-253 / 100) * (o - s) + (163 / 100) * (ob2AReal s * (o - s) ^ 2)
noncomputable def ob2Pp0Real (o s : ℝ) : ℝ :=
  (253 / 100) + (163 / 100) * (ob2ApReal s * (o - s) ^ 2 - 2 * (ob2AReal s * (o - s)))
noncomputable def ob2Ppp0Real (o s : ℝ) : ℝ :=
  (163 / 100) * (ob2AppReal s * (o - s) ^ 2 - 4 * (ob2ApReal s * (o - s)) + 2 * ob2AReal s)
noncomputable def ob2D0Real (o s : ℝ) : ℝ :=
  -ob2ApReal s - ob2AReal s * ob2ApReal s * ob2P0Real o s +
    (1 - (ob2AReal s) ^ 2) * ob2Pp0Real o s
noncomputable def ob2Dp0Real (o s : ℝ) : ℝ :=
  -ob2AppReal s - ((ob2ApReal s) ^ 2 + ob2AReal s * ob2AppReal s) * ob2P0Real o s -
    3 * ob2AReal s * ob2ApReal s * ob2Pp0Real o s + (1 - (ob2AReal s) ^ 2) * ob2Ppp0Real o s
noncomputable def ob2FReal (o s y : ℝ) : ℝ :=
  Real.arccos (ob2AReal s) + Real.sqrt (1 - (ob2AReal s) ^ 2) * ob2PReal o s y
noncomputable def ob2F0Real (o s : ℝ) : ℝ :=
  Real.arccos (ob2AReal s) + Real.sqrt (1 - (ob2AReal s) ^ 2) * ob2P0Real o s
noncomputable def ob2BetaReal (Q o : ℝ) : ℝ :=
  Real.arccos ((Q ^ 2 + o ^ 2 - 1) / (2 * Q * o))

private theorem ob2E0_bounds : (413 / 1000 : ℝ) < ob2E0 ∧ ob2E0 < (414 / 1000 : ℝ) := by
  unfold ob2E0 Q0 upperRadius upperRadiusQ
  norm_num

private theorem ob2M0_bounds : (3586 / 1000 : ℝ) < M0 ∧ M0 < (3587 / 1000 : ℝ) := by
  unfold M0 Q0 upperRadius upperRadiusQ
  norm_num

private theorem ob2AMono_contains {sIv : FixedIv} {s : ℝ}
    (hs : sIv.Contains s) (hs0 : 0 < sIv.lo) :
    (ob2AMono sIv).Contains (ob2AReal s) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hsLo0 : (0 : ℝ) < (sIv.lo : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hs0) hSR
  have hs_pos : 0 < s := lt_of_lt_of_le hsLo0 hs.1
  have hsHi_pos : (0 : ℝ) < (sIv.hi : ℝ) / (S : ℝ) := lt_of_lt_of_le hs_pos hs.2
  have hmono : ∀ {u v : ℝ}, 0 < u → u ≤ v → ob2AReal u ≤ ob2AReal v := by
    intro u v hu huv
    have hv : 0 < v := lt_of_lt_of_le hu huv
    unfold ob2AReal
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (add_nonneg (mul_nonneg hu.le hv.le) (by norm_num : (0 : ℝ) ≤ 8))]
  have hcs := ob2_consts_spec
  have h2 : ob2Two.Contains (2 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.1]; exact FixedIv.ofInt_contains 2
  have h8 : ob2Eight.Contains (8 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact FixedIv.ofInt_contains 8
  have hloPt : (⟨sIv.lo, sIv.lo⟩ : FixedIv).Contains ((sIv.lo : ℝ) / (S : ℝ)) := ⟨le_rfl, le_rfl⟩
  have hhiPt : (⟨sIv.hi, sIv.hi⟩ : FixedIv).Contains ((sIv.hi : ℝ) / (S : ℝ)) := ⟨le_rfl, le_rfl⟩
  have h2lo_pos : 0 < (FixedIv.mul ob2Two ⟨sIv.lo, sIv.lo⟩).lo :=
    ob2_mul_lo_pos (by decide) hs0 le_rfl le_rfl (by dsimp [ob2Two, S]; nlinarith)
  have h2hi_pos : 0 < (FixedIv.mul ob2Two ⟨sIv.hi, sIv.hi⟩).lo := by
    have hhi0 : 0 < sIv.hi := by
      have : (0 : ℝ) < (sIv.hi : ℝ) := (div_pos_iff_of_pos_right hSR).mp hsHi_pos
      exact_mod_cast this
    exact ob2_mul_lo_pos (by decide) hhi0 le_rfl le_rfl (by dsimp [ob2Two, S]; nlinarith)
  have hAlo := ob2DivPos_contains (FixedIv.sub_contains (FixedIv.sq_contains hloPt) h8)
    (FixedIv.mul_contains h2 hloPt) h2lo_pos
  have hAhi := ob2DivPos_contains (FixedIv.sub_contains (FixedIv.sq_contains hhiPt) h8)
    (FixedIv.mul_contains h2 hhiPt) h2hi_pos
  exact ⟨hAlo.1.trans (hmono hsLo0 hs.1), (hmono hs_pos hs.2).trans hAhi.2⟩

private theorem ob2DDp0Ok_sound {oIv sIv : FixedIv} {o s : ℝ}
    (hok : ob2DDp0Ok oIv sIv = true)
    (ho : oIv.Contains o) (hs : sIv.Contains s)
    (hs_lo : 3 * S ≤ sIv.lo) (hs4 : s ≤ 4) (hw : |o - s| ≤ ob2E0) :
    ob2Dp0Real o s < 0 := by
  have hcs := ob2_consts_spec
  have hSpos : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  have hs0 : 0 < sIv.lo := by omega
  have ha := ob2AMono_contains hs hs0
  have hs_ge3 : (3 : ℝ) ≤ s := by
    have h1 : (3 : ℝ) = ((3 * S : Int) : ℝ) / (S : ℝ) := by push_cast; field_simp [hSR.ne']
    rw [h1]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hs_lo) hSR.le).trans hs.1
  have hsq_pos : 0 < (FixedIv.sq sIv).lo := by
    have hsq_lo : (FixedIv.sq sIv).lo = fdivPos (sIv.lo * sIv.lo) S := by
      dsimp [FixedIv.sq]
      have hge0 : ¬ (sIv.lo ≤ 0 ∧ 0 ≤ sIv.hi) := by omega
      have hle : sIv.lo ≤ sIv.hi := by
        have := hs.1.trans hs.2
        exact_mod_cast (div_le_div_iff_of_pos_right hSR).mp this
      have hm : min (sIv.lo * sIv.lo) (sIv.hi * sIv.hi) = sIv.lo * sIv.lo :=
        min_eq_left (by nlinarith)
      simp [hge0, hm]
    rw [hsq_lo]; unfold fdivPos
    have hge : S ≤ sIv.lo * sIv.lo := by nlinarith
    have hq := Int.mul_ediv_add_emod (sIv.lo * sIv.lo) S
    have hm := Int.emod_lt_of_pos (sIv.lo * sIv.lo) hSpos
    nlinarith
  have hcube_pos : 0 < (FixedIv.mul sIv (FixedIv.sq sIv)).lo := by
    have hle1 : sIv.lo ≤ sIv.hi := by
      have := hs.1.trans hs.2
      exact_mod_cast (div_le_div_iff_of_pos_right hSR).mp this
    have hle2 : (FixedIv.sq sIv).lo ≤ (FixedIv.sq sIv).hi := by
      have := (FixedIv.sq_contains hs).1.trans (FixedIv.sq_contains hs).2
      exact_mod_cast (div_le_div_iff_of_pos_right hSR).mp this
    exact ob2_mul_lo_pos hs0 hsq_pos hle1 hle2 (by nlinarith)
  have h1 : ob2One.Contains (1 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 1
  have h2 : ob2Two.Contains (2 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 2
  have h3 : ob2Three.Contains (3 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 3
  have h4 : ob2Four.Contains (4 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 4
  have h8 : ob2Eight.Contains (8 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 8
  have hHalf : ob2Half.Contains (1 / 2 : ℝ) := by
    rw [hcs.2.2.2.2.2.2.2.2.2.1]
    simpa using FixedIv.ofFrac_contains (num := 1) (den := 2) (by decide)
  have hB : ob2B.Contains (-253 / 100 : ℝ) := by
    rw [hcs.2.2.2.1]
    simpa using FixedIv.ofFrac_contains (num := -253) (den := 100) (by decide)
  have hNegB : ob2NegB.Contains (253 / 100 : ℝ) := by
    rw [hcs.2.2.2.2.1]
    have h1 := FixedIv.neg_contains (FixedIv.ofFrac_contains (num := -253) (den := 100) (by decide))
    convert h1 using 1; norm_num
  have hC : ob2C.Contains (163 / 100 : ℝ) := by
    rw [hcs.2.2.2.2.2.1]
    simpa using FixedIv.ofFrac_contains (num := 163) (den := 100) (by decide)
  have hE30 : ob2E30.Contains ob2E0 := by
    rw [hcs.2.2.1]
    exact FixedIv.sub_contains (by simpa using FixedIv.ofInt_contains 5) q30Iv_contains
  have hap : (ob2Ap sIv).Contains (ob2ApReal s) := by
    unfold ob2Ap ob2ApReal
    exact FixedIv.add_contains hHalf (ob2DivPos_contains h4 (FixedIv.sq_contains hs) hsq_pos)
  have happ : (ob2App sIv).Contains (ob2AppReal s) := by
    unfold ob2App ob2AppReal
    have hcube : (FixedIv.mul sIv (FixedIv.sq sIv)).Contains (s ^ 3) := by
      have := FixedIv.mul_contains hs (FixedIv.sq_contains hs)
      rwa [show s * s ^ 2 = s ^ 3 by ring] at this
    exact FixedIv.neg_contains (ob2DivPos_contains h8 hcube hcube_pos)
  have hw_sub := FixedIv.sub_contains ho hs
  set wIv : FixedIv := ⟨ob2Max (-ob2E30.hi) (FixedIv.sub oIv sIv).lo,
      ob2Min ob2E30.hi (FixedIv.sub oIv sIv).hi⟩
  have hw_c : wIv.Contains (o - s) := by
    dsimp [wIv]; rw [ob2Max_eq, ob2Min_eq]
    have habs := abs_le.mp hw
    constructor
    · dsimp
      rw [show ((max (-ob2E30.hi) (FixedIv.sub oIv sIv).lo : Int) : ℝ) / (S : ℝ) =
          max (-((ob2E30.hi : ℝ) / (S : ℝ))) (((FixedIv.sub oIv sIv).lo : ℝ) / (S : ℝ)) by
            push_cast; rw [ob2_max_div_pos hSR]; simp [neg_div]]
      exact max_le (by linarith [hE30.2]) hw_sub.1
    · dsimp
      rw [show ((min ob2E30.hi (FixedIv.sub oIv sIv).hi : Int) : ℝ) / (S : ℝ) =
          min ((ob2E30.hi : ℝ) / (S : ℝ)) (((FixedIv.sub oIv sIv).hi : ℝ) / (S : ℝ)) by
            push_cast; exact ob2_min_div_pos hSR]
      exact le_min (habs.2.trans hE30.2) hw_sub.2
  have hw2 := FixedIv.sq_contains hw_c
  set pIv := FixedIv.add (FixedIv.mul ob2B wIv) (FixedIv.mul ob2C (FixedIv.mul (ob2AMono sIv) (FixedIv.sq wIv)))
  have hP : pIv.Contains (ob2P0Real o s) :=
    FixedIv.add_contains (FixedIv.mul_contains hB hw_c)
      (FixedIv.mul_contains hC (FixedIv.mul_contains ha hw2))
  set ppIv := FixedIv.add ob2NegB (FixedIv.mul ob2C
      (FixedIv.sub (FixedIv.mul (ob2Ap sIv) (FixedIv.sq wIv)) (FixedIv.mul ob2Two (FixedIv.mul (ob2AMono sIv) wIv))))
  have hPp : ppIv.Contains (ob2Pp0Real o s) :=
    FixedIv.add_contains hNegB (FixedIv.mul_contains hC
      (FixedIv.sub_contains (FixedIv.mul_contains hap hw2) (FixedIv.mul_contains h2 (FixedIv.mul_contains ha hw_c))))
  set pppIv := FixedIv.mul ob2C (FixedIv.add (FixedIv.sub (FixedIv.mul (ob2App sIv) (FixedIv.sq wIv))
      (FixedIv.mul ob2Four (FixedIv.mul (ob2Ap sIv) wIv))) (FixedIv.mul ob2Two (ob2AMono sIv)))
  have hPpp : pppIv.Contains (ob2Ppp0Real o s) :=
    FixedIv.mul_contains hC (FixedIv.add_contains
      (FixedIv.sub_contains (FixedIv.mul_contains happ hw2) (FixedIv.mul_contains h4 (FixedIv.mul_contains hap hw_c)))
      (FixedIv.mul_contains h2 ha))
  have homa2_nn : 0 ≤ 1 - (ob2AReal s) ^ 2 := by
    unfold ob2AReal
    have hfac : (2 * s) ^ 2 - (s ^ 2 - 8) ^ 2 = (4 - s) * (s + 2) * (s ^ 2 + 2 * s - 8) := by ring
    have h12 : 0 ≤ (4 - s) * (s + 2) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ s ^ 2 + 2 * s - 8 := by nlinarith
    have hnum : (s ^ 2 - 8) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith
    rw [div_pow, sub_nonneg, div_le_one (by positivity)]
    exact hnum
  have homa2_raw := FixedIv.sub_contains h1 (FixedIv.sq_contains ha)
  set oma2Iv : FixedIv := ⟨ob2Max 0 (FixedIv.sub ob2One (FixedIv.sq (ob2AMono sIv))).lo,
      (FixedIv.sub ob2One (FixedIv.sq (ob2AMono sIv))).hi⟩
  have homa2 : oma2Iv.Contains (1 - (ob2AReal s) ^ 2) := by
    dsimp [oma2Iv]; rw [ob2Max_eq]
    refine ⟨?_, homa2_raw.2⟩
    dsimp
    rw [show ((max 0 (FixedIv.sub ob2One (FixedIv.sq (ob2AMono sIv))).lo : Int) : ℝ) / (S : ℝ) =
        max 0 (((FixedIv.sub ob2One (FixedIv.sq (ob2AMono sIv))).lo : ℝ) / (S : ℝ)) by
          push_cast; rw [ob2_max_div_pos hSR]; simp]
    exact max_le homa2_nn homa2_raw.1
  set dpIv := FixedIv.add
    (FixedIv.sub
      (FixedIv.sub (FixedIv.neg (ob2App sIv))
        (FixedIv.mul (FixedIv.add (FixedIv.sq (ob2Ap sIv)) (FixedIv.mul (ob2AMono sIv) (ob2App sIv))) pIv))
      (FixedIv.mul ob2Three (FixedIv.mul (FixedIv.mul (ob2AMono sIv) (ob2Ap sIv)) ppIv)))
    (FixedIv.mul oma2Iv pppIv)
  have hDp_c := FixedIv.add_contains
    (FixedIv.sub_contains
      (FixedIv.sub_contains (FixedIv.neg_contains happ)
        (FixedIv.mul_contains (FixedIv.add_contains (FixedIv.sq_contains hap)
          (FixedIv.mul_contains ha happ)) hP))
      (FixedIv.mul_contains h3 (FixedIv.mul_contains (FixedIv.mul_contains ha hap) hPp)))
    (FixedIv.mul_contains homa2 hPpp)
  have hDp_lt : dpIv.hi < 0 := ob2Lt_sound hok
  have hhi0 : (dpIv.hi : ℝ) / (S : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hDp_lt) hSR
  have hEq : ob2Dp0Real o s =
      -ob2AppReal s - ((ob2ApReal s) ^ 2 + ob2AReal s * ob2AppReal s) * ob2P0Real o s -
        3 * (ob2AReal s * ob2ApReal s * ob2Pp0Real o s) +
        (1 - (ob2AReal s) ^ 2) * ob2Ppp0Real o s := by
    unfold ob2Dp0Real; ring
  rw [hEq]
  exact lt_of_le_of_lt hDp_c.2 hhi0

private theorem ob2Check2D0_sound :
    ∀ (d : Nat) (oLo oHi sLo sHi : Int) (o s : ℝ),
      ob2Check2D0 d oLo oHi sLo sHi = true →
      3 * S ≤ sLo →
      (oLo : ℝ) / (S : ℝ) ≤ o → o ≤ (oHi : ℝ) / (S : ℝ) →
      (sLo : ℝ) / (S : ℝ) ≤ s → s ≤ (sHi : ℝ) / (S : ℝ) →
      s ≤ 4 → |o - s| ≤ ob2E0 →
      ob2Dp0Real o s < 0 := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ h; simp [ob2Check2D0] at h
  | succ d ih =>
    intro oLo oHi sLo sHi o s hok hs3 ho1 ho2 hs1 hs2 hs4 hw
    have hSpos : (0 : Int) < S := by decide
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
    have hcs := ob2_consts_spec
    have hE30 : ob2E30.Contains ob2E0 := by
      rw [hcs.2.2.1]; exact FixedIv.sub_contains (FixedIv.ofInt_contains 5) q30Iv_contains
    have habs := abs_le.mp hw
    unfold ob2Check2D0 at hok
    have hskip : (ob2Lt sHi (oLo - ob2E30.hi) || ob2Lt (oHi + ob2E30.hi) sLo || ob2Lt (4 * S) sLo) = false := by
      by_contra hne
      have ht : (ob2Lt sHi (oLo - ob2E30.hi) || ob2Lt (oHi + ob2E30.hi) sLo || ob2Lt (4 * S) sLo) = true := by
        cases h : (ob2Lt sHi (oLo - ob2E30.hi) || ob2Lt (oHi + ob2E30.hi) sLo || ob2Lt (4 * S) sLo)
        · exact False.elim (hne h)
        · rfl
      simp only [Bool.or_eq_true] at ht
      rcases ht with (h1 | h2) | h3
      · have hlt : (sHi : ℝ) / (S : ℝ) < (oLo : ℝ) / (S : ℝ) - (ob2E30.hi : ℝ) / (S : ℝ) := by
          have := ob2Lt_sound h1
          have hR : (sHi : ℝ) < (oLo : ℝ) - (ob2E30.hi : ℝ) := by exact_mod_cast this
          rw [← sub_div]; exact div_lt_div_of_pos_right hR hSR
        linarith [hE30.2]
      · have hlt : (oHi : ℝ) / (S : ℝ) + (ob2E30.hi : ℝ) / (S : ℝ) < (sLo : ℝ) / (S : ℝ) := by
          have := ob2Lt_sound h2
          have hR : (oHi : ℝ) + (ob2E30.hi : ℝ) < (sLo : ℝ) := by exact_mod_cast this
          rw [← add_div]; exact div_lt_div_of_pos_right hR hSR
        linarith [hE30.2]
      · have hlt : (4 : ℝ) < (sLo : ℝ) / (S : ℝ) := by
          have := ob2Lt_sound h3
          have hR : (4 : ℝ) * (S : ℝ) < (sLo : ℝ) := by exact_mod_cast this
          exact (lt_div_iff₀ hSR).mpr hR
        linarith
    simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hok
    set sHiC := ob2Min sHi (4 * S)
    have hs_le_sHiC : s ≤ (sHiC : ℝ) / (S : ℝ) := by
      dsimp [sHiC]; rw [ob2Min_eq]
      rw [show ((min sHi (4 * S) : Int) : ℝ) / (S : ℝ) = min ((sHi : ℝ) / (S : ℝ)) (4 : ℝ) by
        push_cast; rw [ob2_min_div_pos hSR]; congr 1; field_simp [hSR.ne']]
      exact le_min hs2 hs4
    by_cases hempty : ob2Lt sHiC sLo = true
    · have hlt : (sHiC : ℝ) / (S : ℝ) < (sLo : ℝ) / (S : ℝ) :=
        div_lt_div_of_pos_right (by exact_mod_cast ob2Lt_sound hempty) hSR
      linarith
    · simp only [Bool.eq_false_iff.mpr hempty] at hok
      change (if ob2DDp0Ok ⟨oLo, oHi⟩ ⟨sLo, sHiC⟩ = true then true else _) = true at hok
      by_cases hbox : ob2DDp0Ok ⟨oLo, oHi⟩ ⟨sLo, sHiC⟩ = true
      · exact ob2DDp0Ok_sound hbox ⟨ho1, ho2⟩ ⟨hs1, hs_le_sHiC⟩ hs3 hs4 hw
      · simp only [Bool.eq_false_iff.mpr hbox] at hok
        change (if ob2Le (sHiC - sLo) (oHi - oLo) = true then _ else _) = true at hok
        by_cases hdir : ob2Le (sHiC - sLo) (oHi - oLo) = true
        · simp only [hdir, ↓reduceIte, Bool.and_eq_true] at hok
          set m := (oLo + oHi) / 2
          rcases le_total o ((m : ℝ) / (S : ℝ)) with hL | hR
          · exact ih oLo m sLo sHiC o s hok.1 hs3 ho1 hL hs1 hs_le_sHiC hs4 hw
          · exact ih m oHi sLo sHiC o s hok.2 hs3 hR ho2 hs1 hs_le_sHiC hs4 hw
        · simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
          set m := (sLo + sHiC) / 2
          have hs3m : 3 * S ≤ m := by
            have hle : sLo ≤ sHiC := by
              by_contra hlt
              exact hempty (decide_eq_true (not_le.mp hlt))
            dsimp [m]; omega
          rcases le_total s ((m : ℝ) / (S : ℝ)) with hL | hR
          · exact ih oLo oHi sLo m o s hok.1 hs3 ho1 ho2 hs1 hL hs4 hw
          · exact ih oLo oHi m sHiC o s hok.2 hs3m ho1 ho2 hR hs_le_sHiC hs4 hw

private theorem ob2_Dp0_neg {o s : ℝ}
    (ho1 : (ob2StartK * ob2Shift : ℝ) / (S : ℝ) ≤ o) (ho2 : o ≤ (ob2EndHi : ℝ) / (S : ℝ))
    (hs4 : s ≤ 4) (hw : |o - s| ≤ ob2E0) :
    ob2Dp0Real o s < 0 := by
  have hcs := ob2_consts_spec
  have hSpos : (0 : Int) < S := by decide
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  have hE30 : ob2E30.Contains ob2E0 := by
    rw [hcs.2.2.1]; exact FixedIv.sub_contains (FixedIv.ofInt_contains 5) q30Iv_contains
  have habs := abs_le.mp hw
  have hs_lo_ge : 3 * S ≤ ob2StartK * ob2Shift - ob2E30.hi := by
    have h1 := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hE_hi : ob2E30.hi ≤ 42 * S / 100 := by decide
    omega
  have hs1 : ((ob2StartK * ob2Shift - ob2E30.hi : Int) : ℝ) / (S : ℝ) ≤ s := by
    push_cast; rw [sub_div]; linarith [hE30.2]
  have hs2 : s ≤ ((4 * S : Int) : ℝ) / (S : ℝ) := by
    push_cast; rw [mul_div_cancel_right₀ _ hSR.ne']; exact hs4
  exact ob2Check2D0_sound 11 _ _ _ _ o s ob2_2d0_ok hs_lo_ge
    (by exact_mod_cast ho1) ho2 hs1 hs2 hs4 hw

private theorem ob2_hasDerivAt_D0 {o s : ℝ} (hs0 : s ≠ 0) :
    HasDerivAt (ob2D0Real o) (ob2Dp0Real o s) s := by
  have ha : HasDerivAt ob2AReal (ob2ApReal s) s := by
    have hn : HasDerivAt (fun t : ℝ => t ^ 2 - 8) (2 * s) s := by
      have h := (hasDerivAt_pow 2 s).fun_sub (hasDerivAt_const s (8 : ℝ))
      convert h using 1; ring
    have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
      have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
      convert h using 1; ring
    have h1 : HasDerivAt ob2AReal ((2 * s * (2 * s) - (s ^ 2 - 8) * 2) / (2 * s) ^ 2) s :=
      hn.fun_div hd (mul_ne_zero two_ne_zero hs0)
    convert h1 using 1
    unfold ob2ApReal; field_simp [hs0]; ring
  have hap : HasDerivAt ob2ApReal (ob2AppReal s) s := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      have h := hasDerivAt_pow 2 s; convert h using 1; ring
    have hd := (hasDerivAt_const s (4 : ℝ)).fun_div hp (pow_ne_zero 2 hs0)
    have h1 : HasDerivAt ob2ApReal (0 + (0 * s ^ 2 - 4 * (2 * s)) / (s ^ 2) ^ 2) s :=
      (hasDerivAt_const s (1 / 2 : ℝ)).fun_add hd
    convert h1 using 1
    unfold ob2AppReal; field_simp [hs0]; ring
  have hw : HasDerivAt (fun t : ℝ => o - t) (-1) s := by
    have h := (hasDerivAt_const s o).fun_sub (hasDerivAt_id' s)
    convert h using 1; ring
  have hw2 : HasDerivAt (fun t : ℝ => (o - t) ^ 2) (2 * (o - s) * (-1)) s := by
    have h := hw.fun_pow 2
    convert h using 1; ring
  have hP0 : HasDerivAt (ob2P0Real o) (ob2Pp0Real o s) s := by
    have h1 : HasDerivAt (ob2P0Real o)
        ((-253 / 100 : ℝ) * (-1) + (163 / 100 : ℝ) *
          (ob2ApReal s * (o - s) ^ 2 + ob2AReal s * (2 * (o - s) * (-1)))) s :=
      (hw.const_mul (-253 / 100 : ℝ)).fun_add ((ha.fun_mul hw2).const_mul (163 / 100 : ℝ))
    convert h1 using 1
    unfold ob2Pp0Real; ring
  have hPp0 : HasDerivAt (ob2Pp0Real o) (ob2Ppp0Real o s) s := by
    have h1 : HasDerivAt (ob2Pp0Real o)
        (0 + (163 / 100 : ℝ) *
          ((ob2AppReal s * (o - s) ^ 2 + ob2ApReal s * (2 * (o - s) * (-1))) -
           2 * (ob2ApReal s * (o - s) + ob2AReal s * (-1)))) s :=
      (hasDerivAt_const s (253 / 100 : ℝ)).fun_add
        (((hap.fun_mul hw2).fun_sub ((ha.fun_mul hw).const_mul 2)).const_mul (163 / 100 : ℝ))
    convert h1 using 1
    unfold ob2Ppp0Real; ring
  have hD : HasDerivAt (ob2D0Real o)
      (-ob2AppReal s - ((ob2ApReal s * ob2ApReal s + ob2AReal s * ob2AppReal s) * ob2P0Real o s +
        ob2AReal s * ob2ApReal s * ob2Pp0Real o s) +
        ((0 - 2 * ob2AReal s * ob2ApReal s) * ob2Pp0Real o s +
          (1 - (ob2AReal s) ^ 2) * ob2Ppp0Real o s)) s := by
    have h1 := hap.fun_neg
    have h2 := (ha.fun_mul hap).fun_mul hP0
    have ha2 : HasDerivAt (fun t : ℝ => (ob2AReal t) ^ 2) (2 * ob2AReal s * ob2ApReal s) s := by
      have h := ha.fun_pow 2; convert h using 1; ring
    have h3 := ((hasDerivAt_const s (1 : ℝ)).fun_sub ha2).fun_mul hPp0
    exact (h1.fun_sub h2).fun_add h3
  convert hD using 1
  unfold ob2Dp0Real; ring

private theorem ob2_hasDerivAt_F0 {o s : ℝ} (hs3 : 3 ≤ s) (hs4 : s < 4) :
    HasDerivAt (ob2F0Real o) (ob2D0Real o s / Real.sqrt (1 - (ob2AReal s) ^ 2)) s := by
  have hs0 : s ≠ 0 := by linarith
  have ha_bounds : 0 < ob2AReal s ∧ ob2AReal s < 1 := by
    unfold ob2AReal
    constructor
    · exact div_pos (by nlinarith) (by linarith)
    · rw [div_lt_one (by linarith)]; nlinarith
  have homa2_pos : 0 < 1 - (ob2AReal s) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (ob2AReal s) ^ 2) := Real.sqrt_pos.mpr homa2_pos
  have ha : HasDerivAt ob2AReal (ob2ApReal s) s := by
    have hn : HasDerivAt (fun t : ℝ => t ^ 2 - 8) (2 * s) s := by
      have h := (hasDerivAt_pow 2 s).fun_sub (hasDerivAt_const s (8 : ℝ))
      convert h using 1; ring
    have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
      have h := (hasDerivAt_id' s).const_mul (2 : ℝ)
      convert h using 1; ring
    have h1 : HasDerivAt ob2AReal ((2 * s * (2 * s) - (s ^ 2 - 8) * 2) / (2 * s) ^ 2) s :=
      hn.fun_div hd (mul_ne_zero two_ne_zero hs0)
    convert h1 using 1
    unfold ob2ApReal; field_simp [hs0]; ring
  have hw : HasDerivAt (fun t : ℝ => o - t) (-1) s := by
    have h := (hasDerivAt_const s o).fun_sub (hasDerivAt_id' s); convert h using 1; ring
  have hw2 : HasDerivAt (fun t : ℝ => (o - t) ^ 2) (2 * (o - s) * (-1)) s := by
    have h := hw.fun_pow 2; convert h using 1; ring
  have hP0 : HasDerivAt (ob2P0Real o) (ob2Pp0Real o s) s := by
    have h1 : HasDerivAt (ob2P0Real o)
        ((-253 / 100 : ℝ) * (-1) + (163 / 100 : ℝ) *
          (ob2ApReal s * (o - s) ^ 2 + ob2AReal s * (2 * (o - s) * (-1)))) s :=
      (hw.const_mul (-253 / 100 : ℝ)).fun_add ((ha.fun_mul hw2).const_mul (163 / 100 : ℝ))
    convert h1 using 1
    unfold ob2Pp0Real; ring
  have hacos : HasDerivAt (fun t => Real.arccos (ob2AReal t))
      (-(1 / Real.sqrt (1 - (ob2AReal s) ^ 2)) * ob2ApReal s) s :=
    (Real.hasDerivAt_arccos (by linarith) ha_bounds.2.ne).comp s ha
  have hsq : HasDerivAt (fun t => Real.sqrt (1 - (ob2AReal t) ^ 2))
      ((-2 * ob2AReal s * ob2ApReal s) / (2 * Real.sqrt (1 - (ob2AReal s) ^ 2))) s := by
    have ha2 : HasDerivAt (fun t : ℝ => (ob2AReal t) ^ 2) (2 * ob2AReal s * ob2ApReal s) s := by
      have h := ha.fun_pow 2; convert h using 1; ring
    have hinner : HasDerivAt (fun t => 1 - (ob2AReal t) ^ 2) (-2 * ob2AReal s * ob2ApReal s) s := by
      have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub ha2
      convert h1 using 1; ring
    exact hinner.sqrt homa2_pos.ne'
  have hF : HasDerivAt (ob2F0Real o)
      (-(1 / Real.sqrt (1 - (ob2AReal s) ^ 2)) * ob2ApReal s +
        ((-2 * ob2AReal s * ob2ApReal s) / (2 * Real.sqrt (1 - (ob2AReal s) ^ 2)) * ob2P0Real o s +
          Real.sqrt (1 - (ob2AReal s) ^ 2) * ob2Pp0Real o s)) s :=
    hacos.fun_add (hsq.fun_mul hP0)
  convert hF using 1
  have hsq_sq : Real.sqrt (1 - (ob2AReal s) ^ 2) ^ 2 = 1 - (ob2AReal s) ^ 2 :=
    Real.sq_sqrt homa2_pos.le
  unfold ob2D0Real
  field_simp [hsqrt_pos.ne']
  rw [hsq_sq]; ring

private theorem ob2_D0Int_eq (oK sK : Int) (hs0 : sK ≠ 0) :
    (ob2D0Int oK sK : ℝ) =
      800 * ((sK : ℝ) / (ob2K : ℝ)) ^ 4 * (ob2K : ℝ) ^ 8 *
        ob2D0Real ((oK : ℝ) / (ob2K : ℝ)) ((sK : ℝ) / (ob2K : ℝ)) := by
  have hcs := ob2_consts_spec
  have hK0 : (ob2K : ℝ) ≠ 0 := by dsimp [ob2K]; norm_num
  have hsR0 : (sK : ℝ) ≠ 0 := by exact_mod_cast hs0
  have hsdiv0 : (sK : ℝ) / (ob2K : ℝ) ≠ 0 := div_ne_zero hsR0 hK0
  have hK2 : (ob2K2 : ℝ) = (ob2K : ℝ) * (ob2K : ℝ) := by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK4 : (ob2K4 : ℝ) = (ob2K2 : ℝ) * (ob2K2 : ℝ) := by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold ob2D0Int ob2D0Real ob2P0Real ob2Pp0Real ob2AReal ob2ApReal
  dsimp only
  push_cast
  rw [hK4, hK2]
  field_simp [hK0, hsR0, hsdiv0]
  ring

private theorem ob2_P_le_P0 {o s y : ℝ}
    (ho : (358 / 100 : ℝ) ≤ o) (hs3 : (316 / 100 : ℝ) ≤ s) (hs4 : s ≤ 4)
    (hy1 : (o - s) ^ 2 ≤ y) (hy2 : y ≤ ob2E0 ^ 2) :
    ob2PReal o s y ≤ ob2P0Real o s := by
  have hs0 : 0 < s := by linarith
  set δ : ℝ := y - (o - s) ^ 2
  have hδ0 : 0 ≤ δ := by linarith
  have hE0 := ob2E0_bounds
  have hδ_le : δ ≤ 18 / 100 := by nlinarith [sq_nonneg (o - s)]
  have hdiff : ob2PReal o s y - ob2P0Real o s =
      δ * (253 * s ^ 2 - (163 / 2) * (s ^ 2 - 8) * (2 * s * (2 * o - s) - δ)) /
        (200 * s ^ 3) := by
    unfold ob2PReal ob2P0Real ob2AReal
    dsimp [δ]
    field_simp [hs0.ne']
    ring
  have hnum_neg : 253 * s ^ 2 - (163 / 2) * (s ^ 2 - 8) * (2 * s * (2 * o - s) - δ) ≤ 0 := by
    have h1 : (2 : ℝ) * s * (2 * o - s) - δ ≥ 2 * s * (716 / 100 - s) - 18 / 100 := by nlinarith
    have h2 : s ^ 2 - 8 > 0 := by nlinarith
    have hquad : 2 * s * (716 / 100 - s) - 18 / 100 ≥ 25 := by nlinarith
    have hcmp : 253 * s ^ 2 ≤ (163 / 2) * (s ^ 2 - 8) * 25 := by nlinarith
    nlinarith
  have hprod : δ * (253 * s ^ 2 - (163 / 2) * (s ^ 2 - 8) * (2 * s * (2 * o - s) - δ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hδ0 hnum_neg
  have hdiv : ob2PReal o s y - ob2P0Real o s ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg hprod (by positivity)
  linarith

private theorem ob2_F_le_F0 {o s y : ℝ}
    (ho : (358 / 100 : ℝ) ≤ o) (hs3 : (316 / 100 : ℝ) ≤ s) (hs4 : s ≤ 4)
    (hy1 : (o - s) ^ 2 ≤ y) (hy2 : y ≤ ob2E0 ^ 2) :
    ob2FReal o s y ≤ ob2F0Real o s := by
  unfold ob2FReal ob2F0Real
  have hP := ob2_P_le_P0 ho hs3 hs4 hy1 hy2
  nlinarith [Real.sqrt_nonneg (1 - (ob2AReal s) ^ 2)]

private theorem ob2_F0_le_of_bracket {o sL sR s : ℝ}
    (ho1 : ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) ≤ o) (ho2 : o ≤ (ob2EndHi : ℝ) / (S : ℝ))
    (_hsL3 : 3 ≤ sL) (hsLR : sL ≤ sR) (_hsR4 : sR ≤ 4)
    (hsL_le : sL ≤ min 4 (o + ob2E0)) (hsR_ge : o - ob2E0 ≤ sR)
    (hleft : sL ≤ o - ob2E0 ∨ 0 < ob2D0Real o sL)
    (hright : min 4 (o + ob2E0) ≤ sR ∨ ob2D0Real o sR ≤ 0)
    (hs_lo : o - ob2E0 ≤ s) (hs_hi : s ≤ min 4 (o + ob2E0)) :
    ∃ t : ℝ, sL ≤ t ∧ t ≤ sR ∧ ob2F0Real o s ≤ ob2F0Real o t := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have ho_ge : (358 / 100 : ℝ) ≤ o := by
    have h3 : (358 : ℝ) * (S : ℝ) ≤ 100 * ((ob2StartK * ob2Shift : Int) : ℝ) := by
      exact_mod_cast (show (358 : Int) * S ≤ 100 * (ob2StartK * ob2Shift) by decide)
    have h4 : (358 / 100 : ℝ) ≤ ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hSR]; linarith
    exact h4.trans ho1
  have hE0 := ob2E0_bounds
  have hsl0_ge3 : 3 ≤ o - ob2E0 := by linarith
  have hD_anti : StrictAntiOn (ob2D0Real o) (Set.Icc (o - ob2E0) (min 4 (o + ob2E0))) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (ob2_hasDerivAt_D0 ht0).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      rw [(ob2_hasDerivAt_D0 ht0).deriv]
      exact ob2_Dp0_neg (by push_cast at ho1; exact ho1) ho2 (le_trans ht.2.le (min_le_left _ _))
        (abs_le.mpr ⟨by linarith [ht.2, min_le_right 4 (o + ob2E0)], by linarith [ht.1]⟩)
  have hF_cont : ContinuousOn (ob2F0Real o) (Set.Icc (o - ob2E0) (min 4 (o + ob2E0))) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hca : ContinuousAt ob2AReal t := by
      unfold ob2AReal
      exact ContinuousAt.div (ContinuousAt.sub (ContinuousAt.pow continuousAt_id 2) continuousAt_const)
        (ContinuousAt.mul continuousAt_const continuousAt_id) (mul_ne_zero two_ne_zero ht0)
    have hcp : ContinuousAt (ob2P0Real o) t := by
      unfold ob2P0Real
      exact ContinuousAt.add
        (ContinuousAt.mul continuousAt_const (ContinuousAt.sub continuousAt_const continuousAt_id))
        (ContinuousAt.mul continuousAt_const
          (ContinuousAt.mul hca (ContinuousAt.pow (ContinuousAt.sub continuousAt_const continuousAt_id) 2)))
    have hcf : ContinuousAt (ob2F0Real o) t := by
      unfold ob2F0Real
      exact ContinuousAt.add (Real.continuous_arccos.continuousAt.comp hca)
        (ContinuousAt.mul
          (Real.continuous_sqrt.continuousAt.comp (ContinuousAt.sub continuousAt_const (ContinuousAt.pow hca 2)))
          hcp)
    exact hcf.continuousWithinAt
  by_cases h1 : s < sL
  · have hDpos : 0 < ob2D0Real o sL := by
      rcases hleft with hle | hpos
      · linarith
      · exact hpos
    have hmono : MonotoneOn (ob2F0Real o) (Set.Icc s sL) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s sL)
      · exact hF_cont.mono (Set.Icc_subset_Icc hs_lo hsL_le)
      · intro t ht
        rw [interior_Icc] at ht
        have ht4 : t < 4 := lt_of_lt_of_le ht.2 (le_trans hsL_le (min_le_left _ _))
        exact (ob2_hasDerivAt_F0 (by linarith [ht.1]) ht4).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht4 : t < 4 := lt_of_lt_of_le ht.2 (le_trans hsL_le (min_le_left _ _))
        rw [(ob2_hasDerivAt_F0 (by linarith [ht.1]) ht4).deriv]
        have hdt : ob2D0Real o sL < ob2D0Real o t :=
          hD_anti ⟨by linarith [ht.1], le_trans ht.2.le hsL_le⟩ ⟨by linarith, hsL_le⟩ ht.2
        exact div_nonneg (le_of_lt (hDpos.trans hdt)) (Real.sqrt_nonneg _)
    exact ⟨sL, le_rfl, hsLR, hmono ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le⟩
  · push Not at h1
    by_cases h2 : sR < s
    · have hDneg : ob2D0Real o sR ≤ 0 := by
        rcases hright with hge | hneg
        · linarith
        · exact hneg
      have hanti : AntitoneOn (ob2F0Real o) (Set.Icc sR s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc sR s)
        · exact hF_cont.mono (Set.Icc_subset_Icc hsR_ge hs_hi)
        · intro t ht
          rw [interior_Icc] at ht
          have ht4 : t < 4 := lt_of_lt_of_le ht.2 (le_trans hs_hi (min_le_left _ _))
          exact (ob2_hasDerivAt_F0 (by linarith [ht.1]) ht4).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht4 : t < 4 := lt_of_lt_of_le ht.2 (le_trans hs_hi (min_le_left _ _))
          rw [(ob2_hasDerivAt_F0 (by linarith [ht.1]) ht4).deriv]
          have hdt : ob2D0Real o t < ob2D0Real o sR :=
            hD_anti ⟨hsR_ge, le_trans h2.le hs_hi⟩ ⟨by linarith [ht.1], le_trans ht.2.le hs_hi⟩ ht.1
          exact div_nonpos_of_nonpos_of_nonneg (le_of_lt (hdt.trans_le hDneg)) (Real.sqrt_nonneg _)
      exact ⟨sR, hsLR, le_rfl, hanti ⟨le_rfl, h2.le⟩ ⟨h2.le, le_rfl⟩ h2.le⟩
    · push Not at h2
      exact ⟨s, h1, h2, le_rfl⟩

/-- `ob2BetaReal Q o` is monotone increasing in `o` on `0 < o ≤ √(Q^2 - 1)` (in particular on
`[M0, 4 + E0]` at `Q = Q0`). -/
private theorem ob2BetaReal_mono_o {Q o1 o2 : ℝ}
    (hQ : 1 < Q) (ho1 : 0 < o1) (hle : o1 ≤ o2) (ho2 : o2 ^ 2 ≤ Q ^ 2 - 1) :
    ob2BetaReal Q o1 ≤ ob2BetaReal Q o2 := by
  unfold ob2BetaReal
  apply Real.arccos_le_arccos
  have hQ0 : 0 < Q := by linarith
  have ho2_pos : 0 < o2 := lt_of_lt_of_le ho1 hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : o1 * o2 ≤ Q ^ 2 - 1 := by nlinarith
  have hdiff : (Q ^ 2 + o1 ^ 2 - 1) * (2 * Q * o2) - (Q ^ 2 + o2 ^ 2 - 1) * (2 * Q * o1) =
      2 * Q * (o2 - o1) * (Q ^ 2 - 1 - o1 * o2) := by ring
  have hnn : 0 ≤ 2 * Q * (o2 - o1) * (Q ^ 2 - 1 - o1 * o2) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) (by linarith)
  linarith

/-- `ob2BetaReal Q o` is decreasing in `Q` whenever `Q0 ≤ Q` and `o^2 ≤ Q0^2`. -/
private theorem ob2BetaReal_anti_Q {Q o : ℝ}
    (hQ : Q0 ≤ Q) (ho0 : 0 < o) (hoQ : o ^ 2 ≤ Q0 ^ 2) :
    ob2BetaReal Q o ≤ ob2BetaReal Q0 o := by
  unfold ob2BetaReal
  apply Real.arccos_le_arccos
  have hQ0 : 0 < Q0 := Q0_pos
  have hQp : 0 < Q := lt_of_lt_of_le hQ0 hQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (Q ^ 2 + o ^ 2 - 1) * (2 * Q0 * o) - (Q0 ^ 2 + o ^ 2 - 1) * (2 * Q * o) =
      2 * o * (Q - Q0) * (Q * Q0 - (o ^ 2 - 1)) := by ring
  have h1 : o ^ 2 - 1 < Q * Q0 := by nlinarith
  have hnn : 0 ≤ 2 * o * (Q - Q0) * (Q * Q0 - (o ^ 2 - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hQ)) (by linarith)
  linarith

/-- Soundness of `ob2CheckRows`: for every `o ∈ [M0, 4 + ob2E0]`, there exists a grid point
`o0 ∈ [ob2StartK / ob2K, o]` such that every `s ∈ [o0 - ob2E0, min 4 (o0 + ob2E0)]` and
`y ∈ [(o0 - s)^2, ob2E0^2]` satisfies both single-edge and multi-edge transfer caps. -/
private theorem ob2Q30_bounds :
    0 < ob2Q30.lo ∧ ob2Q30.lo ≤ ob2Q30.hi ∧ S ≤ ob2Q30.lo ∧
    0 < ob2Two.lo ∧ ob2Two.lo ≤ ob2Two.hi ∧ S ≤ ob2Two.lo := by decide +kernel

private theorem ob2CheckRows_sound :
    ∀ (oCur : Int) (rs : List Ob2Row) (o : ℝ),
      ob2CheckRows oCur rs = true →
      ob2StartK ≤ oCur →
      (oCur : ℝ) / (ob2K : ℝ) ≤ o →
      o ≤ (ob2EndHi : ℝ) / (S : ℝ) →
      ∃ o0 : ℝ, (ob2StartK * ob2Shift : ℝ) / (S : ℝ) ≤ o0 ∧ o0 ≤ o ∧
        ∀ (s y : ℝ), o0 - ob2E0 ≤ s → s ≤ min 4 (o0 + ob2E0) →
          (o0 - s) ^ 2 ≤ y → y ≤ ob2E0 ^ 2 →
          (1 / 2) * ob2FReal o0 s y + (26 / 5) * ob2BetaReal Q0 o ≤ 587 / 500 ∧
          ob2FReal o0 s y + (26 / 5) * ob2BetaReal Q0 o ≤ 667 / 500 := by
  intro oCur rs
  induction rs generalizing oCur with
  | nil =>
    intro o hok hstart ho1 ho2
    unfold ob2CheckRows at hok
    have hcs := ob2_consts_spec
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
    have hKpos : (0 : ℝ) < (ob2K : ℝ) := by dsimp [ob2K]; norm_num
    have hKS : (ob2K : ℝ) * (ob2Shift : ℝ) = (S : ℝ) := by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hend : (ob2EndHi : ℝ) / (S : ℝ) ≤ (oCur : ℝ) / (ob2K : ℝ) := by
      have h1 : (ob2EndHi : ℝ) ≤ (oCur : ℝ) * (ob2Shift : ℝ) := by exact_mod_cast ob2Le_sound hok
      rw [div_le_div_iff₀ hSR hKpos, ← hKS]
      nlinarith
    have h9 : (FixedIv.sub (FixedIv.ofInt 9) q30Iv).Contains (4 + ob2E0) := by
      have hsub := FixedIv.sub_contains (by simpa using FixedIv.ofInt_contains 9) q30Iv_contains
      rwa [show (9 : ℝ) - Q0 = 4 + ob2E0 by unfold ob2E0; ring] at hsub
    have h4E : 4 + ob2E0 ≤ (ob2EndHi : ℝ) / (S : ℝ) := by
      rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h9.2
    refine ⟨(oCur : ℝ) / (ob2K : ℝ), ?_, ho1, ?_⟩
    · rw [div_le_div_iff₀ hSR hKpos, ← hKS]
      have hle : (ob2StartK : ℝ) ≤ (oCur : ℝ) := by exact_mod_cast hstart
      have hsh : (0 : ℝ) < (ob2Shift : ℝ) := by dsimp [ob2Shift]; norm_num
      nlinarith
    · intro s y hs1 hs2 _ _
      have hs4 : s = 4 := by linarith [min_le_left 4 ((oCur : ℝ) / (ob2K : ℝ) + ob2E0)]
      subst hs4
      have hF0 : ob2FReal ((oCur : ℝ) / (ob2K : ℝ)) 4 y = 0 := by
        unfold ob2FReal ob2AReal
        norm_num
      rw [hF0]
      have ho_pos : 0 < o := by linarith [ob2E0_bounds.1]
      have hβ_le : ob2BetaReal Q0 o ≤ Real.arcsin (1 / Q0) := by
        unfold ob2BetaReal
        have hQ0_gt1 : 1 < Q0 := Q0_gt_one
        have hsq : 0 ≤ (o - Real.sqrt (Q0 ^ 2 - 1)) ^ 2 := sq_nonneg _
        have hsq_eq : Real.sqrt (Q0 ^ 2 - 1) ^ 2 = Q0 ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
        have hcos_ge : Real.sqrt (Q0 ^ 2 - 1) / Q0 ≤ (Q0 ^ 2 + o ^ 2 - 1) / (2 * Q0 * o) := by
          rw [div_le_div_iff₀ Q0_pos (by positivity)]
          nlinarith
        have harc_eq : Real.arcsin (1 / Q0) = Real.arccos (Real.sqrt (Q0 ^ 2 - 1) / Q0) := by
          rw [ob2_arcsin_eq_arccos_sqrt (by positivity)]
          congr 1
          have h1 : 1 - (1 / Q0) ^ 2 = (Q0 ^ 2 - 1) / Q0 ^ 2 := by field_simp [Q0_pos.ne']
          rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq Q0_pos.le]
        rw [harc_eq]
        exact Real.arccos_le_arccos hcos_ge
      have hα_lt : Real.arcsin (1 / Q0) < 22 / 100 := by
        have hα := alpha30Iv_contains.2
        have h1Q : (1 : ℝ) / Q0 = upperRadius := by unfold Q0; simp
        have hnum : (alpha30Iv.hi : ℝ) / (S : ℝ) < 22 / 100 := by
          rw [div_lt_div_iff₀ hSR (by norm_num)]
          exact_mod_cast (show 100 * alpha30Iv.hi < 22 * S by decide)
        rw [h1Q]; linarith
      constructor
      · linarith
      · linarith
  | cons r rs ih =>
    intro o hok hstart ho1 ho2
    have hcs := ob2_consts_spec
    have hSpos : (0 : Int) < S := by decide
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
    have hKpos : (0 : ℝ) < (ob2K : ℝ) := by dsimp [ob2K]; norm_num
    have hKS : (ob2K : ℝ) * (ob2Shift : ℝ) = (S : ℝ) := by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpt_eq : ∀ k : Int, ((k * ob2Shift : Int) : ℝ) / (S : ℝ) = (k : ℝ) / (ob2K : ℝ) := by
      intro k; push_cast; rw [← hKS]; field_simp [hKpos.ne', (show (ob2Shift : ℝ) ≠ 0 by dsimp [ob2Shift]; norm_num)]
    unfold ob2CheckRows at hok
    have hbad1 : (ob2Le r.oHi oCur || ob2Lt (445 * S / 100) (r.oHi * ob2Shift)
        || ob2Lt r.sR r.sL || ob2Lt (r.sL * ob2Shift) (3 * S)
        || ob2Lt (4 * S) (r.sR * ob2Shift) || ob2Lt r.vLo 0 || ob2Lt r.vHi r.vLo) = false := by
      by_contra hne
      have ht : (ob2Le r.oHi oCur || ob2Lt (445 * S / 100) (r.oHi * ob2Shift)
          || ob2Lt r.sR r.sL || ob2Lt (r.sL * ob2Shift) (3 * S)
          || ob2Lt (4 * S) (r.sR * ob2Shift) || ob2Lt r.vLo 0 || ob2Lt r.vHi r.vLo) = true := by
        cases h : (ob2Le r.oHi oCur || ob2Lt (445 * S / 100) (r.oHi * ob2Shift)
          || ob2Lt r.sR r.sL || ob2Lt (r.sL * ob2Shift) (3 * S)
          || ob2Lt (4 * S) (r.sR * ob2Shift) || ob2Lt r.vLo 0 || ob2Lt r.vHi r.vLo)
        · exact False.elim (hne h)
        · rfl
      simp only [ht, ↓reduceIte] at hok; simp at hok
    simp only [hbad1, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_false_iff] at hbad1
    have hoCur_lt_oHi : oCur < r.oHi := by
      by_contra hge; exact Bool.false_ne_true (hbad1.1.1.1.1.1.1 ▸ decide_eq_true (not_lt.mp hge))
    have hoHi_le445 : r.oHi * ob2Shift ≤ 445 * S / 100 := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.1.1.1.1.1.2 ▸ decide_eq_true (not_le.mp hlt))
    have hsL_le_sR : r.sL ≤ r.sR := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.1.1.1.1.2 ▸ decide_eq_true (not_le.mp hlt))
    have hsL_ge3 : 3 * S ≤ r.sL * ob2Shift := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.1.1.1.2 ▸ decide_eq_true (not_le.mp hlt))
    have hsR_le4 : r.sR * ob2Shift ≤ 4 * S := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.1.1.2 ▸ decide_eq_true (not_le.mp hlt))
    have hvLo_nn : 0 ≤ r.vLo := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.1.2 ▸ decide_eq_true (not_le.mp hlt))
    have hvLo_le_vHi : r.vLo ≤ r.vHi := by
      by_contra hlt; exact Bool.false_ne_true (hbad1.2 ▸ decide_eq_true (not_le.mp hlt))
    set oHiIv := ob2Pt r.oHi
    set cosB := ob2DivPos (FixedIv.sub (FixedIv.add ob2Q30Sq (FixedIv.sq oHiIv)) ob2One)
      (FixedIv.mul ob2Two (FixedIv.mul ob2Q30 oHiIv))
    have hcertB : ob2CertAcosHi cosB.lo (r.betaHi * ob2Shift) = true := by
      by_contra hne
      have hf : ob2CertAcosHi cosB.lo (r.betaHi * ob2Shift) = false := Bool.eq_false_iff.mpr hne
      simp [hf] at hok
    simp only [hcertB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    set oIv := ob2Pt oCur
    set sl0Lo := (FixedIv.sub oIv ob2E30).lo
    set sl0Hi := (FixedIv.sub oIv ob2E30).hi
    set sh0Lo := ob2Min (4 * S) (FixedIv.add oIv ob2E30).lo
    set sh0Hi := ob2Min (4 * S) (FixedIv.add oIv ob2E30).hi
    have hbad2 : (ob2Lt sh0Lo (r.sL * ob2Shift) || ob2Lt (r.sR * ob2Shift) sl0Hi) = false := by
      by_contra hne
      have ht : (ob2Lt sh0Lo (r.sL * ob2Shift) || ob2Lt (r.sR * ob2Shift) sl0Hi) = true := by
        cases h : (ob2Lt sh0Lo (r.sL * ob2Shift) || ob2Lt (r.sR * ob2Shift) sl0Hi)
        · exact False.elim (hne h)
        · rfl
      simp only [ht, ↓reduceIte] at hok; simp at hok
    simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_false_iff] at hbad2
    have hsL_le_sh0Lo : r.sL * ob2Shift ≤ sh0Lo := by
      by_contra hlt; exact Bool.false_ne_true (hbad2.1 ▸ decide_eq_true (not_le.mp hlt))
    have hsl0Hi_le_sR : sl0Hi ≤ r.sR * ob2Shift := by
      by_contra hlt; exact Bool.false_ne_true (hbad2.2 ▸ decide_eq_true (not_le.mp hlt))
    set leftOk := ob2Le (r.sL * ob2Shift) sl0Lo || ob2Lt 0 (ob2D0Int oCur r.sL)
    set rightOk := ob2Le sh0Hi (r.sR * ob2Shift) || ob2Le (ob2D0Int oCur r.sR) 0
    have hlr : leftOk = true ∧ rightOk = true := by
      by_contra hne
      have hbad : (!leftOk || !rightOk) = true := by
        cases hl : leftOk <;> cases hr : rightOk <;> simp_all
      simp only [hbad, ↓reduceIte] at hok; simp at hok
    simp only [hlr.1, hlr.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
    set sIv := ob2Seg r.sL r.sR
    set aIv := ob2AMono sIv
    have hcertA : ob2CertAcosHi aIv.lo (r.acHi * ob2Shift) = true := by
      by_contra hne
      have hf : ob2CertAcosHi aIv.lo (r.acHi * ob2Shift) = false := Bool.eq_false_iff.mpr hne
      simp [hf] at hok
    simp only [hcertA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    set oma2 := FixedIv.sub ob2One (FixedIv.sq aIv)
    set vLoS := r.vLo * ob2Shift
    set vHiS := r.vHi * ob2Shift
    have hvok : ob2Le (vLoS * vLoS) (oma2.lo * S) = true ∧ ob2Le (oma2.hi * S) (vHiS * vHiS) = true := by
      by_contra hne
      have hbad : (!(ob2Le (vLoS * vLoS) (oma2.lo * S) && ob2Le (oma2.hi * S) (vHiS * vHiS))) = true := by
        cases h1 : ob2Le (vLoS * vLoS) (oma2.lo * S) <;> cases h2 : ob2Le (oma2.hi * S) (vHiS * vHiS) <;> simp_all
      simp only [hbad, ↓reduceIte] at hok; simp at hok
    simp only [hvok.1, hvok.2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.and_eq_true] at hok
    -- Branch on whether `o ≤ r.oHi / ob2K` or `r.oHi / ob2K ≤ o`:
    rcases le_or_gt o ((r.oHi : ℝ) / (ob2K : ℝ)) with hHere | hNext
    · set o0 : ℝ := (oCur : ℝ) / (ob2K : ℝ)
      have ho0_ge_start : ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) ≤ o0 := by
        rw [hpt_eq ob2StartK]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hstart) hKpos.le
      refine ⟨o0, by push_cast at ho0_ge_start; exact ho0_ge_start, ho1, ?_⟩
      -- First bound `ob2BetaReal Q0 o ≤ r.betaHi / ob2K`:
      have h1 : ob2One.Contains (1 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 1
      have h2 : ob2Two.Contains (2 : ℝ) := by rw [hcs.2.2.2.2.2.2.2.2.2.2.2.1]; simpa using FixedIv.ofInt_contains 2
      have hB : ob2B.Contains (-253 / 100 : ℝ) := by
        rw [hcs.2.2.2.1]; simpa using FixedIv.ofFrac_contains (num := -253) (den := 100) (by decide)
      have hC : ob2C.Contains (163 / 100 : ℝ) := by
        rw [hcs.2.2.2.2.2.1]; simpa using FixedIv.ofFrac_contains (num := 163) (den := 100) (by decide)
      have hP : ob2P.Contains (26 / 5 : ℝ) := by
        rw [hcs.2.2.2.2.2.2.1]; simpa using FixedIv.ofFrac_contains (num := 26) (den := 5) (by decide)
      have hE30 : ob2E30.Contains ob2E0 := by
        rw [hcs.2.2.1]; exact FixedIv.sub_contains (by simpa using FixedIv.ofInt_contains 5) q30Iv_contains
      have hQ30 : ob2Q30.Contains Q0 := by rw [hcs.1]; exact q30Iv_contains
      have hQ30Sq : ob2Q30Sq.Contains (Q0 ^ 2) := by rw [hcs.2.1]; exact FixedIv.sq_contains q30Iv_contains
      have hoHi_c : oHiIv.Contains ((r.oHi : ℝ) / (ob2K : ℝ)) := by
        dsimp [oHiIv, ob2Pt]; constructor <;> rw [hpt_eq r.oHi]
      have hoCur_c : oIv.Contains o0 := by
        dsimp [oIv, ob2Pt]; constructor <;> rw [hpt_eq oCur]
      have hden_pos : 0 < (FixedIv.mul ob2Two (FixedIv.mul ob2Q30 oHiIv)).lo := by
        have hr_pos : (0 : Int) < r.oHi := by
          have : (0 : Int) < ob2StartK := by decide
          omega
        have hsh : (0 : Int) < ob2Shift := by decide
        have hqb := ob2Q30_bounds
        have ho_pos_i : (0 : Int) < r.oHi * ob2Shift := mul_pos hr_pos hsh
        have ho_ge1 : (1 : Int) ≤ r.oHi * ob2Shift := by omega
        have hm1_pos : 0 < (FixedIv.mul ob2Q30 oHiIv).lo :=
          ob2_mul_lo_pos hqb.1 ho_pos_i hqb.2.1 le_rfl
            (hqb.2.2.1.trans (le_mul_of_one_le_right (by omega) ho_ge1))
        have hm2_le : (FixedIv.mul ob2Q30 oHiIv).lo ≤ (FixedIv.mul ob2Q30 oHiIv).hi := by
          have hc := FixedIv.mul_contains hQ30 hoHi_c
          exact_mod_cast (div_le_div_iff_of_pos_right hSR).mp (hc.1.trans hc.2)
        exact ob2_mul_lo_pos hqb.2.2.2.1 hm1_pos hqb.2.2.2.2.1 hm2_le
          (hqb.2.2.2.2.2.trans (le_mul_of_one_le_right (by omega) (by omega)))
      have hcosB_c : cosB.Contains
          ((Q0 ^ 2 + ((r.oHi : ℝ) / (ob2K : ℝ)) ^ 2 - 1) / (2 * Q0 * ((r.oHi : ℝ) / (ob2K : ℝ)))) := by
        have hnum := FixedIv.sub_contains (FixedIv.add_contains hQ30Sq (FixedIv.sq_contains hoHi_c)) h1
        have hden : (FixedIv.mul ob2Two (FixedIv.mul ob2Q30 oHiIv)).Contains
            (2 * Q0 * ((r.oHi : ℝ) / (ob2K : ℝ))) := by
          have := FixedIv.mul_contains h2 (FixedIv.mul_contains hQ30 hoHi_c)
          rwa [← mul_assoc] at this
        exact ob2DivPos_contains hnum hden hden_pos
      have hβ_oHi : ob2BetaReal Q0 ((r.oHi : ℝ) / (ob2K : ℝ)) ≤ (r.betaHi : ℝ) / (ob2K : ℝ) := by
        rw [← hpt_eq r.betaHi]
        exact ob2CertAcosHi_sound hcertB hcosB_c.1
      have hoHi_le445R : (r.oHi : ℝ) / (ob2K : ℝ) ≤ 445 / 100 := by
        rw [← hpt_eq r.oHi]
        have h1 : ((r.oHi * ob2Shift : Int) : ℝ) / (S : ℝ) ≤ ((445 * S / 100 : Int) : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hoHi_le445) hSR.le
        have h2 := int_ediv_le_div (a := 445 * S) (d := 100) (by decide)
        have h3 : ((445 * S / 100 : Int) : ℝ) / (S : ℝ) ≤ 445 / 100 := by
          have := div_le_div_of_nonneg_right h2 hSR.le
          calc ((445 * S / 100 : Int) : ℝ) / (S : ℝ) ≤ ((445 * S : Int) : ℝ) / 100 / (S : ℝ) := by simpa using this
            _ = 445 / 100 := by push_cast; field_simp [hSR.ne']
        exact h1.trans h3
      have ho_pos : 0 < o := by
        have hstart_pos : (0 : ℝ) < ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) := by
          have : (0 : Int) < ob2StartK * ob2Shift := by decide
          exact div_pos (by exact_mod_cast this) hSR
        exact lt_of_lt_of_le (lt_of_lt_of_le hstart_pos ho0_ge_start) ho1
      have hQ0_sq_ge : (445 / 100 : ℝ) ^ 2 ≤ Q0 ^ 2 - 1 := by
        unfold Q0 upperRadius upperRadiusQ; norm_num
      have hβ_o : ob2BetaReal Q0 o ≤ (r.betaHi : ℝ) / (ob2K : ℝ) :=
        (ob2BetaReal_mono_o Q0_gt_one ho_pos hHere
          (by nlinarith [hoHi_le445R, ho_pos.trans_le hHere])).trans hβ_oHi
      intro s y hs1 hs2 hy1 hy2
      have ho0_ge358 : (358 / 100 : ℝ) ≤ o0 := by
        have h3 : (358 : ℝ) * (S : ℝ) ≤ 100 * ((ob2StartK * ob2Shift : Int) : ℝ) := by
          exact_mod_cast (show (358 : Int) * S ≤ 100 * (ob2StartK * ob2Shift) by decide)
        have h4 : (358 / 100 : ℝ) ≤ ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hSR]; linarith
        exact h4.trans ho0_ge_start
      have hs_ge316 : (316 / 100 : ℝ) ≤ s := by linarith [ob2E0_bounds.2]
      have hs_le4 : s ≤ 4 := le_trans hs2 (min_le_left _ _)
      have hF_le_F0 := ob2_F_le_F0 ho0_ge358 hs_ge316 hs_le4 hy1 hy2
      -- Apply unimodal bracket `ob2_F0_le_of_bracket` at `o0`:
      have hsL_ge3R : (3 : ℝ) ≤ (r.sL : ℝ) / (ob2K : ℝ) := by
        rw [← hpt_eq r.sL, show (3 : ℝ) = ((3 * S : Int) : ℝ) / (S : ℝ) by push_cast; field_simp [hSR.ne']]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsL_ge3) hSR.le
      have hsR_le4R : (r.sR : ℝ) / (ob2K : ℝ) ≤ 4 := by
        rw [← hpt_eq r.sR, show (4 : ℝ) = ((4 * S : Int) : ℝ) / (S : ℝ) by push_cast; field_simp [hSR.ne']]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsR_le4) hSR.le
      have hsL_le_sR_R : (r.sL : ℝ) / (ob2K : ℝ) ≤ (r.sR : ℝ) / (ob2K : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsL_le_sR) hKpos.le
      have hsL_le_sh0 : (r.sL : ℝ) / (ob2K : ℝ) ≤ min 4 (o0 + ob2E0) := by
        have h1 : (r.sL : ℝ) / (ob2K : ℝ) ≤ (sh0Lo : ℝ) / (S : ℝ) := by
          rw [← hpt_eq r.sL]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hsL_le_sh0Lo) hSR.le
        have h2 : (sh0Lo : ℝ) / (S : ℝ) ≤ min 4 (o0 + ob2E0) := by
          dsimp [sh0Lo]; rw [ob2Min_eq]
          rw [show ((min (4 * S) (FixedIv.add oIv ob2E30).lo : Int) : ℝ) / (S : ℝ) =
              min (4 : ℝ) (((FixedIv.add oIv ob2E30).lo : ℝ) / (S : ℝ)) by
                push_cast; rw [ob2_min_div_pos hSR]; congr 1; field_simp [hSR.ne']]
          exact min_le_min le_rfl (FixedIv.add_contains hoCur_c hE30).1
        exact h1.trans h2
      have hsR_ge_sl0 : o0 - ob2E0 ≤ (r.sR : ℝ) / (ob2K : ℝ) := by
        have h1 : o0 - ob2E0 ≤ (sl0Hi : ℝ) / (S : ℝ) := (FixedIv.sub_contains hoCur_c hE30).2
        have h2 : (sl0Hi : ℝ) / (S : ℝ) ≤ (r.sR : ℝ) / (ob2K : ℝ) := by
          rw [← hpt_eq r.sR]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hsl0Hi_le_sR) hSR.le
        exact h1.trans h2
      have hleft_real : (r.sL : ℝ) / (ob2K : ℝ) ≤ o0 - ob2E0 ∨ 0 < ob2D0Real o0 ((r.sL : ℝ) / (ob2K : ℝ)) := by
        have hl := hlr.1
        dsimp [leftOk] at hl
        simp only [Bool.or_eq_true] at hl
        rcases hl with hle | hpos
        · left
          have h1 : (r.sL : ℝ) / (ob2K : ℝ) ≤ (sl0Lo : ℝ) / (S : ℝ) := by
            rw [← hpt_eq r.sL]; exact div_le_div_of_nonneg_right (by exact_mod_cast ob2Le_sound hle) hSR.le
          exact h1.trans (FixedIv.sub_contains hoCur_c hE30).1
        · right
          have hsL_ne : r.sL ≠ 0 := by
            have : (0 : ℝ) < (r.sL : ℝ) / (ob2K : ℝ) := by linarith
            intro hz; rw [hz] at this; simp at this
          have hD_eq := ob2_D0Int_eq oCur r.sL hsL_ne
          have hD_pos : (0 : ℝ) < (ob2D0Int oCur r.sL : ℝ) := by exact_mod_cast ob2Lt_sound hpos
          rw [hD_eq] at hD_pos
          have hfac : (0 : ℝ) < 800 * ((r.sL : ℝ) / (ob2K : ℝ)) ^ 4 * (ob2K : ℝ) ^ 8 := by positivity
          exact (mul_pos_iff_of_pos_left hfac).mp hD_pos
      have hright_real : min 4 (o0 + ob2E0) ≤ (r.sR : ℝ) / (ob2K : ℝ) ∨ ob2D0Real o0 ((r.sR : ℝ) / (ob2K : ℝ)) ≤ 0 := by
        have hr := hlr.2
        dsimp [rightOk] at hr
        simp only [Bool.or_eq_true] at hr
        rcases hr with hge | hneg
        · left
          have h1 : min 4 (o0 + ob2E0) ≤ (sh0Hi : ℝ) / (S : ℝ) := by
            dsimp [sh0Hi]; rw [ob2Min_eq]
            rw [show ((min (4 * S) (FixedIv.add oIv ob2E30).hi : Int) : ℝ) / (S : ℝ) =
                min (4 : ℝ) (((FixedIv.add oIv ob2E30).hi : ℝ) / (S : ℝ)) by
                  push_cast; rw [ob2_min_div_pos hSR]; congr 1; field_simp [hSR.ne']]
            exact min_le_min le_rfl (FixedIv.add_contains hoCur_c hE30).2
          have h2 : (sh0Hi : ℝ) / (S : ℝ) ≤ (r.sR : ℝ) / (ob2K : ℝ) := by
            rw [← hpt_eq r.sR]; exact div_le_div_of_nonneg_right (by exact_mod_cast ob2Le_sound hge) hSR.le
          exact h1.trans h2
        · right
          have hsR_ne : r.sR ≠ 0 := by
            have : (0 : ℝ) < (r.sR : ℝ) / (ob2K : ℝ) := by linarith
            intro hz; rw [hz] at this; simp at this
          have hD_eq := ob2_D0Int_eq oCur r.sR hsR_ne
          have hD_le : (ob2D0Int oCur r.sR : ℝ) ≤ 0 := by exact_mod_cast ob2Le_sound hneg
          rw [hD_eq] at hD_le
          have hfac : (0 : ℝ) < 800 * ((r.sR : ℝ) / (ob2K : ℝ)) ^ 4 * (ob2K : ℝ) ^ 8 := by positivity
          exact nonpos_of_mul_nonpos_right hD_le hfac
      obtain ⟨t, htL, htR, hF0_le⟩ := ob2_F0_le_of_bracket
        ho0_ge_start (ho1.trans ho2) hsL_ge3R hsL_le_sR_R hsR_le4R
        hsL_le_sh0 hsR_ge_sl0 hleft_real hright_real hs1 hs2
      -- Now bound `ob2F0Real o0 t` via `r.acHi`, `r.vLo`, `r.vHi`, and `fCap`:
      have ht_c : sIv.Contains t := by
        constructor
        · change ((r.sL * ob2Shift : Int) : ℝ) / (S : ℝ) ≤ t; rw [hpt_eq r.sL]; exact htL
        · change t ≤ ((r.sR * ob2Shift : Int) : ℝ) / (S : ℝ); rw [hpt_eq r.sR]; exact htR
      have ha_c : aIv.Contains (ob2AReal t) := ob2AMono_contains ht_c (by
        change 0 < r.sL * ob2Shift; omega)
      have hac_le : Real.arccos (ob2AReal t) ≤ (r.acHi : ℝ) / (ob2K : ℝ) := by
        rw [← hpt_eq r.acHi]
        exact ob2CertAcosHi_sound hcertA ha_c.1
      have homa2_c : oma2.Contains (1 - (ob2AReal t) ^ 2) :=
        FixedIv.sub_contains h1 (FixedIv.sq_contains ha_c)
      have hv_c : (ob2Seg r.vLo r.vHi).Contains (Real.sqrt (1 - (ob2AReal t) ^ 2)) := by
        have hlo_sq : (vLoS : ℝ) * (vLoS : ℝ) ≤ (oma2.lo : ℝ) * (S : ℝ) := by
          exact_mod_cast ob2Le_sound hvok.1
        have hhi_sq : (oma2.hi : ℝ) * (S : ℝ) ≤ (vHiS : ℝ) * (vHiS : ℝ) := by
          exact_mod_cast ob2Le_sound hvok.2
        have hsh_nn : (0 : Int) ≤ ob2Shift := by decide
        have hvLo_nnR : (0 : ℝ) ≤ (vLoS : ℝ) / (S : ℝ) :=
          div_nonneg (by exact_mod_cast mul_nonneg hvLo_nn hsh_nn) hSR.le
        have hvHi_nnR : (0 : ℝ) ≤ (vHiS : ℝ) / (S : ℝ) :=
          div_nonneg (by exact_mod_cast mul_nonneg (hvLo_nn.trans hvLo_le_vHi) hsh_nn) hSR.le
        have hlo2 : ((vLoS : ℝ) / (S : ℝ)) ^ 2 ≤ 1 - (ob2AReal t) ^ 2 := by
          have h1' : ((vLoS : ℝ) / (S : ℝ)) ^ 2 ≤ (oma2.lo : ℝ) / (S : ℝ) := by
            rw [div_pow, div_le_div_iff₀ (pow_pos hSR 2) hSR, _root_.sq, _root_.sq]
            have := mul_le_mul_of_nonneg_right hlo_sq hSR.le
            simpa [mul_assoc] using this
          exact h1'.trans homa2_c.1
        have hhi2 : 1 - (ob2AReal t) ^ 2 ≤ ((vHiS : ℝ) / (S : ℝ)) ^ 2 := by
          have h1' : (oma2.hi : ℝ) / (S : ℝ) ≤ ((vHiS : ℝ) / (S : ℝ)) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ hSR (pow_pos hSR 2), _root_.sq, _root_.sq]
            have := mul_le_mul_of_nonneg_right hhi_sq hSR.le
            simpa [mul_assoc] using this
          exact homa2_c.2.trans h1'
        constructor
        · change (vLoS : ℝ) / (S : ℝ) ≤ _
          rw [← Real.sqrt_sq hvLo_nnR]
          exact Real.sqrt_le_sqrt hlo2
        · change _ ≤ (vHiS : ℝ) / (S : ℝ)
          rw [← Real.sqrt_sq hvHi_nnR]
          exact Real.sqrt_le_sqrt hhi2
      have hP0_c : (FixedIv.add (FixedIv.mul ob2B (FixedIv.sub oIv sIv))
          (FixedIv.mul ob2C (FixedIv.mul aIv (FixedIv.sq (FixedIv.sub oIv sIv))))).Contains
          (ob2P0Real o0 t) :=
        FixedIv.add_contains (FixedIv.mul_contains hB (FixedIv.sub_contains hoCur_c ht_c))
          (FixedIv.mul_contains hC (FixedIv.mul_contains ha_c (FixedIv.sq_contains (FixedIv.sub_contains hoCur_c ht_c))))
      have hvp_c := FixedIv.mul_contains hv_c hP0_c
      have hF0_le_hi : ob2F0Real o0 t ≤
          ((FixedIv.add (ob2Pt r.acHi) (FixedIv.mul (ob2Seg r.vLo r.vHi)
            (FixedIv.add (FixedIv.mul ob2B (FixedIv.sub oIv sIv))
              (FixedIv.mul ob2C (FixedIv.mul aIv (FixedIv.sq (FixedIv.sub oIv sIv))))))).hi : ℝ) / (S : ℝ) := by
        have h1 : ob2F0Real o0 t ≤ (r.acHi : ℝ) / (ob2K : ℝ) + Real.sqrt (1 - (ob2AReal t) ^ 2) * ob2P0Real o0 t := by
          unfold ob2F0Real; linarith
        have hacPt : (ob2Pt r.acHi).Contains ((r.acHi : ℝ) / (ob2K : ℝ)) := by
          dsimp [ob2Pt]; constructor <;> rw [hpt_eq r.acHi]
        exact h1.trans (FixedIv.add_contains hacPt hvp_c).2
      have hfHi_le_fCap : ((FixedIv.add (ob2Pt r.acHi) (FixedIv.mul (ob2Seg r.vLo r.vHi)
            (FixedIv.add (FixedIv.mul ob2B (FixedIv.sub oIv sIv))
              (FixedIv.mul ob2C (FixedIv.mul aIv (FixedIv.sq (FixedIv.sub oIv sIv))))))).hi : ℝ) / (S : ℝ) ≤
          (ob2Min (2 * (ob2CsLo - (FixedIv.mul ob2P (ob2Pt r.betaHi)).hi))
            (ob2CmLo - (FixedIv.mul ob2P (ob2Pt r.betaHi)).hi) : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ob2Le_sound hok.1) hSR.le
      have hbu_ge : (26 / 5 : ℝ) * ob2BetaReal Q0 o ≤ ((FixedIv.mul ob2P (ob2Pt r.betaHi)).hi : ℝ) / (S : ℝ) := by
        have hbPt : (ob2Pt r.betaHi).Contains ((r.betaHi : ℝ) / (ob2K : ℝ)) := by
          dsimp [ob2Pt]; constructor <;> rw [hpt_eq r.betaHi]
        have hmul := (FixedIv.mul_contains hP hbPt).2
        linarith
      have hcs_le : (ob2CsLo : ℝ) / (S : ℝ) ≤ 587 / 500 := by
        rw [hcs.2.2.2.2.2.2.2.1]
        have h := (FixedIv.ofFrac_contains (num := 587) (den := 500) (by decide)).1
        push_cast at h; exact h
      have hcm_le : (ob2CmLo : ℝ) / (S : ℝ) ≤ 667 / 500 := by
        rw [hcs.2.2.2.2.2.2.2.2.1]
        have h := (FixedIv.ofFrac_contains (num := 667) (den := 500) (by decide)).1
        push_cast at h; exact h
      have hF_le_cap : ob2FReal o0 s y ≤
          min (2 * ((ob2CsLo : ℝ) / (S : ℝ) - ((FixedIv.mul ob2P (ob2Pt r.betaHi)).hi : ℝ) / (S : ℝ)))
              ((ob2CmLo : ℝ) / (S : ℝ) - ((FixedIv.mul ob2P (ob2Pt r.betaHi)).hi : ℝ) / (S : ℝ)) := by
        have hmin_eq : (ob2Min (2 * (ob2CsLo - (FixedIv.mul ob2P (ob2Pt r.betaHi)).hi))
            (ob2CmLo - (FixedIv.mul ob2P (ob2Pt r.betaHi)).hi) : ℝ) / (S : ℝ) =
            min (2 * ((ob2CsLo : ℝ) / (S : ℝ) - ((FixedIv.mul ob2P (ob2Pt r.betaHi)).hi : ℝ) / (S : ℝ)))
                ((ob2CmLo : ℝ) / (S : ℝ) - ((FixedIv.mul ob2P (ob2Pt r.betaHi)).hi : ℝ) / (S : ℝ)) := by
          rw [ob2Min_eq]; push_cast; rw [ob2_min_div_pos hSR]; congr 1 <;> ring
        rw [← hmin_eq]
        exact (hF_le_F0.trans hF0_le).trans (hF0_le_hi.trans hfHi_le_fCap)
      constructor
      · have h1 := hF_le_cap.trans (min_le_left _ _); linarith
      · have h2 := hF_le_cap.trans (min_le_right _ _); linarith
    · exact ih r.oHi o hok.2 (le_trans hstart hoCur_lt_oHi.le) hNext.le ho2

/-- Master continuous `OB2` envelope theorem on `[M0, 4 + ob2E0]`. -/
private theorem ob2_continuous_envelope {o : ℝ} (ho1 : M0 ≤ o) (ho2 : o ≤ 4 + ob2E0) :
    ∃ o0 : ℝ, (ob2StartK * ob2Shift : ℝ) / (S : ℝ) ≤ o0 ∧ o0 ≤ o ∧
      ∀ (s y : ℝ), o0 - ob2E0 ≤ s → s ≤ min 4 (o0 + ob2E0) →
        (o0 - s) ^ 2 ≤ y → y ≤ ob2E0 ^ 2 →
        (1 / 2) * ob2FReal o0 s y + (26 / 5) * ob2BetaReal Q0 o ≤ 587 / 500 ∧
        ob2FReal o0 s y + (26 / 5) * ob2BetaReal Q0 o ≤ 667 / 500 := by
  have hcs := ob2_consts_spec
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hKpos : (0 : ℝ) < (ob2K : ℝ) := by dsimp [ob2K]; norm_num
  have hKS : (ob2K : ℝ) * (ob2Shift : ℝ) = (S : ℝ) := by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho_lo : (ob2StartK : ℝ) / (ob2K : ℝ) ≤ o := by
    have h1 : (ob2StartK : ℝ) / (ob2K : ℝ) = ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) := by
      push_cast; rw [← hKS]; field_simp [hKpos.ne', (show (ob2Shift : ℝ) ≠ 0 by dsimp [ob2Shift]; norm_num)]
    rw [h1]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hSR.le).trans
      (m30Iv_contains.1.trans ho1)
  have ho_hi : o ≤ (ob2EndHi : ℝ) / (S : ℝ) := by
    rw [hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h9 := FixedIv.sub_contains (by simpa using FixedIv.ofInt_contains 9) q30Iv_contains
    rw [show (9 : ℝ) - Q0 = 4 + ob2E0 by unfold ob2E0; ring] at h9
    exact ho2.trans h9.2
  exact ob2CheckRows_sound ob2StartK ob2Table o ob2_table_ok le_rfl ho_lo ho_hi

/-! #### Part 3B: Positive-Density Antiderivative & Finite-Partition Circle Inequality -/

noncomputable def ob2G (x θ : ℝ) : ℝ :=
  θ + (-253 / 100) * x * Real.sin θ + (163 / 200) * x ^ 2 * Real.sin (2 * θ)

private theorem ob2G_add_twoPi (x θ : ℝ) :
    ob2G x (θ + 2 * Real.pi) = ob2G x θ + 2 * Real.pi := by
  unfold ob2G
  have h1 : Real.sin (θ + 2 * Real.pi) = Real.sin θ := Real.sin_add_two_pi θ
  have h2 : Real.sin (2 * (θ + 2 * Real.pi)) = Real.sin (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_nat_mul_two_pi (2 * θ) 2
  rw [h1, h2]; ring

private theorem ob2G_strictMono {x : ℝ} (hx : |x| ≤ ob2E0) : StrictMono (ob2G x) := by
  apply strictMono_of_deriv_pos
  intro θ
  have h1 := hasDerivAt_id' θ
  have h2 := (Real.hasDerivAt_sin θ).const_mul ((-253 / 100 : ℝ) * x)
  have h3 : HasDerivAt (fun t => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ := by
    have hmul : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      have h := (hasDerivAt_id' θ).const_mul (2 : ℝ); convert h using 1; ring
    exact (Real.hasDerivAt_sin (2 * θ)).comp θ hmul
  have h4 := h3.const_mul ((163 / 200 : ℝ) * x ^ 2)
  have hd : HasDerivAt (ob2G x)
      (1 + (-253 / 100) * x * Real.cos θ + (163 / 100) * x ^ 2 * Real.cos (2 * θ)) θ := by
    have hsum : HasDerivAt (ob2G x)
        (1 + (-253 / 100 : ℝ) * x * Real.cos θ + (163 / 200 : ℝ) * x ^ 2 * (Real.cos (2 * θ) * 2)) θ :=
      (h1.fun_add h2).fun_add h4
    convert hsum using 1; ring
  rw [hd.deriv]
  have hE0 := ob2E0_bounds
  have hx2 : x ^ 2 ≤ ob2E0 ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
  have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
  rw [hcos2]
  -- Complete the square: (1 - c x^2 - b^2/(8c)) + 2c (x cos θ + b/(4c))^2 > 0
  have hsq : 0 ≤ (x * Real.cos θ - 253 / 652) ^ 2 := sq_nonneg _
  nlinarith

private theorem ob2G_arc_eq {x o s φ : ℝ}
    (_hs0 : 0 < s) (ha1 : -1 ≤ ob2AReal s) (ha2 : ob2AReal s ≤ 1)
    (hcos : x * Real.cos φ = (o ^ 2 - x ^ 2 - s ^ 2) / (2 * s)) :
    ob2G x (φ + Real.arccos (ob2AReal s)) - ob2G x (φ - Real.arccos (ob2AReal s)) =
      2 * ob2FReal o s (x ^ 2) := by
  set δ := Real.arccos (ob2AReal s)
  have hsin_diff : Real.sin (φ + δ) - Real.sin (φ - δ) = 2 * Real.cos φ * Real.sin δ := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hsin2_diff : Real.sin (2 * (φ + δ)) - Real.sin (2 * (φ - δ)) =
      4 * Real.cos (2 * φ) * Real.sin δ * Real.cos δ := by
    have h1 : 2 * (φ + δ) = 2 * φ + 2 * δ := by ring
    have h2 : 2 * (φ - δ) = 2 * φ - 2 * δ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Real.sin_two_mul δ]; ring
  have hcos_δ : Real.cos δ = ob2AReal s := Real.cos_arccos ha1 ha2
  have hsin_δ : Real.sin δ = Real.sqrt (1 - (ob2AReal s) ^ 2) := Real.sin_arccos (ob2AReal s)
  have hcos2 : x ^ 2 * Real.cos (2 * φ) = 2 * (x * Real.cos φ) ^ 2 - x ^ 2 := by
    rw [Real.cos_two_mul]; ring
  unfold ob2G ob2FReal ob2PReal
  dsimp only
  have h1 : (φ + δ + (-253 / 100) * x * Real.sin (φ + δ) + (163 / 200) * x ^ 2 * Real.sin (2 * (φ + δ))) -
      (φ - δ + (-253 / 100) * x * Real.sin (φ - δ) + (163 / 200) * x ^ 2 * Real.sin (2 * (φ - δ))) =
      2 * δ + (-253 / 100) * x * (Real.sin (φ + δ) - Real.sin (φ - δ)) +
        (163 / 200) * x ^ 2 * (Real.sin (2 * (φ + δ)) - Real.sin (2 * (φ - δ))) := by ring
  rw [h1, hsin_diff, hsin2_diff, hcos_δ, hsin_δ]
  have h2 : (-253 / 100) * x * (2 * Real.cos φ * Real.sqrt (1 - (ob2AReal s) ^ 2)) =
      2 * (Real.sqrt (1 - (ob2AReal s) ^ 2) * ((-253 / 100) * (x * Real.cos φ))) := by ring
  have h3 : (163 / 200) * x ^ 2 * (4 * Real.cos (2 * φ) * Real.sqrt (1 - (ob2AReal s) ^ 2) * ob2AReal s) =
      2 * (Real.sqrt (1 - (ob2AReal s) ^ 2) * ((163 / 100) * ob2AReal s * (x ^ 2 * Real.cos (2 * φ)))) := by ring
  rw [h2, h3, hcos2, hcos]
  ring

private theorem sum_adjacent_sub (g : ℝ → ℝ) :
    ∀ (L : List ℝ) (hL : L.length ≥ 1),
      (∑ j : Fin (L.length - 1),
        (g (L.get ⟨j.val + 1, by omega⟩) - g (L.get ⟨j.val, by omega⟩))) =
        g (L.get ⟨L.length - 1, by omega⟩) - g (L.get ⟨0, by omega⟩) := by
  intro L
  induction L with
  | nil => intro h; simp at h
  | cons a tl ih =>
    intro _
    cases tl with
    | nil => simp
    | cons b tl' =>
      have ih' := ih (by simp)
      have h0 : g ((a :: b :: tl').get ⟨1, by simp⟩) - g ((a :: b :: tl').get ⟨0, by simp⟩) =
          g b - g a := rfl
      have htail :
          (∑ j : Fin ((b :: tl').length - 1),
            (g ((a :: b :: tl').get ⟨j.val + 1 + 1, by simp⟩) -
             g ((a :: b :: tl').get ⟨j.val + 1, by simp⟩))) =
          g ((b :: tl').get ⟨(b :: tl').length - 1, by simp⟩) -
          g ((b :: tl').get ⟨0, by simp⟩) := ih'
      have hcast :
          (∑ j : Fin ((a :: b :: tl').length - 1),
            (g ((a :: b :: tl').get ⟨j.val + 1, by omega⟩) -
             g ((a :: b :: tl').get ⟨j.val, by omega⟩))) =
          (g ((a :: b :: tl').get ⟨1, by simp⟩) - g ((a :: b :: tl').get ⟨0, by simp⟩)) +
          (∑ j : Fin ((b :: tl').length - 1),
            (g ((a :: b :: tl').get ⟨j.val + 1 + 1, by simp⟩) -
             g ((a :: b :: tl').get ⟨j.val + 1, by simp⟩))) := by
        let f : Fin ((b :: tl').length - 1 + 1) → ℝ := fun j =>
          g ((a :: b :: tl').get ⟨j.val + 1, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩) -
          g ((a :: b :: tl').get ⟨j.val, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩)
        simpa [f] using Fin.sum_univ_succ f
      rw [hcast, h0, htail]
      simp only [List.get_eq_getElem, List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
        List.getElem_cons_zero]
      ring

private theorem sum_adjacent_filter_le {g : ℝ → ℝ} (hg : Monotone g) :
    ∀ (L : List ℝ) (a b : ℝ),
      L.Pairwise (· ≤ ·) → a ≤ b →
      (∑ j : Fin (L.length - 1),
        if a ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b
        then g (L.get ⟨j.val + 1, by omega⟩) - g (L.get ⟨j.val, by omega⟩)
        else 0) ≤ g b - g a := by
  intro L
  induction L with
  | nil => intro a b _ hab; simp [sub_nonneg.mpr (hg hab)]
  | cons x tl ih =>
    intro a b hpw hab
    cases tl with
    | nil => simp [sub_nonneg.mpr (hg hab)]
    | cons y tl' =>
      have hxy : x ≤ y := List.rel_of_pairwise_cons hpw (by simp)
      have hpw_tl : (y :: tl').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).2
      have hsum_split :
          (∑ j : Fin ((x :: y :: tl').length - 1),
            if a ≤ (x :: y :: tl').get ⟨j.val, by omega⟩ ∧
              (x :: y :: tl').get ⟨j.val + 1, by omega⟩ ≤ b
            then g ((x :: y :: tl').get ⟨j.val + 1, by omega⟩) -
                 g ((x :: y :: tl').get ⟨j.val, by omega⟩)
            else 0) =
          (if a ≤ x ∧ y ≤ b then g y - g x else 0) +
          (∑ j : Fin ((y :: tl').length - 1),
            if a ≤ (y :: tl').get ⟨j.val, by omega⟩ ∧
              (y :: tl').get ⟨j.val + 1, by omega⟩ ≤ b
            then g ((y :: tl').get ⟨j.val + 1, by omega⟩) -
                 g ((y :: tl').get ⟨j.val, by omega⟩)
            else 0) := by
        let f : Fin ((y :: tl').length - 1 + 1) → ℝ := fun j =>
          if a ≤ (x :: y :: tl').get ⟨j.val, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩ ∧
            (x :: y :: tl').get ⟨j.val + 1, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩ ≤ b
          then g ((x :: y :: tl').get ⟨j.val + 1, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩) -
               g ((x :: y :: tl').get ⟨j.val, by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega⟩)
          else 0
        have h1 : (∑ j : Fin ((y :: tl').length - 1 + 1), f j) =
            f 0 + ∑ j : Fin ((y :: tl').length - 1), f j.succ := Fin.sum_univ_succ f
        exact h1
      rw [hsum_split]
      by_cases h0 : a ≤ x ∧ y ≤ b
      · simp only [h0, and_self, ↓reduceIte]
        have htl_eq :
            (∑ j : Fin ((y :: tl').length - 1),
              if a ≤ (y :: tl').get ⟨j.val, by omega⟩ ∧
                (y :: tl').get ⟨j.val + 1, by omega⟩ ≤ b
              then g ((y :: tl').get ⟨j.val + 1, by omega⟩) -
                   g ((y :: tl').get ⟨j.val, by omega⟩)
              else 0) =
            (∑ j : Fin ((y :: tl').length - 1),
              if y ≤ (y :: tl').get ⟨j.val, by omega⟩ ∧
                (y :: tl').get ⟨j.val + 1, by omega⟩ ≤ b
              then g ((y :: tl').get ⟨j.val + 1, by omega⟩) -
                   g ((y :: tl').get ⟨j.val, by omega⟩)
              else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          have hy_le : y ≤ (y :: tl').get ⟨j.val, by omega⟩ := by
            rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
            · simp [hj0]
            · exact List.rel_of_pairwise_cons hpw_tl (by
                have hjlt : j.val - 1 < tl'.length := by have := j.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this; omega
                have hmem : tl'[j.val - 1]'hjlt ∈ tl' := List.getElem_mem hjlt
                have heq : (y :: tl').get ⟨j.val, by omega⟩ = tl'[j.val - 1]'hjlt := by
                  simp only [List.get_eq_getElem]
                  have hidx : j.val = (j.val - 1) + 1 := by omega
                  grind
                rw [heq]; exact hmem)
          have ha_le : a ≤ (y :: tl').get ⟨j.val, by omega⟩ := h0.1.trans (hxy.trans hy_le)
          simp only [hy_le, ha_le, true_and]
        rw [htl_eq]
        have hrec := ih y b hpw_tl h0.2
        linarith [hg h0.1]
      · simp only [h0, ↓reduceIte, zero_add]
        exact ih a b hpw_tl hab

private theorem ob2_circle_density_sum {ι : Type*} [Fintype ι]
    {x : ℝ} (hx : |x| ≤ ob2E0)
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (cov : ι → ℝ → Prop)
    (Fcap : ι → ℝ) (hFnn : ∀ k, 0 ≤ Fcap k)
    (harc : ∀ k, (∀ θ : ℝ, ¬ cov k θ) ∨
      ∃ φ δ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ 0 ≤ δ ∧ δ < Real.pi / 2 ∧
        (∀ θ : ℝ, cov k θ → ∃ m : ℤ, |θ - φ - m * (2 * Real.pi)| ≤ δ) ∧
        ob2G x (φ + δ) - ob2G x (φ - δ) = 2 * Fcap k)
    (hcover : ∀ θ : ℝ, 1 ≤ ∑ k ∈ Finset.univ.filter (fun k => cov k θ), w k) :
    Real.pi ≤ ∑ k : ι, w k * Fcap k := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg_mono : Monotone (ob2G x) := (ob2G_strictMono hx).monotone
  -- For each `k: ι`, assign two interior-disjoint closed subintervals `[a1 k, b1 k]` and `[a2 k, b2 k]`
  -- inside `[0, 2π]` covering `{θ ∈ (0, 2π) | cov k θ}` with total `ob2G x` increment `≤ 2 * Fcap k`.
  have hdecomp : ∀ k : ι, ∃ a1 b1 a2 b2 : ℝ,
      0 ≤ a1 ∧ a1 ≤ b1 ∧ b1 ≤ 2 * Real.pi ∧
      0 ≤ a2 ∧ a2 ≤ b2 ∧ b2 ≤ 2 * Real.pi ∧
      (∀ θ : ℝ, 0 < θ → θ < 2 * Real.pi → cov k θ →
        (a1 ≤ θ ∧ θ ≤ b1) ∨ (a2 ≤ θ ∧ θ ≤ b2)) ∧
      (b1 ≤ a2 ∨ b2 ≤ a1) ∧
      (ob2G x b1 - ob2G x a1) + (ob2G x b2 - ob2G x a2) ≤ 2 * Fcap k := by
    intro k
    rcases harc k with hnone | ⟨φ, δ, hφ0, hφ2, hδ0, hδpi, hcovk, hGk⟩
    · refine ⟨0, 0, 0, 0, le_rfl, le_rfl, by linarith, le_rfl, le_rfl, by linarith,
        fun θ _ _ hc => False.elim (hnone θ hc), Or.inl le_rfl, ?_⟩
      linarith [hFnn k]
    · by_cases hL : φ - δ < 0
      · -- Wraps below 0: `[0, φ + δ]` and `[φ - δ + 2π, 2π]`
        have hph2 : φ + δ < 2 * Real.pi := by linarith
        have hwr_le : φ + δ ≤ φ - δ + 2 * Real.pi := by linarith
        refine ⟨0, φ + δ, φ - δ + 2 * Real.pi, 2 * Real.pi,
          le_rfl, by linarith, by linarith, by linarith, by linarith, le_rfl, ?_, Or.inl hwr_le, ?_⟩
        · intro θ hθ0 hθ2 hc
          obtain ⟨m, hm⟩ := hcovk θ hc
          have habs := abs_le.mp hm
          have hm_ge : 0 ≤ m := by
            by_contra hlt; push Not at hlt
            have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
            nlinarith
          have hm_le : m ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
            nlinarith
          rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
          · left; simp at habs; exact ⟨hθ0.le, by linarith⟩
          · right; simp at habs; exact ⟨by linarith, hθ2.le⟩
        · have h1 := ob2G_add_twoPi x (φ - δ)
          have h2 := ob2G_add_twoPi x 0
          rw [zero_add] at h2
          linarith
      · push Not at hL
        by_cases hR : 2 * Real.pi < φ + δ
        · -- Wraps above 2π: `[0, φ + δ - 2π]` and `[φ - δ, 2π]`
          have hwr_le : φ + δ - 2 * Real.pi ≤ φ - δ := by linarith
          refine ⟨0, φ + δ - 2 * Real.pi, φ - δ, 2 * Real.pi,
            le_rfl, by linarith, by linarith, hL, by linarith, le_rfl, ?_, Or.inl hwr_le, ?_⟩
          · intro θ hθ0 hθ2 hc
            obtain ⟨m, hm⟩ := hcovk θ hc
            have habs := abs_le.mp hm
            have hm_ge : -1 ≤ m := by
              by_contra hlt; push Not at hlt
              have hm2 : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
              nlinarith
            have hm_le : m ≤ 0 := by
              by_contra hgt; push Not at hgt
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
              nlinarith
            rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
            · right; simp at habs; exact ⟨by linarith, hθ2.le⟩
            · left; simp at habs; exact ⟨hθ0.le, by linarith⟩
          · have h1 := ob2G_add_twoPi x (φ + δ - 2 * Real.pi)
            rw [sub_add_cancel] at h1
            have h2 := ob2G_add_twoPi x 0
            rw [zero_add] at h2
            linarith
        · push Not at hR
          -- Lies completely inside `[0, 2π]`.
          refine ⟨φ - δ, φ + δ, 0, 0, hL, by linarith, hR, le_rfl, le_rfl, by linarith,
            ?_, Or.inr hL, by linarith⟩
          intro θ hθ0 hθ2 hc
          obtain ⟨m, hm⟩ := hcovk θ hc
          have habs := abs_le.mp hm
          have hm0 : m = 0 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hneg | hpos
            · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
              nlinarith
            · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
              nlinarith
          subst hm0; simp at habs
          left; exact ⟨by linarith, by linarith⟩
  choose a1 b1 a2 b2 ha10 hab1 hb1p ha20 hab2 hb2p hcov_int hdisj hG_le using hdecomp
  -- Build finite partition `P ⊆ [0, 2π]` containing `0`, `2π`, and all endpoints `a1 k, b1 k, a2 k, b2 k`:
  let P : Finset ℝ :=
    insert (0 : ℝ) (insert (2 * Real.pi)
      (Finset.univ.biUnion fun k : ι => ({a1 k, b1 k, a2 k, b2 k} : Finset ℝ)))
  have h0P : (0 : ℝ) ∈ P := Finset.mem_insert_self _ _
  have h2P : 2 * Real.pi ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_sub : ∀ p ∈ P, 0 ≤ p ∧ p ≤ 2 * Real.pi := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | ⟨k, rfl | rfl | rfl | rfl⟩
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨ha10 k, (hab1 k).trans (hb1p k)⟩
    · exact ⟨(ha10 k).trans (hab1 k), hb1p k⟩
    · exact ⟨ha20 k, (hab2 k).trans (hb2p k)⟩
    · exact ⟨(ha20 k).trans (hab2 k), hb2p k⟩
  let L : List ℝ := P.sort (· ≤ ·)
  have hL_pw_lt : L.Pairwise (· < ·) := by
    have hpw := Finset.pairwise_sort P (· ≤ ·)
    have hnd := Finset.sort_nodup P (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h => absurd (List.Nodup.getElem_inj_iff hnd |>.mp h) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne)
  have hL_pw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort P (· ≤ ·)
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ P := fun p => Finset.mem_sort (· ≤ ·)
  have hL_len : 2 ≤ L.length := by
    have hcard : 2 ≤ P.card := by
      have hsub : ({(0 : ℝ), 2 * Real.pi} : Finset ℝ) ⊆ P := by
        intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
      have hne : (0 : ℝ) ≠ 2 * Real.pi := by linarith
      calc 2 = ({(0 : ℝ), 2 * Real.pi} : Finset ℝ).card := by rw [Finset.card_pair hne]
        _ ≤ P.card := Finset.card_le_card hsub
    simpa [L] using hcard
  have hL_first : L.get ⟨0, by omega⟩ = 0 := by
    have hle0 : L.get ⟨0, by omega⟩ ≤ 0 := by
      have h0L : (0 : ℝ) ∈ L := (hL_mem 0).mpr h0P
      obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h0L
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · exact le_of_eq hgi
      · exact le_of_lt (hgi ▸ List.pairwise_iff_getElem.mp hL_pw_lt 0 i (by omega) hi hip)
    have hge0 : 0 ≤ L.get ⟨0, by omega⟩ := (hP_sub _ ((hL_mem _).mp (List.get_mem L _))).1
    linarith
  have hL_last : L.get ⟨L.length - 1, by omega⟩ = 2 * Real.pi := by
    have hge2 : 2 * Real.pi ≤ L.get ⟨L.length - 1, by omega⟩ := by
      have h2L : 2 * Real.pi ∈ L := (hL_mem _).mpr h2P
      obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem h2L
      rcases lt_or_eq_of_le (show i ≤ L.length - 1 by omega) with hilt | rfl
      · exact le_of_lt (hgi ▸ List.pairwise_iff_getElem.mp hL_pw_lt i (L.length - 1) hi (by omega) hilt)
      · exact le_of_eq hgi.symm
    have hle2 : L.get ⟨L.length - 1, by omega⟩ ≤ 2 * Real.pi :=
      (hP_sub _ ((hL_mem _).mp (List.get_mem L _))).2
    linarith
  -- Key no-interior-point property: no `p ∈ P` lies strictly inside `(L[j], L[j+1])`:
  have hno_mid : ∀ (j : Fin (L.length - 1)) (p : ℝ), p ∈ P →
      p ≤ L.get ⟨j.val, by omega⟩ ∨ L.get ⟨j.val + 1, by omega⟩ ≤ p := by
    intro j p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hL_mem p).mpr hp)
    rcases le_or_gt i j.val with hij | hij
    · left
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_pw_lt i j.val hi (by omega) hlt)
    · right
      have hge : j.val + 1 ≤ i := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_pw_lt (j.val + 1) i (by omega) hi hlt)
  -- Per subinterval `[L[j], L[j+1]]`, evaluate coverage at midpoint `m_j`:
  have hstep_le : ∀ j : Fin (L.length - 1),
      ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) ≤
        ∑ k : ι, w k *
          ((if a1 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b1 k
            then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0) +
           (if a2 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b2 k
            then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0)) := by
    intro j
    set tL := L.get ⟨j.val, by omega⟩
    set tR := L.get ⟨j.val + 1, by omega⟩
    have htLR : tL < tR := List.pairwise_iff_getElem.mp hL_pw_lt j.val (j.val + 1) (by omega) (by omega) (by omega)
    have hΔ0 : 0 ≤ ob2G x tR - ob2G x tL := sub_nonneg.mpr (hg_mono htLR.le)
    set mj := (tL + tR) / 2
    have hmj_gt0 : 0 < mj := by
      have htL0 : 0 ≤ tL := (hP_sub tL ((hL_mem tL).mp (List.get_mem L _))).1
      dsimp [mj]; linarith
    have hmj_lt2 : mj < 2 * Real.pi := by
      have htR2 : tR ≤ 2 * Real.pi := (hP_sub tR ((hL_mem tR).mp (List.get_mem L _))).2
      dsimp [mj]; linarith
    have hcov_mj := hcover mj
    have h1 : ob2G x tR - ob2G x tL ≤
        (∑ k ∈ Finset.univ.filter (fun k => cov k mj), w k) * (ob2G x tR - ob2G x tL) :=
      le_mul_of_one_le_left hΔ0 hcov_mj
    rw [Finset.sum_mul] at h1
    refine h1.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => cov k mj)]
    have hrest_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ cov k mj),
        w k * ((if a1 k ≤ tL ∧ tR ≤ b1 k then ob2G x tR - ob2G x tL else 0) +
               (if a2 k ≤ tL ∧ tR ≤ b2 k then ob2G x tR - ob2G x tL else 0)) := by
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg (hw k)
      apply add_nonneg <;> (split_ifs <;> linarith)
    have hmain :
        (∑ k ∈ Finset.univ.filter (fun k => cov k mj), w k * (ob2G x tR - ob2G x tL)) ≤
        ∑ k ∈ Finset.univ.filter (fun k => cov k mj),
          w k * ((if a1 k ≤ tL ∧ tR ≤ b1 k then ob2G x tR - ob2G x tL else 0) +
                 (if a2 k ≤ tL ∧ tR ≤ b2 k then ob2G x tR - ob2G x tL else 0)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hck : cov k mj := (Finset.mem_filter.mp hk).2
      have ha1P : a1 k ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩))
      have hb1P : b1 k ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩))
      have ha2P : a2 k ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩))
      have hb2P : b2 k ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩))
      apply mul_le_mul_of_nonneg_left _ (hw k)
      rcases hcov_int k mj hmj_gt0 hmj_lt2 hck with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have haL : a1 k ≤ tL := by
          rcases hno_mid j (a1 k) ha1P with h | h
          · exact h
          · dsimp [mj] at ha; linarith
        have hbR : tR ≤ b1 k := by
          rcases hno_mid j (b1 k) hb1P with h | h
          · dsimp [mj] at hb; linarith
          · exact h
        have h1 : (if a1 k ≤ tL ∧ tR ≤ b1 k then ob2G x tR - ob2G x tL else 0) = ob2G x tR - ob2G x tL :=
          ite_eq_left_iff.mpr fun h => False.elim (h ⟨haL, hbR⟩)
        rw [h1]
        split_ifs <;> linarith
      · have haL : a2 k ≤ tL := by
          rcases hno_mid j (a2 k) ha2P with h | h
          · exact h
          · dsimp [mj] at ha; linarith
        have hbR : tR ≤ b2 k := by
          rcases hno_mid j (b2 k) hb2P with h | h
          · dsimp [mj] at hb; linarith
          · exact h
        have h2 : (if a2 k ≤ tL ∧ tR ≤ b2 k then ob2G x tR - ob2G x tL else 0) = ob2G x tR - ob2G x tL :=
          ite_eq_left_iff.mpr fun h => False.elim (h ⟨haL, hbR⟩)
        rw [h2]
        split_ifs <;> linarith
    linarith
  -- Telescope over `j` and swap the finite sums:
  have htel : 2 * Real.pi =
      ∑ j : Fin (L.length - 1),
        (ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩)) := by
    rw [sum_adjacent_sub (ob2G x) L (by omega), hL_first, hL_last]
    have h2 := ob2G_add_twoPi x 0
    rw [zero_add] at h2
    linarith
  have htot : 2 * Real.pi ≤ ∑ k : ι, w k * (2 * Fcap k) := by
    rw [htel]
    calc (∑ j : Fin (L.length - 1),
            (ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩)))
        ≤ ∑ j : Fin (L.length - 1), ∑ k : ι, w k *
            ((if a1 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b1 k
              then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0) +
             (if a2 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b2 k
              then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0)) :=
          Finset.sum_le_sum fun j _ => hstep_le j
      _ = ∑ k : ι, w k *
            ((∑ j : Fin (L.length - 1),
              if a1 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b1 k
              then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0) +
             (∑ j : Fin (L.length - 1),
              if a2 k ≤ L.get ⟨j.val, by omega⟩ ∧ L.get ⟨j.val + 1, by omega⟩ ≤ b2 k
              then ob2G x (L.get ⟨j.val + 1, by omega⟩) - ob2G x (L.get ⟨j.val, by omega⟩) else 0)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ k : ι, w k * (2 * Fcap k) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (hw k)
          have h1 := sum_adjacent_filter_le hg_mono L (a1 k) (b1 k) hL_pw (hab1 k)
          have h2 := sum_adjacent_filter_le hg_mono L (a2 k) (b2 k) hL_pw (hab2 k)
          linarith [hG_le k]
  have htot' : 2 * Real.pi ≤ 2 * ∑ k : ι, w k * Fcap k := by
    rw [Finset.mul_sum]
    convert htot using 2 with k; ring
  linarith

/-! #### Part 3C: Raw `D` Geometry & Unconditional `OB2` Exclusion at `B ∈ {15, 16}` -/

private theorem ob2_unique_deep_origin_dist_le (D : RadialStrictVoronoiCover 30 radius)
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
    dsimp [t]; exact div_mul_cancel₀ rX hlen_pos.ne'
  have hx_unit : sqNorm x ≤ 1 := by rw [← length_sq x, hx_len]; nlinarith
  obtain ⟨w, hw_cov⟩ := D.covering.2 x (by simpa [inUnitDisk, sqDist, sqNorm] using hx_unit)
  have hw_dist : length (vsub (D.center w) x) ≤ D.rho := by
    unfold length
    rw [ob2_sqNorm_vsub_eq_sqDist, ob2_sqDist_comm]
    have := Real.sqrt_le_sqrt hw_cov
    rwa [Real.sqrt_sq hρpos.le] at this
  have hw_len : length (D.center w) < 1 - 3 * D.rho := by
    have htri := ob2_length_sub_le (D.center w) x
    rw [hx_len] at htri; dsimp [rX] at htri; linarith
  have hw_eq : w = v0 := by
    rcases site_trichotomy D w with hb | hs | hd
    · have hfar : 1 - D.rho ≤ length (D.center w) := boundary_center_far D.covering hb
      linarith
    · have hfar : 1 - 3 * D.rho ≤ length (D.center w) := shell_far D.covering hs
      linarith
    · exact Finset.mem_singleton.mp (hdeep_eq ▸ hd)
  subst hw_eq
  have hvsub : vsub (D.center w) x = (1 + t) • D.center w := by
    ext <;> dsimp [x, vsub, Prod.smul_mk] <;> ring
  have hdist_eq : length (vsub (D.center w) x) = length (D.center w) + rX := by
    have hsq : sqNorm ((1 + t) • D.center w) = (1 + t) ^ 2 * sqNorm (D.center w) := by
      dsimp [sqNorm, Prod.smul_mk]; ring
    rw [hvsub]
    change Real.sqrt (sqNorm ((1 + t) • D.center w)) = length (D.center w) + rX
    rw [hsq, ← length_sq (D.center w), ← mul_pow,
      Real.sqrt_sq (mul_nonneg (by linarith) (length_nonneg _))]
    have ht_mul : t * length (D.center w) = rX := by
      dsimp [t]; exact div_mul_cancel₀ rX hlen_pos.ne'
    linarith
  rw [hdist_eq] at hw_dist; dsimp [rX] at hw_dist; linarith

/-- Exiting the Voronoi cell of `v0` along ray `c_{v0} + t * ρ * u` (`|u| = 1`) hits a
Voronoi neighbor `w` of `v0` such that `sqDist (c_{v0} + ρ • u) c_w ≤ ρ^2`. -/
private theorem ob2_voronoi_ray_exit_neighbor (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (v0 : Fin D.m)
    (hv0_len : length (D.center v0) ≤ 5 * D.rho - 1)
    {u : Point} (hu : sqNorm u = 1) :
    ∃ w : Fin D.m, VoronoiAdjacent D.center v0 w ∧
      sqDist (vadd (D.center v0) (D.rho • u)) (D.center w) ≤ D.rho ^ 2 := by
  have hρpos : 0 < D.rho := rho_pos D
  have hq : D.rho < 1 / 4 := hT.1.trans upperRadius_lt_quarter
  have hcenter_inj : Function.Injective D.center := D.normalizedCover.distinct
  let p : ℝ → Point := fun t => vadd (D.center v0) ((t * D.rho) • u)
  -- Norm of `p t` is `< 1` for `t ∈ [0, 3/2]`:
  have hp_norm_lt : ∀ t : ℝ, 0 ≤ t → t ≤ 3 / 2 → sqNorm (p t) < 1 := by
    intro t ht0 ht1
    have hu_len : length u = 1 := by unfold length; rw [hu, Real.sqrt_one]
    have hcs : dot (D.center v0) u ≤ length (D.center v0) := by
      have := ob2_dot_le (D.center v0) u; rwa [hu_len, mul_one] at this
    have hsq : sqNorm (p t) = sqNorm (D.center v0) + 2 * (t * D.rho) * dot (D.center v0) u +
        (t * D.rho) ^ 2 * sqNorm u := by
      dsimp [p, sqNorm, vadd, dot, Prod.smul_mk]; ring
    rw [hsq, hu, mul_one, ← length_sq]
    have htρ : t * D.rho ≤ (3 / 2 : ℝ) * D.rho := by nlinarith
    have hle : length (D.center v0) + t * D.rho < 1 := by linarith
    have hnn : 0 ≤ length (D.center v0) + t * D.rho := add_nonneg (length_nonneg _) (by positivity)
    have hsq1 : (length (D.center v0) + t * D.rho) ^ 2 < 1 := by nlinarith
    have hmul : 2 * (t * D.rho) * dot (D.center v0) u ≤ 2 * (t * D.rho) * length (D.center v0) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    nlinarith
  -- Step 1: Some `w0 ≠ v0` covers `p 1`, i.e., `sqDist (p 1) (D.center w0) ≤ D.rho^2`.
  have hex_cov1 : ∃ w0 : Fin D.m, w0 ≠ v0 ∧ sqDist (p 1) (D.center w0) ≤ D.rho ^ 2 := by
    have hstep : ∀ n : ℕ, ∃ w : Fin D.m, w ≠ v0 ∧
        sqDist (p (1 + 1 / (2 * ((n : ℝ) + 1)))) (D.center w) ≤ D.rho ^ 2 := by
      intro n
      set tn : ℝ := 1 + 1 / (2 * ((n : ℝ) + 1))
      have htn1 : 1 < tn := by dsimp [tn]; linarith [div_pos (one_pos) (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)]
      have htn32 : tn ≤ 3 / 2 := by
        dsimp [tn]
        have h1 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hin : inUnitDisk (p tn) := by
        simpa [inUnitDisk, sqDist, sqNorm] using (hp_norm_lt tn (by linarith) htn32).le
      obtain ⟨w, hw⟩ := D.covering.2 (p tn) hin
      refine ⟨w, ?_, hw⟩
      intro heq; subst heq
      have hdist : sqDist (p tn) (D.center w) = (tn * D.rho) ^ 2 := by
        dsimp [p, sqDist, vadd, Prod.smul_mk]
        have : ((D.center w).1 + tn * D.rho * u.1 - (D.center w).1) ^ 2 +
            ((D.center w).2 + tn * D.rho * u.2 - (D.center w).2) ^ 2 =
            (tn * D.rho) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
        rw [this]; change (tn * D.rho) ^ 2 * sqNorm u = _; rw [hu, mul_one]
      rw [hdist] at hw
      have hgtρ : D.rho < tn * D.rho := by nlinarith
      nlinarith
    choose f hfne hfdist using hstep
    obtain ⟨w0, hinf⟩ := Finite.exists_infinite_fiber f
    have hne : w0 ≠ v0 := by
      obtain ⟨n, hn⟩ := hinf.nonempty
      exact hn ▸ hfne n
    refine ⟨w0, hne, ?_⟩
    by_contra! hgt
    set ε := sqDist (p 1) (D.center w0) - D.rho ^ 2
    have hε : 0 < ε := by linarith
    have hcont : ContinuousAt (fun t : ℝ => sqDist (p t) (D.center w0)) 1 := by
      dsimp [p, sqDist, vadd, Prod.smul_mk]; fun_prop
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hclose⟩ := hcont ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * δ))
    have hbdd : ¬ (f ⁻¹' {w0}).Finite := Set.infinite_coe_iff.mp hinf
    have hex_large : ∃ n ∈ f ⁻¹' {w0}, N ≤ n := by
      by_contra hno; push Not at hno
      exact hbdd ((Set.finite_lt_nat N).subset fun n hn => hno n hn)
    obtain ⟨n, hfn, hNn⟩ := hex_large
    have hfn' : f n = w0 := hfn
    have htn_close : dist (1 + 1 / (2 * ((n : ℝ) + 1))) 1 < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      have h1 : 1 / (2 * δ) < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 1 by omega))
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (show (0 : ℝ) < 2 * δ by linarith)).mp h1
      linarith
    have hcl := hclose htn_close
    rw [Real.dist_eq] at hcl
    have hle := hfn' ▸ hfdist n
    have habs := abs_lt.mp hcl
    linarith
  -- Step 2: Minimize `t_w = sqDist c_{v0} c_w / (2 * ρ * dot u (c_w - c_{v0}))` over positive-dot sites `w ≠ v0`:
  let cand : Finset (Fin D.m) :=
    Finset.univ.filter fun w => w ≠ v0 ∧ 0 < dot u (vsub (D.center w) (D.center v0))
  let tVal : Fin D.m → ℝ := fun w =>
    sqDist (D.center v0) (D.center w) / (2 * D.rho * dot u (vsub (D.center w) (D.center v0)))
  have hsq_lin : ∀ (t : ℝ) (w : Fin D.m),
      sqDist (p t) (D.center w) - sqDist (p t) (D.center v0) =
        sqDist (D.center v0) (D.center w) -
          2 * t * D.rho * dot u (vsub (D.center w) (D.center v0)) := by
    intro t w
    dsimp [p, sqDist, vadd, vsub, dot, Prod.smul_mk]
    ring
  have hsq_v0 : ∀ t : ℝ, sqDist (p t) (D.center v0) = (t * D.rho) ^ 2 := by
    intro t
    dsimp [p, sqDist, vadd, Prod.smul_mk]
    have h1 : ((D.center v0).1 + t * D.rho * u.1 - (D.center v0).1) ^ 2 +
        ((D.center v0).2 + t * D.rho * u.2 - (D.center v0).2) ^ 2 =
        (t * D.rho) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
    rw [h1]; change (t * D.rho) ^ 2 * sqNorm u = _; rw [hu, mul_one]
  obtain ⟨w0, hw0_ne, hw0_cov⟩ := hex_cov1
  have hw0_pos_dist : 0 < sqDist (D.center v0) (D.center w0) := by
    have hne : D.center v0 ≠ D.center w0 := fun h => hw0_ne (hcenter_inj h).symm
    have hnn : 0 ≤ sqDist (D.center v0) (D.center w0) := by dsimp [sqDist]; positivity
    rcases eq_or_lt_of_le hnn with heq | hpos
    · exfalso; apply hne
      dsimp [sqDist] at heq
      ext <;> nlinarith [sq_nonneg ((D.center v0).1 - (D.center w0).1),
        sq_nonneg ((D.center v0).2 - (D.center w0).2)]
    · exact hpos
  have hw0_mem : w0 ∈ cand := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_ne, ?_⟩
    have hlin := hsq_lin 1 w0
    rw [hsq_v0 1, one_mul] at hlin
    nlinarith
  have hw0_t_le1 : tVal w0 ≤ 1 := by
    dsimp [tVal]
    have hdot : 0 < dot u (vsub (D.center w0) (D.center v0)) := (Finset.mem_filter.mp hw0_mem).2.2
    rw [div_le_one (by positivity)]
    have hlin := hsq_lin 1 w0
    rw [hsq_v0 1, one_mul] at hlin
    linarith
  obtain ⟨wStar, hwStar_mem, hwStar_min⟩ := Finset.exists_min_image cand tVal ⟨w0, hw0_mem⟩
  have hwStar_ne : wStar ≠ v0 := (Finset.mem_filter.mp hwStar_mem).2.1
  have hwStar_dot : 0 < dot u (vsub (D.center wStar) (D.center v0)) := (Finset.mem_filter.mp hwStar_mem).2.2
  have hwStar_dist_pos : 0 < sqDist (D.center v0) (D.center wStar) := by
    have hne : D.center v0 ≠ D.center wStar := fun h => hwStar_ne (hcenter_inj h).symm
    have hnn : 0 ≤ sqDist (D.center v0) (D.center wStar) := by dsimp [sqDist]; positivity
    rcases eq_or_lt_of_le hnn with heq | hpos
    · exfalso; apply hne; dsimp [sqDist] at heq
      ext <;> nlinarith [sq_nonneg ((D.center v0).1 - (D.center wStar).1),
        sq_nonneg ((D.center v0).2 - (D.center wStar).2)]
    · exact hpos
  set tStar := tVal wStar
  have htStar_pos : 0 < tStar := div_pos hwStar_dist_pos (by positivity)
  have htStar_le1 : tStar ≤ 1 := (hwStar_min w0 hw0_mem).trans hw0_t_le1
  have hlin_star : sqDist (p tStar) (D.center wStar) = sqDist (p tStar) (D.center v0) := by
    have hlin := hsq_lin tStar wStar
    have hcancel : 2 * tStar * D.rho * dot u (vsub (D.center wStar) (D.center v0)) =
        sqDist (D.center v0) (D.center wStar) := by
      dsimp [tStar, tVal]
      field_simp [hρpos.ne', hwStar_dot.ne']
    linarith
  have hcell_v0 : VoronoiCell D.center v0 (p tStar) := by
    refine ⟨by simpa [inUnitDisk, sqDist, sqNorm] using (hp_norm_lt tStar htStar_pos.le (by linarith)).le, fun j => ?_⟩
    by_cases hj0 : j = v0
    · subst hj0; exact le_rfl
    · have hlin := hsq_lin tStar j
      by_cases hdot : 0 < dot u (vsub (D.center j) (D.center v0))
      · have hj_mem : j ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hdot⟩
        have hle := hwStar_min j hj_mem
        dsimp [tVal] at hle
        have hmul := (le_div_iff₀ (show 0 < 2 * D.rho * dot u (vsub (D.center j) (D.center v0)) by positivity)).mp hle
        linarith
      · push Not at hdot
        have hnn : 0 ≤ sqDist (D.center v0) (D.center j) := by dsimp [sqDist]; positivity
        have hmul_np : 2 * tStar * D.rho * dot u (vsub (D.center j) (D.center v0)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hdot
        linarith
  have hcell_wStar : VoronoiCell D.center wStar (p tStar) := by
    refine ⟨hcell_v0.1, fun j => ?_⟩
    rw [hlin_star]; exact hcell_v0.2 j
  refine ⟨wStar, ⟨hwStar_ne.symm, p tStar, hcell_v0, hcell_wStar⟩, ?_⟩
  -- `sqDist (p 1) (D.center wStar) = D.rho^2 + sqDist c_{v0} c_{wStar} * (1 - 1 / tStar) ≤ D.rho^2`.
  have hlin1 := hsq_lin 1 wStar
  rw [hsq_v0 1, one_mul] at hlin1
  have hdot_eq : 2 * D.rho * dot u (vsub (D.center wStar) (D.center v0)) =
      sqDist (D.center v0) (D.center wStar) / tStar := by
    dsimp [tStar, tVal]; field_simp [hρpos.ne', hwStar_dot.ne', hwStar_dist_pos.ne']
  have hge : sqDist (D.center v0) (D.center wStar) ≤ sqDist (D.center v0) (D.center wStar) / tStar := by
    rw [le_div_iff₀ htStar_pos]; nlinarith
  have hp1_eq : vadd (D.center v0) (D.rho • u) = p 1 := by dsimp [p]; simp
  rw [hp1_eq]
  linarith

/-- Sum of unscaled footprint half-angles over all boundary owners is at least `π`. -/
private theorem ob2_sum_footprintHalfAngle_ge_pi (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    Real.pi ≤ ∑ k : Fin D.B, footprintHalfAngle D (D.boundary.owner k) := by
  have hB4 := lemma_B4_ccw_order D hT.1
  have hsum_gap : ∑ k : Fin D.B, polarGap D k = 2 * Real.pi := by
    have h1 : ∑ k : Fin D.B, polarGap D k = ∑ k : Fin D.B, scaledPolarGap D k :=
      Finset.sum_congr rfl fun k _ => (hB4.1 k).symm
    rw [h1, hB4.2.2.2]
  have hle : ∑ k : Fin D.B, polarGap D k ≤
      ∑ k : Fin D.B, (footprintHalfAngle D (D.boundary.owner k) +
        footprintHalfAngle D (D.boundary.owner (D.boundary.next k))) :=
    Finset.sum_le_sum fun k _ => (lemma_B3_unscaled D k).2
  rw [Finset.sum_add_distrib] at hle
  have hbij : ∑ k : Fin D.B, footprintHalfAngle D (D.boundary.owner (D.boundary.next k)) =
      ∑ k : Fin D.B, footprintHalfAngle D (D.boundary.owner k) :=
    Equiv.sum_comp
      (Equiv.ofBijective D.boundary.next
        ⟨D.boundary.next_injective, Finite.surjective_of_injective D.boundary.next_injective⟩)
      (fun k => footprintHalfAngle D (D.boundary.owner k))
  rw [hbij, hsum_gap] at hle
  linarith

/-- Express `footprintHalfAngle D (D.boundary.owner k)` as `ob2BetaReal (1 / D.rho) (|c| / D.rho)`. -/
private theorem ob2_footprintHalfAngle_eq_beta (D : RadialStrictVoronoiCover 30 radius)
    (k : Fin D.B) :
    footprintHalfAngle D (D.boundary.owner k) =
      ob2BetaReal (1 / D.rho) (length (D.center (D.boundary.owner k)) / D.rho) := by
  have hρpos : 0 < D.rho := rho_pos D
  have hlen_pos : 0 < length (D.center (D.boundary.owner k)) := owner_length_pos D k
  unfold footprintHalfAngle DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle
    DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.cosine ob2BetaReal
  congr 1
  field_simp [hρpos.ne', hlen_pos.ne']
  ring

/-- Universal upper bound `footprintHalfAngle D (D.boundary.owner k) ≤ Real.arcsin (1 / Q0)`. -/
private theorem ob2_footprintHalfAngle_le_alpha0 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (k : Fin D.B) :
    footprintHalfAngle D (D.boundary.owner k) ≤ Real.arcsin (1 / Q0) := by
  rw [ob2_footprintHalfAngle_eq_beta D k]
  set Q : ℝ := 1 / D.rho
  set o : ℝ := length (D.center (D.boundary.owner k)) / D.rho
  have hρpos : 0 < D.rho := rho_pos D
  have hQ_ge : Q0 ≤ Q := by
    dsimp [Q]; unfold Q0
    exact one_div_le_one_div_of_le hρpos hT.1.le
  have hQ_gt1 : 1 < Q := lt_of_lt_of_le Q0_gt_one hQ_ge
  have ho_pos : 0 < o := div_pos (owner_length_pos D k) hρpos
  have hsq : 0 ≤ (o - Real.sqrt (Q ^ 2 - 1)) ^ 2 := sq_nonneg _
  have hsq_eq : Real.sqrt (Q ^ 2 - 1) ^ 2 = Q ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hcos_ge : Real.sqrt (Q ^ 2 - 1) / Q ≤ (Q ^ 2 + o ^ 2 - 1) / (2 * Q * o) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have hβ_le_asinQ : ob2BetaReal Q o ≤ Real.arcsin (1 / Q) := by
    unfold ob2BetaReal
    have harc_eq : Real.arcsin (1 / Q) = Real.arccos (Real.sqrt (Q ^ 2 - 1) / Q) := by
      rw [ob2_arcsin_eq_arccos_sqrt (by positivity)]
      congr 1
      have h1 : 1 - (1 / Q) ^ 2 = (Q ^ 2 - 1) / Q ^ 2 := by field_simp [(show Q ≠ 0 by linarith)]
      rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq (by linarith)]
    rw [harc_eq]
    exact Real.arccos_le_arccos hcos_ge
  have hasin_le : Real.arcsin (1 / Q) ≤ Real.arcsin (1 / Q0) :=
    Real.arcsin_le_arcsin (one_div_le_one_div_of_le Q0_pos hQ_ge)
  exact hβ_le_asinQ.trans hasin_le

/-- Exact arc `[φ - δ, φ + δ]` and density integral identity for an effective owner `Oeff`
at distance `s = length (vsub Oeff (x, 0)) ∈ (3, 4)` from `(x, 0)`. -/
private theorem ob2_owner_arc_lt4 {x o0 s : ℝ} {Oeff : Point}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ ob2E0)
    (hOeff_len : length Oeff = o0)
    (hs_eq : s = length (vsub Oeff (x, 0)))
    (hs_ge3 : 3 < s) (hs4 : s < 4) :
    0 ≤ ob2FReal o0 s (x ^ 2) ∧
    (o0 - s) ^ 2 ≤ x ^ 2 ∧
    ∃ φ δ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ 0 ≤ δ ∧ δ < Real.pi / 2 ∧
      (∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9 →
        ∃ m : ℤ, |θ - φ - m * (2 * Real.pi)| ≤ δ) ∧
      ob2G x (φ + δ) - ob2G x (φ - δ) = 2 * ob2FReal o0 s (x ^ 2) := by
  have hx_abs : |x| ≤ ob2E0 := by rw [abs_of_nonneg hx_nn]; exact hx_le
  have hs_pos : 0 < s := by linarith
  have hOeff_sq : sqNorm Oeff = o0 ^ 2 := by rw [← hOeff_len, length_sq]
  have ha_bounds : 0 < ob2AReal s ∧ ob2AReal s < 1 := by
    unfold ob2AReal
    constructor
    · exact div_pos (by nlinarith) (by linarith)
    · rw [div_lt_one (by linarith)]; nlinarith
  let cvec : ℂ := ⟨Oeff.1 - x, Oeff.2⟩
  let φraw : ℝ := Complex.arg cvec
  let φ : ℝ := if 0 ≤ φraw then φraw else φraw + 2 * Real.pi
  have hφ_range : 0 ≤ φ ∧ φ < 2 * Real.pi := by
    have harg := Complex.arg_mem_Ioc cvec
    dsimp [φ, φraw]; split_ifs with h0
    · exact ⟨h0, lt_of_le_of_lt harg.2 (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [harg.1], by linarith [not_le.mp h0]⟩
  have hnorm_c : ‖cvec‖ = s := by
    rw [Complex.norm_def, Complex.normSq_apply, hs_eq]
    unfold length; dsimp [cvec, vsub, sqNorm]; congr 1; ring
  have hcos_φ : Oeff.1 - x = s * Real.cos φ := by
    have hre := Complex.cos_arg (show cvec ≠ 0 by
      intro hz; rw [hz, norm_zero] at hnorm_c; linarith)
    have hcos_eq : Real.cos φ = Real.cos φraw := by
      dsimp [φ]; split_ifs
      · rfl
      · exact Real.cos_add_two_pi φraw
    rw [hcos_eq]; dsimp [φraw]; rw [hre, hnorm_c]
    dsimp [cvec]; field_simp [hs_pos.ne']
  have hsin_φ : Oeff.2 = s * Real.sin φ := by
    have him := Complex.sin_arg cvec
    have hsin_eq : Real.sin φ = Real.sin φraw := by
      dsimp [φ]; split_ifs
      · rfl
      · exact Real.sin_add_two_pi φraw
    rw [hsin_eq]; dsimp [φraw]; rw [him, hnorm_c]
    dsimp [cvec]; field_simp [hs_pos.ne']
  have hxcos : x * Real.cos φ = (o0 ^ 2 - x ^ 2 - s ^ 2) / (2 * s) := by
    have h1 : o0 ^ 2 = Oeff.1 ^ 2 + Oeff.2 ^ 2 := by
      dsimp only [sqNorm] at hOeff_sq; exact hOeff_sq.symm
    have h2 : Oeff.1 = x + s * Real.cos φ := by linarith
    rw [h2, hsin_φ] at h1
    have hsc := Real.sin_sq_add_cos_sq φ
    have hexp : (x + s * Real.cos φ) ^ 2 + (s * Real.sin φ) ^ 2 =
        x ^ 2 + 2 * s * (x * Real.cos φ) + s ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    rw [hexp, hsc, mul_one] at h1
    rw [eq_div_iff (show 2 * s ≠ 0 by linarith)]
    linarith
  set δ := Real.arccos (ob2AReal s)
  have hδ_range : 0 ≤ δ ∧ δ < Real.pi / 2 :=
    ⟨Real.arccos_nonneg _, by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) ha_bounds.1 ha_bounds.2.le⟩
  have hG_eq := ob2G_arc_eq hs_pos (by linarith) ha_bounds.2.le hxcos
  have hF_nn : 0 ≤ ob2FReal o0 s (x ^ 2) := by
    have hlt := (ob2G_strictMono hx_abs).monotone (show φ - δ ≤ φ + δ by linarith [hδ_range.1])
    linarith
  have hy1 : (o0 - s) ^ 2 ≤ x ^ 2 := by
    have htri1 : o0 - s ≤ x := by
      have htri := ob2_length_sub_le Oeff (x, 0)
      have hx0 : length (x, 0) = x := by
        change Real.sqrt (x ^ 2 + 0 ^ 2) = x
        rw [show x ^ 2 + 0 ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx_nn]
      rw [hOeff_len, hx0, ← hs_eq] at htri; linarith
    have htri2 : s - o0 ≤ x := by
      have htri := ob2_triangle_le Oeff (-x, 0)
      have hmx : length ((-x, 0) : Point) = x := by
        change Real.sqrt ((-x) ^ 2 + 0 ^ 2) = x
        rw [show (-x) ^ 2 + 0 ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx_nn]
      have heq : vadd Oeff (-x, 0) = vsub Oeff (x, 0) := by ext <;> dsimp [vsub, vadd] <;> ring
      rw [heq, ← hs_eq, hOeff_len, hmx] at htri; linarith
    have h1 : |o0 - s| ≤ x := abs_le.mpr ⟨by linarith, htri1⟩
    rw [← sq_abs (o0 - s)]
    exact sq_le_sq' (by linarith [abs_nonneg (o0 - s)]) h1
  refine ⟨hF_nn, hy1, φ, δ, hφ_range.1, hφ_range.2, hδ_range.1, hδ_range.2, ?_, hG_eq⟩
  intro θ hle
  have hcos_ge : ob2AReal s ≤ Real.cos (θ - φ) := by
    have hsq : sqDist (x + Real.cos θ, Real.sin θ) Oeff = 1 + s ^ 2 - 2 * s * Real.cos (θ - φ) := by
      dsimp [sqDist]
      have h1 : x + Real.cos θ - Oeff.1 = Real.cos θ - (Oeff.1 - x) := by ring
      rw [h1, hcos_φ, hsin_φ, Real.cos_sub]
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hsc2 := Real.sin_sq_add_cos_sq φ
      calc (Real.cos θ - s * Real.cos φ) ^ 2 + (Real.sin θ - s * Real.sin φ) ^ 2
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) + s ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) -
              2 * s * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
        _ = 1 + s ^ 2 - 2 * s * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by
              rw [hsc1, hsc2]; ring
    unfold ob2AReal
    rw [div_le_iff₀ (by linarith)]
    linarith
  set m : ℤ := ⌊(θ - φ + Real.pi) / (2 * Real.pi)⌋
  set α : ℝ := θ - φ - m * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hα_lo : -Real.pi ≤ α := by
    have hfl := Int.floor_le ((θ - φ + Real.pi) / (2 * Real.pi))
    have hm := (le_div_iff₀ h2pi_pos).mp hfl
    dsimp [α]; linarith
  have hα_hi : α < Real.pi := by
    have hfl := Int.lt_floor_add_one ((θ - φ + Real.pi) / (2 * Real.pi))
    have hm := (div_lt_iff₀ h2pi_pos).mp hfl
    dsimp [α]; linarith
  have hcos_α : Real.cos α = Real.cos (θ - φ) := by
    have h1 : θ - φ = α + (m : ℝ) * (2 * Real.pi) := by dsimp [α]; ring
    rw [h1, Real.cos_add_int_mul_two_pi]
  refine ⟨m, ?_⟩
  have hcos_abs : Real.cos |α| = Real.cos α := Real.cos_abs α
  have h1 : |α| = Real.arccos (Real.cos |α|) :=
    (Real.arccos_cos (abs_nonneg α) (abs_le.mpr ⟨hα_lo, hα_hi.le⟩)).symm
  rw [h1, hcos_abs, hcos_α]
  exact Real.arccos_le_arccos hcos_ge

/-- Standalone per-owner geometric arc & transfer-cap constructor for `OB2`, factored out
to keep the local tactic context small and fast. -/
private theorem ob2_owner_data_aux {x oLen β Q : ℝ} {Orot : Point} {rc : ℕ}
    (hx_nn : 0 ≤ x) (hx_le : x ≤ ob2E0) (hQ_ge : Q0 ≤ Q)
    (hOrot_len : length Orot = oLen) (hoLen_ge : M0 ≤ oLen)
    (hβ_eq : β = ob2BetaReal Q oLen) (hβ_α : β ≤ Real.arcsin (1 / Q0)) :
    let wO : ℝ := if rc = 0 then 0 else if rc = 1 then (1 / 2 : ℝ) else 1
    ∃ (Oeff : Point) (Fcap : ℝ),
      0 ≤ Fcap ∧
      (∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) Orot ≤ 9 →
        sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9) ∧
      ((∀ θ : ℝ, ¬ (sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9)) ∨
        ∃ φ δ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ 0 ≤ δ ∧ δ < Real.pi / 2 ∧
          (∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9 →
            ∃ m : ℤ, |θ - φ - m * (2 * Real.pi)| ≤ δ) ∧
          ob2G x (φ + δ) - ob2G x (φ - δ) = 2 * Fcap) ∧
      wO * Fcap + (26 / 5) * β ≤
        if rc = 0 then (26 / 5) * Real.arcsin (1 / Q0)
        else if rc = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ) := by
  intro wO
  have hx_abs : |x| ≤ ob2E0 := by rw [abs_of_nonneg hx_nn]; exact hx_le
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hα_lt : Real.arcsin (1 / Q0) < 22 / 100 := by
    have hα := alpha30Iv_contains.2
    have h1Q : (1 : ℝ) / Q0 = upperRadius := by unfold Q0; simp
    have hnum : (alpha30Iv.hi : ℝ) / (S : ℝ) < 22 / 100 := by
      rw [div_lt_div_iff₀ hSR (by norm_num)]
      exact_mod_cast (show 100 * alpha30Iv.hi < 22 * S by decide)
    rw [h1Q]; linarith
  by_cases hfar4 : 4 + ob2E0 < oLen
  · refine ⟨Orot, 0, le_rfl, fun _ h => h, Or.inl ?_, ?_⟩
    · intro θ hle
      have hu_norm : length (x + Real.cos θ, Real.sin θ) ≤ 1 + ob2E0 := by
        have hsq : sqNorm (x + Real.cos θ, Real.sin θ) ≤ (1 + x) ^ 2 := by
          dsimp [sqNorm]
          nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
        have hlen : length (x + Real.cos θ, Real.sin θ) ≤ 1 + x := by
          change Real.sqrt (sqNorm (x + Real.cos θ, Real.sin θ)) ≤ 1 + x
          rw [← Real.sqrt_sq (show 0 ≤ 1 + x by linarith)]
          exact Real.sqrt_le_sqrt hsq
        linarith
      have hdist_ge : oLen - (1 + ob2E0) ≤ length (vsub Orot (x + Real.cos θ, Real.sin θ)) := by
        have htri := ob2_length_sub_le Orot (x + Real.cos θ, Real.sin θ)
        rw [hOrot_len] at htri; linarith
      have hlen3 : length (vsub Orot (x + Real.cos θ, Real.sin θ)) ≤ 3 := by
        change Real.sqrt (sqNorm (vsub Orot (x + Real.cos θ, Real.sin θ))) ≤ 3
        rw [ob2_sqNorm_vsub_eq_sqDist, ob2_sqDist_comm, show (3 : ℝ) = Real.sqrt 9 by norm_num]
        exact Real.sqrt_le_sqrt hle
      linarith
    · dsimp [wO]; split_ifs <;> linarith
  · push Not at hfar4
    obtain ⟨o0, ho0_start, ho0_le, henv⟩ := ob2_continuous_envelope hoLen_ge hfar4
    have ho0_ge358 : (358 / 100 : ℝ) ≤ o0 := by
      have h3 : (358 : ℝ) * (S : ℝ) ≤ 100 * ((ob2StartK * ob2Shift : Int) : ℝ) := by
        exact_mod_cast (show (358 : Int) * S ≤ 100 * (ob2StartK * ob2Shift) by decide)
      have h4 : (358 / 100 : ℝ) ≤ ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hSR]; linarith
      have ho0_start' : ((ob2StartK * ob2Shift : Int) : ℝ) / (S : ℝ) ≤ o0 := by
        push_cast; exact ho0_start
      exact h4.trans ho0_start'
    have hoLen_pos : 0 < oLen := by linarith
    let Oeff : Point := (o0 / oLen) • Orot
    have hOeff_len : length Oeff = o0 := by
      have hsq : sqNorm Oeff = (o0 / oLen) ^ 2 * sqNorm Orot := by
        dsimp [Oeff, sqNorm, Prod.smul_mk]; ring
      change Real.sqrt (sqNorm Oeff) = o0
      rw [hsq, ← length_sq, hOrot_len, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (div_nonneg (by linarith) hoLen_pos.le) hoLen_pos.le)]
      exact div_mul_cancel₀ o0 hoLen_pos.ne'
    have hOeff_sq : sqNorm Oeff = o0 ^ 2 := by rw [← hOeff_len, length_sq]
    have hshrink : ∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) Orot ≤ 9 →
        sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9 := by
      intro θ hle
      set p0 : Point := (x + Real.cos θ, Real.sin θ)
      have hp0_len : length p0 ≤ 1 + ob2E0 := by
        have hsq : sqNorm p0 ≤ (1 + x) ^ 2 := by
          dsimp [p0, sqNorm]; nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
        have hl : length p0 ≤ 1 + x := by
          change Real.sqrt (sqNorm p0) ≤ 1 + x
          rw [← Real.sqrt_sq (show 0 ≤ 1 + x by linarith)]
          exact Real.sqrt_le_sqrt hsq
        linarith
      have hdot_le : dot p0 Orot ≤ (1 + ob2E0) * oLen := by
        have hcs := ob2_dot_le p0 Orot
        rw [hOrot_len] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hp0_len hoLen_pos.le)
      have hdiff : sqDist p0 Orot - sqDist p0 Oeff =
          (oLen - o0) * (oLen + o0 - 2 * (dot p0 Orot / oLen)) := by
        have h1 : sqDist p0 Orot = sqNorm p0 - 2 * dot p0 Orot + oLen ^ 2 := by
          have hOsq : sqNorm Orot = oLen ^ 2 := by rw [← hOrot_len, length_sq]
          rw [← hOsq]; dsimp [sqDist, sqNorm, dot]; ring
        have h2 : sqDist p0 Oeff = sqNorm p0 - 2 * (o0 / oLen) * dot p0 Orot + o0 ^ 2 := by
          rw [← hOeff_sq]
          dsimp [Oeff, sqDist, sqNorm, dot, Prod.smul_mk]; ring
        rw [h1, h2]; field_simp [hoLen_pos.ne']; ring
      have hpos_fac : 0 ≤ oLen + o0 - 2 * (dot p0 Orot / oLen) := by
        have hdiv : dot p0 Orot / oLen ≤ 1 + ob2E0 := (div_le_iff₀ hoLen_pos).mpr hdot_le
        linarith [ob2E0_bounds.2]
      have hge0 : 0 ≤ sqDist p0 Orot - sqDist p0 Oeff := by
        rw [hdiff]; exact mul_nonneg (by linarith) hpos_fac
      linarith
    set s : ℝ := length (vsub Oeff (x, 0))
    have hs_lo : o0 - ob2E0 ≤ s := by
      have htri := ob2_length_sub_le Oeff (x, 0)
      have hx0_len : length (x, 0) = x := by
        change Real.sqrt (sqNorm (x, 0)) = x
        dsimp [sqNorm]; rw [show x ^ 2 + 0 ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx_nn]
      rw [hOeff_len, hx0_len] at htri; linarith
    have hs_hi_E : s ≤ o0 + ob2E0 := by
      have htri : length (vsub Oeff (x, 0)) ≤ length Oeff + length ((-x, 0) : Point) := by
        have heq : vsub Oeff (x, 0) = vadd Oeff (-x, 0) := by ext <;> dsimp [vsub, vadd] <;> ring
        rw [heq]; exact ob2_triangle_le Oeff (-x, 0)
      have hmx_len : length ((-x, 0) : Point) = x := by
        change Real.sqrt (sqNorm (-x, 0)) = x
        dsimp [sqNorm]; rw [show (-x) ^ 2 + 0 ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx_nn]
      rw [hOeff_len, hmx_len] at htri; linarith
    have hβ_Q_le_Q0 : β ≤ ob2BetaReal Q0 oLen := by
      rw [hβ_eq]
      have ho_le_Q0 : oLen ^ 2 ≤ Q0 ^ 2 := by
        have h4E_lt : 4 + ob2E0 < Q0 := by unfold ob2E0 Q0 upperRadius upperRadiusQ; norm_num
        nlinarith
      exact ob2BetaReal_anti_Q hQ_ge hoLen_pos ho_le_Q0
    by_cases hs4 : 4 ≤ s
    · refine ⟨Oeff, 0, le_rfl, hshrink, ?_, ?_⟩
      · by_cases hsgt4 : 4 < s
        · left
          intro θ hle
          have hdist_ge : s - 1 ≤ length (vsub Oeff (x + Real.cos θ, Real.sin θ)) := by
            set uθ : Point := (Real.cos θ, Real.sin θ)
            have hu_len : length uθ = 1 := by
              change Real.sqrt (sqNorm uθ) = 1
              dsimp [uθ, sqNorm]
              rw [add_comm, Real.sin_sq_add_cos_sq θ, Real.sqrt_one]
            have htri : s ≤ length uθ + length (vsub Oeff (x + Real.cos θ, Real.sin θ)) := by
              have hdiff_eq : vsub Oeff (x, 0) = vadd uθ (vsub Oeff (x + Real.cos θ, Real.sin θ)) := by
                ext <;> dsimp [uθ, vsub, vadd] <;> ring
              dsimp [s]; rw [hdiff_eq]; exact ob2_triangle_le _ _
            rw [hu_len] at htri; linarith
          have hlen3 : length (vsub Oeff (x + Real.cos θ, Real.sin θ)) ≤ 3 := by
            change Real.sqrt (sqNorm (vsub Oeff (x + Real.cos θ, Real.sin θ))) ≤ 3
            rw [ob2_sqNorm_vsub_eq_sqDist, ob2_sqDist_comm, show (3 : ℝ) = Real.sqrt 9 by norm_num]
            exact Real.sqrt_le_sqrt hle
          linarith
        · push Not at hsgt4
          have hseq4 : s = 4 := le_antisymm hsgt4 hs4
          right
          let cvec : ℂ := ⟨Oeff.1 - x, Oeff.2⟩
          let φraw : ℝ := Complex.arg cvec
          let φ : ℝ := if 0 ≤ φraw then φraw else φraw + 2 * Real.pi
          have hφ_range : 0 ≤ φ ∧ φ < 2 * Real.pi := by
            have harg := Complex.arg_mem_Ioc cvec
            dsimp [φ, φraw]; split_ifs with h0
            · exact ⟨h0, lt_of_le_of_lt harg.2 (by linarith [Real.pi_pos])⟩
            · exact ⟨by linarith [harg.1], by linarith [not_le.mp h0]⟩
          have hnorm_c : ‖cvec‖ = s := by
            rw [Complex.norm_def, Complex.normSq_apply]
            unfold s length; dsimp [cvec, vsub, sqNorm]; congr 1; ring
          have hcos_φ : Oeff.1 - x = s * Real.cos φ := by
            have hre := Complex.cos_arg (show cvec ≠ 0 by
              intro hz; rw [hz, norm_zero] at hnorm_c; linarith)
            have hcos_eq : Real.cos φ = Real.cos φraw := by
              dsimp [φ]; split_ifs
              · rfl
              · exact Real.cos_add_two_pi φraw
            rw [hcos_eq]; dsimp [φraw]; rw [hre, hnorm_c]
            dsimp [cvec]; field_simp [show s ≠ 0 by linarith]
          have hsin_φ : Oeff.2 = s * Real.sin φ := by
            have him := Complex.sin_arg cvec
            have hsin_eq : Real.sin φ = Real.sin φraw := by
              dsimp [φ]; split_ifs
              · rfl
              · exact Real.sin_add_two_pi φraw
            rw [hsin_eq]; dsimp [φraw]; rw [him, hnorm_c]
            dsimp [cvec]; field_simp [show s ≠ 0 by linarith]
          refine ⟨φ, 0, hφ_range.1, hφ_range.2, le_rfl, by linarith [Real.pi_pos], ?_, by simp⟩
          intro θ hle
          have hcos_ge : 1 ≤ Real.cos (θ - φ) := by
            have hsq : sqDist (x + Real.cos θ, Real.sin θ) Oeff = 1 + s ^ 2 - 2 * s * Real.cos (θ - φ) := by
              dsimp [sqDist]
              have h1 : x + Real.cos θ - Oeff.1 = Real.cos θ - (Oeff.1 - x) := by ring
              rw [h1, hcos_φ, hsin_φ, Real.cos_sub]
              have hsc1 := Real.sin_sq_add_cos_sq θ
              have hsc2 := Real.sin_sq_add_cos_sq φ
              nlinarith
            rw [hsq, hseq4] at hle; linarith
          have hcos_eq1 : Real.cos (θ - φ) = 1 := le_antisymm (Real.cos_le_one _) hcos_ge
          rw [Real.cos_eq_one_iff] at hcos_eq1
          obtain ⟨m, hm⟩ := hcos_eq1
          exact ⟨m, by rw [show θ - φ - m * (2 * Real.pi) = 0 by linarith]; simp⟩
      · dsimp [wO]; split_ifs <;> linarith
    · push Not at hs4
      have hs_ge3 : 3 < s := by linarith [ob2E0_bounds.2]
      obtain ⟨hF_nn, hy1, hArc⟩ := ob2_owner_arc_lt4 hx_nn hx_le hOeff_len rfl hs_ge3 hs4
      have hy2 : x ^ 2 ≤ ob2E0 ^ 2 := by
        rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
      have hcap := henv s (x ^ 2) hs_lo (le_min hs4.le hs_hi_E) hy1 hy2
      refine ⟨Oeff, ob2FReal o0 s (x ^ 2), hF_nn, hshrink, Or.inr hArc, ?_⟩
      dsimp [wO]
      split_ifs with h0 h1
      · linarith
      · linarith [hcap.1]
      · linarith [hcap.2]

/-- **Unconditional `OB2` Theorem (`d = 1` Excluded at `B ∈ {15, 16}` for ALL `a, e1, e2, c1, c2`)**:
no clean-boundary, shell-purity, or external-certificate hypotheses. -/
theorem ob2_one_deep_b15_b16_excluded_of_m_le_30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m ≤ 30) (hd1 : deepCount D = 1)
    (hB : D.B = 15 ∨ D.B = 16) : False := by
  have hρpos : 0 < D.rho := rho_pos D
  have hQ_ge : Q0 ≤ 1 / D.rho := by
    unfold Q0; exact one_div_le_one_div_of_le hρpos hT.1.le
  -- Extract unique deep site `v0` and `|c_{v0}| / D.rho ≤ ob2E0`:
  obtain ⟨v0, hv0_eq⟩ := Finset.card_eq_one.mp hd1
  have hv0 : v0 ∈ DeepSites D := by
    unfold DeepSites; rw [hv0_eq]; exact Finset.mem_singleton_self v0
  have hv0_int : v0 ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
    DeepSites_subset_interior D hv0
  have hv0_not_shell : v0 ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := by
    intro hs
    exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs hv0
  have hv0_len : length (D.center v0) ≤ 5 * D.rho - 1 :=
    ob2_unique_deep_origin_dist_le D hT hd1 hv0
  -- Construct `CentralPatchBoundary.Data` for `root:= ⟨v0, hv0_int⟩`:
  let root : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex D.center := ⟨v0, hv0_int⟩
  have hdeep_sub : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites D.center ⊆ originalBlock root := by
    intro w hw
    have hw_eq : w = v0 := Finset.mem_singleton.mp (hv0_eq ▸ hw)
    subst hw_eq
    exact origin_mem root
  have hcard3 : 3 ≤ (originalBlock root).card := by
    have hdeg4 : 4 ≤ siteDegree D v0 := interior_degree_ge_four D hv0_int
    have hnb_sub : neighbors D.center v0 ⊆ originalBlock root := by
      intro w hw
      exact block_deep_neighbors root (deep_bypass D.normalizedCover)
        (origin_mem root) hv0_not_shell (mem_neighbors.mp hw)
    have hle := Finset.card_le_card hnb_sub
    dsimp [siteDegree] at hdeg4
    omega
  obtain ⟨bd⟩ := exists_data D.normalizedCover root hv0_not_shell hdeep_sub hcard3
  have hbd_le : bd.size ≤ 29 - D.B := by
    have hsz : bd.size = (originalBlock root ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center).card :=
      bd.size_eq_shell_card
    have hsub : originalBlock root ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center ⊆ ShellSites D :=
      Finset.inter_subset_right
    have hsc : shellCount D ≤ 29 - D.B := by
      have htri := site_decomposition D
      dsimp [shellCount, deepCount] at *
      omega
    calc bd.size = (originalBlock root ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center).card := hsz
      _ ≤ (ShellSites D).card := Finset.card_le_card hsub
      _ ≤ 29 - D.B := hsc
  -- Group boundary owners by rim-edge support count `rimCount k`:
  let rimCount : Fin D.B → ℕ := fun k =>
    (Finset.univ.filter fun i : Fin bd.size => bd.support i = D.boundary.owner k).card
  let wOwner : Fin D.B → ℝ := fun k =>
    if rimCount k = 0 then 0 else if rimCount k = 1 then (1 / 2 : ℝ) else 1
  have hw_nn : ∀ k, 0 ≤ wOwner k := by
    intro k; dsimp [wOwner]; split_ifs <;> norm_num
  -- Every `bd.support i` equals `D.boundary.owner k` for a unique `k: Fin D.B`:
  have hsup_owner : ∀ i : Fin bd.size, ∃ k : Fin D.B, D.boundary.owner k = bd.support i := by
    intro i
    have hmem : bd.support i ∈ BoundarySites D := bd.support_outer i
    exact (mem_BoundarySites_iff D (bd.support i)).mp hmem
  have hsum_rimCount : ∑ k : Fin D.B, rimCount k = bd.size := by
    have hpart : (Finset.univ : Finset (Fin bd.size)) =
        Finset.univ.biUnion fun k : Fin D.B =>
          Finset.univ.filter fun i : Fin bd.size => bd.support i = D.boundary.owner k := by
      ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨k, hk⟩ := hsup_owner i
      exact ⟨k, hk.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin D.B))
        (fun k : Fin D.B => Finset.univ.filter fun i : Fin bd.size => bd.support i = D.boundary.owner k) := by
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      exact hne (D.boundary.owner_injective (h1.symm.trans h2))
    calc ∑ k : Fin D.B, rimCount k
        = (Finset.univ.biUnion fun k : Fin D.B =>
            Finset.univ.filter fun i : Fin bd.size => bd.support i = D.boundary.owner k).card :=
          (Finset.card_biUnion hdisj).symm
      _ = (Finset.univ : Finset (Fin bd.size)).card := by rw [← hpart]
      _ = bd.size := Finset.card_fin bd.size
  -- Scaled coordinates `z = (1 / D.rho) • c_{v0}` rotated to `(x, 0)` with `0 ≤ x ≤ ob2E0`:
  let z : Point := (1 / D.rho) • D.center v0
  let x : ℝ := length z
  have hx_nn : 0 ≤ x := length_nonneg z
  have hx_le : x ≤ ob2E0 := by
    have hlen_z : length z = length (D.center v0) / D.rho := by
      have hsq : sqNorm z = (1 / D.rho) ^ 2 * sqNorm (D.center v0) := by
        dsimp [z, sqNorm, Prod.smul_mk]; ring
      change Real.sqrt (sqNorm z) = length (D.center v0) / D.rho
      rw [hsq, ← length_sq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg (by positivity) (length_nonneg _))]; ring
    dsimp [x]; rw [hlen_z]
    have h1 : length (D.center v0) / D.rho ≤ 5 - 1 / D.rho := by
      rw [div_le_iff₀ hρpos]
      have : (5 - 1 / D.rho) * D.rho = 5 * D.rho - 1 := by field_simp [hρpos.ne']
      linarith
    unfold ob2E0; linarith
  have hx_abs : |x| ≤ ob2E0 := by rw [abs_of_nonneg hx_nn]; exact hx_le
  -- Choose orthogonal rotation `rot: Point → Point` taking `z ↦ (x, 0)`:
  let rx : ℝ := if x = 0 then 1 else z.1 / x
  let ry : ℝ := if x = 0 then 0 else z.2 / x
  have hrot_unit : rx ^ 2 + ry ^ 2 = 1 := by
    dsimp [rx, ry]; split_ifs with h0
    · norm_num
    · have hsq : z.1 ^ 2 + z.2 ^ 2 = x ^ 2 := by
        dsimp [x]; rw [length_sq]; rfl
      field_simp [h0]; exact hsq
  let rot : Point → Point := fun p => (rx * p.1 + ry * p.2, -ry * p.1 + rx * p.2)
  let rotInv : Point → Point := fun p => (rx * p.1 - ry * p.2, ry * p.1 + rx * p.2)
  have hrot_inv : ∀ p, rot (rotInv p) = p := by
    intro p; ext <;> dsimp [rot, rotInv]
    · calc rx * (rx * p.1 - ry * p.2) + ry * (ry * p.1 + rx * p.2)
          = (rx ^ 2 + ry ^ 2) * p.1 := by ring
        _ = p.1 := by rw [hrot_unit, one_mul]
    · calc -ry * (rx * p.1 - ry * p.2) + rx * (ry * p.1 + rx * p.2)
          = (rx ^ 2 + ry ^ 2) * p.2 := by ring
        _ = p.2 := by rw [hrot_unit, one_mul]
  have hrot_norm : ∀ p, sqNorm (rot p) = sqNorm p := by
    intro p; dsimp [rot, sqNorm]
    calc (rx * p.1 + ry * p.2) ^ 2 + (-ry * p.1 + rx * p.2) ^ 2
        = (rx ^ 2 + ry ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
      _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hrot_unit, one_mul]
  have hrotInv_norm : ∀ p, sqNorm (rotInv p) = sqNorm p := by
    intro p; dsimp [rotInv, sqNorm]
    calc (rx * p.1 - ry * p.2) ^ 2 + (ry * p.1 + rx * p.2) ^ 2
        = (rx ^ 2 + ry ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
      _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hrot_unit, one_mul]
  have hrot_dist : ∀ p q, sqDist (rot p) (rot q) = sqDist p q := by
    intro p q; dsimp [rot, sqDist]
    calc (rx * p.1 + ry * p.2 - (rx * q.1 + ry * q.2)) ^ 2 +
          (-ry * p.1 + rx * p.2 - (-ry * q.1 + rx * q.2)) ^ 2
        = (rx ^ 2 + ry ^ 2) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
      _ = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by rw [hrot_unit, one_mul]
  have hrot_z : rot z = (x, 0) := by
    ext <;> dsimp [rot, rx, ry]
    · split_ifs with h0
      · have hz0 : sqNorm z = 0 := by
          rw [← length_sq]; change x ^ 2 = 0; rw [h0]; ring
        dsimp [sqNorm] at hz0
        have hz1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        rw [hz1, h0]; ring
      · have hsq : z.1 ^ 2 + z.2 ^ 2 = x ^ 2 := by dsimp [x]; rw [length_sq]; rfl
        field_simp [h0]; exact hsq
    · split_ifs with h0
      · have hz0 : sqNorm z = 0 := by
          rw [← length_sq]; change x ^ 2 = 0; rw [h0]; ring
        dsimp [sqNorm] at hz0
        have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
        rw [hz2]; ring
      · field_simp [h0]; ring
  -- Scaled rotated boundary owner `O_k`, its radius `o_k ≥ M0`, and radial inward pull `o0_k`:
  let Orot : Fin D.B → Point := fun k => rot ((1 / D.rho) • D.center (D.boundary.owner k))
  let oLen : Fin D.B → ℝ := fun k => length (D.center (D.boundary.owner k)) / D.rho
  have hOrot_len : ∀ k, length (Orot k) = oLen k := by
    intro k
    have hsq : sqNorm (Orot k) = (oLen k) ^ 2 := by
      dsimp [Orot]; rw [hrot_norm]
      have h1 : sqNorm ((1 / D.rho) • D.center (D.boundary.owner k)) =
          (1 / D.rho) ^ 2 * sqNorm (D.center (D.boundary.owner k)) := by
        dsimp [sqNorm, Prod.smul_mk]; ring
      rw [h1, ← length_sq]; dsimp [oLen]; ring
    unfold length; rw [hsq, Real.sqrt_sq (div_nonneg (length_nonneg _) hρpos.le)]
  have hoLen_ge : ∀ k, M0 ≤ oLen k := by
    intro k
    have hfar : 1 - D.rho ≤ length (D.center (D.boundary.owner k)) :=
      (owner_length_bounds D k).1
    have h1 : 1 / D.rho - 1 ≤ oLen k := by
      dsimp [oLen]; rw [le_div_iff₀ hρpos]
      have : (1 / D.rho - 1) * D.rho = 1 - D.rho := by field_simp [hρpos.ne']
      linarith
    unfold M0; linarith
  -- For each `k: Fin D.B`, construct inward-shifted owner `Oeff k` and transfer cap `Fcap k`
  -- satisfying both `ob2_circle_density_sum` hypotheses AND the linear transfer-beta inequality.
  have howner_data : ∀ k : Fin D.B, ∃ (Oeff : Point) (Fcap : ℝ),
      0 ≤ Fcap ∧
      (∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) (Orot k) ≤ 9 →
        sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9) ∧
      ((∀ θ : ℝ, ¬ (sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9)) ∨
        ∃ φ δ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧ 0 ≤ δ ∧ δ < Real.pi / 2 ∧
          (∀ θ : ℝ, sqDist (x + Real.cos θ, Real.sin θ) Oeff ≤ 9 →
            ∃ m : ℤ, |θ - φ - m * (2 * Real.pi)| ≤ δ) ∧
          ob2G x (φ + δ) - ob2G x (φ - δ) = 2 * Fcap) ∧
      wOwner k * Fcap + (26 / 5) * footprintHalfAngle D (D.boundary.owner k) ≤
        if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
        else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ) := fun k =>
    ob2_owner_data_aux hx_nn hx_le hQ_ge (hOrot_len k) (hoLen_ge k)
      (ob2_footprintHalfAngle_eq_beta D k) (ob2_footprintHalfAngle_le_alpha0 D hT k)
  choose Oeff Fcap hFcap_nn hshrink harc hcap_bound using howner_data
  -- Verify every `θ: ℝ` has total weight `≥ 1` of owners `Oeff k` covering `(x + cos θ, sin θ)`.
  have hcover_all : ∀ θ : ℝ,
      1 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin D.B =>
        sqDist (x + Real.cos θ, Real.sin θ) (Oeff k) ≤ 9), wOwner k := by
    intro θ
    let uRot : Point := (Real.cos θ, Real.sin θ)
    let u : Point := rotInv uRot
    have hu_norm : sqNorm u = 1 := by
      dsimp [u]; rw [hrotInv_norm]
      dsimp [uRot, sqNorm]; rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
    obtain ⟨w, hw_adj, hw_dist⟩ := ob2_voronoi_ray_exit_neighbor D hT v0 hv0_len hu_norm
    -- `w` is a neighbor of `v0`, so `w ∈ originalBlock root ∩ shellSites D.center`, hence `w = bd.vertex i`.
    have hw_in_block : w ∈ originalBlock root :=
      block_deep_neighbors root (deep_bypass D.normalizedCover) (origin_mem root) hv0_not_shell hw_adj
    have hw_in_shell : w ∈ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := by
      have hw_int : w ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
        deep_neighbor_mem_interior D hv0 hw_adj
      rcases site_trichotomy D w with hb | hs | hd
      · exact False.elim ((mem_interiorSites_iff D w).mp hw_int hb)
      · exact hs
      · have hw_eq : w = v0 := Finset.mem_singleton.mp (hv0_eq ▸ hd)
        exact False.elim (hw_adj.1 hw_eq.symm)
    have hw_img : w ∈ Finset.univ.image bd.vertex := by
      rw [bd.vertex_image]; exact Finset.mem_inter.mpr ⟨hw_in_block, hw_in_shell⟩
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hw_img
    -- `w = bd.vertex i` sits on TWO distinct rim edges `i` and `i':= (finRotate bd.size).symm i`.
    let i' : Fin bd.size := (finRotate bd.size).symm i
    have hi_ne : i' ≠ i := by
      intro hEq
      have hrot : finRotate bd.size i = i := by
        have h1 : finRotate bd.size i' = i := (finRotate bd.size).apply_symm_apply i
        rwa [hEq] at h1
      have hcard3f : (bd.outsideFace i).val.card = 3 := (bd.outsideFace i).card
      rw [bd.outside_vertices i, hrot] at hcard3f
      have hle2 : ({bd.vertex i, bd.vertex i, bd.support i} : Finset (Fin D.m)).card ≤ 2 := by
        rw [Finset.insert_idem]
        exact Finset.card_le_two
      omega
    obtain ⟨k1, hk1⟩ := hsup_owner i
    obtain ⟨k2, hk2⟩ := hsup_owner i'
    -- Both `Orot k1` and `Orot k2` are within distance `3` of `(x + cos θ, sin θ)`.
    have hcov_sup : ∀ (j : Fin bd.size) (kj : Fin D.B),
        D.boundary.owner kj = bd.support j → w ∈ (bd.outsideFace j).val →
        sqDist (x + Real.cos θ, Real.sin θ) (Oeff kj) ≤ 9 := by
      intro j kj hkj hw_mem_f
      apply hshrink kj θ
      have hsup_mem_f : D.boundary.owner kj ∈ (bd.outsideFace j).val := by
        rw [hkj, bd.outside_vertices j]; simp
      have hwf_dist : length (vsub (D.center w) (D.center (D.boundary.owner kj))) ≤ 2 * D.rho := by
        have hcell_w : VoronoiCell D.center w (bd.outsideFace j).witness :=
          (bd.outsideFace j).witness_mem D.normalizedCover.no_three_collinear w hw_mem_f
        have hcell_o : VoronoiCell D.center (D.boundary.owner kj) (bd.outsideFace j).witness :=
          (bd.outsideFace j).witness_mem D.normalizedCover.no_three_collinear (D.boundary.owner kj) hsup_mem_f
        obtain ⟨uCov, huCov⟩ := D.covering.2 (bd.outsideFace j).witness hcell_w.1
        have h1 : sqDist (bd.outsideFace j).witness (D.center w) ≤ D.rho ^ 2 :=
          (hcell_w.2 uCov).trans huCov
        have h2 : sqDist (bd.outsideFace j).witness (D.center (D.boundary.owner kj)) ≤ D.rho ^ 2 :=
          (hcell_o.2 uCov).trans huCov
        have hl1 : length (vsub (D.center w) (bd.outsideFace j).witness) ≤ D.rho := by
          unfold length; rw [ob2_sqNorm_vsub_eq_sqDist, ob2_sqDist_comm, ← Real.sqrt_sq hρpos.le]
          exact Real.sqrt_le_sqrt h1
        have hl2 : length (vsub (bd.outsideFace j).witness (D.center (D.boundary.owner kj))) ≤ D.rho := by
          unfold length; rw [ob2_sqNorm_vsub_eq_sqDist, ← Real.sqrt_sq hρpos.le]
          exact Real.sqrt_le_sqrt h2
        set a := vsub (D.center w) (bd.outsideFace j).witness
        set b := vsub (bd.outsideFace j).witness (D.center (D.boundary.owner kj))
        have hsum : vsub (D.center w) (D.center (D.boundary.owner kj)) = vadd a b := by
          ext <;> dsimp [a, b, vsub, vadd] <;> ring
        rw [hsum]
        linarith [ob2_triangle_le a b]
      -- Triangle inequality from `p1 = c_{v0} + ρ • u` to `c_w` (`≤ ρ`) to `c_{O}` (`≤ 2 ρ`) gives `≤ 3 ρ`.
      set p1 : Point := vadd (D.center v0) (D.rho • u)
      have hp1_w : length (vsub p1 (D.center w)) ≤ D.rho := by
        unfold length; rw [ob2_sqNorm_vsub_eq_sqDist, ← Real.sqrt_sq hρpos.le]
        exact Real.sqrt_le_sqrt hw_dist
      have hp1_O : length (vsub p1 (D.center (D.boundary.owner kj))) ≤ 3 * D.rho := by
        set a := vsub p1 (D.center w)
        set b := vsub (D.center w) (D.center (D.boundary.owner kj))
        have hsum : vsub p1 (D.center (D.boundary.owner kj)) = vadd a b := by
          ext <;> dsimp [a, b, vsub, vadd] <;> ring
        rw [hsum]
        linarith [ob2_triangle_le a b]
      have hrot_p1 : rot ((1 / D.rho) • p1) = (x + Real.cos θ, Real.sin θ) := by
        have h1 : (1 / D.rho) • p1 = vadd z u := by
          ext <;> dsimp [p1, z, vadd, Prod.smul_mk] <;> field_simp [hρpos.ne']
        rw [h1]
        have hlin : rot (vadd z u) = vadd (rot z) (rot u) := by
          ext <;> dsimp [rot, vadd] <;> ring
        rw [hlin, hrot_z]
        have hru : rot u = uRot := hrot_inv uRot
        rw [hru]
        ext
        · rfl
        · simp [uRot, vadd]
      rw [← hrot_p1]
      dsimp [Orot]; rw [hrot_dist]
      have hscale : sqDist ((1 / D.rho) • p1) ((1 / D.rho) • D.center (D.boundary.owner kj)) =
          (1 / D.rho) ^ 2 * sqDist p1 (D.center (D.boundary.owner kj)) := by
        dsimp [sqDist, Prod.smul_mk]; ring
      rw [hscale, ← ob2_sqNorm_vsub_eq_sqDist, ← length_sq]
      have hsq3 : length (vsub p1 (D.center (D.boundary.owner kj))) ^ 2 ≤ (3 * D.rho) ^ 2 := by
        nlinarith [length_nonneg (vsub p1 (D.center (D.boundary.owner kj)))]
      have h1 : (1 / D.rho) ^ 2 * (3 * D.rho) ^ 2 = 9 := by field_simp [hρpos.ne']; ring
      nlinarith [sq_nonneg (1 / D.rho)]
    have hcov1 : sqDist (x + Real.cos θ, Real.sin θ) (Oeff k1) ≤ 9 :=
      hcov_sup i k1 hk1 (by rw [bd.outside_vertices i, hi_eq]; simp)
    have hcov2 : sqDist (x + Real.cos θ, Real.sin θ) (Oeff k2) ≤ 9 :=
      hcov_sup i' k2 hk2 (by
        rw [bd.outside_vertices i']
        have hrot_i' : finRotate bd.size i' = i := (finRotate bd.size).apply_symm_apply i
        rw [hrot_i', hi_eq]; simp)
    let Sθ := Finset.univ.filter (fun k : Fin D.B => sqDist (x + Real.cos θ, Real.sin θ) (Oeff k) ≤ 9)
    have hk1S : k1 ∈ Sθ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov1⟩
    have hk2S : k2 ∈ Sθ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov2⟩
    by_cases hkeq : k1 = k2
    · -- Same owner supports BOTH `i` and `i'`, so `rimCount k1 ≥ 2` and `wOwner k1 = 1`.
      have hrc2 : 2 ≤ rimCount k1 := by
        have hsub : ({i, i'} : Finset (Fin bd.size)) ⊆
            Finset.univ.filter (fun j : Fin bd.size => bd.support j = D.boundary.owner k1) := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hj with rfl | rfl
          · exact hk1.symm
          · rw [hkeq]; exact hk2.symm
        calc 2 = ({i, i'} : Finset (Fin bd.size)).card := (Finset.card_pair hi_ne.symm).symm
          _ ≤ (Finset.univ.filter (fun j : Fin bd.size => bd.support j = D.boundary.owner k1)).card :=
              Finset.card_le_card hsub
          _ = rimCount k1 := rfl
      have hw1 : wOwner k1 = 1 := by
        dsimp [wOwner]; split_ifs
        · omega
        · omega
        · rfl
      calc (1 : ℝ) = wOwner k1 := hw1.symm
        _ ≤ ∑ k ∈ Sθ, wOwner k := Finset.single_le_sum (fun k _ => hw_nn k) hk1S
    · -- Distinct owners `k1 ≠ k2`, each with `rimCount ≥ 1`, hence `wOwner ≥ 1/2` each.
      have hrc1 : 1 ≤ rimCount k1 := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1.symm⟩⟩
      have hrc2 : 1 ≤ rimCount k2 := Finset.card_pos.mpr ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2.symm⟩⟩
      have hw1 : (1 / 2 : ℝ) ≤ wOwner k1 := by
        dsimp [wOwner]; split_ifs
        · omega
        · norm_num
        · norm_num
      have hw2 : (1 / 2 : ℝ) ≤ wOwner k2 := by
        dsimp [wOwner]; split_ifs
        · omega
        · norm_num
        · norm_num
      have hpair : ({k1, k2} : Finset (Fin D.B)) ⊆ Sθ := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      calc (1 : ℝ) ≤ wOwner k1 + wOwner k2 := by linarith
        _ = ∑ k ∈ ({k1, k2} : Finset (Fin D.B)), wOwner k := (Finset.sum_pair hkeq).symm
        _ ≤ ∑ k ∈ Sθ, wOwner k := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => hw_nn k)
  -- Apply `ob2_circle_density_sum` + `ob2_sum_footprintHalfAngle_ge_pi`.
  have hdens := ob2_circle_density_sum hx_abs wOwner hw_nn
    (fun k θ => sqDist (x + Real.cos θ, Real.sin θ) (Oeff k) ≤ 9)
    Fcap hFcap_nn harc hcover_all
  have hβsum := ob2_sum_footprintHalfAngle_ge_pi D hT
  -- Combine: `(31 / 5) * π ≤ ∑_k (wOwner k * Fcap k + (26/5) * β_k) ≤ s * (587/500) + v * (667/500) + (B - s - v) * (26/5) * α_0`.
  let sSet := Finset.univ.filter (fun k : Fin D.B => rimCount k = 1)
  let vSet := Finset.univ.filter (fun k : Fin D.B => 2 ≤ rimCount k)
  let zSet := Finset.univ.filter (fun k : Fin D.B => rimCount k = 0)
  have hdisj1 : Disjoint sSet vSet := Finset.disjoint_left.mpr fun k h1 h2 => by
    dsimp only [sSet, vSet] at h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint (sSet ∪ vSet) zSet := Finset.disjoint_left.mpr fun k h1 h2 => by
    dsimp only [sSet, vSet, zSet] at h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hunion : (sSet ∪ vSet) ∪ zSet = Finset.univ := by
    ext k; simp only [sSet, vSet, zSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hcard_sum : sSet.card + vSet.card + zSet.card = D.B := by
    calc sSet.card + vSet.card + zSet.card
        = (sSet ∪ vSet).card + zSet.card := by rw [Finset.card_union_of_disjoint hdisj1]
      _ = ((sSet ∪ vSet) ∪ zSet).card := (Finset.card_union_of_disjoint hdisj2).symm
      _ = D.B := by rw [hunion, Finset.card_fin]
  have hs2v_le : sSet.card + 2 * vSet.card ≤ 29 - D.B := by
    have h1 : sSet.card + 2 * vSet.card ≤ ∑ k : Fin D.B, rimCount k := by
      calc sSet.card + 2 * vSet.card
          = (∑ _k ∈ sSet, (1 : ℕ)) + ∑ _k ∈ vSet, (2 : ℕ) := by simp [mul_comm]
        _ ≤ (∑ k ∈ sSet, rimCount k) + ∑ k ∈ vSet, rimCount k :=
            add_le_add (Finset.sum_le_sum fun k hk => by
                dsimp only [sSet] at hk; have := (Finset.mem_filter.mp hk).2; omega)
              (Finset.sum_le_sum fun k hk => by
                dsimp only [vSet] at hk; exact (Finset.mem_filter.mp hk).2)
        _ = ∑ k ∈ sSet ∪ vSet, rimCount k := (Finset.sum_union hdisj1).symm
        _ ≤ ∑ k : Fin D.B, rimCount k :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    omega
  have hsum_upper :
      (31 / 5 : ℝ) * Real.pi ≤
        (sSet.card : ℝ) * (587 / 500 : ℝ) +
        (vSet.card : ℝ) * (667 / 500 : ℝ) +
        (zSet.card : ℝ) * ((26 / 5 : ℝ) * Real.arcsin (1 / Q0)) := by
    have h1 : (31 / 5 : ℝ) * Real.pi ≤
        ∑ k : Fin D.B, (wOwner k * Fcap k + (26 / 5) * footprintHalfAngle D (D.boundary.owner k)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    have h2 : ∑ k : Fin D.B, (wOwner k * Fcap k + (26 / 5) * footprintHalfAngle D (D.boundary.owner k)) ≤
        ∑ k : Fin D.B, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
          else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ)) :=
      Finset.sum_le_sum fun k _ => hcap_bound k
    have h3 : ∑ k : Fin D.B, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
          else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ)) =
        (sSet.card : ℝ) * (587 / 500 : ℝ) +
        (vSet.card : ℝ) * (667 / 500 : ℝ) +
        (zSet.card : ℝ) * ((26 / 5 : ℝ) * Real.arcsin (1 / Q0)) := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hs_eq : ∑ k ∈ sSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
          else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ)) =
          (sSet.card : ℝ) * (587 / 500 : ℝ) := by
        calc ∑ k ∈ sSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
              else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ))
            = ∑ _k ∈ sSet, (587 / 500 : ℝ) :=
              Finset.sum_congr rfl fun k hk => by
                dsimp only [sSet] at hk; have hrc := (Finset.mem_filter.mp hk).2; simp [hrc]
          _ = (sSet.card : ℝ) * (587 / 500 : ℝ) := by simp
      have hv_eq : ∑ k ∈ vSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
          else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ)) =
          (vSet.card : ℝ) * (667 / 500 : ℝ) := by
        calc ∑ k ∈ vSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
              else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ))
            = ∑ _k ∈ vSet, (667 / 500 : ℝ) :=
              Finset.sum_congr rfl fun k hk => by
                dsimp only [vSet] at hk; have hrc := (Finset.mem_filter.mp hk).2
                split_ifs
                · omega
                · omega
                · rfl
          _ = (vSet.card : ℝ) * (667 / 500 : ℝ) := by simp
      have hz_eq : ∑ k ∈ zSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
          else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ)) =
          (zSet.card : ℝ) * ((26 / 5 : ℝ) * Real.arcsin (1 / Q0)) := by
        calc ∑ k ∈ zSet, (if rimCount k = 0 then (26 / 5) * Real.arcsin (1 / Q0)
              else if rimCount k = 1 then (587 / 500 : ℝ) else (667 / 500 : ℝ))
            = ∑ _k ∈ zSet, ((26 / 5 : ℝ) * Real.arcsin (1 / Q0)) :=
              Finset.sum_congr rfl fun k hk => by
                dsimp only [zSet] at hk; have hrc := (Finset.mem_filter.mp hk).2; simp [hrc]
          _ = (zSet.card : ℝ) * ((26 / 5 : ℝ) * Real.arcsin (1 / Q0)) := by simp
      rw [hs_eq, hv_eq, hz_eq]
    linarith
  -- Final exact rational contradiction using `α_0 ≤ alpha30Iv.hi / S ≤ 21981 / 100000` and `piLo / S ≤ π`:
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
  have hα_ub : Real.arcsin (1 / Q0) ≤ 21981 / 100000 := by
    have h1Q : (1 : ℝ) / Q0 = upperRadius := by unfold Q0; simp
    have h1 := alpha30Iv_contains.2
    have h2 : (alpha30Iv.hi : ℝ) / (S : ℝ) ≤ 21981 / 100000 := by
      rw [div_le_div_iff₀ hSR (by norm_num)]
      exact_mod_cast (show 100000 * alpha30Iv.hi ≤ 21981 * S by decide)
    rw [h1Q]; exact h1.trans h2
  have hpi_lb : (3141592 / 1000000 : ℝ) ≤ Real.pi := by
    have ht := FixedIv.twoPi_contains.1
    dsimp [FixedIv.twoPi] at ht; push_cast at ht
    rw [mul_div_assoc] at ht
    have h2 : (3141592 / 1000000 : ℝ) ≤ (piLo : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hSR]
      exact_mod_cast (show 3141592 * S ≤ 1000000 * piLo by decide)
    linarith
  have hcard_sumR : (sSet.card : ℝ) + (vSet.card : ℝ) + (zSet.card : ℝ) = (D.B : ℝ) := by
    exact_mod_cast hcard_sum
  have hs2vR : (sSet.card : ℝ) + 2 * (vSet.card : ℝ) ≤ ((29 - D.B : ℕ) : ℝ) := by
    exact_mod_cast hs2v_le
  have hz_nn : (0 : ℝ) ≤ (zSet.card : ℝ) := Nat.cast_nonneg _
  have hupper_num :
      (sSet.card : ℝ) * (587 / 500 : ℝ) + (vSet.card : ℝ) * (667 / 500 : ℝ) +
        (zSet.card : ℝ) * ((26 / 5 : ℝ) * (21981 / 100000 : ℝ)) ≥ (31 / 5 : ℝ) * (3141592 / 1000000 : ℝ) := by
    nlinarith
  rcases hB with hB15 | hB16
  · have hBR : (D.B : ℝ) = 15 := by exact_mod_cast hB15
    have h29R : ((29 - D.B : ℕ) : ℝ) = 14 := by rw [hB15]; norm_num
    have hv7 : (vSet.card : ℝ) ≤ 7 := by exact_mod_cast (show vSet.card ≤ 7 by omega)
    linarith
  · have hBR : (D.B : ℝ) = 16 := by exact_mod_cast hB16
    have h29R : ((29 - D.B : ℕ) : ℝ) = 13 := by rw [hB16]; norm_num
    have hv6 : (vSet.card : ℝ) ≤ 6 := by exact_mod_cast (show vSet.card ≤ 6 by omega)
    linarith

theorem ob2_one_deep_b15_b16_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd1 : deepCount D = 1)
    (hB : D.B = 15 ∨ D.B = 16) : False :=
  ob2_one_deep_b15_b16_excluded_of_m_le_30 D hT hm30.le hd1 hB

/-- **100% Premise-Free Closure of Summary Cell `.d1CleanB1516` Directly on `D`**:
no side hypotheses beyond `ResidualTarget D`. -/
theorem d1CleanB1516_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .d1CleanB1516)) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  exact ob2_one_deep_b15_b16_excluded_of_cover D hT hApp.1.1 hApp.1.2.1 hApp.2

end OB2Proof

/-! ## Section 4: `three_edge_cap` Geometric Closure & Structural Corollaries -/

section ThreeEdgeCapAnalytic

open DiskCovering.Geometry.Basic (vadd length_vsub_swap)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (capFn capFn_eq capFn_monotoneOn_Icc_zero_three capFn_antitoneOn_Icc_three_four
   scaledFaceArea_div_U_sq_le_capFn threeEdgeCapF3 threeEdgeCapF3Deriv
   three_edge_cap_row_excluded_on_cover)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (p48Poly p48_pos_on_Icc open_chain_radial_product_ge hasDerivAt_radialRho
   strictMonoOn_radialRho radialRho_pos)

/-- Single-edge face area tax `q(l) = A_0 - capFn(l²)` for edge length `l ∈ [0, 2]`. -/
noncomputable def edgeFaceTax (l : ℝ) : ℝ := A0 - capFn (l ^ 2)

private theorem A0_eq_exact : A0 = 3 * Real.sqrt 3 / 4 := by
  unfold A0 VoronoiStarArea.A; rfl

private theorem capFn_three_eq_A0 : capFn 3 = A0 := by
  rw [capFn_eq, A0_eq_exact]
  have h1 : (4 * (3 : ℝ) - 3 ^ 2) = 3 := by norm_num
  rw [h1]; ring

private theorem capFn_le_A0 {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z ≤ 4) : capFn z ≤ A0 := by
  rw [← capFn_three_eq_A0]
  rcases le_total z 3 with hle | hge
  · exact capFn_monotoneOn_Icc_zero_three ⟨hz0, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · exact capFn_antitoneOn_Icc_three_four ⟨by norm_num, by norm_num⟩ ⟨hge, hz4⟩ hge

private theorem edgeFaceTax_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    0 ≤ edgeFaceTax l := by
  unfold edgeFaceTax
  have hle := capFn_le_A0 (sq_nonneg l) (by nlinarith)
  linarith

private theorem edgeFaceTax_eq {l : ℝ} (hl0 : 0 ≤ l) (_hl2 : l ≤ 2) :
    edgeFaceTax l = A0 - (l / 2 + (l / 4) * Real.sqrt (4 - l ^ 2)) := by
  unfold edgeFaceTax
  rw [capFn_eq, Real.sqrt_sq hl0]
  have hfac : 4 * l ^ 2 - (l ^ 2) ^ 2 = l ^ 2 * (4 - l ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]
  ring

/-- **Exact 4-Square Schur Sum-of-Squares Bound for a 3-Edge Chain**:
for any `0 < u`, `u² < 3`, and vectors `v1, v2, v3 ∈ ℝ²`,
`(cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 ≤ (|v1|² + |v2|² + |v3|²)/(4u) - b_3(u) |v1 + v2 + v3|²`. -/
private theorem three_edge_schur_sos {u : ℝ} (hu0 : 0 < u) (hu3 : u ^ 2 < 3) (v1 v2 v3 : Point) :
    let b3 : ℝ := (1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))
    (cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 ≤
      (sqNorm v1 + sqNorm v2 + sqNorm v3) / (4 * u) -
        b3 * sqNorm (vadd (vadd v1 v2) v3) := by
  intro b3
  set x1 := v1.1; set y1 := v1.2
  set x2 := v2.1; set y2 := v2.2
  set x3 := v3.1; set y3 := v3.2
  set A1 := 2 * (1 + u ^ 2) * x1 - (1 - 3 * u ^ 2) * (x2 + x3) - u * (3 - u ^ 2) * (y2 + y3)
  set B1 := 2 * (1 + u ^ 2) * y1 - (1 - 3 * u ^ 2) * (y2 + y3) + u * (3 - u ^ 2) * (x2 + x3)
  set A2 := (1 + u ^ 2) * x2 + (u ^ 2 - 1) * x3 - 2 * u * y3
  set B2 := (1 + u ^ 2) * y2 + (u ^ 2 - 1) * y3 + 2 * u * x3
  have hden_pos : 0 < 8 * u * (3 - u ^ 2) * (1 + u ^ 2) := by
    have h1 : 0 < 3 - u ^ 2 := by linarith
    have h2 : 0 < 1 + u ^ 2 := by positivity
    positivity
  have h3u_pos : 0 < 3 - u ^ 2 := by linarith
  have hsos :
      8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
        ((sqNorm v1 + sqNorm v2 + sqNorm v3) / (4 * u) -
          (cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 -
          b3 * sqNorm (vadd (vadd v1 v2) v3)) =
      A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
    dsimp only [b3, sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
    field_simp [hu0.ne', h3u_pos.ne']
    ring
  have hrhs_nn : 0 ≤ A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by positivity
  have hq_nn : 0 ≤ (sqNorm v1 + sqNorm v2 + sqNorm v3) / (4 * u) -
      (cross v1 v2 + cross v1 v3 + cross v2 v3) / 2 -
      b3 * sqNorm (vadd (vadd v1 v2) v3) := by
    nlinarith
  linarith

/-- **Single-Edge Shared-Chain Half-Tax Bound (`κ_3 / 3 = 7 / 60`)**:
for ALL `0 < u ≤ 1 / √3` and `0 ≤ l ≤ 2`,
`l² / (4u) - (1/2) edgeFaceTax l ≤ 1 / u - 7 / 60`. -/
private theorem three_edge_half_tax_single {u l : ℝ}
    (hu0 : 0 < u) (hu : u ≤ 1 / Real.sqrt 3) (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    l ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l ≤ 1 / u - 7 / 60 := by
  have hu7 : u ≤ 7 / 12 := by
    have h1 : 1 / Real.sqrt 3 ≤ 7 / 12 := by
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_le_div_iff₀ hsq3 (by norm_num)]
      have hsq : (12 : ℝ) ^ 2 ≤ (7 * Real.sqrt 3) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    exact hu.trans h1
  have hdiff_le : (l ^ 2 - 4) / (4 * u) ≤ (3 / 7 : ℝ) * (l ^ 2 - 4) := by
    have hnum_np : l ^ 2 - 4 ≤ 0 := by nlinarith
    have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : (l ^ 2 - 4) * (1 / (4 * u)) ≤ (l ^ 2 - 4) * (1 / (4 * (7 / 12))) :=
      mul_le_mul_of_nonpos_left h1 hnum_np
    have heq1 : (l ^ 2 - 4) / (4 * u) = (l ^ 2 - 4) * (1 / (4 * u)) := by ring
    have heq2 : (l ^ 2 - 4) * (1 / (4 * (7 / 12))) = (3 / 7 : ℝ) * (l ^ 2 - 4) := by ring
    linarith
  set s : ℝ := l / 2
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs_ub : s ≤ 1 - c ^ 2 / 2 := by
    have hsq : s ^ 2 ≤ (1 - c ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (c ^ 2)]
    have hnn : 0 ≤ 1 - c ^ 2 / 2 := by nlinarith
    nlinarith
  have hsc_ub : s * c ≤ c := by nlinarith
  have hquad : -(24 / 7 : ℝ) * c ^ 2 + s + s * c ≤ 117 / 110 := by
    have hsq : 0 ≤ (c - 7 / 55) ^ 2 := sq_nonneg _
    nlinarith
  have h117_lt : (117 / 110 : ℝ) ≤ A0 - 7 / 30 := by
    linarith [A0_bounds.1]
  have htax_eq : edgeFaceTax l = A0 - (s + s * c) := by
    rw [edgeFaceTax_eq hl0 hl2]
    have h1 : 4 - l ^ 2 = 4 * (1 - s ^ 2) := by dsimp [s]; ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    dsimp [s, c]; ring
  have hl2_eq : l ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
  have hmain : (l ^ 2 - 4) / (4 * u) - (1 / 2) * edgeFaceTax l ≤ -(7 / 60 : ℝ) := by
    rw [htax_eq]
    have hstep1 : (3 / 7 : ℝ) * (l ^ 2 - 4) = -(12 / 7 : ℝ) * c ^ 2 := by rw [hl2_eq]; ring
    linarith
  have hsplit : l ^ 2 / (4 * u) - 1 / u = (l ^ 2 - 4) / (4 * u) := by
    field_simp [hu0.ne']
  linarith

/-- Capped 3-edge chain area envelope `F̄_3(x)` (`3√3` on `x ≤ 4`, `threeEdgeCapF3 x` on `x > 4`). -/
noncomputable def threeEdgeFbar3 (x : ℝ) : ℝ :=
  if x ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 x

private theorem threeEdgeCapF3_at_four : threeEdgeCapF3 4 = 3 * Real.sqrt 3 := by
  unfold threeEdgeCapF3
  have h1 : ((4 : ℝ) + 2) ^ 3 * (6 - 4) = 144 * 3 := by norm_num
  rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 144 = 12 by norm_num]; ring

private theorem threeEdgeCapF3_hasDerivAt {x : ℝ} (hx0 : -2 < x) (hx6 : x < 6) :
    HasDerivAt threeEdgeCapF3 (threeEdgeCapF3Deriv x) x := by
  have hx2p : 0 < x + 2 := by linarith
  have h6xp : 0 < 6 - x := by linarith
  have hinner_pos : 0 < (x + 2) ^ 3 * (6 - x) := by positivity
  have hp1 : HasDerivAt (fun t : ℝ => (t + 2) ^ 3) (3 * (x + 2) ^ 2) x := by
    have h := ((hasDerivAt_id' x).fun_add (hasDerivAt_const x (2 : ℝ))).fun_pow 3
    convert h using 1; ring
  have hp2 : HasDerivAt (fun t : ℝ => 6 - t) (-1) x := by
    have h := (hasDerivAt_const x (6 : ℝ)).fun_sub (hasDerivAt_id' x)
    convert h using 1; ring
  have hprod : HasDerivAt (fun t : ℝ => (t + 2) ^ 3 * (6 - t))
      (3 * (x + 2) ^ 2 * (6 - x) + (x + 2) ^ 3 * (-1)) x := hp1.fun_mul hp2
  have hsqrt := hprod.sqrt hinner_pos.ne'
  have hdiv := hsqrt.div_const (4 : ℝ)
  refine hdiv.congr_deriv ?_
  unfold threeEdgeCapF3Deriv
  have hsr_eq : Real.sqrt ((x + 2) ^ 3 * (6 - x)) = (x + 2) * Real.sqrt ((x + 2) * (6 - x)) := by
    rw [show (x + 2) ^ 3 * (6 - x) = (x + 2) ^ 2 * ((x + 2) * (6 - x)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx2p.le]
  have hsr_div : Real.sqrt ((x + 2) / (6 - x)) = Real.sqrt ((x + 2) * (6 - x)) / (6 - x) := by
    rw [Real.sqrt_div hx2p.le, Real.sqrt_mul hx2p.le]
    have hsq : Real.sqrt (6 - x) ^ 2 = 6 - x := Real.sq_sqrt h6xp.le
    have hne : Real.sqrt (6 - x) ≠ 0 := (Real.sqrt_pos.mpr h6xp).ne'
    field_simp [hne, h6xp.ne']; rw [hsq]
  rw [hsr_eq, hsr_div]
  have hsr_ne : Real.sqrt ((x + 2) * (6 - x)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hx2p h6xp)).ne'
  field_simp [hx2p.ne', h6xp.ne', hsr_ne]
  have hsq : Real.sqrt ((x + 2) * (6 - x)) ^ 2 = (x + 2) * (6 - x) := Real.sq_sqrt (mul_pos hx2p h6xp).le
  rw [hsq]; ring

private theorem threeEdgeFbar3_anti : AntitoneOn threeEdgeFbar3 (Set.Icc 0 6) := by
  have hanti_46 : AntitoneOn threeEdgeCapF3 (Set.Icc 4 6) := by
    have hcont : ContinuousOn threeEdgeCapF3 (Set.Icc 4 6) := by
      unfold threeEdgeCapF3; fun_prop
    apply antitoneOn_of_deriv_nonpos (convex_Icc 4 6) hcont
    · intro x hx; rw [interior_Icc] at hx
      exact (threeEdgeCapF3_hasDerivAt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(threeEdgeCapF3_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
      unfold threeEdgeCapF3Deriv
      have h1 : 4 - x ≤ 0 := by linarith [hx.1]
      have h2 : 0 ≤ Real.sqrt ((x + 2) / (6 - x)) := Real.sqrt_nonneg _
      nlinarith
  intro x hx y hy hxy
  unfold threeEdgeFbar3
  split_ifs with hy4 hx4 hx4
  · exact le_rfl
  · exfalso; linarith
  · rw [← threeEdgeCapF3_at_four]
    exact hanti_46 ⟨le_rfl, by norm_num⟩ ⟨by linarith, hy.2⟩ (by linarith)
  · exact hanti_46 ⟨by linarith, hx.2⟩ ⟨by linarith, hy.2⟩ hxy

/-- **Exact 3-Edge Shared-Chain Area-Tax Inequality (`κ_3 = 7 / 20`)**:
for any 4 points `p0, p1, p2, p3` with step lengths `l1, l2, l3 ≤ 2` and chord `x = |p3 - p0|`,
`x ≤ 6` AND
`(cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - (1/2)(q(l1) + q(l2) + q(l3)) ≤ F̄_3(x) - 7/20`. -/
theorem three_edge_chain_area_tax_bound (p0 p1 p2 p3 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) (hl3 : length (vsub p3 p2) ≤ 2) :
    let l1 := length (vsub p1 p0)
    let l2 := length (vsub p2 p1)
    let l3 := length (vsub p3 p2)
    let x := length (vsub p3 p0)
    x ≤ 6 ∧
    (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 -
      (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2 + edgeFaceTax l3) ≤
      threeEdgeFbar3 x - 7 / 20 := by
  intro l1 l2 l3 x
  set w1 : Point := vsub p2 p3
  set w2 : Point := vsub p1 p2
  set w3 : Point := vsub p0 p1
  have hw1_len : length w1 = l3 := by
    dsimp [l3, w1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2_len : length w2 = l2 := by
    dsimp [l2, w2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw3_len : length w3 = l1 := by
    dsimp [l1, w3]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw_sum : vadd (vadd w1 w2) w3 = vsub p0 p3 := by
    ext <;> dsimp [w1, w2, w3, vadd, vsub] <;> ring
  have hx_eq : length (vadd (vadd w1 w2) w3) = x := by
    rw [hw_sum]; dsimp [x]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_le6 : x ≤ 6 := by
    rw [← hx_eq]
    have h1 := ob2_triangle_le (vadd w1 w2) w3
    have h2 := ob2_triangle_le w1 w2
    linarith [hw1_len, hw2_len, hw3_len]
  have hcr_eq : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 := by
    dsimp [w1, w2, w3, cross, vsub]; ring
  refine ⟨hx_le6, ?_⟩
  have hsq1 : sqNorm w1 = l3 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l2 ^ 2 := by rw [← hw2_len, length_sq]
  have hsq3 : sqNorm w3 = l1 ^ 2 := by rw [← hw3_len, length_sq]
  have hsqx : sqNorm (vadd (vadd w1 w2) w3) = x ^ 2 := by rw [← hx_eq, length_sq]
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 / Real.sqrt 3 →
      (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 -
        (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2 + edgeFaceTax l3) ≤
        3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 - 7 / 20 := by
    intro u hu0 hu
    have hu3 : u ^ 2 < 3 := by
      have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
      linarith
    have hsos := three_edge_schur_sos hu0 hu3 w1 w2 w3
    dsimp only at hsos
    rw [hcr_eq, hsq1, hsq2, hsq3, hsqx] at hsos
    have ht1 := three_edge_half_tax_single hu0 hu (length_nonneg _) hl1
    have ht2 := three_edge_half_tax_single hu0 hu (length_nonneg _) hl2
    have ht3 := three_edge_half_tax_single hu0 hu (length_nonneg _) hl3
    change l1 ^ 2 / (4 * u) - 1 / 2 * edgeFaceTax l1 ≤ 1 / u - 7 / 60 at ht1
    change l2 ^ 2 / (4 * u) - 1 / 2 * edgeFaceTax l2 ≤ 1 / u - 7 / 60 at ht2
    change l3 ^ 2 / (4 * u) - 1 / 2 * edgeFaceTax l3 ≤ 1 / u - 7 / 60 at ht3
    have hsum_div : (l3 ^ 2 + l2 ^ 2 + l1 ^ 2) / (4 * u) =
        l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) + l3 ^ 2 / (4 * u) := by ring
    have h3u : 1 / u + 1 / u + 1 / u = 3 / u := by ring
    linarith
  unfold threeEdgeFbar3
  by_cases hx4 : x ≤ 4
  · simp only [hx4, ↓reduceIte]
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hb0 : (1 - 3 * (1 / Real.sqrt 3) ^ 2) = 0 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    have h3u : 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 := by
      field_simp [hsq3_pos.ne']
    rw [hb0, zero_div, zero_mul, sub_zero, h3u] at h
    exact h
  · simp only [hx4, ↓reduceIte]
    push Not at hx4
    by_cases hx6 : x < 6
    · set u : ℝ := Real.sqrt ((6 - x) / (x + 2))
      have h6x : 0 < 6 - x := by linarith
      have hx2 : 0 < x + 2 := by linarith
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos h6x hx2)
      have hu2 : u ^ 2 = (6 - x) / (x + 2) := Real.sq_sqrt (div_pos h6x hx2).le
      have hu_le : u ≤ 1 / Real.sqrt 3 := by
        have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hinv_pos : 0 < 1 / Real.sqrt 3 := by positivity
        have hsq_le : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
          rw [hu2, div_pow, one_pow, Real.sq_sqrt (by norm_num), div_le_div_iff₀ hx2 (by norm_num)]
          linarith
        nlinarith
      have h := hgen u hu0 hu_le
      have hval : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 = threeEdgeCapF3 x := by
        unfold threeEdgeCapF3
        have h3u : 3 - u ^ 2 = 4 * x / (x + 2) := by rw [hu2]; field_simp [hx2.ne']; ring
        have h13u : 1 - 3 * u ^ 2 = (4 * x - 16) / (x + 2) := by rw [hu2]; field_simp [hx2.ne']; ring
        have h3u_ne : 3 - u ^ 2 ≠ 0 := by rw [h3u]; positivity
        have hnum : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 =
            (x + 2) ^ 2 / (4 * u) * ((6 - x) / (x + 2)) := by
          rw [h3u, h13u]
          field_simp [hu0.ne', hx2.ne', (show x ≠ 0 by linarith)]
          ring
        rw [hnum, ← hu2]
        have h1 : (x + 2) ^ 2 / (4 * u) * u ^ 2 = (x + 2) ^ 2 * u / 4 := by
          field_simp [hu0.ne']
        rw [h1]
        have hsr : (x + 2) ^ 2 * u = Real.sqrt ((x + 2) ^ 3 * (6 - x)) := by
          dsimp [u]
          rw [← Real.sqrt_sq (show 0 ≤ (x + 2) ^ 2 by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hx2.ne']
        rw [hsr]
      rwa [hval] at h
    · -- Endpoint `x = 6`: `l1 = l2 = l3 = 2`, collinear (`cross = 0`), and `-(3/2)(A0 - 1) ≤ -7/20`.
      have hx_eq6 : x = 6 := le_antisymm hx_le6 (not_lt.mp hx6)
      have hl1_eq2 : l1 = 2 := by
        have h1 := ob2_triangle_le (vadd w1 w2) w3
        have h2 := ob2_triangle_le w1 w2
        linarith [hx_eq, hw1_len, hw2_len, hw3_len]
      have hl2_eq2 : l2 = 2 := by
        have h1 := ob2_triangle_le (vadd w1 w2) w3
        have h2 := ob2_triangle_le w1 w2
        linarith [hx_eq, hw1_len, hw2_len, hw3_len]
      have hl3_eq2 : l3 = 2 := by
        have h1 := ob2_triangle_le (vadd w1 w2) w3
        have h2 := ob2_triangle_le w1 w2
        linarith [hx_eq, hw1_len, hw2_len, hw3_len]
      have hcr_zero : cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 = 0 := by
        rw [← hcr_eq]
        -- Since `|w1 + w2 + w3| = 6 = |w1| + |w2| + |w3|` with `|w1|=|w2|=|w3|=2`, all `w_i` are equal.
        have hdot_le : ∀ a b : Point, length a = 2 → length b = 2 → dot a b ≤ 4 := fun a b ha hb => by
          have := ob2_dot_le a b; rw [ha, hb] at this; linarith
        have hsum_sq : sqNorm (vadd (vadd w1 w2) w3) =
            sqNorm w1 + sqNorm w2 + sqNorm w3 + 2 * dot w1 w2 + 2 * dot w1 w3 + 2 * dot w2 w3 := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [hsqx, hx_eq6, hsq1, hsq2, hsq3, hl1_eq2, hl2_eq2, hl3_eq2] at hsum_sq
        have hd12 : dot w1 w2 = 4 := by
          linarith [hdot_le w1 w2 (hw1_len.trans hl3_eq2) (hw2_len.trans hl2_eq2),
            hdot_le w1 w3 (hw1_len.trans hl3_eq2) (hw3_len.trans hl1_eq2),
            hdot_le w2 w3 (hw2_len.trans hl2_eq2) (hw3_len.trans hl1_eq2)]
        have hd13 : dot w1 w3 = 4 := by
          linarith [hdot_le w1 w2 (hw1_len.trans hl3_eq2) (hw2_len.trans hl2_eq2),
            hdot_le w1 w3 (hw1_len.trans hl3_eq2) (hw3_len.trans hl1_eq2),
            hdot_le w2 w3 (hw2_len.trans hl2_eq2) (hw3_len.trans hl1_eq2)]
        have hd23 : dot w2 w3 = 4 := by
          linarith [hdot_le w1 w2 (hw1_len.trans hl3_eq2) (hw2_len.trans hl2_eq2),
            hdot_le w1 w3 (hw1_len.trans hl3_eq2) (hw3_len.trans hl1_eq2),
            hdot_le w2 w3 (hw2_len.trans hl2_eq2) (hw3_len.trans hl1_eq2)]
        have hcr0 : ∀ a b : Point, sqNorm a = 4 → sqNorm b = 4 → dot a b = 4 → cross a b = 0 := by
          intro a b ha hb hab
          have hid : cross a b ^ 2 + dot a b ^ 2 = sqNorm a * sqNorm b := by
            dsimp [cross, dot, sqNorm]; ring
          nlinarith [sq_nonneg (cross a b)]
        have h1 := hcr0 w1 w2 (by rw [hsq1, hl3_eq2]; norm_num) (by rw [hsq2, hl2_eq2]; norm_num) hd12
        have h2 := hcr0 w1 w3 (by rw [hsq1, hl3_eq2]; norm_num) (by rw [hsq3, hl1_eq2]; norm_num) hd13
        have h3 := hcr0 w2 w3 (by rw [hsq2, hl2_eq2]; norm_num) (by rw [hsq3, hl1_eq2]; norm_num) hd23
        linarith
      rw [hcr_zero, zero_div, hl1_eq2, hl2_eq2, hl3_eq2, hx_eq6]
      have hf6 : threeEdgeCapF3 6 = 0 := by unfold threeEdgeCapF3; norm_num
      have hq2 : edgeFaceTax 2 = A0 - 1 := by
        rw [edgeFaceTax_eq (by norm_num) le_rfl]; norm_num
      rw [hf6, hq2]
      have hA0_gt : (129 / 100 : ℝ) < A0 := by linarith [A0_bounds.1]
      linarith

/-! #### Part 4B: Global Convexity & Tangent Bound for `Ψ_m(d)` -/

noncomputable def threeEdgeT (m : ℕ) (d : ℝ) : ℝ :=
  d / 2 - ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius

noncomputable def threeEdgeP (m : ℕ) (d : ℝ) : ℝ :=
  if threeEdgeT m d ≤ 0 then M0 ^ 2 else radialRho upperRadius (threeEdgeT m d) ^ 2

noncomputable def threeEdgeB (m : ℕ) (d : ℝ) : ℝ :=
  if threeEdgeT m d ≤ 0 then 0 else radialLogDeriv upperRadius (threeEdgeT m d)

noncomputable def threeEdgeZ (m : ℕ) (d : ℝ) : ℝ :=
  threeEdgeP m d * (1 - Real.cos d) / 2

noncomputable def threeEdgeZp (m : ℕ) (d : ℝ) : ℝ :=
  threeEdgeP m d * (threeEdgeB m d * (1 - Real.cos d) + Real.sin d) / 2

noncomputable def threeEdgePsi (m : ℕ) (d : ℝ) : ℝ :=
  let P := threeEdgeP m d
  let z := threeEdgeZ m d
  let val0 := P * Real.sin d / 2
  if z ≤ 4 then val0 - 3 * Real.sqrt 3 else val0 - threeEdgeCapF3 (2 * Real.sqrt z)

noncomputable def threeEdgePsiDeriv (m : ℕ) (d : ℝ) : ℝ :=
  let P := threeEdgeP m d
  let b := threeEdgeB m d
  let z := threeEdgeZ m d
  let zp := threeEdgeZp m d
  let der0 := P * (b * Real.sin d + Real.cos d) / 2
  if z ≤ 4 then der0
  else der0 - threeEdgeCapF3Deriv (2 * Real.sqrt z) * (zp / Real.sqrt z)

private theorem radialRho_zero_eq_M0 : radialRho upperRadius 0 = M0 := by
  unfold radialRho DiskCovering.Energy.SupportCapacity.radialT
    DiskCovering.Energy.SupportCapacity.outerRadius
    DiskCovering.Energy.SupportCapacity.radialRoot M0 Q0
  simp only [zero_div, mul_zero, Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq upperRadius_pos.le]
  field_simp [upperRadius_pos.ne']

private theorem radialLogDeriv_zero_eq_zero : radialLogDeriv upperRadius 0 = 0 := by
  unfold radialLogDeriv; simp

private theorem hasDerivAt_radialLogDeriv_exact {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < Real.arcsin upperRadius) :
    HasDerivAt (radialLogDeriv upperRadius)
      (upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))) t := by
  have hu := upperRadius_pos
  have hu1 := upperRadius_lt_one
  have hsin_lt : Real.sin t < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two upperRadius) ht1
    rwa [Real.sin_arcsin (by linarith) hu1.le] at h
  have hsin_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      ((ht1.le.trans (Real.arcsin_le_pi_div_two upperRadius)).trans (by linarith [Real.pi_pos]))
  have hrad_pos : 0 < upperRadius ^ 2 - Real.sin t ^ 2 := by nlinarith
  have hsr_pos : 0 < Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hnum : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hrad_d : HasDerivAt (fun x => upperRadius ^ 2 - Real.sin x ^ 2)
      (-2 * Real.sin t * Real.cos t) t := by
    have hs2 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have h := (Real.hasDerivAt_sin t).fun_pow 2; convert h using 1; ring
    have h := (hasDerivAt_const t (upperRadius ^ 2)).fun_sub hs2
    convert h using 1; ring
  have hden : HasDerivAt (fun x => Real.sqrt (upperRadius ^ 2 - Real.sin x ^ 2))
      ((-2 * Real.sin t * Real.cos t) / (2 * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2))) t :=
    hrad_d.sqrt hrad_pos.ne'
  have hq := hnum.fun_div hden hsr_pos.ne'
  refine hq.congr_deriv ?_
  have hsq : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ^ 2 = upperRadius ^ 2 - Real.sin t ^ 2 :=
    Real.sq_sqrt hrad_pos.le
  field_simp [hsr_pos.ne', hrad_pos.ne']
  rw [hsq]; ring

private theorem radialLogDeriv_deriv_ge {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < Real.arcsin upperRadius) :
    4 * (1 + radialLogDeriv upperRadius t ^ 2) ≤
      upperRadius ^ 2 * Real.cos t /
        ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) := by
  have hu := upperRadius_pos
  have hu1 := upperRadius_lt_one
  have hu_le : upperRadius ≤ 22 / 100 := by unfold upperRadius upperRadiusQ; norm_num
  have hsin_lt : Real.sin t < upperRadius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two upperRadius) ht1
    rwa [Real.sin_arcsin (by linarith) hu1.le] at h
  have hsin_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      ((ht1.le.trans (Real.arcsin_le_pi_div_two upperRadius)).trans (by linarith [Real.pi_pos]))
  have hrad_pos : 0 < upperRadius ^ 2 - Real.sin t ^ 2 := by nlinarith
  have hsr_pos : 0 < Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hsr_le : Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) ≤ upperRadius :=
    calc Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)
        ≤ Real.sqrt (upperRadius ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = upperRadius := Real.sqrt_sq hu.le
  have hcos_ge : (97 / 100 : ℝ) ≤ Real.cos t := by
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
        ht1.le.trans (Real.arcsin_le_pi_div_two upperRadius)⟩
    have hsq : (97 / 100 : ℝ) ^ 2 ≤ Real.cos t ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    nlinarith
  have hb2_eq : 1 + radialLogDeriv upperRadius t ^ 2 =
      upperRadius ^ 2 / (upperRadius ^ 2 - Real.sin t ^ 2) := by
    unfold radialLogDeriv
    rw [div_pow, Real.sq_sqrt hrad_pos.le]
    field_simp [hrad_pos.ne']
    ring
  rw [hb2_eq]
  have hfac : (4 : ℝ) ≤ Real.cos t / Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2) := by
    rw [le_div_iff₀ hsr_pos]
    nlinarith
  have hrew : upperRadius ^ 2 * Real.cos t /
      ((upperRadius ^ 2 - Real.sin t ^ 2) * Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) =
      (upperRadius ^ 2 / (upperRadius ^ 2 - Real.sin t ^ 2)) *
        (Real.cos t / Real.sqrt (upperRadius ^ 2 - Real.sin t ^ 2)) :=
    (div_mul_div_comm _ _ _ _).symm
  rw [hrew]
  have hpos : 0 ≤ upperRadius ^ 2 / (upperRadius ^ 2 - Real.sin t ^ 2) := by positivity
  nlinarith

private theorem threeEdge_sin1_sin2_bounds :
    (838 / 1000 : ℝ) < Real.sin 1 ∧ (83 / 100 : ℝ) < Real.sin 2 := by
  have hs14_lt : Real.sin (1 / 4) < 1 / 4 := Real.sin_lt (by norm_num)
  have hs14_nn : 0 ≤ Real.sin (1 / 4) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc12_gt : (7 / 8 : ℝ) < Real.cos (1 / 2) := by
    have h := Real.cos_two_mul' (1 / 4)
    have h1 : Real.cos (2 * (1 / 4 : ℝ)) = 1 - 2 * Real.sin (1 / 4) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (1 / 4)
      linarith
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h1
    nlinarith
  have hs12_gt : (23 / 48 : ℝ) < Real.sin (1 / 2) := by
    have h := Real.sin_gt_sub_cube (x := (1 / 2 : ℝ)) (by norm_num)
    linarith
  have hs1_gt : (838 / 1000 : ℝ) < Real.sin 1 := by
    have h := Real.sin_two_mul (1 / 2)
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h
    nlinarith
  have hs12_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
  have hs12_nn : 0 ≤ Real.sin (1 / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hc1_gt : (1 / 2 : ℝ) < Real.cos 1 := by
    have h1 : Real.cos (2 * (1 / 2 : ℝ)) = 1 - 2 * Real.sin (1 / 2) ^ 2 := by
      have h := Real.cos_two_mul' (1 / 2)
      have hsc := Real.sin_sq_add_cos_sq (1 / 2)
      linarith
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h1
    nlinarith
  have hs2_gt : (83 / 100 : ℝ) < Real.sin 2 := by
    have h := Real.sin_two_mul 1
    rw [show 2 * (1 : ℝ) = 2 by norm_num] at h
    nlinarith
  exact ⟨hs1_gt, hs2_gt⟩

private theorem threeEdgeP_ge_M0_sq (m : ℕ) {d : ℝ} (hd : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius) :
    M0 ^ 2 ≤ threeEdgeP m d := by
  unfold threeEdgeP
  split_ifs with ht
  · exact le_rfl
  · push Not at ht
    have hu := upperRadius_pos
    have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
    have ht_le : threeEdgeT m d ≤ Real.arcsin upperRadius := by
      unfold threeEdgeT
      have h1 : (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
        cases m with
        | zero => simp
        | succ k => push_cast; ring_nf; exact le_rfl
      nlinarith [Real.arcsin_nonneg.mpr hu.le]
    have hmono := (strictMonoOn_radialRho hu hu27).monotoneOn
      ⟨le_rfl, Real.arcsin_nonneg.mpr hu.le⟩ ⟨ht.le, ht_le⟩ ht.le
    rw [radialRho_zero_eq_M0] at hmono
    have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    nlinarith

private theorem threeEdge_d_lt_two_of_z_le_nine {m : ℕ} (hm9 : m ≤ 9) {d : ℝ}
    (hd0 : 0 ≤ d) (hdM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius)
    (hz9 : threeEdgeZ m d ≤ 9) :
    d < 2 ∧ 2 * Real.sin (d / 2) < 17 / 10 ∧
    (Real.pi / 2 ≤ d → (83 / 100 : ℝ) ≤ Real.sin d) := by
  have hu := upperRadius_pos
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hα_lt : Real.arcsin upperRadius < 22 / 100 := by
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
    have h1 := alpha30Iv_contains.2
    have h2 : (alpha30Iv.hi : ℝ) / (S : ℝ) < 22 / 100 := by
      rw [div_lt_div_iff₀ hSR (by norm_num)]
      exact_mod_cast (show 100 * alpha30Iv.hi < 22 * S by decide)
    exact lt_of_le_of_lt h1 h2
  have hd_lt4 : d < 4 := by
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    nlinarith [Real.arcsin_nonneg.mpr hu.le]
  have hP_ge : M0 ^ 2 ≤ threeEdgeP m d := threeEdgeP_ge_M0_sq m hdM
  have h1mc : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
    have h := Real.cos_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (d / 2)
    linarith
  have hsin_sq : Real.sin (d / 2) ^ 2 ≤ 9 / M0 ^ 2 := by
    unfold threeEdgeZ at hz9
    rw [h1mc] at hz9
    have hP_pos : 0 < threeEdgeP m d := by nlinarith
    have h1 : M0 ^ 2 * Real.sin (d / 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg (Real.sin (d / 2))]
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsin_nn : 0 ≤ Real.sin (d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])
  have hsin_lt : Real.sin (d / 2) < 838 / 1000 := by
    have h1 : (9 : ℝ) / M0 ^ 2 < (838 / 1000 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hsin1_ge : (838 / 1000 : ℝ) < Real.sin 1 := threeEdge_sin1_sin2_bounds.1
  have hd_lt2 : d < 2 := by
    by_contra hge; push Not at hge
    have hhalf_ge : (1 : ℝ) ≤ d / 2 := by linarith
    have hhalf_le : d / 2 ≤ Real.pi - 1 := by linarith [Real.pi_gt_three]
    have hsin_ge : Real.sin 1 ≤ Real.sin (d / 2) := by
      rcases le_total (d / 2) (Real.pi / 2) with hle | hge2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hhalf_ge
      · rw [← Real.sin_pi_sub (d / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
    linarith
  refine ⟨hd_lt2, by linarith, fun hpi2 => ?_⟩
  have hsin2_gt : (83 / 100 : ℝ) < Real.sin 2 := threeEdge_sin1_sin2_bounds.2
  have hsin_ge2 : Real.sin 2 ≤ Real.sin d := by
    rw [← Real.sin_pi_sub 2, ← Real.sin_pi_sub d]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_pos]) (by linarith)
  linarith

/-- Exact `HasDerivAt` for `threeEdgeP m`, `threeEdgeZ m`, and `threeEdgePsi m` on the interior
domain `0 < d < 2 * m * arcsin upperRadius`, `threeEdgeZ m d < 9`. -/
private theorem threeEdgeP_hasDerivAt (m : ℕ) {d : ℝ}
    (hdM : d < 2 * (m : ℝ) * Real.arcsin upperRadius) :
    HasDerivAt (threeEdgeP m) (threeEdgeP m d * threeEdgeB m d) d := by
  have hu := upperRadius_pos
  have hu1 := upperRadius_lt_one
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have hT_lt : threeEdgeT m d < Real.arcsin upperRadius := by
    unfold threeEdgeT
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero] at hdM ⊢
      linarith [Real.arcsin_nonneg.mpr hu.le]
    | succ k =>
      push_cast at hdM ⊢
      linarith
  have hTd : HasDerivAt (threeEdgeT m) (1 / 2) d := by
    unfold threeEdgeT
    have h := ((hasDerivAt_id' d).div_const (2 : ℝ)).fun_sub
      (hasDerivAt_const d (((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius))
    convert h using 1; ring
  have hrad_of_t : ∀ t : ℝ, 0 ≤ t → t < Real.arcsin upperRadius →
      Real.sin t ^ 2 < upperRadius ^ 2 := by
    intro t ht0 ht1
    have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two upperRadius) ht1
    rw [Real.sin_arcsin (by linarith) hu1.le] at hs
    have hsnn := Real.sin_nonneg_of_nonneg_of_le_pi ht0
      ((ht1.le.trans (Real.arcsin_le_pi_div_two upperRadius)).trans (by linarith [Real.pi_pos]))
    nlinarith
  by_cases ht_lt : threeEdgeT m d < 0
  · have hev : threeEdgeP m =ᶠ[nhds d] fun _ => M0 ^ 2 := by
      have hopen : IsOpen {x : ℝ | threeEdgeT m x < 0} :=
        isOpen_lt (by unfold threeEdgeT; fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds ht_lt] with x hx
      unfold threeEdgeP; simp [hx.le]
    have h := (hasDerivAt_const d (M0 ^ 2)).congr_of_eventuallyEq hev
    convert h using 1
    unfold threeEdgeB; simp [ht_lt.le]
  · push Not at ht_lt
    by_cases ht_pos : 0 < threeEdgeT m d
    · have hev : threeEdgeP m =ᶠ[nhds d] fun x => radialRho upperRadius (threeEdgeT m x) ^ 2 := by
        have hopen : IsOpen {x : ℝ | 0 < threeEdgeT m x} :=
          isOpen_lt continuous_const (by unfold threeEdgeT; fun_prop)
        filter_upwards [hopen.mem_nhds ht_pos] with x hx
        unfold threeEdgeP; simp [not_le.mpr hx]
      have hrho : HasDerivAt (fun x => radialRho upperRadius (threeEdgeT m x))
          (radialLogDeriv upperRadius (threeEdgeT m d) * radialRho upperRadius (threeEdgeT m d) * (1 / 2)) d :=
        (hasDerivAt_radialRho hu.ne' (hrad_of_t _ ht_pos.le hT_lt)).comp d hTd
      have hsq := (hrho.fun_pow 2).congr_of_eventuallyEq hev
      refine hsq.congr_deriv ?_
      unfold threeEdgeP threeEdgeB; simp [not_le.mpr ht_pos]; ring
    · -- Seam `threeEdgeT m d = 0`: both left and right derivatives equal `0`.
      have ht0 : threeEdgeT m d = 0 := le_antisymm (not_lt.mp ht_pos) ht_lt
      have hrho0 : HasDerivAt (fun x => radialRho upperRadius (threeEdgeT m x))
          (radialLogDeriv upperRadius (threeEdgeT m d) * radialRho upperRadius (threeEdgeT m d) * (1 / 2)) d :=
        (hasDerivAt_radialRho hu.ne' (hrad_of_t (threeEdgeT m d) ht0.ge hT_lt)).comp d hTd
      have hsq0 : HasDerivAt (fun x => radialRho upperRadius (threeEdgeT m x) ^ 2) 0 d := by
        have h := hrho0.fun_pow 2
        refine h.congr_deriv ?_
        rw [ht0, radialLogDeriv_zero_eq_zero]; ring
      have hL : HasDerivWithinAt (threeEdgeP m) 0 (Set.Iic d) d := by
        have h := (hasDerivAt_const d (M0 ^ 2)).hasDerivWithinAt (s := Set.Iic d)
        refine h.congr (fun x hx => ?_) (by unfold threeEdgeP; simp [ht0])
        unfold threeEdgeP
        have hx0 : threeEdgeT m x ≤ 0 := by unfold threeEdgeT at ht0 ⊢; linarith [Set.mem_Iic.mp hx]
        simp [hx0]
      have hR : HasDerivWithinAt (threeEdgeP m) 0 (Set.Ici d) d := by
        refine hsq0.hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · unfold threeEdgeP
          split_ifs with hx0
          · have hxe : threeEdgeT m x = 0 := by
              unfold threeEdgeT at ht0 hx0 ⊢; linarith [Set.mem_Ici.mp hx]
            rw [hxe, radialRho_zero_eq_M0]
          · rfl
        · unfold threeEdgeP; simp [ht0, radialRho_zero_eq_M0]
      have h0 : HasDerivAt (threeEdgeP m) 0 d :=
        hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := d)]; exact hL.union hR)
      convert h0 using 1
      unfold threeEdgeB; simp [ht0]

private theorem threeEdgePsi_hasDerivAt {m : ℕ} (hm9 : m ≤ 9) {d : ℝ}
    (hd0 : 0 < d) (hdM : d < 2 * (m : ℝ) * Real.arcsin upperRadius) (hz9 : threeEdgeZ m d < 9) :
    HasDerivAt (threeEdgePsi m) (threeEdgePsiDeriv m d) d := by
  have hP := threeEdgeP_hasDerivAt m hdM
  have hP_pos : 0 < threeEdgeP m d := by
    have h := threeEdgeP_ge_M0_sq m hdM.le
    have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
    nlinarith
  have hd_lt2 := (threeEdge_d_lt_two_of_z_le_nine hm9 hd0.le hdM.le hz9.le).1
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_gt_three])
  have h1mc_pos : 0 < 1 - Real.cos d := by
    have hlt : Real.cos d < 1 := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hd0
      rwa [Real.cos_zero] at h
    linarith
  have hz_pos : 0 < threeEdgeZ m d := by unfold threeEdgeZ; positivity
  have hval0 : HasDerivAt (fun x => threeEdgeP m x * Real.sin x / 2)
      (threeEdgeP m d * (threeEdgeB m d * Real.sin d + Real.cos d) / 2) d := by
    have h := (hP.fun_mul (Real.hasDerivAt_sin d)).div_const (2 : ℝ)
    convert h using 1; ring
  have hz_d : HasDerivAt (threeEdgeZ m) (threeEdgeZp m d) d := by
    have h1mc : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin d) d := by
      have h := (hasDerivAt_const d (1 : ℝ)).fun_sub (Real.hasDerivAt_cos d)
      convert h using 1; ring
    have h := (hP.fun_mul h1mc).div_const (2 : ℝ)
    refine h.congr_deriv ?_; unfold threeEdgeZp; ring
  have hsr_z : HasDerivAt (fun x => 2 * Real.sqrt (threeEdgeZ m x))
      (threeEdgeZp m d / Real.sqrt (threeEdgeZ m d)) d := by
    have h := (hz_d.sqrt hz_pos.ne').const_mul (2 : ℝ)
    convert h using 1; field_simp [(Real.sqrt_pos.mpr hz_pos).ne']
  have hF3_comp : HasDerivAt (fun x => threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m x)))
      (threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m d)) *
        (threeEdgeZp m d / Real.sqrt (threeEdgeZ m d))) d := by
    have h2sr_lt6 : 2 * Real.sqrt (threeEdgeZ m d) < 6 := by
      have h : Real.sqrt (threeEdgeZ m d) < 3 := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_lt_sqrt hz_pos.le hz9
      linarith
    exact (threeEdgeCapF3_hasDerivAt (by linarith [Real.sqrt_nonneg (threeEdgeZ m d)]) h2sr_lt6).comp d hsr_z
  by_cases hz4 : threeEdgeZ m d < 4
  · have hev : threeEdgePsi m =ᶠ[nhds d] fun x => threeEdgeP m x * Real.sin x / 2 - 3 * Real.sqrt 3 := by
      filter_upwards [hz_d.continuousAt.eventually (Iio_mem_nhds hz4)] with x hx
      unfold threeEdgePsi; simp [hx.le]
    have h := (hval0.fun_sub (hasDerivAt_const d (3 * Real.sqrt 3))).congr_of_eventuallyEq hev
    convert h using 1
    unfold threeEdgePsiDeriv; simp [hz4.le]
  · push Not at hz4
    by_cases hz_gt4 : 4 < threeEdgeZ m d
    · have hev : threeEdgePsi m =ᶠ[nhds d] fun x =>
          threeEdgeP m x * Real.sin x / 2 - threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m x)) := by
        filter_upwards [hz_d.continuousAt.eventually (Ioi_mem_nhds hz_gt4)] with x hx
        unfold threeEdgePsi; simp [not_le.mpr hx]
      have h := (hval0.fun_sub hF3_comp).congr_of_eventuallyEq hev
      convert h using 1
      unfold threeEdgePsiDeriv; simp [not_le.mpr hz_gt4]
    · -- Seam `threeEdgeZ m d = 4`: `F3(4) = 3√3` and `F3'(4) = 0`, so BOTH left and right derivatives equal `der0`.
      have hz_eq4 : threeEdgeZ m d = 4 := le_antisymm (not_lt.mp hz_gt4) hz4
      have h2sr4 : 2 * Real.sqrt (threeEdgeZ m d) = 4 := by rw [hz_eq4]; norm_num
      have hF3p4 : threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m d)) = 0 := by
        rw [h2sr4]; unfold threeEdgeCapF3Deriv; ring
      have hzp_pos : 0 < threeEdgeZp m d := by
        unfold threeEdgeZp
        have hb_nn : 0 ≤ threeEdgeB m d := by
          unfold threeEdgeB; split_ifs with ht
          · exact le_rfl
          · push Not at ht
            unfold radialLogDeriv
            have hT_lt : threeEdgeT m d < Real.arcsin upperRadius := by
              unfold threeEdgeT; cases m with
              | zero => simp at hdM; linarith [Real.arcsin_nonneg.mpr upperRadius_pos.le]
              | succ k => push_cast at hdM ⊢; linarith
            exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.le
              ((hT_lt.le.trans (Real.arcsin_le_pi_div_two _)).trans (by linarith [Real.pi_pos])))
              (Real.sqrt_nonneg _)
        have h1 : 0 ≤ threeEdgeB m d * (1 - Real.cos d) := mul_nonneg hb_nn h1mc_pos.le
        positivity
      -- Locally near `d`, `z(x) ≤ 4` for `x ≤ d` and `z(x) ≥ 4` for `x ≥ d` (since `z'(d) > 0`).
      have hmono_z : ∃ ε > 0, ∀ x, |x - d| < ε →
          (x ≤ d → threeEdgeZ m x ≤ 4) ∧ (d ≤ x → 4 ≤ threeEdgeZ m x) := by
        have hlim := hasDerivAt_iff_tendsto_slope.mp hz_d
        have hev := hlim.eventually (Ioi_mem_nhds hzp_pos)
        rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
        obtain ⟨ε, hε, hball⟩ := hev
        refine ⟨ε, hε, fun x hx => ?_⟩
        constructor
        · intro hxd
          rcases eq_or_lt_of_le hxd with rfl | hlt
          · exact hz_eq4.le
          · have hmem : x ∈ Metric.ball d ε ∩ {d}ᶜ := ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hx, hlt.ne⟩
            have hpos : 0 < slope (threeEdgeZ m) d x := hball hmem
            rw [slope_def_field, hz_eq4] at hpos
            have hneg : x - d < 0 := by linarith
            have hnum : threeEdgeZ m x - 4 < 0 := by
              by_contra hge; push Not at hge
              have := div_nonpos_of_nonneg_of_nonpos hge hneg.le; linarith
            linarith
        · intro hdx
          rcases eq_or_lt_of_le hdx with rfl | hlt
          · exact hz_eq4.ge
          · have hmem : x ∈ Metric.ball d ε ∩ {d}ᶜ := ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hx, hlt.ne'⟩
            have hpos : 0 < slope (threeEdgeZ m) d x := hball hmem
            rw [slope_def_field, hz_eq4] at hpos
            have hpos_d : 0 < x - d := by linarith
            have hnum : 0 < threeEdgeZ m x - 4 := by
              by_contra hle; push Not at hle
              have := div_nonpos_of_nonpos_of_nonneg hle hpos_d.le; linarith
            linarith
      obtain ⟨ε, hε, hside⟩ := hmono_z
      have hL : HasDerivWithinAt (threeEdgePsi m)
          (threeEdgeP m d * (threeEdgeB m d * Real.sin d + Real.cos d) / 2) (Set.Iic d) d := by
        have h := (hval0.fun_sub (hasDerivAt_const d (3 * Real.sqrt 3))).hasDerivWithinAt (s := Set.Iic d)
        have hev : threeEdgePsi m =ᶠ[nhdsWithin d (Set.Iic d)]
            fun x => threeEdgeP m x * Real.sin x / 2 - 3 * Real.sqrt 3 := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds d hε), self_mem_nhdsWithin] with x hx hxd
          have hz_le := (hside x (by rwa [← Real.dist_eq])).1 (Set.mem_Iic.mp hxd)
          unfold threeEdgePsi; simp [hz_le]
        simpa using h.congr_of_eventuallyEq hev (by unfold threeEdgePsi; simp [hz_eq4])
      have hR : HasDerivWithinAt (threeEdgePsi m)
          (threeEdgeP m d * (threeEdgeB m d * Real.sin d + Real.cos d) / 2) (Set.Ici d) d := by
        have h := (hval0.fun_sub hF3_comp).hasDerivWithinAt (s := Set.Ici d)
        rw [hF3p4, zero_mul, sub_zero] at h
        have hev : threeEdgePsi m =ᶠ[nhdsWithin d (Set.Ici d)]
            fun x => threeEdgeP m x * Real.sin x / 2 - threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m x)) := by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds d hε), self_mem_nhdsWithin] with x hx hdx
          have hz_ge := (hside x (by rwa [← Real.dist_eq])).2 (Set.mem_Ici.mp hdx)
          unfold threeEdgePsi
          dsimp only
          split_ifs with hle
          · have hze : threeEdgeZ m x = 4 := le_antisymm hle hz_ge
            rw [hze, show 2 * Real.sqrt 4 = 4 by norm_num, threeEdgeCapF3_at_four]
          · rfl
        exact h.congr_of_eventuallyEq hev (by
          unfold threeEdgePsi; simp [hz_eq4, show 2 * Real.sqrt 4 = 4 by norm_num, threeEdgeCapF3_at_four])
      have hD : HasDerivAt (threeEdgePsi m)
          (threeEdgeP m d * (threeEdgeB m d * Real.sin d + Real.cos d) / 2) d :=
        hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := d)]; exact hL.union hR)
      convert hD using 1
      unfold threeEdgePsiDeriv; simp [hz_eq4]

/-- Standalone flat-footprint curvature positivity (`P > 12`, `x ∈ (4, 6)`) via `p48_pos_on_Icc`. -/
private theorem threeEdge_flat_curv_pos {P x : ℝ} (hP : 12 < P) (hx4 : 4 < x) (hx6 : x < 6) :
    let f3pp : ℝ := (x ^ 2 - 8 * x + 4) / (2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)))
    let s : ℝ := Real.sqrt (4 * P - x ^ 2)
    0 < (-f3pp * s ^ 2 + threeEdgeCapF3Deriv x * x - x * s) / 4 := by
  intro f3pp s
  have h6xp : 0 < 6 - x := by linarith
  have hx2p : 0 < x + 2 := by linarith
  have h48_pos : 0 < 48 - x ^ 2 := by nlinarith
  set s0 : ℝ := Real.sqrt (48 - x ^ 2)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr h48_pos
  have hs0_sq : s0 ^ 2 = 48 - x ^ 2 := Real.sq_sqrt h48_pos.le
  have hs_ge : s0 ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hF3p_neg : threeEdgeCapF3Deriv x < 0 := by
    unfold threeEdgeCapF3Deriv
    have h1 : 4 - x < 0 := by linarith
    have h2 : 0 < Real.sqrt ((x + 2) / (6 - x)) := Real.sqrt_pos.mpr (div_pos hx2p h6xp)
    nlinarith
  have hf3pp_neg : f3pp < 0 := by
    dsimp [f3pp]
    have hnum : x ^ 2 - 8 * x + 4 < 0 := by nlinarith
    have hden : 0 < 2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos h6xp hx2p))
    exact div_neg_of_neg_of_pos hnum hden
  have hsr_eq : Real.sqrt ((x + 2) / (6 - x)) = Real.sqrt ((6 - x) * (x + 2)) / (6 - x) := by
    rw [Real.sqrt_div hx2p.le, Real.sqrt_mul h6xp.le]
    have hne : Real.sqrt (6 - x) ≠ 0 := (Real.sqrt_pos.mpr h6xp).ne'
    field_simp [hne, h6xp.ne']
    exact (Real.sq_sqrt h6xp.le).symm
  have hsr_ne : Real.sqrt ((6 - x) * (x + 2)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h6xp hx2p)).ne'
  have hnum_pos : 0 < -f3pp * (48 - x ^ 2) + threeEdgeCapF3Deriv x * x := by
    have hrew : -f3pp * (48 - x ^ 2) + threeEdgeCapF3Deriv x * x =
        (-(x ^ 2 - 8 * x + 4) * (48 - x ^ 2) + (4 - x) * x * (6 - x) * (x + 2)) /
          (2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2))) := by
      dsimp [f3pp]; unfold threeEdgeCapF3Deriv; rw [hsr_eq]
      field_simp [h6xp.ne', hsr_ne]
      rw [Real.sq_sqrt (mul_pos h6xp hx2p).le]; ring
    rw [hrew]
    have htop : 0 < -(x ^ 2 - 8 * x + 4) * (48 - x ^ 2) + (4 - x) * x * (6 - x) * (x + 2) := by
      set y := 6 - x
      have hy0 : 0 < y := by dsimp [y]; linarith
      have hy2 : y < 2 := by dsimp [y]; linarith
      have heq : -(x ^ 2 - 8 * x + 4) * (48 - x ^ 2) + (4 - x) * x * (6 - x) * (x + 2) =
          96 + 48 * y + 104 * y ^ 2 - 32 * y ^ 3 + 2 * y ^ 4 := by dsimp [y]; ring
      rw [heq]
      have h1 : 0 < 32 * y ^ 2 * (2 - y) := by positivity
      have h2 : 0 < 40 * y ^ 2 := by positivity
      nlinarith [sq_nonneg (y ^ 2)]
    have hbot : 0 < 2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos h6xp hx2p))
    exact div_pos htop hbot
  have hsq_diff : (-f3pp * (48 - x ^ 2) + threeEdgeCapF3Deriv x * x) ^ 2 - x ^ 2 * (48 - x ^ 2) =
      p48Poly (6 - x) / (4 * (6 - x) ^ 3 * (x + 2)) := by
    dsimp [f3pp]; unfold threeEdgeCapF3Deriv p48Poly; rw [hsr_eq]
    field_simp [h6xp.ne', hx2p.ne', hsr_ne]
    rw [Real.sq_sqrt (mul_pos h6xp hx2p).le]; ring
  have hp48 := p48_pos_on_Icc (x := 6 - x) (by linarith) (by linarith)
  have hdiff_pos : 0 < (-f3pp * s0 ^ 2 + threeEdgeCapF3Deriv x * x) ^ 2 - (x * s0) ^ 2 := by
    rw [mul_pow, hs0_sq, hsq_diff]
    exact div_pos hp48 (by positivity)
  have hat_s0 : x * s0 < -f3pp * s0 ^ 2 + threeEdgeCapF3Deriv x * x := by
    have hnn1 : 0 < -f3pp * s0 ^ 2 + threeEdgeCapF3Deriv x * x := by rwa [hs0_sq]
    have hnn2 : 0 ≤ x * s0 := by positivity
    nlinarith
  have hslope_pos : x < -f3pp * s0 := by
    have h1 : x * s0 < -f3pp * s0 ^ 2 := by nlinarith
    nlinarith
  have hgt_s : x * s < -f3pp * s ^ 2 + threeEdgeCapF3Deriv x * x := by
    have hinc : (-f3pp * s ^ 2 - x * s) - (-f3pp * s0 ^ 2 - x * s0) =
        (s - s0) * (-f3pp * (s + s0) - x) := by ring
    have hfac : 0 ≤ (s - s0) * (-f3pp * (s + s0) - x) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  linarith

/-- Standalone derivative of `threeEdgeCapF3Deriv` on `(-2, 6)`. -/
private theorem threeEdgeCapF3Deriv_hasDerivAt {x : ℝ} (hx2 : -2 < x) (hx6 : x < 6) :
    HasDerivAt threeEdgeCapF3Deriv
      ((x ^ 2 - 8 * x + 4) / (2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)))) x := by
  have hx2p : 0 < x + 2 := by linarith
  have h6xp : 0 < 6 - x := by linarith
  have hq_pos : 0 < (x + 2) / (6 - x) := div_pos hx2p h6xp
  have hq_d : HasDerivAt (fun t : ℝ => (t + 2) / (6 - t)) (8 / (6 - x) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t + 2) 1 x := by
      have h := (hasDerivAt_id' x).fun_add (hasDerivAt_const x (2 : ℝ)); convert h using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 6 - t) (-1) x := by
      have h := (hasDerivAt_const x (6 : ℝ)).fun_sub (hasDerivAt_id' x); convert h using 1; ring
    have h := h1.fun_div h2 h6xp.ne'
    convert h using 1; ring
  have hsr_q := hq_d.sqrt hq_pos.ne'
  have hlin : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := by
    have h := (hasDerivAt_const x (4 : ℝ)).fun_sub (hasDerivAt_id' x); convert h using 1; ring
  have hprod := (hlin.fun_mul hsr_q).div_const (2 : ℝ)
  refine hprod.congr_deriv ?_
  have hsr_eq : Real.sqrt ((x + 2) / (6 - x)) = Real.sqrt ((6 - x) * (x + 2)) / (6 - x) := by
    rw [Real.sqrt_div hx2p.le, Real.sqrt_mul h6xp.le]
    have hne : Real.sqrt (6 - x) ≠ 0 := (Real.sqrt_pos.mpr h6xp).ne'
    field_simp [hne, h6xp.ne']
    exact (Real.sq_sqrt h6xp.le).symm
  rw [hsr_eq]
  have hsr_ne : Real.sqrt ((6 - x) * (x + 2)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h6xp hx2p)).ne'
  field_simp [h6xp.ne', hsr_ne]
  rw [Real.sq_sqrt (mul_pos h6xp hx2p).le]; ring

/-- Standalone non-negativity of the active `(b, bp)` curvature contribution. -/
private theorem threeEdge_active_curv_nn {P d b bp x s f3pp : ℝ} {tVal : ℝ}
    (hd0 : 0 < d) (hP_pos : 0 < P) (hsin_pos : 0 < Real.sin d) (hs_pos : 0 < s) (hx_pos : 0 < x)
    (hF3p_neg : threeEdgeCapF3Deriv x < 0) (hf3pp_neg : f3pp < 0)
    (hsin_pi2 : Real.pi / 2 ≤ d → (83 / 100 : ℝ) ≤ Real.sin d)
    (hb_cases : (tVal < 0 ∧ b = 0 ∧ bp = 0) ∨ (0 < tVal ∧ 0 ≤ b ∧ 2 * (1 + b ^ 2) ≤ bp)) :
    0 ≤ P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 +
        (-f3pp) * (2 * b * x * s + b ^ 2 * x ^ 2) / 4 +
        (-threeEdgeCapF3Deriv x) * ((b ^ 2 / 2 + bp) * (x / 2) + b / 2 * s) := by
  rcases hb_cases with ⟨_, hb0, hbp0⟩ | ⟨_, hb_nn, hbp_ge⟩
  · rw [hb0, hbp0]; norm_num
  · have ht2 : 0 ≤ (-f3pp) * (2 * b * x * s + b ^ 2 * x ^ 2) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
    have ht3 : 0 ≤ (-threeEdgeCapF3Deriv x) * ((b ^ 2 / 2 + bp) * (x / 2) + b / 2 * s) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith [sq_nonneg b]) (by linarith))
        (mul_nonneg (by linarith) hs_pos.le))
    have ht1 : 0 ≤ (b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d := by
      rcases le_or_gt d (Real.pi / 2) with hle | hgt
      · have hcos_nn : 0 ≤ Real.cos d :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
        exact add_nonneg (mul_nonneg (by linarith [sq_nonneg b]) hsin_pos.le)
          (mul_nonneg (by linarith) hcos_nn)
      · have hsin83 : (83 / 100 : ℝ) ≤ Real.sin d := hsin_pi2 hgt.le
        have hcos_ge : -1 ≤ Real.cos d := Real.neg_one_le_cos d
        have h1 : (249 / 100 : ℝ) * b ^ 2 + 166 / 100 ≤ (b ^ 2 + bp) * Real.sin d := by
          have hbp3 : 2 + 3 * b ^ 2 ≤ b ^ 2 + bp := by linarith
          have := mul_le_mul hbp3 hsin83 (by norm_num) (by linarith [sq_nonneg b])
          linarith
        have h2 : -2 * b ≤ 2 * b * Real.cos d := by
          have := mul_le_mul_of_nonneg_left hcos_ge (show 0 ≤ 2 * b by linarith)
          linarith
        have hsq : 0 ≤ (b - 100 / 249) ^ 2 := sq_nonneg _
        linarith
    have ht1' : 0 ≤ P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 :=
      div_nonneg (mul_nonneg hP_pos.le ht1) (by norm_num)
    linarith

/-- **Core Second-Derivative Positivity of `threeEdgePsi` on the Convex Regime (`t > 0 ∨ z > 4`)**:
at any smooth point `d` with `threeEdgeT m d ≠ 0`, `threeEdgeZ m d ≠ 4`, and
`0 < threeEdgeT m d ∨ 4 < threeEdgeZ m d`, `threeEdgePsiDeriv m` has strictly positive derivative. -/
private theorem threeEdgePsiDeriv_deriv_pos {m : ℕ} (hm9 : m ≤ 9) {d : ℝ}
    (hd0 : 0 < d) (hdM : d < 2 * (m : ℝ) * Real.arcsin upperRadius) (hz9 : threeEdgeZ m d < 9)
    (ht_ne : threeEdgeT m d ≠ 0) (hz_ne : threeEdgeZ m d ≠ 4)
    (hconv : 0 < threeEdgeT m d ∨ 4 < threeEdgeZ m d) :
    ∃ d2 > 0, HasDerivAt (threeEdgePsiDeriv m) d2 d := by
  have hu := upperRadius_pos
  have hu1 := upperRadius_lt_one
  have hM0_gt : (358 / 100 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hP_ge : M0 ^ 2 ≤ threeEdgeP m d := threeEdgeP_ge_M0_sq m hdM.le
  have hP_gt12 : 12 < threeEdgeP m d := by nlinarith
  have hP_pos : 0 < threeEdgeP m d := by linarith
  obtain ⟨hd_lt2, _, hsin_pi2⟩ := threeEdge_d_lt_two_of_z_le_nine hm9 hd0.le hdM.le hz9.le
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_gt_three])
  have h1mc_pos : 0 < 1 - Real.cos d := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hd0
    rw [Real.cos_zero] at h; linarith
  have hz_pos : 0 < threeEdgeZ m d := by unfold threeEdgeZ; positivity
  set P := threeEdgeP m d
  set b := threeEdgeB m d
  set z := threeEdgeZ m d
  set zp := threeEdgeZp m d
  have hP_d : HasDerivAt (threeEdgeP m) (P * b) d := threeEdgeP_hasDerivAt m hdM
  have hb_data : ∃ bp : ℝ, HasDerivAt (threeEdgeB m) bp d ∧
      ((threeEdgeT m d < 0 ∧ b = 0 ∧ bp = 0) ∨
       (0 < threeEdgeT m d ∧ 0 ≤ b ∧ 2 * (1 + b ^ 2) ≤ bp)) := by
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · refine ⟨0, ?_, Or.inl ⟨ht_neg, by unfold b threeEdgeB; simp [ht_neg.le], rfl⟩⟩
      have hev : threeEdgeB m =ᶠ[nhds d] fun _ => 0 := by
        have hopen : IsOpen {x : ℝ | threeEdgeT m x < 0} :=
          isOpen_lt (by unfold threeEdgeT; fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds ht_neg] with x hx
        unfold threeEdgeB; simp [hx.le]
      exact (hasDerivAt_const d (0 : ℝ)).congr_of_eventuallyEq hev
    · have hT_lt : threeEdgeT m d < Real.arcsin upperRadius := by
        unfold threeEdgeT; cases m with
        | zero => simp at hdM; linarith [Real.arcsin_nonneg.mpr hu.le]
        | succ k => push_cast at hdM ⊢; linarith
      have hTd : HasDerivAt (threeEdgeT m) (1 / 2) d := by
        unfold threeEdgeT
        have h := ((hasDerivAt_id' d).div_const (2 : ℝ)).fun_sub
          (hasDerivAt_const d (((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius))
        convert h using 1; ring
      have hev : threeEdgeB m =ᶠ[nhds d] fun x => radialLogDeriv upperRadius (threeEdgeT m x) := by
        have hopen : IsOpen {x : ℝ | 0 < threeEdgeT m x} :=
          isOpen_lt continuous_const (by unfold threeEdgeT; fun_prop)
        filter_upwards [hopen.mem_nhds ht_pos] with x hx
        unfold threeEdgeB; simp [not_le.mpr hx]
      have hd_b := ((hasDerivAt_radialLogDeriv_exact ht_pos.le hT_lt).comp d hTd).congr_of_eventuallyEq hev
      have hge := radialLogDeriv_deriv_ge ht_pos.le hT_lt
      have hb_eq : b = radialLogDeriv upperRadius (threeEdgeT m d) := by
        unfold b threeEdgeB; simp [not_le.mpr ht_pos]
      have hb_nn : 0 ≤ b := by
        rw [hb_eq]; unfold radialLogDeriv
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht_pos.le
          ((hT_lt.le.trans (Real.arcsin_le_pi_div_two _)).trans (by linarith [Real.pi_pos])))
          (Real.sqrt_nonneg _)
      refine ⟨_, hd_b, Or.inr ⟨ht_pos, hb_nn, ?_⟩⟩
      rw [hb_eq]; linarith
  obtain ⟨bp, hb_d, hb_cases⟩ := hb_data
  -- Derivative of `der0(x) = P(x) * (b(x) sin x + cos x) / 2`:
  have hder0_d : HasDerivAt (fun x => threeEdgeP m x * (threeEdgeB m x * Real.sin x + Real.cos x) / 2)
      (P * ((b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d) / 2) d := by
    have hinner : HasDerivAt (fun x => threeEdgeB m x * Real.sin x + Real.cos x)
        ((bp * Real.sin d + b * Real.cos d) + (-Real.sin d)) d :=
      (hb_d.fun_mul (Real.hasDerivAt_sin d)).fun_add (Real.hasDerivAt_cos d)
    have hprod := (hP_d.fun_mul hinner).div_const (2 : ℝ)
    convert hprod using 1; ring
  have hz_d : HasDerivAt (threeEdgeZ m) zp d := by
    have h1mc : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin d) d := by
      have h := (hasDerivAt_const d (1 : ℝ)).fun_sub (Real.hasDerivAt_cos d)
      convert h using 1; ring
    have h := (hP_d.fun_mul h1mc).div_const (2 : ℝ)
    refine h.congr_deriv ?_; dsimp [zp, P, b]; unfold threeEdgeZp; ring
  rcases lt_or_gt_of_ne hz_ne with hz_lt4 | hz_gt4
  · -- Case A: `z < 4` and `t > 0` (`bp ≥ 2(1 + b²)` and `cos d > 0`).
    have hact : 0 < threeEdgeT m d ∧ 0 ≤ b ∧ 2 * (1 + b ^ 2) ≤ bp := by
      rcases hb_cases with ⟨ht_neg, _⟩ | hok
      · exfalso; rcases hconv with h1 | h2 <;> linarith
      · exact hok
    have hcos_pos : 0 < Real.cos d := by
      have h1 : P * (1 - Real.cos d) < 8 := by
        have hz_eq : z = P * (1 - Real.cos d) / 2 := rfl
        linarith
      nlinarith
    have hev : threeEdgePsiDeriv m =ᶠ[nhds d]
        fun x => threeEdgeP m x * (threeEdgeB m x * Real.sin x + Real.cos x) / 2 := by
      filter_upwards [hz_d.continuousAt.eventually (Iio_mem_nhds hz_lt4)] with x hx
      unfold threeEdgePsiDeriv; simp [hx.le]
    refine ⟨P * ((b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d) / 2, ?_,
      hder0_d.congr_of_eventuallyEq hev⟩
    have h1 : 0 < b ^ 2 + bp - 1 := by linarith [hact.2.2, sq_nonneg b]
    have h2 : 0 ≤ 2 * b * Real.cos d := by nlinarith [hact.2.1]
    have h3 : 0 < (b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d := by nlinarith
    positivity
  · -- Case B: `4 < z < 9` (`x = 2 √z ∈ (4, 6)`): exact `threeEdge_flat_curv_pos` + active terms.
    set x : ℝ := 2 * Real.sqrt z
    have hx4 : 4 < x := by
      dsimp [x]; have : (2 : ℝ) < Real.sqrt z := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) hz_gt4
      linarith
    have hx6 : x < 6 := by
      dsimp [x]; have : Real.sqrt z < 3 := by
        rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_lt_sqrt hz_pos.le hz9
      linarith
    have hx_sq : x ^ 2 = 4 * z := by dsimp [x]; rw [mul_pow, Real.sq_sqrt hz_pos.le]; ring
    have hs_pos_sq : 0 < 4 * P - x ^ 2 := by
      rw [hx_sq]
      have hz_eq : z = P * (1 - Real.cos d) / 2 := rfl
      rw [hz_eq, show 4 * P - 4 * (P * (1 - Real.cos d) / 2) = 2 * P * (1 + Real.cos d) by ring]
      have h1 : 0 < 1 + Real.cos d := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (show d < Real.pi by linarith [Real.pi_gt_three])
        rw [Real.cos_pi] at h; linarith
      positivity
    set s : ℝ := Real.sqrt (4 * P - x ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_pos_sq
    have hs_sq : s ^ 2 = 4 * P - x ^ 2 := Real.sq_sqrt hs_pos_sq.le
    have hxs_eq : x * s = 2 * P * Real.sin d := by
      have h1 : (x * s) ^ 2 = (2 * P * Real.sin d) ^ 2 := by
        rw [mul_pow, hs_sq, hx_sq]
        have hz_eq : z = P * (1 - Real.cos d) / 2 := rfl
        rw [hz_eq]
        have hsc := Real.sin_sq_add_cos_sq d
        have h2 : (1 - Real.cos d) * (1 + Real.cos d) = Real.sin d ^ 2 := by nlinarith
        calc 4 * (P * (1 - Real.cos d) / 2) * (4 * P - 4 * (P * (1 - Real.cos d) / 2))
            = 4 * P ^ 2 * ((1 - Real.cos d) * (1 + Real.cos d)) := by ring
          _ = (2 * P * Real.sin d) ^ 2 := by rw [h2]; ring
      have hnn1 : 0 ≤ x * s := by positivity
      have hnn2 : 0 ≤ 2 * P * Real.sin d := by positivity
      nlinarith
    have hxp_eq : zp / Real.sqrt z = (b * x + s) / 2 := by
      have hsr_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have h1 : zp = b * z + x * s / 4 := by
        have hzp_def : zp = P * (b * (1 - Real.cos d) + Real.sin d) / 2 := rfl
        have hz_def : z = P * (1 - Real.cos d) / 2 := rfl
        calc zp = b * (P * (1 - Real.cos d) / 2) + (2 * P * Real.sin d) / 4 := by rw [hzp_def]; ring
          _ = b * z + x * s / 4 := by rw [← hz_def, ← hxs_eq]
      rw [h1]
      have hx2z : x = 2 * Real.sqrt z := rfl
      rw [hx2z]
      field_simp [hsr_pos.ne']
      have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz_pos.le
      calc 2 * (b * z * 4 + 2 * Real.sqrt z * s)
          = 8 * b * (Real.sqrt z * Real.sqrt z) + 4 * Real.sqrt z * s := by rw [hsq]; ring
        _ = Real.sqrt z * 4 * (b * 2 * Real.sqrt z + s) := by ring
    have hzp_d : HasDerivAt (threeEdgeZp m)
        (P * ((b ^ 2 + bp) * (1 - Real.cos d) + 2 * b * Real.sin d + Real.cos d) / 2) d := by
      have h1 : HasDerivAt (fun t => threeEdgeB m t * (1 - Real.cos t) + Real.sin t)
          ((bp * (1 - Real.cos d) + b * Real.sin d) + Real.cos d) d := by
        have h1mc : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin d) d := by
          have h := (hasDerivAt_const d (1 : ℝ)).fun_sub (Real.hasDerivAt_cos d)
          convert h using 1; ring
        exact (hb_d.fun_mul h1mc).fun_add (Real.hasDerivAt_sin d)
      have h2 := (hP_d.fun_mul h1).div_const (2 : ℝ)
      refine h2.congr_deriv ?_; ring
    have hsr_d : HasDerivAt (fun t => Real.sqrt (threeEdgeZ m t)) (zp / (2 * Real.sqrt z)) d :=
      hz_d.sqrt hz_pos.ne'
    have hxp_d : HasDerivAt (fun t => threeEdgeZp m t / Real.sqrt (threeEdgeZ m t))
        ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + (b / 2) * s) d := by
      have hq := hzp_d.fun_div hsr_d (Real.sqrt_pos.mpr hz_pos).ne'
      refine hq.congr_deriv ?_
      have hsr_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
      have hzp_val : zp = (b * x + s) * Real.sqrt z / 2 := by
        have := congrArg (· * Real.sqrt z) hxp_eq
        field_simp [hsr_pos.ne'] at this ⊢; linarith
      have h1mc_eq : P * (1 - Real.cos d) = 2 * z := by
        have : z = P * (1 - Real.cos d) / 2 := rfl; linarith
      have hcos_eq : P * Real.cos d = P - 2 * z := by linarith
      have hsin_eq : P * Real.sin d = x * s / 2 := by linarith
      have hP1 : P * ((b ^ 2 + bp) * (1 - Real.cos d) + 2 * b * Real.sin d + Real.cos d) =
          (b ^ 2 + bp) * (2 * z) + 2 * b * (x * s / 2) + (P - 2 * z) := by
        calc P * ((b ^ 2 + bp) * (1 - Real.cos d) + 2 * b * Real.sin d + Real.cos d)
            = (b ^ 2 + bp) * (P * (1 - Real.cos d)) + 2 * b * (P * Real.sin d) + P * Real.cos d := by ring
          _ = _ := by rw [h1mc_eq, hsin_eq, hcos_eq]
      change (P * ((b ^ 2 + bp) * (1 - Real.cos d) + 2 * b * Real.sin d + Real.cos d) / 2 * Real.sqrt z -
          zp * (zp / (2 * Real.sqrt z))) / Real.sqrt z ^ 2 =
          (b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s
      rw [hP1, hzp_val, Real.sq_sqrt hz_pos.le]
      have h4z' : z = x ^ 2 / 4 := by linarith
      have hP' : P = (s ^ 2 + x ^ 2) / 4 := by linarith
      have hx_sr : Real.sqrt z = x / 2 := by dsimp [x]; ring
      rw [hx_sr, h4z', hP']
      field_simp [(show x ≠ 0 by linarith)]
      ring
    set f3pp : ℝ := (x ^ 2 - 8 * x + 4) / (2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)))
    have hF3p_d : HasDerivAt threeEdgeCapF3Deriv f3pp x :=
      threeEdgeCapF3Deriv_hasDerivAt (by linarith) hx6
    have hx_d : HasDerivAt (fun t => 2 * Real.sqrt (threeEdgeZ m t)) ((b * x + s) / 2) d := by
      have h := hsr_d.const_mul (2 : ℝ)
      refine h.congr_deriv ?_
      rw [← hxp_eq]; field_simp [(Real.sqrt_pos.mpr hz_pos).ne']
    have hF3p_comp : HasDerivAt (fun t => threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)))
        (f3pp * ((b * x + s) / 2)) d :=
      (hF3p_d.comp d hx_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hsub_d : HasDerivAt (fun t =>
        threeEdgeP m t * (threeEdgeB m t * Real.sin t + Real.cos t) / 2 -
          threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)) *
            (threeEdgeZp m t / Real.sqrt (threeEdgeZ m t)))
        (P * ((b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d) / 2 -
          (f3pp * ((b * x + s) / 2) * (zp / Real.sqrt z) +
            threeEdgeCapF3Deriv x * ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s))) d :=
      hder0_d.fun_sub (hF3p_comp.fun_mul hxp_d)
    have hev : threeEdgePsiDeriv m =ᶠ[nhds d] fun t =>
        threeEdgeP m t * (threeEdgeB m t * Real.sin t + Real.cos t) / 2 -
          threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)) *
            (threeEdgeZp m t / Real.sqrt (threeEdgeZ m t)) := by
      filter_upwards [hz_d.continuousAt.eventually (Ioi_mem_nhds hz_gt4)] with t ht
      unfold threeEdgePsiDeriv; simp [not_le.mpr ht]
    refine ⟨_, ?_, hsub_d.congr_of_eventuallyEq hev⟩
    rw [hxp_eq]
    have hF3p_neg : threeEdgeCapF3Deriv x < 0 := by
      unfold threeEdgeCapF3Deriv
      have h1 : 4 - x < 0 := by linarith
      have h2 : 0 < Real.sqrt ((x + 2) / (6 - x)) := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      nlinarith
    have hf3pp_neg : f3pp < 0 := by
      dsimp [f3pp]
      have hnum : x ^ 2 - 8 * x + 4 < 0 := by nlinarith
      have hden : 0 < 2 * (6 - x) * Real.sqrt ((6 - x) * (x + 2)) :=
        mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))
      exact div_neg_of_neg_of_pos hnum hden
    have hflat_pos : 0 < (-f3pp * s ^ 2 + threeEdgeCapF3Deriv x * x - x * s) / 4 :=
      threeEdge_flat_curv_pos hP_gt12 hx4 hx6
    have hsplit_eq :
        P * ((b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d) / 2 -
          (f3pp * ((b * x + s) / 2) * ((b * x + s) / 2) +
            threeEdgeCapF3Deriv x * ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s)) =
        (-f3pp * s ^ 2 + threeEdgeCapF3Deriv x * x - x * s) / 4 +
        (P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 +
          (-f3pp) * (2 * b * x * s + b ^ 2 * x ^ 2) / 4 +
          (-threeEdgeCapF3Deriv x) * ((b ^ 2 / 2 + bp) * (x / 2) + b / 2 * s)) := by
      have h1 : P * Real.sin d = x * s / 2 := by linarith
      calc P * ((b ^ 2 + bp - 1) * Real.sin d + 2 * b * Real.cos d) / 2 -
            (f3pp * ((b * x + s) / 2) * ((b * x + s) / 2) +
              threeEdgeCapF3Deriv x * ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s))
          = -(P * Real.sin d) / 2 + P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 -
            (f3pp * ((b * x + s) / 2) * ((b * x + s) / 2) +
              threeEdgeCapF3Deriv x * ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s)) := by ring
        _ = -(x * s / 2) / 2 + P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 -
            (f3pp * ((b * x + s) / 2) * ((b * x + s) / 2) +
              threeEdgeCapF3Deriv x * ((b ^ 2 / 2 + bp - 1 / 2) * (x / 2) + b / 2 * s)) := by rw [h1]
        _ = _ := by ring
    rw [hsplit_eq]
    have hact_nn : 0 ≤ P * ((b ^ 2 + bp) * Real.sin d + 2 * b * Real.cos d) / 2 +
        (-f3pp) * (2 * b * x * s + b ^ 2 * x ^ 2) / 4 +
        (-threeEdgeCapF3Deriv x) * ((b ^ 2 / 2 + bp) * (x / 2) + b / 2 * s) :=
      threeEdge_active_curv_nn hd0 hP_pos hsin_pos hs_pos (by linarith) hF3p_neg hf3pp_neg hsin_pi2 hb_cases
    linarith

/-- Standalone continuity of `threeEdgePsiDeriv m` at any interior point `x ∈ (0, 2 m α)`
with `threeEdgeZ m x < 9`. -/
private theorem threeEdgePsiDeriv_continuousAt {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) {x : ℝ}
    (hx0 : 0 < x) (hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius)
    (hxz9 : threeEdgeZ m x < 9) :
    ContinuousAt (threeEdgePsiDeriv m) x := by
  have hu := upperRadius_pos
  have hP_c : ContinuousAt (threeEdgeP m) x := (threeEdgeP_hasDerivAt m hxM).continuousAt
  have hB_c : ContinuousAt (threeEdgeB m) x := by
    have hT_lt : threeEdgeT m x < Real.arcsin upperRadius := by
      unfold threeEdgeT; cases m with
      | zero => omega
      | succ k => push_cast at hxM ⊢; linarith
    have hTd_c : Continuous (threeEdgeT m) := by unfold threeEdgeT; fun_prop
    by_cases htl : threeEdgeT m x < 0
    · exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [(isOpen_lt hTd_c continuous_const).mem_nhds htl] with t ht
        unfold threeEdgeB; simp [ht.le])
    · push Not at htl
      by_cases htp : 0 < threeEdgeT m x
      · have hc := (hasDerivAt_radialLogDeriv_exact htp.le hT_lt).continuousAt.comp hTd_c.continuousAt
        exact hc.congr (by
          filter_upwards [(isOpen_lt continuous_const hTd_c).mem_nhds htp] with t ht
          unfold threeEdgeB; simp [not_le.mpr ht])
      · have ht0 : threeEdgeT m x = 0 := le_antisymm (not_lt.mp htp) htl
        have hL : ContinuousWithinAt (threeEdgeB m) (Set.Iic x) x :=
          (continuousWithinAt_const (b := (0 : ℝ))).congr (fun t ht => by
            have htx : threeEdgeT m t ≤ 0 := by unfold threeEdgeT at ht0 ⊢; linarith [Set.mem_Iic.mp ht]
            unfold threeEdgeB; simp [htx]) (by unfold threeEdgeB; simp [ht0])
        have hR : ContinuousWithinAt (threeEdgeB m) (Set.Ici x) x := by
          have hd0 := hasDerivAt_radialLogDeriv_exact ht0.ge hT_lt
          have hc0 : ContinuousAt (fun t => radialLogDeriv upperRadius (threeEdgeT m t)) x :=
            hd0.continuousAt.comp hTd_c.continuousAt
          exact hc0.continuousWithinAt.congr (fun t ht => by
            unfold threeEdgeB; split_ifs with hle
            · have hte : threeEdgeT m t = 0 := by unfold threeEdgeT at ht0 hle ⊢; linarith [Set.mem_Ici.mp ht]
              rw [hte, radialLogDeriv_zero_eq_zero]
            · rfl) (by unfold threeEdgeB; simp [ht0, radialLogDeriv_zero_eq_zero])
        exact (hL.union hR).continuousAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  have hZ_c : ContinuousAt (threeEdgeZ m) x :=
    ((hP_c.mul (continuousAt_const.sub Real.continuous_cos.continuousAt)).div_const 2)
  have hZp_c : ContinuousAt (threeEdgeZp m) x :=
    ((hP_c.mul ((hB_c.mul (continuousAt_const.sub Real.continuous_cos.continuousAt)).add
      Real.continuous_sin.continuousAt)).div_const 2)
  have hder0_c : ContinuousAt (fun t => threeEdgeP m t * (threeEdgeB m t * Real.sin t + Real.cos t) / 2) x :=
    (hP_c.mul ((hB_c.mul Real.continuous_sin.continuousAt).add Real.continuous_cos.continuousAt)).div_const 2
  have hxz_pos : 0 < threeEdgeZ m x := by
    have hP_pos : 0 < threeEdgeP m x := by
      have h := threeEdgeP_ge_M0_sq m hxM.le
      have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
      nlinarith
    have hx_lt2 := (threeEdge_d_lt_two_of_z_le_nine hm9 hx0.le hxM.le hxz9.le).1
    have h1mc : 0 < 1 - Real.cos x := by
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_gt_three]) hx0
      rw [Real.cos_zero] at h; linarith
    unfold threeEdgeZ; positivity
  by_cases hz4 : threeEdgeZ m x < 4
  · exact hder0_c.congr (by
      filter_upwards [hZ_c.eventually (Iio_mem_nhds hz4)] with t ht
      unfold threeEdgePsiDeriv; simp [ht.le])
  · push Not at hz4
    have hF3p_c : ContinuousAt (fun t => threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)) *
        (threeEdgeZp m t / Real.sqrt (threeEdgeZ m t))) x := by
      have h2sr_lt6 : 2 * Real.sqrt (threeEdgeZ m x) < 6 := by
        have : Real.sqrt (threeEdgeZ m x) < 3 := by
          rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_lt_sqrt hxz_pos.le hxz9
        linarith
      have hc1 : ContinuousAt threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m x)) := by
        unfold threeEdgeCapF3Deriv
        have h6ne : 6 - 2 * Real.sqrt (threeEdgeZ m x) ≠ 0 := by linarith
        fun_prop (disch := assumption)
      have hc2 : ContinuousAt (fun t => 2 * Real.sqrt (threeEdgeZ m t)) x :=
        continuousAt_const.mul hZ_c.sqrt
      exact (hc1.comp (f := fun t => 2 * Real.sqrt (threeEdgeZ m t)) hc2).mul
        (hZp_c.div hZ_c.sqrt (Real.sqrt_pos.mpr hxz_pos).ne')
    by_cases hgt : 4 < threeEdgeZ m x
    · exact (hder0_c.sub hF3p_c).congr (by
        filter_upwards [hZ_c.eventually (Ioi_mem_nhds hgt)] with t ht
        unfold threeEdgePsiDeriv; simp [not_le.mpr ht])
    · have hze : threeEdgeZ m x = 4 := le_antisymm (not_lt.mp hgt) hz4
      have hF3p4 : threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m x)) = 0 := by
        rw [hze, show 2 * Real.sqrt 4 = 4 by norm_num]; unfold threeEdgeCapF3Deriv; ring
      have h0_c : ContinuousAt (fun t => if threeEdgeZ m t ≤ 4 then (0 : ℝ) else
          threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)) *
            (threeEdgeZp m t / Real.sqrt (threeEdgeZ m t))) x := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hlim := Metric.continuousAt_iff.mp hF3p_c ε hε
        obtain ⟨δ, hδ, hball⟩ := hlim
        refine ⟨δ, hδ, fun t ht => ?_⟩
        have hb := hball ht
        rw [hF3p4, zero_mul, Real.dist_eq, sub_zero] at hb
        simp only [hze, le_rfl, ↓reduceIte]
        split_ifs
        · simpa using hε
        · rwa [Real.dist_eq, sub_zero]
      have hrew : threeEdgePsiDeriv m = fun t =>
          threeEdgeP m t * (threeEdgeB m t * Real.sin t + Real.cos t) / 2 -
            (if threeEdgeZ m t ≤ 4 then (0 : ℝ) else
              threeEdgeCapF3Deriv (2 * Real.sqrt (threeEdgeZ m t)) *
                (threeEdgeZp m t / Real.sqrt (threeEdgeZ m t))) := by
        funext t; unfold threeEdgePsiDeriv; dsimp only; split_ifs <;> ring
      rw [hrew]
      exact hder0_c.sub h0_c

/-- **Global Tangent Lower Bound on `threeEdgePsi m`** across the ENTIRE valid domain
`d ∈ [0, 2 m α_0]` with `threeEdgeZ m d ≤ 9`, whenever `M_0² / 2 < threeEdgePsiDeriv m dV`. -/
theorem threeEdgePsi_ge_tangent {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9)
    {dV d : ℝ}
    (hdV0 : 0 < dV) (hdVM : dV < 2 * (m : ℝ) * Real.arcsin upperRadius)
    (hzV9 : threeEdgeZ m dV < 9)
    (hderV_gt : M0 ^ 2 / 2 < threeEdgePsiDeriv m dV)
    (hd0 : 0 ≤ d) (hdM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius)
    (hz9 : threeEdgeZ m d ≤ 9) :
    threeEdgePsi m dV + threeEdgePsiDeriv m dV * (d - dV) ≤ threeEdgePsi m d := by
  -- Set `g(x):= threeEdgePsi m x - threeEdgePsiDeriv m dV * x`, prove `g dV ≤ g d`.
  set L := threeEdgePsiDeriv m dV
  -- First note `threeEdgeZ m` is strictly increasing on `[0, dMax]`, and `threeEdgeT m` is strictly increasing.
  have hu := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have hP_mono : ∀ {x y : ℝ}, x ≤ y → y ≤ 2 * (m : ℝ) * Real.arcsin upperRadius →
      threeEdgeP m x ≤ threeEdgeP m y := by
    intro x y hxy hyM
    have hTx_le : threeEdgeT m x ≤ threeEdgeT m y := by unfold threeEdgeT; linarith
    have hTy_le : threeEdgeT m y ≤ Real.arcsin upperRadius := by
      unfold threeEdgeT; cases m with
      | zero => omega
      | succ k => push_cast at hyM ⊢; linarith
    unfold threeEdgeP
    split_ifs with hx hy hy
    · exact le_rfl
    · push Not at hy
      have hmono := (strictMonoOn_radialRho hu hu27).monotoneOn
        ⟨le_rfl, Real.arcsin_nonneg.mpr hu.le⟩ ⟨hy.le, hTy_le⟩ hy.le
      rw [radialRho_zero_eq_M0] at hmono
      have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
      nlinarith
    · exfalso; linarith
    · push Not at hx hy
      have hmono := (strictMonoOn_radialRho hu hu27).monotoneOn
        ⟨hx.le, hTx_le.trans hTy_le⟩ ⟨hy.le, hTy_le⟩ hTx_le
      have hrp := radialRho_pos hu hu27 hx.le (hTx_le.trans hTy_le)
      nlinarith
  have hz_strictMono : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 2 * (m : ℝ) * Real.arcsin upperRadius →
      threeEdgeZ m y ≤ 9 → threeEdgeZ m x < threeEdgeZ m y := by
    intro x y hx0 hxy hyM hy9
    have hy_lt2 := (threeEdge_d_lt_two_of_z_le_nine hm9 (by linarith) hyM hy9).1
    have hP_le := hP_mono hxy.le hyM
    have hP_pos : 0 < threeEdgeP m x := by
      have h := threeEdgeP_ge_M0_sq m (hxy.le.trans hyM)
      have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
      nlinarith
    have hcos_lt : Real.cos y < Real.cos x :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three]) hxy
    have h1mc_nn : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
    unfold threeEdgeZ; nlinarith
  -- Continuity of `threeEdgePsi m` and `threeEdgePsiDeriv m` on `[0, max d dV]`:
  have hP_cont : ContinuousOn (threeEdgeP m) (Set.Icc 0 (2 * (m : ℝ) * Real.arcsin upperRadius)) := by
    intro x hx
    have hTd_c : Continuous (threeEdgeT m) := by unfold threeEdgeT; fun_prop
    by_cases htl : threeEdgeT m x < 0
    · have hev : threeEdgeP m =ᶠ[nhds x] fun _ => M0 ^ 2 := by
        filter_upwards [(isOpen_lt hTd_c continuous_const).mem_nhds htl] with t ht
        unfold threeEdgeP; simp [ht.le]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · push Not at htl
      by_cases htp : 0 < threeEdgeT m x
      · have hT_le : threeEdgeT m x ≤ Real.arcsin upperRadius := by
          unfold threeEdgeT; cases m with
          | zero => omega
          | succ k => push_cast at hx ⊢; linarith [hx.2]
        have hrad_nn : ∀ t ∈ Set.Icc (0 : ℝ) (Real.arcsin upperRadius), 0 ≤ upperRadius ^ 2 - Real.sin t ^ 2 := by
          intro t ht
          have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, ht.1])
            (Real.arcsin_le_pi_div_two upperRadius) ht.2
          rw [Real.sin_arcsin (by linarith) upperRadius_lt_one.le] at h1
          have h2 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1
            (ht.2.trans ((Real.arcsin_le_pi_div_two upperRadius).trans (by linarith [Real.pi_pos])))
          nlinarith
        have hc_rho : ContinuousOn (fun t => radialRho upperRadius (threeEdgeT m t) ^ 2)
            (Set.Icc 0 (2 * (m : ℝ) * Real.arcsin upperRadius)) := by
          have hc1 : Continuous (fun t => radialRho upperRadius (threeEdgeT m t)) := by
            unfold radialRho
            exact (DiskCovering.Energy.SupportCapacity.continuous_radialT upperRadius).comp
              ((by unfold threeEdgeT; fun_prop : Continuous (threeEdgeT m)).div_const Real.pi)
          exact (hc1.pow 2).continuousOn
        have hev : threeEdgeP m =ᶠ[nhdsWithin x (Set.Icc 0 (2 * (m : ℝ) * Real.arcsin upperRadius))]
            fun t => radialRho upperRadius (threeEdgeT m t) ^ 2 := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const hTd_c).mem_nhds htp)] with t ht
          unfold threeEdgeP; simp [not_le.mpr ht]
        exact (hc_rho x hx).congr_of_eventuallyEq hev (by unfold threeEdgeP; simp [not_le.mpr htp])
      · have ht0 : threeEdgeT m x = 0 := le_antisymm (not_lt.mp htp) htl
        have hT_lt : threeEdgeT m x < Real.arcsin upperRadius := by
          rw [ht0]; exact Real.arcsin_pos.mpr hu
        have hx_lt : x < 2 * (m : ℝ) * Real.arcsin upperRadius := by
          unfold threeEdgeT at ht0; cases m with
          | zero => omega
          | succ k => push_cast at ht0 ⊢; linarith [Real.arcsin_pos.mpr hu]
        exact (threeEdgeP_hasDerivAt m hx_lt).continuousAt.continuousWithinAt
  have hPsi_cont : ContinuousOn (threeEdgePsi m) (Set.Icc 0 (max d dV)) := by
    have hmax_le : max d dV ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := max_le hdM hdVM.le
    have hP_c := hP_cont.mono (Set.Icc_subset_Icc_right hmax_le)
    have hZ_c : ContinuousOn (threeEdgeZ m) (Set.Icc 0 (max d dV)) :=
      (hP_c.mul (continuousOn_const.sub Real.continuous_cos.continuousOn)).div_const 2
    have hFbar_c : ContinuousOn (fun z : ℝ => if z ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 (2 * Real.sqrt z))
        Set.univ := by
      intro z _
      by_cases hz4 : z < 4
      · have hev : (fun t : ℝ => if t ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 (2 * Real.sqrt t)) =ᶠ[nhds z]
            fun _ => 3 * Real.sqrt 3 := by
          filter_upwards [Iio_mem_nhds hz4] with t ht; simp [ht.le]
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · push Not at hz4
        by_cases hgt : 4 < z
        · have hev : (fun t : ℝ => if t ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 (2 * Real.sqrt t)) =ᶠ[nhds z]
              fun t => threeEdgeCapF3 (2 * Real.sqrt t) := by
            filter_upwards [Ioi_mem_nhds hgt] with t ht; simp [not_le.mpr ht]
          have hc : ContinuousAt (fun t => threeEdgeCapF3 (2 * Real.sqrt t)) z := by
            unfold threeEdgeCapF3; fun_prop
          exact (hc.congr hev.symm).continuousWithinAt
        · have hze : z = 4 := le_antisymm (not_lt.mp hgt) hz4
          subst hze
          have hL : ContinuousWithinAt (fun t : ℝ => if t ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 (2 * Real.sqrt t))
              (Set.Iic 4) 4 :=
            (continuousWithinAt_const (b := 3 * Real.sqrt 3)).congr
              (fun t ht => by simp [Set.mem_Iic.mp ht]) (by simp)
          have hR : ContinuousWithinAt (fun t : ℝ => if t ≤ 4 then 3 * Real.sqrt 3 else threeEdgeCapF3 (2 * Real.sqrt t))
              (Set.Ici 4) 4 := by
            have hc : ContinuousWithinAt (fun t => threeEdgeCapF3 (2 * Real.sqrt t)) (Set.Ici 4) 4 := by
              unfold threeEdgeCapF3; fun_prop
            exact hc.congr (fun t ht => by
              split_ifs with hle
              · have : t = 4 := le_antisymm hle (Set.mem_Ici.mp ht)
                rw [this, show 2 * Real.sqrt 4 = 4 by norm_num, threeEdgeCapF3_at_four]
              · rfl) (by simp [show 2 * Real.sqrt 4 = 4 by norm_num, threeEdgeCapF3_at_four])
          exact ((hL.union hR).continuousAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)).continuousWithinAt
    have hcomp := hFbar_c.comp hZ_c (fun _ _ => Set.mem_univ _)
    have hcomb := ((hP_c.mul Real.continuous_sin.continuousOn).div_const 2).sub hcomp
    refine hcomb.congr fun x _ => ?_
    unfold threeEdgePsi; dsimp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
    split_ifs <;> ring
  have hPsiD_contAt : ∀ {x : ℝ}, 0 < x → x < 2 * (m : ℝ) * Real.arcsin upperRadius →
      threeEdgeZ m x < 9 → ContinuousAt (threeEdgePsiDeriv m) x :=
    fun hx0 hxM hxz9 => threeEdgePsiDeriv_continuousAt hm1 hm9 hx0 hxM hxz9
  -- Key monotonicity lemma on ANY closed interval `[a, b] ⊂ (0, 2 m α)` with `threeEdgeZ m b < 9`:
  have hPsiD_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 2 * (m : ℝ) * Real.arcsin upperRadius →
      threeEdgeZ m b < 9 →
      (0 ≤ threeEdgeT m a ∨ 4 ≤ threeEdgeZ m a) →
      threeEdgePsiDeriv m a ≤ threeEdgePsiDeriv m b := by
    intro a b ha0 hab hbM hbz9 hconv_a
    have hseg : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
        (∀ x ∈ Set.Ioo u v, threeEdgeT m x ≠ 0 ∧ threeEdgeZ m x ≠ 4) →
        threeEdgePsiDeriv m u ≤ threeEdgePsiDeriv m v := by
      intro u v hau huv hvb hclean
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · have hcont_uv : ContinuousOn (threeEdgePsiDeriv m) (Set.Icc u v) := fun x hx => by
          have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := by linarith [hx.2, hvb, hbM]
          have hxz9 : threeEdgeZ m x < 9 := by
            rcases eq_or_lt_of_le (hx.2.trans hvb) with rfl | hxlt
            · exact hbz9
            · exact (hz_strictMono (by linarith [hx.1]) hxlt hbM.le hbz9.le).trans hbz9
          exact (hPsiD_contAt (by linarith [hx.1]) hxM hxz9).continuousWithinAt
        apply monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont_uv
        · intro x hx; rw [interior_Icc] at hx
          have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := by linarith [hx.2, hvb, hbM]
          have hxz9 : threeEdgeZ m x < 9 :=
            (hz_strictMono (by linarith [hx.1]) (hx.2.trans_le hvb) hbM.le hbz9.le).trans hbz9
          have hconv_x : 0 < threeEdgeT m x ∨ 4 < threeEdgeZ m x := by
            rcases hconv_a with ht | hz
            · left; unfold threeEdgeT at ht ⊢; linarith [hx.1]
            · right; exact lt_of_le_of_lt hz (hz_strictMono ha0.le (by linarith [hx.1]) hxM.le hxz9.le)
          obtain ⟨_, _, hd⟩ := threeEdgePsiDeriv_deriv_pos hm9 (by linarith [hx.1]) hxM hxz9
            (hclean x hx).1 (hclean x hx).2 hconv_x
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := by linarith [hx.2, hvb, hbM]
          have hxz9 : threeEdgeZ m x < 9 :=
            (hz_strictMono (by linarith [hx.1]) (hx.2.trans_le hvb) hbM.le hbz9.le).trans hbz9
          have hconv_x : 0 < threeEdgeT m x ∨ 4 < threeEdgeZ m x := by
            rcases hconv_a with ht | hz
            · left; unfold threeEdgeT at ht ⊢; linarith [hx.1]
            · right; exact lt_of_le_of_lt hz (hz_strictMono ha0.le (by linarith [hx.1]) hxM.le hxz9.le)
          obtain ⟨d2, hd2, hd⟩ := threeEdgePsiDeriv_deriv_pos hm9 (by linarith [hx.1]) hxM hxz9
            (hclean x hx).1 (hclean x hx).2 hconv_x
          rw [hd.deriv]; exact hd2.le
        · exact ⟨le_rfl, huv⟩
        · exact ⟨huv, le_rfl⟩
        · exact huv
    have hsplit1 : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
        (∀ x ∈ Set.Ioo u v, threeEdgeZ m x ≠ 4) →
        threeEdgePsiDeriv m u ≤ threeEdgePsiDeriv m v := by
      intro u v hau huv hvb hno4
      by_cases hex : ∃ c ∈ Set.Ioo u v, threeEdgeT m c = 0
      · obtain ⟨c, hc, htc⟩ := hex
        have h1 := hseg hau hc.1.le (hc.2.le.trans hvb) fun x hx =>
          ⟨by unfold threeEdgeT at htc ⊢; linarith [hx.2], hno4 x ⟨hx.1, hx.2.trans hc.2⟩⟩
        have h2 := hseg (hau.trans hc.1.le) hc.2.le hvb fun x hx =>
          ⟨by unfold threeEdgeT at htc ⊢; linarith [hx.1], hno4 x ⟨hc.1.trans hx.1, hx.2⟩⟩
        exact h1.trans h2
      · push Not at hex
        exact hseg hau huv hvb fun x hx => ⟨hex x hx, hno4 x hx⟩
    by_cases hex4 : ∃ c ∈ Set.Ioo a b, threeEdgeZ m c = 4
    · obtain ⟨c, hc, hzc⟩ := hex4
      have h1 := hsplit1 le_rfl hc.1.le hc.2.le fun x hx =>
        ne_of_lt (hzc ▸ hz_strictMono (by linarith [hx.1, ha0]) hx.2 (by linarith [hc.2, hbM])
          ((hz_strictMono (by linarith [hc.1, ha0]) hc.2 hbM.le hbz9.le).trans hbz9).le)
      have h2 := hsplit1 hc.1.le hc.2.le le_rfl fun x hx =>
        ne_of_gt (hzc ▸ hz_strictMono (by linarith [hc.1, ha0]) hx.1 (by linarith [hx.2, hbM])
          ((hz_strictMono (by linarith [hc.1, hx.1, ha0]) hx.2 hbM.le hbz9.le).trans hbz9).le)
      exact h1.trans h2
    · push Not at hex4
      exact hsplit1 le_rfl hab le_rfl hex4
  -- Note `dV` MUST be in the convex regime (`0 < threeEdgeT m dV ∨ 4 < threeEdgeZ m dV`) since `L > M0²/2`.
  have hdV_conv : 0 < threeEdgeT m dV ∨ 4 < threeEdgeZ m dV := by
    by_contra hno; push Not at hno
    have hL_le : threeEdgePsiDeriv m dV ≤ M0 ^ 2 / 2 := by
      unfold threeEdgePsiDeriv threeEdgeP threeEdgeB
      simp only [hno.1, hno.2, ↓reduceIte, zero_mul, zero_add]
      have hc1 : Real.cos dV ≤ 1 := Real.cos_le_one dV
      nlinarith [sq_nonneg M0]
    linarith
  -- Now compare `d ≤ dV` vs `dV ≤ d`.
  rcases le_total d dV with hle | hge
  · -- `d ≤ dV`: prove `g(x) = Psi(x) - L * x` is antitone on `[d, dV]`.
    have hcont_g : ContinuousOn (fun x => threeEdgePsi m x - L * x) (Set.Icc d dV) :=
      (hPsi_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, le_max_right d dV]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc d dV) hcont_g
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := lt_trans hx.2 hdVM
        have hxz9 : threeEdgeZ m x < 9 :=
          (hz_strictMono (by linarith [hx.1]) hx.2 hdVM.le hzV9.le).trans hzV9
        exact ((threeEdgePsi_hasDerivAt hm9 (by linarith [hx.1]) hxM hxz9).fun_sub
          ((hasDerivAt_id' x).const_mul L)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := lt_trans hx.2 hdVM
        have hxz9 : threeEdgeZ m x < 9 :=
          (hz_strictMono (by linarith [hx.1]) hx.2 hdVM.le hzV9.le).trans hzV9
        have hd_g := (threeEdgePsi_hasDerivAt hm9 (by linarith [hx.1]) hxM hxz9).fun_sub
          ((hasDerivAt_id' x).const_mul L)
        rw [hd_g.deriv, mul_one]
        by_cases hxc : 0 ≤ threeEdgeT m x ∨ 4 ≤ threeEdgeZ m x
        · have hle_L := hPsiD_mono (by linarith [hx.1]) hx.2.le hdVM hzV9 hxc
          linarith
        · push Not at hxc
          have hleM : threeEdgePsiDeriv m x ≤ M0 ^ 2 / 2 := by
            unfold threeEdgePsiDeriv threeEdgeP threeEdgeB
            simp only [hxc.1.le, hxc.2.le, ↓reduceIte, zero_mul, zero_add]
            nlinarith [Real.cos_le_one x, sq_nonneg M0]
          linarith)
    have hcmp := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp only at hcmp; linarith
  · -- `dV ≤ d`: prove `g(x) = Psi(x) - L * x` is monotone on `[dV, d]`.
    have hcont_g : ContinuousOn (fun x => threeEdgePsi m x - L * x) (Set.Icc dV d) :=
      (hPsi_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, le_max_left d dV]⟩).sub
        (continuousOn_const.mul continuousOn_id)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc dV d) hcont_g
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := lt_of_lt_of_le hx.2 hdM
        have hxz9 : threeEdgeZ m x < 9 :=
          lt_of_lt_of_le (hz_strictMono (by linarith [hx.1]) hx.2 hdM hz9) hz9
        exact ((threeEdgePsi_hasDerivAt hm9 (by linarith [hx.1]) hxM hxz9).fun_sub
          ((hasDerivAt_id' x).const_mul L)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hxM : x < 2 * (m : ℝ) * Real.arcsin upperRadius := lt_of_lt_of_le hx.2 hdM
        have hxz9 : threeEdgeZ m x < 9 :=
          lt_of_lt_of_le (hz_strictMono (by linarith [hx.1]) hx.2 hdM hz9) hz9
        have hle := hPsiD_mono hdV0 hx.1.le hxM hxz9 (hdV_conv.imp le_of_lt le_of_lt)
        have hd_g := (threeEdgePsi_hasDerivAt hm9 (by linarith [hx.1]) hxM hxz9).fun_sub
          ((hasDerivAt_id' x).const_mul L)
        rw [hd_g.deriv, mul_one]; linarith)
    have hcmp := hmono ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
    dsimp only at hcmp; linarith

end ThreeEdgeCapAnalytic

/-! ### Part 4C: `three_edge_cap` Geometric Realization, `ZMod 2` Star-Telescoping & Corollaries -/

section ThreeEdgeCapClosure

open DiskCovering.Geometry.Basic (vadd length_vsub_swap)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (existsUnique_actual_filling)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient_of_filling)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (scaled_voronoiAdjacent_length_lt chainPolarSpan_upper)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_val)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (cap_face_count_ge edgeAtom cycleChainOfWalk cycleChainOfWalk_closed
   directedBoundaryOf_not_subset_outer_of_proper directedBoundaryOf_out_eq_in
   directedBoundaryOf_adjacent)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledNormRadius_eq_radialRho chainPolarSpan_angle_identity
   threeEdgeCapF3 threeEdgeCapF3Deriv three_edge_cap_row_excluded_on_cover
   pureShell_pocket_conservation_of_no_P3 specB17D2E2C10
   specB17D2E2C10_frontend_subbox_excluded_on_cover)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (open_chain_radial_product_ge)

private theorem te_zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact (h rfl).elim

private theorem te_zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

private theorem te_scaleNat_contains (n : ℕ) {iv : FixedIv} {x : ℝ} (h : iv.Contains x) :
    (FixedIv.scaleInt (n : Int) iv).Contains ((n : ℝ) * x) := by
  simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (n : Int) h

/-- Monotonicity of `P ↦ P sin d / 2 - F̄_3(2 √(P(1 - cos d)/2))` in `P`:
since `0 < sin d` and `F̄_3` is antitone on `[0, 6]`, increasing `P` strictly increases
the sector term and decreases the subtracted cap-area term. -/
private theorem threeEdgePsi_mono_P {d P1 P2 : ℝ}
    (hd0 : 0 < d) (hd2 : d < 2) (hP1 : 0 ≤ P1) (hP12 : P1 ≤ P2)
    (hz2 : P2 * (1 - Real.cos d) / 2 ≤ 9) :
    P1 * Real.sin d / 2 - threeEdgeFbar3 (2 * Real.sqrt (P1 * (1 - Real.cos d) / 2)) ≤
      P2 * Real.sin d / 2 - threeEdgeFbar3 (2 * Real.sqrt (P2 * (1 - Real.cos d) / 2)) := by
  have hsin_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_gt_three])
  have h1mc_nn : 0 ≤ 1 - Real.cos d := by linarith [Real.cos_le_one d]
  have hz1_nn : 0 ≤ P1 * (1 - Real.cos d) / 2 := by positivity
  have hz12 : P1 * (1 - Real.cos d) / 2 ≤ P2 * (1 - Real.cos d) / 2 := by
    have := mul_le_mul_of_nonneg_right hP12 h1mc_nn; linarith
  have hx1_nn : 0 ≤ 2 * Real.sqrt (P1 * (1 - Real.cos d) / 2) := by positivity
  have hx12 : 2 * Real.sqrt (P1 * (1 - Real.cos d) / 2) ≤
      2 * Real.sqrt (P2 * (1 - Real.cos d) / 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hz12) (by norm_num)
  have hx2_le6 : 2 * Real.sqrt (P2 * (1 - Real.cos d) / 2) ≤ 6 := by
    have hsr : Real.sqrt (P2 * (1 - Real.cos d) / 2) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_le_sqrt hz2
    linarith
  have hanti := threeEdgeFbar3_anti ⟨hx1_nn, hx12.trans hx2_le6⟩ ⟨hx1_nn.trans hx12, hx2_le6⟩ hx12
  have hsec : P1 * Real.sin d / 2 ≤ P2 * Real.sin d / 2 := by
    have := mul_le_mul_of_nonneg_right hP12 hsin_nn; linarith
  linarith

/-- Exact completeness of `Frontend.IntervalChecks.threeEdgeRowsU30` across all `B ∈ {15..19}`
and `1 ≤ m ≤ B - 10`. -/
private theorem threeEdgeRowsU30_exists {B m : ℕ}
    (hB : B ∈ ({15, 16, 17, 18, 19} : Finset ℕ)) (hm1 : 1 ≤ m) (hmHi : m ≤ B - 10) :
    ∃ (sMax tauN tauD : ℤ),
      (B, m, sMax, tauN, tauD) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.threeEdgeRowsU30 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · interval_cases m
    · exact ⟨1, 4189, 10000, by decide⟩
    · exact ⟨1, 4197, 5000, by decide⟩
    · exact ⟨1, 12507, 10000, by decide⟩
    · exact ⟨1, 16179, 10000, by decide⟩
    · exact ⟨1, 19167, 10000, by decide⟩
  · interval_cases m
    · exact ⟨2, 491, 1250, by decide⟩
    · exact ⟨2, 8029, 10000, by decide⟩
    · exact ⟨2, 243, 200, by decide⟩
    · exact ⟨2, 15693, 10000, by decide⟩
    · exact ⟨2, 2327, 1250, by decide⟩
    · exact ⟨0, 9829, 5000, by decide⟩
  · interval_cases m
    · exact ⟨2, 231, 625, by decide⟩
    · exact ⟨2, 7751, 10000, by decide⟩
    · exact ⟨2, 5971, 5000, by decide⟩
    · exact ⟨2, 3861, 2500, by decide⟩
    · exact ⟨2, 9193, 5000, by decide⟩
    · exact ⟨1, 19279, 10000, by decide⟩
    · exact ⟨-1, 9829, 5000, by decide⟩
  · interval_cases m
    · exact ⟨2, 873, 2500, by decide⟩
    · exact ⟨2, 301, 400, by decide⟩
    · exact ⟨2, 5899, 5000, by decide⟩
    · exact ⟨2, 7641, 5000, by decide⟩
    · exact ⟨2, 9123, 5000, by decide⟩
    · exact ⟨1, 19047, 10000, by decide⟩
    · exact ⟨0, 19279, 10000, by decide⟩
    · exact ⟨-2, 9829, 5000, by decide⟩
  · interval_cases m
    · exact ⟨2, 3307, 10000, by decide⟩
    · exact ⟨2, 1467, 2000, by decide⟩
    · exact ⟨2, 11693, 10000, by decide⟩
    · exact ⟨2, 3033, 2000, by decide⟩
    · exact ⟨2, 18151, 10000, by decide⟩
    · exact ⟨1, 18879, 10000, by decide⟩
    · exact ⟨0, 19047, 10000, by decide⟩
    · exact ⟨-1, 19279, 10000, by decide⟩
    · exact ⟨-3, 9829, 5000, by decide⟩

/-- Domain and slope extraction from `Frontend.IntervalChecks.checkThreeEdgeCapAll35_ok`
for any certified row `(B, m, sMax, tauN, tauD) ∈ Frontend.IntervalChecks.threeEdgeRowsU30`. -/
private theorem threeEdgeRow_domain_of_mem {B m : ℕ} {sMax tauN tauD : ℤ}
    (hRow : (B, m, sMax, tauN, tauD) ∈ DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.threeEdgeRowsU30) :
    1 ≤ m ∧ m ≤ 9 ∧ m < B ∧ (B = 15 → sMax ≤ 1) ∧ sMax ≤ 2 ∧
    let dV : ℝ := (tauN : ℝ) / (tauD : ℝ)
    0 < dV ∧ dV < 2 * (m : ℝ) * Real.arcsin upperRadius ∧
    threeEdgeZ m dV < 9 ∧ M0 ^ 2 / 2 < threeEdgePsiDeriv m dV := by
  have hbm : 1 ≤ m ∧ m ≤ 9 := by
    have hall : DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.threeEdgeRowsU30.all
        (fun (_, m', _, _, _) => decide (1 ≤ m' ∧ m' ≤ 9)) = true := by decide
    have h := List.all_eq_true.mp hall (B, m, sMax, tauN, tauD) hRow
    exact of_decide_eq_true h
  have hchk := DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeCapAll35_ok
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdgeCapAll35 at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  have hrowC := hchk.2 (B, m, sMax, tauN, tauD) hRow
  have hsMaxB : (B = 15 → sMax ≤ 1) ∧ sMax ≤ 2 := by
    have h1 := hrowC.1
    by_cases hB15 : B = 15
    · simp only [hB15, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
      exact ⟨fun _ => h1, by omega⟩
    · have hne : (B == 15) = false := beq_false_of_ne hB15
      simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
      exact ⟨fun h => (hB15 h).elim, h1⟩
  have h1d := hrowC.2
  clear hchk hrowC
  unfold DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks.checkThreeEdge1DRow at h1d
  dsimp only at h1d
  split at h1d
  · cases h1d
  rename_i hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  rcases hbad with ⟨⟨hm_lt_B, htauN_pos⟩, htauD_pos⟩
  set dIv := FixedIv.ofFrac tauN tauD
  set dV : ℝ := (tauN : ℝ) / (tauD : ℝ)
  have hdC : dIv.Contains dV := FixedIv.ofFrac_contains htauD_pos.ne'
  have hdV_pos : 0 < dV := div_pos (Int.cast_pos.mpr htauN_pos) (Int.cast_pos.mpr htauD_pos)
  set tIv := FixedIv.sub (FixedIv.divPosInt dIv 2) (FixedIv.scaleInt ((m - 1 : ℕ) : Int) alpha30Iv)
  have htC : tIv.Contains (threeEdgeT m dV) := FixedIv.sub_contains
    (by simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) hdC)
    (te_scaleNat_contains (m - 1) alpha30Iv_contains)
  split at h1d
  · cases h1d
  rename_i hcd
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hcd
  have h2mC : (FixedIv.scaleInt (2 * (m : Int)) alpha30Iv).Contains
      (2 * (m : ℝ) * Real.arcsin upperRadius) := by
    have h := FixedIv.scaleInt_contains (2 * (m : Int)) alpha30Iv_contains
    push_cast at h; exact h
  have hdV_lt : dV < 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hsubC := FixedIv.sub_contains h2mC hdC
    have hpos : (0 : ℝ) < 2 * (m : ℝ) * Real.arcsin upperRadius - dV :=
      lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hcd.1) S_pos_real) hsubC.1
    linarith
  split at h1d
  · cases h1d
  rename_i _x_pb pIv bIv active hpb
  have hpbC : pIv.Contains (threeEdgeP m dV) ∧ bIv.Contains (threeEdgeB m dV) := by
    split at hpb
    · rename_i hth
      simp only [Option.some.injEq, Prod.mk.injEq] at hpb
      rcases hpb with ⟨rfl, rfl, rfl⟩
      have htV_le0 : threeEdgeT m dV ≤ 0 :=
        htC.2.trans (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hth) S_pos_real.le)
      unfold threeEdgeP threeEdgeB
      simp only [htV_le0, ↓reduceIte]
      exact ⟨FixedIv.sq_contains m30Iv_contains, FixedIv.zero_contains⟩
    · rename_i _hth
      split at hpb
      · rename_i htl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at htl
        have htV_pos : 0 < threeEdgeT m dV :=
          lt_of_lt_of_le (div_pos (Int.cast_pos.mpr htl.1) S_pos_real) htC.1
        split at hpb
        · rename_i _x_o fIv lpIv _ _ hown
          simp only [Option.some.injEq, Prod.mk.injEq] at hpb
          rcases hpb with ⟨rfl, rfl, rfl⟩
          have h2tC : (FixedIv.scaleInt 2 tIv).Contains (2 * threeEdgeT m dV) :=
            te_scaleNat_contains 2 htC
          obtain ⟨hfC, hlpC, _, _, _⟩ := ownerFnIv_sound hown h2tC
          rw [show 2 * threeEdgeT m dV / 2 = threeEdgeT m dV by ring] at hfC hlpC
          unfold threeEdgeP threeEdgeB
          simp only [not_le.mpr htV_pos, ↓reduceIte]
          exact ⟨FixedIv.sq_contains hfC, hlpC⟩
        · cases hpb
      · cases hpb
  clear hpb
  set co := FixedIv.cos dIv
  set si := FixedIv.sin dIv
  set zIv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.sub FixedIv.one co)) 2
  set zpIv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv (FixedIv.sub FixedIv.one co)) si)) 2
  set der0Iv := FixedIv.divPosInt (FixedIv.mul pIv (FixedIv.add (FixedIv.mul bIv si) co)) 2
  have hcoC : co.Contains (Real.cos dV) := FixedIv.cos_contains hdC
  have hsiC : si.Contains (Real.sin dV) := FixedIv.sin_contains hdC
  have hzC : zIv.Contains (threeEdgeZ m dV) := by
    unfold threeEdgeZ
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.sub_contains FixedIv.one_contains hcoC))
  have hzpC : zpIv.Contains (threeEdgeZp m dV) := by
    unfold threeEdgeZp
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.add_contains
        (FixedIv.mul_contains hpbC.2 (FixedIv.sub_contains FixedIv.one_contains hcoC)) hsiC))
  have hder0C : der0Iv.Contains (threeEdgeP m dV * (threeEdgeB m dV * Real.sin dV + Real.cos dV) / 2) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains hpbC.1 (FixedIv.add_contains (FixedIv.mul_contains hpbC.2 hsiC) hcoC))
  split at h1d
  · cases h1d
  rename_i _x_vd valIv derIv hvd
  have hvd_ok : threeEdgeZ m dV < 9 ∧ derIv.Contains (threeEdgePsiDeriv m dV) := by
    split at hvd
    · rename_i hzh
      split at hvd
      · simp only [Option.some.injEq, Prod.mk.injEq] at hvd
        rcases hvd with ⟨rfl, rfl⟩
        have hzV4 : threeEdgeZ m dV ≤ 4 := hzC.2.trans (by
          have h1 : (zIv.hi : ℝ) / (S : ℝ) ≤ ((4 * S : Int) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr hzh) S_pos_real.le
          push_cast at h1; rwa [mul_div_cancel_right₀ _ S_ne_zero_real] at h1)
        refine ⟨by linarith, ?_⟩
        unfold threeEdgePsiDeriv; simp only [hzV4, ↓reduceIte]; exact hder0C
      · cases hvd
    · rename_i _hzh
      split at hvd
      · rename_i hzm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hzm
        have hzV_gt4 : 4 < threeEdgeZ m dV := lt_of_lt_of_le (by
          have h1 : ((4 * S : Int) : ℝ) / (S : ℝ) < (zIv.lo : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hzm.1) S_pos_real
          push_cast at h1; rwa [mul_div_cancel_right₀ _ S_ne_zero_real] at h1) hzC.1
        have hzV_lt9 : threeEdgeZ m dV < 9 := lt_of_le_of_lt hzC.2 (by
          have h1 : (zIv.hi : ℝ) / (S : ℝ) < ((9 * S : Int) : ℝ) / (S : ℝ) :=
            div_lt_div_of_pos_right (Int.cast_lt.mpr hzm.2) S_pos_real
          push_cast at h1; rwa [mul_div_cancel_right₀ _ S_ne_zero_real] at h1)
        split at hvd
        · cases hvd
        · rename_i _x_sz sz hsz
          split at hvd
          · rename_i _x1 _x2 _x3 f3rt ratioRt zpSz hf3 hrat hzs
            simp only [Option.some.injEq, Prod.mk.injEq] at hvd
            rcases hvd with ⟨rfl, rfl⟩
            have hszC := (fastSqrt_contains hsz hzC).1
            set xV : ℝ := 2 * Real.sqrt (threeEdgeZ m dV)
            have hxC : (FixedIv.scaleInt 2 sz).Contains xV := te_scaleNat_contains 2 hszC
            have hxp2C := FixedIv.add_contains hxC
              (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 2)
            have h6mxC := FixedIv.sub_contains
              (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 6) hxC
            have hratC : ratioRt.Contains (Real.sqrt ((xV + 2) / (6 - xV))) := by
              cases hdivR : FixedIv.div (FixedIv.add (FixedIv.scaleInt 2 sz) (FixedIv.ofInt 2))
                  (FixedIv.sub (FixedIv.ofInt 6) (FixedIv.scaleInt 2 sz)) with
              | none => rw [hdivR] at hrat; cases hrat
              | some qR =>
                rw [hdivR] at hrat
                exact (fastSqrt_contains hrat (FixedIv.div_contains hdivR hxp2C h6mxC).1).1
            have hf3pC : (FixedIv.divPosInt (FixedIv.mul
                (FixedIv.sub (FixedIv.ofInt 4) (FixedIv.scaleInt 2 sz)) ratioRt) 2).Contains
                (threeEdgeCapF3Deriv xV) := by
              unfold threeEdgeCapF3Deriv
              simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains (FixedIv.sub_contains
                  (by simpa only [Int.cast_ofNat] using FixedIv.ofInt_contains 4) hxC) hratC)
            have hzsC := (FixedIv.div_contains hzs hzpC hszC).1
            refine ⟨hzV_lt9, ?_⟩
            unfold threeEdgePsiDeriv; simp only [not_le.mpr hzV_gt4, ↓reduceIte]
            exact FixedIv.sub_contains hder0C (FixedIv.mul_contains hf3pC hzsC)
          · cases hvd
      · cases hvd
  clear hvd
  split at h1d
  · cases h1d
  rename_i hderGt
  simp only [not_le] at hderGt
  have hm2C : (FixedIv.divPosInt (FixedIv.sq m30Iv) 2).Contains (M0 ^ 2 / 2) := by
    simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.sq_contains m30Iv_contains)
  have hsubC := FixedIv.sub_contains hvd_ok.2 hm2C
  have hder_pos : 0 < threeEdgePsiDeriv m dV - M0 ^ 2 / 2 :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hderGt) S_pos_real) hsubC.1
  exact ⟨hbm.1, hbm.2, hm_lt_B, hsMaxB.1, hsMaxB.2, hdV_pos, hdV_lt, hvd_ok.1, by linarith⟩

/-- Any 3-edge chain `O_a — u — v — O_{a+m}` with `1 ≤ m ≤ 9` and `m < D.B`
AUTOMATICALLY satisfies `chainPolarSpan D m a < 2` (because `2 M_0 sin 1 > 6`,
while any 3-edge chain has endpoint distance `< 6 U`). -/
private theorem threeEdge_chain_dCap_lt_two (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) (hmB : m < D.B)
    {u v : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    chainPolarSpan D m a < 2 := by
  have hu := upperRadius_pos
  have hM0_gt : (3586 / 1000 : ℝ) < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hα_lt : Real.arcsin upperRadius < 22 / 100 := by
    have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show (0 : Int) < S by decide)
    have h1 := alpha30Iv_contains.2
    have h2 : (alpha30Iv.hi : ℝ) / (S : ℝ) < 22 / 100 := by
      rw [div_lt_div_iff₀ hSR (by norm_num)]
      exact_mod_cast (show 100 * alpha30Iv.hi < 22 * S by decide)
    exact lt_of_le_of_lt h1 h2
  set d := chainPolarSpan D m a
  have hd_le : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1
    rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      cases m with
      | zero => omega
      | succ k => push_cast; ring
    have h2m : 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius + 2 * Real.arcsin upperRadius =
        2 * (m : ℝ) * Real.arcsin upperRadius := by rw [← hm_sub]; ring
    linarith
  have hd_lt4 : d < 4 := by
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm9
    nlinarith [Real.arcsin_nonneg.mpr hu.le]
  -- Triangle inequality on 3 Voronoi edges gives `|O_{a+m} - O_a| < 6 U`:
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
  have hl1 : length (vsub p1 p0) < 2 * upperRadius :=
    scaled_voronoiAdjacent_length_lt D hT.1 hadj1
  have hl2 : length (vsub p2 p1) < 2 * upperRadius :=
    scaled_voronoiAdjacent_length_lt D hT.1 hadj2
  have hl3 : length (vsub p3 p2) < 2 * upperRadius :=
    scaled_voronoiAdjacent_length_lt D hT.1 hadj3
  have hx_lt6 : length (vsub p3 p0) / upperRadius < 6 := by
    have htri : length (vsub p3 p0) ≤ length (vsub p1 p0) + length (vsub p2 p1) + length (vsub p3 p2) := by
      have heq : vsub p3 p0 = vadd (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2) := by
        ext <;> dsimp [vsub, vadd] <;> ring
      rw [heq]
      linarith [ob2_triangle_le (vadd (vsub p1 p0) (vsub p2 p1)) (vsub p3 p2),
        ob2_triangle_le (vsub p1 p0) (vsub p2 p1)]
    rw [div_lt_iff₀ hu]; linarith
  -- Lower bound `|p3 - p0| / U ≥ 2 M_0 sin(angle p0 p3 / 2)`:
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hang_eq : angle p0 p3 = min d (2 * Real.pi - d) := hid.2.2.2.2
  by_contra hge; push Not at hge
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hang_ge2 : 2 ≤ angle p0 p3 := by
    rw [hang_eq]; exact le_min hge (by linarith)
  have hang_le_pi : angle p0 p3 ≤ Real.pi := (angle_mem_Icc p0 p3).2
  have hsin_ge : (838 / 1000 : ℝ) < Real.sin (angle p0 p3 / 2) := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (show (1 : ℝ) ≤ angle p0 p3 / 2 by linarith)
    linarith [threeEdge_sin1_sin2_bounds.1]
  have hr1 : M0 < length p0 / upperRadius := (lemma_B1_radial_band D hT.1 a).1
  have hr2 : M0 < length p3 / upperRadius := (lemma_B1_radial_band D hT.1 (ownerStep D m a)).1
  have hsq_eq := sqDist_div_U_sq_eq_chordSq p0 p3
  unfold DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle.chordSq at hsq_eq
  have hsq_len : sqDist p0 p3 / upperRadius ^ 2 = (length (vsub p3 p0) / upperRadius) ^ 2 := by
    rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  rw [hsq_len] at hsq_eq
  have h4M2 : 4 * M0 ^ 2 * Real.sin (angle p0 p3 / 2) ^ 2 ≤ (length (vsub p3 p0) / upperRadius) ^ 2 := by
    have hprod : M0 ^ 2 ≤ (length p0 / upperRadius) * (length p3 / upperRadius) := by
      have : M0 ^ 2 = M0 * M0 := by ring
      rw [this]; exact mul_le_mul hr1.le hr2.le (by linarith) (by linarith)
    have hsq_nn := sq_nonneg (length p0 / upperRadius - length p3 / upperRadius)
    nlinarith [sq_nonneg (Real.sin (angle p0 p3 / 2))]
  have h2M_gt6 : 6 < 2 * M0 * Real.sin (angle p0 p3 / 2) := by nlinarith
  have hx_nn : 0 ≤ length (vsub p3 p0) / upperRadius := div_nonneg (length_nonneg _) hu.le
  nlinarith

/-- Strictly enclosed interior sites of a 3-edge cap filling `S` with interior endpoints `u, v`. -/
noncomputable def enclosedInterior (D : RadialStrictVoronoiCover 30 radius)
    (u v : Fin D.m) (S : Finset D.Face) : Finset (Fin D.m) :=
  (D.interiorSites \ {u, v}).filter (fun z => ∃ f ∈ S, z ∈ f.val)

private theorem enclosedInterior_swap (D : RadialStrictVoronoiCover 30 radius)
    (u v : Fin D.m) (S : Finset D.Face) :
    enclosedInterior D v u S = enclosedInterior D u v S := by
  ext z; simp only [enclosedInterior, Finset.mem_filter, Finset.mem_sdiff, Finset.pair_comm]

/-- Exact `ZMod 2` cycle filling for ANY 3-edge chain `O_a — u — v — O_{a+m}`
(`1 ≤ m < D.B`, distinct interior vertices `u, v`). -/
private theorem three_edge_cap_cycle_filling (D : RadialStrictVoronoiCover 30 radius)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    ∃ S : Finset D.Face,
      let V_rim : Finset (Fin D.m) :=
        ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u}
      let I : Finset (Fin D.m) := enclosedInterior D u v S
      (∀ f ∈ S, f.val ⊆ V_rim ∪ I) ∧
      (∀ z ∈ I, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
      (∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S) ∧
      (∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S) ∧
      directedBoundaryOf D S =
        ((Finset.univ : Finset (Fin m)).image (fun t =>
          (D.boundary.owner (ownerStep D t.val a),
           D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
        {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} ∧
      m + 1 + 2 * I.card ≤ S.card ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  let L := m + 3
  let w : Fin L → Fin D.m := fun t =>
    if t.val ≤ m then D.boundary.owner (ownerStep D t.val a)
    else if t.val = m + 1 then v
    else u
  have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
  have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
  have hwInj : Function.Injective w := by
    intro x y h
    dsimp only [w] at h
    split_ifs at h with hx hy hy hx1 hy1 hy1 hx1 hy1
    · have hsh : boundaryShift D a x.val = boundaryShift D a y.val := by
        rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h
      exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh)
    · exact (hvNotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (huNotB (h ▸ D.boundary.owner_boundary _)).elim
    · exact (hvNotB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact Fin.ext (by omega)
    · exact (huv h.symm).elim
    · exact (huNotB (h.symm ▸ D.boundary.owner_boundary _)).elim
    · exact (huv h).elim
    · exact Fin.ext (by dsimp [L] at *; omega)
  have hadjW : ∀ t : Fin L, VoronoiAdjacent D.center (w t) (w (finRotate L t)) := by
    intro t
    have hrot_val : (finRotate L t).val = (t.val + 1) % L := finRotate_val t
    by_cases hlt : t.val < m
    · have hr : (finRotate L t).val = t.val + 1 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
      have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
        Function.iterate_succ_apply' D.boundary.next t.val a
      have hw1 : w t = D.boundary.owner (ownerStep D t.val a) := by dsimp [w]; rw [ite_eq_left (by omega)]
      have hw2 : w (finRotate L t) = D.boundary.owner (D.boundary.next (ownerStep D t.val a)) := by
        dsimp [w]; rw [hr, ite_eq_left (by omega), hstep]
      rw [hw1, hw2]; exact boundary_next_adjacent D _
    · by_cases hm_eq : t.val = m
      · have hr : (finRotate L t).val = m + 1 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
        have hw1 : w t = D.boundary.owner (ownerStep D m a) := by dsimp [w]; rw [hm_eq, ite_eq_left le_rfl]
        have hw2 : w (finRotate L t) = v := by dsimp [w]; rw [hr, ite_eq_right (by omega), ite_eq_left rfl]
        rw [hw1, hw2]; exact hadj3.symm
      · by_cases hm1_eq : t.val = m + 1
        · have hr : (finRotate L t).val = m + 2 := by rw [hrot_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          have hw1 : w t = v := by dsimp [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl]
          have hw2 : w (finRotate L t) = u := by dsimp [w]; rw [hr, ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hw1, hw2]; exact hadj2.symm
        · have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
          have hr : (finRotate L t).val = 0 := by rw [hrot_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
          have hw1 : w t = u := by dsimp [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hw2 : w (finRotate L t) = D.boundary.owner a := by dsimp [w]; rw [hr, ite_eq_left (by omega)]; rfl
          rw [hw1, hw2]; exact hadj1.symm
  let cyc := cycleChainOfWalk D w hadjW
  have hcl := cycleChainOfWalk_closed D w hadjW
  obtain ⟨coeff, hfill, _⟩ := existsUnique_actual_filling D.normalizedCover cyc hcl
  let S : Finset D.Face := Finset.univ.filter (fun f => coeff f ≠ 0)
  have hcoeff_eq_ind : coeff = faceIndicator D S := by
    funext f; simp only [faceIndicator, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : coeff f = 0
    · simp [h0]
    · simp [te_zmod2_eq_one_of_ne_zero h0]
  have hfillS : (∑ f, faceIndicator D S f • faceBoundary f) = cyc := hcoeff_eq_ind ▸ hfill
  have hWalkEdge_inj : Function.Injective (fun t : Fin L => edgeOfAdjacent (hadjW t)) := by
    intro x y h
    have hval := congrArg Subtype.val h
    change ({w x, w (finRotate L x)} : Finset (Fin D.m)) = {w y, w (finRotate L y)} at hval
    have hxMem : w x ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    have hx1Mem : w (finRotate L x) ∈ ({w y, w (finRotate L y)} : Finset (Fin D.m)) := by rw [← hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxMem hx1Mem
    rcases hxMem with h1 | h1
    · exact hwInj h1
    · rcases hx1Mem with h2 | h2
      · exfalso
        have h2rot : finRotate L (finRotate L y) = y := by rw [← hwInj h1, hwInj h2]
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
      unfold edgeAtom; exact ite_eq_right (fun h => hex ⟨s, h⟩)
  have hEdgeWalk_iff : ∀ e : Edge D.center,
      (∃ t : Fin L, e = edgeOfAdjacent (hadjW t)) ↔
      (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
        ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
    intro e
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · right; right; right
        refine ⟨⟨t.val, hlt⟩, Subtype.ext ?_⟩
        have hr : (finRotate L t).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        change ({w t, w (finRotate L t)} : Finset (Fin D.m)) =
          {D.boundary.owner (ownerStep D t.val a), D.boundary.owner (D.boundary.next (ownerStep D t.val a))}
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · by_cases hm_eq : t.val = m
        · right; right; left; apply Subtype.ext
          have hr : (finRotate L t).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {v, D.boundary.owner (ownerStep D m a)}
          dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
        · by_cases hm1_eq : t.val = m + 1
          · right; left; apply Subtype.ext
            have hr : (finRotate L t).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {u, v}
            dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega),
              ite_eq_right (by omega), Finset.pair_comm]
          · left; apply Subtype.ext
            have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (finRotate L t).val = 0 := by rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            change ({w t, w (finRotate L t)} : Finset (Fin D.m)) = {D.boundary.owner a, u}
            dsimp only [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (by omega),
              Finset.pair_comm]; rfl
    · rintro (rfl | rfl | rfl | ⟨t, rfl⟩)
      · refine ⟨⟨m + 2, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show m + 2 + 1 = L from rfl, Nat.mod_self]
        change ({D.boundary.owner a, u} : Finset (Fin D.m)) = {w ⟨m + 2, _⟩, w (finRotate L ⟨m + 2, _⟩)}
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr, ite_eq_left (Nat.zero_le m),
          ownerStep_zero, Finset.pair_comm]
      · refine ⟨⟨m + 1, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        change ({u, v} : Finset (Fin D.m)) = {w ⟨m + 1, _⟩, w (finRotate L ⟨m + 1, _⟩)}
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr, ite_eq_right (by omega),
          ite_eq_right (by omega), Finset.pair_comm]
      · refine ⟨⟨m, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨m, by dsimp [L]; omega⟩).val = m + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        change ({v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)) =
          {w ⟨m, _⟩, w (finRotate L ⟨m, _⟩)}
        dsimp only [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl, Finset.pair_comm]
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, Subtype.ext ?_⟩
        have hr : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        change ({D.boundary.owner (ownerStep D t.val a),
          D.boundary.owner (D.boundary.next (ownerStep D t.val a))} : Finset (Fin D.m)) =
          {w ⟨t.val, _⟩, w (finRotate L ⟨t.val, _⟩)}
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
  have hCoeff_eval : ∀ e : Edge D.center,
      edgeCoefficient (faceIndicator D S) e =
        if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
          ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
        then 1 else 0 := by
    intro e; rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]; simp only [hEdgeWalk_iff]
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
  have hArc_in : ∀ t : Fin m, boundaryEdgeFace D (ownerStep D t.val a) ∈ S := by
    intro t
    have h1 := hBnd_unique (ownerStep D t.val a)
    rw [hCoeff_eval, ite_eq_left (Or.inr (Or.inr (Or.inr ⟨t, rfl⟩)))] at h1
    by_contra hnot; simp [faceIndicator, hnot] at h1
  have hOut_not : ∀ t : Fin (D.B - m), boundaryEdgeFace D (ownerStep D (m + t.val) a) ∉ S := by
    intro t
    let k := ownerStep D (m + t.val) a
    have h1 := hBnd_unique k
    rw [hCoeff_eval] at h1
    have hnot : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
        edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3 ∨
        ∃ s : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
          edgeOfAdjacent (boundary_next_adjacent D (ownerStep D s.val a))) := by
      have hnoU (h : u ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m))) : False := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> exact huNotB (h ▸ D.boundary.owner_boundary _)
      have hnoV (h : v ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m))) : False := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> exact hvNotB (h ▸ D.boundary.owner_boundary _)
      rintro (h1' | h2' | h3' | ⟨s, hs⟩)
      · exact hnoU (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
          {D.boundary.owner a, u} from congrArg Subtype.val h1']; simp)
      · exact hnoU (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
          {u, v} from congrArg Subtype.val h2']; simp)
      · exact hnoV (by rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
          {v, D.boundary.owner (ownerStep D m a)} from congrArg Subtype.val h3']; simp)
      · have hval := congrArg Subtype.val hs
        change ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) =
          {D.boundary.owner (ownerStep D s.val a),
           D.boundary.owner (D.boundary.next (ownerStep D s.val a))} at hval
        have h7 := seven_le_boundary D
        have hm' : D.boundary.owner k ∈ ({D.boundary.owner (ownerStep D s.val a),
            D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset (Fin D.m)) := by
          rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with h' | h'
        · have hsh : boundaryShift D a (m + t.val) = boundaryShift D a s.val := by
            rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h'
          have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh; omega
        · have hk1 : k = D.boundary.next (ownerStep D s.val a) := D.owner_injective h'
          have hm2 : D.boundary.owner (D.boundary.next k) ∈ ({D.boundary.owner (ownerStep D s.val a),
              D.boundary.owner (D.boundary.next (ownerStep D s.val a))} : Finset (Fin D.m)) := by
            rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h2 | h2
          · have h2' : D.boundary.next (D.boundary.next (ownerStep D s.val a)) = ownerStep D s.val a :=
              hk1 ▸ D.owner_injective h2
            have hsh : boundaryShift D (ownerStep D s.val a) 2 = boundaryShift D (ownerStep D s.val a) 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact h2'
            have := (boundaryShift_eq_iff D (ownerStep D s.val a) (by omega) (by omega)).mp hsh; omega
          · have h2' : D.boundary.next k = D.boundary.next (ownerStep D s.val a) := D.owner_injective h2
            rw [hk1] at h2'
            have h2'' := D.boundary.next_injective h2'
            exact (boundary_next_adjacent D (ownerStep D s.val a)).1 (congrArg D.boundary.owner h2''.symm)
    rw [ite_eq_right hnot] at h1
    intro hmem; change boundaryEdgeFace D k ∈ S at hmem
    simp only [faceIndicator, hmem, ↓reduceIte] at h1; exact zero_ne_one h1
  -- Directed boundary equals exact forward cycle
  have hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)} := by
    have hSupp : ∀ x y : Fin D.m,
        ((x, y) ∈ directedBoundaryOf D S ∨ (y, x) ∈ directedBoundaryOf D S) ↔
        ∃ t : Fin L, ({x, y} : Finset (Fin D.m)) = {w t, w (finRotate L t)} := by
      intro x y
      constructor
      · intro hor
        have hadjXY : VoronoiAdjacent D.center x y := by
          rcases hor with h | h
          · exact directedBoundaryOf_adjacent D h
          · exact (directedBoundaryOf_adjacent D h).symm
        let e := edgeOfAdjacent hadjXY
        have h1 := (edgeCoefficient_faceIndicator_iff D S e hadjXY.1 rfl).1.mpr hor
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e] at h1
        by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, ht⟩ := hex; exact ⟨t, congrArg Subtype.val ht⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 (by decide)
      · rintro ⟨t, hEq⟩
        let e := edgeOfAdjacent (hadjW t)
        have hne : x ≠ y := by
          intro hxy; subst hxy
          have hc := congrArg Finset.card hEq
          have htne : t ≠ finRotate L t := by
            intro h; have := congrArg Fin.val h; rw [finRotate_val] at this
            by_cases hlt : t.val + 1 < L
            · rw [Nat.mod_eq_of_lt hlt] at this; omega
            · rw [show t.val + 1 = L by dsimp [L] at t ⊢; omega, Nat.mod_self] at this; dsimp [L] at *; omega
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair (hwInj.ne htne)] at hc; omega
        have h1 : edgeCoefficient (faceIndicator D S) e = 1 := by
          rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e, ite_eq_left ⟨t, rfl⟩]
        exact (edgeCoefficient_faceIndicator_iff D S e hne hEq.symm).1.mp h1
    let t0 : Fin L := ⟨0, by dsimp [L]; omega⟩
    have hfwd0 : (w t0, w (finRotate L t0)) ∈ directedBoundaryOf D S := by
      have hrot0 : (finRotate L t0).val = 1 := by
        rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L, t0]; omega)]
      have hw0 : w t0 = D.boundary.owner a := by dsimp [w, t0]; rfl
      have hw1 : w (finRotate L t0) = D.boundary.owner (D.boundary.next a) := by
        dsimp only [w]; rw [hrot0, ite_eq_left hm1]; rfl
      rw [hw0, hw1]
      obtain ⟨f0, hf0⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half a
      obtain ⟨_, _, h1, h2, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f0 hf0
      rw [boundaryEdgeFace_unique D a h1 h2] at hf0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨boundaryEdgeFace D a, hArc_in ⟨0, by omega⟩, hf0⟩, ?_⟩
      intro hrev
      obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hrev
      have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
        full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
      have hmemOut : (D.boundary.owner a, D.boundary.owner (D.boundary.next a)) ∈ outerEdges D.boundary :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      rw [← hfull] at hmemOut
      exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, hg⟩)
    rw [directedBoundaryOf_simple_cycle_forward D S (by dsimp [L]; omega) w hwInj hSupp t0 hfwd0]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases hlt : t.val < m
      · left; refine ⟨⟨t.val, hlt⟩, ?_⟩
        have hr : (finRotate L t).val = t.val + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · by_cases hm_eq : t.val = m
        · right; left
          have hr : (finRotate L t).val = m + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
          dsimp only [w]; rw [hm_eq, ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]
        · by_cases hm1_eq : t.val = m + 1
          · right; right; left
            have hr : (finRotate L t).val = m + 2 := by rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]; omega
            dsimp only [w]; rw [hm1_eq, ite_eq_right (by omega), ite_eq_left rfl, hr,
              ite_eq_right (by omega), ite_eq_right (by omega)]
          · right; right; right
            have hm2_eq : t.val = m + 2 := by dsimp [L] at t; omega
            have hr : (finRotate L t).val = 0 := by rw [finRotate_val, show t.val + 1 = L by dsimp [L]; omega, Nat.mod_self]
            dsimp only [w]; rw [hm2_eq, ite_eq_right (by omega), ite_eq_right (by omega), hr,
              ite_eq_left (by omega)]; rfl
    · rintro (⟨t, rfl⟩ | rfl | rfl | rfl)
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨t.val, by dsimp [L]; omega⟩).val = t.val + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        have hstep : ownerStep D (t.val + 1) a = D.boundary.next (ownerStep D t.val a) :=
          Function.iterate_succ_apply' D.boundary.next t.val a
        dsimp only [w]; rw [ite_eq_left (by omega), hr, ite_eq_left (by omega), hstep]
      · refine ⟨⟨m, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m, by dsimp [L]; omega⟩).val = m + 1 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        dsimp only [w]; rw [ite_eq_left le_rfl, hr, ite_eq_right (by omega), ite_eq_left rfl]
      · refine ⟨⟨m + 1, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m + 1, by dsimp [L]; omega⟩).val = m + 2 := by
          rw [finRotate_val, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_left rfl, hr,
          ite_eq_right (by omega), ite_eq_right (by omega)]
      · refine ⟨⟨m + 2, by dsimp [L]; omega⟩, ?_⟩
        have hr : (finRotate L ⟨m + 2, by dsimp [L]; omega⟩).val = 0 := by
          rw [finRotate_val, show m + 2 + 1 = L from rfl, Nat.mod_self]
        dsimp only [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega), hr,
          ite_eq_left (Nat.zero_le m), ownerStep_zero]
  let V_rim : Finset (Fin D.m) :=
    ((Finset.univ : Finset (Fin (m + 1))).image (fun t => D.boundary.owner (ownerStep D t.val a))) ∪ {v, u}
  let I : Finset (Fin D.m) := enclosedInterior D u v S
  have hVrim_eq : V_rim = Finset.univ.image w := by
    ext z
    simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨t, rfl⟩ | rfl | rfl)
      · refine ⟨⟨t.val, by dsimp [L]; omega⟩, ?_⟩; dsimp [w]; rw [ite_eq_left (by omega)]
      · refine ⟨⟨m + 1, by dsimp [L]; omega⟩, ?_⟩; dsimp [w]; rw [ite_eq_right (by omega), ite_eq_left rfl]
      · refine ⟨⟨m + 2, by dsimp [L]; omega⟩, ?_⟩; dsimp [w]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rintro ⟨t, rfl⟩
      dsimp only [w]
      split_ifs with h1 h2
      · left; exact ⟨⟨t.val, by omega⟩, rfl⟩
      · right; left; rfl
      · right; right; rfl
  have hSub : ∀ f ∈ S, f.val ⊆ V_rim ∪ I := by
    intro f hfS z hzf
    by_cases hzI : z ∈ D.interiorSites
    · by_cases hzuv : z = u ∨ z = v
      · rcases hzuv with rfl | rfl <;> exact Finset.mem_union_left I (by simp [V_rim])
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hzI, by simp [hzuv]⟩, f, hfS, hzf⟩)
    · refine Finset.mem_union_left I ?_
      have hzB : z ∈ BoundarySites D := not_not.mp ((mem_interiorSites_iff D z).not.mp hzI)
      by_contra hzNotRim
      rw [hVrim_eq] at hzNotRim
      have hzero : ∀ e : Edge D.center, z ∈ e.val → edgeCoefficient (faceIndicator D S) e = 0 := by
        intro e hze
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
          rintro ⟨t, rfl⟩
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact hzNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          · exact hzNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hnot
      have hf0 := VoronoiFaceCoefficients.boundary_site_faces_zero D.normalizedCover
        (faceIndicator D S) z hzB hzero f hzf
      simp [faceIndicator, hfS] at hf0
  have hI_closed : ∀ z ∈ I, ∀ f : D.Face, z ∈ f.val → f ∈ S := by
    intro z hzI
    obtain ⟨hzSdiff, f0, hf0S, hzf0⟩ := Finset.mem_filter.mp hzI
    obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
    have hzNotRim : z ∉ Finset.univ.image w := by
      rw [← hVrim_eq]
      intro h; simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at h
      rcases h with ⟨t, _, rfl⟩ | rfl | rfl
      · exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
      · exact hzNotUV (by simp)
      · exact hzNotUV (by simp)
    let bInd : D.Face → ZMod 2 := fun f => 1 + faceIndicator D S f
    have hb_zero : ∀ e : Edge D.center, z ∈ e.val → edgeCoefficient bInd e = 0 := by
      intro e hze
      have hnoCyc : edgeCoefficient (faceIndicator D S) e = 0 := by
        rw [edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
        have hnot : ¬ ∃ t : Fin L, e = edgeOfAdjacent (hadjW t) := by
          rintro ⟨t, rfl⟩
          simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact hzNotRim (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
          · exact hzNotRim (Finset.mem_image.mpr ⟨finRotate L t, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hnot
      have hzNeB : z ∉ BoundarySites D := (mem_interiorSites_iff D z).mp hzInt
      have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) e = 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
          full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
        rw [hfull] at h1
        apply te_zmod2_eq_zero_of_ne_one; intro hc
        rcases h1.mp hc with hm | hm <;> obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm <;>
          rcases (e.mem_iff z).mp hze with rfl | rfl
        · exact hzNeB (by rw [show e.src = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
        · exact hzNeB (by rw [show e.dst = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hzNeB (by rw [show e.src = D.boundary.owner (D.boundary.next j) from (congrArg Prod.snd hj).symm]; exact D.boundary.owner_boundary _)
        · exact hzNeB (by rw [show e.dst = D.boundary.owner j from (congrArg Prod.fst hj).symm]; exact D.boundary.owner_boundary j)
      have hadd : edgeCoefficient bInd e =
          edgeCoefficient (faceIndicator D Finset.univ) e + edgeCoefficient (faceIndicator D S) e := by
        simp only [edgeCoefficient, bInd, faceIndicator, Finset.mem_univ, ↓reduceIte, add_mul,
          Finset.sum_add_distrib]
      rw [hadd, hfull0, hnoCyc, add_zero]
    have hbf0 : bInd f0 = 0 := by simp [bInd, faceIndicator, hf0S]
    intro f hzf
    have hbf := VoronoiFaceCoefficients.incident_faces_zero_of_one_zero D.normalizedCover
      bInd z hb_zero f0 hzf0 hbf0 f hzf
    by_contra hnot; simp [bInd, faceIndicator, hnot] at hbf
  -- Euler / `ZMod 2` rank lower bound on `S.card`:
  have hCard : m + 1 + 2 * I.card ≤ S.card := by
    let E_rim : Finset (Edge D.center) := Finset.univ.image (fun t : Fin L => edgeOfAdjacent (hadjW t))
    have hDisjVI : Disjoint V_rim I := by
      rw [Finset.disjoint_left]; intro z hzR hzI
      obtain ⟨hzSdiff, _⟩ := Finset.mem_filter.mp hzI
      obtain ⟨hzInt, hzNotUV⟩ := Finset.mem_sdiff.mp hzSdiff
      simp only [V_rim, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hzR
      rcases hzR with ⟨t, _, rfl⟩ | rfl | rfl
      · exact (mem_interiorSites_iff D _).mp hzInt (D.boundary.owner_boundary _)
      · exact hzNotUV (by simp)
      · exact hzNotUV (by simp)
    have hVrim_card : V_rim.card = L := by
      rw [hVrim_eq, Finset.card_image_of_injective _ hwInj, Finset.card_univ, Fintype.card_fin]
    have hErim_card : E_rim.card = L := by
      rw [Finset.card_image_of_injective _ hWalkEdge_inj, Finset.card_univ, Fintype.card_fin]
    have hRim_edges : ∀ e : Edge D.center, e ∈ E_rim ↔ (S.filter (fun f => touch f e)).card = 1 := by
      intro e
      rw [← (edgeCoefficient_faceIndicator_iff D S e e.src_ne_dst e.val_eq).2.1,
        edgeCoefficient_of_filling _ _ hfillS e, hcyc_eval e]
      simp only [E_rim, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact ite_eq_left ⟨t, rfl⟩
      · intro h1; by_cases hex : ∃ t : Fin L, e = edgeOfAdjacent (hadjW t)
        · obtain ⟨t, rfl⟩ := hex; exact ⟨t, rfl⟩
        · rw [ite_eq_right hex] at h1; exact absurd h1 zero_ne_one
    have hRim_conn : ∀ x : Fin D.m → ZMod 2,
        (∀ e ∈ E_rim, x e.src = x e.dst) → ∀ p ∈ V_rim, ∀ q ∈ V_rim, x p = x q := by
      intro x hx
      have hstep : ∀ t : Fin L, x (w t) = x (w (finRotate L t)) := by
        intro t
        let e := edgeOfAdjacent (hadjW t)
        have heM : e ∈ E_rim := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
        have hEq := hx e heM
        have h1 : w t = e.src ∨ w t = e.dst := (e.mem_iff _).mp (by simp [e, edgeOfAdjacent])
        have h2 : w (finRotate L t) = e.src ∨ w (finRotate L t) = e.dst :=
          (e.mem_iff _).mp (by simp [e, edgeOfAdjacent])
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, hEq]
        · rw [h1, h2, hEq]
        · rw [h1, h2]
      have hiter : ∀ k : ℕ, x (w ⟨0, by dsimp [L]; omega⟩) =
          x (w ((finRotate L)^[k] ⟨0, by dsimp [L]; omega⟩)) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ← hstep, ih]
      have hrot_k (t : Fin L) : (finRotate L)^[t.val] ⟨0, by dsimp [L]; omega⟩ = t := by
        have hval (k : ℕ) : ((finRotate L)^[k] ⟨0, by dsimp [L]; omega⟩).val = k % L := by
          induction k with
          | zero => simp
          | succ k ih => rw [Function.iterate_succ_apply', finRotate_val, ih, Nat.mod_add_mod]
        exact Fin.ext ((hval t.val).trans (Nat.mod_eq_of_lt t.isLt))
      intro p hp q hq
      rw [hVrim_eq] at hp hq
      obtain ⟨tp, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨tq, _, rfl⟩ := Finset.mem_image.mp hq
      rw [← hrot_k tp, ← hrot_k tq, ← hiter tp.val, ← hiter tq.val]
    have hcap := cap_face_count_ge D S V_rim I E_rim hDisjVI
      ⟨v, by simp [V_rim]⟩ (by rw [hErim_card, hVrim_card]) hSub hI_closed hRim_edges hRim_conn
    rw [hVrim_card] at hcap; dsimp [L] at hcap; omega
  exact ⟨S, hSub, hI_closed, hArc_in, hOut_not, hDir, hCard, hCoeff_eval⟩

/-- Half-tax area bound for a 3-edge chain `O_a — u — v — O_{a+m}`:
on `F_out = Finset.univ \ S`, each of the 3 chain edges has a touching face in `F_out`,
and no face can contain all 3 edges (since `{O_a, u, v, O_{a+m}}` has 4 distinct vertices),
so `∑_{f ∈ F_out} scaledFaceArea D f / U² + (1/2)(q(l1) + q(l2) + q(l3)) ≤ F_out.card * A_0`. -/
private theorem threeEdge_half_tax_on_Fout (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (S : Finset D.Face)
    {a : Fin D.B} {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (hdir1 : (u, D.boundary.owner a) ∈ directedBoundaryOf D S)
    (hdir2 : (v, u) ∈ directedBoundaryOf D S)
    (hdir3 : (D.boundary.owner (ownerStep D m a), v) ∈ directedBoundaryOf D S) :
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D u
    let p2 := scaledCenter D v
    let p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius) +
        edgeFaceTax (length (vsub p3 p2) / upperRadius)) ≤
      ((Finset.univ \ S).card : ℝ) * A0 := by
  intro p0 p1 p2 p3
  have hu := upperRadius_pos
  have hex_out : ∀ {x y : Fin D.m}, x ∈ D.interiorSites ∨ y ∈ D.interiorSites →
      (x, y) ∈ directedBoundaryOf D S →
      ∃ g ∈ Finset.univ \ S, x ∈ g.val ∧ y ∈ g.val := by
    intro x y hint hdir
    obtain ⟨f, hfS, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hdir).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    have h2nd : ∃ g : D.Face, g ≠ f ∧ x ∈ g.val ∧ y ∈ g.val := by
      rcases hint with hxI | hyI
      · exact interior_edge_second_face_of_mem D hxI f hx hy hxy
      · obtain ⟨g, hgf, hyg, hxg⟩ := interior_edge_second_face_of_mem D hyI f hy hx hxy.symm
        exact ⟨g, hgf, hxg, hyg⟩
    obtain ⟨g, hgf, hxg, hyg⟩ := h2nd
    have hgNotS : g ∉ S := by
      intro hgS
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
        (positiveTriangle_valid D.normalizedCover g) x y).mpr
        ⟨hxy, (positiveTriangle_vertices g).symm ▸ hxg, (positiveTriangle_vertices g).symm ▸ hyg⟩
      rcases hor with hfg | hrev
      · exact hgf (directed_edge_unique D.normalizedCover g f (x, y) hfg hfd)
      · exact (Finset.mem_filter.mp hdir).2 (Finset.mem_biUnion.mpr ⟨g, hgS, hrev⟩)
    exact ⟨g, Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hgNotS⟩, hxg, hyg⟩
  obtain ⟨g1, hg1Out, hu_g1, hoa_g1⟩ := hex_out (Or.inl huInt) hdir1
  obtain ⟨g2, hg2Out, hv_g2, hu_g2⟩ := hex_out (Or.inl hvInt) hdir2
  obtain ⟨g3, hg3Out, hob_g3, hv_g3⟩ := hex_out (Or.inr hvInt) hdir3
  have hnot_all_eq : ¬ (g1 = g2 ∧ g2 = g3) := by
    rintro ⟨rfl, rfl⟩
    have h4sub : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)) ⊆ g1.val := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hoa_ne_ob : D.boundary.owner a ≠ D.boundary.owner (ownerStep D m a) := by
      intro h
      have hsh : boundaryShift D a 0 = boundaryShift D a m := by
        rw [boundaryShift_zero, ← ownerStep_eq_boundaryShift]; exact D.owner_injective h
      have := (boundaryShift_eq_iff D a (by omega) hmB).mp hsh; omega
    have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
    have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
    have hne_au : D.boundary.owner a ≠ u := fun h => huNotB (h ▸ D.boundary.owner_boundary a)
    have hne_av : D.boundary.owner a ≠ v := fun h => hvNotB (h ▸ D.boundary.owner_boundary a)
    have hne_ub : u ≠ D.boundary.owner (ownerStep D m a) := fun h => huNotB (h.symm ▸ D.boundary.owner_boundary _)
    have hne_vb : v ≠ D.boundary.owner (ownerStep D m a) := fun h => hvNotB (h.symm ▸ D.boundary.owner_boundary _)
    have hcard4 : ({D.boundary.owner a, u, v, D.boundary.owner (ownerStep D m a)} : Finset (Fin D.m)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_au, hne_av, hoa_ne_ob]),
        Finset.card_insert_of_notMem (by simp [huv, hne_ub]),
        Finset.card_pair hne_vb]
    have hle3 : g1.val.card ≤ 3 := by
      rw [← positiveTriangle_vertices g1]; exact Finset.card_le_three
    have := Finset.card_le_card h4sub; omega
  have hdef_face : ∀ (g : D.Face) {x y : Fin D.m}, x ≠ y → x ∈ g.val → y ∈ g.val →
      edgeFaceTax (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ≤
        A0 - scaledFaceArea D g / upperRadius ^ 2 := by
    intro g x y hxy hx hy
    unfold edgeFaceTax
    have hsq : (length (vsub (scaledCenter D y) (scaledCenter D x)) / upperRadius) ^ 2 =
        sqDist (scaledCenter D x) (scaledCenter D y) / upperRadius ^ 2 := by
      rw [div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
    rw [hsq]
    linarith [scaledFaceArea_div_U_sq_le_capFn D hT.1 g hxy hx hy]
  have hq1 := hdef_face g1 hadj1.1 hoa_g1 hu_g1
  have hq2 := hdef_face g2 hadj2.1 hu_g2 hv_g2
  have hq3 := hdef_face g3 hadj3.1 hv_g3 hob_g3
  set Fout : Finset D.Face := Finset.univ \ S
  set defF : D.Face → ℝ := fun f => A0 - scaledFaceArea D f / upperRadius ^ 2
  have hdef_nn : ∀ f : D.Face, 0 ≤ defF f := fun f =>
    sub_nonneg.mpr (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
  have hsum3 : defF g1 + defF g2 + defF g3 ≤ 2 * ∑ f ∈ Fout, defF f := by
    have hind : ∀ g ∈ Fout, defF g = ∑ f ∈ Fout, if g = f then defF f else 0 := fun g hg => by
      rw [Finset.sum_ite_eq Fout g]; simp [hg]
    rw [hind g1 hg1Out, hind g2 hg2Out, hind g3 hg3Out,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    by_cases h1 : g1 = f <;> by_cases h2 : g2 = f <;> by_cases h3 : g3 = f
    · exact (hnot_all_eq ⟨h1.trans h2.symm, h2.trans h3.symm⟩).elim
    all_goals simp only [h1, h2, h3, ↓reduceIte]; linarith [hdef_nn f]
  have hsum_def : ∑ f ∈ Fout, defF f =
      (Fout.card : ℝ) * A0 - ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 := by
    unfold defF; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Short-side `three_edge_cap` bound: for ANY 3-edge chain `O_a — u — v — O_{a+m}`
on `D` (`D.m = 30`, `1 ≤ m ≤ D.B - 10`) with filling `S`,
the strictly enclosed interior sites `I_S` satisfy `I_S.card ≤ 1` on `B = 15` and `I_S.card ≤ 2` on `B ∈ {16..19}`. -/
private theorem three_edge_cap_short_side_bound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmHi : m ≤ D.B - 10)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a)))
    (S : Finset D.Face)
    (hDir : directedBoundaryOf D S =
      ((Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))) ∪
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)})
    (hCard : m + 1 + 2 * (enclosedInterior D u v S).card ≤ S.card) :
    let I := enclosedInterior D u v S
    (D.B = 15 → I.card ≤ 1) ∧ I.card ≤ 2 := by
  intro I
  have hBmem : D.B ∈ ({15, 16, 17, 18, 19} : Finset ℕ) := by
    rcases hT.2.2.1 with hm29 | hm30'
    · have h29 := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at h29 ⊢
      rcases h29 with h | h | h <;> simp [h]
    · exact hT.2.2.2.2 hm30'
  have hB_bounds : 15 ≤ D.B ∧ D.B ≤ 19 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hBmem
    rcases hBmem with h | h | h | h | h <;> omega
  have hm9 : m ≤ 9 := by omega
  have hmB : m < D.B := by omega
  obtain ⟨sMax, tauN, tauD, hRow⟩ := threeEdgeRowsU30_exists hBmem hm1 hmHi
  obtain ⟨_, _, _, hs15, hs2, hdV0, hdVM, hzV9, hderGt⟩ := threeEdgeRow_domain_of_mem hRow
  -- Show `I.card ≤ sMax` by contradiction via `three_edge_cap_row_excluded_on_cover`:
  suffices hle : (I.card : ℤ) ≤ sMax by
    exact ⟨fun h15 => by have := hs15 h15; omega, by omega⟩
  by_contra hgt; push Not at hgt
  have hu := upperRadius_pos
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  -- Set up `arcE`, `remE`, `dCap`, `capArea`:
  let arcE : Finset (Fin D.B) := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
  let remE : Finset (Fin D.B) := Finset.univ \ arcE
  have harc_inj : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h => by
    have hsh : boundaryShift D a x.val = boundaryShift D a y.val := by
      rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h
    exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh)
  have harc_card : arcE.card = m := by
    rw [Finset.card_image_of_injective _ harc_inj, Finset.card_univ, Fintype.card_fin]
  have hrem_card : remE.card = D.B - m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ arcE)
    simp only [Finset.card_univ, Fintype.card_fin] at h; dsimp only [remE]; omega
  set dCap : ℝ := chainPolarSpan D m a
  have hdCap_pos : 0 < dCap := Finset.sum_pos
    (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdCap_lt2 : dCap < 2 := threeEdge_chain_dCap_lt_two D hT hm1 hm9 hmB hadj1 hadj2 hadj3
  have hdCap_leM : dCap ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1
    rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2
    rw [alphaMax_Q0_eq] at h1 h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      cases m with
      | zero => omega
      | succ k => push_cast; ring
    have h2m : 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius + 2 * Real.arcsin upperRadius =
        2 * (m : ℝ) * Real.arcsin upperRadius := by rw [← hm_sub]; ring
    linarith
  have hgap_sum : (∑ j ∈ remE, scaledPolarGap D j) + dCap = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE ∪ arcE := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_image (fun _ _ _ _ h => harc_inj h)] at h2pi
    exact h2pi
  -- Scaled 4-point chain `(q0, q1, q2, q3)` divided by `U`:
  set p0 := scaledCenter D (D.boundary.owner a)
  set p1 := scaledCenter D u
  set p2 := scaledCenter D v
  set p3 := scaledCenter D (D.boundary.owner (ownerStep D m a))
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  let q3 : Point := (p3.1 / upperRadius, p3.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := by
    intro a' b'
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]
    exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]
    exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  have hl3 : length (vsub q3 q2) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]
    exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj3).le
  obtain ⟨hx_le6, htax_chain⟩ := three_edge_chain_area_tax_bound q0 q1 q2 q3 hl1 hl2 hl3
  -- Define `capArea` and verify BOTH `hgeom` and `threeEdgePsi m dCap + 7/20 ≤ capArea`:
  set capArea : ℝ :=
    (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) +
    (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
      edgeFaceTax (length (vsub p2 p1) / upperRadius) +
      edgeFaceTax (length (vsub p3 p2) / upperRadius))
  -- 1. `hgeom`: from `outsideFaces_scaled_area_eq` + `threeEdge_half_tax_on_Fout` + face count.
  have hFout_eq : (∑ f ∈ Finset.univ \ S, scaledFaceArea D f / upperRadius ^ 2) =
      (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 +
      (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
    rw [outsideFaces_scaled_area_eq D S, hDir]
    -- Disjointness of `arc` directed edges and the 3 interior chain edges:
    let arcDir : Finset (Fin D.m × Fin D.m) :=
      (Finset.univ : Finset (Fin m)).image (fun t =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a))))
    let chDir : Finset (Fin D.m × Fin D.m) :=
      {(D.boundary.owner (ownerStep D m a), v), (v, u), (u, D.boundary.owner a)}
    have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
    have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
    have hdisjAC : Disjoint arcDir chDir := by
      rw [Finset.disjoint_left]; intro e heA heC
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp heA
      simp only [chDir, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at heC
      rcases heC with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvNotB (h ▸ D.boundary.owner_boundary _)
      · exact hvNotB (h ▸ D.boundary.owner_boundary _)
      · exact huNotB (h ▸ D.boundary.owner_boundary _)
    have harcD_inj : Function.Injective (fun t : Fin m =>
        (D.boundary.owner (ownerStep D t.val a),
         D.boundary.owner (D.boundary.next (ownerStep D t.val a)))) := fun x y h =>
      harc_inj (D.owner_injective (congrArg Prod.fst h))
    have hsum_arc : (∑ e ∈ arcDir, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        ∑ j ∈ arcE, scaledSectorArea D j / upperRadius ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ h => harcD_inj h),
        Finset.sum_image (fun _ _ _ _ h => harc_inj h)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledSectorArea_eq_half_cross]; ring
    have hch12 : (D.boundary.owner (ownerStep D m a), v) ≠ (v, u) := fun h => by
      have hf : D.boundary.owner (ownerStep D m a) = v := congrArg Prod.fst h
      exact hvNotB (hf ▸ D.boundary.owner_boundary _)
    have hch13 : (D.boundary.owner (ownerStep D m a), v) ≠ (u, D.boundary.owner a) := fun h => by
      have hf : D.boundary.owner (ownerStep D m a) = u := congrArg Prod.fst h
      exact huNotB (hf ▸ D.boundary.owner_boundary _)
    have hch23 : (v, u) ≠ (u, D.boundary.owner a) := fun h => huv (congrArg Prod.fst h).symm
    have hsum_ch : (∑ e ∈ chDir, cross (scaledCenter D e.1) (scaledCenter D e.2) / (2 * upperRadius ^ 2)) =
        -(cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by
      dsimp only [chDir]
      rw [Finset.sum_insert (by simp [hch12, hch13]), Finset.sum_insert (by simp [hch23]),
        Finset.sum_singleton]
      dsimp only [p0, p1, p2, p3, cross]; ring
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE ∪ arcE := by
      ext x; simp only [remE, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
    rw [Finset.sum_union hdisjAC, hsum_arc, hsum_ch, Finset.sum_div]
    conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left]
    ring
  have hhtax := threeEdge_half_tax_on_Fout D hT S hm1 hmB huInt hvInt huv hadj1 hadj2 hadj3
    (by rw [hDir]; simp) (by rw [hDir]; simp) (by rw [hDir]; simp)
  have hFout_card : ((Finset.univ \ S).card : ℝ) ≤
      ((60 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) := by
    have hf_eul := face_count_euler D
    have hS_le : S.card ≤ D.faces.card := by
      have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
    have hcard_sd : (Finset.univ \ S).card + S.card = D.faces.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rwa [Finset.card_univ, Fintype.card_coe] at h
    have hmLe : D.m ≤ 30 := by rcases hT.2.2.1 with h | h <;> omega
    have hZ : ((Finset.univ \ S).card : ℤ) ≤ 60 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1) := by
      dsimp only [I] at hgt; omega
    exact_mod_cast hZ
  have hgeom : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
      ((60 - (D.B : ℤ) - (m : ℤ) - 3 - 2 * (sMax + 1)) : ℝ) * A0 := by
    have h1 : (∑ j ∈ remE, scaledSectorArea D j) / upperRadius ^ 2 + capArea ≤
        ((Finset.univ \ S).card : ℝ) * A0 := by
      dsimp only [capArea]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hFout_card A0_pos.le)
  -- 2. `threeEdgePsi m dCap + 7/20 ≤ capArea`:
  set r1 := scaledNormRadius D (D.boundary.owner a)
  set r2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hr1 := lemma_B1_radial_band D hT.1 a
  have hr2 := lemma_B1_radial_band D hT.1 (ownerStep D m a)
  have hM0_pos : 0 < M0 := by unfold M0 Q0 upperRadius upperRadiusQ; norm_num
  have hP_le : threeEdgeP m dCap ≤ r1 * r2 := by
    unfold threeEdgeP
    split_ifs with ht
    · rw [_root_.sq]; exact mul_le_mul hr1.1.le hr2.1.le hM0_pos.le (by linarith)
    · push Not at ht
      have hβ1 := scaledFootprintHalfAngle_mem D hT.1 a
      have hβ2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)
      rw [alphaMax_Q0_eq] at hβ1 hβ2
      have hub := chainPolarSpan_upper D hT.1 a m hm1
      rw [alphaMax_Q0_eq] at hub
      set δ := dCap - 2 * ((m - 1 : ℕ) : ℝ) * Real.arcsin upperRadius
      have hδ_pos : 0 < δ := by unfold threeEdgeT at ht; dsimp [δ]; linarith
      have hδ_le : δ ≤ scaledFootprintHalfAngle D (D.boundary.owner a) +
          scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D m a)) := by
        dsimp [δ]; linarith
      have hprod := open_chain_radial_product_ge hu hu27 hβ1.1 hβ1.2 hβ2.1 hβ2.2 hδ_pos.le hδ_le
      rw [← scaledNormRadius_eq_radialRho D hT.1 a,
        ← scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)] at hprod
      have hhalf : δ / 2 = threeEdgeT m dCap := by unfold threeEdgeT; dsimp [δ]; ring
      rwa [hhalf] at hprod
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hang_eq : angle p0 p3 = dCap := by
    have h := hid.2.2.2.2; rw [min_eq_left (by linarith [Real.pi_gt_three])] at h; exact h
  have hcr03 : cross q0 q3 / 2 = (r1 * r2) * Real.sin dCap / 2 := by
    rw [hcr_div, hid.2.2.2.1]; dsimp only [r1, r2, scaledNormRadius]; field_simp [hu.ne']; ring
  have hx_sq : length (vsub q3 q0) ^ 2 = (r1 - r2) ^ 2 + 2 * (r1 * r2) * (1 - Real.cos dCap) := by
    rw [hlen_div, div_pow, length_sq]
    have h := sqDist_div_U_sq_eq_chordSq p0 p3
    rw [hang_eq, chordSq_eq_cos] at h
    have heq : sqNorm (vsub p3 p0) = sqDist p0 p3 := by rw [sqDist_eq]; dsimp [sqNorm, vsub, dot]; ring
    rw [heq, h]; dsimp only [r1, r2, p0, p3, scaledNormRadius]; ring
  set zAct : ℝ := (r1 * r2) * (1 - Real.cos dCap) / 2
  have hzAct_le9 : zAct ≤ 9 := by
    have hx_le36 : length (vsub q3 q0) ^ 2 ≤ 36 := by
      have := sq_le_sq' (by linarith [length_nonneg (vsub q3 q0)]) hx_le6; norm_num at this; exact this
    dsimp [zAct]; linarith [hx_le36, hx_sq, sq_nonneg (r1 - r2)]
  have hzCap_le9 : threeEdgeZ m dCap ≤ 9 := by
    unfold threeEdgeZ
    have h1mc_nn : 0 ≤ 1 - Real.cos dCap := by linarith [Real.cos_le_one dCap]
    have := mul_le_mul_of_nonneg_right hP_le h1mc_nn
    dsimp [zAct] at hzAct_le9; linarith
  have h2sr_le_x : 2 * Real.sqrt zAct ≤ length (vsub q3 q0) := by
    have hz_nn : 0 ≤ zAct := by
      dsimp [zAct]
      have hr1_pos : 0 < r1 := hM0_pos.trans hr1.1
      have hr2_pos : 0 < r2 := hM0_pos.trans hr2.1
      exact div_nonneg (mul_nonneg (mul_nonneg hr1_pos.le hr2_pos.le)
        (by linarith [Real.cos_le_one dCap])) (by norm_num)
    have hsq : (2 * Real.sqrt zAct) ^ 2 ≤ length (vsub q3 q0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn, hx_sq]; dsimp [zAct]; linarith [sq_nonneg (r1 - r2)]
    by_contra hlt; push Not at hlt
    have hlt2 : length (vsub q3 q0) ^ 2 < (2 * Real.sqrt zAct) ^ 2 :=
      sq_lt_sq' (by linarith [length_nonneg (vsub q3 q0), Real.sqrt_nonneg zAct]) hlt
    linarith
  have hFbar_x : threeEdgeFbar3 (length (vsub q3 q0)) ≤ threeEdgeFbar3 (2 * Real.sqrt zAct) :=
    threeEdgeFbar3_anti ⟨by positivity, h2sr_le_x.trans hx_le6⟩
      ⟨length_nonneg _, hx_le6⟩ h2sr_le_x
  have hPsi_eq : threeEdgePsi m dCap =
      threeEdgeP m dCap * Real.sin dCap / 2 -
        threeEdgeFbar3 (2 * Real.sqrt (threeEdgeP m dCap * (1 - Real.cos dCap) / 2)) := by
    unfold threeEdgePsi threeEdgeFbar3 threeEdgeZ; dsimp only
    have hz_nn : 0 ≤ threeEdgeP m dCap * (1 - Real.cos dCap) / 2 := by
      have hP_pos : 0 < threeEdgeP m dCap :=
        lt_of_lt_of_le (sq_pos_of_pos hM0_pos) (threeEdgeP_ge_M0_sq m hdCap_leM)
      exact div_nonneg (mul_nonneg hP_pos.le (by linarith [Real.cos_le_one dCap])) (by norm_num)
    have hiff : threeEdgeP m dCap * (1 - Real.cos dCap) / 2 ≤ 4 ↔
        2 * Real.sqrt (threeEdgeP m dCap * (1 - Real.cos dCap) / 2) ≤ 4 := by
      constructor
      · intro h
        have hsr : Real.sqrt (threeEdgeP m dCap * (1 - Real.cos dCap) / 2) ≤ 2 :=
          calc Real.sqrt (threeEdgeP m dCap * (1 - Real.cos dCap) / 2)
            _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h
            _ = 2 := by norm_num
        linarith
      · intro h; have h1 : Real.sqrt (threeEdgeP m dCap * (1 - Real.cos dCap) / 2) ≤ 2 := by linarith
        have h2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (threeEdgeP m dCap * (1 - Real.cos dCap) / 2)]) h1
        rw [Real.sq_sqrt hz_nn] at h2; linarith
    by_cases hz4 : threeEdgeP m dCap * (1 - Real.cos dCap) / 2 ≤ 4
    · rw [ite_eq_left hz4, ite_eq_left (hiff.mp hz4)]
    · rw [ite_eq_right hz4, ite_eq_right (mt hiff.mpr hz4)]
  have hPsi_le_cap : threeEdgePsi m dCap + 7 / 20 ≤ capArea := by
    have hP_nn : 0 ≤ threeEdgeP m dCap :=
      (lt_of_lt_of_le (sq_pos_of_pos hM0_pos) (threeEdgeP_ge_M0_sq m hdCap_leM)).le
    have hmono := threeEdgePsi_mono_P hdCap_pos hdCap_lt2 hP_nn hP_le hzAct_le9
    rw [hlen_div, hlen_div, hlen_div, hcr_div p0 p3, hcr_div p0 p1, hcr_div p1 p2, hcr_div p2 p3] at htax_chain
    have hcr03' : cross p0 p3 / upperRadius ^ 2 = (r1 * r2) * Real.sin dCap := by
      have := hcr_div p0 p3; linarith [hcr03]
    rw [hcr03'] at htax_chain
    have hsum_cr : (cross p0 p1 / upperRadius ^ 2 + cross p1 p2 / upperRadius ^ 2 +
        cross p2 p3 / upperRadius ^ 2) / 2 =
        (cross p0 p1 + cross p1 p2 + cross p2 p3) / (2 * upperRadius ^ 2) := by ring
    rw [hPsi_eq]; dsimp only [capArea, zAct] at hmono hFbar_x ⊢
    linarith
  -- 3. Combine with `threeEdgePsi_ge_tangent` and call `three_edge_cap_row_excluded_on_cover`.
  set dV : ℝ := (tauN : ℝ) / (tauD : ℝ)
  have htan := threeEdgePsi_ge_tangent hm1 hm9 hdV0 hdVM hzV9 hderGt hdCap_pos.le hdCap_leM hzCap_le9
  exact three_edge_cap_row_excluded_on_cover D hT hRow hrem_card hdCap_pos.le hgap_sum hgeom (by
    dsimp only
    change threeEdgePsi m dV - threeEdgePsiDeriv m dV * dV +
      min _ (threeEdgePsiDeriv m dV) * dCap + 7 / 20 ≤ capArea
    have hm_le := mul_le_mul_of_nonneg_right (min_le_right
      ((1 / 2) * radialRho upperRadius ((2 * Real.pi - dV) / ((D.B - m : ℕ) : ℝ) / 2) ^ 2 *
        (Real.cos ((2 * Real.pi - dV) / ((D.B - m : ℕ) : ℝ)) +
          Real.sin ((2 * Real.pi - dV) / ((D.B - m : ℕ) : ℝ)) *
          radialLogDeriv upperRadius ((2 * Real.pi - dV) / ((D.B - m : ℕ) : ℝ) / 2)))
      (threeEdgePsiDeriv m dV)) hdCap_pos.le
    linarith)

/-- **Unconditional `three_edge_cap` Exclusion Theorem Directly on `D`**:
for ANY `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`, `D.m = 30`),
ANY boundary indices `a`, `1 ≤ m < D.B`, and ANY 3-edge Voronoi chain `O_a — u — v — O_{a+m}`
with distinct interior vertices `u, v ∈ D.interiorSites`:
there exists a `ZMod 2` face filling `S` such that the strictly enclosed interior sets
`I_1 = {z ∈ interiorSites \ {u, v} | ∃ f ∈ S, z ∈ f.val}` and
`I_2 = {z ∈ interiorSites \ {u, v} | ∃ f ∈ Univ \ S, z ∈ f.val}` are BOTH closed under
incident faces, AND:
- on `D.B = 15`: `I_1.card ≤ 1 ∨ I_2.card ≤ 1`;
- on ALL `D.B ∈ {15..19}`: `I_1.card ≤ 2 ∨ I_2.card ≤ 2`. -/
theorem three_edge_cap_excluded_of_residual (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    ∃ S : Finset D.Face,
      let I1 : Finset (Fin D.m) := enclosedInterior D u v S
      let I2 : Finset (Fin D.m) := enclosedInterior D u v (Finset.univ \ S)
      (∀ z ∈ I1, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
      (∀ z ∈ I2, ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
      (D.B = 15 → I1.card ≤ 1 ∨ I2.card ≤ 1) ∧
      (I1.card ≤ 2 ∨ I2.card ≤ 2) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) := by
  obtain ⟨S, _, hI1_cl, _, _, hDir1, hCard1, hCoeff1⟩ :=
    three_edge_cap_cycle_filling D a hm1 hmB huInt hvInt huv hadj1 hadj2 hadj3
  -- Build the complementary filling `S2` for `(a' = ownerStep D m a, m' = D.B - m, u' = v, v' = u)`:
  let a' := ownerStep D m a
  let m' := D.B - m
  have hm'1 : 1 ≤ m' := by omega
  have hm'B : m' < D.B := by omega
  have hstep_back : ownerStep D m' a' = a := by
    dsimp only [a', m']; rw [ownerStep_add, ownerStep_eq_boundaryShift]
    have hsum : m + (D.B - m) = D.B := by omega
    rw [hsum]; apply Fin.ext
    rw [← ownerStep_eq_boundaryShift, ownerStep_val]; simp [Nat.mod_eq_of_lt a.isLt]
  have hadj1' : VoronoiAdjacent D.center (D.boundary.owner a') v := hadj3.symm
  have hadj2' : VoronoiAdjacent D.center v u := hadj2.symm
  have hadj3' : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D m' a')) := by
    rw [hstep_back]; exact hadj1.symm
  obtain ⟨S2, _, hI2_cl, _, _, hDir2, hCard2, hCoeff2⟩ :=
    three_edge_cap_cycle_filling D a' hm'1 hm'B hvInt huInt huv.symm hadj1' hadj2' hadj3'
  -- Prove `S2 = Finset.univ \ S` via `faceBoundary_linearIndependent`.
  have hS2_eq : S2 = Finset.univ \ S := by
    have hdiff0 : (∑ f : D.Face, (faceIndicator D S f + faceIndicator D S2 f +
        faceIndicator D Finset.univ f) • faceBoundary f) = 0 := by
      funext e
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      change edgeCoefficient (faceIndicator D S) e + edgeCoefficient (faceIndicator D S2) e +
        edgeCoefficient (faceIndicator D Finset.univ) e = 0
      rw [hCoeff1 e, hCoeff2 e]
      have hfull_eq : edgeCoefficient (faceIndicator D Finset.univ) e =
          if ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k) then 1 else 0 := by
        have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ e e.src_ne_dst e.val_eq).1
        have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
          full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
        rw [hfull] at h1
        by_cases hex : ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k)
        · rw [ite_eq_left hex]; obtain ⟨k, rfl⟩ := hex
          apply h1.mpr
          have hmem : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ outerEdges D.boundary :=
            Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
          have hsrc : (edgeOfAdjacent (boundary_next_adjacent D k)).src ∈
              ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) :=
            ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inl rfl)
          have hdst : (edgeOfAdjacent (boundary_next_adjacent D k)).dst ∈
              ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) :=
            ((edgeOfAdjacent (boundary_next_adjacent D k)).mem_iff _).mpr (Or.inr rfl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc hdst
          rcases hsrc with hs | hs <;> rcases hdst with hd | hd
          · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
          · left; rw [hs, hd]; exact hmem
          · right; rw [hs, hd]; exact hmem
          · exact ((edgeOfAdjacent (boundary_next_adjacent D k)).src_ne_dst (hs.trans hd.symm)).elim
        · rw [ite_eq_right hex]; apply te_zmod2_eq_zero_of_ne_one; intro hc
          rcases h1.mp hc with hm | hm <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
          · apply hex; refine ⟨k, Subtype.ext ?_⟩
            have hfst : e.src = D.boundary.owner k := (congrArg Prod.fst hk).symm
            have hsnd : e.dst = D.boundary.owner (D.boundary.next k) := (congrArg Prod.snd hk).symm
            rw [e.val_eq, hfst, hsnd]; rfl
          · apply hex; refine ⟨k, Subtype.ext ?_⟩
            have hfst : e.dst = D.boundary.owner k := (congrArg Prod.fst hk).symm
            have hsnd : e.src = D.boundary.owner (D.boundary.next k) := (congrArg Prod.snd hk).symm
            rw [e.val_eq, hfst, hsnd, Finset.pair_comm]; rfl
      rw [hfull_eq]
      have he1_eq : edgeOfAdjacent hadj1 = edgeOfAdjacent hadj3' := by
        apply Subtype.ext; change ({D.boundary.owner a, u} : Finset (Fin D.m)) =
          {u, D.boundary.owner (ownerStep D m' a')}; rw [hstep_back, Finset.pair_comm]
      have he2_eq : edgeOfAdjacent hadj2 = edgeOfAdjacent hadj2' := by
        apply Subtype.ext; exact Finset.pair_comm _ _
      have he3_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hadj1' := by
        apply Subtype.ext; exact Finset.pair_comm _ _
      have hch_not_bnd : ∀ k : Fin D.B,
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj1 ∧
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj2 ∧
          edgeOfAdjacent (boundary_next_adjacent D k) ≠ edgeOfAdjacent hadj3 := by
        intro k
        have huNotB : u ∉ BoundarySites D := (mem_interiorSites_iff D u).mp huInt
        have hvNotB : v ∉ BoundarySites D := (mem_interiorSites_iff D v).mp hvInt
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hm' : u ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {D.boundary.owner a, u} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
          rcases hm' with h | h <;> exact huNotB (h ▸ D.boundary.owner_boundary _)
        · have hm' : u ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {u, v} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
          rcases hm' with h | h <;> exact huNotB (h ▸ D.boundary.owner_boundary _)
        · have hm' : v ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset (Fin D.m)) := by
            rw [show ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) =
              {v, D.boundary.owner (ownerStep D m a)} from congrArg Subtype.val h]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
          rcases hm' with h | h <;> exact hvNotB (h ▸ D.boundary.owner_boundary _)
      have hkb_split : ∀ k : Fin D.B,
          (∃ t : Fin m, k = ownerStep D t.val a) ↔ ¬ (∃ t : Fin m', k = ownerStep D t.val a') := by
        intro k
        let d := (k.val + D.B - a.val) % D.B
        have hd_lt : d < D.B := Nat.mod_lt _ D.boundary.count_pos
        have hk_eq : k = ownerStep D d a := by
          apply Fin.ext; rw [ownerStep_val]; dsimp [d]
          have ha := a.isLt; have hk := k.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a.val + (k.val + D.B - a.val) = k.val + D.B by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        constructor
        · rintro ⟨t1, ht1⟩ ⟨t2, ht2⟩
          have h1 : boundaryShift D a t1.val = boundaryShift D a (m + t2.val) := by
            rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift, ← ownerStep_add]
            exact ht1.symm.trans ht2
          have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp h1; omega
        · intro hno
          by_cases hlt : d < m
          · exact ⟨⟨d, hlt⟩, hk_eq⟩
          · exfalso; apply hno; refine ⟨⟨d - m, by omega⟩, ?_⟩
            dsimp only [a']; rw [ownerStep_add, show m + (d - m) = d by omega]; exact hk_eq
      have hpair_bnd : ∀ k1 k2 : Fin D.B,
          edgeOfAdjacent (boundary_next_adjacent D k1) = edgeOfAdjacent (boundary_next_adjacent D k2) →
          k1 = k2 := by
        intro k1 k2 h
        have hval := congrArg Subtype.val h
        change ({D.boundary.owner k1, D.boundary.owner (D.boundary.next k1)} : Finset (Fin D.m)) =
          {D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} at hval
        have h7 := seven_le_boundary D
        have hm' : D.boundary.owner k1 ∈ ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) := by
          rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        rcases hm' with h1 | h1
        · exact D.owner_injective h1
        · exfalso
          have hk1 : k1 = D.boundary.next k2 := D.owner_injective h1
          have hm2 : D.boundary.owner (D.boundary.next k1) ∈
              ({D.boundary.owner k2, D.boundary.owner (D.boundary.next k2)} : Finset _) := by
            rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
          rcases hm2 with h2 | h2
          · have h2' : D.boundary.next (D.boundary.next k2) = k2 := hk1 ▸ D.owner_injective h2
            have hsh : boundaryShift D k2 2 = boundaryShift D k2 0 := by
              rw [← ownerStep_eq_boundaryShift, boundaryShift_zero]; exact h2'
            have := (boundaryShift_eq_iff D k2 (by omega) (by omega)).mp hsh; omega
          · have h2'' := D.boundary.next_injective (hk1 ▸ D.owner_injective h2)
            exact (boundary_next_adjacent D k2).1 (congrArg D.boundary.owner h2''.symm)
      by_cases hch : e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3
      · have hnb : ¬ ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k) := by
          rintro ⟨k, rfl⟩; rcases hch with h | h | h
          · exact (hch_not_bnd k).1 h
          · exact (hch_not_bnd k).2.1 h
          · exact (hch_not_bnd k).2.2 h
        have hch2 : e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨ e = edgeOfAdjacent hadj3' := by
          rcases hch with h | h | h
          · exact Or.inr (Or.inr (h.trans he1_eq))
          · exact Or.inr (Or.inl (h.trans he2_eq))
          · exact Or.inl (h.trans he3_eq)
        rw [ite_eq_left (by tauto), ite_eq_left (by tauto), ite_eq_right hnb]; decide
      · by_cases hbnd : ∃ k : Fin D.B, e = edgeOfAdjacent (boundary_next_adjacent D k)
        · obtain ⟨k, rfl⟩ := hbnd
          have hch2 : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1' ∨
              edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2' ∨
              edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3') := by
            rw [← he1_eq, ← he2_eq, ← he3_eq]
            rintro (h | h | h)
            · exact hch (Or.inr (Or.inr h))
            · exact hch (Or.inr (Or.inl h))
            · exact hch (Or.inl h)
          have h3 : ∃ k' : Fin D.B, edgeOfAdjacent (boundary_next_adjacent D k) =
              edgeOfAdjacent (boundary_next_adjacent D k') := ⟨k, rfl⟩
          by_cases hin1 : ∃ t : Fin m, k = ownerStep D t.val a
          · have h1 : ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := by
              obtain ⟨t, rfl⟩ := hin1; exact ⟨t, rfl⟩
            have h2 : ¬ ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) := by
              rintro ⟨t, ht⟩; exact (hkb_split k).mp hin1 ⟨t, hpair_bnd _ _ ht⟩
            have h1_full : edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3 ∨
                ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                  edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) :=
              Or.inr (Or.inr (Or.inr h1))
            have h2_full : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1' ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2' ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3' ∨
                ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                  edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a'))) := by
              rintro (h | h | h | h)
              · exact hch2 (Or.inl h)
              · exact hch2 (Or.inr (Or.inl h))
              · exact hch2 (Or.inr (Or.inr h))
              · exact h2 h
            rw [ite_eq_left h1_full, ite_eq_right h2_full, ite_eq_left h3]; decide
          · have hin2 : ∃ t : Fin m', k = ownerStep D t.val a' :=
              not_not.mp ((hkb_split k).not.mp hin1)
            have h1 : ¬ ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) := by
              rintro ⟨t, ht⟩; exact hin1 ⟨t, hpair_bnd _ _ ht⟩
            have h2 : ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) := by
              obtain ⟨t, rfl⟩ := hin2; exact ⟨t, rfl⟩
            have h1_full : ¬ (edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1 ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2 ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3 ∨
                ∃ t : Fin m, edgeOfAdjacent (boundary_next_adjacent D k) =
                  edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
              rintro (h | h | h | h)
              · exact hch (Or.inl h)
              · exact hch (Or.inr (Or.inl h))
              · exact hch (Or.inr (Or.inr h))
              · exact h1 h
            have h2_full : edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj1' ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj2' ∨
                edgeOfAdjacent (boundary_next_adjacent D k) = edgeOfAdjacent hadj3' ∨
                ∃ t : Fin m', edgeOfAdjacent (boundary_next_adjacent D k) =
                  edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) :=
              Or.inr (Or.inr (Or.inr h2))
            rw [ite_eq_right h1_full, ite_eq_left h2_full, ite_eq_left h3]; decide
        · have hch2 : ¬ (e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨ e = edgeOfAdjacent hadj3') := by
            rw [← he1_eq, ← he2_eq, ← he3_eq]
            rintro (h | h | h)
            · exact hch (Or.inr (Or.inr h))
            · exact hch (Or.inr (Or.inl h))
            · exact hch (Or.inl h)
          have h1 : ¬ ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a)) :=
            fun ⟨t, ht⟩ => hbnd ⟨_, ht⟩
          have h2 : ¬ ∃ t : Fin m', e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a')) :=
            fun ⟨t, ht⟩ => hbnd ⟨_, ht⟩
          have h1_full : ¬ (e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨
              e = edgeOfAdjacent hadj3 ∨
              ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))) := by
            rintro (h | h | h | h)
            · exact hch (Or.inl h)
            · exact hch (Or.inr (Or.inl h))
            · exact hch (Or.inr (Or.inr h))
            · exact h1 h
          have h2_full : ¬ (e = edgeOfAdjacent hadj1' ∨ e = edgeOfAdjacent hadj2' ∨
              e = edgeOfAdjacent hadj3' ∨
              ∃ t : Fin m', e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a'))) := by
            rintro (h | h | h | h)
            · exact hch2 (Or.inl h)
            · exact hch2 (Or.inr (Or.inl h))
            · exact hch2 (Or.inr (Or.inr h))
            · exact h2 h
          rw [ite_eq_right h1_full, ite_eq_right h2_full, ite_eq_right hbnd]; decide
    have hlin := Fintype.linearIndependent_iff.mp
      (faceBoundary_linearIndependent D.normalizedCover) _ hdiff0
    ext f
    have hf0 := hlin f
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases hfS : f ∈ S <;> by_cases hfS2 : f ∈ S2 <;> simp [faceIndicator, hfS, hfS2] at hf0 ⊢
  -- Rewrite `S2` to `Finset.univ \ S` and `enclosedInterior D v u` to `enclosedInterior D u v`:
  rw [hS2_eq, enclosedInterior_swap] at hI2_cl
  have hno_mid : ¬ (D.B - 10 < m ∧ D.B - 10 < m') := by
    rintro ⟨h1, h2⟩
    have hd1 := threeEdge_chain_dCap_lt_two D hT hm1 (by omega) hmB hadj1 hadj2 hadj3
    have hd2 := threeEdge_chain_dCap_lt_two D hT hm'1 (by omega) hm'B hadj1' hadj2' hadj3'
    have hsum : chainPolarSpan D m a + chainPolarSpan D m' a' = 2 * Real.pi := by
      have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
      let A1 := (Finset.univ : Finset (Fin m)).image (fun t => ownerStep D t.val a)
      let A2 := (Finset.univ : Finset (Fin m')).image (fun t => ownerStep D t.val a')
      have hinj1 : Function.Injective (fun t : Fin m => ownerStep D t.val a) := fun x y h =>
        Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp
          (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h))
      have hinj2 : Function.Injective (fun t : Fin m' => ownerStep D t.val a') := fun x y h =>
        Fin.ext ((boundaryShift_eq_iff D a' (by omega) (by omega)).mp
          (by rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift]; exact h))
      have hdisj : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hk1
        obtain ⟨t2, _, ht2⟩ := Finset.mem_image.mp hk2
        have hsh : boundaryShift D a t1.val = boundaryShift D a (m + t2.val) := by
          rw [← ownerStep_eq_boundaryShift, ← ownerStep_eq_boundaryShift, ← ownerStep_add]; exact ht2.symm
        have := (boundaryShift_eq_iff D a (by omega) (by omega)).mp hsh; omega
      have hunion : A1 ∪ A2 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
          Finset.card_image_of_injective _ hinj2, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
        Finset.sum_image (fun _ _ _ _ h => hinj2 h)] at h2pi
      exact h2pi
    linarith [Real.pi_gt_three]
  refine ⟨S, hI1_cl, hI2_cl, ?_, ?_, hCoeff1⟩
  · intro hB15
    by_cases hm_lo : m ≤ D.B - 10
    · left; exact (three_edge_cap_short_side_bound D hT a hm1 hm_lo huInt hvInt huv
        hadj1 hadj2 hadj3 S hDir1 hCard1).1 hB15
    · by_cases hm_hi : m' ≤ D.B - 10
      · right
        have h := (three_edge_cap_short_side_bound D hT a' hm'1 hm_hi hvInt huInt huv.symm
          hadj1' hadj2' hadj3' S2 hDir2 hCard2).1 hB15
        rwa [hS2_eq, enclosedInterior_swap] at h
      · exact (hno_mid ⟨by omega, by omega⟩).elim
  · by_cases hm_lo : m ≤ D.B - 10
    · left; exact (three_edge_cap_short_side_bound D hT a hm1 hm_lo huInt hvInt huv
        hadj1 hadj2 hadj3 S hDir1 hCard1).2
    · by_cases hm_hi : m' ≤ D.B - 10
      · right
        have h := (three_edge_cap_short_side_bound D hT a' hm'1 hm_hi hvInt huInt huv.symm
          hadj1' hadj2' hadj3' S2 hDir2 hCard2).2
        rwa [hS2_eq, enclosedInterior_swap] at h
      · exact (hno_mid ⟨by omega, by omega⟩).elim

theorem three_edge_cap_excluded_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (_hm30 : D.m = 30)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hmB : m < D.B)
    {u v : Fin D.m} (huInt : u ∈ D.interiorSites) (hvInt : v ∈ D.interiorSites) (huv : u ≠ v)
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) u)
    (hadj2 : VoronoiAdjacent D.center u v)
    (hadj3 : VoronoiAdjacent D.center v (D.boundary.owner (ownerStep D m a))) :
    ∃ S : Finset D.Face,
      let I1 : Finset (Fin D.m) := enclosedInterior D u v S
      let I2 : Finset (Fin D.m) := enclosedInterior D u v (Finset.univ \ S)
      (∀ z ∈ I1, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
      (∀ z ∈ I2, ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
      (D.B = 15 → I1.card ≤ 1 ∨ I2.card ≤ 1) ∧
      (I1.card ≤ 2 ∨ I2.card ≤ 2) ∧
      (∀ e : Edge D.center,
        edgeCoefficient (faceIndicator D S) e =
          if e = edgeOfAdjacent hadj1 ∨ e = edgeOfAdjacent hadj2 ∨ e = edgeOfAdjacent hadj3 ∨
            ∃ t : Fin m, e = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val a))
          then 1 else 0) :=
  three_edge_cap_excluded_of_residual D hT a hm1 hmB huInt hvInt huv hadj1 hadj2 hadj3

/-- **Universal `ZMod 2` Core-Boundary Telescoping into 3-Edge Caps**:
for ANY face subset `Q` with reference face `f0 ∈ Q` (containing a deep site) whose
directed boundary `∂Q` consists exclusively of shell-shell edges `(x, y)` (`x, y ∈ ShellSites D`),
EVERY face `g ∉ Q` lies inside EITHER a single triangle `{O_k, x, y}` (`(x, y) ∈ ∂Q`)
OR the side NOT containing `f0` of a 3-edge cap `O_{a} — x — y — O_{a+m}` (`(x, y) ∈ ∂Q`). -/
private theorem deep_core_telescoping (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (Q : Finset D.Face) (f0 : D.Face) (hf0Q : f0 ∈ Q)
    (hf0_deep : ∃ z0 ∈ DeepSites D, z0 ∈ f0.val)
    (hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D) :
    ∀ g : D.Face, g ∉ Q →
      ∃ e ∈ directedBoundaryOf D Q,
        ∃ (k1 k2 : Fin D.B),
          VoronoiAdjacent D.center e.1 (D.boundary.owner k1) ∧
          VoronoiAdjacent D.center e.2 (D.boundary.owner k2) ∧
          ((k1 = k2 ∧ g.val = {D.boundary.owner k1, e.1, e.2}) ∨
           ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmB : m < D.B) (S : Finset D.Face),
             ownerStep D m k1 = k2 ∧
             (∀ z ∈ enclosedInterior D e.1 e.2 S, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
             (∀ z ∈ enclosedInterior D e.1 e.2 (Finset.univ \ S), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
             (D.B = 15 → (enclosedInterior D e.1 e.2 S).card ≤ 1 ∨
               (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 1) ∧
             ((enclosedInterior D e.1 e.2 S).card ≤ 2 ∨
               (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 2) ∧
             ((f0 ∉ S ∧ g ∈ S) ∨ (f0 ∈ S ∧ g ∈ Finset.univ \ S))) := by
  -- Choose one boundary neighbor `bIdx s: Fin D.B` for each `s ∈ ShellSites D`:
  have hexB : ∀ s : Fin D.m, s ∈ ShellSites D →
      ∃ k : Fin D.B, VoronoiAdjacent D.center s (D.boundary.owner k) := by
    intro s hs
    obtain ⟨_, o, hoB, hadj⟩ := (mem_ShellSites_iff D s).mp hs
    obtain ⟨k, rfl⟩ := (mem_BoundarySites_iff D o).mp hoB
    exact ⟨k, hadj⟩
  let bIdx (s : Fin D.m) : Fin D.B :=
    if hs : s ∈ ShellSites D then (hexB s hs).choose else ⟨0, D.boundary.count_pos⟩
  have hbAdj : ∀ s : Fin D.m, s ∈ ShellSites D →
      VoronoiAdjacent D.center s (D.boundary.owner (bIdx s)) := fun s hs => by
    dsimp only [bIdx]; rw [dite_eq_left hs]; exact (hexB s hs).choose_spec
  -- Build a cap face set `capOf e: Finset D.Face` for every `e ∈ directedBoundaryOf D Q` with `f0 ∉ capOf e`:
  let dQ := directedBoundaryOf D Q
  have hCap_ex : ∀ (e : Fin D.m × Fin D.m) (he : e ∈ dQ),
      ∃ C : Finset D.Face,
        f0 ∉ C ∧
        (∀ E : Edge D.center,
          (¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k)) →
          edgeCoefficient (faceIndicator D C) E =
            edgeAtom (edgeOfAdjacent (directedBoundaryOf_adjacent D he)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.1 (hQ_shell e he).1)) E +
            edgeAtom (edgeOfAdjacent (hbAdj e.2 (hQ_shell e he).2)) E) ∧
        (∀ g ∈ C,
          (bIdx e.1 = bIdx e.2 ∧ g.val = {D.boundary.owner (bIdx e.1), e.1, e.2}) ∨
          ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmB : m < D.B) (S : Finset D.Face),
            ownerStep D m (bIdx e.1) = bIdx e.2 ∧
            (∀ z ∈ enclosedInterior D e.1 e.2 S, ∀ f : D.Face, z ∈ f.val → f ∈ S) ∧
            (∀ z ∈ enclosedInterior D e.1 e.2 (Finset.univ \ S), ∀ f : D.Face, z ∈ f.val → f ∈ Finset.univ \ S) ∧
            (D.B = 15 → (enclosedInterior D e.1 e.2 S).card ≤ 1 ∨
              (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 1) ∧
            ((enclosedInterior D e.1 e.2 S).card ≤ 2 ∨
              (enclosedInterior D e.1 e.2 (Finset.univ \ S)).card ≤ 2) ∧
            ((f0 ∉ S ∧ g ∈ S) ∨ (f0 ∈ S ∧ g ∈ Finset.univ \ S))) := by
    intro e he
    have hsh1 := (hQ_shell e he).1
    have hsh2 := (hQ_shell e he).2
    have hadjE := directedBoundaryOf_adjacent D he
    have hb1 := hbAdj e.1 hsh1
    have hb2 := hbAdj e.2 hsh2
    have h12_ne : e.1 ≠ e.2 := hadjE.1
    by_cases hbk : bIdx e.1 = bIdx e.2
    · -- Case 1: `bIdx e.1 = bIdx e.2` → 3-cycle `{O_k, e.1, e.2}` is a single face `f_e`.
      have hb2' : VoronoiAdjacent D.center e.2 (D.boundary.owner (bIdx e.1)) := hbk ▸ hb2
      have hne_ob1 : D.boundary.owner (bIdx e.1) ≠ e.1 := hb1.1.symm
      have hne_ob2 : D.boundary.owner (bIdx e.1) ≠ e.2 := hb2'.1.symm
      obtain ⟨fe, hfeVal⟩ := three_cycle_is_face D hb1.symm hadjE hb2'
      have hf0_ne : f0 ≠ fe := by
        intro hEq; obtain ⟨z0, hz0D, hz0f⟩ := hf0_deep
        rw [hEq, hfeVal] at hz0f; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0f
        rcases hz0f with rfl | rfl | rfl
        · exact (Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hz0D)
        · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1 hz0D)
        · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2 hz0D)
      refine ⟨{fe}, by simp [hf0_ne], fun E _ => ?_, fun g hg => Or.inl ⟨hbk, (Finset.mem_singleton.mp hg) ▸ hfeVal⟩⟩
      -- `edgeCoefficient (faceIndicator D {fe}) E = faceBoundary fe E`
      have hcoeff_single : edgeCoefficient (faceIndicator D {fe}) E = faceBoundary fe E := by
        unfold edgeCoefficient
        rw [Finset.sum_eq_single fe]
        · simp [faceIndicator]
        · intro g _ hne; simp [faceIndicator, hne]
        · intro h; exact (h (Finset.mem_univ fe)).elim
      rw [hcoeff_single]
      have he12_ne_1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := by
        intro h
        have hval : ({e.1, e.2} : Finset (Fin D.m)) = {e.1, D.boundary.owner (bIdx e.1)} := congrArg Subtype.val h
        have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hne_ob1 h'
        · exact hne_ob2 h'
      have he12_ne_2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := by
        intro h
        have hval : ({e.1, e.2} : Finset (Fin D.m)) = {e.2, D.boundary.owner (bIdx e.2)} := congrArg Subtype.val h
        have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by rw [hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact hb1.1.symm (hbk ▸ h')
        · exact hb2.1.symm h'
      have he1_ne_2 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := by
        intro h
        have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset (Fin D.m)) = {e.2, D.boundary.owner (bIdx e.2)} :=
          congrArg Subtype.val h
        have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset (Fin D.m)) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact h12_ne h'
        · exact hb1.1 (hbk ▸ h')
      have htouch_iff : touch fe E ↔ E = edgeOfAdjacent hadjE ∨ E = edgeOfAdjacent hb1 ∨ E = edgeOfAdjacent hb2 := by
        constructor
        · intro ht
          have hsub : E.val ⊆ {D.boundary.owner (bIdx e.1), e.1, e.2} := hfeVal ▸ ht
          have hs := hsub ((E.mem_iff E.src).mpr (Or.inl rfl))
          have hd := hsub ((E.mem_iff E.dst).mpr (Or.inr rfl))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
          rcases hs with h1 | h1 | h1 <;> rcases hd with h2 | h2 | h2
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
          · right; left; apply Subtype.ext; rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl
          · right; right; apply Subtype.ext; rw [E.val_eq, h1, h2, hbk, Finset.pair_comm]; rfl
          · right; left; apply Subtype.ext; rw [E.val_eq, h1, h2]; rfl
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
          · left; apply Subtype.ext; rw [E.val_eq, h1, h2]; rfl
          · right; right; apply Subtype.ext; rw [E.val_eq, h1, h2, hbk]; rfl
          · left; apply Subtype.ext; rw [E.val_eq, h1, h2, Finset.pair_comm]; rfl
          · exact (E.src_ne_dst (h1.trans h2.symm)).elim
        · rintro (rfl | rfl | rfl)
          · unfold touch; rw [hfeVal]; intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          · unfold touch; rw [hfeVal]; intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          · unfold touch; rw [hfeVal, hbk]; intro z hz; simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      unfold faceBoundary edgeAtom
      simp only [htouch_iff]
      by_cases h1 : E = edgeOfAdjacent hadjE
      · rw [h1]; simp [he12_ne_1, he12_ne_2]
      · by_cases h2 : E = edgeOfAdjacent hb1
        · rw [h2]; simp [he12_ne_1.symm, he1_ne_2]
        · by_cases h3 : E = edgeOfAdjacent hb2
          · rw [h3]; simp [he12_ne_2.symm, he1_ne_2.symm]
          · simp [h1, h2, h3]
    · -- Case 2: `bIdx e.1 ≠ bIdx e.2` → 3-edge cap on `O_{b1} — e.1 — e.2 — O_{b2}`.
      let m := ((bIdx e.2).val + D.B - (bIdx e.1).val) % D.B
      have hmB : m < D.B := Nat.mod_lt _ D.boundary.count_pos
      have hstep : ownerStep D m (bIdx e.1) = bIdx e.2 := by
        apply Fin.ext; rw [ownerStep_val]; dsimp [m]
        have h1 := (bIdx e.1).isLt; have h2 := (bIdx e.2).isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show (bIdx e.1).val + ((bIdx e.2).val + D.B - (bIdx e.1).val) = (bIdx e.2).val + D.B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hstep; exact hbk hstep
      have hadj3 : VoronoiAdjacent D.center e.2 (D.boundary.owner (ownerStep D m (bIdx e.1))) :=
        hstep.symm ▸ hb2
      obtain ⟨S, hI1, hI2, h15, h16, hCoeff⟩ := three_edge_cap_excluded_of_cover D hT hm30 (bIdx e.1)
        hm1 hmB (ShellSites_subset_interior D hsh1) (ShellSites_subset_interior D hsh2) h12_ne
        hb1.symm hadjE hadj3
      let C : Finset D.Face := if f0 ∈ S then Finset.univ \ S else S
      refine ⟨C, by dsimp [C]; split_ifs with h <;> simp [h], fun E hEnotBnd => ?_, fun g hg => ?_⟩
      · have hC_coeff : edgeCoefficient (faceIndicator D C) E = edgeCoefficient (faceIndicator D S) E := by
          dsimp only [C]; split_ifs with hf0S
          · have hfull0 : edgeCoefficient (faceIndicator D Finset.univ) E = 0 := by
              have h1 := (edgeCoefficient_faceIndicator_iff D Finset.univ E E.src_ne_dst E.val_eq).1
              have hfull : directedBoundaryOf D Finset.univ = outerEdges D.boundary :=
                full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
              rw [hfull] at h1
              apply te_zmod2_eq_zero_of_ne_one; intro hc
              rcases h1.mp hc with hm | hm <;> obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
              · exact hEnotBnd ⟨k, Subtype.ext (by
                  have hfst : E.src = D.boundary.owner k := (congrArg Prod.fst hk).symm
                  have hsnd : E.dst = D.boundary.owner (D.boundary.next k) := (congrArg Prod.snd hk).symm
                  rw [E.val_eq, hfst, hsnd]; rfl)⟩
              · exact hEnotBnd ⟨k, Subtype.ext (by
                  have hfst : E.dst = D.boundary.owner k := (congrArg Prod.fst hk).symm
                  have hsnd : E.src = D.boundary.owner (D.boundary.next k) := (congrArg Prod.snd hk).symm
                  rw [E.val_eq, hfst, hsnd, Finset.pair_comm]; rfl)⟩
            have hind : faceIndicator D (Finset.univ \ S) =
                fun f => faceIndicator D Finset.univ f + faceIndicator D S f := by
              funext f; by_cases hf : f ∈ S <;> simp [faceIndicator, hf]
            have hadd : edgeCoefficient (faceIndicator D (Finset.univ \ S)) E =
                edgeCoefficient (faceIndicator D Finset.univ) E + edgeCoefficient (faceIndicator D S) E := by
              rw [hind]; simp only [edgeCoefficient, add_mul, Finset.sum_add_distrib]
            rw [hadd, hfull0, zero_add]
          · rfl
        rw [hC_coeff, hCoeff E]
        have hno_t : ¬ ∃ t : Fin m, E = edgeOfAdjacent (boundary_next_adjacent D (ownerStep D t.val (bIdx e.1))) :=
          fun ⟨t, ht⟩ => hEnotBnd ⟨_, ht⟩
        have he1_eq : edgeOfAdjacent hb1.symm = edgeOfAdjacent hb1 := Subtype.ext (Finset.pair_comm _ _)
        have he3_eq : edgeOfAdjacent hadj3 = edgeOfAdjacent hb2 := Subtype.ext (by
          change ({e.2, D.boundary.owner (ownerStep D m (bIdx e.1))} : Finset _) = {e.2, D.boundary.owner (bIdx e.2)}
          rw [hstep])
        have he12_ne_1 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb1 := by
          intro h
          have hval : ({e.1, e.2} : Finset (Fin D.m)) = {e.1, D.boundary.owner (bIdx e.1)} := congrArg Subtype.val h
          have hm : D.boundary.owner (bIdx e.1) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by rw [hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh1)
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh2)
        have he12_ne_2 : edgeOfAdjacent hadjE ≠ edgeOfAdjacent hb2 := by
          intro h
          have hval : ({e.1, e.2} : Finset (Fin D.m)) = {e.2, D.boundary.owner (bIdx e.2)} := congrArg Subtype.val h
          have hm : D.boundary.owner (bIdx e.2) ∈ ({e.1, e.2} : Finset (Fin D.m)) := by rw [hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh1)
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h' ▸ hsh2)
        have he1_ne_2 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := by
          intro h
          have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset (Fin D.m)) = {e.2, D.boundary.owner (bIdx e.2)} :=
            congrArg Subtype.val h
          have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset (Fin D.m)) := by rw [← hval]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h' | h'
          · exact h12_ne h'
          · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (D.boundary.owner_boundary _) (h'.symm ▸ hsh1)
        rw [he1_eq, he3_eq]
        unfold edgeAtom
        by_cases h1 : E = edgeOfAdjacent hadjE
        · rw [h1]; simp [he12_ne_1, he12_ne_2]
        · by_cases h2 : E = edgeOfAdjacent hb1
          · rw [h2]; simp [he12_ne_1.symm, he1_ne_2]
          · by_cases h3 : E = edgeOfAdjacent hb2
            · rw [h3]; simp [he12_ne_2.symm, he1_ne_2.symm]
            · simp [h1, h2, h3, hno_t]
      · right; refine ⟨m, hm1, hmB, S, hstep, hI1, hI2, h15, h16, ?_⟩
        dsimp only [C] at hg; split_ifs at hg with hf0S
        · exact Or.inr ⟨hf0S, hg⟩
        · exact Or.inl ⟨hf0S, hg⟩
  -- Pick `capOf e` via Classical.choose for every `e ∈ dQ`:
  let capOf (e : Fin D.m × Fin D.m) : Finset D.Face :=
    if he : e ∈ dQ then (hCap_ex e he).choose else ∅
  -- Sum `F:= faceIndicator D Q + ∑ e ∈ dQ, faceIndicator D (capOf e)` in `ZMod 2`:
  let F : D.Face → ZMod 2 := fun f =>
    faceIndicator D Q f + ∑ e ∈ dQ, faceIndicator D (capOf e) f
  let T : Finset D.Face := Finset.univ.filter (fun f => F f ≠ 0)
  have hF_eq_ind : F = faceIndicator D T := by
    funext f; simp only [faceIndicator, T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : F f = 0
    · simp [h0]
    · rw [ite_eq_left h0]; exact te_zmod2_eq_one_of_ne_zero h0
  have hf0T : f0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ f0, ?_⟩
    have hsum0 : (∑ e ∈ dQ, faceIndicator D (capOf e) f0) = 0 :=
      Finset.sum_eq_zero fun e he => by
        have hnot : f0 ∉ capOf e := by dsimp [capOf]; rw [dite_eq_left he]; exact (hCap_ex e he).choose_spec.1
        simp [faceIndicator, hnot]
    dsimp only [F]; rw [hsum0, add_zero]; simp [faceIndicator, hf0Q]
  have hT_sub_outer : directedBoundaryOf D T ⊆ outerEdges D.boundary := by
    intro uv huv
    by_contra hnotOut
    have hadjUV := directedBoundaryOf_adjacent D huv
    let E := edgeOfAdjacent hadjUV
    have hEnotBnd : ¬ ∃ k : Fin D.B, E = edgeOfAdjacent (boundary_next_adjacent D k) := by
      rintro ⟨k, hk⟩
      have hval := congrArg Subtype.val hk
      change ({uv.1, uv.2} : Finset (Fin D.m)) =
        {D.boundary.owner k, D.boundary.owner (D.boundary.next k)} at hval
      have hm1 : uv.1 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      have hm2 : uv.2 ∈ ({D.boundary.owner k, D.boundary.owner (D.boundary.next k)} : Finset _) := by rw [← hval]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact hadjUV.1 (h1.trans h2.symm)
      · exact hnotOut (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, Prod.ext h1.symm h2.symm⟩)
      · -- Reverse outer edge `(O_{k+1}, O_k)` cannot appear in `directedBoundaryOf D T`.
        obtain ⟨f, _, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp huv).1
        have hfull := full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half
        have hmemOut : (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) ∈ outerEdges D.boundary :=
          Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
        rw [← hfull] at hmemOut
        exact (Finset.mem_filter.mp hmemOut).2 (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, by rwa [← h2, ← h1]⟩)
      · exact hadjUV.1 (h1.trans h2.symm)
    have hcoeff1 : edgeCoefficient (faceIndicator D T) E = 1 :=
      (edgeCoefficient_faceIndicator_iff D T E hadjUV.1 rfl).1.mpr (Or.inl huv)
    rw [← hF_eq_ind] at hcoeff1
    have hcoeff_expand : edgeCoefficient F E =
        edgeCoefficient (faceIndicator D Q) E +
        ∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E := by
      unfold edgeCoefficient
      simp only [F, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
    rw [hcoeff_expand] at hcoeff1
    have hsum_cap : (∑ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E) =
        edgeCoefficient (faceIndicator D Q) E := by
      have hterm : ∀ e ∈ dQ, edgeCoefficient (faceIndicator D (capOf e)) E =
          (if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) +
          ((if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
           (if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0)) := by
        intro e he
        have hspec := (hCap_ex e he).choose_spec.2.1 E hEnotBnd
        have hcap_eq : capOf e = (hCap_ex e he).choose := by dsimp [capOf]; rw [dite_eq_left he]
        rw [hcap_eq, hspec]
        unfold edgeAtom
        simp only [Subtype.ext_iff, edgeOfAdjacent, add_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      -- Part A: `∑ e ∈ dQ, if E.val = {e.1, e.2} then 1 else 0` equals `edgeCoefficient (faceIndicator D Q) E`:
      have hpartA : (∑ e ∈ dQ, if E.val = {e.1, e.2} then (1 : ZMod 2) else 0) =
          edgeCoefficient (faceIndicator D Q) E := by
        have hno_rev : ∀ x y : Fin D.m, (x, y) ∈ dQ → (y, x) ∉ dQ := fun x y h hrev =>
          (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp hrev).1
        have hiff := (edgeCoefficient_faceIndicator_iff D Q E E.src_ne_dst E.val_eq).1
        by_cases h1 : (E.src, E.dst) ∈ dQ
        · rw [hiff.mpr (Or.inl h1), Finset.sum_eq_single (E.src, E.dst)]
          · rw [ite_eq_left E.val_eq]
          · intro e he hne
            rw [ite_eq_right]; intro hEq
            have h1' : e.1 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
            have h2' : e.2 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
            rcases h1' with ha | ha <;> rcases h2' with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · exact hne (Prod.ext ha hb)
            · have heq : e = (E.dst, E.src) := Prod.ext ha hb
              exact hno_rev E.src E.dst h1 (heq ▸ he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
          · intro h; exact (h h1).elim
        · by_cases h2 : (E.dst, E.src) ∈ dQ
          · rw [hiff.mpr (Or.inr h2), Finset.sum_eq_single (E.dst, E.src)]
            · rw [ite_eq_left (E.val_eq.trans (Finset.pair_comm _ _))]
            · intro e he hne
              rw [ite_eq_right]; intro hEq
              have h1' : e.1 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
              have h2' : e.2 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
              rcases h1' with ha | ha <;> rcases h2' with hb | hb
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
              · have heq : e = (E.src, E.dst) := Prod.ext ha hb
                exact h1 (heq ▸ he)
              · exact hne (Prod.ext ha hb)
              · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · intro h; exact (h h2).elim
          · have h0 : edgeCoefficient (faceIndicator D Q) E = 0 :=
              te_zmod2_eq_zero_of_ne_one fun hc => by rcases hiff.mp hc with h | h; exact h1 h; exact h2 h
            rw [h0]; refine Finset.sum_eq_zero fun e he => ?_
            rw [ite_eq_right]; intro hEq
            have h1' : e.1 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
            have h2' : e.2 ∈ ({E.src, E.dst} : Finset (Fin D.m)) := by rw [← E.val_eq, hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
            rcases h1' with ha | ha <;> rcases h2' with hb | hb
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
            · have heq : e = (E.src, E.dst) := Prod.ext ha hb
              exact h1 (heq ▸ he)
            · have heq : e = (E.dst, E.src) := Prod.ext ha hb
              exact h2 (heq ▸ he)
            · exact (directedBoundaryOf_adjacent D he).1 (ha.trans hb.symm)
      -- Part B: spokes cancel by `directedBoundaryOf_out_eq_in`.
      have hpartB : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) +
          (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) = 0 := by
        by_cases hexS : ∃ s ∈ ShellSites D, E.val = {s, D.boundary.owner (bIdx s)}
        · obtain ⟨s, hsSh, hEs⟩ := hexS
          have huniq : ∀ x ∈ ShellSites D, E.val = {x, D.boundary.owner (bIdx x)} ↔ x = s := by
            intro x hxSh
            constructor
            · intro hEx
              have hm : x ∈ ({s, D.boundary.owner (bIdx s)} : Finset (Fin D.m)) := by rw [← hEs, hEx]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | hB
              · rfl
              · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D)
                  (D.boundary.owner_boundary _) (hB ▸ hxSh)).elim
            · rintro rfl; exact hEs
          have hS1 : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.1 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e he => ?_
            simp [huniq e.1 (hQ_shell e he).1]
          have hS2 : (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) =
              ((dQ.filter (fun e => e.2 = s)).card : ZMod 2) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e he => ?_
            simp [huniq e.2 (hQ_shell e he).2]
          rw [hS1, hS2, directedBoundaryOf_out_eq_in D Q s]
          exact CharTwo.add_self_eq_zero _
        · have h1 : (∑ e ∈ dQ, if E.val = {e.1, D.boundary.owner (bIdx e.1)} then (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun e he => ite_eq_right (fun h => hexS ⟨e.1, (hQ_shell e he).1, h⟩)
          have h2 : (∑ e ∈ dQ, if E.val = {e.2, D.boundary.owner (bIdx e.2)} then (1 : ZMod 2) else 0) = 0 :=
            Finset.sum_eq_zero fun e he => ite_eq_right (fun h => hexS ⟨e.2, (hQ_shell e he).2, h⟩)
          rw [h1, h2, add_zero]
      rw [hpartA, hpartB, add_zero]
    rw [hsum_cap, CharTwo.add_self_eq_zero] at hcoeff1
    exact zero_ne_one hcoeff1
  have hT_univ : T = Finset.univ := by
    by_contra hne
    exact directedBoundaryOf_not_subset_outer_of_proper D ⟨f0, hf0T⟩ hne hT_sub_outer
  -- Now for any `g ∉ Q`, `g ∈ T` implies `∑ e ∈ dQ, faceIndicator D (capOf e) g = 1`, hence `∃ e ∈ dQ, g ∈ capOf e`.
  intro g hgNotQ
  have hgT : g ∈ T := by rw [hT_univ]; exact Finset.mem_univ g
  have hFg : F g ≠ 0 := (Finset.mem_filter.mp hgT).2
  have hsum_ne : (∑ e ∈ dQ, faceIndicator D (capOf e) g) ≠ 0 := by
    simpa [F, faceIndicator, hgNotQ] using hFg
  have hex : ∃ e ∈ dQ, g ∈ capOf e := by
    by_contra hnone; push Not at hnone
    apply hsum_ne
    exact Finset.sum_eq_zero fun e he => by simp [faceIndicator, hnone e he]
  obtain ⟨e, he, hgC⟩ := hex
  have hcap_eq : capOf e = (hCap_ex e he).choose := by dsimp [capOf]; rw [dite_eq_left he]
  rw [hcap_eq] at hgC
  exact ⟨e, he, bIdx e.1, bIdx e.2, hbAdj e.1 (hQ_shell e he).1, hbAdj e.2 (hQ_shell e he).2,
    (hCap_ex e he).choose_spec.2.2 g hgC⟩

/-- Helper: any deep site `z ∈ DeepSites D` with a face `f ∈ S` in a closed interior-side
region `I = (interiorSites \ {x, y}).filter (fun w => ∃ f ∈ S, w ∈ f.val)` (`x, y ∉ DeepSites D`)
forces `3 ≤ I.card` (from `z` and its `≥ 4 - 2 = 2` neighbors outside `{x, y}`). -/
private theorem deep_site_forces_three_inside (D : RadialStrictVoronoiCover 30 radius)
    {S : Finset D.Face} {x y z : Fin D.m} {f : D.Face}
    (hzD : z ∈ DeepSites D) (hzf : z ∈ f.val) (hfS : f ∈ S)
    (hxNotD : x ∉ DeepSites D) (hyNotD : y ∉ DeepSites D)
    (hI_cl : ∀ w ∈ enclosedInterior D x y S, ∀ g : D.Face, w ∈ g.val → g ∈ S) :
    3 ≤ (enclosedInterior D x y S).card := by
  let I := enclosedInterior D x y S
  have hzNotXY : z ∉ ({x, y} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hxNotD (h ▸ hzD), fun h => hyNotD (h ▸ hzD)⟩
  have hzI : z ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨DeepSites_subset_interior D hzD, hzNotXY⟩, f, hfS, hzf⟩
  have hsub : insert z (neighbors D.center z \ {x, y}) ⊆ I := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hzI
    · obtain ⟨hwn, hwNotXY⟩ := Finset.mem_sdiff.mp hwN
      have hadj : VoronoiAdjacent D.center z w := mem_neighbors.mp hwn
      have hwInt : w ∈ D.interiorSites := deep_neighbor_mem_interior D hzD hadj
      obtain ⟨g, hzg, hwg⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
        D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have hz_in : z ∈ g.val := by
        have h := (edgeOfAdjacent hadj).mem_iff z
        rcases h.mp (by simp [edgeOfAdjacent]) with hs | hd
        · exact hs ▸ hzg
        · exact hd ▸ hwg
      have hw_in : w ∈ g.val := by
        have h := (edgeOfAdjacent hadj).mem_iff w
        rcases h.mp (by simp [edgeOfAdjacent]) with hs | hd
        · exact hs ▸ hzg
        · exact hd ▸ hwg
      have hgS : g ∈ S := hI_cl z hzI g hz_in
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwInt, hwNotXY⟩, g, hgS, hw_in⟩
  have hzNotN : z ∉ neighbors D.center z \ {x, y} := fun h =>
    (mem_neighbors.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have h4 := interior_degree_ge_four D (DeepSites_subset_interior D hzD)
  have hcard_sd : (neighbors D.center z).card - 2 ≤ (neighbors D.center z \ {x, y}).card := by
    have h1 := Finset.card_sdiff_add_card_inter (neighbors D.center z) {x, y}
    have h2 : (neighbors D.center z ∩ {x, y}).card ≤ ({x, y} : Finset (Fin D.m)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : ({x, y} : Finset (Fin D.m)).card ≤ 2 := Finset.card_le_two
    omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzNotN] at hle
  change 3 ≤ I.card; omega

/-- Helper: every site `v ∈ D.interiorSites` belongs to at least one actual face `f: D.Face`. -/
private theorem exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ D.interiorSites) : ∃ f : D.Face, v ∈ f.val := by
  have h4 := interior_degree_ge_four D hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center v).card by omega)
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, hf1, hf2⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
    D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  rcases ((edgeOfAdjacent hadj).mem_iff v).mp (by simp [edgeOfAdjacent]) with h | h
  · exact ⟨f, h ▸ hf1⟩
  · exact ⟨f, h ▸ hf2⟩

/-- **Corollary 1 (Unconditional `d = 2` Deep-Site Adjacency)**:
on EVERY `m = 30` competitor `D` (`ResidualTarget D`) with `deepCount D = 2`,
the two deep sites MUST be Voronoi adjacent (`VoronoiAdjacent D.center z₁ z₂`). -/
theorem d2_deepSites_adjacent_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hd2 : deepCount D = 2)
    {z₁ z₂ : Fin D.m} (hz₁ : z₁ ∈ DeepSites D) (hz₂ : z₂ ∈ DeepSites D) (hne : z₁ ≠ z₂) :
    VoronoiAdjacent D.center z₁ z₂ := by
  by_contra hnotAdj
  have hDeep_eq : DeepSites D = {z₁, z₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [DeepSites_card, hd2, Finset.card_pair hne]
  let Q : Finset D.Face := Finset.univ.filter (fun f => z₁ ∈ f.val)
  obtain ⟨f0, hz1f0⟩ := exists_face_of_interior D (DeepSites_subset_interior D hz₁)
  obtain ⟨g0, hz2g0⟩ := exists_face_of_interior D (DeepSites_subset_interior D hz₂)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, hz1f0⟩
  have hg0NotQ : g0 ∉ Q := by
    intro hgQ; exact hnotAdj (adjacent_of_face D g0 hne (Finset.mem_filter.mp hgQ).2 hz2g0)
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    have hz1f : z₁ ∈ f.val := (Finset.mem_filter.mp hfQ).2
    have hnot_z1 : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ≠ z₁ := by
      intro w hw hEq; subst hEq
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hz₁) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hz₁) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hsh : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ ShellSites D := by
      intro w hw hwf
      have hne1 := hnot_z1 w hw
      have hadj1 : VoronoiAdjacent D.center z₁ w := adjacent_of_face D f hne1.symm hz1f hwf
      have hwInt : w ∈ D.interiorSites := deep_neighbor_mem_interior D hz₁ hadj1
      rcases site_trichotomy D w with hb | hsh | hd
      · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
      · exact hsh
      · rw [hDeep_eq] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact (hne1 rfl).elim
        · exact (hnotAdj hadj1).elim
    exact ⟨hsh e.1 (Or.inl rfl) hx, hsh e.2 (Or.inr rfl) hy⟩
  obtain ⟨e, he, k1, k2, _, _, hcase⟩ :=
    deep_core_telescoping D hT hm30 Q f0 hf0Q ⟨z₁, hz₁, hz1f0⟩ hQ_shell g0 hg0NotQ
  have hsh1 := (hQ_shell e he).1
  have hsh2 := (hQ_shell e he).2
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2
  rcases hcase with ⟨_, hg0Val⟩ | ⟨m, _, _, S, _, hI1, hI2, _, hle2, hside⟩
  · rw [hg0Val] at hz2g0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz2g0
    rcases hz2g0 with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary k1) hz₂
    · exact hxNotD (h ▸ hz₂)
    · exact hyNotD (h ▸ hz₂)
  · rcases hside with ⟨hf0NotS, hg0S⟩ | ⟨hf0S, hg0NotS⟩
    · have h1 := deep_site_forces_three_inside D hz₂ hz2g0 hg0S hxNotD hyNotD hI1
      have h2 := deep_site_forces_three_inside D hz₁ hz1f0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩)
        hxNotD hyNotD hI2
      rcases hle2 with h | h
      · exact absurd (Nat.le_trans h1 h) (by decide)
      · exact absurd (Nat.le_trans h2 h) (by decide)
    · have h1 := deep_site_forces_three_inside D hz₁ hz1f0 hf0S hxNotD hyNotD hI1
      have h2 := deep_site_forces_three_inside D hz₂ hz2g0 hg0NotS hxNotD hyNotD hI2
      rcases hle2 with h | h
      · exact absurd (Nat.le_trans h1 h) (by decide)
      · exact absurd (Nat.le_trans h2 h) (by decide)

/-- Shared core lemma for pure-shell component size bounds (ALL `d ≥ 1` on `m = 30`):
every pure-shell site `s ∈ pureShellSites D` lies inside a 3-edge cap `S_in` bounded by
two `deepShellSites D` vertices `{x, y}` whose strictly inside interior set `I_in` satisfies
`s ∈ I_in`, `I_in` is closed under pure-shell adjacency, and `I_in.card ≤ 1` on `B = 15`
and `I_in.card ≤ 2` on ALL `B ∈ {15..19}`. -/
private theorem pureShell_enclosed_in_small_cap (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    {s : Fin D.m} (hs : s ∈ pureShellSites D) :
    ∃ I : Finset (Fin D.m),
      s ∈ I ∧
      (∀ w ∈ I, ∀ t ∈ pureShellSites D, VoronoiAdjacent D.center w t → t ∈ I) ∧
      (D.B = 15 → I.card ≤ 1) ∧ I.card ≤ 2 := by
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ DeepSites D, z ∈ f.val)
  have hdeep_pos : 0 < (DeepSites D).card := by
    rw [DeepSites_card]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (deep_nonempty D (hT.1.trans upperRadius_lt_quarter))
  obtain ⟨z0, hz0D⟩ := Finset.card_pos.mp hdeep_pos
  obtain ⟨f0, hz0f0⟩ := exists_face_of_interior D (DeepSites_subset_interior D hz0D)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z0, hz0D, hz0f0⟩
  have hsSh : s ∈ ShellSites D := (Finset.mem_filter.mp hs).1
  obtain ⟨gs, hsgs⟩ := exists_face_of_interior D (ShellSites_subset_interior D hsSh)
  have hgsNotQ : gs ∉ Q := by
    intro hQ
    obtain ⟨z, hzD, hzg⟩ := (Finset.mem_filter.mp hQ).2
    have hne : z ≠ s := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hsSh (h ▸ hzD)
    exact (Finset.mem_filter.mp hs).2 z hzD (adjacent_of_face D gs hne hzg hsgs).symm
  have hQ_deepShell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ deepShellSites D ∧ e.2 ∈ deepShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzD, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hnotD : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ DeepSites D := by
      intro w hw hwD
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ DeepSites_subset_interior D hwD) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ DeepSites_subset_interior D hwD) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', w, hwD, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hds : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ deepShellSites D := by
      intro w hw hwf
      have hwNotD := hnotD w hw
      have hne : z ≠ w := fun h => hwNotD (h ▸ hzD)
      have hadj : VoronoiAdjacent D.center z w := adjacent_of_face D f hne hzf hwf
      have hwInt := deep_neighbor_mem_interior D hzD hadj
      have hwSh : w ∈ ShellSites D := by
        rcases site_trichotomy D w with hb | hsh | hd
        · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
        · exact hsh
        · exact (hwNotD hd).elim
      exact Finset.mem_filter.mpr ⟨hwSh, z, hzD, hadj.symm⟩
    exact ⟨hds e.1 (Or.inl rfl) hx, hds e.2 (Or.inr rfl) hy⟩
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D :=
    fun e he => ⟨(Finset.mem_filter.mp (hQ_deepShell e he).1).1,
      (Finset.mem_filter.mp (hQ_deepShell e he).2).1⟩
  obtain ⟨e, he, k1, _, _, _, hcase⟩ :=
    deep_core_telescoping D hT hm30 Q f0 hf0Q ⟨z0, hz0D, hz0f0⟩ hQ_shell gs hgsNotQ
  have hds1 := (hQ_deepShell e he).1
  have hds2 := (hQ_deepShell e he).2
  have hpure_not_xy : ∀ t ∈ pureShellSites D, t ∉ ({e.1, e.2} : Finset (Fin D.m)) := by
    intro t ht hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds1
      exact (Finset.mem_filter.mp ht).2 z hzD hadj
    · obtain ⟨_, z, hzD, hadj⟩ := Finset.mem_filter.mp hds2
      exact (Finset.mem_filter.mp ht).2 z hzD hadj
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) (hQ_shell e he).2
  rcases hcase with ⟨_, hgsVal⟩ | ⟨_, _, _, S, _, hI1, hI2, h15, h16, hside⟩
  · rw [hgsVal] at hsgs; simp only [Finset.mem_insert, Finset.mem_singleton] at hsgs
    rcases hsgs with h | h | h
    · exact (Finset.disjoint_left.mp (disjoint_boundary_shell D) (h ▸ D.boundary.owner_boundary k1) hsSh).elim
    · exact (hpure_not_xy s hs (by simp [h])).elim
    · exact (hpure_not_xy s hs (by simp [h])).elim
  · have hstep_in : ∀ (A : Finset D.Face),
        (∀ w ∈ enclosedInterior D e.1 e.2 A, ∀ g : D.Face, w ∈ g.val → g ∈ A) →
        gs ∈ A →
        let IA := enclosedInterior D e.1 e.2 A
        s ∈ IA ∧ ∀ w ∈ IA, ∀ t ∈ pureShellSites D, VoronoiAdjacent D.center w t → t ∈ IA := by
      intro A hAcl hgsA IA
      refine ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ShellSites_subset_interior D hsSh, hpure_not_xy s hs⟩, gs, hgsA, hsgs⟩,
        fun w hw t ht hadj => ?_⟩
      obtain ⟨g, hg1, hg2⟩ := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.edge_has_face
        D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have hw_g : w ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with h | h
        · exact h ▸ hg1
        · exact h ▸ hg2
      have ht_g : t ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff t).mp (by simp [edgeOfAdjacent]) with h | h
        · exact h ▸ hg1
        · exact h ▸ hg2
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨ShellSites_subset_interior D (Finset.mem_filter.mp ht).1, hpure_not_xy t ht⟩,
        g, hAcl w hw g hw_g, ht_g⟩
    rcases hside with ⟨hf0NotS, hgsS⟩ | ⟨hf0S, hgsNotS⟩
    · have h2 := deep_site_forces_three_inside D hz0D hz0f0
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩) hxNotD hyNotD hI2
      obtain ⟨hsI, hcl⟩ := hstep_in S hI1 hgsS
      exact ⟨_, hsI, hcl,
        fun hB15 => (h15 hB15).resolve_right (fun h => absurd (Nat.le_trans h2 h) (by decide)),
        h16.resolve_right (fun h => absurd (Nat.le_trans h2 h) (by decide))⟩
    · have h1 := deep_site_forces_three_inside D hz0D hz0f0 hf0S hxNotD hyNotD hI1
      obtain ⟨hsI, hcl⟩ := hstep_in (Finset.univ \ S) hI2 hgsNotS
      exact ⟨_, hsI, hcl,
        fun hB15 => (h15 hB15).resolve_left (fun h => absurd (Nat.le_trans h1 h) (by decide)),
        h16.resolve_left (fun h => absurd (Nat.le_trans h1 h) (by decide))⟩

/-- **Corollary 2 (Unconditional `noP3` for ALL `d ≥ 1` on `m = 30`)**:
NO pure-shell path `P_3` can exist on ANY `m = 30` competitor `D` (`ResidualTarget D`),
discharging `hNoP3` for `pureShell_pocket_conservation_of_no_P3`, `OneDeep.ExclusionBridge`,
and `D2LayoutExtraction` with no side hypotheses. -/
theorem noP3_pureShell_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    ∀ s ∈ pureShellSites D,
      (neighbors D.center s ∩ pureShellSites D).card ≤ 1 ∧
      (∀ t ∈ neighbors D.center s ∩ pureShellSites D,
        neighbors D.center t ∩ pureShellSites D = {s}) := by
  intro s hs
  obtain ⟨I, hsI, hcl, _, hI2⟩ := pureShell_enclosed_in_small_cap D hT hm30 hs
  have hsub1 : insert s (neighbors D.center s ∩ pureShellSites D) ⊆ I := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hsI
    · obtain ⟨hwn, hwp⟩ := Finset.mem_inter.mp hw'
      exact hcl s hsI w hwp (mem_neighbors.mp hwn)
  have hsNotN : s ∉ neighbors D.center s ∩ pureShellSites D := fun h =>
    (mem_neighbors.mp (Finset.mem_inter.mp h).1).1 rfl
  have hle1 : (neighbors D.center s ∩ pureShellSites D).card ≤ 1 := by
    have h := Finset.card_le_card hsub1
    rw [Finset.card_insert_of_notMem hsNotN] at h; omega
  refine ⟨hle1, fun t ht => ?_⟩
  obtain ⟨htn, htp⟩ := Finset.mem_inter.mp ht
  have hadj_st := mem_neighbors.mp htn
  have htI : t ∈ I := hcl s hsI t htp hadj_st
  have hI_eq : I = {s, t} := by
    apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair hadj_st.1]; exact hI2)).symm
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  ext w
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hwn, hwp⟩
    have hadj_tw := mem_neighbors.mp hwn
    have hwI : w ∈ I := hcl t htI w hwp hadj_tw
    rw [hI_eq] at hwI; simp only [Finset.mem_insert, Finset.mem_singleton] at hwI
    rcases hwI with rfl | rfl
    · rfl
    · exact (hadj_tw.1 rfl).elim
  · rintro rfl; exact ⟨mem_neighbors.mpr hadj_st.symm, hs⟩

/-- **Unconditional Pure-Shell Pocket Conservation on `m = 30`**:
`singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card` for EVERY `m = 30` cover. -/
theorem pureShell_pocket_conservation_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card :=
  pureShell_pocket_conservation_of_no_P3 D (noP3_pureShell_of_cover D hT hm30)

/-- **Corollary 3 (Unconditional `B = 15 → doublePocketCount D = 0`)**:
on EVERY `m = 30, B = 15` competitor `D` (`ResidualTarget D`), no double pure-shell pockets exist. -/
theorem b15_doublePocketCount_eq_zero_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    doublePocketCount D = 0 := by
  unfold doublePocketCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨heEdge, s₁, s₂, hs₁, hs₂, hne, rfl, _, _⟩ := Finset.mem_filter.mp he
  have hadj := (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp heEdge
  obtain ⟨I, hs1I, hcl, hI15, _⟩ := pureShell_enclosed_in_small_cap D hT hm30 hs₁
  have hs2I : s₂ ∈ I := hcl s₁ hs1I s₂ hs₂ hadj
  have hsub : ({s₁, s₂} : Finset (Fin D.m)) ⊆ I := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  have := hI15 hB15; omega

/-- **Corollary 4 (100% Premise-Free Closure of `specB17D2E2C10` Directly on `D`)**:
no side hypotheses beyond `ResidualTarget D`! Combines `cleanSingleEarLayout_of_cover`,
`pureShell_pocket_conservation_of_cover`, and `d2_deepSites_adjacent_of_cover`. -/
theorem specB17D2E2C10_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hIn : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint D ∈ specB17D2E2C10.toDomainBox) : False := by
  have hmem := (DiskCovering.N30.Lower.Combinatorics.CoveragePartition.DomainBox.mem_iff _ _).mp hIn
  simp only [specB17D2E2C10, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.MultiDeepCellSpec.toDomainBox,
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.point, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.IntInterval.mem_iff,
    DiskCovering.N30.Lower.Combinatorics.CoveragePartition.extractDomainPoint, DiskCovering.N30.Lower.Combinatorics.CoveragePartition.C1Bucket.interval] at hmem
  have hm30 : D.m = 30 := by omega
  have hd2 : deepCount D = 2 := by omega
  have hq0 : quadCapCount D = 0 := by omega
  have hc1 : singlePocketCount D = 0 := by omega
  have hc2 : doublePocketCount D = 0 := by omega
  have hpure : pureShellSites D = ∅ := by
    have hcons := pureShell_pocket_conservation_of_cover D hT hm30
    rw [hc1, hc2] at hcons
    exact Finset.card_eq_zero.mp (by omega)
  exact specB17D2E2C10_frontend_subbox_excluded_on_cover D hT hIn
    (cleanSingleEarLayout_of_cover D hT hq0) hpure
    (fun z₁ z₂ hz₁ hz₂ hne => Or.inl (d2_deepSites_adjacent_of_cover D hT hm30 hd2 hz₁ hz₂ hne))

end ThreeEdgeCapClosure

/-! ## Section 5: Consolidated Frontend Closure Exports -/

/-- **Consolidated Closure of `OutsideMultiDeepCells D` Directly on `D`**:
pre-supplies ALL unconditionally proved frontend structural invariants:
1. Full `OOO` whitelist & `CleanSingleEarLayout` (`ooo_whitelist_all_B_of_cover`),
2. Unconditional `B = 18, e_2 = 1 → a = 0` (`b18_e2_1_a_1_closed`),
3. Unconditional pure-shell pocket conservation `c_1 + 2 c_2 = |pureShellSites D|`
   (`pureShell_pocket_conservation_of_cover`),
4. Unconditional `B = 15 → c_2 = 0` (`b15_doublePocketCount_eq_zero_of_cover`),
5. Unconditional `d = 2` deep-site adjacency (`d2_deepSites_adjacent_of_cover`).
Remaining explicit hypotheses: `hTipPos` (trivial in `.bh` regime via
`Frontend.Realization.maxTipFanDegree_pos_of_zeroFanCount_eq_zero`) and `hOverflow`
(multi-deep tuples outside `multiDeepFamilyTable` already filtered by 1–5). -/
theorem outsideMultiDeepCells_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hOut : OutsideMultiDeepCells D)
    (hTipPos : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D)
    (hOverflow :
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      ((CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧
          ((D.B = 15 ∧ singleEarCount D = 0 ∧ doublePocketCount D = 0) ∨
           (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
           (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
           (D.B = 18 ∧ singleEarCount D ≤ 3) ∨
           (D.B = 19 ∧ singleEarCount D ≤ 2))) ∨
       (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0)) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      False) : False := by
  refine outsideMultiDeepCells_excluded_on_cover D hT hm30 hOut hTipPos fun hfam _ => ?_
  have hwl :
      (CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧
        ((D.B = 15 ∧ singleEarCount D = 0 ∧ doublePocketCount D = 0) ∨
         (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
         (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
         (D.B = 18 ∧ singleEarCount D ≤ 3) ∨
         (D.B = 19 ∧ singleEarCount D ≤ 2))) ∨
      (D.B = 18 ∧ singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0) := by
    rcases ooo_whitelist_all_B_of_cover D hT hm30 with ⟨hCl, hq0, hB⟩ | ⟨hB18, he1, hq1⟩
    · left; refine ⟨hCl, hq0, ?_⟩
      rcases hB with ⟨h15, he0⟩ | h16 | h17 | h18 | h19
      · exact Or.inl ⟨h15, he0, b15_doublePocketCount_eq_zero_of_cover D hT hm30 h15⟩
      · exact Or.inr (Or.inl h16)
      · exact Or.inr (Or.inr (Or.inl h17))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h18)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h19)))
    · right
      have ha0 : attachedLeafCount D = 0 := by
        by_contra hne; exact b18_e2_1_a_1_closed D hT (by omega) (by omega)
      exact ⟨hB18, he1, hq1, ha0⟩
  exact hOverflow hfam hwl (pureShell_pocket_conservation_of_cover D hT hm30)
    (fun hd2 z₁ hz₁ z₂ hz₂ hne => d2_deepSites_adjacent_of_cover D hT hm30 hd2 hz₁ hz₂ hne)

/-- **Consolidated Closure of Summary Cell `.topoB151719HConn` Directly on `D`**:
discharges BOTH `d = 1` nonclean branches at `B ∈ {15, 16}` **100% unconditionally**
via `ob2_one_deep_b15_b16_excluded_of_cover` (no `d = 1` hypotheses remain!), and
reduces the `B ∈ {15, 16, 17, 19}` multi-deep outside branch via `outsideMultiDeepCells_closed`
to `hTipPos` + filtered `B ≠ 18` overflow tuples. -/
theorem topoB151719HConn_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB151719HConn))
    (hTipPos : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D)
    (hOverflow :
      D.m = 30 → 2 ≤ deepCount D → D.B ≠ 18 →
      inMultiDeepFamilyTable D.B (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      CleanSingleEarLayout D → quadCapCount D = 0 →
      ((D.B = 15 ∧ singleEarCount D = 0 ∧ doublePocketCount D = 0) ∨
       (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
       (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
       (D.B = 19 ∧ singleEarCount D ≤ 2)) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      False) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  rcases hApp with ⟨hNonclean, hB15 | hB16⟩ | ⟨hm30, hd2, hBne18, hOut, _, _, _⟩
  · exact ob2_one_deep_b15_b16_excluded_of_cover D hT hNonclean.1 hNonclean.2.1 (Or.inl hB15)
  · exact ob2_one_deep_b15_b16_excluded_of_cover D hT hNonclean.1 hNonclean.2.1 (Or.inr hB16)
  · refine outsideMultiDeepCells_closed D hT hm30 hOut hTipPos fun hfam hwl hcons hadj => ?_
    rcases hwl with ⟨hCl, hq0, hB⟩ | ⟨hB18, _, _, _⟩
    · have hB' :
          (D.B = 15 ∧ singleEarCount D = 0 ∧ doublePocketCount D = 0) ∨
          (D.B = 16 ∧ singleEarCount D ≤ 1) ∨
          (D.B = 17 ∧ singleEarCount D ≤ 2) ∨
          (D.B = 19 ∧ singleEarCount D ≤ 2) := by
        rcases hB with h15 | h16 | h17 | ⟨h18, _⟩ | h19
        · exact Or.inl h15
        · exact Or.inr (Or.inl h16)
        · exact Or.inr (Or.inr (Or.inl h17))
        · exact (hBne18 h18).elim
        · exact Or.inr (Or.inr (Or.inr h19))
      exact hOverflow hm30 hd2 hBne18 hfam hCl hq0 hB' hcons hadj
    · exact hBne18 hB18

/-- **Consolidated Closure of Summary Cell `.topoB18M3SGe1HConn` Directly on `D`**:
pre-supplies full `B = 18` `OOO` whitelist, `b18_e2_1_a_1_closed` (`e_2 = 1 → a = 0`),
`pureShell_pocket_conservation_of_cover`, and `d2_deepSites_adjacent_of_cover`. -/
theorem topoB18M3SGe1HConn_closed (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (hApp : DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies D (.summary .topoB18M3SGe1HConn))
    (hTipPos : 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D)
    (hOverflowB18 :
      D.m = 30 → D.B = 18 → 2 ≤ deepCount D →
      inMultiDeepFamilyTable 18 (deepCount D) (singleEarCount D) (quadCapCount D)
        (attachedLeafCount D) (doublePocketCount D) (singlePocketCount D) = false →
      ((CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧ singleEarCount D ≤ 3) ∨
       (singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0)) →
      singlePocketCount D + 2 * doublePocketCount D = (pureShellSites D).card →
      (deepCount D = 2 → ∀ z₁ ∈ DeepSites D, ∀ z₂ ∈ DeepSites D, z₁ ≠ z₂ →
        VoronoiAdjacent D.center z₁ z₂) →
      False) : False := by
  dsimp only [DiskCovering.N30.Lower.Combinatorics.CoveragePartition.CellApplies] at hApp
  rcases hApp with ⟨hm30, hd2, hB18, hOut, _⟩
  refine outsideMultiDeepCells_closed D hT hm30 hOut hTipPos fun hfam hwl hcons hadj => ?_
  have hwl18 : (CleanSingleEarLayout D ∧ quadCapCount D = 0 ∧ singleEarCount D ≤ 3) ∨
      (singleEarCount D = 0 ∧ quadCapCount D = 1 ∧ attachedLeafCount D = 0) := by
    rcases hwl with ⟨hCl, hq0, hB⟩ | ⟨_, he1, hq1, ha0⟩
    · rcases hB with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, he3⟩ | ⟨h, _⟩
      · omega
      · omega
      · omega
      · exact Or.inl ⟨hCl, hq0, he3⟩
      · omega
    · exact Or.inr ⟨he1, hq1, ha0⟩
  exact hOverflowB18 hm30 hB18 hd2 (hB18 ▸ hfam) hwl18 hcons hadj

end DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
