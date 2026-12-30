module

public import DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
public import DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction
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
Final frontend geometric closure directly on any prepared strict competitor
`D: RadialStrictVoronoiCover 30 radius` satisfying `ResidualTarget D`:

1. **Unconditional All-`d` Deep-Graph Connectivity (`DeepGraphConnected D`)**:
   Generalizes `Frontend.OverflowBounds.d2_deepSites_adjacent_of_cover` via
   `ZMod 2` core-boundary telescoping over any deep connected component `C₁`
   and `Frontend.OverflowBounds.three_edge_cap_excluded_of_cover`, discharging
   `DeepGraphConnected D` (and `3 ≤ deepCount D → DeepGraphConnected D`)
   unconditionally on every `D.m = 30` competitor.
2. **Clean-Boundary Tip Fan-Degree Positivity & Ear-on-Tip Characterization**:
   Proves unconditionally that on every `D.m = 30` cover, any single pure-shell
   pocket site `s ∈ singlePocketSites D` with `fanDegree D s = 0` must sit
   directly behind a non-consecutive `OO`-chord face `{s, O_{k₁}, O_{k₂}}`,
   yielding `oooBoundaryEdges D = ∅ → 0 < singlePocketCount D → 1 ≤ maxTipFanDegree D`
   in BOTH `.bh` and `.z` regimes, and `0 < singlePocketCount D → maxTipFanDegree D = 0 →
   1 ≤ singleEarCount D + quadCapCount D`.
3. **Unconditional `doublePocketCount D ≤ 1`, Open-Chain Exclusions & Sharp Fan Caps**:
   Closes `doublePocketCount D ≤ 1` (`B ∈ {15..19}`), `B = 19 → doublePocketCount D = 0`,
   `attachedLeafCount D ≤ 1`, `B ∈ {15, 19} → attachedLeafCount D = 0`,
   `B = 15 → 8 ≤ shellCount D`, `B = 18, quadCapCount D = 1 → maxFanDegree D ≤ 3`,
   `B = 19 → maxFanDegree D ≤ 4`, disjoint `a + c₂` and `e₁ + a` exclusions,
   and final overflow routing for `.topoB151719HConn` / `.topoB18M3SGe1HConn`.
-/

namespace DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds

open DiskCovering.N30.Root (radius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget rho_pos upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face interior_degree_ge_four adjacent_of_face
   interior_edge_second_face_of_mem site_decomposition face_count_euler
   deep_neighbor_mem_interior deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledFootprintHalfAngle scaledPolarGap
   scaledFaceArea scaledSectorArea lemma_B1_radial_band lemma_B3_scaled
   lemma_B4_ccw_order lemma_B5_area_telescoping)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0 A0_bounds A0_pos)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (radialRho radialLogDeriv threeEdgeH open_chain_radial_product_ge strictMonoOn_radialRho)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (a0Iv a0Iv_contains sqrt3Iv sqrt3Iv_contains residual_graph_conservation ob3CoreWindingRHS)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (fastSqrt fastSqrt_contains u30Iv q30Iv m30Iv alpha30Iv beta30Iv
   u30Iv_contains q30Iv_contains m30Iv_contains alpha30Iv_contains beta30Iv_contains
   ownerFnIv capValDerIv ob3ExcludedTuples ob3_winding_u30_lt_pi)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (Q0_pos alphaMax_Q0_eq sqDist_div_U_sq_eq_chordSq scaledFootprintHalfAngle_mem
   scaled_voronoiAdjacent_sqDist_lt scaled_voronoiAdjacent_length_lt
   ownerStep chainPolarSpan chainPolarSpan_upper chain_polar_span_eq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites siteDegree
   BoundarySites_card ShellSites_card DeepSites_card
   mem_BoundarySites_iff mem_ShellSites_iff mem_DeepSites_iff
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   site_trichotomy boundaryShift boundaryPrev boundaryShift_zero boundaryShift_one
   boundaryShift_add boundaryNext_prev boundaryPrev_next boundaryShift_eq_iff
   seven_le_boundary boundaryEdgeFace boundaryEdgeFace_mem_left boundaryEdgeFace_mem_right
   boundaryEdgeFace_unique boundaryEdgeApex boundaryEdgeApex_spec boundaryEdgeFace_val
   isOOOBoundaryEdge oooBoundaryEdges shellBoundaryEdges fanDegree
   fanDegree_le_maxFanDegree fanDegree_sum_add_ooo_eq_B
   zeroFanSites zeroFanCount maxFanDegree
   isRawOOOEars isForwardQuadCap isBackwardQuadCap isQuadCap isSingleEar
   rawOOOEars singleEarIndices quadCapIndices singleEarCount quadCapCount
   earOwnedEdges ear_cap_edges_le_ooo
   attachedLeafSites attachedLeafCount pureShellSites deepShellSites
   singlePocketSites doublePocketEdges singlePocketCount doublePocketCount)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonForward
  (ownerStep_val ownerStep_eq_boundaryShift ownerStep_add)
open DiskCovering.N30.Lower.Combinatorics.CoveragePartition
  (gReqByB fMaxPlanarNonOuterplanar multiDeepFamilyTable
   maxCoreFanDegree maxTipFanDegree OutsideMultiDeepCells)
open DiskCovering.N30.Lower.Residual.Frontend.Realization
  (scaledFaceArea_div_U_sq_lt_A0 threeEdgeH_le_scaledSectorArea threeEdgeH_convexOn
   capFn capDeriv capFn_le_tangent scaledFaceArea_div_U_sq_le_capFn
   capValDerIv_sound ownerFnIv_sound taxedOrdFn taxedOrdDeriv taxedOrdFn_zero_eq_threeEdgeH
   hasDerivAt_taxedOrdFn convex_tangent_le ordinary_edge_taxed_lower CleanSingleEarLayout
   unconditional_b15_ooo_empty unconditional_maxFanDegree_le_gReqByB
   scaledNormRadius_eq_radialRho chainPolarSpan_angle_identity
   threeEdgeCapF3 inMultiDeepFamilyTable zeroFan_singlePocket_characterization)
open DiskCovering.N30.Lower.Geometry.OuterShellDecomposition
  (directedBoundaryOf faceIndicator boundary_next_adjacent
   edgeCoefficient_faceIndicator_iff directedBoundaryOf_simple_cycle_forward
   outsideFaces_scaled_area_eq edgeAtom cap_face_count_ge
   directedBoundaryOf_not_subset_outer_of_proper directedBoundaryOf_out_eq_in
   directedBoundaryOf_adjacent oo_chord_cap_structure oo_chord_short_span_le
   oo_chord_insideSites_empty no_oo_chord_of_clean
   bridge_cap_structure bridge_short_span_le bridge_insideSites_card_le_one
   bridge_insideSites_empty_of_a0 AttachedLeafKind attachedLeaf_classify)
open DiskCovering.N30.Lower.Residual.Frontend.OverflowBounds
  (edgeFaceTax threeEdgeFbar3 threeEdgeT threeEdgeP threeEdgeZ threeEdgePsi
   enclosedInterior oo_chord_cap_exact ooo_whitelist_all_B_of_cover
   cleanSingleEarLayout_of_cover b18_e2_1_a_1_closed
   three_edge_cap_excluded_of_cover d2_deepSites_adjacent_of_cover
   noP3_pureShell_of_cover pureShell_pocket_conservation_of_cover
   b15_doublePocketCount_eq_zero_of_cover
   outsideMultiDeepCells_closed topoB151719HConn_closed topoB18M3SGe1HConn_closed)
open DiskCovering.N30.Lower.Residual.FlowDuality.CorridorExtraction (DeepGraphConnected)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqNorm sqDist_eq vsub vadd)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc gram)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer edge_has_face)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles (finRotate_val)
open DiskCovering.Geometry.UnitDiskVoronoi
  (VoronoiAdjacent unitBoundaryCells voronoiEdges mem_voronoiEdges_iff pair_mem_voronoiEdges_iff)
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (siteGraph Neighbor)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
  (Edge edgeOfAdjacent touch touch_iff faceBoundary faceBoundary_linearIndependent)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
  (edgeCoefficient edgeCoefficient_eq_filter touching_faces_card_le_two)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 0: Shared `ZMod 2` Core-Boundary Telescoping Helpers -/

private theorem ffc_zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact (h rfl).elim

private theorem ffc_zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

private theorem ffc_exists_face_of_interior (D : RadialStrictVoronoiCover 30 radius)
    {v : Fin D.m} (hv : v ∈ D.interiorSites) : ∃ f : D.Face, v ∈ f.val := by
  have h4 := interior_degree_ge_four D hv
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (neighbors D.center v).card by omega)
  have hadj := mem_neighbors.mp hw
  obtain ⟨f, hf1, hf2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
  rcases ((edgeOfAdjacent hadj).mem_iff v).mp (by simp [edgeOfAdjacent]) with h | h
  · exact ⟨f, h ▸ hf1⟩
  · exact ⟨f, h ▸ hf2⟩

private theorem ffc_deep_site_forces_three_inside (D : RadialStrictVoronoiCover 30 radius)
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
      obtain ⟨g, hzg, hwg⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj)
      have hz_in : z ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff z).mp (by simp [edgeOfAdjacent]) with hs | hd
        · exact hs ▸ hzg
        · exact hd ▸ hwg
      have hw_in : w ∈ g.val := by
        rcases ((edgeOfAdjacent hadj).mem_iff w).mp (by simp [edgeOfAdjacent]) with hs | hd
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

/-- Universal `ZMod 2` core-boundary telescoping into 3-edge caps calling the
public `Frontend.OverflowBounds.three_edge_cap_excluded_of_cover`. -/
private theorem ffc_deep_core_telescoping (D : RadialStrictVoronoiCover 30 radius)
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
    · have hb2' : VoronoiAdjacent D.center e.2 (D.boundary.owner (bIdx e.1)) := hbk ▸ hb2
      have hne_ob1 : D.boundary.owner (bIdx e.1) ≠ e.1 := hb1.1.symm
      have hne_ob2 : D.boundary.owner (bIdx e.1) ≠ e.2 := hb2'.1.symm
      obtain ⟨fe, hfeVal⟩ := three_cycle_is_face D hb1.symm hadjE hb2'
      have hf0_ne : f0 ≠ fe := by
        intro hEq; obtain ⟨z0, hz0D, hz0f⟩ := hf0_deep
        rw [hEq, hfeVal] at hz0f; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0f
        rcases hz0f with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (D.boundary.owner_boundary _) hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1 hz0D
        · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2 hz0D
      refine ⟨{fe}, by simp [hf0_ne], fun E _ => ?_,
        fun g hg => Or.inl ⟨hbk, (Finset.mem_singleton.mp hg) ▸ hfeVal⟩⟩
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
        · exact hne_ob1 (hbk ▸ h')
        · exact hne_ob2 (hbk ▸ h')
      have he1_ne_2 : edgeOfAdjacent hb1 ≠ edgeOfAdjacent hb2 := by
        intro h
        have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset (Fin D.m)) =
            {e.2, D.boundary.owner (bIdx e.2)} := congrArg Subtype.val h
        have hm : e.1 ∈ ({e.2, D.boundary.owner (bIdx e.2)} : Finset (Fin D.m)) := by rw [← hval]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h'
        · exact h12_ne h'
        · exact hne_ob1 (hbk ▸ h'.symm)
      have htouch_iff : touch fe E ↔
          E = edgeOfAdjacent hadjE ∨ E = edgeOfAdjacent hb1 ∨ E = edgeOfAdjacent hb2 := by
        constructor
        · intro ht
          have h1 : E.src ∈ fe.val := ht (by rw [E.val_eq]; simp)
          have h2 : E.dst ∈ fe.val := ht (by rw [E.val_eq]; simp)
          rw [hfeVal] at h1 h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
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
          · unfold touch; rw [hfeVal]; intro z hz
            simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          · unfold touch; rw [hfeVal]; intro z hz
            simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
          · unfold touch; rw [hfeVal, hbk]; intro z hz
            simp only [edgeOfAdjacent, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      unfold faceBoundary edgeAtom
      simp only [htouch_iff]
      by_cases h1 : E = edgeOfAdjacent hadjE
      · rw [h1]; simp [he12_ne_1, he12_ne_2]
      · by_cases h2 : E = edgeOfAdjacent hb1
        · rw [h2]; simp [he12_ne_1.symm, he1_ne_2]
        · by_cases h3 : E = edgeOfAdjacent hb2
          · rw [h3]; simp [he12_ne_2.symm, he1_ne_2.symm]
          · simp [h1, h2, h3]
    · let m := ((bIdx e.2).val + D.B - (bIdx e.1).val) % D.B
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
              apply ffc_zmod2_eq_zero_of_ne_one; intro hc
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
          have hval : ({e.1, D.boundary.owner (bIdx e.1)} : Finset (Fin D.m)) =
              {e.2, D.boundary.owner (bIdx e.2)} := congrArg Subtype.val h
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
  let capOf (e : Fin D.m × Fin D.m) : Finset D.Face :=
    if he : e ∈ dQ then (hCap_ex e he).choose else ∅
  let F : D.Face → ZMod 2 := fun f =>
    faceIndicator D Q f + ∑ e ∈ dQ, faceIndicator D (capOf e) f
  let T : Finset D.Face := Finset.univ.filter (fun f => F f ≠ 0)
  have hF_eq_ind : F = faceIndicator D T := by
    funext f; simp only [faceIndicator, T, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : F f = 0
    · simp [h0]
    · rw [ite_eq_left h0]; exact ffc_zmod2_eq_one_of_ne_zero h0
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
      · obtain ⟨f, _, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp huv).1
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
              ffc_zmod2_eq_zero_of_ne_one fun hc => by rcases hiff.mp hc with h | h; exact h1 h; exact h2 h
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

/-! ## Section 1: Unconditional All-`d` `DeepGraphConnected D` on `D.m = 30` -/

/-- **Unconditional All-`d` Deep-Graph Connectivity (`D.m = 30`)**:
on EVERY `m = 30` prepared strict competitor `D` (`ResidualTarget D`), the induced
subgraph on `DeepSites D` is connected (`DeepGraphConnected D`), with no side
hypotheses across all `d ≥ 1`. -/
theorem deepGraphConnected_of_m30 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    DeepGraphConnected D := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hnotReach
  let Reach : Fin D.m → Fin D.m → Prop :=
    Relation.ReflTransGen (fun a b => a ∈ DeepSites D ∧ b ∈ DeepSites D ∧ VoronoiAdjacent D.center a b)
  let C₁ : Finset (Fin D.m) := (DeepSites D).filter (fun z => Reach z₁ z)
  have hz₁C₁ : z₁ ∈ C₁ := Finset.mem_filter.mpr ⟨hz₁, Relation.ReflTransGen.refl⟩
  have hz₂NotC₁ : z₂ ∉ C₁ := fun h => hnotReach (Finset.mem_filter.mp h).2
  let Q : Finset D.Face := Finset.univ.filter (fun f => ∃ z ∈ C₁, z ∈ f.val)
  obtain ⟨f0, hz₁f0⟩ := ffc_exists_face_of_interior D (DeepSites_subset_interior D hz₁)
  obtain ⟨g0, hz₂g0⟩ := ffc_exists_face_of_interior D (DeepSites_subset_interior D hz₂)
  have hf0Q : f0 ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ f0, z₁, hz₁C₁, hz₁f0⟩
  have hg0NotQ : g0 ∉ Q := by
    intro hgQ
    obtain ⟨z, hzC₁, hzg0⟩ := (Finset.mem_filter.mp hgQ).2
    have hne : z ≠ z₂ := fun h => hz₂NotC₁ (h ▸ hzC₁)
    have hadj : VoronoiAdjacent D.center z z₂ := adjacent_of_face D g0 hne hzg0 hz₂g0
    exact hnotReach ((Finset.mem_filter.mp hzC₁).2.tail ⟨(Finset.mem_filter.mp hzC₁).1, hz₂, hadj⟩)
  have hQ_shell : ∀ e ∈ directedBoundaryOf D Q, e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D := by
    intro e he
    obtain ⟨f, hfQ, hfd⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, _, hx, hy, hxy, _, _, _⟩ := directed_edge_owners D.normalizedCover f hfd
    obtain ⟨z, hzC₁, hzf⟩ := (Finset.mem_filter.mp hfQ).2
    have hzD : z ∈ DeepSites D := (Finset.mem_filter.mp hzC₁).1
    have hnotC₁ : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∉ C₁ := by
      intro w hw hwC₁
      have hwInt : w ∈ D.interiorSites := DeepSites_subset_interior D (Finset.mem_filter.mp hwC₁).1
      have h2nd : ∃ f' : D.Face, f' ≠ f ∧ e.1 ∈ f'.val ∧ e.2 ∈ f'.val := by
        rcases hw with h1 | h2
        · exact interior_edge_second_face_of_mem D (h1 ▸ hwInt) f hx hy hxy
        · obtain ⟨f', hne', h2', h1'⟩ :=
            interior_edge_second_face_of_mem D (h2 ▸ hwInt) f hy hx hxy.symm
          exact ⟨f', hne', h1', h2'⟩
      obtain ⟨f', hf'ne, hx', hy'⟩ := h2nd
      have hf'Q : f' ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f', w, hwC₁, by rcases hw with h | h; exact h ▸ hx'; exact h ▸ hy'⟩
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f')
        (positiveTriangle_valid D.normalizedCover f') e.1 e.2).mpr
        ⟨hxy, (positiveTriangle_vertices f').symm ▸ hx', (positiveTriangle_vertices f').symm ▸ hy'⟩
      rcases hor with hfg | hrev
      · exact hf'ne (directed_edge_unique D.normalizedCover f' f e hfg hfd)
      · exact (Finset.mem_filter.mp he).2 (Finset.mem_biUnion.mpr ⟨f', hf'Q, hrev⟩)
    have hsh : ∀ w : Fin D.m, (w = e.1 ∨ w = e.2) → w ∈ f.val → w ∈ ShellSites D := by
      intro w hw hwf
      have hwNotC₁ := hnotC₁ w hw
      have hne : z ≠ w := fun h => hwNotC₁ (h ▸ hzC₁)
      have hadj : VoronoiAdjacent D.center z w := adjacent_of_face D f hne hzf hwf
      have hwInt : w ∈ D.interiorSites := deep_neighbor_mem_interior D hzD hadj
      rcases site_trichotomy D w with hb | hsh | hd
      · exact ((mem_interiorSites_iff D w).mp hwInt hb).elim
      · exact hsh
      · exfalso; apply hwNotC₁
        exact Finset.mem_filter.mpr ⟨hd, (Finset.mem_filter.mp hzC₁).2.tail ⟨hzD, hd, hadj⟩⟩
    exact ⟨hsh e.1 (Or.inl rfl) hx, hsh e.2 (Or.inr rfl) hy⟩
  obtain ⟨e, he, k1, _, _, _, hcase⟩ :=
    ffc_deep_core_telescoping D hT hm30 Q f0 hf0Q ⟨z₁, hz₁, hz₁f0⟩ hQ_shell g0 hg0NotQ
  have hsh1 := (hQ_shell e he).1
  have hsh2 := (hQ_shell e he).2
  have hxNotD : e.1 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh1
  have hyNotD : e.2 ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsh2
  rcases hcase with ⟨_, hg0Val⟩ | ⟨_, _, _, S, _, hI1, hI2, _, hle2, hside⟩
  · rw [hg0Val] at hz₂g0; simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂g0
    rcases hz₂g0 with h | h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) (h ▸ D.boundary.owner_boundary k1) hz₂
    · exact hxNotD (h ▸ hz₂)
    · exact hyNotD (h ▸ hz₂)
  · rcases hside with ⟨hf0NotS, hg0S⟩ | ⟨hf0S, hg0NotS⟩
    · have h1 := ffc_deep_site_forces_three_inside D hz₂ hz₂g0 hg0S hxNotD hyNotD hI1
      have h2 := ffc_deep_site_forces_three_inside D hz₁ hz₁f0
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f0, hf0NotS⟩) hxNotD hyNotD hI2
      rcases hle2 with h | h
      · exact absurd (Nat.le_trans h1 h) (by decide)
      · exact absurd (Nat.le_trans h2 h) (by decide)
    · have h1 := ffc_deep_site_forces_three_inside D hz₁ hz₁f0 hf0S hxNotD hyNotD hI1
      have h2 := ffc_deep_site_forces_three_inside D hz₂ hz₂g0 hg0NotS hxNotD hyNotD hI2
      rcases hle2 with h | h
      · exact absurd (Nat.le_trans h1 h) (by decide)
      · exact absurd (Nat.le_trans h2 h) (by decide)

/-- Direct `FlowDuality.ExclusionBridge` discharge of `hMultiDeep: 3 ≤ deepCount D → DeepGraphConnected D`
on every `m = 30` competitor `D`. -/
theorem m30_multiDeep_deepGraphConnected_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) :
    3 ≤ deepCount D → DeepGraphConnected D :=
  fun _ => deepGraphConnected_of_m30 D hT hm30

/-! ## Section 2: Clean-Boundary Tip Fan-Degree Positivity & Ear-on-Tip Characterization -/

private lemma ownerStep_cyclic_diff {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k0 k1 : Fin D.B) :
    let m := (k1.val + D.B - k0.val) % D.B
    m < D.B ∧ ownerStep D m k0 = k1 := by
  refine ⟨Nat.mod_lt _ D.boundary.count_pos, ?_⟩
  apply Fin.ext; rw [ownerStep_val]
  have h0 := k0.isLt; have h1 := k1.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show k0.val + (k1.val + D.B - k0.val) = k1.val + D.B by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt h1]

/-- **Exact Structural Characterization of Zero-Fan Single-Pocket Sites (`m = 30`)**:
on EVERY `m = 30` cover `D` (`ResidualTarget D`), ANY single pure-shell pocket site
`s ∈ singlePocketSites D` with `fanDegree D s = 0` MUST sit directly behind a
non-consecutive `OO`-chord face `{s, O_{k₁}, O_{k₂}}` (`VoronoiAdjacent O_{k₁} O_{k₂}`).
Consequently:
- on every clean boundary (`oooBoundaryEdges D = ∅`), NO such site can exist;
- on a nonclean boundary, such a site forces `0 < (oooBoundaryEdges D).card`
  and `1 ≤ singleEarCount D + quadCapCount D` (ear-on-tip configuration). -/
theorem zeroFan_singlePocket_forces_ooo_chord_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    {s : Fin D.m} (hs : s ∈ singlePocketSites D) (hfan0 : fanDegree D s = 0) :
    ∃ (k₁ k₂ : Fin D.B) (f : D.Face),
      k₁ ≠ k₂ ∧ k₂ ≠ D.boundary.next k₁ ∧ k₁ ≠ D.boundary.next k₂ ∧
      VoronoiAdjacent D.center (D.boundary.owner k₁) (D.boundary.owner k₂) ∧
      f.val = {s, D.boundary.owner k₁, D.boundary.owner k₂} := by
  have hsPure : s ∈ pureShellSites D := (Finset.mem_filter.mp hs).1
  have hsSh : s ∈ ShellSites D := (Finset.mem_filter.mp hsPure).1
  have hsInt : s ∈ D.interiorSites := ShellSites_subset_interior D hsSh
  have hsNotB : s ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D s).mp hsInt
  have hIntNbr_ds : ∀ u : Fin D.m, VoronoiAdjacent D.center s u → u ∈ D.interiorSites →
      u ∈ deepShellSites D := by
    intro u hadj huInt
    have huSh : u ∈ ShellSites D := by
      rcases site_trichotomy D u with hb | hsh | hd
      · exact ((mem_interiorSites_iff D u).mp huInt hb).elim
      · exact hsh
      · exact ((Finset.mem_filter.mp hsPure).2 u hd hadj).elim
    refine Finset.mem_filter.mpr ⟨huSh, ?_⟩
    by_contra hnd; push Not at hnd
    exact (Finset.mem_filter.mp hs).2 u (Finset.mem_filter.mpr ⟨huSh, hnd⟩) hadj
  let k := (neighbors D.center s).card
  have hk4 : 4 ≤ k := interior_degree_ge_four D hsInt
  obtain ⟨nbr, F, hcyc⟩ := exists_cycle D.normalizedCover hsNotB (k := k) rfl
  have hverts (i : Fin k) :
      (F i).val.val = {s, (nbr i).val, (nbr (finRotate k i)).val} := by
    rw [(hcyc i).2,
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar.step
        D.normalizedCover hsNotB (nbr i)).complete_faces, (hcyc i).1]
  have hnbr_inj : Function.Injective nbr := by
    intro i j hij; apply F.injective; rw [(hcyc i).2, (hcyc j).2, hij]
  have hnbr_surj : Function.Surjective nbr := by
    have hcard : Fintype.card (Neighbor D.center s) = k := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => mem_neighbors.symm)),
        Fintype.card_coe]
    exact ((Fintype.bijective_iff_injective_and_card nbr).mpr
      ⟨hnbr_inj, by rw [Fintype.card_fin, hcard]⟩).2
  have hrot_ne (i : Fin k) : i ≠ finRotate k i := by
    intro h; have hv := congrArg Fin.val h; rw [finRotate_val] at hv
    by_cases hlt : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
  have hrot_symm_ne (i : Fin k) : (finRotate k).symm i ≠ finRotate k i := by
    intro h
    have hv := congrArg Fin.val (show i = finRotate k (finRotate k i) by
      have := congrArg (finRotate k) h; rwa [Equiv.apply_symm_apply] at this)
    rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at hv
    have hi := i.isLt
    by_cases h1 : i.val + 2 < k
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hsub : (i.val + 2) % k = i.val + 2 - k := by
        rw [← Nat.mod_eq_of_lt (show i.val + 2 - k < k by omega),
          ← Nat.add_mod_right (i.val + 2 - k) k, show i.val + 2 - k + k = i.val + 2 by omega]
      rw [hsub] at hv; omega
  have hrot2_ne (i : Fin k) : i ≠ finRotate k (finRotate k i) := by
    intro h; apply hrot_symm_ne i
    have := congrArg (finRotate k).symm h
    rwa [Equiv.symm_apply_apply] at this
  have hrot2_ne_prev (i : Fin k) : (finRotate k).symm i ≠ finRotate k (finRotate k i) := by
    intro h
    have h3 : i = finRotate k (finRotate k (finRotate k i)) := by
      have := congrArg (finRotate k) h; rwa [Equiv.apply_symm_apply] at this
    have hv := congrArg Fin.val h3
    rw [finRotate_val, finRotate_val, finRotate_val, Nat.mod_add_mod, Nat.add_assoc, Nat.mod_add_mod] at hv
    have hi := i.isLt
    by_cases hlt : i.val + 3 < k
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (i.val + 3) % k = i.val + 3 - k := by
        rw [← Nat.mod_eq_of_lt (show i.val + 3 - k < k by omega),
          ← Nat.add_mod_right (i.val + 3 - k) k, show i.val + 3 - k + k = i.val + 3 by omega]
      rw [hsub] at hv; omega
  -- Case split: are any two consecutive link neighbors of `s` BOTH boundary sites?
  by_cases hConsec : ∃ i : Fin k,
      (nbr i).val ∈ BoundarySites D ∧ (nbr (finRotate k i)).val ∈ BoundarySites D
  · obtain ⟨i, hb1, hb2⟩ := hConsec
    obtain ⟨k₁, hk₁⟩ := (mem_BoundarySites_iff D _).mp hb1
    obtain ⟨k₂, hk₂⟩ := (mem_BoundarySites_iff D _).mp hb2
    have hne12 : (nbr i).val ≠ (nbr (finRotate k i)).val := fun h =>
      hrot_ne i (hnbr_inj (Subtype.ext h))
    have hk_ne : k₁ ≠ k₂ := fun h => hne12 (by rw [← hk₁, ← hk₂, h])
    have hfVal : (F i).val.val = {s, D.boundary.owner k₁, D.boundary.owner k₂} := by
      rw [hverts i, ← hk₁, ← hk₂]
    have hadj12 : VoronoiAdjacent D.center (D.boundary.owner k₁) (D.boundary.owner k₂) :=
      adjacent_of_face D (F i).val (D.owner_injective.ne hk_ne)
        (by rw [hfVal]; simp) (by rw [hfVal]; simp)
    have hfan_not_next : ∀ (a b : Fin D.B), b = D.boundary.next a →
        D.boundary.owner a ∈ (F i).val.val → D.boundary.owner b ∈ (F i).val.val → False := by
      intro a b hab ha hb
      have hfeq : (F i).val = boundaryEdgeFace D a :=
        boundaryEdgeFace_unique D a ha (hab ▸ hb)
      have hsF : s ∈ (boundaryEdgeFace D a).val := by rw [← hfeq, hfVal]; simp
      have hne_a : s ≠ D.boundary.owner a := fun h =>
        hsNotB (h ▸ D.boundary.owner_boundary a)
      have hne_b : s ≠ D.boundary.owner (D.boundary.next a) := fun h =>
        hsNotB (h ▸ D.boundary.owner_boundary _)
      have hapex : boundaryEdgeApex D a = s := by
        have hval := boundaryEdgeFace_val D a
        rw [hval] at hsF; simp only [Finset.mem_insert, Finset.mem_singleton] at hsF
        rcases hsF with h | h | h
        · exact (hne_a h).elim
        · exact (hne_b h).elim
        · exact h.symm
      have hmem : a ∈ shellBoundaryEdges D s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hapex⟩
      have hpos : 0 < fanDegree D s := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    refine ⟨k₁, k₂, (F i).val, hk_ne,
      fun h => hfan_not_next k₁ k₂ h (by rw [hfVal]; simp) (by rw [hfVal]; simp),
      fun h => hfan_not_next k₂ k₁ h (by rw [hfVal]; simp) (by rw [hfVal]; simp),
      hadj12, hfVal⟩
  · -- NO two consecutive link neighbors of `s` are both boundary sites -> contradiction.
    exfalso
    push Not at hConsec
    obtain ⟨_, o0, ho0B, hs_o0⟩ := (mem_ShellSites_iff D s).mp hsSh
    obtain ⟨k0, rfl⟩ := (mem_BoundarySites_iff D o0).mp ho0B
    obtain ⟨i0, hi0⟩ := hnbr_surj ⟨D.boundary.owner k0, hs_o0⟩
    have hi0_val : (nbr i0).val = D.boundary.owner k0 := congrArg Subtype.val hi0
    have hi0_bnd : (nbr i0).val ∈ BoundarySites D := hi0_val ▸ D.boundary.owner_boundary k0
    let i1 := finRotate k i0
    let ip := (finRotate k).symm i0
    let i2 := finRotate k i1
    have hu1_notB : (nbr i1).val ∉ BoundarySites D := hConsec i0 hi0_bnd
    have hup_notB : (nbr ip).val ∉ BoundarySites D := fun hb =>
      hConsec ip hb (by dsimp [ip]; rwa [Equiv.apply_symm_apply])
    have hu1_int : (nbr i1).val ∈ D.interiorSites := (mem_interiorSites_iff D _).mpr hu1_notB
    have hup_int : (nbr ip).val ∈ D.interiorSites := (mem_interiorSites_iff D _).mpr hup_notB
    have hu1_ds : (nbr i1).val ∈ deepShellSites D := hIntNbr_ds _ (nbr i1).property hu1_int
    have hup_ds : (nbr ip).val ∈ deepShellSites D := hIntNbr_ds _ (nbr ip).property hup_int
    -- The two faces `fR = F i0` and `fL = F ip` are the UNIQUE 2 faces touching `{s, O_{k0}}`.
    let fR : D.Face := (F i0).val
    let fL : D.Face := (F ip).val
    have hfR_val : fR.val = {s, D.boundary.owner k0, (nbr i1).val} := by
      dsimp [fR]; rw [hverts i0, hi0_val]
    have hfL_val : fL.val = {s, (nbr ip).val, D.boundary.owner k0} := by
      dsimp [fL]; rw [hverts ip]; dsimp [ip]; rw [Equiv.apply_symm_apply, hi0_val]
    have hfRL_ne : fR ≠ fL := by
      intro h
      have hi_eq : i0 = ip := F.injective (Subtype.ext h)
      exact hrot_ne ip (by dsimp [ip]; rw [Equiv.apply_symm_apply]; exact hi_eq.symm)
    have htouch_pair : ∀ (g : D.Face), touch g (edgeOfAdjacent hs_o0) ↔
        s ∈ g.val ∧ D.boundary.owner k0 ∈ g.val := fun g => by
      change ({s, D.boundary.owner k0} : Finset (Fin D.m)) ⊆ g.val ↔ _
      simp [Finset.insert_subset_iff]
    have htouch_so : ∀ f : D.Face, touch f (edgeOfAdjacent hs_o0) ↔ f = fR ∨ f = fL := by
      intro f
      constructor
      · intro ht
        have hsub : ({fR, fL} : Finset D.Face) ⊆
            Finset.univ.filter (fun g => touch g (edgeOfAdjacent hs_o0)) := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htouch_pair g).mpr ?_⟩
          rcases hg with rfl | rfl
          · rw [hfR_val]; simp
          · rw [hfL_val]; simp
        have hle2 := touching_faces_card_le_two D.normalizedCover (edgeOfAdjacent hs_o0)
        have heq : Finset.univ.filter (fun g => touch g (edgeOfAdjacent hs_o0)) = {fR, fL} :=
          (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hfRL_ne]; exact hle2)).symm
        have hfMem : f ∈ ({fR, fL} : Finset D.Face) := by
          rw [← heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hfMem
      · rintro (rfl | rfl)
        · exact (htouch_pair fR).mpr (by rw [hfR_val]; simp)
        · exact (htouch_pair fL).mpr (by rw [hfL_val]; simp)
    -- Split on whether `nbr i2` is a boundary site (Subcase 2a: 2-edge bridge) or interior (Subcase 2b: 3-edge chain).
    by_cases hi2_bnd : (nbr i2).val ∈ BoundarySites D
    · -- Subcase 2a: `O_{k0} — s — O_{k1}` is a 2-edge bridge.
      obtain ⟨k1, hk1⟩ := (mem_BoundarySites_iff D _).mp hi2_bnd
      have hk_ne : k0 ≠ k1 := fun h => hrot2_ne i0 (hnbr_inj (Subtype.ext (by rw [hi0_val, ← hk1, h])))
      have hadj_s1 : VoronoiAdjacent D.center s (D.boundary.owner k1) := hk1.symm ▸ (nbr i2).property
      have hdiff := ownerStep_cyclic_diff D k0 k1
      set m := (k1.val + D.B - k0.val) % D.B
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        have hstep := hdiff.2; rw [hm0] at hstep; exact hk_ne hstep
      have hadj_m : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D m k0)) :=
        hdiff.2.symm ▸ hadj_s1
      have hsp := bridge_short_span_le D hT k0 hdiff.1 hs_o0.symm hadj_m
      have hBridge_contra : ∀ (S : Finset D.Face),
          let I := (D.interiorSites.erase s).filter (fun v => ∃ f ∈ S, v ∈ f.val)
          (∀ v ∈ I, ∀ f : D.Face, v ∈ f.val → f ∈ S) →
          I.card ≤ 1 →
          edgeCoefficient (faceIndicator D S) (edgeOfAdjacent hs_o0) = 1 → False := by
        intro S I hIcl hIle1 hcoeff1
        have hcard1 : (S.filter (fun g => touch g (edgeOfAdjacent hs_o0))).card = 1 := by
          have h := (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hs_o0)
            hs_o0.1 rfl).2.1.mp hcoeff1
          convert h using 2
        have hsplit : (fR ∈ S ∧ fL ∉ S) ∨ (fL ∈ S ∧ fR ∉ S) := by
          by_cases h1 : fR ∈ S <;> by_cases h2 : fL ∈ S
          · have hsub : ({fR, fL} : Finset D.Face) ⊆ S.filter (fun g => touch g (edgeOfAdjacent hs_o0)) := by
              intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
              refine Finset.mem_filter.mpr ⟨?_, (htouch_so g).mpr hg⟩
              rcases hg with rfl | rfl <;> assumption
            have h2c := Finset.card_le_card hsub
            rw [Finset.card_pair hfRL_ne, hcard1] at h2c; omega
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · obtain ⟨g, hg⟩ := Finset.card_pos.mp
              (show 0 < (S.filter (fun g => touch g (edgeOfAdjacent hs_o0))).card by omega)
            obtain ⟨hgS, hgT⟩ := Finset.mem_filter.mp hg
            rcases (htouch_so g).mp hgT with rfl | rfl
            · exact (h1 hgS).elim
            · exact (h2 hgS).elim
        have hds_contra : ∀ (u : Fin D.m) (f : D.Face), u ∈ deepShellSites D → u ∈ f.val → f ∈ S →
            u ≠ s → False := by
          intro u f huDS huf hfS hus
          have huInt : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1
          have huI : u ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hus, huInt⟩, f, hfS, huf⟩
          obtain ⟨_, z, hzD, hadj_uz⟩ := Finset.mem_filter.mp huDS
          obtain ⟨g, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj_uz)
          have hug : u ∈ g.val := by
            rcases ((edgeOfAdjacent hadj_uz).mem_iff u).mp (by simp [edgeOfAdjacent]) with h | h
            · exact h ▸ h1
            · exact h ▸ h2
          have hzg : z ∈ g.val := by
            rcases ((edgeOfAdjacent hadj_uz).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h
            · exact h ▸ h1
            · exact h ▸ h2
          have hgS : g ∈ S := hIcl u huI g hug
          have hzs : z ≠ s := fun h => Finset.disjoint_left.mp (disjoint_shell_deep D) hsSh (h ▸ hzD)
          have hzI : z ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hzs, DeepSites_subset_interior D hzD⟩, g, hgS, hzg⟩
          have hsub : ({u, z} : Finset (Fin D.m)) ⊆ I := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hadj_uz.1] at h2; omega
        rcases hsplit with ⟨hfRS, _⟩ | ⟨hfLS, _⟩
        · exact hds_contra (nbr i1).val fR hu1_ds (by rw [hfR_val]; simp) hfRS (nbr i1).property.1.symm
        · exact hds_contra (nbr ip).val fL hup_ds (by rw [hfL_val]; simp) hfLS (nbr ip).property.1.symm
      by_cases hm_short : m ≤ D.B - m
      · have hm12 : m + 12 ≤ D.B := by omega
        obtain ⟨S, _, hIcl, _, _, _, _, _, hIle1, _, _, hCoeff⟩ :=
          bridge_insideSites_card_le_one D hT k0 hm1 hm12 hsInt hs_o0.symm hadj_m
        have heq1 : edgeOfAdjacent hs_o0 = edgeOfAdjacent hs_o0.symm := Subtype.ext (Finset.pair_comm _ _)
        exact hBridge_contra S hIcl hIle1 (by rw [heq1, hCoeff]; simp)
      · let m' := D.B - m
        have hm'1 : 1 ≤ m' := by omega
        have hm'12 : m' + 12 ≤ D.B := by omega
        have hstep_back : ownerStep D m' k1 = k0 := by
          rw [← hdiff.2, ownerStep_add, show m + m' = D.B by omega]
          apply Fin.ext; rw [ownerStep_val, Nat.add_mod_right, Nat.mod_eq_of_lt k0.isLt]
        have hadj_back : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D m' k1)) :=
          hstep_back.symm ▸ hs_o0
        obtain ⟨S, _, hIcl, _, _, _, _, _, hIle1, _, _, hCoeff⟩ :=
          bridge_insideSites_card_le_one D hT k1 hm'1 hm'12 hsInt hadj_s1.symm hadj_back
        have heq2 : edgeOfAdjacent hs_o0 = edgeOfAdjacent hadj_back := by
          apply Subtype.ext; change ({s, D.boundary.owner k0} : Finset _) =
            {s, D.boundary.owner (ownerStep D m' k1)}; rw [hstep_back]
        exact hBridge_contra S hIcl hIle1 (by rw [heq2, hCoeff]; simp)
    · -- Subcase 2b: `w = nbr i2 ∈ deepShellSites D`, so `O_{k0} — s — w — O_{k1}` is a 3-edge chain.
      set w := (nbr i2).val with hw_def
      have hw_notB : w ∉ BoundarySites D := hi2_bnd
      have hw_int : w ∈ D.interiorSites := (mem_interiorSites_iff D w).mpr hw_notB
      have hw_adj : VoronoiAdjacent D.center s w := (nbr i2).property
      have hw_ds : w ∈ deepShellSites D := hIntNbr_ds w hw_adj hw_int
      have hw_sh : w ∈ ShellSites D := (Finset.mem_filter.mp hw_ds).1
      obtain ⟨_, o1, ho1B, hadj_wo1⟩ := (mem_ShellSites_iff D w).mp hw_sh
      obtain ⟨k1, rfl⟩ := (mem_BoundarySites_iff D o1).mp ho1B
      have hk_ne : k0 ≠ k1 := by
        intro hEq; subst hEq
        obtain ⟨fw, hfwVal⟩ := three_cycle_is_face D hs_o0.symm hw_adj hadj_wo1
        have hfw_t : touch fw (edgeOfAdjacent hs_o0) :=
          (htouch_pair fw).mpr (by rw [hfwVal]; simp)
        rcases (htouch_so fw).mp hfw_t with hEqR | hEqL
        · have hwMem : w ∈ fR.val := by rw [← hEqR, hfwVal]; simp
          rw [hfR_val] at hwMem; simp only [Finset.mem_insert, Finset.mem_singleton] at hwMem
          rcases hwMem with h1 | h2 | h3
          · exact hw_adj.1 h1.symm
          · exact hw_notB (h2 ▸ D.boundary.owner_boundary k0)
          · exact hrot_ne i1 (hnbr_inj (Subtype.ext (hw_def.symm.trans h3))).symm
        · have hwMem : w ∈ fL.val := by rw [← hEqL, hfwVal]; simp
          rw [hfL_val] at hwMem; simp only [Finset.mem_insert, Finset.mem_singleton] at hwMem
          rcases hwMem with h1 | h2 | h3
          · exact hw_adj.1 h1.symm
          · exact hrot2_ne_prev i0 (hnbr_inj (Subtype.ext (hw_def.symm.trans h2))).symm
          · exact hw_notB (h3 ▸ D.boundary.owner_boundary k0)
      have hdiff := ownerStep_cyclic_diff D k0 k1
      set m := (k1.val + D.B - k0.val) % D.B
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        have hstep := hdiff.2; rw [hm0] at hstep; exact hk_ne hstep
      have hadj3 : VoronoiAdjacent D.center w (D.boundary.owner (ownerStep D m k0)) :=
        hdiff.2.symm ▸ hadj_wo1
      obtain ⟨S, hI1, hI2, _, hle2, hCoeff⟩ := three_edge_cap_excluded_of_cover D hT hm30 k0 hm1 hdiff.1
        hsInt hw_int hw_adj.1 hs_o0.symm hw_adj hadj3
      have hcoeff1 : edgeCoefficient (faceIndicator D S) (edgeOfAdjacent hs_o0) = 1 := by
        have heq1 : edgeOfAdjacent hs_o0 = edgeOfAdjacent hs_o0.symm := Subtype.ext (Finset.pair_comm _ _)
        rw [heq1, hCoeff, ite_eq_left (Or.inl rfl)]
      have hcard1 : (S.filter (fun g => touch g (edgeOfAdjacent hs_o0))).card = 1 := by
        have h := (edgeCoefficient_faceIndicator_iff D S (edgeOfAdjacent hs_o0)
          hs_o0.1 rfl).2.1.mp hcoeff1
        convert h using 2
      have hsplit : (fR ∈ S ∧ fL ∈ Finset.univ \ S) ∨ (fL ∈ S ∧ fR ∈ Finset.univ \ S) := by
        by_cases h1 : fR ∈ S <;> by_cases h2 : fL ∈ S
        · have hsub : ({fR, fL} : Finset D.Face) ⊆ S.filter (fun g => touch g (edgeOfAdjacent hs_o0)) := by
            intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
            refine Finset.mem_filter.mpr ⟨?_, (htouch_so g).mpr hg⟩
            rcases hg with rfl | rfl <;> assumption
          have h2c := Finset.card_le_card hsub
          rw [Finset.card_pair hfRL_ne, hcard1] at h2c; omega
        · exact Or.inl ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
        · exact Or.inr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩
        · obtain ⟨g, hg⟩ := Finset.card_pos.mp
            (show 0 < (S.filter (fun g => touch g (edgeOfAdjacent hs_o0))).card by omega)
          obtain ⟨hgS, hgT⟩ := Finset.mem_filter.mp hg
          rcases (htouch_so g).mp hgT with rfl | rfl
          · exact (h1 hgS).elim
          · exact (h2 hgS).elim
      have hsNotD : s ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hsSh
      have hwNotD : w ∉ DeepSites D := Finset.disjoint_left.mp (disjoint_shell_deep D) hw_sh
      have hds_forces3 : ∀ (A : Finset D.Face) (u : Fin D.m) (f : D.Face),
          (∀ v ∈ enclosedInterior D s w A, ∀ g : D.Face, v ∈ g.val → g ∈ A) →
          u ∈ deepShellSites D → u ∈ f.val → f ∈ A → u ≠ s → u ≠ w →
          3 ≤ (enclosedInterior D s w A).card := by
        intro A u f hAcl huDS huf hfA hus huw
        have huInt : u ∈ D.interiorSites := ShellSites_subset_interior D (Finset.mem_filter.mp huDS).1
        have huI : u ∈ enclosedInterior D s w A := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨huInt, by simp [hus, huw]⟩, f, hfA, huf⟩
        obtain ⟨_, z, hzD, hadj_uz⟩ := Finset.mem_filter.mp huDS
        obtain ⟨g, h1, h2⟩ := edge_has_face D.normalizedCover D.rho_half (edgeOfAdjacent hadj_uz)
        have hug : u ∈ g.val := by
          rcases ((edgeOfAdjacent hadj_uz).mem_iff u).mp (by simp [edgeOfAdjacent]) with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        have hzg : z ∈ g.val := by
          rcases ((edgeOfAdjacent hadj_uz).mem_iff z).mp (by simp [edgeOfAdjacent]) with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact ffc_deep_site_forces_three_inside D hzD hzg (hAcl u huI g hug) hsNotD hwNotD hAcl
      have hu1_ne_w : (nbr i1).val ≠ w := fun h => hrot_ne i1 (hnbr_inj (Subtype.ext (h.trans hw_def)))
      have hup_ne_w : (nbr ip).val ≠ w := fun h => hrot2_ne_prev i0 (hnbr_inj (Subtype.ext (h.trans hw_def)))
      rcases hsplit with ⟨hfRS, hfLOut⟩ | ⟨hfLS, hfROut⟩
      · have h31 := hds_forces3 S (nbr i1).val fR hI1 hu1_ds (by rw [hfR_val]; simp) hfRS
          (nbr i1).property.1.symm hu1_ne_w
        have h32 := hds_forces3 (Finset.univ \ S) (nbr ip).val fL hI2 hup_ds (by rw [hfL_val]; simp) hfLOut
          (nbr ip).property.1.symm hup_ne_w
        rcases hle2 with h | h
        · exact absurd (Nat.le_trans h31 h) (by decide)
        · exact absurd (Nat.le_trans h32 h) (by decide)
      · have h31 := hds_forces3 S (nbr ip).val fL hI1 hup_ds (by rw [hfL_val]; simp) hfLS
          (nbr ip).property.1.symm hup_ne_w
        have h32 := hds_forces3 (Finset.univ \ S) (nbr i1).val fR hI2 hu1_ds (by rw [hfR_val]; simp) hfROut
          (nbr i1).property.1.symm hu1_ne_w
        rcases hle2 with h | h
        · exact absurd (Nat.le_trans h31 h) (by decide)
        · exact absurd (Nat.le_trans h32 h) (by decide)

/-- **Unconditional Clean-Boundary Tip Fan-Degree Positivity (`hTipPos` for `e₁ = e₂ = 0`)**:
on EVERY `m = 30` cover `D` (`ResidualTarget D`) with `oooBoundaryEdges D = ∅`
(both `.bh` AND `.z` fan regimes!), `0 < singlePocketCount D → 1 ≤ maxTipFanDegree D`. -/
theorem clean_tipFanDegree_pos_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hClean : oooBoundaryEdges D = ∅)
    (hc1 : 0 < singlePocketCount D) :
    1 ≤ maxTipFanDegree D := by
  by_contra hlt
  have hgt0 : maxTipFanDegree D = 0 := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hc1
  have hfan0 : fanDegree D s = 0 := by
    have hle : fanDegree D s ≤ maxTipFanDegree D := Finset.le_sup (f := fanDegree D) hs
    omega
  obtain ⟨k₁, k₂, _, _, hne1, hne2, hadj, _⟩ :=
    zeroFan_singlePocket_forces_ooo_chord_of_cover D hT hm30 hs hfan0
  rcases no_oo_chord_of_clean D hT hClean hadj with h | h
  · exact hne1 h
  · exact hne2 h

/-- **Exact Nonclean Dichotomy for Zero-Fan Single Pockets**:
whenever `0 < singlePocketCount D` and `maxTipFanDegree D = 0` on `D.m = 30`,
there MUST exist at least one `OOO` ear or quad cap (`1 ≤ singleEarCount D + quadCapCount D`). -/
theorem zeroFan_singlePocket_forces_ear_or_quad_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30)
    (hc1 : 0 < singlePocketCount D) (hgt0 : maxTipFanDegree D = 0) :
    1 ≤ singleEarCount D + quadCapCount D := by
  by_contra h0
  have he1 : singleEarCount D = 0 := by omega
  have hq0 : quadCapCount D = 0 := by omega
  have hClean : oooBoundaryEdges D = ∅ := by
    have hcl := cleanSingleEarLayout_of_cover D hT hq0
    rw [hcl.1, Finset.card_eq_zero.mp he1, Finset.biUnion_empty]
  have h1 := clean_tipFanDegree_pos_of_cover D hT hm30 hClean hc1
  omega

/-! ## Section 3A: Analytic Chain Bounds & Pure-Kernel 1D Monotone Bisection Verifier -/

private lemma ffc_triangle_le (a b : Point) : length (vadd a b) ≤ length a + length b := by
  have h1 := length_nonneg a; have h2 := length_nonneg b; have h3 := length_nonneg (vadd a b)
  have hdot : dot a b ≤ length a * length b := by
    have hsq : dot a b ^ 2 ≤ (length a * length b) ^ 2 := by
      rw [mul_pow, length_sq, length_sq]
      have hid : (length a ^ 2) * (length b ^ 2) - dot a b ^ 2 = cross a b ^ 2 := by
        rw [length_sq, length_sq]; dsimp [sqNorm, dot, cross]; ring
      nlinarith [sq_nonneg (cross a b), length_sq a, length_sq b]
    nlinarith [mul_nonneg h1 h2]
  have hsq : length (vadd a b) ^ 2 ≤ (length a + length b) ^ 2 := by
    rw [length_sq]; have hsqa := length_sq a; have hsqb := length_sq b
    have hexp : sqNorm (vadd a b) = sqNorm a + sqNorm b + 2 * dot a b := by
      dsimp [sqNorm, vadd, dot]; ring
    nlinarith
  nlinarith

private lemma ffc_edgeFaceTax_eq {l : ℝ} (hl0 : 0 ≤ l) :
    edgeFaceTax l = A0 - (l / 2 + l * Real.sqrt (4 - l ^ 2) / 4) := by
  unfold edgeFaceTax; rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
  have hfac : 4 * l ^ 2 - (l ^ 2) ^ 2 = l ^ 2 * (4 - l ^ 2) := by ring
  rw [Real.sqrt_sq hl0, hfac, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl0]

private lemma ffc_edgeFaceTax_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    0 ≤ edgeFaceTax l := by
  rw [ffc_edgeFaceTax_eq hl0]
  set s : ℝ := l / 2
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hfac : l / 2 + l * Real.sqrt (4 - l ^ 2) / 4 = s * (1 + c) := by
    have h1 : 4 - l ^ 2 = 4 * (1 - s ^ 2) := by dsimp [s]; ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
  rw [hfac]
  have hcube : (s * (1 + c)) ^ 2 ≤ A0 ^ 2 := by
    rw [mul_pow, show s ^ 2 = 1 - c ^ 2 by linarith]
    have hA0eq : A0 = 3 * Real.sqrt 3 / 4 := by
      unfold A0 DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; rfl
    have hA0sq : A0 ^ 2 = 27 / 16 := by
      rw [hA0eq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hA0sq]
    have hid : (27 / 16 : ℝ) - (1 - c ^ 2) * (1 + c) ^ 2 =
        (c - 1 / 2) ^ 2 * (c ^ 2 + 3 * c + 11 / 4) := by ring
    nlinarith [sq_nonneg (c - 1 / 2), sq_nonneg c]
  have hnn : 0 ≤ s * (1 + c) := by positivity
  nlinarith [A0_pos]

/-- Pure elementary (zero-calculus) proof that `capFn` is antitone on `[3, 4]`. -/
private theorem ffc_capFn_anti_Icc34 {z1 z2 : ℝ}
    (hz1 : 3 ≤ z1) (hz12 : z1 ≤ z2) (hz2 : z2 ≤ 4) :
    capFn z2 ≤ capFn z1 := by
  set s1 := Real.sqrt z1 / 2
  set s2 := Real.sqrt z2 / 2
  set c1 := Real.sqrt (1 - s1 ^ 2)
  set c2 := Real.sqrt (1 - s2 ^ 2)
  have hs1_sq : s1 ^ 2 = z1 / 4 := by dsimp [s1]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hs2_sq : s2 ^ 2 = z2 / 4 := by dsimp [s2]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hs1_nn : 0 ≤ s1 := by dsimp [s1]; positivity
  have hs2_nn : 0 ≤ s2 := by dsimp [s2]; positivity
  have hs12 : s1 ≤ s2 := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hz12) (by norm_num)
  have hc1_nn : 0 ≤ c1 := Real.sqrt_nonneg _
  have hc2_nn : 0 ≤ c2 := Real.sqrt_nonneg _
  have hc1_sq : c1 ^ 2 = 1 - s1 ^ 2 := Real.sq_sqrt (by linarith)
  have hc2_sq : c2 ^ 2 = 1 - s2 ^ 2 := Real.sq_sqrt (by linarith)
  have hc1_le : c1 ≤ 1 / 2 := by nlinarith
  have hc2_le : c2 ≤ 1 / 2 := by nlinarith
  have hcap : ∀ (z s c : ℝ), 0 ≤ z → z ≤ 4 → s = Real.sqrt z / 2 → c = Real.sqrt (1 - s ^ 2) →
      capFn z = s + s * c := by
    intro z s c hz0 hz4 hs hc
    rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
    have hsq : s ^ 2 = z / 4 := by rw [hs, div_pow, Real.sq_sqrt hz0]; norm_num
    have h1 : 4 * z - z ^ 2 = 4 * z * (1 - s ^ 2) := by rw [hsq]; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num, ← hc, hs]; ring
  rw [hcap z1 s1 c1 (by linarith) (by linarith) rfl rfl,
    hcap z2 s2 c2 (by linarith) hz2 rfl rfl]
  rcases eq_or_lt_of_le (show c2 ≤ c1 by nlinarith) with hceq | hclt
  · have : s1 = s2 := by nlinarith
    rw [this, hceq]
  · have hsum_pos : 0 < c1 + c2 := by linarith
    have hs1_ge : 3 / 4 ≤ s1 ^ 2 := by linarith
    have hprod_ge : 3 / 2 ≤ s2 * (s2 + s1) := by nlinarith
    have hmul_le : (1 + c1) * (c1 + c2) ≤ 3 / 2 := by nlinarith
    have hdiff_c : (c1 - c2) * (c1 + c2) = (s2 - s1) * (s2 + s1) := by nlinarith
    have hkey : (s2 - s1) * (1 + c1) * (c1 + c2) ≤ s2 * (c1 - c2) * (c1 + c2) := by
      have : s2 * (c1 - c2) * (c1 + c2) = (s2 - s1) * (s2 * (s2 + s1)) := by
        linear_combination s2 * hdiff_c
      rw [this]
      have : (s2 - s1) * (1 + c1) * (c1 + c2) = (s2 - s1) * ((1 + c1) * (c1 + c2)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hmul_le.trans hprod_ge) (by linarith)
    nlinarith

/-- Capped 2-edge chain area envelope `F̄_2(x)` (`2` on `x ≤ 2 √2`, `x √(16 - x²)/4` on `2 √2 < x ≤ 4`). -/
noncomputable def twoEdgeFbar2 (x : ℝ) : ℝ :=
  if x ^ 2 ≤ 8 then 2 else x * Real.sqrt (16 - x ^ 2) / 4

/-- 2-edge chain area envelope in terms of `z = x² / 4` (`2` on `z ≤ 2`, `√(z (4 - z))` on `2 < z ≤ 4`). -/
private lemma twoEdgeFbar2_eq_of_z {z : ℝ} (hz0 : 0 ≤ z) :
    twoEdgeFbar2 (2 * Real.sqrt z) = if z ≤ 2 then 2 else Real.sqrt (z * (4 - z)) := by
  unfold twoEdgeFbar2
  have hsq : (2 * Real.sqrt z) ^ 2 = 4 * z := by rw [mul_pow, Real.sq_sqrt hz0]; norm_num
  rw [hsq]
  by_cases hz2 : z ≤ 2
  · rw [ite_eq_left (by linarith), ite_eq_left hz2]
  · rw [ite_eq_right (by linarith), ite_eq_right hz2]
    have h1 : 16 - 4 * z = 4 * (4 - z) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [show 2 * Real.sqrt z * (2 * Real.sqrt (4 - z)) / 4 = Real.sqrt z * Real.sqrt (4 - z) by ring,
      ← Real.sqrt_mul hz0]

private theorem twoEdgeFbar2_anti : AntitoneOn twoEdgeFbar2 (Set.Icc 0 4) := by
  intro x hx y hy hxy
  unfold twoEdgeFbar2
  have hx2 : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [hx.1, hy.1]) hxy
  split_ifs with hy8 hx8 hx8
  · exact le_rfl
  · exfalso; linarith
  · have hy16 : 0 ≤ 16 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq : (y * Real.sqrt (16 - y ^ 2) / 4) ^ 2 ≤ 2 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hy16]
      nlinarith [sq_nonneg (y ^ 2 - 8)]
    have hnn : 0 ≤ y * Real.sqrt (16 - y ^ 2) / 4 := by
      exact div_nonneg (mul_nonneg hy.1 (Real.sqrt_nonneg _)) (by norm_num)
    nlinarith
  · have hx16 : 0 ≤ 16 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hy16 : 0 ≤ 16 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hsq : (y * Real.sqrt (16 - y ^ 2) / 4) ^ 2 ≤ (x * Real.sqrt (16 - x ^ 2) / 4) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hy16, Real.sq_sqrt hx16]
      have hgt : 8 < x ^ 2 := not_le.mp hx8
      nlinarith [hx2]
    have hnn1 : 0 ≤ x * Real.sqrt (16 - x ^ 2) / 4 :=
      div_nonneg (mul_nonneg hx.1 (Real.sqrt_nonneg _)) (by norm_num)
    have hnn2 : 0 ≤ y * Real.sqrt (16 - y ^ 2) / 4 :=
      div_nonneg (mul_nonneg hy.1 (Real.sqrt_nonneg _)) (by norm_num)
    nlinarith

/-- **2-Edge Chain Schur SOS Bound**: for any `u > 0` and vectors `w1, w2 ∈ ℝ²`,
`(cross w1 w2)/2 ≤ (|w1|² + |w2|²)/(4u) - ((1 - u²)/(8u)) |w1 + w2|²`. -/
private theorem two_edge_schur_sos {u : ℝ} (hu0 : 0 < u) (w1 w2 : Point) :
    cross w1 w2 / 2 ≤
      (sqNorm w1 + sqNorm w2) / (4 * u) - ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2) := by
  set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2
  set A := (1 + u ^ 2) * x1 - (1 - u ^ 2) * x2 - 2 * u * y2
  set B := (1 + u ^ 2) * y1 - (1 - u ^ 2) * y2 + 2 * u * x2
  have hden : 0 < 8 * u * (1 + u ^ 2) := by positivity
  have hsos : 8 * u * (1 + u ^ 2) *
      ((sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
        ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2)) = A ^ 2 + B ^ 2 := by
    dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, A, B]
    field_simp [hu0.ne']; ring
  have hnn : 0 ≤ A ^ 2 + B ^ 2 := by positivity
  have hdiff : 0 ≤ (sqNorm w1 + sqNorm w2) / (4 * u) - cross w1 w2 / 2 -
      ((1 - u ^ 2) / (8 * u)) * sqNorm (vadd w1 w2) :=
    nonneg_of_mul_nonneg_right (hsos ▸ hnn) hden
  linarith

/-- Single-edge half-tax bound for 2-edge chains (`0 < u ≤ 1`, `0 ≤ l ≤ 2`):
`l² / (4u) - (1/2) edgeFaceTax l ≤ 1 / u - 199 / 2000`. -/
private theorem two_edge_half_tax_single {u l : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hl0 : 0 ≤ l) (hl2 : l ≤ 2) :
    l ^ 2 / (4 * u) - (1 / 2) * edgeFaceTax l ≤ 1 / u - 199 / 2000 := by
  have hdiff_le : (l ^ 2 - 4) / (4 * u) ≤ (l ^ 2 - 4) / 4 := by
    have hnum_np : l ^ 2 - 4 ≤ 0 := by nlinarith
    have h1 : (1 : ℝ) / 4 ≤ 1 / (4 * u) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonpos_left h1 hnum_np
    linarith [show (l ^ 2 - 4) / (4 * u) = (l ^ 2 - 4) * (1 / (4 * u)) by ring,
      show (l ^ 2 - 4) / 4 = (l ^ 2 - 4) * (1 / 4) by ring]
  set s : ℝ := l / 2
  set c : ℝ := Real.sqrt (1 - s ^ 2)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [c]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs_ub : s ≤ 1 - c ^ 2 / 2 := by
    have hsq : s ^ 2 ≤ (1 - c ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (c ^ 2)]
    nlinarith
  have hsc_ub : s * c ≤ c := by nlinarith
  have htax_eq : edgeFaceTax l = A0 - (s + s * c) := by
    rw [ffc_edgeFaceTax_eq hl0]
    have h1 : 4 - l ^ 2 = 4 * (1 - s ^ 2) := by dsimp [s]; ring
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
  have hl2_eq : l ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
  have hquad : -(5 / 4 : ℝ) * c ^ 2 + (1 / 2) * c + 1 / 2 ≤ 11 / 20 := by
    nlinarith [sq_nonneg (c - 1 / 5)]
  have hA0_gt : (1299 / 1000 : ℝ) < A0 := by linarith [A0_bounds.1]
  have hsplit : l ^ 2 / (4 * u) - 1 / u = (l ^ 2 - 4) / (4 * u) := by field_simp [hu0.ne']
  rw [htax_eq]; linarith

/-- **Exact 2-Edge Chain Area Bound (no tax and Half-Tax `199/1000`)**:
for any 3 points `p0, p1, p2` with step lengths `l1, l2 ≤ 2` and chord `x = |p2 - p0|`:
1. `x ≤ 4`,
2. `(cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 ≤ twoEdgeFbar2 x`,
3. `(cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 - (1/2) (edgeFaceTax l1 + edgeFaceTax l2) ≤ twoEdgeFbar2 x - 199 / 1000`. -/
private theorem two_edge_chain_area_bounds (p0 p1 p2 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) :
    let l1 := length (vsub p1 p0)
    let l2 := length (vsub p2 p1)
    let x := length (vsub p2 p0)
    x ≤ 4 ∧
    (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 ≤ twoEdgeFbar2 x ∧
    (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 -
      (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2) ≤ twoEdgeFbar2 x - 199 / 1000 := by
  intro l1 l2 x
  set w1 : Point := vsub p1 p2
  set w2 : Point := vsub p0 p1
  have hw1_len : length w1 = l2 := by
    dsimp [l2, w1]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw2_len : length w2 = l1 := by
    dsimp [l1, w2]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hw_sum : vadd w1 w2 = vsub p0 p2 := by ext <;> dsimp [w1, w2, vadd, vsub] <;> ring
  have hx_eq : length (vadd w1 w2) = x := by
    rw [hw_sum]; dsimp [x]; unfold length; congr 1; dsimp [sqNorm, vsub]; ring
  have hx_le4 : x ≤ 4 := by rw [← hx_eq]; linarith [ffc_triangle_le w1 w2, hw1_len, hw2_len]
  have hcr_eq : cross w1 w2 = cross p0 p2 - cross p0 p1 - cross p1 p2 := by
    dsimp [w1, w2, cross, vsub]; ring
  have hsq1 : sqNorm w1 = l2 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l1 ^ 2 := by rw [← hw2_len, length_sq]
  have hsqx : sqNorm (vadd w1 w2) = x ^ 2 := by rw [← hx_eq, length_sq]
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 →
      (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 ≤
        2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 ∧
      (cross p0 p2 - cross p0 p1 - cross p1 p2) / 2 -
        (1 / 2) * (edgeFaceTax l1 + edgeFaceTax l2) ≤
        2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 - 199 / 1000 := by
    intro u hu0 hu1
    have hsos := two_edge_schur_sos hu0 w1 w2
    rw [hcr_eq, hsq1, hsq2, hsqx] at hsos
    have ht1 := two_edge_half_tax_single hu0 hu1 (length_nonneg _) hl1
    have ht2 := two_edge_half_tax_single hu0 hu1 (length_nonneg _) hl2
    have hl1sq : l1 ^ 2 / (4 * u) ≤ 1 / u := by
      have h1 : l1 ^ 2 ≤ 4 := by nlinarith [length_nonneg (vsub p1 p0)]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith
    have hl2sq : l2 ^ 2 / (4 * u) ≤ 1 / u := by
      have h2 : l2 ^ 2 ≤ 4 := by nlinarith [length_nonneg (vsub p2 p1)]
      rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith
    have hsplit : (l2 ^ 2 + l1 ^ 2) / (4 * u) = l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) := by ring
    have h2u : 1 / u + 1 / u = 2 / u := by ring
    exact ⟨by linarith, by linarith⟩
  refine ⟨hx_le4, ?_⟩
  unfold twoEdgeFbar2
  by_cases hx8 : x ^ 2 ≤ 8
  · simp only [hx8, ↓reduceIte]
    have h := hgen 1 one_pos le_rfl
    norm_num at h; exact ⟨h.1, by linarith [h.2]⟩
  · simp only [hx8, ↓reduceIte]
    push Not at hx8
    have hx_pos : 0 < x := by nlinarith [length_nonneg (vsub p2 p0)]
    by_cases hx4 : x < 4
    · have h16x : 0 < 16 - x ^ 2 := by nlinarith
      set u : ℝ := Real.sqrt (16 - x ^ 2) / x
      have hu0 : 0 < u := div_pos (Real.sqrt_pos.mpr h16x) hx_pos
      have hu2 : u ^ 2 = (16 - x ^ 2) / x ^ 2 := by
        dsimp [u]; rw [div_pow, Real.sq_sqrt h16x.le]
      have hu1 : u ≤ 1 := by
        have hsq : u ^ 2 ≤ 1 := by rw [hu2, div_le_one (sq_pos_of_pos hx_pos)]; linarith
        nlinarith
      have h := hgen u hu0 hu1
      have hval : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 = x * Real.sqrt (16 - x ^ 2) / 4 := by
        have hnum : 2 / u - ((1 - u ^ 2) / (8 * u)) * x ^ 2 =
            (16 - x ^ 2 + u ^ 2 * x ^ 2) / (8 * u) := by field_simp [hu0.ne']; ring
        rw [hnum, hu2]
        have hux : (16 - x ^ 2) / x ^ 2 * x ^ 2 = 16 - x ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hx_pos).ne'
        rw [hux]
        dsimp [u]
        have hsr : Real.sqrt (16 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h16x).ne'
        have hsq' : Real.sqrt (16 - x ^ 2) ^ 2 = 16 - x ^ 2 := Real.sq_sqrt h16x.le
        field_simp [hx_pos.ne', hsr]; linarith
      rwa [hval] at h
    · have hx_eq4 : x = 4 := le_antisymm hx_le4 (not_lt.mp hx4)
      have hl1_eq2 : l1 = 2 := by linarith [ffc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
      have hl2_eq2 : l2 = 2 := by linarith [ffc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len]
      have hcr0 : cross p0 p2 - cross p0 p1 - cross p1 p2 = 0 := by
        rw [← hcr_eq]
        have hsum : sqNorm (vadd w1 w2) = sqNorm w1 + sqNorm w2 + 2 * dot w1 w2 := by
          dsimp [sqNorm, dot, vadd]; ring
        rw [hsqx, hx_eq4, hsq1, hsq2, hl1_eq2, hl2_eq2] at hsum
        have hd : dot w1 w2 = 4 := by linarith
        have hid : cross w1 w2 ^ 2 + dot w1 w2 ^ 2 = sqNorm w1 * sqNorm w2 := by
          dsimp [cross, dot, sqNorm]; ring
        rw [hsq1, hsq2, hl1_eq2, hl2_eq2, hd] at hid
        nlinarith [sq_nonneg (cross w1 w2)]
      rw [hcr0, zero_div, hx_eq4, hl1_eq2, hl2_eq2]
      have hq2 : edgeFaceTax 2 = A0 - 1 := by rw [ffc_edgeFaceTax_eq (by norm_num)]; norm_num
      rw [hq2]; norm_num; linarith [A0_bounds.1]

/-- **3-Edge Chain Single-SS-Edge Full Tax Bound (`κ_ss = 9 / 50`)**:
using ONLY full `1.0` tax on the single middle (`SS`) edge `l2` and no tax on the
two outer (`SO`) edges `l1, l3`:
`x ≤ 6 ∧ (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - edgeFaceTax l2 ≤ threeEdgeFbar3 x - 9 / 50`. -/
private theorem three_edge_chain_ss_tax_bound (p0 p1 p2 p3 : Point)
    (hl1 : length (vsub p1 p0) ≤ 2) (hl2 : length (vsub p2 p1) ≤ 2) (hl3 : length (vsub p3 p2) ≤ 2) :
    let l2 := length (vsub p2 p1)
    let x := length (vsub p3 p0)
    x ≤ 6 ∧
    (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - edgeFaceTax l2 ≤
      threeEdgeFbar3 x - 9 / 50 := by
  intro l2 x
  set l1 := length (vsub p1 p0)
  set l3 := length (vsub p3 p2)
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
    linarith [ffc_triangle_le (vadd w1 w2) w3, ffc_triangle_le w1 w2, hw1_len, hw2_len, hw3_len]
  have hcr_eq : cross w1 w2 + cross w1 w3 + cross w2 w3 =
      cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 := by
    dsimp [w1, w2, w3, cross, vsub]; ring
  have hsq1 : sqNorm w1 = l3 ^ 2 := by rw [← hw1_len, length_sq]
  have hsq2 : sqNorm w2 = l2 ^ 2 := by rw [← hw2_len, length_sq]
  have hsq3 : sqNorm w3 = l1 ^ 2 := by rw [← hw3_len, length_sq]
  have hsqx : sqNorm (vadd (vadd w1 w2) w3) = x ^ 2 := by rw [← hx_eq, length_sq]
  -- Exact 4-square 3-edge Schur SOS:
  have hsos3 : ∀ {u : ℝ}, 0 < u → u ^ 2 < 3 →
      (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 ≤
        (sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
          ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3) := by
    intro u hu0 hu3
    set x1 := w1.1; set y1 := w1.2; set x2 := w2.1; set y2 := w2.2; set x3 := w3.1; set y3 := w3.2
    set A1 := 2 * (1 + u ^ 2) * x1 - (1 - 3 * u ^ 2) * (x2 + x3) - u * (3 - u ^ 2) * (y2 + y3)
    set B1 := 2 * (1 + u ^ 2) * y1 - (1 - 3 * u ^ 2) * (y2 + y3) + u * (3 - u ^ 2) * (x2 + x3)
    set A2 := (1 + u ^ 2) * x2 + (u ^ 2 - 1) * x3 - 2 * u * y3
    set B2 := (1 + u ^ 2) * y2 + (u ^ 2 - 1) * y3 + 2 * u * x3
    have h3u : 0 < 3 - u ^ 2 := by linarith
    have hden : 0 < 8 * u * (3 - u ^ 2) * (1 + u ^ 2) := by positivity
    have hid : 8 * u * (3 - u ^ 2) * (1 + u ^ 2) *
        ((sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
          (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
          ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3)) =
        A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by
      dsimp only [sqNorm, cross, vadd, x1, y1, x2, y2, x3, y3, A1, B1, A2, B2]
      field_simp [hu0.ne', h3u.ne']; ring
    have hnn : 0 ≤ A1 ^ 2 + B1 ^ 2 + (3 - u ^ 2) * (A2 ^ 2 + B2 ^ 2) := by positivity
    have hdiff : 0 ≤ (sqNorm w1 + sqNorm w2 + sqNorm w3) / (4 * u) -
        (cross w1 w2 + cross w1 w3 + cross w2 w3) / 2 -
        ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * sqNorm (vadd (vadd w1 w2) w3) :=
      nonneg_of_mul_nonneg_right (hid ▸ hnn) hden
    linarith
  -- Single middle-edge full-tax bound (`l2²/(4u) - edgeFaceTax l2 ≤ 1/u - 9/50` for `0 < u ≤ 1/√3`):
  have hmid_tax : ∀ {u : ℝ}, 0 < u → u ≤ 1 / Real.sqrt 3 →
      l2 ^ 2 / (4 * u) - edgeFaceTax l2 ≤ 1 / u - 9 / 50 := by
    intro u hu0 hu
    have hu7 : u ≤ 7 / 12 := by
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : 1 / Real.sqrt 3 ≤ 7 / 12 := by
        rw [div_le_div_iff₀ hsq3 (by norm_num)]
        have hsq : (12 : ℝ) ^ 2 ≤ (7 * Real.sqrt 3) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith
      exact hu.trans h1
    have hdiff_le : (l2 ^ 2 - 4) / (4 * u) ≤ (3 / 7 : ℝ) * (l2 ^ 2 - 4) := by
      have hnn2 := length_nonneg (vsub p2 p1)
      have hnum_np : l2 ^ 2 - 4 ≤ 0 := by nlinarith only [hl2, hnn2]
      have h1 : (1 : ℝ) / (4 * (7 / 12)) ≤ 1 / (4 * u) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 := mul_le_mul_of_nonpos_left h1 hnum_np
      linarith [show (l2 ^ 2 - 4) / (4 * u) = (l2 ^ 2 - 4) * (1 / (4 * u)) by ring,
        show (3 / 7 : ℝ) * (l2 ^ 2 - 4) = (l2 ^ 2 - 4) * (1 / (4 * (7 / 12))) by ring]
    set s : ℝ := l2 / 2
    set c : ℝ := Real.sqrt (1 - s ^ 2)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith [length_nonneg (vsub p2 p1)]
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hsc : s ^ 2 + c ^ 2 = 1 := by
      dsimp [c]; rw [Real.sq_sqrt (by nlinarith only [hs0, hs1])]; ring
    have hs_ub : s ≤ 1 - c ^ 2 / 2 := by
      have hsq : s ^ 2 ≤ (1 - c ^ 2 / 2) ^ 2 := by nlinarith only [hsc, sq_nonneg (c ^ 2)]
      have hc1 : c ^ 2 ≤ 1 := by nlinarith only [hsc, sq_nonneg s]
      nlinarith only [hsq, hs0, hc1]
    have hsc_ub : s * c ≤ c := by nlinarith only [hs1, hc0]
    have htax_eq : edgeFaceTax l2 = A0 - (s + s * c) := by
      rw [ffc_edgeFaceTax_eq (length_nonneg _)]
      have h1 : 4 - l2 ^ 2 = 4 * (1 - s ^ 2) := by dsimp [s]; ring
      rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; dsimp [s, c]; ring
    have hl2_eq : l2 ^ 2 - 4 = -4 * c ^ 2 := by dsimp [s] at hsc; linarith
    have hquad : -(31 / 14 : ℝ) * c ^ 2 + c + 1 ≤ 69 / 62 := by
      nlinarith only [sq_nonneg (c - 7 / 31)]
    have hA0_gt : (69 / 62 : ℝ) + 9 / 50 < A0 := by linarith [A0_bounds.1]
    have hsplit : l2 ^ 2 / (4 * u) - 1 / u = (l2 ^ 2 - 4) / (4 * u) := by field_simp [hu0.ne']
    rw [htax_eq]; linarith
  have hgen : ∀ u : ℝ, 0 < u → u ≤ 1 / Real.sqrt 3 →
      (cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3) / 2 - edgeFaceTax l2 ≤
        3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 - 9 / 50 := by
    intro u hu0 hu
    have hu3 : u ^ 2 < 3 := by
      have h1 : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := sq_le_sq' (by linarith) hu
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hsos := hsos3 hu0 hu3
    rw [hcr_eq, hsq1, hsq2, hsq3, hsqx] at hsos
    have ht2 := hmid_tax hu0 hu
    have hl1sq : l1 ^ 2 / (4 * u) ≤ 1 / u := by
      have h1 : l1 ^ 2 ≤ 4 := by
        have hnn := length_nonneg (vsub p1 p0)
        nlinarith only [hl1, hnn]
      rw [div_le_div_iff₀ (by positivity) hu0]
      nlinarith only [h1, hu0]
    have hl3sq : l3 ^ 2 / (4 * u) ≤ 1 / u := by
      have h3 : l3 ^ 2 ≤ 4 := by
        have hnn := length_nonneg (vsub p3 p2)
        nlinarith only [hl3, hnn]
      rw [div_le_div_iff₀ (by positivity) hu0]
      nlinarith only [h3, hu0]
    have hsum_div : (l3 ^ 2 + l2 ^ 2 + l1 ^ 2) / (4 * u) =
        l1 ^ 2 / (4 * u) + l2 ^ 2 / (4 * u) + l3 ^ 2 / (4 * u) := by ring
    have h3u : 1 / u + 1 / u + 1 / u = 3 / u := by ring
    linarith
  refine ⟨hx_le6, ?_⟩
  unfold threeEdgeFbar3
  by_cases hx4 : x ≤ 4
  · simp only [hx4, ↓reduceIte]
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h := hgen (1 / Real.sqrt 3) (by positivity) le_rfl
    have hb0 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    have h3u : 3 / (1 / Real.sqrt 3) = 3 * Real.sqrt 3 := by field_simp [hsq3_pos.ne']
    rw [hb0, zero_div, zero_mul, sub_zero, h3u] at h; exact h
  · simp only [hx4, ↓reduceIte]; push Not at hx4
    by_cases hx6 : x < 6
    · set u : ℝ := Real.sqrt ((6 - x) / (x + 2))
      have h6x : 0 < 6 - x := by linarith
      have hx2 : 0 < x + 2 := by linarith
      have hu0 : 0 < u := Real.sqrt_pos.mpr (div_pos h6x hx2)
      have hu2 : u ^ 2 = (6 - x) / (x + 2) := Real.sq_sqrt (div_pos h6x hx2).le
      have hu_le : u ≤ 1 / Real.sqrt 3 := by
        have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hsq_le : u ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by
          rw [hu2, div_pow, one_pow, Real.sq_sqrt (by norm_num), div_le_div_iff₀ hx2 (by norm_num)]
          linarith
        have hinv_pos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
        nlinarith only [hu0, hinv_pos, hsq_le]
      have h := hgen u hu0 hu_le
      have hval : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 = threeEdgeCapF3 x := by
        unfold threeEdgeCapF3
        have h3u : 3 - u ^ 2 = 4 * x / (x + 2) := by rw [hu2]; field_simp [hx2.ne']; ring
        have h13u : 1 - 3 * u ^ 2 = (4 * x - 16) / (x + 2) := by rw [hu2]; field_simp [hx2.ne']; ring
        have hnum : 3 / u - ((1 - 3 * u ^ 2) / (4 * u * (3 - u ^ 2))) * x ^ 2 =
            (x + 2) ^ 2 / (4 * u) * ((6 - x) / (x + 2)) := by
          rw [h3u, h13u]; field_simp [hu0.ne', hx2.ne', (show x ≠ 0 by linarith)]; ring
        rw [hnum, ← hu2, show (x + 2) ^ 2 / (4 * u) * u ^ 2 = (x + 2) ^ 2 * u / 4 by field_simp [hu0.ne']]
        have hsr : (x + 2) ^ 2 * u = Real.sqrt ((x + 2) ^ 3 * (6 - x)) := by
          dsimp [u]
          rw [← Real.sqrt_sq (show 0 ≤ (x + 2) ^ 2 by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hx2.ne']
        rw [hsr]
      rwa [hval] at h
    · have hx_eq6 : x = 6 := le_antisymm hx_le6 (not_lt.mp hx6)
      have hl1_eq2 : l1 = 2 := by linarith [ffc_triangle_le (vadd w1 w2) w3, ffc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len, hw3_len]
      have hl2_eq2 : l2 = 2 := by linarith [ffc_triangle_le (vadd w1 w2) w3, ffc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len, hw3_len]
      have hl3_eq2 : l3 = 2 := by linarith [ffc_triangle_le (vadd w1 w2) w3, ffc_triangle_le w1 w2, hx_eq, hw1_len, hw2_len, hw3_len]
      have hcr_zero : cross p0 p3 - cross p0 p1 - cross p1 p2 - cross p2 p3 = 0 := by
        rw [← hcr_eq]
        have hdot_le : ∀ a b : Point, length a = 2 → length b = 2 → dot a b ≤ 4 := fun a b ha hb => by
          have h1 := length_nonneg a; have h2 := length_nonneg b
          have hsq : dot a b ^ 2 ≤ (length a * length b) ^ 2 := by
            rw [mul_pow, length_sq, length_sq]
            have hid : sqNorm a * sqNorm b - dot a b ^ 2 = cross a b ^ 2 := by dsimp [sqNorm, dot, cross]; ring
            nlinarith only [hid, sq_nonneg (cross a b)]
          rw [ha, hb] at hsq; nlinarith only [hsq]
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
          have hid : cross a b ^ 2 + dot a b ^ 2 = sqNorm a * sqNorm b := by dsimp [cross, dot, sqNorm]; ring
          have hsq0 : cross a b ^ 2 = 0 := by nlinarith only [hid, ha, hb, hab, sq_nonneg (cross a b)]
          exact sq_eq_zero_iff.mp hsq0
        have h1 := hcr0 w1 w2 (by rw [hsq1, hl3_eq2]; norm_num) (by rw [hsq2, hl2_eq2]; norm_num) hd12
        have h2 := hcr0 w1 w3 (by rw [hsq1, hl3_eq2]; norm_num) (by rw [hsq3, hl1_eq2]; norm_num) hd13
        have h3 := hcr0 w2 w3 (by rw [hsq2, hl2_eq2]; norm_num) (by rw [hsq3, hl1_eq2]; norm_num) hd23
        linarith
      rw [hcr_zero, zero_div, hl2_eq2, hx_eq6]
      have hf6 : threeEdgeCapF3 6 = 0 := by unfold threeEdgeCapF3; norm_num
      have hq2 : edgeFaceTax 2 = A0 - 1 := by rw [ffc_edgeFaceTax_eq (by norm_num)]; norm_num
      rw [hf6, hq2]; linarith [A0_bounds.1]

/-- Pure 2-edge chain cap function `Ψ^{(2)}_m(d) = P_m(d) sin d / 2 - F̄_2(2 √(Z_m(d)))`. -/
noncomputable def twoEdgePsi (m : ℕ) (d : ℝ) : ℝ :=
  let P := threeEdgeP m d
  let z := threeEdgeZ m d
  P * Real.sin d / 2 - twoEdgeFbar2 (2 * Real.sqrt z)

/-- Pure `OOO` ear/quad cap function with optional `eoo ∈ {0, 1}` chord back-face tax. -/
noncomputable def earCapFn (eoo : ℕ) (d : ℝ) : ℝ :=
  M0 ^ 2 * Real.sin d / 2 +
    if eoo = 1 ∧ 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 then
      A0 - capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2))
    else 0

/-! #### Computable Scale-`10^6` Witnessed Polynomial Trig & Partition Verifier -/

/-- Fast integer scale `K = 10^6` for pure-kernel witnessed cap partition checks. -/
def ocK : Int := 1000000
def ocQLoK : Int := 4586326
def ocMLoK : Int := 3586326
def ocM2LoK : Int := 12861734
def ocAlphaLoK : Int := 219805
def ocAlphaHiK : Int := 219806
def ocBetaHiK : Int := 565166
def ocA0LoK : Int := 1299038
def ocSq3HiK : Int := 5196153

/-- Exact scale-`K` integer lower bound on `K * sin(x / K)` for `0 ≤ x` via degree-11 alternating Taylor. -/
def ocFastSinLo (x : Int) : Int :=
  let lo2 := fdivPos (x * x) ocK;       let hi2 := cdivPos (x * x) ocK
  let lo3 := fdivPos (lo2 * x) ocK;     let hi3 := cdivPos (hi2 * x) ocK
  let lo4 := fdivPos (lo3 * x) ocK;     let hi4 := cdivPos (hi3 * x) ocK
  let lo5 := fdivPos (lo4 * x) ocK;     let hi5 := cdivPos (hi4 * x) ocK
  let lo6 := fdivPos (lo5 * x) ocK;     let hi6 := cdivPos (hi5 * x) ocK
  let lo7 := fdivPos (lo6 * x) ocK;     let hi7 := cdivPos (hi6 * x) ocK
  let lo8 := fdivPos (lo7 * x) ocK;     let hi8 := cdivPos (hi7 * x) ocK
  let lo9 := fdivPos (lo8 * x) ocK;     let hi9 := cdivPos (hi8 * x) ocK
  let hi10 := cdivPos (hi9 * x) ocK
  let hi11 := cdivPos (hi10 * x) ocK
  x - cdivPos hi3 6 + fdivPos lo5 120 - cdivPos hi7 5040 + fdivPos lo9 362880 - cdivPos hi11 39916800

/-- Exact scale-`K` integer lower bound on `K * cos(x / K)` for `0 ≤ x` via degree-6 alternating Taylor. -/
def ocFastCosLo (x : Int) : Int :=
  let lo2 := fdivPos (x * x) ocK;       let hi2 := cdivPos (x * x) ocK
  let lo3 := fdivPos (lo2 * x) ocK;     let hi3 := cdivPos (hi2 * x) ocK
  let lo4 := fdivPos (lo3 * x) ocK;     let hi4 := cdivPos (hi3 * x) ocK
  let hi5 := cdivPos (hi4 * x) ocK
  let hi6 := cdivPos (hi5 * x) ocK
  ocK - cdivPos hi2 2 + fdivPos lo4 24 - cdivPos hi6 720

/-- Exact scale-`K` integer upper bound on `K * cos(x / K)` for `0 ≤ x` via degree-8 alternating Taylor. -/
def ocFastCosHi (x : Int) : Int :=
  let lo2 := fdivPos (x * x) ocK;       let hi2 := cdivPos (x * x) ocK
  let lo3 := fdivPos (lo2 * x) ocK;     let hi3 := cdivPos (hi2 * x) ocK
  let lo4 := fdivPos (lo3 * x) ocK;     let hi4 := cdivPos (hi3 * x) ocK
  let lo5 := fdivPos (lo4 * x) ocK;     let hi5 := cdivPos (hi4 * x) ocK
  let lo6 := fdivPos (lo5 * x) ocK;     let hi6 := cdivPos (hi5 * x) ocK
  let hi7 := cdivPos (hi6 * x) ocK
  let hi8 := cdivPos (hi7 * x) ocK
  ocK - fdivPos lo2 2 + cdivPos hi4 24 - fdivPos lo6 720 + cdivPos hi8 40320

/-- Generic pure-kernel witnessed partition checker on `[cur / ocK, hi / ocK]` where each step carries
`(bK, wRhoK, wXK, wFK)` witnesses checked by `eval aK bK wRhoK wXK wFK`. -/
def checkPartK (eval : Int → Int → Int → Int → Int → Bool) (cur hi : Int) :
    List (Int × Int × Int × Int) → Bool
  | [] => false
  | [(b, wR, wX, wF)] => cur ≤ b && hi ≤ b && eval cur b wR wX wF
  | (b, wR, wX, wF) :: rest =>
      cur ≤ b && eval cur b wR wX wF && checkPartK eval b hi rest

theorem checkPartK_sound {eval : Int → Int → Int → Int → Int → Bool} {P : ℝ → Prop}
    (heval : ∀ a b wR wX wF : Int, eval a b wR wX wF = true →
      ∀ x : ℝ, (a : ℝ) / (ocK : ℝ) ≤ x → x ≤ (b : ℝ) / (ocK : ℝ) → P x) :
    ∀ (steps : List (Int × Int × Int × Int)) (cur hi : Int), checkPartK eval cur hi steps = true →
      ∀ x : ℝ, (cur : ℝ) / (ocK : ℝ) ≤ x → x ≤ (hi : ℝ) / (ocK : ℝ) → P x
  | [], _, _, h => by simp [checkPartK] at h
  | [(b, wR, wX, wF)], cur, hi, h => by
      simp only [checkPartK, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hcx hxh
      have hhb : (hi : ℝ) / (ocK : ℝ) ≤ (b : ℝ) / (ocK : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast h.1.2) (by norm_num [ocK])
      exact heval cur b wR wX wF h.2 x hcx (hxh.trans hhb)
  | (b, wR, wX, wF) :: p :: rest, cur, hi, h => by
      simp only [checkPartK, Bool.and_eq_true, decide_eq_true_eq] at h
      intro x hcx hxh
      rcases le_total x ((b : ℝ) / (ocK : ℝ)) with hle | hge
      · exact heval cur b wR wX wF h.1.2 x hcx hle
      · exact checkPartK_sound heval (p :: rest) b hi h.2 x hge hxh

/-- Helper 1 for `ocOrdLineIv`: compute `(val1Iv, l1Iv)` without nested `let` duplication. -/
def ocOrdValL1 (d0Iv fIv lpIv bIv : FixedIv) : FixedIv × FixedIv :=
  let co := FixedIv.cos d0Iv
  let si := FixedIv.sin d0Iv
  let wIv := FixedIv.sub si (FixedIv.scaleInt 4 (FixedIv.mul bIv (FixedIv.sub FixedIv.one co)))
  let wpIv := FixedIv.sub co (FixedIv.scaleInt 4 (FixedIv.mul bIv si))
  let f2 := FixedIv.sq fIv
  (FixedIv.divPosInt (FixedIv.mul f2 wIv) 2,
   FixedIv.divPosInt (FixedIv.mul f2 (FixedIv.add (FixedIv.mul lpIv wIv) wpIv)) 2)

/-- Helper 2 for `ocOrdLineIv`: compute `c1Iv` from `(l1Iv, val1Iv, d0Iv, aIv, dMinIv, lhsLo, cap148)`. -/
def ocOrdC1 (l1Iv val1Iv d0Iv aIv dMinIv lhsLo cap148 : FixedIv) : FixedIv :=
  let bHi := FixedIv.sub (FixedIv.sub (FixedIv.mul l1Iv d0Iv) val1Iv) (FixedIv.sub a0Iv aIv)
  let bLo := FixedIv.sub (FixedIv.sub (FixedIv.mul l1Iv dMinIv) lhsLo) (FixedIv.sub a0Iv cap148)
  FixedIv.neg ⟨min bHi.lo bLo.lo, max bHi.hi bLo.hi⟩

/-- Helper 3a for `ocOrdLineIv`: post-`capValDerIv` branch (keeps every `if`/`match` O(1) in proofs). -/
def ocOrdAfterCap (dMinIv bMaxIv lhsLo d0Iv fIv lpIv h0Iv l0Iv zrIv capZ bIv cap148 : FixedIv)
    (tauMode : Nat) : Option (FixedIv × FixedIv) :=
  if bIv.lo < 0 || bMaxIv.lo < bIv.hi then none
  else
    match ocOrdValL1 d0Iv fIv lpIv bIv with
    | (val1, l1Iv) =>
      if l1Iv.lo ≤ 0 || (FixedIv.mul l1Iv dMinIv).lo < lhsLo.hi then none
      else
        if tauMode == 2 then
          some (l1Iv, ocOrdC1 l1Iv val1 d0Iv (FixedIv.sub capZ (FixedIv.mul bIv zrIv)) dMinIv lhsLo cap148)
        else
          let c1Iv := ocOrdC1 l1Iv val1 d0Iv (FixedIv.sub capZ (FixedIv.mul bIv zrIv)) dMinIv lhsLo cap148
          let lHIv := FixedIv.divPosInt (FixedIv.add l1Iv l0Iv) 2
          let cHIv := FixedIv.divPosInt (FixedIv.add c1Iv (FixedIv.sub h0Iv (FixedIv.mul l0Iv d0Iv))) 2
          if lHIv.lo ≤ 0 then none else some (lHIv, cHIv)

/-- Helper 3b for `ocOrdLineIv`: post-`ownerFnIv` branch. -/
def ocOrdAfterOwn (dMinIv bMaxIv x148 lhsLo d0Iv fIv lpIv h0Iv l0Iv : FixedIv)
    (tauMode zrN : Nat) : Option (FixedIv × FixedIv) :=
  if tauMode == 0 then
    if l0Iv.lo ≤ 0 then none else some (l0Iv, FixedIv.sub h0Iv (FixedIv.mul l0Iv d0Iv))
  else
    match capValDerIv (FixedIv.ofFrac (zrN : Int) 100), capValDerIv x148 with
    | some (capZ, bIv), some (cap148, _) =>
      ocOrdAfterCap dMinIv bMaxIv lhsLo d0Iv fIv lpIv h0Iv l0Iv (FixedIv.ofFrac (zrN : Int) 100) capZ bIv cap148 tauMode
    | _, _ => none

/-- Helper 3c for `ocOrdLineIv`: parameterized over opaque constant intervals so `ocOrdLineIvAux_sound`
never triggers WHNF reduction on ground `FixedIv.sin` / `FixedIv.asin` / `capValDerIv` terms. -/
def ocOrdLineIvAux (dMinIv a2Iv bMaxIv x148 lhsLo : FixedIv) (tauMode zrN d0N : Nat) :
    Option (FixedIv × FixedIv) :=
  let d0Iv := FixedIv.ofFrac (d0N : Int) 100
  if d0Iv.lo ≤ dMinIv.hi || a2Iv.lo ≤ d0Iv.hi then none
  else
    match ownerFnIv q30Iv d0Iv with
    | none => none
    | some (fIv, lpIv, h0Iv, l0Iv) =>
      ocOrdAfterOwn dMinIv bMaxIv x148 lhsLo d0Iv fIv lpIv h0Iv l0Iv tauMode zrN

/-- Compute outward `(LIv, cOrdIv)` for ordinary boundary edges in `tauMode ∈ {0, 1, 2}`
(`0` = `τ = 0`, `1` = `τ = 1/2`, `2` = `τ = 1`) at `(zrN / 100, d0N / 100)`. -/
def ocOrdLineIv (tauMode zrN d0N : Nat) : Option (FixedIv × FixedIv) :=
  let dMinIv := FixedIv.ofFrac 37 200
  ocOrdLineIvAux dMinIv (FixedIv.scaleInt 2 alpha30Iv) (FixedIv.ofFrac 155 1000)
    (FixedIv.ofFrac 148 100)
    (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin dMinIv)) 2)
    tauMode zrN d0N

/-- Scale-`10^6` lower bound on `threeEdgeP m (aK / K)` using witnessed `wRhoK`. -/
def ocRhoSqLoK (m : Nat) (aK wRhoK : Int) : Option Int :=
  let tLo := fdivPos aK 2 - ((m - 1 : Nat) : Int) * ocAlphaHiK
  if 0 < tLo && tLo < ocAlphaLoK && ocMLoK < wRhoK then
    let qcLo := fdivPos (ocQLoK * ocFastCosLo tLo) ocK
    let qsLo := fdivPos (ocQLoK * ocFastSinLo tLo) ocK
    if wRhoK ≤ qcLo && 0 ≤ qsLo && ocK * ocK - qsLo * qsLo ≤ (qcLo - wRhoK) * (qcLo - wRhoK) then
      some (fdivPos (wRhoK * wRhoK) ocK)
    else none
  else some ocM2LoK

/-- Single-bin pure scale-`10^6` integer verifier (no `FixedIv.sin`, no `heronAux`!):
checks concave-sine lower bound on `[aK/K, bK/K]` using witnessed `(wRhoK, wXK, wFK)`. -/
def ocEvalBinK (lHiK : Int) (capKind m : Nat) (tgtK : Int) (aK bK wRhoK wXK wFK : Int) : Bool :=
  if bK < aK || aK < 0 || 3141592 < bK then false
  else if capKind == 0 || capKind == 1 then
    let endA := fdivPos (fdivPos (ocM2LoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK
    let endB := fdivPos (fdivPos (ocM2LoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK
    let baseLo := min endA endB
    if capKind == 0 then tgtK < baseLo
    else
      let sHalf := ocFastSinLo (fdivPos aK 2)
      if sHalf ≤ 0 then tgtK < baseLo
      else
        let zLo := 4 * fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK
        if 3 * ocK ≤ zLo && zLo < 4 * ocK then
          if 0 ≤ wXK && 0 ≤ wFK && zLo * ocK ≤ wXK * wXK && 4 * ocK * zLo - zLo * zLo ≤ wFK * wFK then
            let capHi := cdivPos wXK 2 + cdivPos wFK 4
            tgtK < baseLo + (ocA0LoK - capHi)
          else false
        else if 4 * ocK ≤ zLo then
          tgtK < baseLo + (ocA0LoK - ocK)
        else tgtK < baseLo
  else
    match ocRhoSqLoK m aK wRhoK with
    | none => false
    | some pLoK =>
      let oneMinusCosLo := ocK - ocFastCosHi aK
      let zLo := if oneMinusCosLo ≤ 0 then 0 else fdivPos (fdivPos (pLoK * oneMinusCosLo) ocK) 2
      let endA := fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK
      let endB := fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK
      let secLo := min endA endB
      if capKind == 2 then
        if 4 * ocK < zLo then true
        else if zLo ≤ 2 * ocK then tgtK < secLo - 2 * ocK
        else 0 ≤ wFK && zLo * (4 * ocK - zLo) ≤ wFK * wFK && tgtK < secLo - wFK
      else
        if 9 * ocK < zLo then true
        else if zLo ≤ 4 * ocK then tgtK < secLo - ocSq3HiK
        else
          4 * ocK ≤ wXK && wXK < 6 * ocK && wXK * wXK ≤ 4 * ocK * zLo && 0 ≤ wFK &&
          ((wXK + 2 * ocK) * (wXK + 2 * ocK) * (wXK + 2 * ocK)) * (6 * ocK - wXK) ≤
            16 * wFK * wFK * ocK * ocK &&
          tgtK < secLo - wFK

/-- Exact upper endpoint `bMaxK` (`Int` scaled by `ocK`) for a cap of type `(capKind, m)`. -/
def ocCapUpperK (capKind m : Nat) : Int :=
  if capKind == 0 || capKind == 1 then ocBetaHiK
  else min (2 * (m : Int) * ocAlphaHiK) (2 * ocK)

/-- Shared `(tauMode, zrN, d0N)` tangent-line parameters for groups `0..7`. -/
def ocGroupParams : Nat → Nat × Nat × Nat
  | 0 => (0, 250, 42)
  | 1 => (2, 255, 40)
  | 2 => (2, 275, 41)
  | 3 => (2, 215, 36)
  | 4 => (2, 215, 34)
  | 5 => (1, 255, 40)
  | 6 => (1, 215, 37)
  | _ => (1, 215, 34)

def ocGroupLineIv (gid : Nat) : Option (FixedIv × FixedIv) :=
  let (tm, zrN, d0N) := ocGroupParams gid
  ocOrdLineIv tm zrN d0N

/-- Certified scale-`10^6` upper bounds `lHiK` on the slope `L` for groups `0..7`. -/
def ocGroupLHiK : Nat → Int
  | 0 => 19711169
  | 1 => 13255118
  | 2 => 15656016
  | 3 => 9110662
  | 4 => 8379579
  | 5 => 14054693
  | 6 => 10712274
  | _ => 9306429

/-- Certified 1D concave-monotone cap-lower-bound rows `(capKind, m, tgtMilli, steps)` per group `0..7`
(`377` total witnessed scale-`10^6` bins across all `58` cap curves). -/
def ocGroupRows : Nat → List (Nat × Nat × Int × List (Int × Int × Int × Int))
  | 0 => [
      (2, 2, -12332, [(730565,0,0,0), (779722,3790878,0,0), (799469,3889625,0,1991395), (811277,3940987,0,1968726), (820041,3976357,0,1945900), (827630,4005494,0,1923050), (835136,4033172,0,1898156), (843625,4063279,0,1867716), (854877,4101522,0,1824276), (873706,4161982,0,1745302), (879224,4321953,0,1481407)]),
      (2, 3, -16782, [(1029551,0,0,0), (1063124,3634541,0,1598471), (1080876,3659928,0,1386341), (1093443,3675952,0,1229983), (1104355,3688470,0,1089565), (1115850,3700194,0,936670), (1131323,3713455,0,721956), (1318836,3732873,0,0)]),
      (2, 4, -18742, [(1123786,0,0,0), (1195855,0,0,1128859), (1758448,0,0,0)]),
      (2, 5, -20990, [(1250039,0,0,0), (2000000,0,0,0)]),
      (2, 6, -23237, [(1370875,0,0,0), (2000000,0,0,0)]),
      (0, 3, -8735, [(565166,0,0,0)])
    ]
  | 1 => [
      (3, 1, -7592, [(337788,0,0,0), (403602,3884118,0,0), (439612,4099555,0,0)]),
      (3, 2, -10697, [(728458,0,0,0), (803499,3787349,0,0), (861434,3952612,0,0), (879224,4205161,0,0)]),
      (3, 3, -14397, [(1111005,0,0,0), (1170792,3707745,0,0), (1200501,3791920,4190282,5179778), (1223027,3847641,4346662,5139714), (1245297,3898599,4476413,5085990), (1273493,3959097,4617783,5003766), (1318836,4058031,4825652,4831196)]),
      (3, 4, -18059, [(1423112,0,0,0), (1478455,3609064,4713498,4932517), (1502809,3640958,4905906,4745679), (1517102,3659990,4997048,4633961), (1526733,3672748,5052697,4557402), (1533800,3682042,5091160,4500489), (1539311,3689247,5119927,4455667), (1543809,3695092,5142681,4418788), (1547617,3700018,5161475,4387345), (1550944,3704303,5177549,4359727), (1553925,3708126,5191707,4334834), (1556662,3711620,5204493,4311885), (1559231,3714891,5216325,4290246), (1561690,3718010,5227500,4269445), (1564091,3721045,5238268,4249063), (1566478,3724052,5248849,4228704), (1568895,3727086,5259431,4208009), (1571390,3730204,5270216,4186568), (1574015,3733477,5281427,4163900), (1576833,3736971,5293300,4139460), (1579924,3740787,5306144,4112511), (1583400,3745059,5320353,4082064), (1587407,3749950,5336469,4046703), (1592176,3755729,5355255,4004337), (1598064,3762804,5377908,3951548), (1605672,3771835,5406327,3882559), (1616108,3784030,5443839,3786481), (1631661,3801765,5496833,3640097), (1658045,3830609,5579523,3382782), (1715382,3887474,5732127,2781974), (1758448,4067624,0,0)]),
      (3, 5, -21195, [(1655006,0,0,0), (1759033,0,5280715,4165351), (1802130,0,5525847,3554123), (1826799,3590252,5629203,3207945), (1845087,3595995,5692817,2956424), (1861229,3601933,5742206,2734473), (1877845,3608406,5787484,2504561), (1898033,3616310,5835830,2221849), (1928906,3627670,5897082,1779860), (2000000,3649028,5996655,326965)]),
      (3, 6, -21587, [(1716580,0,0,0), (1810955,0,5427583,3828843), (1855928,0,5642629,3157649), (1883389,0,5740700,2741648), (1903094,0,5799154,2440298), (1919184,0,5840421,2192487), (1933994,0,5873694,1962998), (1949495,0,5903983,1721406), (1968637,0,5935337,1421072), (2000000,0,5973557,915322)])
    ]
  | 2 => [
      (2, 2, -8940, [(697260,0,0,0), (745782,3740313,0,0), (765600,3817894,0,0), (776164,3857597,0,1998551), (782921,3881224,0,1993822), (787756,3897385,0,1988822), (791491,3909495,0,1984182), (794548,3919189,0,1979934), (797171,3927365,0,1975997), (799511,3934550,0,1972271), (801672,3941105,0,1968659), (803736,3947293,0,1965071), (805768,3953312,0,1961408), (807828,3959356,0,1957567), (809980,3965601,0,1953427), (812301,3972267,0,1948821), (814893,3979620,0,1943516), (817897,3988041,0,1937158), (821544,3998114,0,1929171), (826213,4010785,0,1918526), (832626,4027810,0,1903214), (842353,4052875,0,1878622), (859633,4095461,0,1831508), (879224,4192499,0,1700910)]),
      (2, 3, -12686, [(1015223,0,0,0), (1071461,3625507,0,1666508), (1110218,3667214,0,1317910), (1158039,3706840,0,836463), (1318836,3771190,0,0)]),
      (1, 2, -5197, [(533940,0,0,0), (549103,0,1892194,1225704), (554501,0,1944583,909184), (557548,0,1963211,749639), (559793,0,1973731,637696), (561850,0,1981458,538388), (564268,0,1988546,425047), (565166,0,1996885,222830)])
    ]
  | 3 => [
      (3, 1, -6177, [(342115,0,0,0), (439612,3894458,0,0)]),
      (3, 2, -7629, [(731292,0,0,0), (867685,3792108,0,0), (879224,4255737,0,0)]),
      (3, 3, -9639, [(1101834,0,0,0), (1180292,3697415,0,0), (1243282,3808529,4238743,5170078), (1318836,3953112,4604331,5012732)]),
      (3, 4, -11808, [(1395515,0,0,0), (1451910,3598520,4624079,4999483), (1481478,3623789,4811267,4845338), (1502875,3643143,4916984,4732958), (1521387,3660047,4997305,4633623), (1539757,3676809,5069707,4532649), (1560448,3695577,5144537,4415723), (1587148,3719505,5232821,4259415), (1628060,3755355,5354037,4007122), (1710394,3823659,5559957,3447201), (1758448,4047000,0,0)]),
      (3, 5, -13533, [(1587666,0,0,0), (1693568,0,5114354,4464505), (1744541,0,5373290,3962464), (1775000,0,5492584,3652326), (1795894,3586880,5563022,3437264), (1813027,3589206,5613650,3264524), (1829217,3592469,5656885,3102688), (1846597,3596693,5699231,2929056), (1867952,3602489,5746374,2714468), (1899103,3611451,5806828,2396758), (1959994,3628335,5900424,1751834), (2000000,3675849,0,0)]),
      (3, 6, -13732, [(1641026,0,0,0), (1738579,0,5246665,4232933), (1790905,0,5478814,3691353), (1825880,0,5597984,3319780), (1852819,0,5675496,3028376), (1876079,0,5734015,2773168), (1898420,0,5783701,2524914), (1922478,0,5830684,2254180), (1952438,0,5880459,1912167), (2000000,0,5941248,1356078)]),
      (2, 2, -3880, [(599460,0,0,0), (641227,3641122,0,0), (662027,3675912,0,0), (675061,3697200,0,0), (684304,3712052,0,0), (691411,3723342,0,0), (697220,3732479,0,0), (702198,3740255,0,0), (706644,3747152,0,0), (710754,3753494,0,0), (714681,3759520,0,0), (718549,3765421,0,0), (722472,3771380,0,0), (726575,3777582,0,0), (731000,3784234,0,0), (735941,3791615,0,0), (741664,3800111,0,0), (748580,3810308,0,0), (757386,3823171,0,0), (769371,3840461,0,1999937), (787862,3865813,0,1997266), (822725,3909771,0,1984068), (879224,4015003,0,1914842)]),
      (2, 3, -5542, [(952275,0,0,0), (1000738,3597378,0,1866402), (1036549,3617409,0,1725197), (1076193,3639330,0,1561031), (1139470,3671534,0,1275294), (1318836,3743884,0,0)]),
      (0, 2, -1906, [(565166,0,0,0)]),
      (1, 2, -1565, [(515912,0,0,0), (530308,0,1829758,1477452), (536983,0,1879617,1284537), (541613,0,1902714,1172418), (545614,0,1918721,1082866), (549743,0,1932547,995335), (554860,0,1946791,892149), (562956,0,1964456,737433), (565166,0,1992358,348019)])
    ]
  | 4 => [
      (3, 1, -6028, [(385714,0,0,0), (439612,4024503,0,0)]),
      (3, 2, -7132, [(744196,0,0,0), (879224,3814949,0,0)]),
      (3, 3, -8879, [(1112612,0,0,0), (1204946,3709622,0,0), (1301438,3857029,4371400,5130971), (1318836,4207995,5098037,4489953)]),
      (3, 4, -10864, [(1408228,0,0,0), (1472977,3602958,4664785,4970440), (1514768,3637120,4885996,4767971), (1554070,3670579,5043492,4570528), (1602694,3711794,5205120,4310748), (1684838,3779186,5429050,3825067), (1758448,3958892,5908550,1681424)]),
      (3, 5, -12358, [(1588726,0,0,0), (1700929,0,5117019,4460288), (1759353,0,5390735,3920799), (1797745,0,5526580,3551893), (1829588,3589497,5618242,3248002), (1863895,3596806,5700223,2924787), (1912197,3609590,5795124,2462749), (2000000,3636852,5941839,1349391)]),
      (3, 6, -12372, [(1622756,0,0,0), (1720185,0,5201779,4316794), (1773811,0,5436023,3806991), (1810396,0,5559471,3448772), (1839054,0,5641394,3162334), (1864144,0,5704245,2907376), (1888520,0,5758306,2655971), (1915002,0,5809954,2378714), (1948170,0,5865082,2025489), (2000000,0,5932669,1449361)]),
      (2, 2, -3715, [(683778,0,0,0), (792692,3722681,0,0), (879224,3922374,0,1978438)]),
      (2, 3, -5029, [(992064,0,0,0), (1074427,3613037,0,1756194), (1190599,3669910,0,1291543), (1318836,3827791,0,0)]),
      (0, 2, -1620, [(565166,0,0,0)])
    ]
  | 5 => [
      (3, 1, -7932, [(345667,0,0,0), (410078,3903229,0,0), (439612,4132422,0,0)]),
      (3, 2, -11365, [(736188,0,0,0), (810184,3800547,0,0), (865884,3972910,0,0), (879224,4239883,0,0)]),
      (3, 3, -15407, [(1119937,0,0,0), (1180370,3718401,0,0), (1210842,3808671,4239151,5169986), (1234638,3869957,4404836,5118053), (1259329,3928662,4548206,5047497), (1293483,4004370,4716117,4930377), (1318836,4155967,5008662,4618528)]),
      (3, 4, -19375, [(1434500,0,0,0), (1492063,3614420,4751591,4900357), (1518220,3651189,4956292,4685935), (1534243,3673795,5057114,4551037), (1545661,3689709,5121743,4452771), (1554655,3702084,5169264,4374047), (1562301,3712489,5207643,4306162), (1569225,3721806,5240955,4243924), (1575858,3730635,5271697,4183596), (1582563,3739461,5301690,4121917), (1589712,3748760,5332568,4055344), (1597789,3759125,5366171,3979136), (1607521,3771407,5404987,3885883), (1620214,3787082,5453090,3761859), (1638617,3809088,5518215,3577164), (1669978,3844552,5618120,3248443), (1744327,3917252,5807507,2392854), (1758448,4233364,0,0)]),
      (3, 5, -22718, [(1666402,0,0,0), (1770285,0,5308280,4107977), (1812644,3586606,5551910,3473025), (1837651,3592382,5655901,3106535), (1856830,3599341,5721883,2829037), (1874600,3606528,5774987,2570949), (1894305,3614664,5826241,2281621), (1921608,3625420,5885549,1872828), (1981461,3643522,5972426,934493), (2000000,3697855,0,0)]),
      (3, 6, -23121, [(1727328,0,0,0), (1820685,0,5452696,3762916), (1864325,0,5664092,3074265), (1890594,0,5758690,2654058), (1909237,0,5814306,2353286), (1924332,0,5853169,2108222), (1938137,0,5884259,1882890), (1952521,0,5912397,1646879), (1970256,0,5941415,1354192), (2000000,0,5976766,858504)]),
      (2, 2, -7736, [(690348,0,0,0), (742181,3731089,0,0), (766087,3811245,0,0), (780896,3858642,0,1998409), (792468,3892448,0,1990495), (803238,3921780,0,1978722), (814942,3951851,0,1962312), (829952,3988208,0,1937031), (853855,4042165,0,1889421), (879224,4155885,0,1753817)]),
      (2, 3, -10884, [(1002164,0,0,0), (1056694,3618160,0,1719825), (1093902,3654588,0,1434088), (1135608,3688950,0,1083796), (1318836,3738596,0,0)]),
      (0, 2, -4914, [(565166,0,0,0)])
    ]
  | 6 => [
      (3, 1, -6623, [(318239,0,0,0), (402141,3841400,0,0), (439612,4092645,0,0)]),
      (3, 2, -8712, [(712818,0,0,0), (802295,3762602,0,0), (879224,3949095,0,0)]),
      (3, 3, -11399, [(1096795,0,0,0), (1161790,3691983,0,0), (1199967,3777111,4145536,5186673), (1235878,3846535,4343717,5140709), (1284913,3932051,4556108,5042856), (1318836,4109710,4924759,4723892)]),
      (3, 4, -14150, [(1401650,0,0,0), (1455549,3600571,4643616,4985838), (1480437,3625930,4823969,4832869), (1495877,3642383,4913162,4737373), (1506943,3654239,4970661,4667993), (1515649,3663559,5012977,4612722), (1522990,3671393,5046959,4565606), (1529541,3678363,5076122,4523143), (1535680,3684870,5102542,4482991), (1541695,3691217,5127651,4443292), (1547852,3697686,5152616,4402279), (1554436,3704567,5178539,4358004), (1561811,3712231,5206702,4307875), (1570506,3721197,5238802,4248043), (1581387,3732308,5277443,4172000), (1596067,3747101,5327109,4067349), (1617990,3768735,5396630,3906454), (1656271,3805098,5506598,3611647), (1747395,3883286,5721296,2831698), (1758448,4260260,0,0)]),
      (3, 5, -16406, [(1612214,0,0,0), (1715939,0,5175680,4362973), (1762057,0,5426081,3832701), (1787430,3586346,5532784,3532907), (1804182,3588048,5592872,3337449), (1817138,3590631,5634366,3188767), (1828360,3593437,5667500,3060671), (1839047,3596446,5696958,2938801), (1850166,3599809,5725672,2811768), (1862865,3603845,5756280,2666035), (1879032,3609129,5792167,2479047), (1902868,3616922,5839347,2199401), (1948390,3630691,5912194,1648723), (2000000,3665172,0,0)]),
      (3, 6, -16744, [(1675066,0,0,0), (1772002,0,5329120,4062938), (1821454,0,5555372,3461962), (1853246,0,5665784,3067528), (1876993,0,5734935,2768862), (1896999,0,5785636,2514532), (1915859,0,5827716,2272559), (1935915,0,5866847,2012874), (1960802,0,5907890,1687270), (2000000,0,5957980,1150463)]),
      (2, 2, -5111, [(643970,0,0,0), (693754,3678559,0,0), (719272,3735584,0,0), (736363,3772512,0,0), (749801,3800852,0,0), (761725,3825504,0,0), (773584,3849384,0,1999437), (787310,3875278,0,1995307), (806164,3908362,0,1984648), (838620,3960544,0,1956791), (879224,4078376,0,1851199)]),
      (2, 3, -7202, [(966538,0,0,0), (1015116,3602184,0,1832263), (1047688,3625442,0,1666975), (1079988,3647495,0,1494701), (1124730,3675102,0,1238823), (1238332,3724366,0,472696), (1318836,3938881,0,0)]),
      (2, 5, -7923, [(1061646,0,0,0), (1142237,0,0,1523096), (1211556,0,0,952851), (2000000,0,0,0)]),
      (2, 6, -9705, [(1271332,0,0,0), (2000000,0,0,0)]),
      (2, 7, -11488, [(1454091,0,0,0), (2000000,0,0,0)]),
      (0, 2, -2847, [(565166,0,0,0)])
    ]
  | 7 => [
      (3, 1, -6315, [(362883,0,0,0), (439612,3949676,0,0)]),
      (3, 2, -7798, [(736178,0,0,0), (872623,3800532,0,0), (879224,4307875,0,0)]),
      (3, 3, -9957, [(1116428,0,0,0), (1201460,3714143,0,0), (1279196,3849642,4351968,5137896), (1318836,4082680,4873666,4781413)]),
      (3, 4, -12248, [(1414264,0,0,0), (1477700,3605312,4684397,4955595), (1516002,3640420,4903154,4748804), (1549180,3671718,5048351,4563623), (1585951,3706089,5184186,4348125), (1638263,3753613,5348404,4019933), (1745485,3843824,5616130,3255620), (1758448,4243103,0,0)]),
      (3, 5, -14056, [(1608482,0,0,0), (1720575,0,5166408,4378941), (1776653,0,5436936,3804609), (1812675,3586999,5566945,3424463), (1843552,3592390,5655984,3106211), (1877777,3601380,5737987,2754505), (1928349,3616274,5835626,2223142), (2000000,3648593,5994781,408267)]),
      (3, 6, -14098, [(1645604,0,0,0), (1743143,0,5257844,4211134), (1795121,0,5489358,3661552), (1829684,0,5607419,3286705), (1856197,0,5683823,2994134), (1879012,0,5741278,2738897), (1900868,0,5789909,2491394), (1924361,0,5835786,2222128), (1953592,0,5884318,1882432), (2000000,0,5943564,1329662)]),
      (2, 2, -4312, [(672593,0,0,0), (753272,3709145,0,0), (829892,3832255,0,0), (879224,4041934,0,1889654)]),
      (2, 3, -5970, [(992519,0,0,0), (1065851,3613257,0,1754643), (1151873,3662270,0,1364810), (1318836,3761762,0,0)]),
      (0, 2, -2165, [(565166,0,0,0)]),
      (0, 3, -2634, [(565166,0,0,0)])
    ]
  | _ => []

/-- Verify all scale-`10^6` constants against the certified `FixedIv` constants. -/
def checkOcKConsts : Bool :=
  ocQLoK * S ≤ q30Iv.lo * ocK &&
  ocMLoK * S ≤ m30Iv.lo * ocK &&
  ocM2LoK * ocK ≤ ocMLoK * ocMLoK &&
  ocAlphaLoK * S ≤ alpha30Iv.lo * ocK &&
  alpha30Iv.hi * ocK ≤ ocAlphaHiK * S &&
  beta30Iv.hi * ocK ≤ ocBetaHiK * S &&
  ocA0LoK * S ≤ a0Iv.lo * ocK &&
  (FixedIv.scaleInt 3 sqrt3Iv).hi * ocK ≤ ocSq3HiK * S &&
  3141592 * S ≤ piLo * ocK

theorem checkOcKConsts_ok : checkOcKConsts = true := by decide +kernel

/-- Pure-integer scale-`10^6` partition checker per group `0..7` (no `FixedIv` trig/sqrt!). -/
def checkOcGroupPart (gid : Nat) : Bool :=
  let lHiK := ocGroupLHiK gid
  (ocGroupRows gid).all fun (capKind, m, tgtMilli, steps) =>
    checkPartK (ocEvalBinK lHiK capKind m (tgtMilli * 1000)) 0 (ocCapUpperK capKind m) steps

theorem checkOcPartG0_ok : checkOcGroupPart 0 = true := by decide +kernel
theorem checkOcPartG1_ok : checkOcGroupPart 1 = true := by decide +kernel
theorem checkOcPartG2_ok : checkOcGroupPart 2 = true := by decide +kernel
theorem checkOcPartG3_ok : checkOcGroupPart 3 = true := by decide +kernel
theorem checkOcPartG4_ok : checkOcGroupPart 4 = true := by decide +kernel
theorem checkOcPartG5_ok : checkOcGroupPart 5 = true := by decide +kernel
theorem checkOcPartG6_ok : checkOcGroupPart 6 = true := by decide +kernel
theorem checkOcPartG7_ok : checkOcGroupPart 7 = true := by decide +kernel

/-- Lookup `tgtMilli` in `ocGroupRows gid`. -/
def ocLookupTgt (gid capKind m : Nat) : Option Int :=
  match (ocGroupRows gid).find? (fun r => r.1 == capKind && r.2.1 == m) with
  | some r => some r.2.2.1
  | none => none

/-- Pure interval comparison step for `checkOcBudgetWith` (opaque constant intervals -> 0 WHNF in proofs). -/
def checkOcBudgetCmp (lIv cOrdIv twoPiIv a0I : FixedIv) (nOrd fRem : Nat) (sumM : Int) : Bool :=
  let totLo := FixedIv.add
    (FixedIv.add (FixedIv.scaleInt (nOrd : Int) cOrdIv) (FixedIv.mul lIv twoPiIv))
    (FixedIv.ofFrac sumM 1000)
  (FixedIv.scaleInt (fRem : Int) a0I).hi < totLo.lo

/-- Pure `Option Int` wrapper for `checkOcBudgetWith` (opaque `opt` -> 0 WHNF in proofs). -/
def checkOcBudgetWithAux (lIv cOrdIv : FixedIv) (nOrd fRem : Nat) (bonusMilli : Int)
    (capSumOpt : Option Int) : Bool :=
  match capSumOpt with
  | none => false
  | some capSumM =>
    checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem (capSumM + bonusMilli)

/-- Check that a budget combination `(gid, nOrd, fRem, bonusMilli, caps)` strictly exceeds
`fRem * A_0` given pre-evaluated `(lIv, cOrdIv) = ocGroupLineIv gid`. -/
def checkOcBudgetWith (gid : Nat) (lIv cOrdIv : FixedIv) (nOrd fRem : Nat) (bonusMilli : Int)
    (caps : List (Nat × Nat)) : Bool :=
  checkOcBudgetWithAux lIv cOrdIv nOrd fRem bonusMilli
    (caps.foldlM (fun acc (ck, m) =>
      match ocLookupTgt gid ck m with
      | some t => some (acc + t)
      | none => none) 0)

/-- Pure `Option (FixedIv × FixedIv)` wrapper for `checkOcGroupBudgets` (opaque `opt` -> 0 WHNF). -/
def checkOcGroupBudgetsAux (gid : Nat) (opt : Option (FixedIv × FixedIv))
    (items : List (Nat × Nat × Int × List (Nat × Nat))) : Bool :=
  match opt with
  | none => false
  | some (lIv, cOrdIv) =>
    lIv.hi * ocK ≤ ocGroupLHiK gid * S &&
    cOrdIv.hi ≤ a0Iv.lo &&
    items.all fun (nOrd, fRem, bonusMilli, caps) =>
      checkOcBudgetWith gid lIv cOrdIv nOrd fRem bonusMilli caps

/-- Helper running all budget checks + `lIv.hi ≤ ocGroupLHiK gid / ocK` for one group `gid`
with a single `ocGroupLineIv gid` call. -/
def checkOcGroupBudgets (gid : Nat) (items : List (Nat × Nat × Int × List (Nat × Nat))) : Bool :=
  checkOcGroupBudgetsAux gid (ocGroupLineIv gid) items

/-- Complete finite budget list per group `0..7` covering all open-chain configurations
(including universal `(3, 6)` tail rows for `m ≥ 6` and `G0 (2, 3)`). -/
def ocGroupBudgetList : Nat → List (Nat × Nat × Int × List (Nat × Nat))
  | 0 =>
    (13, 39, 199, [(2, 2)]) ::
    (12, 38, 199, [(2, 3)]) ::
    ([4, 5, 6].map fun m => (15 - m, 38 - m, (0 : Int), [(0, 3), (2, m)]))
  | 1 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (16 - m1 - m2, 32 - m1 - m2, (360 : Int), [(3, m1), (3, m2)]))
  | 2 =>
    ([2, 3].map fun m => (14 - m, 39 - m, (0 : Int), [(1, 2), (2, m)]))
  | 3 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (17 - m1 - m2, 31 - m1 - m2, (360 : Int), [(3, m1), (3, m2)])) ++
    ([2, 3].flatMap fun m => [
      (16 - m, 37 - m, (0 : Int), [(1, 2), (2, m)]),
      (14 - m, 36 - m, (0 : Int), [(1, 2), (0, 2), (2, m)]),
      (12 - m, 35 - m, (0 : Int), [(1, 2), (0, 2), (0, 2), (2, m)])])
  | 4 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (18 - m1 - m2, 30 - m1 - m2, (360 : Int), [(3, m1), (3, m2)])) ++
    ([1, 2, 3, 4, 5, 6].flatMap fun m => [
      (19 - m, 34 - m, (180 : Int), [(3, m)]),
      (17 - m, 33 - m, (180 : Int), [(3, m), (0, 2)]),
      (15 - m, 32 - m, (180 : Int), [(3, m), (0, 2), (0, 2)])]) ++
    ([2, 3].flatMap fun m => [
      (19 - m, 37 - m, (0 : Int), [(2, m)]),
      (17 - m, 36 - m, (0 : Int), [(2, m), (0, 2)]),
      (15 - m, 35 - m, (0 : Int), [(2, m), (0, 2), (0, 2)])])
  | 5 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (14 - m1 - m2, 31 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)])) ++
    ([2, 3].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (16 - m1 - m2, 35 - m1 - m2, (180 : Int), [(2, m1), (3, m2)])) ++
    ([2, 3].flatMap fun m1 => [2, 3].map fun m2 =>
      (16 - m1 - m2, 38 - m1 - m2, (0 : Int), [(2, m1), (2, m2)]))
  | 6 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (15 - m1 - m2, 30 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)])) ++
    ([2, 3].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (17 - m1 - m2, 34 - m1 - m2, (180 : Int), [(2, m1), (3, m2)])) ++
    ([2, 3].flatMap fun m1 => [2, 3].map fun m2 =>
      (17 - m1 - m2, 37 - m1 - m2, (0 : Int), [(2, m1), (2, m2)])) ++
    ([5, 6, 7].map fun m => (19 - m, 39 - m, (0 : Int), [(2, m)]))
  | 7 =>
    ([1, 2, 3, 4, 5, 6].flatMap fun m1 => [1, 2, 3, 4, 5, 6].flatMap fun m2 => [
      (16 - m1 - m2, 29 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 2)]),
      (15 - m1 - m2, 28 - m1 - m2, (360 : Int), [(3, m1), (3, m2), (0, 3)])]) ++
    ([2, 3].flatMap fun m1 => [1, 2, 3, 4, 5, 6].map fun m2 =>
      (18 - m1 - m2, 33 - m1 - m2, (180 : Int), [(2, m1), (3, m2)])) ++
    ([2, 3].flatMap fun m1 => [2, 3].map fun m2 =>
      (18 - m1 - m2, 36 - m1 - m2, (0 : Int), [(2, m1), (2, m2)]))
  | _ => []

theorem checkOcBudgetsG0_ok : checkOcGroupBudgets 0 (ocGroupBudgetList 0) = true := by decide +kernel
theorem checkOcBudgetsG1_ok : checkOcGroupBudgets 1 (ocGroupBudgetList 1) = true := by decide +kernel
theorem checkOcBudgetsG2_ok : checkOcGroupBudgets 2 (ocGroupBudgetList 2) = true := by decide +kernel
theorem checkOcBudgetsG3_ok : checkOcGroupBudgets 3 (ocGroupBudgetList 3) = true := by decide +kernel
theorem checkOcBudgetsG4_ok : checkOcGroupBudgets 4 (ocGroupBudgetList 4) = true := by decide +kernel
theorem checkOcBudgetsG5_ok : checkOcGroupBudgets 5 (ocGroupBudgetList 5) = true := by decide +kernel
theorem checkOcBudgetsG6_ok : checkOcGroupBudgets 6 (ocGroupBudgetList 6) = true := by decide +kernel
theorem checkOcBudgetsG7_ok : checkOcGroupBudgets 7 (ocGroupBudgetList 7) = true := by decide +kernel

/-! ## Section 3B: Open-Chain Soundness, Cap Extraction, Fan & Pocket Exclusions -/

/-! #### Elementary Soundness of Scale-`10^6` Trig & Cap Partition Verifier -/

private lemma ffc_nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t ∧ 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hd t ht.1).1.continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht).1).1.differentiableAt.differentiableWithinAt
    · intro t ht
      have hdt := hd t (interior_subset ht).1
      rw [hdt.1.deriv]; exact hdt.2
  have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rwa [hf0] at h

private lemma ffc_sin_cos_taylor {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 ≤ Real.sin x ∧
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hpow : ∀ (n : ℕ) (c t : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * t ^ n / c) t := fun n c t => by
    have h := (hasDerivAt_pow (n + 1) t).div_const c
    simpa only [Nat.add_sub_cancel] using h
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - Real.cos t := fun t _ => sub_nonneg.mpr (Real.cos_le_one t)
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    ffc_nonneg_of_deriv_nonneg (by simp) fun t ht =>
      ⟨(hasDerivAt_id' t).fun_sub (Real.hasDerivAt_sin t), h0 t ht⟩
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h1 t ht⟩
      have hd := (Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t))
      exact hd.congr_deriv (by push_cast; ring)
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h2 t ht⟩
      have hd := (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub (hpow 2 6 t))
      exact hd.congr_deriv (by push_cast; ring)
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h3 t ht⟩
      have hd := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t)).fun_add (hpow 3 24 t)).fun_sub
        (Real.hasDerivAt_cos t)
      exact hd.congr_deriv (by push_cast; ring)
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h4 t ht⟩
      have hd := (((hasDerivAt_id' t).fun_sub (hpow 2 6 t)).fun_add (hpow 4 120 t)).fun_sub
        (Real.hasDerivAt_sin t)
      exact hd.congr_deriv (by push_cast; ring)
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h5 t ht⟩
      have hd := (Real.hasDerivAt_cos t).fun_sub
        ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t)).fun_add (hpow 3 24 t)).fun_sub (hpow 5 720 t))
      exact hd.congr_deriv (by push_cast; ring)
  have h7 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h6 t ht⟩
      have hd := (Real.hasDerivAt_sin t).fun_sub
        ((((hasDerivAt_id' t).fun_sub (hpow 2 6 t)).fun_add (hpow 4 120 t)).fun_sub (hpow 6 5040 t))
      exact hd.congr_deriv (by push_cast; ring)
  have h8 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h7 t ht⟩
      have hd := (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t)).fun_add (hpow 3 24 t)).fun_sub
        (hpow 5 720 t)).fun_add (hpow 7 40320 t)).fun_sub (Real.hasDerivAt_cos t)
      exact hd.congr_deriv (by push_cast; ring)
  have h9 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h8 t ht⟩
      have hd := (((((hasDerivAt_id' t).fun_sub (hpow 2 6 t)).fun_add (hpow 4 120 t)).fun_sub
        (hpow 6 5040 t)).fun_add (hpow 8 362880 t)).fun_sub (Real.hasDerivAt_sin t)
      exact hd.congr_deriv (by push_cast; ring)
  have h10 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h9 t ht⟩
      have hd := (Real.hasDerivAt_cos t).fun_sub
        ((((((hasDerivAt_const t (1 : ℝ)).fun_sub (hpow 1 2 t)).fun_add (hpow 3 24 t)).fun_sub
          (hpow 5 720 t)).fun_add (hpow 7 40320 t)).fun_sub (hpow 9 3628800 t))
      exact hd.congr_deriv (by push_cast; ring)
  have h11 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) :=
    ffc_nonneg_of_deriv_nonneg (by norm_num) fun t ht => by
      refine ⟨?_, h10 t ht⟩
      have hd := (Real.hasDerivAt_sin t).fun_sub
        ((((((hasDerivAt_id' t).fun_sub (hpow 2 6 t)).fun_add (hpow 4 120 t)).fun_sub
          (hpow 6 5040 t)).fun_add (hpow 8 362880 t)).fun_sub (hpow 10 39916800 t))
      exact hd.congr_deriv (by push_cast; ring)
  exact ⟨by linarith [h11 x hx], by linarith [h6 x hx], by linarith [h8 x hx]⟩

private lemma ocK_pos_real : (0 : ℝ) < (ocK : ℝ) := by norm_num [ocK]

private lemma ffc_fdivPos_le {a d : Int} (hd : 0 < d) :
    ((fdivPos a d : Int) : ℝ) ≤ (a : ℝ) / (d : ℝ) :=
  fdivPos_le_real a d hd

private lemma ffc_le_cdivPos {a d : Int} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((cdivPos a d : Int) : ℝ) :=
  real_le_cdivPos a d hd

private lemma ffc_pow_step_lo {a x : Int} {r : ℝ} (hx : 0 ≤ x)
    (ha : (a : ℝ) / (ocK : ℝ) ≤ r) :
    ((fdivPos (a * x) ocK : Int) : ℝ) / (ocK : ℝ) ≤ r * ((x : ℝ) / (ocK : ℝ)) := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
  have h1 : ((fdivPos (a * x) ocK : Int) : ℝ) ≤ ((a * x : Int) : ℝ) / (ocK : ℝ) :=
    ffc_fdivPos_le (by decide : (0 : Int) < ocK)
  have h2 : ((a * x : Int) : ℝ) / (ocK : ℝ) / (ocK : ℝ) = ((a : ℝ) / (ocK : ℝ)) * ((x : ℝ) / (ocK : ℝ)) := by
    push_cast; ring
  have hxR : (0 : ℝ) ≤ (x : ℝ) / (ocK : ℝ) := div_nonneg (by exact_mod_cast hx) hK.le
  calc ((fdivPos (a * x) ocK : Int) : ℝ) / (ocK : ℝ)
      ≤ ((a * x : Int) : ℝ) / (ocK : ℝ) / (ocK : ℝ) := div_le_div_of_nonneg_right h1 hK.le
    _ = ((a : ℝ) / (ocK : ℝ)) * ((x : ℝ) / (ocK : ℝ)) := h2
    _ ≤ r * ((x : ℝ) / (ocK : ℝ)) := mul_le_mul_of_nonneg_right ha hxR

private lemma ffc_pow_step_hi {a x : Int} {r : ℝ} (hx : 0 ≤ x)
    (ha : r ≤ (a : ℝ) / (ocK : ℝ)) :
    r * ((x : ℝ) / (ocK : ℝ)) ≤ ((cdivPos (a * x) ocK : Int) : ℝ) / (ocK : ℝ) := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
  have h1 : ((a * x : Int) : ℝ) / (ocK : ℝ) ≤ ((cdivPos (a * x) ocK : Int) : ℝ) :=
    ffc_le_cdivPos (by decide : (0 : Int) < ocK)
  have h2 : ((a * x : Int) : ℝ) / (ocK : ℝ) / (ocK : ℝ) = ((a : ℝ) / (ocK : ℝ)) * ((x : ℝ) / (ocK : ℝ)) := by
    push_cast; ring
  have hxR : (0 : ℝ) ≤ (x : ℝ) / (ocK : ℝ) := div_nonneg (by exact_mod_cast hx) hK.le
  calc r * ((x : ℝ) / (ocK : ℝ))
      ≤ ((a : ℝ) / (ocK : ℝ)) * ((x : ℝ) / (ocK : ℝ)) := mul_le_mul_of_nonneg_right ha hxR
    _ = ((a * x : Int) : ℝ) / (ocK : ℝ) / (ocK : ℝ) := h2.symm
    _ ≤ ((cdivPos (a * x) ocK : Int) : ℝ) / (ocK : ℝ) := div_le_div_of_nonneg_right h1 hK.le

private lemma ocFastTrig_sound {x : Int} (hx : 0 ≤ x) :
    ((ocFastSinLo x : Int) : ℝ) / (ocK : ℝ) ≤ Real.sin ((x : ℝ) / (ocK : ℝ)) ∧
    ((ocFastCosLo x : Int) : ℝ) / (ocK : ℝ) ≤ Real.cos ((x : ℝ) / (ocK : ℝ)) ∧
    Real.cos ((x : ℝ) / (ocK : ℝ)) ≤ ((ocFastCosHi x : Int) : ℝ) / (ocK : ℝ) := by
  set r : ℝ := (x : ℝ) / (ocK : ℝ)
  have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
  have hr : 0 ≤ r := div_nonneg (by exact_mod_cast hx) hK.le
  have ht := ffc_sin_cos_taylor hr
  set lo2 := fdivPos (x * x) ocK;       set hi2 := cdivPos (x * x) ocK
  set lo3 := fdivPos (lo2 * x) ocK;     set hi3 := cdivPos (hi2 * x) ocK
  set lo4 := fdivPos (lo3 * x) ocK;     set hi4 := cdivPos (hi3 * x) ocK
  set lo5 := fdivPos (lo4 * x) ocK;     set hi5 := cdivPos (hi4 * x) ocK
  set lo6 := fdivPos (lo5 * x) ocK;     set hi6 := cdivPos (hi5 * x) ocK
  set lo7 := fdivPos (lo6 * x) ocK;     set hi7 := cdivPos (hi6 * x) ocK
  set lo8 := fdivPos (lo7 * x) ocK;     set hi8 := cdivPos (hi7 * x) ocK
  set lo9 := fdivPos (lo8 * x) ocK;     set hi9 := cdivPos (hi8 * x) ocK
  set hi10 := cdivPos (hi9 * x) ocK
  set hi11 := cdivPos (hi10 * x) ocK
  have hlo2 : (lo2 : ℝ) / ocK ≤ r ^ 2 := by simpa [_root_.sq] using ffc_pow_step_lo hx (le_rfl : (x : ℝ) / ocK ≤ r)
  have hhi2 : r ^ 2 ≤ (hi2 : ℝ) / ocK := by simpa [_root_.sq] using ffc_pow_step_hi hx (le_rfl : r ≤ (x : ℝ) / ocK)
  have hlo3 : (lo3 : ℝ) / ocK ≤ r ^ 3 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo2
  have hhi3 : r ^ 3 ≤ (hi3 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi2
  have hlo4 : (lo4 : ℝ) / ocK ≤ r ^ 4 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo3
  have hhi4 : r ^ 4 ≤ (hi4 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi3
  have hlo5 : (lo5 : ℝ) / ocK ≤ r ^ 5 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo4
  have hhi5 : r ^ 5 ≤ (hi5 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi4
  have hlo6 : (lo6 : ℝ) / ocK ≤ r ^ 6 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo5
  have hhi6 : r ^ 6 ≤ (hi6 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi5
  have hlo7 : (lo7 : ℝ) / ocK ≤ r ^ 7 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo6
  have hhi7 : r ^ 7 ≤ (hi7 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi6
  have hlo8 : (lo8 : ℝ) / ocK ≤ r ^ 8 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo7
  have hhi8 : r ^ 8 ≤ (hi8 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi7
  have hlo9 : (lo9 : ℝ) / ocK ≤ r ^ 9 := by simpa [pow_succ] using ffc_pow_step_lo hx hlo8
  have hhi9 : r ^ 9 ≤ (hi9 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi8
  have hhi10 : r ^ 10 ≤ (hi10 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi9
  have hhi11 : r ^ 11 ≤ (hi11 : ℝ) / ocK := by simpa [pow_succ] using ffc_pow_step_hi hx hhi10
  have hd_lo : ∀ (a d : Int) (t : ℝ), (0 : Int) < d → (a : ℝ) / ocK ≤ t →
      ((fdivPos a d : Int) : ℝ) / ocK ≤ t / (d : ℝ) := fun a d t hd ha => by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right (ffc_fdivPos_le hd (a := a)) hK.le
    rw [div_right_comm] at h1
    exact h1.trans (div_le_div_of_nonneg_right ha hdR.le)
  have hd_hi : ∀ (a d : Int) (t : ℝ), (0 : Int) < d → t ≤ (a : ℝ) / ocK →
      t / (d : ℝ) ≤ ((cdivPos a d : Int) : ℝ) / ocK := fun a d t hd ha => by
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right (ffc_le_cdivPos hd (a := a)) hK.le
    rw [div_right_comm] at h1
    exact (div_le_div_of_nonneg_right ha hdR.le).trans h1
  refine ⟨?_, ?_, ?_⟩
  · unfold ocFastSinLo
    change ((x - cdivPos hi3 6 + fdivPos lo5 120 - cdivPos hi7 5040 + fdivPos lo9 362880 -
      cdivPos hi11 39916800 : Int) : ℝ) / (ocK : ℝ) ≤ Real.sin r
    push_cast
    have hc3 := hd_hi hi3 6 (r ^ 3) (by decide) hhi3
    have hl5 := hd_lo lo5 120 (r ^ 5) (by decide) hlo5
    have hc7 := hd_hi hi7 5040 (r ^ 7) (by decide) hhi7
    have hl9 := hd_lo lo9 362880 (r ^ 9) (by decide) hlo9
    have hc11 := hd_hi hi11 39916800 (r ^ 11) (by decide) hhi11
    norm_num at hc3 hl5 hc7 hl9 hc11
    have hdiv : ((x : ℝ) - (cdivPos hi3 6 : ℝ) + (fdivPos lo5 120 : ℝ) - (cdivPos hi7 5040 : ℝ) +
        (fdivPos lo9 362880 : ℝ) - (cdivPos hi11 39916800 : ℝ)) / (ocK : ℝ) =
        r - (cdivPos hi3 6 : ℝ) / ocK + (fdivPos lo5 120 : ℝ) / ocK - (cdivPos hi7 5040 : ℝ) / ocK +
        (fdivPos lo9 362880 : ℝ) / ocK - (cdivPos hi11 39916800 : ℝ) / ocK := by dsimp [r]; ring
    rw [hdiv]; linarith only [ht.1, hc3, hl5, hc7, hl9, hc11]
  · unfold ocFastCosLo
    change ((ocK - cdivPos hi2 2 + fdivPos lo4 24 - cdivPos hi6 720 : Int) : ℝ) / (ocK : ℝ) ≤ Real.cos r
    push_cast
    have hc2 := hd_hi hi2 2 (r ^ 2) (by decide) hhi2
    have hl4 := hd_lo lo4 24 (r ^ 4) (by decide) hlo4
    have hc6 := hd_hi hi6 720 (r ^ 6) (by decide) hhi6
    norm_num at hc2 hl4 hc6
    have hdiv : ((ocK : ℝ) - (cdivPos hi2 2 : ℝ) + (fdivPos lo4 24 : ℝ) - (cdivPos hi6 720 : ℝ)) / (ocK : ℝ) =
        1 - (cdivPos hi2 2 : ℝ) / ocK + (fdivPos lo4 24 : ℝ) / ocK - (cdivPos hi6 720 : ℝ) / ocK := by
      field_simp [hK.ne']
    rw [hdiv]; linarith only [ht.2.1, hc2, hl4, hc6]
  · unfold ocFastCosHi
    change Real.cos r ≤
      ((ocK - fdivPos lo2 2 + cdivPos hi4 24 - fdivPos lo6 720 + cdivPos hi8 40320 : Int) : ℝ) / (ocK : ℝ)
    push_cast
    have hl2 := hd_lo lo2 2 (r ^ 2) (by decide) hlo2
    have hc4 := hd_hi hi4 24 (r ^ 4) (by decide) hhi4
    have hl6 := hd_lo lo6 720 (r ^ 6) (by decide) hlo6
    have hc8 := hd_hi hi8 40320 (r ^ 8) (by decide) hhi8
    norm_num at hl2 hc4 hl6 hc8
    have hdiv : ((ocK : ℝ) - (fdivPos lo2 2 : ℝ) + (cdivPos hi4 24 : ℝ) - (fdivPos lo6 720 : ℝ) +
        (cdivPos hi8 40320 : ℝ)) / (ocK : ℝ) =
        1 - (fdivPos lo2 2 : ℝ) / ocK + (cdivPos hi4 24 : ℝ) / ocK - (fdivPos lo6 720 : ℝ) / ocK +
        (cdivPos hi8 40320 : ℝ) / ocK := by field_simp [hK.ne']
    rw [hdiv]; linarith only [ht.2.2, hl2, hc4, hl6, hc8]

/-- Pure elementary (zero-calculus) proof that `threeEdgeFbar3` is antitone on `[0, 6]`. -/
private theorem ffc_threeEdgeFbar3_anti : AntitoneOn threeEdgeFbar3 (Set.Icc 0 6) := by
  have h46 : ∀ {x y : ℝ}, 4 ≤ x → x ≤ y → y ≤ 6 → threeEdgeCapF3 y ≤ threeEdgeCapF3 x := by
    intro x y hx4 hxy hy6
    unfold threeEdgeCapF3
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    set u := x - 4; set v := y - 4
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have huv : u ≤ v := by dsimp [u, v]; linarith
    have hv2 : v ≤ 2 := by dsimp [v]; linarith
    have hux : (x + 2) ^ 3 * (6 - x) = 432 - 72 * u ^ 2 - 16 * u ^ 3 - u ^ 4 := by dsimp [u]; ring
    have huy : (y + 2) ^ 3 * (6 - y) = 432 - 72 * v ^ 2 - 16 * v ^ 3 - v ^ 4 := by dsimp [v]; ring
    rw [hux, huy]
    have h2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu0 huv 2
    have h3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu0 huv 3
    have h4 : u ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hu0 huv 4
    linarith only [h2, h3, h4]
  have hf4 : threeEdgeCapF3 4 = 3 * Real.sqrt 3 := by
    unfold threeEdgeCapF3
    have h1 : ((4 : ℝ) + 2) ^ 3 * (6 - 4) = 144 * 3 := by norm_num
    rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 144 = 12 by norm_num]; ring
  intro x hx y hy hxy
  unfold threeEdgeFbar3
  split_ifs with hy4 hx4 hx4
  · exact le_rfl
  · exfalso; linarith
  · rw [← hf4]; exact h46 le_rfl (by linarith) hy.2
  · exact h46 (by linarith) hxy hy.2

/-- Concave-sine endpoint lower bound on `[a, b] ⊆ [0, π]` for any `P ≥ 0, L ∈ ℝ`. -/
private lemma ffc_concave_sin_min {a b d P L : ℝ}
    (ha0 : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b) (hbpi : b ≤ Real.pi) (hP : 0 ≤ P) :
    min (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b) ≤ P * Real.sin d / 2 - L * d := by
  by_cases hab : a = b
  · have hda : d = a := le_antisymm (hab ▸ hdb) had
    rw [hda]; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (had.trans hdb) hab
    set t : ℝ := (d - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hd_eq : (1 - t) * a + t * b = d := by dsimp [t]; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
    have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
      apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) Real.continuous_sin.continuousOn
      · exact Real.differentiable_sin.differentiableOn
      · have hds : deriv Real.sin = Real.cos := by funext x; exact (Real.hasDerivAt_sin x).deriv
        rw [hds]; exact Real.differentiable_cos.differentiableOn
      · intro x hx; rw [interior_Icc] at hx
        have hds : deriv Real.sin = Real.cos := by funext y; exact (Real.hasDerivAt_sin y).deriv
        change deriv (deriv Real.sin) x ≤ 0
        rw [hds, (Real.hasDerivAt_cos x).deriv]
        exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)
    have hsin := hconc.2 ⟨ha0, hlt.le.trans hbpi⟩ ⟨ha0.trans hlt.le, hbpi⟩
      (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
    simp only [smul_eq_mul] at hsin
    rw [hd_eq] at hsin
    have hP2 : (1 - t) * (P * Real.sin a / 2 - L * a) + t * (P * Real.sin b / 2 - L * b) ≤
        P * Real.sin d / 2 - L * d := by
      have hm := mul_le_mul_of_nonneg_left hsin (show 0 ≤ P / 2 by linarith)
      have hL : (1 - t) * (L * a) + t * (L * b) = L * d := by
        rw [← hd_eq]; ring
      linarith
    have hmn1 := mul_le_mul_of_nonneg_left (min_le_left (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b))
      (show 0 ≤ 1 - t by linarith)
    have hmn2 := mul_le_mul_of_nonneg_left (min_le_right (P * Real.sin a / 2 - L * a) (P * Real.sin b / 2 - L * b)) ht0
    linarith

private lemma ffc_M0_nonneg : 0 ≤ M0 := by
  have := Q0_gt_four; unfold M0 Q0 at *; linarith

private lemma ffc_radialRho_zero : radialRho upperRadius 0 = M0 := by
  rw [DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_cos_sub_sqrt]
  simp only [Real.cos_zero, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    Real.sqrt_sq upperRadius_pos.le]
  unfold M0 Q0; field_simp [upperRadius_pos.ne']

/-- Certified real inequalities for all scale-`10^6` constants from `checkOcKConsts_ok`. -/
private lemma ocKConsts_sound :
    (ocQLoK : ℝ) / ocK ≤ Q0 ∧
    (ocMLoK : ℝ) / ocK ≤ M0 ∧
    (ocM2LoK : ℝ) / ocK ≤ M0 ^ 2 ∧
    (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius ∧
    Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK ∧
    2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK ∧
    (ocA0LoK : ℝ) / ocK ≤ A0 ∧
    3 * Real.sqrt 3 ≤ (ocSq3HiK : ℝ) / ocK ∧
    (3141592 : ℝ) / ocK ≤ Real.pi := by
  have hchk := checkOcKConsts_ok
  unfold checkOcKConsts at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have h_le_S : ∀ {a b : Int}, a * S ≤ b * ocK → (a : ℝ) / ocK ≤ (b : ℝ) / S := fun hab => by
    rw [div_le_div_iff₀ hK hS]; exact_mod_cast hab
  have h_S_le : ∀ {a b : Int}, a * ocK ≤ b * S → (a : ℝ) / S ≤ (b : ℝ) / ocK := fun hab => by
    rw [div_le_div_iff₀ hS hK]; exact_mod_cast hab
  have hQ : (ocQLoK : ℝ) / ocK ≤ Q0 := (h_le_S h1).trans q30Iv_contains.1
  have hM : (ocMLoK : ℝ) / ocK ≤ M0 := (h_le_S h2).trans m30Iv_contains.1
  have hM2 : (ocM2LoK : ℝ) / ocK ≤ M0 ^ 2 := by
    have hm_nn : (0 : ℝ) ≤ (ocMLoK : ℝ) / ocK := by norm_num [ocMLoK, ocK]
    have hsq : (ocM2LoK : ℝ) / ocK ≤ ((ocMLoK : ℝ) / ocK) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hK (sq_pos_of_pos hK)]
      have h3' : ((ocM2LoK * ocK : Int) : ℝ) ≤ ((ocMLoK * ocMLoK : Int) : ℝ) := by exact_mod_cast h3
      push_cast at h3'; nlinarith only [h3', hK]
    exact hsq.trans (by nlinarith only [hM, hm_nn])
  have hAl : (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius := (h_le_S h4).trans alpha30Iv_contains.1
  have hAh : Real.arcsin upperRadius ≤ (ocAlphaHiK : ℝ) / ocK := alpha30Iv_contains.2.trans (h_S_le h5)
  have hBh : 2 * Real.arcsin (1 / M0) ≤ (ocBetaHiK : ℝ) / ocK := beta30Iv_contains.2.trans (h_S_le h6)
  have hA0 : (ocA0LoK : ℝ) / ocK ≤ A0 := (h_le_S h7).trans a0Iv_contains.1
  have hSq3 : 3 * Real.sqrt 3 ≤ (ocSq3HiK : ℝ) / ocK := by
    have h3s : (FixedIv.scaleInt 3 sqrt3Iv).Contains (3 * Real.sqrt 3) := by
      simpa using FixedIv.scaleInt_contains 3 sqrt3Iv_contains
    exact h3s.2.trans (h_S_le h8)
  have hPi : (3141592 : ℝ) / ocK ≤ Real.pi := (h_le_S h9).trans FixedIv.pi_contains.1
  exact ⟨hQ, hM, hM2, hAl, hAh, hBh, hA0, hSq3, hPi⟩

/-- Target cap function indexed by `capKind ∈ {0, 1, 2, 3}` and span `m`. -/
noncomputable def ocCapFn (capKind m : Nat) (d : ℝ) : ℝ :=
  if capKind = 0 then earCapFn 0 d
  else if capKind = 1 then earCapFn 1 d
  else if capKind = 2 then twoEdgePsi m d
  else threeEdgePsi m d

/-- Soundness of one scale-`10^6` bin check `ocEvalBinK`:
for every `d ∈ [aK/K, bK/K]` inside the cap domain (`d ≤ 2 m α` for `ck ∈ {2, 3}`,
`threeEdgeZ m d ≤ 4` for `ck = 2`, `threeEdgeZ m d ≤ 9` for `ck = 3`),
`tgtK / K < ocCapFn capKind m d - (lHiK / K) * d`. -/
theorem ocEvalBinK_sound {lHiK tgtK aK bK wRhoK wXK wFK : Int} {capKind m : Nat}
    (hck : capKind = 0 ∨ capKind = 1 ∨ capKind = 2 ∨ capKind = 3)
    (hm1 : capKind = 2 ∨ capKind = 3 → 1 ≤ m)
    (hok : ocEvalBinK lHiK capKind m tgtK aK bK wRhoK wXK wFK = true)
    {d : ℝ} (had : (aK : ℝ) / ocK ≤ d) (hdb : d ≤ (bK : ℝ) / ocK)
    (hdom : (capKind = 2 → d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius ∧ threeEdgeZ m d ≤ 4) ∧
            (capKind = 3 → d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius ∧ threeEdgeZ m d ≤ 9)) :
    (tgtK : ℝ) / ocK < ocCapFn capKind m d - ((lHiK : ℝ) / ocK) * d := by
  have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
  have hC := ocKConsts_sound
  unfold ocEvalBinK at hok
  by_cases hbad : (bK < aK || aK < 0 || 3141592 < bK) = true
  · simp [hbad] at hok
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
  have hnot : ¬ (bK < aK ∨ aK < 0 ∨ 3141592 < bK) := by simpa [Bool.or_eq_true, or_assoc] using hbad
  have ha0 : 0 ≤ aK := by omega
  have hab : aK ≤ bK := by omega
  have hb0 : 0 ≤ bK := by omega
  have hbpi_int : bK ≤ 3141592 := by omega
  have haR : (0 : ℝ) ≤ (aK : ℝ) / ocK := div_nonneg (by exact_mod_cast ha0) hK.le
  have hbpi : (bK : ℝ) / ocK ≤ Real.pi :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hbpi_int) hK.le).trans hC.2.2.2.2.2.2.2.2
  have hsinA := (ocFastTrig_sound ha0).1
  have hsinB := (ocFastTrig_sound hb0).1
  have hcosHiA := (ocFastTrig_sound ha0).2.2
  have hend_le : ∀ {pLoK : Int} {P : ℝ}, 0 ≤ pLoK → (pLoK : ℝ) / ocK ≤ P →
      ((min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
            (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK) : Int) : ℝ) / ocK ≤
        P * Real.sin d / 2 - ((lHiK : ℝ) / ocK) * d := by
    intro pLoK P hp0 hpP
    have hpR0 : (0 : ℝ) ≤ (pLoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hp0) hK.le
    have hP0 : 0 ≤ P := hpR0.trans hpP
    have h_end : ∀ (xK : Int), 0 ≤ xK → (xK : ℝ) / ocK ≤ Real.pi →
        ((ocFastSinLo xK : Int) : ℝ) / ocK ≤ Real.sin ((xK : ℝ) / ocK) →
        ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 - cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK ≤
          P * Real.sin ((xK : ℝ) / ocK) / 2 - ((lHiK : ℝ) / ocK) * ((xK : ℝ) / ocK) := by
      intro xK hxK hxpi hsx
      have h1 : ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 : Int) : ℝ) / ocK ≤
          ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) / 2 := by
        have ha1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < 2)
          (a := fdivPos (pLoK * ocFastSinLo xK) ocK)) hK.le
        have ha2 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < ocK)
          (a := pLoK * ocFastSinLo xK)) hK.le
        have ha3 : ((pLoK * ocFastSinLo xK : Int) : ℝ) / ocK / ocK =
            ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) := by push_cast; ring
        rw [div_right_comm] at ha1; rw [ha3] at ha2
        exact ha1.trans (div_le_div_of_nonneg_right ha2 (by norm_num))
      have hsin_nn : 0 ≤ Real.sin ((xK : ℝ) / ocK) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by exact_mod_cast hxK) hK.le) hxpi
      have h1' : ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) / 2 ≤
          P * Real.sin ((xK : ℝ) / ocK) / 2 := by
        have hstep1 : ((pLoK : ℝ) / ocK) * ((ocFastSinLo xK : ℝ) / ocK) ≤
            ((pLoK : ℝ) / ocK) * Real.sin ((xK : ℝ) / ocK) := mul_le_mul_of_nonneg_left hsx hpR0
        have hstep2 : ((pLoK : ℝ) / ocK) * Real.sin ((xK : ℝ) / ocK) ≤
            P * Real.sin ((xK : ℝ) / ocK) := mul_le_mul_of_nonneg_right hpP hsin_nn
        linarith
      have h2 : ((lHiK : ℝ) / ocK) * ((xK : ℝ) / ocK) ≤ ((cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK := by
        have hc := div_le_div_of_nonneg_right (ffc_le_cdivPos (by decide : (0 : Int) < ocK) (a := lHiK * xK)) hK.le
        have hc2 : ((lHiK * xK : Int) : ℝ) / ocK / ocK = ((lHiK : ℝ) / ocK) * ((xK : ℝ) / ocK) := by push_cast; ring
        rwa [hc2] at hc
      have hsub : ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 - cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK =
          ((fdivPos (fdivPos (pLoK * ocFastSinLo xK) ocK) 2 : Int) : ℝ) / ocK -
          ((cdivPos (lHiK * xK) ocK : Int) : ℝ) / ocK := by push_cast; ring
      rw [hsub]; linarith
    have hA := h_end aK ha0 ((div_le_div_of_nonneg_right (by exact_mod_cast hab) hK.le).trans hbpi) hsinA
    have hB := h_end bK hb0 hbpi hsinB
    have hmin_cast : ((min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
            (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK) : Int) : ℝ) / ocK =
        min (((fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK : Int) : ℝ) / ocK)
            (((fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK : Int) : ℝ) / ocK) := by
      rw [Int.cast_min, min_div_div_right hK.le]
    rw [hmin_cast]
    exact (min_le_min hA hB).trans (ffc_concave_sin_min haR had hdb hbpi hP0)
  by_cases hck01 : (capKind == 0 || capKind == 1) = true
  · simp only [hck01, ↓reduceIte] at hok
    have hbase := hend_le (by decide : (0 : Int) ≤ ocM2LoK) hC.2.2.1
    set baseLo := min (fdivPos (fdivPos (ocM2LoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
      (fdivPos (fdivPos (ocM2LoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK)
    rcases (by simpa [Bool.or_eq_true, beq_iff_eq] using hck01 : capKind = 0 ∨ capKind = 1) with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK :=
        div_lt_div_of_pos_right (by exact_mod_cast hok) hK
      unfold ocCapFn earCapFn; simp only [↓reduceIte, zero_ne_one, false_and, add_zero]
      linarith
    · simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hok
      unfold ocCapFn earCapFn; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, true_and]
      have htax_nn : 0 ≤ if 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 then
          A0 - capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) else 0 := by
        split_ifs with h3
        · have hz_le4 : min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) ≤ 4 := min_le_left _ _
          have hz_ge0 : 0 ≤ min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2) := le_min (by norm_num) (by positivity)
          set z := min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)
          have hl2 : Real.sqrt z ≤ 2 := by
            have hsq : Real.sqrt z ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt hz_ge0]; linarith
            nlinarith [Real.sqrt_nonneg z]
          have h := ffc_edgeFaceTax_nonneg (Real.sqrt_nonneg z) hl2
          unfold edgeFaceTax at h; rwa [Real.sq_sqrt hz_ge0] at h
        · exact le_rfl
      set sHalf := ocFastSinLo (fdivPos aK 2)
      by_cases hsH : sHalf ≤ 0
      · simp only [hsH, ↓reduceIte, decide_eq_true_eq] at hok
        have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK :=
          div_lt_div_of_pos_right (by exact_mod_cast hok) hK
        linarith
      · simp only [hsH, ↓reduceIte] at hok
        have hsH_pos : 0 < sHalf := not_le.mp hsH
        have haHalf_nn : 0 ≤ fdivPos aK 2 := by unfold fdivPos; omega
        have haHalf_le : ((fdivPos aK 2 : Int) : ℝ) / ocK ≤ d / 2 := by
          have h1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < 2) (a := aK)) hK.le
          rw [div_right_comm] at h1
          exact h1.trans (div_le_div_of_nonneg_right had (by norm_num))
        have hsinHalf_le : (sHalf : ℝ) / ocK ≤ Real.sin (d / 2) := by
          have h1 := (ocFastTrig_sound haHalf_nn).1
          have hmono : Real.sin (((fdivPos aK 2 : Int) : ℝ) / ocK) ≤ Real.sin (d / 2) := by
            apply Real.sin_le_sin_of_le_of_le_pi_div_two
            · linarith [Real.pi_pos, div_nonneg (show (0 : ℝ) ≤ (fdivPos aK 2 : Int) by exact_mod_cast haHalf_nn) hK.le]
            · linarith [hdb.trans hbpi]
            · exact haHalf_le
          exact h1.trans hmono
        set zLo := 4 * fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK
        have hzLo_le : (zLo : ℝ) / ocK ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
          have hs_nn : (0 : ℝ) ≤ (sHalf : ℝ) / ocK := div_nonneg (by exact_mod_cast hsH_pos.le) hK.le
          have hs2 : ((fdivPos (sHalf * sHalf) ocK : Int) : ℝ) / ocK ≤ Real.sin (d / 2) ^ 2 := by
            have h1 := ffc_pow_step_lo hsH_pos.le (le_rfl : (sHalf : ℝ) / ocK ≤ (sHalf : ℝ) / ocK)
            have h2 : ((sHalf : ℝ) / ocK) * ((sHalf : ℝ) / ocK) ≤ Real.sin (d / 2) ^ 2 := by
              rw [_root_.sq]; exact mul_le_mul hsinHalf_le hsinHalf_le hs_nn (hs_nn.trans hsinHalf_le)
            exact h1.trans h2
          have hs2_nn : (0 : ℝ) ≤ ((fdivPos (sHalf * sHalf) ocK : Int) : ℝ) / ocK := by
            have hnn : 0 ≤ fdivPos (sHalf * sHalf) ocK := by
              unfold fdivPos; exact Int.ediv_nonneg (mul_nonneg hsH_pos.le hsH_pos.le) (by decide)
            exact div_nonneg (by exact_mod_cast hnn) hK.le
          have hm_le : ((fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK : Int) : ℝ) / ocK ≤
              M0 ^ 2 * Real.sin (d / 2) ^ 2 := by
            have h1 := div_le_div_of_nonneg_right
              (ffc_fdivPos_le (by decide : (0 : Int) < ocK) (a := ocM2LoK * fdivPos (sHalf * sHalf) ocK)) hK.le
            have h2 : ((ocM2LoK * fdivPos (sHalf * sHalf) ocK : Int) : ℝ) / ocK / ocK =
                ((ocM2LoK : ℝ) / ocK) * (((fdivPos (sHalf * sHalf) ocK : Int) : ℝ) / ocK) := by push_cast; ring
            rw [h2] at h1
            have h3 := mul_le_mul hC.2.2.1 hs2 hs2_nn (sq_nonneg M0)
            exact h1.trans h3
          have hz_eq : (zLo : ℝ) / ocK = 4 * (((fdivPos (ocM2LoK * fdivPos (sHalf * sHalf) ocK) ocK : Int) : ℝ) / ocK) := by
            dsimp [zLo]; push_cast; ring
          rw [hz_eq]; linarith
        by_cases h34 : (3 * ocK ≤ zLo && zLo < 4 * ocK) = true
        · simp only [h34, ↓reduceIte] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h34
          by_cases hw : (0 ≤ wXK && 0 ≤ wFK && zLo * ocK ≤ wXK * wXK && 4 * ocK * zLo - zLo * zLo ≤ wFK * wFK) = true
          · simp only [hw, ↓reduceIte, decide_eq_true_eq] at hok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
            rcases hw with ⟨⟨⟨hwX0, hwF0⟩, hwXsq⟩, hwFsq⟩
            have hzLo3 : (3 : ℝ) ≤ (zLo : ℝ) / ocK := by
              rw [le_div_iff₀ hK]; exact_mod_cast h34.1
            have hzLo4 : (zLo : ℝ) / ocK ≤ 4 := by
              rw [div_le_iff₀ hK]; exact_mod_cast h34.2.le
            have h3d : 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := hzLo3.trans hzLo_le
            rw [ite_eq_left h3d]
            have hcap_anti : capFn (min 4 (4 * M0 ^ 2 * Real.sin (d / 2) ^ 2)) ≤ capFn ((zLo : ℝ) / ocK) :=
              ffc_capFn_anti_Icc34 hzLo3 (le_min hzLo4 hzLo_le) (min_le_left _ _)
            have hsqZ : Real.sqrt ((zLo : ℝ) / ocK) ≤ (wXK : ℝ) / ocK := by
              have hnn : (0 : ℝ) ≤ (wXK : ℝ) / ocK := div_nonneg (by exact_mod_cast hwX0) hK.le
              have hsq : Real.sqrt ((zLo : ℝ) / ocK) ^ 2 ≤ ((wXK : ℝ) / ocK) ^ 2 := by
                rw [Real.sq_sqrt (by linarith), div_pow, div_le_div_iff₀ hK (sq_pos_of_pos hK)]
                have h' : ((zLo * ocK : Int) : ℝ) ≤ ((wXK * wXK : Int) : ℝ) := by exact_mod_cast hwXsq
                push_cast at h'; nlinarith only [h', hK]
              nlinarith only [hsq, hnn, Real.sqrt_nonneg ((zLo : ℝ) / ocK)]
            have hsq4Z : Real.sqrt (4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2) ≤ (wFK : ℝ) / ocK := by
              have hnn : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (by exact_mod_cast hwF0) hK.le
              have hrad_nn : 0 ≤ 4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2 := by nlinarith only [hzLo3, hzLo4]
              have hsq : Real.sqrt (4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
                rw [Real.sq_sqrt hrad_nn]
                have h' : ((4 * ocK * zLo - zLo * zLo : Int) : ℝ) ≤ ((wFK * wFK : Int) : ℝ) := by exact_mod_cast hwFsq
                push_cast at h'
                have hdiv : 4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2 =
                    (4 * (ocK : ℝ) * (zLo : ℝ) - (zLo : ℝ) * (zLo : ℝ)) / (ocK : ℝ) ^ 2 := by field_simp [hK.ne']
                have hrhs : ((wFK : ℝ) / ocK) ^ 2 = ((wFK : ℝ) * (wFK : ℝ)) / (ocK : ℝ) ^ 2 := by ring
                rw [hdiv, hrhs]; exact div_le_div_of_nonneg_right h' (sq_nonneg _)
              nlinarith only [hsq, hnn, Real.sqrt_nonneg (4 * ((zLo : ℝ) / ocK) - ((zLo : ℝ) / ocK) ^ 2)]
            have hcap_ub : capFn ((zLo : ℝ) / ocK) ≤ ((cdivPos wXK 2 + cdivPos wFK 4 : Int) : ℝ) / ocK := by
              rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]
              have hc1 : ((wXK : ℝ) / ocK) / 2 ≤ ((cdivPos wXK 2 : Int) : ℝ) / ocK := by
                have h := div_le_div_of_nonneg_right (ffc_le_cdivPos (by decide : (0 : Int) < 2) (a := wXK)) hK.le
                rwa [div_right_comm] at h
              have hc2 : ((wFK : ℝ) / ocK) / 4 ≤ ((cdivPos wFK 4 : Int) : ℝ) / ocK := by
                have h := div_le_div_of_nonneg_right (ffc_le_cdivPos (by decide : (0 : Int) < 4) (a := wFK)) hK.le
                rwa [div_right_comm] at h
              push_cast; rw [add_div]; linarith
            have hlt : (tgtK : ℝ) / ocK <
                ((baseLo + (ocA0LoK - (cdivPos wXK 2 + cdivPos wFK 4)) : Int) : ℝ) / ocK :=
              div_lt_div_of_pos_right (by exact_mod_cast hok) hK
            have hsp : ((baseLo + (ocA0LoK - (cdivPos wXK 2 + cdivPos wFK 4)) : Int) : ℝ) / ocK =
                (baseLo : ℝ) / ocK + ((ocA0LoK : ℝ) / ocK - ((cdivPos wXK 2 + cdivPos wFK 4 : Int) : ℝ) / ocK) := by
              push_cast; ring
            rw [hsp] at hlt
            linarith only [hlt, hbase, hcap_anti, hcap_ub, hC.2.2.2.2.2.2.1]
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hok
        · simp only [h34, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h4 : 4 * ocK ≤ zLo
          · simp only [h4, ↓reduceIte, decide_eq_true_eq] at hok
            have hz4 : (4 : ℝ) ≤ (zLo : ℝ) / ocK := by rw [le_div_iff₀ hK]; exact_mod_cast h4
            have h3d : 3 ≤ 4 * M0 ^ 2 * Real.sin (d / 2) ^ 2 := by linarith only [hz4, hzLo_le]
            rw [ite_eq_left h3d, min_eq_left (hz4.trans hzLo_le)]
            have hcap4 : capFn 4 = 1 := by rw [DiskCovering.N30.Lower.Residual.Frontend.Realization.capFn_eq]; norm_num
            rw [hcap4]
            have hlt : (tgtK : ℝ) / ocK < ((baseLo + (ocA0LoK - ocK) : Int) : ℝ) / ocK :=
              div_lt_div_of_pos_right (by exact_mod_cast hok) hK
            have hsp : ((baseLo + (ocA0LoK - ocK) : Int) : ℝ) / ocK =
                (baseLo : ℝ) / ocK + ((ocA0LoK : ℝ) / ocK - 1) := by push_cast; field_simp [hK.ne']
            rw [hsp] at hlt; linarith only [hlt, hbase, hC.2.2.2.2.2.2.1]
          · simp only [h4, ↓reduceIte, decide_eq_true_eq] at hok
            have hlt : (tgtK : ℝ) / ocK < (baseLo : ℝ) / ocK :=
              div_lt_div_of_pos_right (by exact_mod_cast hok) hK
            linarith only [hlt, hbase, htax_nn]
  · -- `capKind ∈ {2, 3}` (`twoEdgePsi m` / `threeEdgePsi m`):
    simp only [hck01, Bool.false_eq_true, ↓reduceIte] at hok
    have hck_ne0 : capKind ≠ 0 := fun h => by subst h; simp at hck01
    have hck_ne1 : capKind ≠ 1 := fun h => by subst h; simp at hck01
    have hck23 : capKind = 2 ∨ capKind = 3 := by tauto
    have hm_pos : 1 ≤ m := hm1 hck23
    have hdom_d : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
      rcases hck23 with h2 | h3
      · exact (hdom.1 h2).1
      · exact (hdom.2 h3).1
    have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
    have hT_le_a : threeEdgeT m d ≤ Real.arcsin upperRadius := by
      unfold threeEdgeT
      have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        cases m with
        | zero => omega
        | succ k => push_cast; ring
      rw [← hm_sub] at hdom_d; linarith only [hdom_d]
    have hM0_nn : 0 ≤ M0 := ffc_M0_nonneg
    have hrho0 : radialRho upperRadius 0 = M0 := ffc_radialRho_zero
    have hP_ge_M2 : M0 ^ 2 ≤ threeEdgeP m d := by
      unfold threeEdgeP
      split_ifs with ht
      · exact le_rfl
      · push Not at ht
        have hmono := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
        have hr := hmono ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, hT_le_a⟩ ht.le
        rw [hrho0] at hr
        nlinarith only [hr, hM0_nn]
    set tLo : Int := fdivPos aK 2 - ((m - 1 : Nat) : Int) * ocAlphaHiK
    have htLo_le_T : (tLo : ℝ) / ocK ≤ threeEdgeT m d := by
      unfold threeEdgeT; dsimp [tLo]
      have h1 : ((fdivPos aK 2 : Int) : ℝ) / ocK ≤ d / 2 := by
        have ha1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < 2) (a := aK)) hK.le
        rw [div_right_comm] at ha1
        exact ha1.trans (div_le_div_of_nonneg_right had (by norm_num))
      have h2 : ((m - 1 : Nat) : ℝ) * Real.arcsin upperRadius ≤
          ((m - 1 : Nat) : ℝ) * ((ocAlphaHiK : ℝ) / ocK) :=
        mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (Nat.cast_nonneg _)
      have hdiv : ((fdivPos aK 2 - ((m - 1 : Nat) : Int) * ocAlphaHiK : Int) : ℝ) / ocK =
          ((fdivPos aK 2 : Int) : ℝ) / ocK - ((m - 1 : Nat) : ℝ) * ((ocAlphaHiK : ℝ) / ocK) := by
        push_cast; ring
      rw [hdiv]; linarith
    cases hpEq : ocRhoSqLoK m aK wRhoK with
    | none => rw [hpEq] at hok; cases hok
    | some pLoK =>
    rw [hpEq] at hok; dsimp only at hok
    have hpLo_spec : 0 ≤ pLoK ∧ (pLoK : ℝ) / ocK ≤ threeEdgeP m d := by
      clear hok
      unfold ocRhoSqLoK at hpEq; dsimp only at hpEq
      change (if 0 < tLo && tLo < ocAlphaLoK && ocMLoK < wRhoK then _ else some ocM2LoK) = some pLoK at hpEq
      by_cases hcond : (0 < tLo && tLo < ocAlphaLoK && ocMLoK < wRhoK) = true
      · simp only [hcond, ↓reduceIte] at hpEq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        set qcLo := fdivPos (ocQLoK * ocFastCosLo tLo) ocK
        set qsLo := fdivPos (ocQLoK * ocFastSinLo tLo) ocK
        by_cases hchk : (wRhoK ≤ qcLo && 0 ≤ qsLo &&
            ocK * ocK - qsLo * qsLo ≤ (qcLo - wRhoK) * (qcLo - wRhoK)) = true
        · simp only [hchk, ↓reduceIte, Option.some.injEq] at hpEq
          subst hpEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨hw_qc, hqs0⟩, hrad_le⟩
          have ht0 : 0 ≤ tLo := hcond.1.1.le
          have htR0 : (0 : ℝ) < (tLo : ℝ) / ocK := div_pos (by exact_mod_cast hcond.1.1) hK
          have htRa : (tLo : ℝ) / ocK ≤ Real.arcsin upperRadius :=
            (div_le_div_of_nonneg_right (by exact_mod_cast hcond.1.2.le) hK.le).trans hC.2.2.2.1
          have ht_trig := ocFastTrig_sound ht0
          have hcos_pos : 0 ≤ Real.cos ((tLo : ℝ) / ocK) := by
            apply Real.cos_nonneg_of_mem_Icc
            have ha_lt : Real.arcsin upperRadius ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
            exact ⟨by linarith [Real.pi_pos], htRa.trans ha_lt⟩
          have hsin_nn : 0 ≤ Real.sin ((tLo : ℝ) / ocK) := by
            apply Real.sin_nonneg_of_nonneg_of_le_pi htR0.le
            exact htRa.trans ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))
          have hqc_le : (qcLo : ℝ) / ocK ≤ Q0 * Real.cos ((tLo : ℝ) / ocK) := by
            have h1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < ocK)
              (a := ocQLoK * ocFastCosLo tLo)) hK.le
            have h2 : ((ocQLoK * ocFastCosLo tLo : Int) : ℝ) / ocK / ocK =
                ((ocQLoK : ℝ) / ocK) * ((ocFastCosLo tLo : ℝ) / ocK) := by push_cast; ring
            rw [h2] at h1
            have hq0 : (0 : ℝ) ≤ (ocQLoK : ℝ) / ocK := by norm_num [ocQLoK, ocK]
            exact h1.trans ((mul_le_mul_of_nonneg_left ht_trig.2.1 hq0).trans
              (mul_le_mul_of_nonneg_right hC.1 hcos_pos))
          have hqs_le : (qsLo : ℝ) / ocK ≤ Q0 * Real.sin ((tLo : ℝ) / ocK) := by
            have h1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < ocK)
              (a := ocQLoK * ocFastSinLo tLo)) hK.le
            have h2 : ((ocQLoK * ocFastSinLo tLo : Int) : ℝ) / ocK / ocK =
                ((ocQLoK : ℝ) / ocK) * ((ocFastSinLo tLo : ℝ) / ocK) := by push_cast; ring
            rw [h2] at h1
            have hq0 : (0 : ℝ) ≤ (ocQLoK : ℝ) / ocK := by norm_num [ocQLoK, ocK]
            exact h1.trans ((mul_le_mul_of_nonneg_left ht_trig.1 hq0).trans
              (mul_le_mul_of_nonneg_right hC.1 hsin_nn))
          have hwR_int : (0 : Int) ≤ wRhoK := by have := hcond.2; unfold ocMLoK at this; omega
          have hwR_nn : (0 : ℝ) ≤ (wRhoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hwR_int) hK.le
          have hqs_nn : (0 : ℝ) ≤ (qsLo : ℝ) / ocK := div_nonneg (by exact_mod_cast hqs0) hK.le
          have hdiff_nn : (0 : ℝ) ≤ (qcLo : ℝ) / ocK - (wRhoK : ℝ) / ocK :=
            sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hw_qc) hK.le)
          have hrad_ineq : 1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2 ≤
              ((qcLo : ℝ) / ocK - (wRhoK : ℝ) / ocK) ^ 2 := by
            have h1 : ((ocK * ocK - qsLo * qsLo : Int) : ℝ) / (ocK : ℝ) ^ 2 ≤
                (((qcLo - wRhoK) * (qcLo - wRhoK) : Int) : ℝ) / (ocK : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by exact_mod_cast hrad_le) (sq_nonneg _)
            have h1L : ((ocK * ocK - qsLo * qsLo : Int) : ℝ) / (ocK : ℝ) ^ 2 =
                1 - ((qsLo : ℝ) / ocK) ^ 2 := by push_cast; field_simp [hK.ne']
            have h1R : (((qcLo - wRhoK) * (qcLo - wRhoK) : Int) : ℝ) / (ocK : ℝ) ^ 2 =
                ((qcLo : ℝ) / ocK - (wRhoK : ℝ) / ocK) ^ 2 := by push_cast; field_simp [hK.ne']
            rw [h1L, h1R] at h1
            have hqs_sq : ((qsLo : ℝ) / ocK) ^ 2 ≤ (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2 :=
              sq_le_sq' (by linarith only [hqs_nn, hqs_le]) hqs_le
            linarith only [h1, hqs_sq]
          have hsqrt_le : Real.sqrt (1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2) ≤
              (qcLo : ℝ) / ocK - (wRhoK : ℝ) / ocK := by
            have hsq : Real.sqrt (1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2) ^ 2 ≤
                ((qcLo : ℝ) / ocK - (wRhoK : ℝ) / ocK) ^ 2 := by
              by_cases hnn : 0 ≤ 1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2
              · rwa [Real.sq_sqrt hnn]
              · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), zero_pow (by norm_num)]
                exact sq_nonneg _
            nlinarith only [hsq, hdiff_nn, Real.sqrt_nonneg (1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2)]
          have hw_le_rho : (wRhoK : ℝ) / ocK ≤ radialRho upperRadius ((tLo : ℝ) / ocK) := by
            rw [DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle.radialRho_eq_cos_sub_sqrt]
            have hq_eq : 1 / upperRadius = Q0 := by unfold Q0; rfl
            have hsr : Real.sqrt (upperRadius ^ 2 - Real.sin ((tLo : ℝ) / ocK) ^ 2) / upperRadius =
                Real.sqrt (1 - (Q0 * Real.sin ((tLo : ℝ) / ocK)) ^ 2) := by
              have hsin_le : Real.sin ((tLo : ℝ) / ocK) ≤ upperRadius := by
                have h := Real.sin_le_sin_of_le_of_le_pi_div_two
                  (show -(Real.pi / 2) ≤ (tLo : ℝ) / ocK by linarith only [Real.pi_pos, htR0])
                  (Real.arcsin_le_pi_div_two upperRadius) htRa
                rwa [Real.sin_arcsin (by linarith only [upperRadius_pos]) upperRadius_lt_one.le] at h
              have hnum_nn : 0 ≤ upperRadius ^ 2 - Real.sin ((tLo : ℝ) / ocK) ^ 2 := by
                nlinarith only [hsin_le, hsin_nn, upperRadius_pos]
              have hden_eq : upperRadius = Real.sqrt (upperRadius ^ 2) := (Real.sqrt_sq upperRadius_pos.le).symm
              conv_lhs => arg 2; rw [hden_eq]
              rw [← Real.sqrt_div hnum_nn]
              congr 1; rw [← hq_eq]; field_simp [upperRadius_pos.ne']
            have hsplit : (Real.cos ((tLo : ℝ) / ocK) -
                Real.sqrt (upperRadius ^ 2 - Real.sin ((tLo : ℝ) / ocK) ^ 2)) / upperRadius =
                Q0 * Real.cos ((tLo : ℝ) / ocK) -
                Real.sqrt (upperRadius ^ 2 - Real.sin ((tLo : ℝ) / ocK) ^ 2) / upperRadius := by
              rw [← hq_eq]; ring
            rw [hsplit, hsr]; linarith only [hsqrt_le, hqc_le]
          have hmono := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
          have hT_pos : 0 < threeEdgeT m d := lt_of_lt_of_le htR0 htLo_le_T
          have hrho_le : radialRho upperRadius ((tLo : ℝ) / ocK) ≤ radialRho upperRadius (threeEdgeT m d) :=
            hmono ⟨htR0.le, htRa⟩ ⟨hT_pos.le, hT_le_a⟩ htLo_le_T
          have hp_le : ((fdivPos (wRhoK * wRhoK) ocK : Int) : ℝ) / ocK ≤ threeEdgeP m d := by
            unfold threeEdgeP; rw [ite_eq_right (not_le.mpr hT_pos)]
            have h1 := ffc_pow_step_lo hwR_int (le_rfl : (wRhoK : ℝ) / ocK ≤ (wRhoK : ℝ) / ocK)
            have hwT : (wRhoK : ℝ) / ocK ≤ radialRho upperRadius (threeEdgeT m d) := hw_le_rho.trans hrho_le
            have h2 : ((wRhoK : ℝ) / ocK) * ((wRhoK : ℝ) / ocK) ≤ radialRho upperRadius (threeEdgeT m d) ^ 2 := by
              rw [_root_.sq]; exact mul_le_mul hwT hwT hwR_nn (hwR_nn.trans hwT)
            exact h1.trans h2
          exact ⟨by unfold fdivPos; exact Int.ediv_nonneg (mul_self_nonneg wRhoK) (by decide), hp_le⟩
        · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hpEq; cases hpEq
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpEq
        subst hpEq
        exact ⟨by decide, hC.2.2.1.trans hP_ge_M2⟩
    rcases hpLo_spec with ⟨hpLo_nn, hpLo_le⟩
    have hpR_nn : (0 : ℝ) ≤ (pLoK : ℝ) / ocK := div_nonneg (by exact_mod_cast hpLo_nn) hK.le
    set oneMinusCosLo := ocK - ocFastCosHi aK
    set zLo := if oneMinusCosLo ≤ 0 then 0 else fdivPos (fdivPos (pLoK * oneMinusCosLo) ocK) 2
    have hzLo_nn : 0 ≤ zLo := by
      dsimp only [zLo]; split_ifs with h0
      · exact le_rfl
      · unfold fdivPos
        exact Int.ediv_nonneg (Int.ediv_nonneg (mul_nonneg hpLo_nn (by omega)) (by decide)) (by decide)
    have hzLo_le : (zLo : ℝ) / ocK ≤ threeEdgeZ m d := by
      unfold threeEdgeZ
      have hP_nn : 0 ≤ threeEdgeP m d := hpR_nn.trans hpLo_le
      have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
      dsimp only [zLo]; split_ifs with h0
      · simp only [Int.cast_zero, zero_div]; positivity
      · have h1mc_le : (oneMinusCosLo : ℝ) / ocK ≤ 1 - Real.cos d := by
          have hcos_anti : Real.cos d ≤ Real.cos ((aK : ℝ) / ocK) :=
            Real.strictAntiOn_cos.antitoneOn ⟨haR, (had.trans hdb).trans hbpi⟩ ⟨haR.trans had, hdb.trans hbpi⟩ had
          have hdiv : (oneMinusCosLo : ℝ) / ocK = 1 - (ocFastCosHi aK : ℝ) / ocK := by
            dsimp [oneMinusCosLo]; push_cast; field_simp [hK.ne']
          rw [hdiv]; linarith
        have h1mc_lo_nn : (0 : ℝ) ≤ (oneMinusCosLo : ℝ) / ocK := div_nonneg (by exact_mod_cast (by omega : 0 ≤ oneMinusCosLo)) hK.le
        have h1 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < 2)
          (a := fdivPos (pLoK * oneMinusCosLo) ocK)) hK.le
        have h2 := div_le_div_of_nonneg_right (ffc_fdivPos_le (by decide : (0 : Int) < ocK)
          (a := pLoK * oneMinusCosLo)) hK.le
        have h3 : ((pLoK * oneMinusCosLo : Int) : ℝ) / ocK / ocK =
            ((pLoK : ℝ) / ocK) * ((oneMinusCosLo : ℝ) / ocK) := by push_cast; ring
        rw [div_right_comm] at h1; rw [h3] at h2
        have hmul := mul_le_mul hpLo_le h1mc_le h1mc_lo_nn hP_nn
        exact h1.trans (div_le_div_of_nonneg_right (h2.trans hmul) (by norm_num))
    have hsec := hend_le hpLo_nn hpLo_le
    set secLo := min (fdivPos (fdivPos (pLoK * ocFastSinLo aK) ocK) 2 - cdivPos (lHiK * aK) ocK)
      (fdivPos (fdivPos (pLoK * ocFastSinLo bK) ocK) 2 - cdivPos (lHiK * bK) ocK)
    rcases hck23 with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hok
      have hz_le4 : threeEdgeZ m d ≤ 4 := (hdom.1 rfl).2
      have hz_nn : 0 ≤ threeEdgeZ m d := (div_nonneg (by exact_mod_cast hzLo_nn) hK.le).trans hzLo_le
      by_cases hz4 : 4 * ocK < zLo
      · exfalso
        have hgt4 : (4 : ℝ) < (zLo : ℝ) / ocK := by rw [lt_div_iff₀ hK]; exact_mod_cast hz4
        linarith only [hgt4, hzLo_le, hz_le4]
      · simp only [hz4, ↓reduceIte] at hok
        unfold ocCapFn twoEdgePsi; simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        have h4s : 2 * Real.sqrt (threeEdgeZ m d) ≤ 4 := by
          have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 4 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [hz_le4]
          nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d)]
        by_cases hz2 : zLo ≤ 2 * ocK
        · simp only [hz2, ↓reduceIte, decide_eq_true_eq] at hok
          have hf2_le2 : twoEdgeFbar2 (2 * Real.sqrt (threeEdgeZ m d)) ≤ 2 := by
            have h := twoEdgeFbar2_anti ⟨le_rfl, by norm_num⟩ ⟨by positivity, h4s⟩ (by positivity)
            unfold twoEdgeFbar2 at h; norm_num at h; exact h
          have hlt : (tgtK : ℝ) / ocK < ((secLo - 2 * ocK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hok) hK
          have hsp : ((secLo - 2 * ocK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - 2 := by
            push_cast; field_simp [hK.ne']
          rw [hsp] at hlt; linarith only [hlt, hsec, hf2_le2]
        · simp only [hz2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨hwF0, hwFsq⟩, hlt_int⟩
          have hzLo_gt2 : (2 : ℝ) < (zLo : ℝ) / ocK := by rw [lt_div_iff₀ hK]; exact_mod_cast (not_le.mp hz2)
          have hzLo_le4 : (zLo : ℝ) / ocK ≤ 4 := by rw [div_le_iff₀ hK]; exact_mod_cast (not_lt.mp hz4)
          have hf2_anti : twoEdgeFbar2 (2 * Real.sqrt (threeEdgeZ m d)) ≤
              Real.sqrt (((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK)) := by
            have hx1 : 2 * Real.sqrt ((zLo : ℝ) / ocK) ≤ 2 * Real.sqrt (threeEdgeZ m d) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hzLo_le) (by norm_num)
            have h1 := twoEdgeFbar2_anti ⟨by positivity, hx1.trans h4s⟩ ⟨by positivity, h4s⟩ hx1
            have hR : twoEdgeFbar2 (2 * Real.sqrt ((zLo : ℝ) / ocK)) =
                Real.sqrt (((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK)) := by
              rw [twoEdgeFbar2_eq_of_z (by linarith only [hzLo_gt2]), ite_eq_right (not_le.mpr hzLo_gt2)]
            rwa [hR] at h1
          have hrad_le : Real.sqrt (((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK)) ≤ (wFK : ℝ) / ocK := by
            have hnn : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (by exact_mod_cast hwF0) hK.le
            have hsq : Real.sqrt (((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK)) ^ 2 ≤ ((wFK : ℝ) / ocK) ^ 2 := by
              rw [Real.sq_sqrt (by nlinarith only [hzLo_gt2, hzLo_le4])]
              have h' : ((zLo * (4 * ocK - zLo) : Int) : ℝ) ≤ ((wFK * wFK : Int) : ℝ) := by exact_mod_cast hwFsq
              push_cast at h'
              have hdiv : ((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK) =
                  ((zLo : ℝ) * (4 * (ocK : ℝ) - (zLo : ℝ))) / (ocK : ℝ) ^ 2 := by field_simp [hK.ne']
              have hrhs : ((wFK : ℝ) / ocK) ^ 2 = ((wFK : ℝ) * (wFK : ℝ)) / (ocK : ℝ) ^ 2 := by ring
              rw [hdiv, hrhs]; exact div_le_div_of_nonneg_right h' (sq_nonneg _)
            nlinarith only [hsq, hnn, Real.sqrt_nonneg (((zLo : ℝ) / ocK) * (4 - (zLo : ℝ) / ocK))]
          have hlt : (tgtK : ℝ) / ocK < ((secLo - wFK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt_int) hK
          have hsp : ((secLo - wFK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (wFK : ℝ) / ocK := by push_cast; ring
          rw [hsp] at hlt; linarith only [hlt, hsec, hf2_anti, hrad_le]
    · simp only [show (3 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hok
      have hz_le9 : threeEdgeZ m d ≤ 9 := (hdom.2 rfl).2
      have hz_nn : 0 ≤ threeEdgeZ m d := (div_nonneg (by exact_mod_cast hzLo_nn) hK.le).trans hzLo_le
      by_cases hz9 : 9 * ocK < zLo
      · exfalso
        have hgt9 : (9 : ℝ) < (zLo : ℝ) / ocK := by rw [lt_div_iff₀ hK]; exact_mod_cast hz9
        linarith only [hgt9, hzLo_le, hz_le9]
      · simp only [hz9, ↓reduceIte] at hok
        unfold ocCapFn threeEdgePsi
        simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
        have hpsi_eq : (if threeEdgeZ m d ≤ 4 then threeEdgeP m d * Real.sin d / 2 - 3 * Real.sqrt 3
            else threeEdgeP m d * Real.sin d / 2 - threeEdgeCapF3 (2 * Real.sqrt (threeEdgeZ m d))) =
            threeEdgeP m d * Real.sin d / 2 - threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) := by
          unfold threeEdgeFbar3
          by_cases h4 : threeEdgeZ m d ≤ 4
          · have h2s : 2 * Real.sqrt (threeEdgeZ m d) ≤ 4 := by
              have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 4 ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4]
              nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d)]
            rw [ite_eq_left h4, ite_eq_left h2s]
          · have h2s : ¬ (2 * Real.sqrt (threeEdgeZ m d) ≤ 4) := by
              intro hle; apply h4
              have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 4 ^ 2 := by
                nlinarith only [hle, Real.sqrt_nonneg (threeEdgeZ m d)]
              rw [mul_pow, Real.sq_sqrt hz_nn] at hsq; linarith only [hsq]
            rw [ite_eq_right h4, ite_eq_right h2s]
        rw [hpsi_eq]
        have hx_le6 : 2 * Real.sqrt (threeEdgeZ m d) ≤ 6 := by
          have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ 6 ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [hz_le9]
          nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d)]
        by_cases hz4 : zLo ≤ 4 * ocK
        · simp only [hz4, ↓reduceIte, decide_eq_true_eq] at hok
          have hf3_le : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) ≤ 3 * Real.sqrt 3 := by
            have h := ffc_threeEdgeFbar3_anti ⟨le_rfl, by norm_num⟩ ⟨by positivity, hx_le6⟩ (by positivity)
            unfold threeEdgeFbar3 at h; norm_num at h; exact h
          have hlt : (tgtK : ℝ) / ocK < ((secLo - ocSq3HiK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hok) hK
          have hsp : ((secLo - ocSq3HiK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (ocSq3HiK : ℝ) / ocK := by push_cast; ring
          rw [hsp] at hlt; linarith only [hlt, hsec, hf3_le, hC.2.2.2.2.2.2.2.1]
        · simp only [hz4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨⟨⟨hwX4, hwX6⟩, hwXsq⟩, hwF0⟩, hpoly⟩, hlt_int⟩
          have hwX_ge4 : (4 : ℝ) ≤ (wXK : ℝ) / ocK := by rw [le_div_iff₀ hK]; exact_mod_cast hwX4
          have hwX_lt6 : (wXK : ℝ) / ocK < 6 := by rw [div_lt_iff₀ hK]; exact_mod_cast hwX6
          have hwX_le_2s : (wXK : ℝ) / ocK ≤ 2 * Real.sqrt (threeEdgeZ m d) := by
            have hsq : ((wXK : ℝ) / ocK) ^ 2 ≤ (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt hz_nn]
              have h1 : ((wXK * wXK : Int) : ℝ) / (ocK : ℝ) ^ 2 ≤ ((4 * ocK * zLo : Int) : ℝ) / (ocK : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (by exact_mod_cast hwXsq) (sq_nonneg _)
              have h1L : ((wXK * wXK : Int) : ℝ) / (ocK : ℝ) ^ 2 = (wXK : ℝ) ^ 2 / (ocK : ℝ) ^ 2 := by push_cast; ring
              have h1R : ((4 * ocK * zLo : Int) : ℝ) / (ocK : ℝ) ^ 2 = 4 * ((zLo : ℝ) / ocK) := by
                push_cast; field_simp [hK.ne']
              rw [h1L, h1R] at h1; linarith only [h1, hzLo_le]
            nlinarith only [hsq, hwX_ge4, Real.sqrt_nonneg (threeEdgeZ m d)]
          have hf3_anti : threeEdgeFbar3 (2 * Real.sqrt (threeEdgeZ m d)) ≤
              threeEdgeCapF3 ((wXK : ℝ) / ocK) := by
            have h := ffc_threeEdgeFbar3_anti ⟨by linarith only [hwX_ge4], hwX_lt6.le⟩ ⟨by positivity, hx_le6⟩ hwX_le_2s
            by_cases heq4 : (wXK : ℝ) / ocK = 4
            · rw [heq4] at h ⊢
              have hL : threeEdgeFbar3 4 = 3 * Real.sqrt 3 := by unfold threeEdgeFbar3; simp
              have hR : threeEdgeCapF3 4 = 3 * Real.sqrt 3 := by
                unfold threeEdgeCapF3
                have h1 : ((4 : ℝ) + 2) ^ 3 * (6 - 4) = 144 * 3 := by norm_num
                rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 144 = 12 by norm_num]; ring
              rw [hL] at h; rw [hR]; exact h
            · have hgt4 : 4 < (wXK : ℝ) / ocK := lt_of_le_of_ne hwX_ge4 (Ne.symm heq4)
              have hL : threeEdgeFbar3 ((wXK : ℝ) / ocK) = threeEdgeCapF3 ((wXK : ℝ) / ocK) := by
                unfold threeEdgeFbar3; exact ite_eq_right (not_le.mpr hgt4)
              rwa [hL] at h
          have hf3_ub : threeEdgeCapF3 ((wXK : ℝ) / ocK) ≤ (wFK : ℝ) / ocK := by
            unfold threeEdgeCapF3
            have hnn : (0 : ℝ) ≤ (wFK : ℝ) / ocK := div_nonneg (by exact_mod_cast hwF0) hK.le
            have hrad_nn : 0 ≤ ((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK) := by
              have h1 : 0 ≤ (wXK : ℝ) / ocK + 2 := by linarith only [hwX_ge4]
              have h2 : 0 ≤ 6 - (wXK : ℝ) / ocK := by linarith only [hwX_lt6]
              positivity
            have hsq : (Real.sqrt (((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK)) / 4) ^ 2 ≤
                ((wFK : ℝ) / ocK) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hrad_nn, div_pow]
              have h' : ((((wXK + 2 * ocK) * (wXK + 2 * ocK) * (wXK + 2 * ocK)) * (6 * ocK - wXK) : Int) : ℝ) ≤
                  ((16 * wFK * wFK * ocK * ocK : Int) : ℝ) := by exact_mod_cast hpoly
              push_cast at h'
              have hdiv := div_le_div_of_nonneg_right h' (show (0 : ℝ) ≤ 16 * (ocK : ℝ) ^ 4 by positivity)
              have hL : (((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK) * ((wXK : ℝ) + 2 * ocK) *
                  (6 * ocK - (wXK : ℝ))) / (16 * (ocK : ℝ) ^ 4) =
                  (((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK)) / 4 ^ 2 := by
                field_simp [hK.ne']; ring
              have hR : (16 * (wFK : ℝ) * (wFK : ℝ) * ocK * ocK) / (16 * (ocK : ℝ) ^ 4) =
                  (wFK : ℝ) ^ 2 / (ocK : ℝ) ^ 2 := by
                field_simp [hK.ne']
              rwa [hL, hR] at hdiv
            have hsr_nn : 0 ≤ Real.sqrt (((wXK : ℝ) / ocK + 2) ^ 3 * (6 - (wXK : ℝ) / ocK)) / 4 := by positivity
            nlinarith only [hsq, hnn, hsr_nn]
          have hlt : (tgtK : ℝ) / ocK < ((secLo - wFK : Int) : ℝ) / ocK :=
            div_lt_div_of_pos_right (by exact_mod_cast hlt_int) hK
          have hsp : ((secLo - wFK : Int) : ℝ) / ocK = (secLo : ℝ) / ocK - (wFK : ℝ) / ocK := by push_cast; ring
          rw [hsp] at hlt; linarith only [hlt, hsec, hf3_anti, hf3_ub]

/-- Master cap lower-bound lookup for any certified group `gid < 8` and `(capKind, m)` in `ocGroupRows gid`. -/
private theorem ocCapLower_of_group {gid capKind m : Nat} {tgtMilli : Int}
    (hgid : gid < 8)
    (hck : capKind = 0 ∨ capKind = 1 ∨ capKind = 2 ∨ capKind = 3)
    (hm1 : capKind = 2 ∨ capKind = 3 → 1 ≤ m)
    (hLook : ocLookupTgt gid capKind m = some tgtMilli)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hdom : (capKind = 0 ∨ capKind = 1 → d ≤ 2 * Real.arcsin (1 / M0)) ∧
            (capKind = 2 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4) ∧
            (capKind = 3 → d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 9)) :
    (tgtMilli : ℝ) / 1000 < ocCapFn capKind m d - ((ocGroupLHiK gid : ℝ) / ocK) * d := by
  have hpart_ok : checkOcGroupPart gid = true := by
    interval_cases gid
    · exact checkOcPartG0_ok
    · exact checkOcPartG1_ok
    · exact checkOcPartG2_ok
    · exact checkOcPartG3_ok
    · exact checkOcPartG4_ok
    · exact checkOcPartG5_ok
    · exact checkOcPartG6_ok
    · exact checkOcPartG7_ok
  unfold ocLookupTgt at hLook
  cases hfind : (ocGroupRows gid).find? (fun r => r.1 == capKind && r.2.1 == m) with
  | none => simp [hfind] at hLook
  | some row =>
    rw [hfind] at hLook; simp only [Option.some.injEq] at hLook
    have hmem : row ∈ ocGroupRows gid := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases row with ⟨ck', m', tM', steps⟩
    dsimp only at hpred hLook
    rcases hpred with ⟨rfl, rfl⟩; subst hLook
    unfold checkOcGroupPart at hpart_ok
    have hrow_ok := (List.all_eq_true.mp hpart_ok) (ck', m', tM', steps) hmem
    dsimp only at hrow_ok
    have hC := ocKConsts_sound
    have hK : (0 : ℝ) < (ocK : ℝ) := ocK_pos_real
    have hd_hi : d ≤ (ocCapUpperK ck' m' : ℝ) / ocK := by
      unfold ocCapUpperK
      rcases hck with rfl | rfl | rfl | rfl
      · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        exact (hdom.1 (Or.inl rfl)).trans hC.2.2.2.2.2.1
      · simp only [show (1 == 0 || 1 == 1) = true by rfl, ↓reduceIte]
        exact (hdom.1 (Or.inr rfl)).trans hC.2.2.2.2.2.1
      · simp only [show (2 == 0 || 2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.1 rfl).1.trans (min_le_min h1 h2)
      · simp only [show (3 == 0 || 3 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [Int.cast_min, ← min_div_div_right hK.le]
        have h1 : 2 * (m' : ℝ) * Real.arcsin upperRadius ≤ ((2 * (m' : Int) * ocAlphaHiK : Int) : ℝ) / ocK := by
          have := mul_le_mul_of_nonneg_left hC.2.2.2.2.1 (show (0 : ℝ) ≤ 2 * (m' : ℝ) by positivity)
          push_cast; linarith [show 2 * (m' : ℝ) * ((ocAlphaHiK : ℝ) / ocK) =
            2 * (m' : ℝ) * (ocAlphaHiK : ℝ) / ocK by ring]
        have h2 : (2 : ℝ) ≤ ((2 * ocK : Int) : ℝ) / ocK := by push_cast; field_simp [hK.ne']; rfl
        exact (hdom.2.2 rfl).1.trans (min_le_min h1 h2)
    have hres := checkPartK_sound
      (P := fun x => x = d → ((tM' * 1000 : Int) : ℝ) / ocK < ocCapFn ck' m' x - ((ocGroupLHiK gid : ℝ) / ocK) * x)
      (fun a b wR wX wF hev x hax hxb hxd => by
        subst hxd
        exact ocEvalBinK_sound hck hm1 hev hax hxb
          ⟨fun h2 => ⟨(hdom.2.1 h2).1.trans (min_le_left _ _), (hdom.2.1 h2).2⟩,
           fun h3 => ⟨(hdom.2.2 h3).1.trans (min_le_left _ _), (hdom.2.2 h3).2⟩⟩)
      steps 0 (ocCapUpperK ck' m') hrow_ok d (by simpa using hd0) hd_hi rfl
    have hEq : ((tM' * 1000 : Int) : ℝ) / (ocK : ℝ) = (tM' : ℝ) / 1000 := by
      push_cast; unfold ocK; norm_num; ring
    rwa [hEq] at hres

/-- Soundness of `ocOrdLineIvAux` for opaque constant intervals (no ground `FixedIv` WHNF!). -/
private theorem ocOrdLineIvAux_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {dMinIv a2Iv bMaxIv x148 lhsLo : FixedIv}
    (hdMinC : dMinIv.Contains (37 / 200 : ℝ))
    (ha2C : a2Iv.Contains (2 * Real.arcsin upperRadius))
    (hbMaxC : bMaxIv.Contains (155 / 1000 : ℝ))
    (h148C : x148.Contains (148 / 100 : ℝ))
    (hlhsC : lhsLo.Contains ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)))
    {tauMode zrN d0N : Nat} {lIv cOrdIv : FixedIv}
    (htm : tauMode = 0 ∨ tauMode = 1 ∨ tauMode = 2)
    (hok : ocOrdLineIvAux dMinIv a2Iv bMaxIv x148 lhsLo tauMode zrN d0N = some (lIv, cOrdIv)) :
    ∃ (L cOrd : ℝ), lIv.Contains L ∧ cOrdIv.Contains cOrd ∧ 0 < L ∧
      ∀ j : Fin D.B,
        let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
        L * scaledPolarGap D j + cOrd ≤
          (scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
            tau * A0 := by
  have hS := S_pos_real
  unfold ocOrdLineIvAux at hok
  set d0Iv := FixedIv.ofFrac (d0N : Int) 100
  set d0 : ℝ := (d0N : ℝ) / 100
  have hd0C : d0Iv.Contains d0 := by
    simpa [d0, d0Iv] using FixedIv.ofFrac_contains (num := (d0N : Int)) (den := 100) (by decide)
  by_cases hbadD : (d0Iv.lo ≤ dMinIv.hi || a2Iv.lo ≤ d0Iv.hi) = true
  · rw [ite_eq_left hbadD] at hok; cases hok
  rw [ite_eq_right hbadD] at hok
  have hnotD : ¬ (d0Iv.lo ≤ dMinIv.hi ∨ a2Iv.lo ≤ d0Iv.hi) := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using hbadD
  have hd0_gt : (37 / 200 : ℝ) < d0 := by
    have hlt : (dMinIv.hi : ℝ) / S < (d0Iv.lo : ℝ) / S :=
      div_lt_div_of_pos_right (by exact_mod_cast (not_le.mp (fun h => hnotD (Or.inl h)))) hS
    linarith only [hdMinC.2, hlt, hd0C.1]
  have hd0_lt : d0 < 2 * Real.arcsin upperRadius := by
    have hlt : (d0Iv.hi : ℝ) / S < (a2Iv.lo : ℝ) / S :=
      div_lt_div_of_pos_right (by exact_mod_cast (not_le.mp (fun h => hnotD (Or.inr h)))) hS
    linarith only [hd0C.2, hlt, ha2C.1]
  cases hown : ownerFnIv q30Iv d0Iv with
  | none => rw [hown] at hok; cases hok
  | some q =>
    rcases q with ⟨fIv, lpIv, h0Iv, l0Iv⟩
    rw [hown] at hok; dsimp only at hok
    obtain ⟨hfC, hlpC, hh0C, hl0C, _⟩ := ownerFnIv_sound hown hd0C
    set L0 : ℝ := (1 / 2 : ℝ) * radialRho upperRadius (d0 / 2) ^ 2 *
      (radialLogDeriv upperRadius (d0 / 2) * Real.sin d0 + Real.cos d0)
    set c0 : ℝ := threeEdgeH upperRadius d0 - L0 * d0
    have hc0C : (FixedIv.sub h0Iv (FixedIv.mul l0Iv d0Iv)).Contains c0 :=
      FixedIv.sub_contains hh0C (FixedIv.mul_contains hl0C hd0C)
    have hord0 : ∀ j : Fin D.B, L0 * scaledPolarGap D j + c0 ≤ scaledSectorArea D j / upperRadius ^ 2 := by
      clear hok
      intro j
      have hsec := threeEdgeH_le_scaledSectorArea D hT.1 j
      have hd_pos := (lemma_B4_ccw_order D hT.1).2.2.1 j
      have ht1 := (scaledFootprintHalfAngle_mem D hT.1 j).2
      have ht2 := (scaledFootprintHalfAngle_mem D hT.1 (D.boundary.next j)).2
      rw [alphaMax_Q0_eq] at ht1 ht2
      have hd_le2a : scaledPolarGap D j ≤ 2 * Real.arcsin upperRadius := by
        linarith only [ht1, ht2, (lemma_B3_scaled D hT.1 j).2]
      have hder0 : HasDerivAt (threeEdgeH upperRadius) L0 d0 := by
        have hd := hasDerivAt_taxedOrdFn (b := 0) (by linarith only [hd0_gt]) hd0_lt
        have heq : taxedOrdFn 0 = threeEdgeH upperRadius := funext taxedOrdFn_zero_eq_threeEdgeH
        rw [heq] at hd
        refine hd.congr_deriv ?_
        unfold taxedOrdDeriv; dsimp [L0]; ring
      have htan := convex_tangent_le threeEdgeH_convexOn ⟨by linarith only [hd0_gt], hd0_lt⟩ hder0 ⟨hd_pos.le, hd_le2a⟩
      dsimp [c0]; linarith only [hsec, htan]
    unfold ocOrdAfterOwn at hok
    by_cases htm0 : tauMode = 0
    · subst htm0
      rw [ite_eq_left (show ((0 == 0) = true) from rfl)] at hok
      by_cases hl0np : l0Iv.lo ≤ 0
      · rw [ite_eq_left hl0np] at hok; cases hok
      rw [ite_eq_right hl0np] at hok
      simp only [Option.some.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨hl_eq, hc_eq⟩
      have hL0_pos : 0 < L0 := lt_of_lt_of_le (div_pos (by exact_mod_cast (not_le.mp hl0np)) hS) hl0C.1
      rw [hl_eq] at hl0C; rw [hc_eq] at hc0C
      refine ⟨L0, c0, hl0C, hc0C, hL0_pos, fun j => ?_⟩
      simp only [↓reduceIte, zero_mul, sub_zero, add_zero]
      exact hord0 j
    · rw [ite_eq_right (show ¬ ((tauMode == 0) = true) by rw [beq_false_of_ne htm0]; decide)] at hok
      set zrIv := FixedIv.ofFrac (zrN : Int) 100
      set zr : ℝ := (zrN : ℝ) / 100
      have hzrC : zrIv.Contains zr := by
        simpa [zr, zrIv] using FixedIv.ofFrac_contains (num := (zrN : Int)) (den := 100) (by decide)
      cases hcz : capValDerIv zrIv with
      | none => rw [hcz] at hok; cases hok
      | some pZ =>
        rcases pZ with ⟨capZ, bIv⟩
        cases hc148 : capValDerIv x148 with
        | none => rw [hcz, hc148] at hok; cases hok
        | some p148 =>
          rcases p148 with ⟨cap148, _⟩
          rw [hcz, hc148] at hok; dsimp only at hok
          unfold ocOrdAfterCap at hok
          obtain ⟨hcapZC, hbC, hzr0, hzr4⟩ := capValDerIv_sound hcz hzrC
          obtain ⟨hcap148C, _, _, _⟩ := capValDerIv_sound hc148 h148C
          by_cases hbadB : (bIv.lo < 0 || bMaxIv.lo < bIv.hi) = true
          · rw [ite_eq_left hbadB] at hok; cases hok
          rw [ite_eq_right hbadB] at hok
          have hnotB : ¬ (bIv.lo < 0 ∨ bMaxIv.lo < bIv.hi) := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using hbadB
          have hb0 : 0 ≤ capDeriv zr :=
            le_trans (div_nonneg (by exact_mod_cast (not_lt.mp fun h => hnotB (Or.inl h))) hS.le) hbC.1
          have hb155 : capDeriv zr ≤ 155 / 1000 := by
            have hle : (bIv.hi : ℝ) / S ≤ (bMaxIv.lo : ℝ) / S :=
              div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp fun h => hnotB (Or.inr h))) hS.le
            linarith only [hbMaxC.1, hle, hbC.2]
          set b := capDeriv zr
          set a := capFn zr - b * zr
          set L1 := taxedOrdDeriv b d0
          have haC : (FixedIv.sub capZ (FixedIv.mul bIv zrIv)).Contains a :=
            FixedIv.sub_contains hcapZC (FixedIv.mul_contains hbC hzrC)
          rcases hVL : ocOrdValL1 d0Iv fIv lpIv bIv with ⟨val1Iv, l1Iv⟩
          have hVL_C : val1Iv.Contains (taxedOrdFn b d0) ∧ l1Iv.Contains L1 := by
            clear hok
            unfold ocOrdValL1 at hVL
            simp only [Prod.mk.injEq] at hVL
            rcases hVL with ⟨rfl, rfl⟩
            have hcoC := FixedIv.cos_contains hd0C
            have hsiC := FixedIv.sin_contains hd0C
            have hwC := FixedIv.sub_contains hsiC
              (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC (FixedIv.sub_contains FixedIv.one_contains hcoC)))
            have hwpC := FixedIv.sub_contains hcoC
              (FixedIv.scaleInt_contains 4 (FixedIv.mul_contains hbC hsiC))
            have hf2C : (FixedIv.sq fIv).Contains (radialRho upperRadius (d0 / 2) ^ 2) := FixedIv.sq_contains hfC
            refine ⟨?_, ?_⟩
            · have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.mul_contains hf2C hwC)
              convert h using 1; unfold taxedOrdFn; push_cast; ring
            · have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.mul_contains hf2C (FixedIv.add_contains (FixedIv.mul_contains hlpC hwC) hwpC))
              convert h using 1; unfold L1 taxedOrdDeriv; push_cast; ring
          rcases hVL_C with ⟨hval1C, hl1C⟩
          have hrhsC : (FixedIv.mul l1Iv dMinIv).Contains (L1 * (37 / 200)) :=
            FixedIv.mul_contains hl1C hdMinC
          rw [hVL] at hok; dsimp only at hok
          by_cases hbadL1 : (l1Iv.lo ≤ 0 || (FixedIv.mul l1Iv dMinIv).lo < lhsLo.hi) = true
          · rw [ite_eq_left hbadL1] at hok; cases hok
          rw [ite_eq_right hbadL1] at hok
          have hnotL1 : ¬ (l1Iv.lo ≤ 0 ∨ (FixedIv.mul l1Iv dMinIv).lo < lhsLo.hi) := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq] using hbadL1
          have hL1_pos : 0 < L1 :=
            lt_of_lt_of_le (div_pos (by exact_mod_cast (not_le.mp fun h => hnotL1 (Or.inl h))) hS) hl1C.1
          have hL_lo : (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) ≤ L1 * (37 / 200) := by
            have hle : (lhsLo.hi : ℝ) / S ≤ ((FixedIv.mul l1Iv dMinIv).lo : ℝ) / S :=
              div_le_div_of_nonneg_right (by exact_mod_cast (not_lt.mp fun h => hnotL1 (Or.inr h))) hS.le
            linarith only [hle, hlhsC.2, hrhsC.1]
          set B_hi := L1 * d0 - taxedOrdFn b d0 - (A0 - a)
          set B_lo := L1 * (37 / 200) - (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) - (A0 - capFn (148 / 100))
          set c1 := -max B_hi B_lo
          set c1Iv := ocOrdC1 l1Iv val1Iv d0Iv (FixedIv.sub capZ (FixedIv.mul bIv zrIv)) dMinIv lhsLo cap148
          have hc1C : c1Iv.Contains c1 := by
            clear hok
            dsimp only [c1Iv]; unfold ocOrdC1
            have hbHiC := FixedIv.sub_contains (FixedIv.sub_contains (FixedIv.mul_contains hl1C hd0C) hval1C)
              (FixedIv.sub_contains a0Iv_contains haC)
            have hbLoC := FixedIv.sub_contains (FixedIv.sub_contains hrhsC hlhsC)
              (FixedIv.sub_contains a0Iv_contains hcap148C)
            apply FixedIv.neg_contains
            constructor
            · rw [Int.cast_min, ← min_div_div_right hS.le]
              exact (min_le_left _ _).trans (hbHiC.1.trans (le_max_left _ _))
            · rw [Int.cast_max, ← max_div_div_right hS.le]
              exact max_le (hbHiC.2.trans (le_max_left _ _)) (hbLoC.2.trans (le_max_right _ _))
          have hord1 : ∀ j : Fin D.B, L1 * scaledPolarGap D j + c1 ≤
              (scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 := fun j => by
            clear hok
            have h := ordinary_edge_taxed_lower D hT.1 j ⟨hzr0, hzr4⟩ ⟨hd0_gt, hd0_lt⟩ hb0 hb155 hL_lo
            dsimp only [c1, B_hi, B_lo, L1, a, b] at h ⊢; linarith only [h]
          rcases htm with rfl | rfl | rfl
          · exact (htm0 rfl).elim
          · rw [ite_eq_right (show ¬ ((1 == 2) = true) by decide)] at hok
            set lHIv := FixedIv.divPosInt (FixedIv.add l1Iv l0Iv) 2
            set cHIv := FixedIv.divPosInt (FixedIv.add c1Iv (FixedIv.sub h0Iv (FixedIv.mul l0Iv d0Iv))) 2
            by_cases hlHnp : lHIv.lo ≤ 0
            · rw [ite_eq_left hlHnp] at hok; cases hok
            rw [ite_eq_right hlHnp] at hok
            simp only [Option.some.injEq, Prod.mk.injEq] at hok
            rcases hok with ⟨hl_eq, hc_eq⟩
            have hlHC : lHIv.Contains ((L1 + L0) / 2) := by
              simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.add_contains hl1C hl0C)
            have hcHC : cHIv.Contains ((c1 + c0) / 2) := by
              simpa only [Int.cast_ofNat] using FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
                (FixedIv.add_contains hc1C hc0C)
            have hLH_pos : 0 < (L1 + L0) / 2 :=
              lt_of_lt_of_le (div_pos (by exact_mod_cast (not_le.mp hlHnp)) hS) hlHC.1
            rw [hl_eq] at hlHC; rw [hc_eq] at hcHC
            refine ⟨(L1 + L0) / 2, (c1 + c0) / 2, hlHC, hcHC, hLH_pos, fun j => ?_⟩
            simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            have h0 := hord0 j; have h1 := hord1 j
            have hsplit : (scaledSectorArea D j - (1 / 2) * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
                (1 / 2) * A0 =
                ((scaledSectorArea D j - scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 + A0 +
                 scaledSectorArea D j / upperRadius ^ 2) / 2 := by ring
            rw [hsplit]; linarith only [h0, h1]
          · rw [ite_eq_left (show ((2 == 2) = true) from rfl)] at hok
            simp only [Option.some.injEq, Prod.mk.injEq] at hok
            rcases hok with ⟨hl_eq, hc_eq⟩
            rw [hl_eq] at hl1C; rw [hc_eq] at hc1C
            refine ⟨L1, c1, hl1C, hc1C, hL1_pos, fun j => ?_⟩
            simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, one_mul]
            exact hord1 j

/-- Soundness of `ocOrdLineIv`: 3-line wrapper around `ocOrdLineIvAux_sound`. -/
theorem ocOrdLineIv_sound (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    {tauMode zrN d0N : Nat} {lIv cOrdIv : FixedIv}
    (htm : tauMode = 0 ∨ tauMode = 1 ∨ tauMode = 2)
    (hok : ocOrdLineIv tauMode zrN d0N = some (lIv, cOrdIv)) :
    ∃ (L cOrd : ℝ), lIv.Contains L ∧ cOrdIv.Contains cOrd ∧ 0 < L ∧
      ∀ j : Fin D.B,
        let tau : ℝ := if tauMode = 0 then 0 else if tauMode = 1 then 1 / 2 else 1
        L * scaledPolarGap D j + cOrd ≤
          (scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
            tau * A0 := by
  have hdMinC : (FixedIv.ofFrac 37 200).Contains (37 / 200 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have ha2C : (FixedIv.scaleInt 2 alpha30Iv).Contains (2 * Real.arcsin upperRadius) := by
    simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 2 alpha30Iv_contains
  have hbMaxC : (FixedIv.ofFrac 155 1000).Contains (155 / 1000 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have h148C : (FixedIv.ofFrac 148 100).Contains (148 / 100 : ℝ) := FixedIv.ofFrac_contains (by decide)
  have hlhsC : (FixedIv.divPosInt (FixedIv.mul (FixedIv.sq m30Iv) (FixedIv.sin (FixedIv.ofFrac 37 200))) 2).Contains
      ((1 / 2) * M0 ^ 2 * Real.sin (37 / 200)) := by
    have h := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2)
      (FixedIv.mul_contains (FixedIv.sq_contains m30Iv_contains) (FixedIv.sin_contains hdMinC))
    rwa [show ((M0 ^ 2 * Real.sin (37 / 200)) / ((2 : Int) : ℝ)) = (1 / 2) * M0 ^ 2 * Real.sin (37 / 200) by
      push_cast; ring] at h
  exact ocOrdLineIvAux_sound D hT hdMinC ha2C hbMaxC h148C hlhsC htm hok

/-- Every Delaunay face `f: D.Face` is `boundaryEdgeFace D j` for AT MOST `2` boundary edges `j: Fin D.B`
(and at most `1` if `f` is not an `OOO` face). Used for unconditional `τ = 1/2` tax accounting. -/
private lemma boundaryEdgeFace_preimage_card_le_two (D : RadialStrictVoronoiCover 30 radius) (f : D.Face) :
    (Finset.univ.filter (fun j : Fin D.B => boundaryEdgeFace D j = f)).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  have hcard3 : 3 ≤ (Finset.univ.filter (fun j : Fin D.B => boundaryEdgeFace D j = f)).card := hgt
  obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hcard3
  have hinj : Set.InjOn D.boundary.owner (S3 : Set (Fin D.B)) := fun _ _ _ _ h => D.owner_injective h
  have himg_sub : S3.image D.boundary.owner ⊆ f.val := by
    intro w hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [← (Finset.mem_filter.mp (hS3sub hj)).2]; exact boundaryEdgeFace_mem_left D j
  have himg_card : (S3.image D.boundary.owner).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, hS3card]
  have hf_card : f.val.card ≤ 3 := by rw [← positiveTriangle_vertices f]; exact Finset.card_le_three
  have hf_eq : f.val = S3.image D.boundary.owner :=
    (Finset.eq_of_subset_of_card_le himg_sub (by omega)).symm
  -- Hence `D.boundary.next` maps `S3` into `S3`.
  have hclosed : ∀ j ∈ S3, D.boundary.next j ∈ S3 := by
    intro j hj
    have hmem : D.boundary.owner (D.boundary.next j) ∈ f.val := by
      rw [← (Finset.mem_filter.mp (hS3sub hj)).2]; exact boundaryEdgeFace_mem_right D j
    rw [hf_eq] at hmem
    obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem
    rwa [← D.owner_injective heq]
  obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
  have hstep_mem : ∀ t : ℕ, ownerStep D t j0 ∈ S3 := by
    intro t; induction t with
    | zero => simpa [ownerStep] using hj0
    | succ k ih =>
      have hst : ownerStep D (k + 1) j0 = D.boundary.next (ownerStep D k j0) :=
        Function.iterate_succ_apply' D.boundary.next k j0
      rw [hst]; exact hclosed _ ih
  have h4sub : ((Finset.univ : Finset (Fin 4)).image (fun t => ownerStep D t.val j0)) ⊆ S3 := by
    intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hstep_mem t.val
  have h4inj : Function.Injective (fun t : Fin 4 => ownerStep D t.val j0) := fun x y h => by
    dsimp only at h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D j0 (by omega) (by omega)).mp h)
  have h4card := Finset.card_le_card h4sub
  rw [Finset.card_image_of_injective _ h4inj, Finset.card_univ, Fintype.card_fin, hS3card] at h4card
  omega

/-- On `remE ⊆ Fin D.B` disjoint from `oooBoundaryEdges D`, `j ↦ boundaryEdgeFace D j` is INJECTIVE. -/
private lemma boundaryEdgeFace_injOn_nonOOO (D : RadialStrictVoronoiCover 30 radius)
    {remE : Finset (Fin D.B)} (hdisj : Disjoint remE (oooBoundaryEdges D)) :
    Set.InjOn (boundaryEdgeFace D) (remE : Set (Fin D.B)) := by
  intro j1 hj1 j2 hj2 hEq
  by_contra hne
  have hnot1 : boundaryEdgeApex D j1 ∉ BoundarySites D := by
    intro hB; exact Finset.disjoint_left.mp hdisj hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hB⟩)
  have hB7 : 7 ≤ D.B := seven_le_boundary D
  -- `boundaryEdgeFace D j1` has 2 boundary vertices `{O_{j1}, O_{next j1}}` and 1 non-boundary vertex `apex j1`.
  have hj2L : D.boundary.owner j2 ∈ (boundaryEdgeFace D j1).val := hEq ▸ boundaryEdgeFace_mem_left D j2
  have hj2R : D.boundary.owner (D.boundary.next j2) ∈ (boundaryEdgeFace D j1).val := hEq ▸ boundaryEdgeFace_mem_right D j2
  rw [boundaryEdgeFace_val] at hj2L hj2R
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj2L hj2R
  have hneA1 : D.boundary.owner j2 ≠ boundaryEdgeApex D j1 := fun h => hnot1 (h ▸ D.boundary.owner_boundary j2)
  have hneA2 : D.boundary.owner (D.boundary.next j2) ≠ boundaryEdgeApex D j1 :=
    fun h => hnot1 (h ▸ D.boundary.owner_boundary _)
  rcases hj2L with hL | hL | hL
  · exact hne (D.owner_injective hL).symm
  · have h2eq : j2 = D.boundary.next j1 := D.owner_injective hL
    rcases hj2R with hR | hR | hR
    · have h2 : ownerStep D 2 j1 = ownerStep D 0 j1 := by
        have h1 : D.boundary.next (D.boundary.next j1) = j1 := D.owner_injective (h2eq ▸ hR)
        simpa [ownerStep] using h1
      rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h2
      have := (boundaryShift_eq_iff D j1 (by omega) (by omega)).mp h2; omega
    · have h1 : D.boundary.next j2 = j2 := (D.owner_injective hR).trans h2eq.symm
      exact D.boundary.neighbor_labels_ne (show 2 ≤ D.B by omega) j2 (congrArg D.boundary.owner h1.symm)
    · exact hneA2 hR
  · exact hneA1 hL

/-- Soundness of `checkOcBudgetCmp` for opaque intervals (zero ground `FixedIv` WHNF). -/
private lemma checkOcBudgetCmp_sound {lIv cOrdIv twoPiIv a0I : FixedIv}
    {nOrd fRem : Nat} {sumM : Int} {L cOrd tp a0R : ℝ}
    (hL : lIv.Contains L) (hc : cOrdIv.Contains cOrd) (htp : twoPiIv.Contains tp) (ha0 : a0I.Contains a0R)
    (hok : checkOcBudgetCmp lIv cOrdIv twoPiIv a0I nOrd fRem sumM = true) :
    (fRem : ℝ) * a0R < (nOrd : ℝ) * cOrd + L * tp + (sumM : ℝ) / 1000 := by
  unfold checkOcBudgetCmp at hok
  simp only [decide_eq_true_eq] at hok
  have htotC : (FixedIv.add
      (FixedIv.add (FixedIv.scaleInt (nOrd : Int) cOrdIv) (FixedIv.mul lIv twoPiIv))
      (FixedIv.ofFrac sumM 1000)).Contains
      ((nOrd : ℝ) * cOrd + L * tp + (sumM : ℝ) / 1000) := by
    refine FixedIv.add_contains (FixedIv.add_contains ?_ (FixedIv.mul_contains hL htp))
      (FixedIv.ofFrac_contains (by decide))
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (nOrd : Int) hc
  have hfRemC : (FixedIv.scaleInt (fRem : Int) a0I).Contains ((fRem : ℝ) * a0R) := by
    simpa only [Int.cast_natCast] using FixedIv.scaleInt_contains (fRem : Int) ha0
  have hlt : ((FixedIv.scaleInt (fRem : Int) a0I).hi : ℝ) / S <
      ((FixedIv.add (FixedIv.add (FixedIv.scaleInt (nOrd : Int) cOrdIv) (FixedIv.mul lIv twoPiIv))
        (FixedIv.ofFrac sumM 1000)).lo : ℝ) / S :=
    div_lt_div_of_pos_right (by exact_mod_cast hok) S_pos_real
  linarith only [hfRemC.2, hlt, htotC.1]

private lemma checkOcGroupBudgetsAux_extract {gid : Nat} {opt : Option (FixedIv × FixedIv)}
    {items : List (Nat × Nat × Int × List (Nat × Nat))}
    (hgb : checkOcGroupBudgetsAux gid opt items = true) :
    ∃ lIv cOrdIv, opt = some (lIv, cOrdIv) ∧
      lIv.hi * ocK ≤ ocGroupLHiK gid * S ∧
      cOrdIv.hi ≤ a0Iv.lo ∧
      ∀ nOrd fRem bonusMilli caps, (nOrd, fRem, bonusMilli, caps) ∈ items →
        checkOcBudgetWith gid lIv cOrdIv nOrd fRem bonusMilli caps = true := by
  cases opt with
  | none => cases hgb
  | some pLine =>
    rcases pLine with ⟨lIv, cOrdIv⟩
    unfold checkOcGroupBudgetsAux at hgb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgb
    exact ⟨lIv, cOrdIv, rfl, hgb.1.1, hgb.1.2, fun nOrd fRem bonusMilli caps hmem =>
      List.all_eq_true.mp hgb.2 (nOrd, fRem, bonusMilli, caps) hmem⟩

private lemma checkOcBudgetWithAux_extract {lIv cOrdIv : FixedIv} {nOrd fRem : Nat}
    {bonusMilli : Int} {capSumOpt : Option Int}
    (hok : checkOcBudgetWithAux lIv cOrdIv nOrd fRem bonusMilli capSumOpt = true) :
    ∃ capSumM, capSumOpt = some capSumM ∧
      checkOcBudgetCmp lIv cOrdIv FixedIv.twoPi a0Iv nOrd fRem (capSumM + bonusMilli) = true := by
  cases capSumOpt with
  | none => cases hok
  | some capSumM => exact ⟨capSumM, rfl, hok⟩

/-- **Master Open-Chain Contradiction Engine**:
connects ANY entry `(nOrd, fRem, bonusMilli, caps) ∈ ocGroupBudgetList gid` (`gid < 8`)
directly to a geometric face/arc partition on `D`, yielding `False`. -/
private theorem ocBudget_contradiction (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {gid nOrd fRem Δ : Nat} {bonusMilli : Int}
    {caps : List (Nat × Nat)}
    (hgid : gid < 8)
    (hMem : (nOrd, fRem, bonusMilli, caps) ∈ ocGroupBudgetList gid)
    (hCapsValid : ∀ p ∈ caps,
      (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2 ∨ p.1 = 3) ∧ (p.1 = 2 ∨ p.1 = 3 → 1 ≤ p.2))
    (remE : Finset (Fin D.B)) (hremCard : remE.card + Δ = nOrd)
    (dCaps : Fin caps.length → ℝ) (capVals : Fin caps.length → ℝ)
    (hd0 : ∀ i : Fin caps.length, 0 ≤ dCaps i)
    (hdom : ∀ i : Fin caps.length,
      let ck := (caps[i]).1; let m := (caps[i]).2
      (ck = 0 ∨ ck = 1 → dCaps i ≤ 2 * Real.arcsin (1 / M0)) ∧
      (ck = 2 → dCaps i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (dCaps i) ≤ 4) ∧
      (ck = 3 → dCaps i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (dCaps i) ≤ 9))
    (hSumAngle : (∑ j ∈ remE, scaledPolarGap D j) + ∑ i : Fin caps.length, dCaps i = 2 * Real.pi)
    (hCapLower : (∑ i : Fin caps.length, ocCapFn (caps[i]).1 (caps[i]).2 (dCaps i)) +
        (bonusMilli : ℝ) / 1000 ≤ ∑ i : Fin caps.length, capVals i)
    (hTotalArea :
      let tau : ℝ := if (ocGroupParams gid).1 = 0 then 0 else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1
      (∑ j ∈ remE, ((scaledSectorArea D j - tau * scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        tau * A0)) + ∑ i : Fin caps.length, capVals i + (Δ : ℝ) * A0 ≤ (fRem : ℝ) * A0) : False := by
  have hgb : checkOcGroupBudgets gid (ocGroupBudgetList gid) = true := by
    interval_cases gid
    · exact checkOcBudgetsG0_ok
    · exact checkOcBudgetsG1_ok
    · exact checkOcBudgetsG2_ok
    · exact checkOcBudgetsG3_ok
    · exact checkOcBudgetsG4_ok
    · exact checkOcBudgetsG5_ok
    · exact checkOcBudgetsG6_ok
    · exact checkOcBudgetsG7_ok
  obtain ⟨lIv, cOrdIv, hline, hlHi_le, hcLeA0, hall_items⟩ := checkOcGroupBudgetsAux_extract hgb
  have hitem_ok := hall_items nOrd fRem bonusMilli caps hMem
  have htm_valid : (ocGroupParams gid).1 = 0 ∨ (ocGroupParams gid).1 = 1 ∨ (ocGroupParams gid).1 = 2 := by
    interval_cases gid <;> simp [ocGroupParams]
  obtain ⟨L, cOrd, hLC, hcC, _, hOrd⟩ := ocOrdLineIv_sound D hT htm_valid hline
  have hcOrd_le_A0 : cOrd ≤ A0 :=
    hcC.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hcLeA0) S_pos_real.le).trans a0Iv_contains.1)
  have hL_le_hiK : L ≤ (ocGroupLHiK gid : ℝ) / ocK := by
    have hdiv : (lIv.hi : ℝ) / S ≤ (ocGroupLHiK gid : ℝ) / ocK := by
      rw [div_le_div_iff₀ S_pos_real ocK_pos_real]; exact_mod_cast hlHi_le
    exact hLC.2.trans hdiv
  have hfold_spec : ∀ (cs : List (Nat × Nat)) (acc : Int) (res : Int),
      cs.foldlM (fun a (ck, m) => match ocLookupTgt gid ck m with | some t => some (a + t) | none => none) acc = some res →
      ∀ (ds : Fin cs.length → ℝ),
        (∀ i : Fin cs.length, 0 ≤ ds i) →
        (∀ i : Fin cs.length,
          ((cs[i]).1 = 0 ∨ (cs[i]).1 = 1 ∨ (cs[i]).1 = 2 ∨ (cs[i]).1 = 3) ∧
          ((cs[i]).1 = 2 ∨ (cs[i]).1 = 3 → 1 ≤ (cs[i]).2)) →
        (∀ i : Fin cs.length,
          let ck := (cs[i]).1; let m := (cs[i]).2
          (ck = 0 ∨ ck = 1 → ds i ≤ 2 * Real.arcsin (1 / M0)) ∧
          (ck = 2 → ds i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (ds i) ≤ 4) ∧
          (ck = 3 → ds i ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m (ds i) ≤ 9)) →
        ((res - acc : Int) : ℝ) / 1000 ≤
          ∑ i : Fin cs.length, (ocCapFn (cs[i]).1 (cs[i]).2 (ds i) - L * ds i) := by
    intro cs
    induction cs with
    | nil =>
      intro acc res hfm _ _ _ _
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfm
      subst hfm; simp
    | cons hd tl ih =>
      intro acc res hfm ds hds0 hval hdms
      simp only [List.foldlM_cons, Option.bind_eq_bind] at hfm
      cases hlk : ocLookupTgt gid hd.1 hd.2 with
      | none => rw [hlk] at hfm; cases hfm
      | some t =>
        rw [hlk] at hfm; simp only [Option.bind_some] at hfm
        have h0_lt : (t : ℝ) / 1000 ≤
            ocCapFn hd.1 hd.2 (ds 0) - ((ocGroupLHiK gid : ℝ) / ocK) * ds 0 :=
          (ocCapLower_of_group hgid (hval 0).1 (hval 0).2 hlk (hds0 0) (hdms 0)).le
        have hLmul : L * ds 0 ≤ ((ocGroupLHiK gid : ℝ) / ocK) * ds 0 :=
          mul_le_mul_of_nonneg_right hL_le_hiK (hds0 0)
        have htl := ih (acc + t) res hfm (fun i => ds i.succ)
          (fun i => hds0 i.succ) (fun i => hval i.succ) (fun i => hdms i.succ)
        have hsum : ∑ i : Fin (hd :: tl).length, (ocCapFn ((hd :: tl)[i]).1 ((hd :: tl)[i]).2 (ds i) - L * ds i) =
            (ocCapFn hd.1 hd.2 (ds 0) - L * ds 0) +
            ∑ i : Fin tl.length, (ocCapFn (tl[i]).1 (tl[i]).2 (ds i.succ) - L * ds i.succ) :=
          Fin.sum_univ_succ (fun i : Fin (tl.length + 1) =>
            ocCapFn ((hd :: tl)[i]).1 ((hd :: tl)[i]).2 (ds i) - L * ds i)
        have hsub : ((res - acc : Int) : ℝ) / 1000 = (t : ℝ) / 1000 + ((res - (acc + t) : Int) : ℝ) / 1000 := by
          push_cast; ring
        rw [hsum, hsub]
        linarith only [h0_lt, hLmul, htl]
  obtain ⟨capSumM, hfold, hcmp_ok⟩ := checkOcBudgetWithAux_extract hitem_ok
  have hcaps_sum := hfold_spec caps 0 capSumM hfold dCaps hd0
    (fun i => hCapsValid (caps[i]) (List.getElem_mem _)) hdom
  simp only [sub_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcaps_sum
  have hord_sum : L * (∑ j ∈ remE, scaledPolarGap D j) + (remE.card : ℝ) * cOrd ≤
      ∑ j ∈ remE, ((scaledSectorArea D j - (if (ocGroupParams gid).1 = 0 then 0
        else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1) *
        scaledFaceArea D (boundaryEdgeFace D j)) / upperRadius ^ 2 +
        (if (ocGroupParams gid).1 = 0 then 0
        else if (ocGroupParams gid).1 = 1 then 1 / 2 else 1) * A0) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ remE) => hOrd j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hcard_R : (remE.card : ℝ) + (Δ : ℝ) = (nOrd : ℝ) := by exact_mod_cast hremCard
  have hdelta_le : (Δ : ℝ) * cOrd ≤ (Δ : ℝ) * A0 :=
    mul_le_mul_of_nonneg_left hcOrd_le_A0 (Nat.cast_nonneg Δ)
  have hstrict := checkOcBudgetCmp_sound hLC hcC FixedIv.twoPi_contains a0Iv_contains hcmp_ok
  have hcm_split : ((capSumM + bonusMilli : Int) : ℝ) / 1000 =
      (capSumM : ℝ) / 1000 + (bonusMilli : ℝ) / 1000 := by push_cast; ring
  rw [hcm_split] at hstrict
  have h2pi_mul : L * (2 * Real.pi) =
      L * (∑ j ∈ remE, scaledPolarGap D j) + L * (∑ i : Fin caps.length, dCaps i) := by
    rw [← mul_add, hSumAngle]
  have hnOrd_mul : (nOrd : ℝ) * cOrd = (remE.card : ℝ) * cOrd + (Δ : ℝ) * cOrd := by
    rw [← hcard_R, add_mul]
  linarith only [hstrict, h2pi_mul, hnOrd_mul, hord_sum, hdelta_le, hcaps_sum, hCapLower, hTotalArea]

/-- Tail invariance: for `6 ≤ m` and `d ≤ 2`, `threeEdgeT m d ≤ 0` and `threeEdgeT 6 d ≤ 0`,
so `threeEdgeP m d = threeEdgeP 6 d`, `threeEdgeZ m d = threeEdgeZ 6 d`, and
`threeEdgePsi m d = threeEdgePsi 6 d`. -/
private lemma threeEdgePsi_eq_six_of_ge_six {m : ℕ} (hm6 : 6 ≤ m) {d : ℝ} (hd2 : d ≤ 2) :
    threeEdgeZ m d = threeEdgeZ 6 d ∧ threeEdgePsi m d = threeEdgePsi 6 d := by
  have hα : (ocAlphaLoK : ℝ) / ocK ≤ Real.arcsin upperRadius := ocKConsts_sound.2.2.2.1
  have hα_gt : (219 : ℝ) / 1000 < (ocAlphaLoK : ℝ) / ocK := by norm_num [ocAlphaLoK, ocK]
  have hm5 : (5 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ m - 1 by omega)
  have ht_m : threeEdgeT m d ≤ 0 := by
    unfold threeEdgeT; nlinarith only [hd2, hα, hα_gt, hm5]
  have ht_6 : threeEdgeT 6 d ≤ 0 := by
    unfold threeEdgeT; norm_num; nlinarith only [hd2, hα, hα_gt]
  have hP : threeEdgeP m d = threeEdgeP 6 d := by
    unfold threeEdgeP; rw [ite_eq_left ht_m, ite_eq_left ht_6]
  have hZ : threeEdgeZ m d = threeEdgeZ 6 d := by unfold threeEdgeZ; rw [hP]
  refine ⟨hZ, ?_⟩
  unfold threeEdgePsi; rw [hP, hZ]

/-! #### Sharp Unconditional Shell-Count & Fan-Degree Bounds (`B = 15, 18, 19`) -/

/-- **Unconditional `B = 15 → 8 ≤ shellCount D`**:
on `m = 30, B = 15`, `oooBoundaryEdges D = ∅` and `maxFanDegree D ≤ 2`, so `15 ≤ 2 * K` ⇒ `8 ≤ K`. -/
theorem b15_shellCount_ge_eight_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB15 : D.B = 15) :
    8 ≤ shellCount D := by
  have hooo := (unconditional_b15_ooo_empty D hT hB15).1
  have hg := (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
  have hg2 : maxFanDegree D ≤ 2 := by simpa [hB15, gReqByB] using hg
  have hsum := fanDegree_sum_add_ooo_eq_B D
  rw [hooo, Finset.card_empty, add_zero, hB15] at hsum
  have hle : ∑ s ∈ ShellSites D, fanDegree D s ≤ ∑ _s ∈ ShellSites D, (2 : ℕ) :=
    Finset.sum_le_sum fun s hs => (fanDegree_le_maxFanDegree D hs).trans hg2
  rw [Finset.sum_const, smul_eq_mul, ShellSites_card] at hle
  omega

/-- **Unconditional `B = 19 → maxFanDegree D ≤ 4`** (directly from `unconditional_maxFanDegree_le_gReqByB`). -/
theorem b19_maxFanDegree_le_four_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB19 : D.B = 19) :
    maxFanDegree D ≤ 4 := by
  simpa [hB19, gReqByB] using (unconditional_maxFanDegree_le_gReqByB D hT hm30).1

/-- Helper: `threeEdgeP m d ≤ s_a * s_{a+m}` for any chain span `1 ≤ m < D.B` on `D`. -/
private lemma ffc_threeEdgeP_le_prod (D : RadialStrictVoronoiCover 30 radius) (hT : ResidualTarget D)
    (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) :
    threeEdgeP m (chainPolarSpan D m a) ≤
      scaledNormRadius D (D.boundary.owner a) *
      scaledNormRadius D (D.boundary.owner (ownerStep D m a)) := by
  have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
  have h1 := scaledFootprintHalfAngle_mem D hT.1 a
  have h2 := scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)
  rw [alphaMax_Q0_eq] at h1 h2
  have hs1 := scaledNormRadius_eq_radialRho D hT.1 a
  have hs2 := scaledNormRadius_eq_radialRho D hT.1 (ownerStep D m a)
  rw [hs1, hs2]
  unfold threeEdgeP
  split_ifs with ht
  · have hM1 := lemma_B1_radial_band D hT.1 a
    have hM2 := lemma_B1_radial_band D hT.1 (ownerStep D m a)
    rw [hs1] at hM1; rw [hs2] at hM2
    have hM0_nn : 0 ≤ M0 := ffc_M0_nonneg
    nlinarith only [hM1.1, hM2.1, hM0_nn]
  · push Not at ht
    have hub := chainPolarSpan_upper D hT.1 a m hm1
    rw [alphaMax_Q0_eq] at hub
    have ht0_le : 2 * threeEdgeT m (chainPolarSpan D m a) ≤
        scaledFootprintHalfAngle D (D.boundary.owner a) +
        scaledFootprintHalfAngle D (D.boundary.owner (ownerStep D m a)) := by
      unfold threeEdgeT; linarith
    have h := open_chain_radial_product_ge upperRadius_pos hu27 h1.1 h1.2 h2.1 h2.2
      (by linarith) ht0_le
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h

/-- Helper: for any 2-edge chain `O_a — p — O_{a+m}` (`1 ≤ m ≤ 7`, `m < D.B`) with
`chainPolarSpan D m a ≤ 2 * Real.arcsin (2 / M0)` (or `dCap < π`),
`dCap ≤ min (2 m α) 2 ∧ threeEdgeZ m dCap ≤ 4` AND
`twoEdgePsi m dCap ≤ (cross p0 p1 + cross p1 p2) / (2 U²)` (0-tax) AND
`twoEdgePsi m dCap + 199 / 1000 ≤ (cross p0 p1 + cross p1 p2) / (2 U²) + (1/2)(q(l1) + q(l2))`. -/
private lemma ffc_twoEdge_chain_psi_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (a : Fin D.B) {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hmB : m < D.B)
    {p : Fin D.m}
    (hadj1 : VoronoiAdjacent D.center (D.boundary.owner a) p)
    (hadj2 : VoronoiAdjacent D.center p (D.boundary.owner (ownerStep D m a)))
    (hshort : chainPolarSpan D m a ≤ Real.pi) :
    let d := chainPolarSpan D m a
    let p0 := scaledCenter D (D.boundary.owner a)
    let p1 := scaledCenter D p
    let p2 := scaledCenter D (D.boundary.owner (ownerStep D m a))
    0 ≤ d ∧ d ≤ min (2 * (m : ℝ) * Real.arcsin upperRadius) 2 ∧ threeEdgeZ m d ≤ 4 ∧
    twoEdgePsi m d ≤ (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) ∧
    twoEdgePsi m d + 199 / 1000 ≤
      (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) +
      (1 / 2) * (edgeFaceTax (length (vsub p1 p0) / upperRadius) +
        edgeFaceTax (length (vsub p2 p1) / upperRadius)) := by
  intro d p0 p1 p2
  have hu := upperRadius_pos
  have hd_pos : 0 < d := Finset.sum_pos (fun _ _ => (lemma_B4_ccw_order D hT.1).2.2.1 _)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hd_leM : d ≤ 2 * (m : ℝ) * Real.arcsin upperRadius := by
    have hub := chainPolarSpan_upper D hT.1 a m hm1; rw [alphaMax_Q0_eq] at hub
    have h1 := (scaledFootprintHalfAngle_mem D hT.1 a).2; rw [alphaMax_Q0_eq] at h1
    have h2 := (scaledFootprintHalfAngle_mem D hT.1 (ownerStep D m a)).2; rw [alphaMax_Q0_eq] at h2
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
    rw [← hm_sub]; linarith only [hub, h1, h2]
  let q0 : Point := (p0.1 / upperRadius, p0.2 / upperRadius)
  let q1 : Point := (p1.1 / upperRadius, p1.2 / upperRadius)
  let q2 : Point := (p2.1 / upperRadius, p2.2 / upperRadius)
  have hlen_div : ∀ a' b' : Point,
      length (vsub (b'.1 / upperRadius, b'.2 / upperRadius) (a'.1 / upperRadius, a'.2 / upperRadius)) =
      length (vsub b' a') / upperRadius := fun a' b' => by
    unfold length
    conv_rhs => rw [← Real.sqrt_sq hu.le, ← Real.sqrt_div (by dsimp [sqNorm]; positivity)]
    congr 1; dsimp [sqNorm, vsub]; field_simp [hu.ne']
  have hcr_div : ∀ a' b' : Point,
      cross (a'.1 / upperRadius, a'.2 / upperRadius) (b'.1 / upperRadius, b'.2 / upperRadius) =
      cross a' b' / upperRadius ^ 2 := fun a' b' => by dsimp [cross]; field_simp [hu.ne']
  have hl1 : length (vsub q1 q0) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj1).le
  have hl2 : length (vsub q2 q1) ≤ 2 := by
    rw [hlen_div, div_le_iff₀ hu]; exact (scaled_voronoiAdjacent_length_lt D hT.1 hadj2).le
  obtain ⟨hx4, h0tax, hhtax⟩ := two_edge_chain_area_bounds q0 q1 q2 hl1 hl2
  rw [hcr_div, hcr_div, hcr_div] at h0tax hhtax
  rw [hlen_div, hlen_div] at hhtax
  set x := length (vsub q2 q0)
  have hx_sq : x ^ 2 = sqDist p0 p2 / upperRadius ^ 2 := by
    dsimp [x]; rw [hlen_div, div_pow, length_sq, sqDist_eq]; congr 1; dsimp [sqNorm, vsub, dot]; ring
  set s1 := scaledNormRadius D (D.boundary.owner a)
  set s2 := scaledNormRadius D (D.boundary.owner (ownerStep D m a))
  have hid := chainPolarSpan_angle_identity D hT.1 a (r := m) hmB.le
  have hs1_def : s1 = length p0 / upperRadius := rfl
  have hs2_def : s2 = length p2 / upperRadius := rfl
  have hcr02 : cross p0 p2 / (2 * upperRadius ^ 2) = (1 / 2) * s1 * s2 * Real.sin d := by
    have hcr := hid.2.2.2.1
    dsimp only [p0, p2, d]
    rw [hcr, hs1_def, hs2_def]; dsimp only [p0, p2]; field_simp [hu.ne']
  have hchord : sqDist p0 p2 / upperRadius ^ 2 = (s1 - s2) ^ 2 + 2 * s1 * s2 * (1 - Real.cos d) := by
    have hdt := hid.2.2.1
    have hsq : sqDist p0 p2 = length p0 ^ 2 + length p2 ^ 2 - 2 * dot p0 p2 := by
      rw [sqDist_eq, length_sq, length_sq]
    rw [hsq, show dot p0 p2 = length p0 * length p2 * Real.cos d from hdt, hs1_def, hs2_def]
    field_simp [hu.ne']; ring
  have hP_le : threeEdgeP m d ≤ s1 * s2 := ffc_threeEdgeP_le_prod D hT a hm1
  have h1mc_nn : 0 ≤ 1 - Real.cos d := sub_nonneg.mpr (Real.cos_le_one d)
  have hsin_nn : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd_pos.le hshort
  have h4z_le_x2 : 4 * threeEdgeZ m d ≤ x ^ 2 := by
    unfold threeEdgeZ; rw [hx_sq, hchord]
    have hmul := mul_le_mul_of_nonneg_right hP_le h1mc_nn
    nlinarith only [hmul, sq_nonneg (s1 - s2)]
  have hz_le4 : threeEdgeZ m d ≤ 4 := by
    have hx_nn : 0 ≤ x := length_nonneg _
    nlinarith only [h4z_le_x2, hx4, hx_nn]
  have hd_le2 : d ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hcos_le : Real.cos d ≤ Real.cos 2 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨hd_pos.le, hshort⟩ hgt.le
    have hcos2 : Real.cos 2 ≤ (ocFastCosHi (2 * ocK) : ℝ) / ocK := by
      have h := (ocFastTrig_sound (by decide : (0 : Int) ≤ 2 * ocK)).2.2
      have heq : ((2 * ocK : Int) : ℝ) / ocK = 2 := by push_cast; field_simp [ocK_pos_real.ne']
      rwa [heq] at h
    have hcos2_lt : (ocFastCosHi (2 * ocK) : ℝ) / ocK < -1 / 3 := by
      have hchk : 3 * ocFastCosHi (2 * ocK) < -ocK := by decide +kernel
      have h1 : ((3 * ocFastCosHi (2 * ocK) : Int) : ℝ) < ((-ocK : Int) : ℝ) := by exact_mod_cast hchk
      push_cast at h1; rw [div_lt_iff₀ ocK_pos_real]; linarith
    have hM2_le : (ocM2LoK : ℝ) / ocK ≤ threeEdgeP m d := by
      have hu27 : upperRadius ≤ 2 / 7 := by unfold upperRadius upperRadiusQ; norm_num
      have hP_ge : M0 ^ 2 ≤ threeEdgeP m d := by
        unfold threeEdgeP; split_ifs with ht
        · exact le_rfl
        · push Not at ht
          have hT_le : threeEdgeT m d ≤ Real.arcsin upperRadius := by
            unfold threeEdgeT
            have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by cases m with | zero => omega | succ k => push_cast; ring
            rw [← hm_sub] at hd_leM; linarith only [hd_leM]
          have hr := (strictMonoOn_radialRho upperRadius_pos hu27).monotoneOn
            ⟨le_rfl, Real.arcsin_nonneg.mpr upperRadius_pos.le⟩ ⟨ht.le, hT_le⟩ ht.le
          have hr0 : radialRho upperRadius 0 = M0 := ffc_radialRho_zero
          rw [hr0] at hr
          have hM0_nn : 0 ≤ M0 := ffc_M0_nonneg
          nlinarith only [hr, hM0_nn]
      exact ocKConsts_sound.2.2.1.trans hP_ge
    have hM2_gt : (12 : ℝ) < (ocM2LoK : ℝ) / ocK := by norm_num [ocM2LoK, ocK]
    unfold threeEdgeZ at hz_le4
    nlinarith only [hz_le4, hM2_le, hM2_gt, hcos_le, hcos2, hcos2_lt]
  have hz_nn : 0 ≤ threeEdgeZ m d := by
    unfold threeEdgeZ
    have hP_nn : 0 ≤ threeEdgeP m d := by
      unfold threeEdgeP; split_ifs <;> positivity
    positivity
  have h2sz_le_x : 2 * Real.sqrt (threeEdgeZ m d) ≤ x := by
    have hsq : (2 * Real.sqrt (threeEdgeZ m d)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz_nn]; linarith only [h4z_le_x2]
    nlinarith only [hsq, Real.sqrt_nonneg (threeEdgeZ m d), length_nonneg (vsub q2 q0)]
  have hf2_le : twoEdgeFbar2 x ≤ twoEdgeFbar2 (2 * Real.sqrt (threeEdgeZ m d)) :=
    twoEdgeFbar2_anti ⟨by positivity, h2sz_le_x.trans hx4⟩ ⟨length_nonneg _, hx4⟩ h2sz_le_x
  have hsec_le : threeEdgeP m d * Real.sin d / 2 ≤ cross p0 p2 / (2 * upperRadius ^ 2) := by
    rw [hcr02]; have := mul_le_mul_of_nonneg_right hP_le hsin_nn; linarith
  have hcr_re : (cross p0 p2 / upperRadius ^ 2 - cross p0 p1 / upperRadius ^ 2 - cross p1 p2 / upperRadius ^ 2) / 2 =
      cross p0 p2 / (2 * upperRadius ^ 2) - (cross p0 p1 + cross p1 p2) / (2 * upperRadius ^ 2) := by ring
  rw [hcr_re] at h0tax hhtax
  unfold twoEdgePsi
  exact ⟨hd_pos.le, le_min hd_leM hd_le2, hz_le4, by linarith, by linarith⟩

/-- **Unconditional `B = 18, quadCapCount D = 1 → maxFanDegree D ≤ 3`**:
closes the sharp `B = 18, e_2 = 1` fan cap needed for `idx 85` & `idx 86` FlowDuality slices (`g_max = 3`). -/
theorem b18_e2_1_maxFanDegree_le_three_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm30 : D.m = 30) (hB18 : D.B = 18) (hq1 : quadCapCount D = 1) :
    maxFanDegree D ≤ 3 := by
  unfold maxFanDegree
  refine Finset.sup_le fun s hs => ?_
  by_contra hgt; push Not at hgt
  have hmax4 : maxFanDegree D ≤ 4 := by
    simpa [hB18, gReqByB] using (unconditional_maxFanDegree_le_gReqByB D hT hm30).1
  have hfan4 : fanDegree D s = 4 := by
    have hle := (fanDegree_le_maxFanDegree D hs).trans hmax4; omega
  obtain ⟨a, L, h4L, hLB, ha_adj, hb_adj, hshort, hsub⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.Realization.shell_fan_arc_hull D hT (by omega : 1 ≤ fanDegree D s)
  -- `L ≥ 6` is excluded immediately by `angle_dlen4_two_edge_cap_excluded` (`D.B - L ≤ 12`):
  by_cases hL6 : 6 ≤ L
  · exact DiskCovering.N30.Lower.Residual.Frontend.Realization.angle_dlen4_two_edge_cap_excluded D hT (by omega) hLB ha_adj hb_adj hshort (by omega)
  have hL45 : L = 4 ∨ L = 5 := by omega
  have hinj_arc : Function.Injective (fun t : Fin L => ownerStep D t.val a) := fun i j h => by
    dsimp only at h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D a (by omega) (by omega)).mp h)
  have harc_card : (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)).card = L := by
    rw [Finset.card_image_of_injective _ hinj_arc, Finset.card_univ, Fintype.card_fin]
  -- Rule out `L = 5` by no-separating-triangle `three_cycle_is_face` on the single missing edge.
  have hL4 : L = 4 := by
    rcases hL45 with h4 | h5
    · exact h4
    · exfalso
      have hdiff_card : ((Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, harc_card]; change L - fanDegree D s = 1; omega
      obtain ⟨kMiss, hkMiss_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hkMiss_mem : kMiss ∈ (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s := by
        rw [hkMiss_eq]; simp
      obtain ⟨jM, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hkMiss_mem).1
      have hnot_in : ownerStep D jM.val a ∉ shellBoundaryEdges D s := (Finset.mem_sdiff.mp hkMiss_mem).2
      have hother_in : ∀ t : Fin L, t ≠ jM → ownerStep D t.val a ∈ shellBoundaryEdges D s := fun t ht => by
        by_contra hnt
        have hmem : ownerStep D t.val a ∈ (Finset.univ.image (fun t : Fin L => ownerStep D t.val a)) \ shellBoundaryEdges D s :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, hnt⟩
        rw [hkMiss_eq, Finset.mem_singleton] at hmem; exact ht (hinj_arc hmem)
      have hleft_adj : VoronoiAdjacent D.center s (D.boundary.owner (ownerStep D jM.val a)) := by
        by_cases hj0 : jM.val = 0
        · rw [hj0]; simpa [ownerStep] using ha_adj
        · have hprev := hother_in ⟨jM.val - 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          have hap := (Finset.mem_filter.mp hprev).2
          have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val - 1) a); rw [hap] at hsp
          have hst : D.boundary.next (ownerStep D (jM.val - 1) a) = ownerStep D jM.val a := by
            rw [show D.boundary.next (ownerStep D (jM.val - 1) a) = ownerStep D ((jM.val - 1) + 1) a from
              (Function.iterate_succ_apply' D.boundary.next _ a).symm, show jM.val - 1 + 1 = jM.val by omega]
          rw [hst] at hsp
          exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val - 1) a)) hsp.2.2 hsp.1
            (hst ▸ boundaryEdgeFace_mem_right D (ownerStep D (jM.val - 1) a))
      have hright_adj : VoronoiAdjacent D.center s (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) := by
        have hst : D.boundary.next (ownerStep D jM.val a) = ownerStep D (jM.val + 1) a :=
          (Function.iterate_succ_apply' D.boundary.next _ a).symm
        rw [hst]
        by_cases hjlast : jM.val + 1 = L
        · rw [hjlast]; exact hb_adj
        · have hnxt := hother_in ⟨jM.val + 1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          have hap := (Finset.mem_filter.mp hnxt).2
          have hsp := boundaryEdgeApex_spec D (ownerStep D (jM.val + 1) a); rw [hap] at hsp
          exact adjacent_of_face D (boundaryEdgeFace D (ownerStep D (jM.val + 1) a)) hsp.2.1 hsp.1
            (boundaryEdgeFace_mem_left D (ownerStep D (jM.val + 1) a))
      have hbot_adj : VoronoiAdjacent D.center (D.boundary.owner (ownerStep D jM.val a))
          (D.boundary.owner (D.boundary.next (ownerStep D jM.val a))) :=
        adjacent_of_face D (boundaryEdgeFace D (ownerStep D jM.val a))
          (D.boundary.neighbor_labels_ne (show 2 ≤ D.B by have := seven_le_boundary D; omega) _)
          (boundaryEdgeFace_mem_left D _) (boundaryEdgeFace_mem_right D _)
      obtain ⟨f3, hf3⟩ := three_cycle_is_face D hleft_adj hbot_adj hright_adj.symm
      have hf3_eq : f3 = boundaryEdgeFace D (ownerStep D jM.val a) :=
        boundaryEdgeFace_unique D (ownerStep D jM.val a) (by rw [hf3]; simp) (by rw [hf3]; simp)
      have hsIn : s ∈ (boundaryEdgeFace D (ownerStep D jM.val a)).val := by rw [← hf3_eq, hf3]; simp
      have hsp := boundaryEdgeApex_spec D (ownerStep D jM.val a)
      rw [boundaryEdgeFace_val] at hsIn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsIn
      have hsNotB : s ∉ BoundarySites D := Finset.disjoint_left.mp (disjoint_boundary_shell D).symm hs
      have hap_eq : boundaryEdgeApex D (ownerStep D jM.val a) = s := by
        rcases hsIn with h | h | h
        · exact (hsNotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact (hsNotB (h ▸ D.boundary.owner_boundary _)).elim
        · exact h.symm
      exact hnot_in (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap_eq⟩)
  subst hL4
  -- Now `s` has 4 contiguous `SOO` edges `arcS` (`S_s` = 4 faces), disjoint from the 3-edge quad cap `arcQ` (`S_q` = 2 `OOO` faces).
  have hset_eq : shellBoundaryEdges D s = Finset.univ.image (fun t : Fin 4 => ownerStep D t.val a) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [harc_card]; exact hfan4.ge)
  have hallS : ∀ j : Fin 4, boundaryEdgeApex D (ownerStep D j.val a) = s := fun j =>
    (Finset.mem_filter.mp (show ownerStep D j.val a ∈ shellBoundaryEdges D s by
      rw [hset_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).2
  obtain ⟨kQ, hkQ⟩ := Finset.card_pos.mp (by unfold quadCapCount at hq1; omega : 0 < (quadCapIndices D).card)
  obtain ⟨qStart, qF1, qF2, hqNe, hq1B, hq2B, hqOOO, hqSpan, hqBound⟩ :=
    DiskCovering.N30.Lower.Residual.Frontend.Realization.quadCap_sector_telescope_and_bound D hT (Finset.mem_filter.mp hkQ).2
  let arcQ : Finset (Fin D.B) := (Finset.univ : Finset (Fin 3)).image (fun j => ownerStep D j.val qStart)
  let arcS : Finset (Fin D.B) := (Finset.univ : Finset (Fin 4)).image (fun j => ownerStep D j.val a)
  have hinjQ : Function.Injective (fun j : Fin 3 => ownerStep D j.val qStart) := fun i j h => by
    dsimp only at h
    rw [ownerStep_eq_boundaryShift, ownerStep_eq_boundaryShift] at h
    exact Fin.ext ((boundaryShift_eq_iff D qStart (by omega) (by omega)).mp h)
  have harcQ_card : arcQ.card = 3 := by rw [Finset.card_image_of_injective _ hinjQ, Finset.card_univ, Fintype.card_fin]
  have hdisjQS : Disjoint arcQ arcS := by
    rw [Finset.disjoint_left]; intro k hkQ' hkS'
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hkQ'
    obtain ⟨j2, _, heq⟩ := Finset.mem_image.mp hkS'
    have hB_ap : boundaryEdgeApex D (ownerStep D j1.val qStart) ∈ BoundarySites D :=
      (Finset.mem_filter.mp (hqOOO j1)).2
    rw [← heq, hallS j2] at hB_ap
    exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB_ap hs
  let remE : Finset (Fin D.B) := Finset.univ \ (arcQ ∪ arcS)
  have hremCard : remE.card = 11 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (arcQ ∪ arcS))
    rw [Finset.card_union_of_disjoint hdisjQS, harcQ_card, harc_card, Finset.card_univ, Fintype.card_fin] at h
    dsimp only [remE]; omega
  -- Disjoint face sets `SQ = {qF1, qF2}` (2 `OOO` faces) and `SS = {boundaryEdgeFace D j | j ∈ arcS}` (4 `SOO` faces):
  let SQ : Finset D.Face := {qF1, qF2}
  let SS : Finset D.Face := (Finset.univ : Finset (Fin 4)).image (fun j => boundaryEdgeFace D (ownerStep D j.val a))
  have hSS_inj : Function.Injective (fun j : Fin 4 => boundaryEdgeFace D (ownerStep D j.val a)) := by
    intro i j hEq
    have hdisjS : Disjoint arcS (oooBoundaryEdges D) := by
      rw [Finset.disjoint_left]; intro k hkS hkO
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hkS
      have hB_ap : boundaryEdgeApex D (ownerStep D t.val a) ∈ BoundarySites D := (Finset.mem_filter.mp hkO).2
      rw [hallS t] at hB_ap; exact Finset.disjoint_left.mp (disjoint_boundary_shell D) hB_ap hs
    exact hinj_arc (boundaryEdgeFace_injOn_nonOOO D hdisjS
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hEq)
  have hSS_card : SS.card = 4 := by rw [Finset.card_image_of_injective _ hSS_inj, Finset.card_univ, Fintype.card_fin]
  have hSQ_card : SQ.card = 2 := Finset.card_pair hqNe
  have hdisjF : Disjoint SQ SS := by
    rw [Finset.disjoint_left]; intro f hfQ hfS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfS
    have hsIn : s ∈ (boundaryEdgeFace D (ownerStep D j.val a)).val := by
      rw [← hallS j]; exact (boundaryEdgeApex_spec D _).1
    simp only [SQ, Finset.mem_insert, Finset.mem_singleton] at hfQ
    rcases hfQ with h | h
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hq1B (h ▸ hsIn)) hs
    · exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (hq2B (h ▸ hsIn)) hs
  let Fout : Finset D.Face := Finset.univ \ (SQ ∪ SS)
  have hFout_card : Fout.card = 34 := by
    have heul := face_count_euler D
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (SQ ∪ SS))
    have hu : (Finset.univ : Finset D.Face).card = D.faces.card := by
      rw [Finset.card_univ, Fintype.card_coe]; rfl
    rw [Finset.card_union_of_disjoint hdisjF, hSQ_card, hSS_card, hu] at h
    dsimp only [Fout]; omega
  -- Telescope 4 `SOO` faces via `fan_sector_face_telescope`:
  have htelS := DiskCovering.N30.Lower.Residual.Frontend.Realization.fan_sector_face_telescope D hT.1 (by decide : 1 ≤ 4) (by omega) hallS
  have hpsi2 := ffc_twoEdge_chain_psi_bounds D hT a (by decide : 1 ≤ 4) (by decide : 4 ≤ 7) (by omega)
    ha_adj.symm hb_adj (hshort.le.trans (by linarith [Real.arcsin_le_pi_div_two (2 / M0)]))
  have hor_eq : orient (scaledCenter D s) (scaledCenter D (D.boundary.owner a))
      (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) / 2 =
      (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D (D.boundary.owner (ownerStep D 4 a))) -
       cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D s) -
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) / 2 := by
    dsimp [orient, cross, vsub]; ring
  have hcapS_eq : ((∑ j : Fin 4, scaledSectorArea D (ownerStep D j.val a)) -
      (∑ j : Fin 4, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)))) / upperRadius ^ 2 =
      (cross (scaledCenter D (D.boundary.owner a)) (scaledCenter D s) +
       cross (scaledCenter D s) (scaledCenter D (D.boundary.owner (ownerStep D 4 a)))) / (2 * upperRadius ^ 2) := by
    rw [← Finset.sum_sub_distrib, htelS, hor_eq]; ring
  -- Combine via `ocBudget_contradiction` on `gid = 0`, entry `(11, 34, 0, [(0, 3), (2, 4)])`:
  set dQ := chainPolarSpan D 3 qStart
  set dS := chainPolarSpan D 4 a
  set vQ := ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) -
    scaledFaceArea D qF1 - scaledFaceArea D qF2) / upperRadius ^ 2
  set vS := ((∑ j : Fin 4, scaledSectorArea D (ownerStep D j.val a)) -
    (∑ j : Fin 4, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)))) / upperRadius ^ 2
  have hSumA : (∑ j ∈ remE, scaledPolarGap D j) + (dQ + dS) = 2 * Real.pi := by
    have h2pi := (lemma_B4_ccw_order D hT.1).2.2.2
    have hpart : (Finset.univ : Finset (Fin D.B)) = remE ∪ (arcQ ∪ arcS) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ (arcQ ∪ arcS))).symm
    rw [hpart, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjQS,
      Finset.sum_image (fun _ _ _ _ h => hinjQ h), Finset.sum_image (fun _ _ _ _ h => hinj_arc h)] at h2pi
    exact h2pi
  have hSumArea : (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) + (vQ + vS) ≤ (34 : ℝ) * A0 := by
    have htel := lemma_B5_area_telescoping D
    have hpartE : (Finset.univ : Finset (Fin D.B)) = remE ∪ (arcQ ∪ arcS) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ (arcQ ∪ arcS))).symm
    have hpartF : (Finset.univ : Finset D.Face) = Fout ∪ (SQ ∪ SS) :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ (SQ ∪ SS))).symm
    have hFout_eq : ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 =
        (∑ j ∈ remE, scaledSectorArea D j / upperRadius ^ 2) + (vQ + vS) := by
      have h1 : (∑ f : D.Face, scaledFaceArea D f) =
          (∑ f ∈ Fout, scaledFaceArea D f) + (scaledFaceArea D qF1 + scaledFaceArea D qF2) +
          (∑ j : Fin 4, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a))) := by
        conv_lhs => rw [hpartF, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjF]
        rw [Finset.sum_pair hqNe, Finset.sum_image (fun _ _ _ _ h => hSS_inj h)]; ring
      have h2 : (∑ j : Fin D.B, scaledSectorArea D j) =
          (∑ j ∈ remE, scaledSectorArea D j) +
          (∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) +
          (∑ j : Fin 4, scaledSectorArea D (ownerStep D j.val a)) := by
        conv_lhs => rw [hpartE, Finset.sum_union disjoint_sdiff_self_left, Finset.sum_union hdisjQS]
        rw [Finset.sum_image (fun _ _ _ _ h => hinjQ h), Finset.sum_image (fun _ _ _ _ h => hinj_arc h)]; ring
      rw [← Finset.sum_div, ← Finset.sum_div]
      dsimp only [vQ, vS]
      have hnum : (∑ f ∈ Fout, scaledFaceArea D f) =
          (∑ j ∈ remE, scaledSectorArea D j) +
          ((∑ j : Fin 3, scaledSectorArea D (ownerStep D j.val qStart)) - scaledFaceArea D qF1 - scaledFaceArea D qF2) +
          ((∑ j : Fin 4, scaledSectorArea D (ownerStep D j.val a)) -
           (∑ j : Fin 4, scaledFaceArea D (boundaryEdgeFace D (ownerStep D j.val a)))) := by
        linarith only [h1, h2, htel]
      rw [hnum]; ring
    have hle : ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2 ≤ (Fout.card : ℝ) * A0 := by
      calc ∑ f ∈ Fout, scaledFaceArea D f / upperRadius ^ 2
          ≤ ∑ _f ∈ Fout, A0 := Finset.sum_le_sum fun f _ => (scaledFaceArea_div_U_sq_lt_A0 D hT.1 f).le
        _ = (Fout.card : ℝ) * A0 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hFout_eq, hFout_card] at hle; exact hle
  refine ocBudget_contradiction D hT (gid := 0) (nOrd := 11) (fRem := 34) (Δ := 0) (bonusMilli := 0)
    (caps := [(0, 3), (2, 4)]) (by decide)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp)
    remE (by omega) ![dQ, dS] ![vQ, vS]
    (fun i => by fin_cases i
                 · exact (Finset.sum_pos (fun (t : Fin 3) _ =>
                     (lemma_B4_ccw_order D hT.1).2.2.1 (ownerStep D t.val qStart))
                     ⟨⟨0, by decide⟩, Finset.mem_univ _⟩).le
                 · exact hpsi2.1)
    (fun i => by fin_cases i
                 · exact ⟨fun _ => hqSpan, fun h => by simp at h, fun h => by simp at h⟩
                 · exact ⟨fun h => by simp at h, fun _ => ⟨hpsi2.2.1, hpsi2.2.2.1⟩, fun h => by simp at h⟩)
    (by simpa [Fin.sum_univ_two] using hSumA)
    (by
      have hL : (∑ i : Fin ([(0, 3), (2, 4)] : List (Nat × Nat)).length,
          ocCapFn ([(0, 3), (2, 4)] : List (Nat × Nat))[i].1
            ([(0, 3), (2, 4)] : List (Nat × Nat))[i].2 (![dQ, dS] i)) =
          M0 ^ 2 * Real.sin dQ / 2 + twoEdgePsi 4 dS := by
        change (∑ i : Fin 2, ocCapFn ([(0, 3), (2, 4)] : List (Nat × Nat))[i.val].1
            ([(0, 3), (2, 4)] : List (Nat × Nat))[i.val].2 (![dQ, dS] i)) = _
        rw [Fin.sum_univ_two]; simp [ocCapFn, earCapFn]
      have hR : (∑ i : Fin ([(0, 3), (2, 4)] : List (Nat × Nat)).length, ![vQ, vS] i) = vQ + vS := by
        change (∑ i : Fin 2, ![vQ, vS] i) = _
        rw [Fin.sum_univ_two]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hL, hR]
      have h1 : M0 ^ 2 * Real.sin dQ / 2 ≤ vQ := by linarith [hqBound]
      have h2 : twoEdgePsi 4 dS ≤ vS := by rw [hcapS_eq]; exact hpsi2.2.2.2.1
      norm_num; linarith only [h1, h2])
    (by
      simp only [ocGroupParams, ↓reduceIte, zero_mul, sub_zero, add_zero, Nat.cast_zero]
      rw [show ∑ i : Fin ([(0, 3), (2, 4)] : List (Nat × Nat)).length, ![vQ, vS] i = vQ + vS by
        change ∑ i : Fin 2, ![vQ, vS] i = vQ + vS
        rw [Fin.sum_univ_two]; simp [Matrix.cons_val_zero, Matrix.cons_val_one]]
      exact hSumArea)

end
end DiskCovering.N30.Lower.Residual.Frontend.GeometricBounds
