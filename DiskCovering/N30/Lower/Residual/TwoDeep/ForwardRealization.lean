module

public import DiskCovering.N30.Lower.Residual.FlowDuality.Realization
public import DiskCovering.N30.Lower.Combinatorics.CoveragePartition
import Mathlib.Tactic

@[expose] public section

/-!
Forward two-deep (`d = 2`) geometric decomposition, canonical bucket
enumeration completeness, continuous Delaunay / Eq. (7)-(8) midpoint cuts, and
direct physical realization construction on any prepared strict 30-disk
competitor `D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`,
`RegimeD2 D`):

1. **Adjacent vs Non-Adjacent Two-Deep Decomposition**:
   - Unconditional dichotomy `twoDeepDecomposition_of_cover`: for the two
     distinct deep sites `{u, v} = DeepSites D`, either
     `{u, v} ∈ voronoiEdges D.center` (constructing `TwoDeepBridge.ofAdjacent`)
     or `{u, v} ∉ voronoiEdges D.center` (constructing `NonAdjacentTwoDeep D`).
   - On `NonAdjacentTwoDeep D`: proves `dddFaces D = ∅`, `ddsFaces D = ∅`,
     `deepDegree = 0`, face-disjoint stars `Disjoint (incidentFaces u) (incidentFaces v)`,
     exact deep-core boundary decomposition
     `|deepCoreBoundary D| + 2 * |sharedShellEdges| = deg(u) + deg(v) ≥ 5 + 2 * |sharedShellEdges|`,
     link-edge trichotomy (`SS`-separator chord, `SSS` face, or `SSO` face),
     zero-bridge telescoping reduction, disjoint-star deficit exclusion, and
     direct flow-duality zero-bridge exclusion.

2. **Unconditional Two-Sector Core-Shell Extraction (`TwoDeepSectorData`)**:
   - Directly from `bridge: TwoDeepBridge D` via `VoronoiFullStar.exists_cycle`
     and `GraphTopology.three_cycle_is_face`, extracts injective CCW shell chains
     `core0: Fin (a0 + 1) → Fin D.m` (`pX -> pY` around `d0`) and
     `core1: Fin (a1 + 1) → Fin D.m` (`pY -> pX` around `d1`), bijections onto
     `sector0Faces` and `sector1Faces`, exact pairwise-disjoint shell partition
     `ShellSites D = {pX, pY} ∪ internalCore0 ∪ internalCore1 ∪ pureShellSites D`,
     exact pocket count conservation `a0 + a1 + |pureShellSites D| = K`, and
     opposite-face non-deepness (`SSO` vs `SSS`) at every sector step.

3. **Canonical Bucket Enumeration (`enumerateD2Buckets`) Completeness**:
   - Exact computable `z_mode = 1` canonical bucket enumerator
     (`eFeasibleOnSector`, `bucketFeasibleE`, `enumerateD2Buckets`), dihedral
     mirror invariance (`mirrorAxis`, `mirrorPorts`, `mirrorSwap`,
     `canonicalize`), full soundness and completeness proofs
     (`enumerateD2Buckets_sound`, `enumerateD2Buckets_complete`), and direct
     physical bucket extraction (`PhysicalD2SectorLayout`) proving membership
     of the canonicalized physical bucket in `enumerateD2Buckets`.

4. **Delaunay Opposite-Angle Inequality & Apollonius Midpoint Eq. (7)-(8) Cuts**:
   - Direct Euclidean proof of `delaunay_opposite_angle_sum_le_pi` on any two
     adjacent Delaunay faces of `D` from `D.witness_nearest`.
   - Exact `k`-step CCW boundary arc cosine/half-sine identity
     (`boundary_arc_sinHalfSq_eq`), Apollonius bridge-midpoint identity
     (`apollonius_midpoint_sqDist`), and nonnegative 4-segment Cauchy-midpoint
     cut (`d2_bridge_midpoint_eq78_nonneg`) directly on `D`.

5. **Forward `D2Realization D cert bktDP` Construction & Exclusion**:
   - Automatic forward DP path and endpoint-fan synthesis from `checkD2Bundle = true`
     and `D2PhysicalBinding` (plus atomic face/boundary partition assembly),
     constructing `FlowAndDPRealization.D2Realization D cert bktDP` directly
     from raw `D` (`d2Realization_of_cover`) and exporting unconditional
     multi-bundle exclusion (`d2_cover_excluded_of_bundles`,
     `d2_cover_excluded_of_enum_bundles`, `d2_cover_excluded_of_complement_bundles`).
-/

namespace DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget upperRadius_pos Q0_gt_four rho_pos)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff three_cycle_is_face
   interior_degree_ge_four adjacent_of_face interior_edge_second_face_of_mem
   deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledCenter scaledNormRadius
   scaledFootprintHalfAngle scaledPolarGap scaled_owner_length_pos
   lemma_B1_radial_band lemma_B3_scaled
   lemma_B4_ccw_order angle_smul_of_pos cross_smul)
open DiskCovering.N30.Lower.Exact.FixedInterval (S)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (sinHalfSq sinHalfSq_eq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle (alphaMax chordSq_eq_cos)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (starDeficit disjoint_stars_excluded_of_deficit_cap)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks (deepStarRowsU30)
open DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
  (BoundarySites ShellSites DeepSites actualDelaunayFaces incidentFaces
   siteDegree deepDegree shellNeighborDegree
   BoundarySites_card ShellSites_card DeepSites_card
   ShellSites_subset_interior DeepSites_subset_interior
   disjoint_boundary_shell disjoint_boundary_deep disjoint_shell_deep
   shell_union_deep_eq_interior site_trichotomy site_partition_card
   incidentFaces_card_eq_degree_of_interior deep_site_degree_split
   fanDegree maxFanDegree oooBoundaryEdges fanDegree_le_maxFanDegree
   fanDegree_sum_add_ooo_eq_B singleEarCount quadCapCount attachedLeafCount
   pureShellSites deepShellSites singlePocketSites doublePocketEdges
   singlePocketCount doublePocketCount
   deepFaces nonDeepFaces deepCoreBoundary deepCoreBoundary_edges_are_SS
   ob3_deepCoreBoundary_card_ge_five actualDirectedBoundary_eq_boundaryEdges
   positiveEdges_eq_directedEdges totalAreaDeficit deepStarBudgetRow_sound
   RegimeD2)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (ownerStep ownerPrev ownerNext_ownerPrev
   scaledFootprintHalfAngle_mem alphaMax_Q0_nonneg
   GlobalDualWeights dualFaceWeight dualBoundaryWeight faceVertexAngle
   sqDist_div_U_sq_eq_chordSq global_telescoping_nonneg)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4SliceCert checkK4Slice IntCoreTuple)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2Eq8Row D2GamEntry D2BlockKind D2NodeFlux D2CutOption
   D2SectorTrans D2EndpointFan D2JoinSpec D2BucketDP D2BundleCert
   blockEarDelta evalD2TransWeight evalD2FanWeight runD2SectorDPAux runD2SectorDP
   checkD2SectorConservation checkD2BucketDP checkD2Bundle
   checkD2BucketComplement checkD2BundlePartition checkD2Eq8Row
   checkD2Eq8Row_sound eq78_cauchy_midpoint_bound
   d2_sector_path_flux_telescoping D2OracleValid IsSubseq
   evalD2TransReal evalD2FanReal ValidSectorStep
   evalD2TransReal_le_weight evalD2TransCutReal_le_w1 evalD2FanReal_le_weights
   D2BucketRealization two_deep_sector_dp_excluded d2_mirror_invariance
   d2_bucket_partition_excluded sampleD2Bucket sampleD2BucketDP sampleD2Bundle)
open DiskCovering.N30.Lower.Residual.FlowDuality.Realization
  (dddFaces ddsFaces dssFaces face_layers_disjoint deepFaces_eq_layers
   actualDelaunayFaces_eq_layers sum_faces_by_layer
   dddFaces_empty_of_deepCount_le_two global_telescoping_nonneg_layer_split
   D2PhysicalOracleCert K4PhysicalRealization k4_physical_slice_excluded
   TwoDeepBridge length_vsub_four_step
   d2_physical_eq78_cauchy_bound d2_physical_boundary_cycle_eq8_bound
   MatchesD2Bucket D2Realization D2Realization.ofOracleCert
   D2Realization.toBucketRealization checkD2FamilyComplement
   d2_physical_bucket_excluded d2_physical_bundle_excluded
   d2_physical_family_excluded d2_physical_family_complement_excluded)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.Geometry.Basic
  (cross dot length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle
  (angle angle_mem_Icc angle_symm gram cross_eq_of_nonneg angle_pos_lt_pi_of_cross_pos)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid positiveTriangle_positive
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (step faceAngle_eq_of_vertices)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral (allEdges boundaryEdges)
open scoped BigOperators Classical

/-! ## Section 1: Adjacent vs Non-Adjacent Two-Deep Decomposition Directly on `D` -/

noncomputable section

/-- Whenever `deepCount D = 2`, `DeepSites D` consists of two distinct sites `{u, v}`. -/
theorem deepSites_eq_pair {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd2 : deepCount D = 2) :
    ∃ u v : Fin D.m, u ≠ v ∧ DeepSites D = {u, v} := by
  have hcard : (DeepSites D).card = 2 := by rw [DeepSites_card]; exact hd2
  exact Finset.card_eq_two.mp hcard

/-- Exact equivalence between Voronoi edge membership and `VoronoiAdjacent`. -/
theorem pair_mem_voronoiEdges_iff_adj {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (u v : Fin D.m) :
    ({u, v} : Finset (Fin D.m)) ∈ voronoiEdges D.center ↔ VoronoiAdjacent D.center u v :=
  pair_mem_voronoiEdges_iff D.center u v

/-- Exact physical structure of a `d = 2` Voronoi cover whose two deep sites
`{d0, d1}` are NOT Voronoi-adjacent (`{d0, d1} ∉ voronoiEdges D.center`).
Every deep face is a `DSS` face in one of the two face-disjoint single-deep
stars `incidentFaces D d0` and `incidentFaces D d1`, with zero `DDD` and zero
`DDS` faces. -/
structure NonAdjacentTwoDeep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  d0 : Fin D.m
  d1 : Fin D.m
  d0_ne_d1 : d0 ≠ d1
  deep_eq : DeepSites D = {d0, d1}
  not_edge : ({d0, d1} : Finset (Fin D.m)) ∉ voronoiEdges D.center
  not_adj : ¬ VoronoiAdjacent D.center d0 d1
  ddd_empty : dddFaces D = ∅
  dds_empty : ddsFaces D = ∅
  deepDeg0 : deepDegree D d0 = 0
  deepDeg1 : deepDegree D d1 = 0
  shellNbr0 : neighbors D.center d0 ⊆ ShellSites D
  shellNbr1 : neighbors D.center d1 ⊆ ShellSites D
  stars_disjoint : Disjoint (incidentFaces D d0) (incidentFaces D d1)
  no_common_face : ∀ f : D.Face, ¬ (d0 ∈ f.val ∧ d1 ∈ f.val)
  deepFaces_eq : deepFaces D = incidentFaces D d0 ∪ incidentFaces D d1
  dssFaces_eq : dssFaces D = incidentFaces D d0 ∪ incidentFaces D d1
  dssFaces_card : (dssFaces D).card = siteDegree D d0 + siteDegree D d1
  deg0_ge_four : 4 ≤ siteDegree D d0
  deg1_ge_four : 4 ≤ siteDegree D d1

/-- **Unconditional Non-Adjacent Two-Deep Construction on `D`**:
whenever `deepCount D = 2` and `{d0, d1} ∉ voronoiEdges D.center`, all
zero-bridge, disjoint-star, and pure-`DSS` invariants hold unconditionally. -/
def NonAdjacentTwoDeep.ofNonAdjacent {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd2 : deepCount D = 2) {d0 d1 : Fin D.m}
    (hd0 : d0 ∈ DeepSites D) (hd1 : d1 ∈ DeepSites D) (hne : d0 ≠ d1)
    (hNotEdge : ({d0, d1} : Finset (Fin D.m)) ∉ voronoiEdges D.center) :
    NonAdjacentTwoDeep D := by
  have hnotAdj : ¬ VoronoiAdjacent D.center d0 d1 := fun hadj =>
    hNotEdge ((pair_mem_voronoiEdges_iff D.center d0 d1).mpr hadj)
  have hdeep_eq : DeepSites D = {d0, d1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne, DeepSites_card, hd2]
  have hddd : dddFaces D = ∅ := dddFaces_empty_of_deepCount_le_two D (by omega)
  have hno_common : ∀ f : D.Face, ¬ (d0 ∈ f.val ∧ d1 ∈ f.val) := by
    intro f ⟨h0, h1⟩
    exact hnotAdj (adjacent_of_face D f hne h0 h1)
  have hdds : ddsFaces D = ∅ := by
    ext f
    simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    intro hc2
    have hsub_eq : f.val ∩ DeepSites D = DeepSites D :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hc2, DeepSites_card, hd2])
    have hsub : DeepSites D ⊆ f.val := by rw [← hsub_eq]; exact Finset.inter_subset_left
    exact hno_common f ⟨hsub hd0, hsub hd1⟩
  have hdeg0_deep : deepDegree D d0 = 0 := by
    unfold deepDegree
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hn, hd⟩ := Finset.mem_inter.mp hw
    rw [hdeep_eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact (mem_neighbors.mp hn).1 rfl
    · exact hnotAdj (mem_neighbors.mp hn)
  have hdeg1_deep : deepDegree D d1 = 0 := by
    unfold deepDegree
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hn, hd⟩ := Finset.mem_inter.mp hw
    rw [hdeep_eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact hnotAdj (mem_neighbors.mp hn).symm
    · exact (mem_neighbors.mp hn).1 rfl
  have hsh0 : neighbors D.center d0 ⊆ ShellSites D := by
    intro w hw
    have hsub := (deep_site_degree_split D hd0).1 hw
    refine (Finset.mem_union.mp hsub).resolve_right fun hwd => ?_
    have hmem : w ∈ neighbors D.center d0 ∩ DeepSites D := Finset.mem_inter.mpr ⟨hw, hwd⟩
    have hpos : 0 < deepDegree D d0 := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hsh1 : neighbors D.center d1 ⊆ ShellSites D := by
    intro w hw
    have hsub := (deep_site_degree_split D hd1).1 hw
    refine (Finset.mem_union.mp hsub).resolve_right fun hwd => ?_
    have hmem : w ∈ neighbors D.center d1 ∩ DeepSites D := Finset.mem_inter.mpr ⟨hw, hwd⟩
    have hpos : 0 < deepDegree D d1 := Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hdisj : Disjoint (incidentFaces D d0) (incidentFaces D d1) := by
    rw [Finset.disjoint_left]
    intro f h0 h1
    exact hno_common f ⟨(Finset.mem_filter.mp h0).2, (Finset.mem_filter.mp h1).2⟩
  have hdeepF : deepFaces D = incidentFaces D d0 ∪ incidentFaces D d1 := by
    ext f
    simp only [deepFaces, incidentFaces, actualDelaunayFaces, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff,
      hdeep_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hxf, rfl | rfl⟩
      · exact Or.inl hxf
      · exact Or.inr hxf
    · rintro (h0 | h1)
      · exact ⟨d0, h0, Or.inl rfl⟩
      · exact ⟨d1, h1, Or.inr rfl⟩
  have hdssF : dssFaces D = incidentFaces D d0 ∪ incidentFaces D d1 := by
    have hlay := deepFaces_eq_layers D
    rw [hddd, hdds, Finset.empty_union, Finset.empty_union] at hlay
    exact hlay.symm.trans hdeepF
  have hd0_int : d0 ∈ D.interiorSites := DeepSites_subset_interior D hd0
  have hd1_int : d1 ∈ D.interiorSites := DeepSites_subset_interior D hd1
  have hdss_card : (dssFaces D).card = siteDegree D d0 + siteDegree D d1 := by
    rw [hdssF, Finset.card_union_of_disjoint hdisj,
      incidentFaces_card_eq_degree_of_interior D hd0_int,
      incidentFaces_card_eq_degree_of_interior D hd1_int]
  exact ⟨d0, d1, hne, hdeep_eq, hNotEdge, hnotAdj, hddd, hdds, hdeg0_deep, hdeg1_deep,
    hsh0, hsh1, hdisj, hno_common, hdeepF, hdssF, hdss_card,
    interior_degree_ge_four D hd0_int, interior_degree_ge_four D hd1_int⟩

/-- **Clean Two-Deep Dichotomy** on any `D` with `deepCount D = 2`:
either `{u, v} ∈ voronoiEdges D.center` (yielding `TwoDeepBridge D`) or
`{u, v} ∉ voronoiEdges D.center` (yielding `NonAdjacentTwoDeep D`). -/
inductive TwoDeepDecomposition {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  | adjacent (bridge : TwoDeepBridge D)
  | nonAdjacent (sep : NonAdjacentTwoDeep D)

/-- **Unconditional Adjacent vs Non-Adjacent Decomposition Theorem on `D`**:
every cover `D` with `deepCount D = 2` cleanly splits into either a
`TwoDeepBridge D` or a `NonAdjacentTwoDeep D`. -/
def twoDeepDecomposition_of_cover {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd2 : deepCount D = 2) : TwoDeepDecomposition D := by
  have hex := deepSites_eq_pair D hd2
  let u := hex.choose
  let v := hex.choose_spec.choose
  have hne : u ≠ v := hex.choose_spec.choose_spec.1
  have hdeep : DeepSites D = {u, v} := hex.choose_spec.choose_spec.2
  have hu : u ∈ DeepSites D := by rw [hdeep]; simp
  have hv : v ∈ DeepSites D := by rw [hdeep]; simp
  by_cases hedge : ({u, v} : Finset (Fin D.m)) ∈ voronoiEdges D.center
  · exact .adjacent (TwoDeepBridge.ofAdjacent D hd2 hu hv
      ((pair_mem_voronoiEdges_iff D.center u v).mp hedge))
  · exact .nonAdjacent (NonAdjacentTwoDeep.ofNonAdjacent D hd2 hu hv hne hedge)

/-! ### Exact Star-Link Boundary & Shell-Separator Reduction on `NonAdjacentTwoDeep D` -/

/-- Exact directed boundary of a single interior vertex's star `incidentFaces D z`:
every directed edge `(a, b)` on `actualDirectedBoundary (incidentFaces D z)` is
the outer link edge opposite `z` in a unique incident face, giving exact
cardinality `siteDegree D z`. -/
theorem interior_star_boundary_spec {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) :
    (∀ e ∈ actualDirectedBoundary (incidentFaces D z),
      e.1 ∈ neighbors D.center z ∧ e.2 ∈ neighbors D.center z ∧
      VoronoiAdjacent D.center e.1 e.2 ∧
      ∃ f ∈ incidentFaces D z, f.val = {z, e.1, e.2} ∧
        e ∈ directedEdges (positiveTriangle f)) ∧
    (actualDirectedBoundary (incidentFaces D z)).card = siteDegree D z := by
  have hz_nb : z ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D z).mp hz
  let k := siteDegree D z
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hz_nb rfl
  let linkSet : Finset (Fin D.m × Fin D.m) :=
    Finset.univ.image (fun i : Fin k => ((u i).val, (u (finRotate k i)).val))
  have hF_surj : ∀ f ∈ incidentFaces D z, ∃ i : Fin k, (F i).val = f := by
    intro f hf
    have hmem : z ∈ f.val := (Finset.mem_filter.mp hf).2
    exact ⟨F.symm ⟨f, hmem⟩, congrArg Subtype.val (F.apply_symm_apply ⟨f, hmem⟩)⟩
  have hstep_ed (i : Fin k) :
      directedEdges (positiveTriangle (F i).val) =
        {(z, (u i).val), ((u i).val, (u (finRotate k i)).val), ((u (finRotate k i)).val, z)} := by
    rw [(hcyc i).2, step_edges D.normalizedCover hz_nb (u i), (hcyc i).1]
  have hall_eq : allEdges (incidentFaces D z) (fun f => directedEdges (positiveTriangle f)) =
      Finset.univ.biUnion (fun i : Fin k =>
        ({(z, (u i).val), ((u i).val, (u (finRotate k i)).val),
          ((u (finRotate k i)).val, z)} : Finset (Fin D.m × Fin D.m))) := by
    ext e
    simp only [allEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, hef⟩
      obtain ⟨i, rfl⟩ := hF_surj f hf
      exact ⟨i, by rwa [← hstep_ed i]⟩
    · rintro ⟨i, hei⟩
      refine ⟨(F i).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩, ?_⟩
      rwa [hstep_ed i]
  have hrot_surj : Function.Surjective (finRotate k) := (finRotate k).surjective
  have hrot_prev (i : Fin k) : ∃ j : Fin k, finRotate k j = i := hrot_surj i
  have hnot_swap_link (i : Fin k) :
      ((u (finRotate k i)).val, (u i).val) ∉
        allEdges (incidentFaces D z) (fun f => directedEdges (positiveTriangle f)) := by
    rw [hall_eq]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    rintro ⟨j, ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩⟩
    · exact (u (finRotate k i)).property.1.symm h1
    · have hfaces : (F j).val.val = (F i).val.val := by
        rw [(hcyc j).2, (step D.normalizedCover hz_nb (u j)).complete_faces, (hcyc j).1,
            (hcyc i).2, (step D.normalizedCover hz_nb (u i)).complete_faces, (hcyc i).1, h1, h2]
        ext x; simp; tauto
      have hij : j = i := F.injective (Subtype.ext (Subtype.ext hfaces))
      subst hij
      have hne_uv : (u j).val ≠ (u (finRotate k j)).val := by
        have hv := positiveTriangle_valid D.normalizedCover (F j).val
        have hed := hstep_ed j
        have hmem_e : ((u j).val, (u (finRotate k j)).val) ∈
            directedEdges (positiveTriangle (F j).val) := by rw [hed]; simp
        exact (directed_edge_owners D.normalizedCover (F j).val hmem_e).choose_spec.2.2.2.1
      exact hne_uv h1.symm
    · exact (u i).property.1.symm h2
  have hbnd_eq : actualDirectedBoundary (incidentFaces D z) = linkSet := by
    rw [actualDirectedBoundary_eq_boundaryEdges D]
    ext e
    simp only [boundaryEdges, Finset.mem_filter, linkSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heIn, heNotRev⟩
      rw [hall_eq] at heIn
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at heIn
      obtain ⟨i, rfl | rfl | rfl⟩ := heIn
      · exfalso
        obtain ⟨j, hj⟩ := hrot_prev i
        apply heNotRev
        rw [hall_eq]
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
        simp [Prod.swap, hj]
      · exact ⟨i, rfl⟩
      · exfalso
        apply heNotRev
        rw [hall_eq]
        refine Finset.mem_biUnion.mpr ⟨finRotate k i, Finset.mem_univ _, ?_⟩
        simp [Prod.swap]
    · rintro ⟨i, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hall_eq]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩
      · exact hnot_swap_link i
  have hlink_inj : Function.Injective (fun i : Fin k => ((u i).val, (u (finRotate k i)).val)) := by
    intro i j hij
    have hu_eq : u i = u j := Subtype.ext (congrArg Prod.fst hij)
    have hF_eq : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hu_eq]
    exact F.injective hF_eq
  refine ⟨?_, ?_⟩
  · intro e he
    rw [hbnd_eq] at he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hf_mem : (F i).val ∈ incidentFaces D z :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F i).property⟩
    have hf_val : (F i).val.val = {z, (u i).val, (u (finRotate k i)).val} := by
      rw [(hcyc i).2, (step D.normalizedCover hz_nb (u i)).complete_faces, (hcyc i).1]
    have hed : ((u i).val, (u (finRotate k i)).val) ∈ directedEdges (positiveTriangle (F i).val) := by
      rw [hstep_ed i]; simp
    have hne_uv : (u i).val ≠ (u (finRotate k i)).val :=
      (directed_edge_owners D.normalizedCover (F i).val hed).choose_spec.2.2.2.1
    refine ⟨mem_neighbors.mpr (u i).property, mem_neighbors.mpr (u (finRotate k i)).property,
      adjacent_of_face D (F i).val hne_uv (by rw [hf_val]; simp) (by rw [hf_val]; simp),
      (F i).val, hf_mem, hf_val, hed⟩
  · rw [hbnd_eq, Finset.card_image_of_injective _ hlink_inj, Finset.card_univ, Fintype.card_fin]

namespace NonAdjacentTwoDeep

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

theorem d0_mem_deep (N : NonAdjacentTwoDeep D) : N.d0 ∈ DeepSites D := by
  rw [N.deep_eq]; simp

theorem d1_mem_deep (N : NonAdjacentTwoDeep D) : N.d1 ∈ DeepSites D := by
  rw [N.deep_eq]; simp

theorem deepCount_eq_two (N : NonAdjacentTwoDeep D) : deepCount D = 2 := by
  rw [← DeepSites_card D, N.deep_eq, Finset.card_pair N.d0_ne_d1]

/-- Directed shell-separator edges `(s1, s2)` shared between the star of `d0`
(oriented `(s1, s2)`) and the star of `d1` (oriented `(s2, s1)`). -/
def sharedShellEdges (N : NonAdjacentTwoDeep D) : Finset (Fin D.m × Fin D.m) :=
  (actualDirectedBoundary (incidentFaces D N.d0)).filter fun e =>
    e.swap ∈ actualDirectedBoundary (incidentFaces D N.d1)

/-- Every shared shell-separator edge between `St(d0)` and `St(d1)` is a real
Voronoi `SS`-chord separating the two deep sites. -/
theorem sharedShellEdges_are_SS (N : NonAdjacentTwoDeep D)
    {e : Fin D.m × Fin D.m} (he : e ∈ N.sharedShellEdges) :
    e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D ∧ VoronoiAdjacent D.center e.1 e.2 ∧
    (∃ f0 ∈ incidentFaces D N.d0, f0.val = {N.d0, e.1, e.2}) ∧
    (∃ f1 ∈ incidentFaces D N.d1, f1.val = {N.d1, e.2, e.1}) := by
  obtain ⟨he0, he1⟩ := Finset.mem_filter.mp he
  have hs0 := (interior_star_boundary_spec D (DeepSites_subset_interior D N.d0_mem_deep)).1 e he0
  have hs1 := (interior_star_boundary_spec D (DeepSites_subset_interior D N.d1_mem_deep)).1 e.swap he1
  obtain ⟨f0, hf0, hf0v, _⟩ := hs0.2.2.2
  obtain ⟨f1, hf1, hf1v, _⟩ := hs1.2.2.2
  exact ⟨N.shellNbr0 hs0.1, N.shellNbr0 hs0.2.1, hs0.2.2.1, ⟨f0, hf0, hf0v⟩, ⟨f1, hf1, hf1v⟩⟩

/-- Exact link-edge trichotomy for any non-adjacent two-deep cover: across every
directed link edge `(s1, s2)` of `St(d0)`, the unique opposite Delaunay face `g`
has its third vertex `w` in exactly one of:
1. `w = d1` (`(s1, s2) ∈ N.sharedShellEdges`, direct `SS`-chord separator),
2. `w ∈ ShellSites D` (`g` is an `SSS` face in `nonDeepFaces D`),
3. `w ∈ BoundarySites D` (`g` is an `SSO` face in `nonDeepFaces D`). -/
theorem link_edge_trichotomy (N : NonAdjacentTwoDeep D)
    {e : Fin D.m × Fin D.m} (he : e ∈ actualDirectedBoundary (incidentFaces D N.d0)) :
    e ∈ N.sharedShellEdges ∨
    (∃ g ∈ nonDeepFaces D, ∃ w ∈ ShellSites D, g.val = {e.1, e.2, w}) ∨
    (∃ g ∈ nonDeepFaces D, ∃ w ∈ BoundarySites D, g.val = {e.1, e.2, w}) := by
  have hs0 := (interior_star_boundary_spec D (DeepSites_subset_interior D N.d0_mem_deep)).1 e he
  have hs1_sh : e.1 ∈ ShellSites D := N.shellNbr0 hs0.1
  have hs2_sh : e.2 ∈ ShellSites D := N.shellNbr0 hs0.2.1
  obtain ⟨f0, _, hf0v, hf0e⟩ := hs0.2.2.2
  have hne : e.1 ≠ e.2 := hs0.2.2.1.1
  have he1_f0 : e.1 ∈ f0.val := by rw [hf0v]; simp
  have he2_f0 : e.2 ∈ f0.val := by rw [hf0v]; simp
  obtain ⟨g, hgf0, hge1, hge2⟩ :=
    interior_edge_second_face_of_mem D (ShellSites_subset_interior D hs1_sh) f0 he1_f0 he2_f0 hne
  have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
    (positiveTriangle_valid D.normalizedCover g) e.1 e.2).mpr
    ⟨hne, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  have hrev : e.swap ∈ directedEdges (positiveTriangle g) := by
    rcases hor with hfor | hrev
    · exact (hgf0 (directed_edge_unique D.normalizedCover g f0 e hfor hf0e)).elim
    · exact hrev
  have hown := directed_edge_owners D.normalizedCover g hrev
  let w := hown.choose
  have hws := hown.choose_spec
  have hgval : g.val = {e.1, e.2, w} :=
    face_vertices_of_three D.normalizedCover g hne hws.2.2.2.2.1 hws.2.2.2.2.2.1
      hge1 hge2 hws.1
  have hw_ne_d0 : w ≠ N.d0 := by
    intro hwd0
    apply hgf0
    apply Subtype.ext
    rw [hgval, hf0v, hwd0, Finset.pair_comm e.2 N.d0, Finset.insert_comm e.1 N.d0]
  rcases site_trichotomy D w with hwb | hws_sh | hwd
  · right; right
    refine ⟨g, ?_, w, hwb, hgval⟩
    unfold nonDeepFaces actualDelaunayFaces
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ g, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxg hxd
    rw [hgval, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxg
    rcases hxg with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs1_sh hxd
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs2_sh hxd
    · exact Finset.disjoint_left.mp (disjoint_boundary_deep D) hwb hxd
  · right; left
    refine ⟨g, ?_, w, hws_sh, hgval⟩
    unfold nonDeepFaces actualDelaunayFaces
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ g, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxg hxd
    rw [hgval, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxg
    rcases hxg with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs1_sh hxd
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hs2_sh hxd
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) hws_sh hxd
  · left
    rw [N.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hwd
    have hw_eq : w = N.d1 := hwd.resolve_left hw_ne_d0
    have hg_inc1 : g ∈ incidentFaces D N.d1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, hw_eq ▸ hws.1⟩
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    rw [actualDirectedBoundary_eq_boundaryEdges D, boundaryEdges, Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨g, hg_inc1, hrev⟩, ?_⟩
    intro hswap_in
    obtain ⟨g', hg'1, hg'e⟩ := Finset.mem_biUnion.mp hswap_in
    have hge_eq : g' = f0 := directed_edge_unique D.normalizedCover g' f0 e hg'e hf0e
    subst hge_eq
    exact N.no_common_face g' ⟨by rw [hf0v]; simp, (Finset.mem_filter.mp hg'1).2⟩

/-- Exact deep-core boundary cardinality conservation on `NonAdjacentTwoDeep D`:
`(deepCoreBoundary D).card + 2 * N.sharedShellEdges.card = siteDegree D N.d0 + siteDegree D N.d1`. -/
theorem deepCoreBoundary_card_eq (N : NonAdjacentTwoDeep D) :
    (deepCoreBoundary D).card + 2 * N.sharedShellEdges.card =
      siteDegree D N.d0 + siteDegree D N.d1 := by
  let S0 := incidentFaces D N.d0
  let S1 := incidentFaces D N.d1
  let B0 := actualDirectedBoundary S0
  let B1 := actualDirectedBoundary S1
  let A0 := allEdges S0 (fun f => directedEdges (positiveTriangle f))
  let A1 := allEdges S1 (fun f => directedEdges (positiveTriangle f))
  have hA_disj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro e he0 he1
    obtain ⟨f0, hf0, hf0e⟩ := Finset.mem_biUnion.mp he0
    obtain ⟨f1, hf1, hf1e⟩ := Finset.mem_biUnion.mp he1
    have heq := directed_edge_unique D.normalizedCover f0 f1 e hf0e hf1e
    exact Finset.disjoint_left.mp N.stars_disjoint hf0 (heq ▸ hf1)
  have hA_union : allEdges (deepFaces D) (fun f => directedEdges (positiveTriangle f)) = A0 ∪ A1 := by
    rw [N.deepFaces_eq]
    exact Finset.union_biUnion
  have hB0_iff : ∀ e, e ∈ B0 ↔ e ∈ A0 ∧ e.swap ∉ A0 := by
    intro e
    dsimp only [B0]
    rw [actualDirectedBoundary_eq_boundaryEdges D, boundaryEdges, Finset.mem_filter]
  have hB1_iff : ∀ e, e ∈ B1 ↔ e ∈ A1 ∧ e.swap ∉ A1 := by
    intro e
    dsimp only [B1]
    rw [actualDirectedBoundary_eq_boundaryEdges D, boundaryEdges, Finset.mem_filter]
  have hA0_no_rev_in_A1 {e : Fin D.m × Fin D.m} (he0 : e ∈ A0) (he1 : e.swap ∈ A1) :
      e ∈ B0 ∧ e.swap ∈ B1 := by
    have hnot0 : e.swap ∉ A0 := fun h => Finset.disjoint_left.mp hA_disj h he1
    have hnot1 : e ∉ A1 := fun h => Finset.disjoint_left.mp hA_disj he0 h
    exact ⟨(hB0_iff e).mpr ⟨he0, hnot0⟩, (hB1_iff e.swap).mpr ⟨he1, by simpa using hnot1⟩⟩
  let C0 := B0 \ N.sharedShellEdges
  let C1 := B1 \ N.sharedShellEdges.image Prod.swap
  have hpart_eq : deepCoreBoundary D = C0 ∪ C1 := by
    ext e
    rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D, boundaryEdges, Finset.mem_filter,
      hA_union, Finset.mem_union, Finset.mem_union, Finset.mem_union, not_or]
    simp only [C0, C1, Finset.mem_sdiff, sharedShellEdges, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨he0 | he1, hn0, hn1⟩
      · left
        refine ⟨(hB0_iff e).mpr ⟨he0, hn0⟩, fun ⟨_, h1⟩ => hn1 ((hB1_iff e.swap).mp h1).1⟩
      · right
        refine ⟨(hB1_iff e).mpr ⟨he1, hn1⟩, ?_⟩
        rintro ⟨x, ⟨hx0, _⟩, rfl⟩
        exact hn0 (by simpa using ((hB0_iff x).mp hx0).1)
    · rintro (⟨he0, hnotSh⟩ | ⟨he1, hnotSh⟩)
      · obtain ⟨ha0, hna0⟩ := (hB0_iff e).mp he0
        refine ⟨Or.inl ha0, hna0, fun hsw1 => hnotSh ⟨he0, (hA0_no_rev_in_A1 ha0 hsw1).2⟩⟩
      · obtain ⟨ha1, hna1⟩ := (hB1_iff e).mp he1
        refine ⟨Or.inr ha1, fun hsw0 =>
          hnotSh ⟨e.swap, ⟨(hA0_no_rev_in_A1 hsw0 (by simpa using ha1)).1, by simpa using he1⟩,
            Prod.swap_swap e⟩, hna1⟩
  have hdisjC : Disjoint C0 C1 := by
    rw [Finset.disjoint_left]
    intro e hc0 hc1
    exact Finset.disjoint_left.mp hA_disj
      ((hB0_iff e).mp (Finset.mem_sdiff.mp hc0).1).1
      ((hB1_iff e).mp (Finset.mem_sdiff.mp hc1).1).1
  have hsub0 : N.sharedShellEdges ⊆ B0 := Finset.filter_subset _ _
  have hsub1 : N.sharedShellEdges.image Prod.swap ⊆ B1 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hx).2
  have hcard_swap : (N.sharedShellEdges.image Prod.swap).card = N.sharedShellEdges.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hc0 : C0.card + N.sharedShellEdges.card = B0.card := by
    rw [Finset.card_sdiff_add_card_eq_card hsub0]
  have hc1 : C1.card + N.sharedShellEdges.card = B1.card := by
    rw [← hcard_swap, Finset.card_sdiff_add_card_eq_card hsub1]
  have hB0_card : B0.card = siteDegree D N.d0 :=
    (interior_star_boundary_spec D (DeepSites_subset_interior D N.d0_mem_deep)).2
  have hB1_card : B1.card = siteDegree D N.d1 :=
    (interior_star_boundary_spec D (DeepSites_subset_interior D N.d1_mem_deep)).2
  rw [hpart_eq, Finset.card_union_of_disjoint hdisjC]
  omega

/-- Unconditional core-winding lower bound on any non-adjacent two-deep residual
cover: `5 + 2 * |sharedShellEdges| ≤ deg(d0) + deg(d1)`. -/
theorem deg_sum_ge_five_add_twice_shared {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (N : NonAdjacentTwoDeep D) :
    5 + 2 * N.sharedShellEdges.card ≤ siteDegree D N.d0 + siteDegree D N.d1 := by
  have h5 := ob3_deepCoreBoundary_card_ge_five D hT
  have heq := N.deepCoreBoundary_card_eq
  omega

/-- **Zero-Bridge Global Telescoping Split on `NonAdjacentTwoDeep D`**:
both the `DDD` and `DDS` face layers vanish identically, leaving the exact
disjoint-star sum `St(d0) + St(d1)` plus non-deep faces and outer boundary. -/
theorem telescoping_zero_bridge (N : NonAdjacentTwoDeep D)
    (hU : D.rho < upperRadius) (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0) :
    0 ≤ (∑ f ∈ incidentFaces D N.d0, dualFaceWeight W f) +
        (∑ f ∈ incidentFaces D N.d1, dualFaceWeight W f) +
        (∑ f ∈ nonDeepFaces D, dualFaceWeight W f) +
        (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L -
        2 * Real.pi * (∑ s ∈ ShellSites D, W.p s) -
        2 * Real.pi * (W.p N.d0 + W.p N.d1) := by
  have h := global_telescoping_nonneg_layer_split D hU W hpsi
  rw [N.ddd_empty, N.dds_empty, N.dssFaces_eq, N.deep_eq,
    Finset.sum_empty,
    Finset.sum_union N.stars_disjoint,
    Finset.sum_pair N.d0_ne_d1] at h
  linarith

/-- **Disjoint-Star Deficit Cap on `NonAdjacentTwoDeep D`**:
since `d0` and `d1` share no Delaunay face, any certified star-deficit cap
`totalAreaDeficit D ≤ D_upper * D.rho²` with `D_upper < starDeficit k0 + starDeficit k1`
forbids `k0 ≤ deg(d0) ∧ k1 ≤ deg(d1)`. -/
theorem disjoint_star_deficit_excluded {D : RadialStrictVoronoiCover 30 radius}
    (N : NonAdjacentTwoDeep D) {D_upper : ℝ}
    (hcap : totalAreaDeficit D ≤ D_upper * D.rho ^ 2)
    {k0 k1 : ℕ} (hk0 : 6 ≤ k0) (hk1 : 6 ≤ k1)
    (hd0 : k0 ≤ siteDegree D N.d0) (hd1 : k1 ≤ siteDegree D N.d1)
    (hD : D_upper < starDeficit k0 + starDeficit k1) : False :=
  disjoint_stars_excluded_of_deficit_cap D (rho_pos D) hcap
    (DeepSites_subset_interior D N.d0_mem_deep)
    (DeepSites_subset_interior D N.d1_mem_deep)
    N.no_common_face hk0 hk1 hd0 hd1 hD

/-- Direct exclusion against any certified `Frontend.IntervalChecks.deepStarRowsU30` row. -/
theorem disjoint_star_row_excluded {D : RadialStrictVoronoiCover 30 radius}
    (N : NonAdjacentTwoDeep D) {B e : ℕ} {duN duD : Int} {exDeg : ℕ}
    (hRow : (B, e, duN, duD, exDeg) ∈ deepStarRowsU30)
    (hcap : totalAreaDeficit D ≤ ((duN : ℝ) / (duD : ℝ)) * D.rho ^ 2)
    (hd0 : exDeg ≤ siteDegree D N.d0) (hd1 : exDeg ≤ siteDegree D N.d1) : False :=
  (deepStarBudgetRow_sound D hRow hcap).2 N.d0 (DeepSites_subset_interior D N.d0_mem_deep)
    N.d1 (DeepSites_subset_interior D N.d1_mem_deep) N.no_common_face hd0 hd1

/-- **Zero-Bridge Flow-Duality Reduction (`K4` `c_SS = 0` / Two-Deep Separation)**:
any non-adjacent `d = 2` cover admitting a certified flow-duality slice
(`checkK4Slice cert = true`) whose core tuple is not excluded is refuted directly. -/
theorem k4_zero_bridge_excluded {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) (_N : NonAdjacentTwoDeep D)
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (R : K4PhysicalRealization D cert)
    (hNotExcl : ∀ ct, R.coreTuple = some ct → ct ∉ cert.exclCoreTuples) : False :=
  k4_physical_slice_excluded D hT hchk R hNotExcl

end NonAdjacentTwoDeep

/-! ## Section 2: Unconditional Two-Sector Core-Shell Extraction from `TwoDeepBridge D` -/

/-- Rotate `VoronoiFullStar.exists_cycle` around a deep site `v` so that index `0`
starts at a specified adjacent deep site `w` with positive face `fStart` and
closing face `fEnd`. -/
theorem extract_deep_sector_chain {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v w pStart pEnd : Fin D.m} {fStart fEnd : D.Face}
    (hv : v ∈ DeepSites D) (hadj : VoronoiAdjacent D.center v w)
    (hfStart_dir : (v, w) ∈ directedEdges (positiveTriangle fStart))
    (hfStart_val : fStart.val = {v, w, pStart})
    (hfEnd_val : fEnd.val = {v, w, pEnd})
    (_hf_ne : fStart ≠ fEnd)
    (hdds_two : ∀ f : D.Face, v ∈ f.val → w ∈ f.val → f = fStart ∨ f = fEnd) :
    let a := siteDegree D v - 2
    ∃ (core : Fin (a + 1) → Fin D.m) (dss : Fin a → D.Face),
      core 0 = pStart ∧
      core ⟨a, Nat.lt_succ_self a⟩ = pEnd ∧
      Function.Injective core ∧
      (∀ r : Fin (a + 1), core r ∈ neighbors D.center v ∧ core r ≠ w) ∧
      (∀ x ∈ neighbors D.center v, x = w ∨ ∃ r : Fin (a + 1), core r = x) ∧
      Function.Injective dss ∧
      (∀ r : Fin a, (dss r).val = {v, core r.castSucc, core r.succ}) ∧
      (∀ r : Fin a, (core r.castSucc, core r.succ) ∈ directedEdges (positiveTriangle (dss r))) ∧
      (Finset.univ.image dss = incidentFaces D v \ {fStart, fEnd}) := by
  intro a
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ unitBoundaryCells D.center := (mem_interiorSites_iff D v).mp hv_int
  let k := siteDegree D v
  have hk4 : 4 ≤ k := interior_degree_ge_four D hv_int
  have ha2 : 2 ≤ a := by dsimp [a, k]; omega
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := k) D.normalizedCover hv_nb rfl
  have hu_inj : Function.Injective (fun i : Fin k => (u i).val) := by
    intro i j hij
    have hu_eq : u i = u j := Subtype.ext hij
    have hF_eq : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hu_eq]
    exact F.injective hF_eq
  have hu_img : Finset.univ.image (fun i : Fin k => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  have hw_mem : w ∈ Finset.univ.image (fun i : Fin k => (u i).val) := by
    rw [hu_img]; exact mem_neighbors.mpr hadj
  obtain ⟨i0, _, hi0⟩ := Finset.mem_image.mp hw_mem
  let shift (j : Fin k) : Fin k := ⟨(i0.val + j.val) % k, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro j1 j2 h
    have hv' := congrArg Fin.val h
    dsimp only [shift] at hv'
    have h1 := j1.isLt; have h2 := j2.isLt; have hi := i0.isLt
    apply Fin.ext
    by_cases c1 : i0.val + j1.val < k <;> by_cases c2 : i0.val + j2.val < k
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv'; omega
    · rw [Nat.mod_eq_of_lt c1,
        show (i0.val + j2.val) % k = i0.val + j2.val - k by
          rw [← Nat.mod_eq_of_lt (show i0.val + j2.val - k < k by omega),
            ← Nat.add_mod_right (i0.val + j2.val - k) k,
            show i0.val + j2.val - k + k = i0.val + j2.val by omega]] at hv'
      omega
    · rw [Nat.mod_eq_of_lt c2,
        show (i0.val + j1.val) % k = i0.val + j1.val - k by
          rw [← Nat.mod_eq_of_lt (show i0.val + j1.val - k < k by omega),
            ← Nat.add_mod_right (i0.val + j1.val - k) k,
            show i0.val + j1.val - k + k = i0.val + j1.val by omega]] at hv'
      omega
    · rw [show (i0.val + j1.val) % k = i0.val + j1.val - k by
            rw [← Nat.mod_eq_of_lt (show i0.val + j1.val - k < k by omega),
              ← Nat.add_mod_right (i0.val + j1.val - k) k,
              show i0.val + j1.val - k + k = i0.val + j1.val by omega],
          show (i0.val + j2.val) % k = i0.val + j2.val - k by
            rw [← Nat.mod_eq_of_lt (show i0.val + j2.val - k < k by omega),
              ← Nat.add_mod_right (i0.val + j2.val - k) k,
              show i0.val + j2.val - k + k = i0.val + j2.val by omega]] at hv'
      omega
  have hshift_rot (j : Fin k) : finRotate k (shift j) = shift (finRotate k j) := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp only [shift]
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
      Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  let uR (j : Fin k) : Fin D.m := (u (shift j)).val
  let FR (j : Fin k) : D.Face := (F (shift j)).val
  have huR_inj : Function.Injective uR := hu_inj.comp hshift_inj
  have hFR_inj : Function.Injective FR := fun j1 j2 h =>
    hshift_inj (F.injective (Subtype.ext h))
  have hFR_val (j : Fin k) : (FR j).val = {v, uR j, uR (finRotate k j)} := by
    dsimp only [FR, uR]
    rw [(hcyc (shift j)).2, (step D.normalizedCover hv_nb (u (shift j))).complete_faces,
      (hcyc (shift j)).1, hshift_rot j]
  have hFR_edges (j : Fin k) :
      directedEdges (positiveTriangle (FR j)) =
        {(v, uR j), (uR j, uR (finRotate k j)), (uR (finRotate k j), v)} := by
    dsimp only [FR, uR]
    rw [(hcyc (shift j)).2, step_edges D.normalizedCover hv_nb (u (shift j)),
      (hcyc (shift j)).1, hshift_rot j]
  have huR0 : uR ⟨0, by omega⟩ = w := by
    dsimp only [uR, shift]
    have h0 : (⟨(i0.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i0 := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt i0.isLt]
    rw [h0]; exact hi0
  have hFR0 : FR ⟨0, by omega⟩ = fStart := by
    have hdir : (v, w) ∈ directedEdges (positiveTriangle (FR ⟨0, by omega⟩)) := by
      rw [hFR_edges, huR0]; simp
    exact directed_edge_unique D.normalizedCover (FR ⟨0, by omega⟩) fStart (v, w) hdir hfStart_dir
  have hrot0 : finRotate k ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    simp [Nat.mod_eq_of_lt (show 1 < k by omega)]
  have huR1 : uR ⟨1, by omega⟩ = pStart := by
    have hval := hFR_val ⟨0, by omega⟩
    rw [hFR0, hfStart_val, huR0, hrot0] at hval
    have hmem : uR ⟨1, by omega⟩ ∈ ({v, w, pStart} : Finset (Fin D.m)) := by
      rw [hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne_v : uR ⟨1, by omega⟩ ≠ v := (u (shift ⟨1, by omega⟩)).property.1.symm
    have hne_w : uR ⟨1, by omega⟩ ≠ w := by
      rw [← huR0]
      exact huR_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    exact (hmem.resolve_left hne_v).resolve_left hne_w
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  have hrotLast : finRotate k lastIdx = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    dsimp [lastIdx]
    rw [show k - 1 + 1 = k by omega, Nat.mod_self]
  have hFRLast : FR lastIdx = fEnd := by
    have hv_in : v ∈ (FR lastIdx).val := by rw [hFR_val]; simp
    have hw_in : w ∈ (FR lastIdx).val := by rw [hFR_val, hrotLast, huR0]; simp
    have hne0 : lastIdx ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
    rcases hdds_two (FR lastIdx) hv_in hw_in with hst | hen
    · exact (hne0 (hFR_inj (hst.trans hFR0.symm))).elim
    · exact hen
  have huRLast : uR lastIdx = pEnd := by
    have hval := hFR_val lastIdx
    rw [hFRLast, hfEnd_val, hrotLast, huR0] at hval
    have hmem : uR lastIdx ∈ ({v, w, pEnd} : Finset (Fin D.m)) := by rw [hval]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hne_v : uR lastIdx ≠ v := (u (shift lastIdx)).property.1.symm
    have hne_w : uR lastIdx ≠ w := by
      rw [← huR0]; exact huR_inj.ne (by intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega)
    exact (hmem.resolve_left hne_v).resolve_left hne_w
  let core : Fin (a + 1) → Fin D.m := fun r => uR ⟨r.val + 1, by dsimp [a, k]; omega⟩
  let dss : Fin a → D.Face := fun r => FR ⟨r.val + 1, by dsimp [a, k]; omega⟩
  have hrot_r (r : Fin a) :
      finRotate k ⟨r.val + 1, by dsimp [a, k]; omega⟩ = ⟨r.val + 2, by dsimp [a, k]; omega⟩ := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact Nat.mod_eq_of_lt (by dsimp [a, k]; omega)
  refine ⟨core, dss, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huR1
  · have hidx : (⟨a + 1, by dsimp [a, k]; omega⟩ : Fin k) = lastIdx := by
      apply Fin.ext; dsimp [lastIdx, a, k]; omega
    change uR ⟨a + 1, _⟩ = pEnd
    rw [hidx]; exact huRLast
  · intro r1 r2 h
    have h1 := huR_inj h
    apply Fin.ext
    have hv' := congrArg Fin.val h1
    dsimp only at hv'
    omega
  · intro r
    refine ⟨mem_neighbors.mpr (u (shift ⟨r.val + 1, by dsimp [a, k]; omega⟩)).property, ?_⟩
    rw [← huR0]
    exact huR_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  · intro x hx
    rw [← hu_img] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hsurj_shift : Function.Surjective shift :=
      Finite.injective_iff_surjective.mp hshift_inj
    obtain ⟨j, hj⟩ := hsurj_shift i
    rw [← hj]
    by_cases hj0 : j.val = 0
    · left
      have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq]; exact huR0
    · right
      refine ⟨⟨j.val - 1, by dsimp [a, k]; omega⟩, ?_⟩
      change uR ⟨j.val - 1 + 1, _⟩ = uR j
      congr 1; apply Fin.ext; dsimp; omega
  · intro r1 r2 h
    have h1 := hFR_inj h
    apply Fin.ext
    have hv' := congrArg Fin.val h1
    dsimp only at hv'
    omega
  · intro r
    dsimp only [dss, core]
    rw [hFR_val, hrot_r r]
    rfl
  · intro r
    dsimp only [dss, core]
    rw [hFR_edges, hrot_r r]
    simp
  · ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
      incidentFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨by rw [hFR_val]; simp, ?_, ?_⟩
      · rw [← hFR0]; exact hFR_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · rw [← hFRLast]
        exact hFR_inj.ne (by intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega)
    · rintro ⟨hvf, hneStart, hneEnd⟩
      have hsurj_shift : Function.Surjective shift :=
        Finite.injective_iff_surjective.mp hshift_inj
      obtain ⟨j, hj⟩ := hsurj_shift (F.symm ⟨f, hvf⟩)
      have hf_eq : FR j = f := by
        dsimp only [FR]; rw [hj]
        exact congrArg Subtype.val (F.apply_symm_apply ⟨f, hvf⟩)
      have hj0 : j.val ≠ 0 := by
        intro h0
        apply hneStart
        rw [← hf_eq, show j = ⟨0, by omega⟩ from Fin.ext h0, hFR0]
      have hjLast : j.val ≠ k - 1 := by
        intro hl
        apply hneEnd
        rw [← hf_eq, show j = lastIdx from Fin.ext hl, hFRLast]
      refine ⟨⟨j.val - 1, by dsimp [a, k]; omega⟩, ?_⟩
      dsimp only [dss]
      have heqj : (⟨j.val - 1 + 1, by dsimp [a, k]; omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp; omega)
      rw [heqj, hf_eq]

/-- Complete unconditional two-sector combinatorial geometry extracted directly
from any `bridge: TwoDeepBridge D`:
- `core0` (`pX -> pY` around `d0`, length `a0 + 1`) and `core1` (`pY -> pX`
  around `d1`, length `a1 + 1`),
- bijections `dss0`, `dss1` onto `bridge.sector0Faces` and `bridge.sector1Faces`,
- strictly internal core sets `internalCore0` (`a0 - 1` sites) and
  `internalCore1` (`a1 - 1` sites), proved pairwise disjoint from each other
  and from `{pX, pY}` via `GraphTopology.three_cycle_is_face`,
- exact shell partition `ShellSites D = {pX, pY} ∪ internalCore0 ∪ internalCore1 ∪ pureShellSites D`
  and exact conservation `a0 + a1 + (pureShellSites D).card = shellCount D`. -/
structure TwoDeepSectorData {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (bridge : TwoDeepBridge D) where
  a0 : ℕ
  a1 : ℕ
  a0_eq : a0 = siteDegree D bridge.d0 - 2
  a1_eq : a1 = siteDegree D bridge.d1 - 2
  a0_ge_two : 2 ≤ a0
  a1_ge_two : 2 ≤ a1
  core0 : Fin (a0 + 1) → Fin D.m
  core1 : Fin (a1 + 1) → Fin D.m
  core0_start : core0 0 = bridge.pX
  core0_end : core0 ⟨a0, Nat.lt_succ_self a0⟩ = bridge.pY
  core1_start : core1 0 = bridge.pY
  core1_end : core1 ⟨a1, Nat.lt_succ_self a1⟩ = bridge.pX
  core0_inj : Function.Injective core0
  core1_inj : Function.Injective core1
  core0_shell : ∀ r : Fin (a0 + 1), core0 r ∈ ShellSites D
  core1_shell : ∀ r : Fin (a1 + 1), core1 r ∈ ShellSites D
  core0_adj_d0 : ∀ r : Fin (a0 + 1), VoronoiAdjacent D.center bridge.d0 (core0 r)
  core1_adj_d1 : ∀ r : Fin (a1 + 1), VoronoiAdjacent D.center bridge.d1 (core1 r)
  core0_covers_d0 : ∀ x ∈ neighbors D.center bridge.d0,
    x = bridge.d1 ∨ ∃ r : Fin (a0 + 1), core0 r = x
  core1_covers_d1 : ∀ x ∈ neighbors D.center bridge.d1,
    x = bridge.d0 ∨ ∃ r : Fin (a1 + 1), core1 r = x
  dss0 : Fin a0 → D.Face
  dss1 : Fin a1 → D.Face
  dss0_inj : Function.Injective dss0
  dss1_inj : Function.Injective dss1
  dss0_val : ∀ r : Fin a0, (dss0 r).val = {bridge.d0, core0 r.castSucc, core0 r.succ}
  dss1_val : ∀ r : Fin a1, (dss1 r).val = {bridge.d1, core1 r.castSucc, core1 r.succ}
  dss0_edge : ∀ r : Fin a0,
    (core0 r.castSucc, core0 r.succ) ∈ directedEdges (positiveTriangle (dss0 r))
  dss1_edge : ∀ r : Fin a1,
    (core1 r.castSucc, core1 r.succ) ∈ directedEdges (positiveTriangle (dss1 r))
  dss0_image : Finset.univ.image dss0 = bridge.sector0Faces
  dss1_image : Finset.univ.image dss1 = bridge.sector1Faces

/-- **Unconditional Extraction of `TwoDeepSectorData`** from any `TwoDeepBridge D`. -/
def TwoDeepSectorData.ofBridge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (bridge : TwoDeepBridge D) : TwoDeepSectorData D bridge := by
  have hdds_two : ∀ f : D.Face, bridge.d0 ∈ f.val → bridge.d1 ∈ f.val →
      f = bridge.fX ∨ f = bridge.fY := by
    intro f h0 h1
    have hmem : f ∈ ddsFaces D := by
      simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      have hinter : f.val ∩ DeepSites D = {bridge.d0, bridge.d1} := by
        rw [bridge.deep_eq]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩; exact hx
        · rintro (rfl | rfl)
          · exact ⟨h0, Or.inl rfl⟩
          · exact ⟨h1, Or.inr rfl⟩
      rw [hinter, Finset.card_pair bridge.d0_ne_d1]
    rw [bridge.dds_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  have hch0 := extract_deep_sector_chain D bridge.d0_mem_deep bridge.deep_adj
    bridge.d0_dir bridge.fX_val bridge.fY_val bridge.fX_ne_fY hdds_two
  have hch1 := extract_deep_sector_chain D (pStart := bridge.pY) (pEnd := bridge.pX)
    bridge.d1_mem_deep bridge.deep_adj.symm
    bridge.d1_dir
    (by rw [bridge.fY_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    (by rw [bridge.fX_val]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    bridge.fX_ne_fY.symm
    (fun f h1 h0 => (hdds_two f h0 h1).symm)
  let core0 := hch0.choose
  let dss0 := hch0.choose_spec.choose
  have h0 := hch0.choose_spec.choose_spec
  let core1 := hch1.choose
  let dss1 := hch1.choose_spec.choose
  have h1 := hch1.choose_spec.choose_spec
  have hcore0_sh : ∀ r, core0 r ∈ ShellSites D := by
    intro r
    have hnbr := (h0.2.2.2.1 r).1
    have hne1 := (h0.2.2.2.1 r).2
    have hsub := (deep_site_degree_split D bridge.d0_mem_deep).1 hnbr
    refine (Finset.mem_union.mp hsub).resolve_right fun hd => ?_
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h
    · exact (mem_neighbors.mp hnbr).1 h.symm
    · exact hne1 h
  have hcore1_sh : ∀ r, core1 r ∈ ShellSites D := by
    intro r
    have hnbr := (h1.2.2.2.1 r).1
    have hne0 := (h1.2.2.2.1 r).2
    have hsub := (deep_site_degree_split D bridge.d1_mem_deep).1 hnbr
    refine (Finset.mem_union.mp hsub).resolve_right fun hd => ?_
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h
    · exact hne0 h
    · exact (mem_neighbors.mp hnbr).1 h.symm
  have hdss1_img : Finset.univ.image dss1 = bridge.sector1Faces := by
    rw [h1.2.2.2.2.2.2.2.2]
    unfold TwoDeepBridge.sector1Faces
    rw [Finset.pair_comm]
  exact {
    a0 := siteDegree D bridge.d0 - 2
    a1 := siteDegree D bridge.d1 - 2
    a0_eq := rfl
    a1_eq := rfl
    a0_ge_two := bridge.sector0Faces_card.2
    a1_ge_two := bridge.sector1Faces_card.2
    core0 := core0
    core1 := core1
    core0_start := h0.1
    core0_end := h0.2.1
    core1_start := h1.1
    core1_end := h1.2.1
    core0_inj := h0.2.2.1
    core1_inj := h1.2.2.1
    core0_shell := hcore0_sh
    core1_shell := hcore1_sh
    core0_adj_d0 := fun r => mem_neighbors.mp (h0.2.2.2.1 r).1
    core1_adj_d1 := fun r => mem_neighbors.mp (h1.2.2.2.1 r).1
    core0_covers_d0 := h0.2.2.2.2.1
    core1_covers_d1 := h1.2.2.2.2.1
    dss0 := dss0
    dss1 := dss1
    dss0_inj := h0.2.2.2.2.2.1
    dss1_inj := h1.2.2.2.2.2.1
    dss0_val := h0.2.2.2.2.2.2.1
    dss1_val := h1.2.2.2.2.2.2.1
    dss0_edge := h0.2.2.2.2.2.2.2.1
    dss1_edge := h1.2.2.2.2.2.2.2.1
    dss0_image := h0.2.2.2.2.2.2.2.2
    dss1_image := hdss1_img
  }

namespace TwoDeepSectorData

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R} {bridge : TwoDeepBridge D}

/-- The `a0 - 1` strictly internal shell neighbors of `d0` in sector `0`. -/
def internalCore0 (S : TwoDeepSectorData D bridge) : Finset (Fin D.m) :=
  (Finset.univ.filter fun r : Fin (S.a0 + 1) => 1 ≤ r.val ∧ r.val < S.a0).image S.core0

/-- The `a1 - 1` strictly internal shell neighbors of `d1` in sector `1`. -/
def internalCore1 (S : TwoDeepSectorData D bridge) : Finset (Fin D.m) :=
  (Finset.univ.filter fun r : Fin (S.a1 + 1) => 1 ≤ r.val ∧ r.val < S.a1).image S.core1

theorem internalCore0_card (S : TwoDeepSectorData D bridge) :
    S.internalCore0.card = S.a0 - 1 := by
  unfold internalCore0
  rw [Finset.card_image_of_injective _ S.core0_inj]
  have heq : (Finset.univ.filter fun r : Fin (S.a0 + 1) => 1 ≤ r.val ∧ r.val < S.a0) =
      (Finset.univ : Finset (Fin (S.a0 - 1))).image
        (fun i : Fin (S.a0 - 1) => (⟨i.val + 1, by have := S.a0_ge_two; omega⟩ : Fin (S.a0 + 1))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by dsimp; omega, by dsimp; have := i.isLt; have := S.a0_ge_two; omega⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp at this; omega

theorem internalCore1_card (S : TwoDeepSectorData D bridge) :
    S.internalCore1.card = S.a1 - 1 := by
  unfold internalCore1
  rw [Finset.card_image_of_injective _ S.core1_inj]
  have heq : (Finset.univ.filter fun r : Fin (S.a1 + 1) => 1 ≤ r.val ∧ r.val < S.a1) =
      (Finset.univ : Finset (Fin (S.a1 - 1))).image
        (fun i : Fin (S.a1 - 1) => (⟨i.val + 1, by have := S.a1_ge_two; omega⟩ : Fin (S.a1 + 1))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by dsimp; omega, by dsimp; have := i.isLt; have := S.a1_ge_two; omega⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    dsimp at this; omega

theorem internalCore0_subset_shell (S : TwoDeepSectorData D bridge) :
    S.internalCore0 ⊆ ShellSites D := by
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  exact S.core0_shell r

theorem internalCore1_subset_shell (S : TwoDeepSectorData D bridge) :
    S.internalCore1 ⊆ ShellSites D := by
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  exact S.core1_shell r

theorem ports_disjoint_internalCore0 (S : TwoDeepSectorData D bridge) :
    Disjoint ({bridge.pX, bridge.pY} : Finset (Fin D.m)) S.internalCore0 := by
  rw [Finset.disjoint_left]
  intro x hxP hxI
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
  rcases hxP with h | h
  · have hr0 : r = 0 := S.core0_inj (h.trans S.core0_start.symm)
    rw [hr0] at h1; simp at h1
  · have hra : r = ⟨S.a0, Nat.lt_succ_self S.a0⟩ := S.core0_inj (h.trans S.core0_end.symm)
    have : r.val = S.a0 := congrArg Fin.val hra
    omega

theorem ports_disjoint_internalCore1 (S : TwoDeepSectorData D bridge) :
    Disjoint ({bridge.pX, bridge.pY} : Finset (Fin D.m)) S.internalCore1 := by
  rw [Finset.disjoint_left]
  intro x hxP hxI
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxI
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
  rcases hxP with h | h
  · have hra : r = ⟨S.a1, Nat.lt_succ_self S.a1⟩ := S.core1_inj (h.trans S.core1_end.symm)
    have : r.val = S.a1 := congrArg Fin.val hra
    omega
  · have hr0 : r = 0 := S.core1_inj (h.trans S.core1_start.symm)
    rw [hr0] at h1; simp at h1

/-- Any site adjacent to BOTH `bridge.d0` and `bridge.d1` must be one of the two
ports `{pX, pY}`, proved directly from `GraphTopology.three_cycle_is_face`. -/
theorem common_deep_neighbor_eq_port (_S : TwoDeepSectorData D bridge) {s : Fin D.m}
    (h0 : VoronoiAdjacent D.center bridge.d0 s)
    (h1 : VoronoiAdjacent D.center bridge.d1 s) :
    s = bridge.pX ∨ s = bridge.pY := by
  obtain ⟨f, hf⟩ := three_cycle_is_face D bridge.deep_adj h1 h0.symm
  have hdds : f ∈ ddsFaces D := by
    simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
    have hs_not_deep : s ∉ DeepSites D := by
      rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0.1.symm, h1.1.symm⟩
    have hinter : f.val ∩ DeepSites D = {bridge.d0, bridge.d1} := by
      rw [hf, bridge.deep_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hx⟩; exact hx
      · rintro (rfl | rfl) <;> simp
    rw [hinter, Finset.card_pair bridge.d0_ne_d1]
  rw [bridge.dds_eq, Finset.mem_insert, Finset.mem_singleton] at hdds
  rcases hdds with rfl | rfl
  · have hs_in : s ∈ ({bridge.d0, bridge.d1, bridge.pX} : Finset (Fin D.m)) := by
      rw [← bridge.fX_val, hf]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
    exact Or.inl ((hs_in.resolve_left h0.1.symm).resolve_left h1.1.symm)
  · have hs_in : s ∈ ({bridge.d0, bridge.d1, bridge.pY} : Finset (Fin D.m)) := by
      rw [← bridge.fY_val, hf]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
    exact Or.inr ((hs_in.resolve_left h0.1.symm).resolve_left h1.1.symm)

/-- **Unconditional Sector Core Disjointness**: `internalCore0` and `internalCore1`
are strictly disjoint by `three_cycle_is_face`. -/
theorem internalCore0_disjoint_internalCore1 (S : TwoDeepSectorData D bridge) :
    Disjoint S.internalCore0 S.internalCore1 := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hx0
  obtain ⟨r1, _, hr1⟩ := Finset.mem_image.mp hx1
  have hport := S.common_deep_neighbor_eq_port (S.core0_adj_d0 r0) (hr1 ▸ S.core1_adj_d1 r1)
  have hmemP : S.core0 r0 ∈ ({bridge.pX, bridge.pY} : Finset (Fin D.m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hport
  exact Finset.disjoint_left.mp S.ports_disjoint_internalCore0 hmemP hx0

/-- Exact disjoint decomposition of `deepShellSites D`:
`deepShellSites D = {pX, pY} ∪ internalCore0 ∪ internalCore1`. -/
theorem deepShellSites_eq_union (S : TwoDeepSectorData D bridge) :
    deepShellSites D = {bridge.pX, bridge.pY} ∪ S.internalCore0 ∪ S.internalCore1 := by
  ext s
  simp only [deepShellSites, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hs, v, hv, hadj⟩
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · have hcov := S.core0_covers_d0 s (mem_neighbors.mpr hadj.symm)
      have hne1 : s ≠ bridge.d1 := fun h =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ bridge.d1_mem_deep)
      obtain ⟨r, rfl⟩ := hcov.resolve_left hne1
      by_cases hr0 : r.val = 0
      · left; left; left; rw [show r = 0 from Fin.ext hr0, S.core0_start]
      · by_cases hra : r.val = S.a0
        · left; left; right; rw [show r = ⟨S.a0, Nat.lt_succ_self S.a0⟩ from Fin.ext hra, S.core0_end]
        · left; right
          exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            by have := r.isLt; omega⟩, rfl⟩
    · have hcov := S.core1_covers_d1 s (mem_neighbors.mpr hadj.symm)
      have hne0 : s ≠ bridge.d0 := fun h =>
        Finset.disjoint_left.mp (disjoint_shell_deep D) hs (h ▸ bridge.d0_mem_deep)
      obtain ⟨r, rfl⟩ := hcov.resolve_left hne0
      by_cases hr0 : r.val = 0
      · left; left; right; rw [show r = 0 from Fin.ext hr0, S.core1_start]
      · by_cases hra : r.val = S.a1
        · left; left; left; rw [show r = ⟨S.a1, Nat.lt_succ_self S.a1⟩ from Fin.ext hra, S.core1_end]
        · right
          exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            by have := r.isLt; omega⟩, rfl⟩
  · rintro (((rfl | rfl) | hx0) | hx1)
    · exact ⟨bridge.pX_shell, bridge.d0, bridge.d0_mem_deep,
        (S.core0_start ▸ S.core0_adj_d0 0).symm⟩
    · exact ⟨bridge.pY_shell, bridge.d1, bridge.d1_mem_deep,
        (S.core1_start ▸ S.core1_adj_d1 0).symm⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx0
      exact ⟨S.core0_shell r, bridge.d0, bridge.d0_mem_deep, (S.core0_adj_d0 r).symm⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx1
      exact ⟨S.core1_shell r, bridge.d1, bridge.d1_mem_deep, (S.core1_adj_d1 r).symm⟩

/-- Exact cardinality of the deep-adjacent shell ring: `(deepShellSites D).card = a0 + a1`. -/
theorem deepShellSites_card_eq (S : TwoDeepSectorData D bridge) :
    (deepShellSites D).card = S.a0 + S.a1 := by
  have hd0 := S.ports_disjoint_internalCore0
  have hd1 := Finset.disjoint_union_left.mpr
    ⟨S.ports_disjoint_internalCore1, S.internalCore0_disjoint_internalCore1⟩
  rw [S.deepShellSites_eq_union, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd0, Finset.card_pair bridge.pX_ne_pY,
    S.internalCore0_card, S.internalCore1_card]
  have := S.a0_ge_two; have := S.a1_ge_two
  omega

/-- Exact disjoint partition of `ShellSites D` into ports, internal sector cores,
and pure-shell pocket sites. -/
theorem shellSites_eq_union (S : TwoDeepSectorData D bridge) :
    ShellSites D =
      {bridge.pX, bridge.pY} ∪ S.internalCore0 ∪ S.internalCore1 ∪ pureShellSites D ∧
    Disjoint (deepShellSites D) (pureShellSites D) := by
  have hpart : ShellSites D = deepShellSites D ∪ pureShellSites D := by
    ext s
    simp only [deepShellSites, pureShellSites, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      by_cases hex : ∃ v ∈ DeepSites D, VoronoiAdjacent D.center s v
      · exact Or.inl ⟨hs, hex⟩
      · push Not at hex; exact Or.inr ⟨hs, hex⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdisj : Disjoint (deepShellSites D) (pureShellSites D) := by
    rw [Finset.disjoint_left]
    intro s hd hp
    obtain ⟨_, v, hv, hadj⟩ := Finset.mem_filter.mp hd
    exact (Finset.mem_filter.mp hp).2 v hv hadj
  exact ⟨hpart.trans (by rw [S.deepShellSites_eq_union]), hdisj⟩

/-- **Exact Pure-Shell Pocket Count Law**: unconditionally on every adjacent
two-deep cover, `a0 + a1 + (pureShellSites D).card = shellCount D`. -/
theorem shellCount_eq_core_add_pure (S : TwoDeepSectorData D bridge) :
    S.a0 + S.a1 + (pureShellSites D).card = shellCount D := by
  have ⟨hun, hdisj⟩ := S.shellSites_eq_union
  rw [← S.deepShellSites_eq_union] at hun
  have hc : (ShellSites D).card = (deepShellSites D).card + (pureShellSites D).card := by
    rw [hun, Finset.card_union_of_disjoint hdisj]
  rw [ShellSites_card, S.deepShellSites_card_eq] at hc
  exact hc.symm

/-- For every step `r: Fin S.a0` of sector `0`, the unique second Delaunay face
across the `SS`-edge `(core0 r.castSucc, core0 r.succ)` is a non-deep face
(`SSO` for a `C2` step or `SSS` for a pocket step). -/
theorem sector0_step_opposite_nonDeep (S : TwoDeepSectorData D bridge) (r : Fin S.a0) :
    ∃ g ∈ nonDeepFaces D, ∃ w ∈ BoundarySites D ∪ ShellSites D,
      g ≠ S.dss0 r ∧ g.val = {S.core0 r.castSucc, S.core0 r.succ, w} := by
  let sL := S.core0 r.castSucc
  let sR := S.core0 r.succ
  have hne : sL ≠ sR := S.core0_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
  have hsL_in : sL ∈ (S.dss0 r).val := by rw [S.dss0_val r]; simp [sL]
  have hsR_in : sR ∈ (S.dss0 r).val := by rw [S.dss0_val r]; simp [sR]
  obtain ⟨g, hgf, hgsL, hgsR⟩ := interior_edge_second_face_of_mem D
    (ShellSites_subset_interior D (S.core0_shell r.castSucc)) (S.dss0 r) hsL_in hsR_in hne
  have hthird := face_exists_third_label g sL sR
  let w := hthird.choose
  have hws := hthird.choose_spec
  have hgval : g.val = {sL, sR, w} :=
    face_vertices_of_three D.normalizedCover g hne hws.2.1.symm hws.2.2.symm hgsL hgsR hws.1
  have hw_ne_d0 : w ≠ bridge.d0 := by
    intro h0
    apply hgf
    apply Subtype.ext
    rw [hgval, S.dss0_val r, h0]
    ext x; simp [sL, sR]; tauto
  have hw_ne_d1 : w ≠ bridge.d1 := by
    intro h1
    have hadjL : VoronoiAdjacent D.center bridge.d1 sL :=
      adjacent_of_face D g (h1 ▸ hws.2.1) (h1 ▸ hws.1) hgsL
    have hadjR : VoronoiAdjacent D.center bridge.d1 sR :=
      adjacent_of_face D g (h1 ▸ hws.2.2) (h1 ▸ hws.1) hgsR
    have hpL := S.common_deep_neighbor_eq_port (S.core0_adj_d0 r.castSucc) hadjL
    have hpR := S.common_deep_neighbor_eq_port (S.core0_adj_d0 r.succ) hadjR
    have hL_end : r.castSucc.val = 0 ∨ r.castSucc.val = S.a0 := by
      rcases hpL with h | h
      · left; exact congrArg Fin.val (S.core0_inj (h.trans S.core0_start.symm))
      · right; exact congrArg Fin.val (S.core0_inj (h.trans S.core0_end.symm))
    have hR_end : r.succ.val = 0 ∨ r.succ.val = S.a0 := by
      rcases hpR with h | h
      · left; exact congrArg Fin.val (S.core0_inj (h.trans S.core0_start.symm))
      · right; exact congrArg Fin.val (S.core0_inj (h.trans S.core0_end.symm))
    have := r.isLt; have := S.a0_ge_two
    simp only [Fin.val_castSucc, Fin.val_succ] at hL_end hR_end
    omega
  have hw_not_deep : w ∉ DeepSites D := by
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hw_ne_d0, hw_ne_d1⟩
  have hw_bs : w ∈ BoundarySites D ∪ ShellSites D := by
    rcases site_trichotomy D w with hb | hs | hd
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ hs
    · exact (hw_not_deep hd).elim
  have hg_nd : g ∈ nonDeepFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxg hxd
    rw [hgval, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxg
    rcases hxg with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell r.castSucc) hxd
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core0_shell r.succ) hxd
    · exact hw_not_deep hxd
  exact ⟨g, hg_nd, w, hw_bs, hgf, hgval⟩

/-- Analogous non-deep opposite-face theorem for every step `r: Fin S.a1` of sector `1`. -/
theorem sector1_step_opposite_nonDeep (S : TwoDeepSectorData D bridge) (r : Fin S.a1) :
    ∃ g ∈ nonDeepFaces D, ∃ w ∈ BoundarySites D ∪ ShellSites D,
      g ≠ S.dss1 r ∧ g.val = {S.core1 r.castSucc, S.core1 r.succ, w} := by
  let sL := S.core1 r.castSucc
  let sR := S.core1 r.succ
  have hne : sL ≠ sR := S.core1_inj.ne (by intro h; have := congrArg Fin.val h; simp at this)
  have hsL_in : sL ∈ (S.dss1 r).val := by rw [S.dss1_val r]; simp [sL]
  have hsR_in : sR ∈ (S.dss1 r).val := by rw [S.dss1_val r]; simp [sR]
  obtain ⟨g, hgf, hgsL, hgsR⟩ := interior_edge_second_face_of_mem D
    (ShellSites_subset_interior D (S.core1_shell r.castSucc)) (S.dss1 r) hsL_in hsR_in hne
  have hthird := face_exists_third_label g sL sR
  let w := hthird.choose
  have hws := hthird.choose_spec
  have hgval : g.val = {sL, sR, w} :=
    face_vertices_of_three D.normalizedCover g hne hws.2.1.symm hws.2.2.symm hgsL hgsR hws.1
  have hw_ne_d1 : w ≠ bridge.d1 := by
    intro h1
    apply hgf
    apply Subtype.ext
    rw [hgval, S.dss1_val r, h1]
    ext x; simp [sL, sR]; tauto
  have hw_ne_d0 : w ≠ bridge.d0 := by
    intro h0
    have hadjL : VoronoiAdjacent D.center bridge.d0 sL :=
      adjacent_of_face D g (h0 ▸ hws.2.1) (h0 ▸ hws.1) hgsL
    have hadjR : VoronoiAdjacent D.center bridge.d0 sR :=
      adjacent_of_face D g (h0 ▸ hws.2.2) (h0 ▸ hws.1) hgsR
    have hpL := S.common_deep_neighbor_eq_port hadjL (S.core1_adj_d1 r.castSucc)
    have hpR := S.common_deep_neighbor_eq_port hadjR (S.core1_adj_d1 r.succ)
    have hL_end : r.castSucc.val = 0 ∨ r.castSucc.val = S.a1 := by
      rcases hpL with h | h
      · right; exact congrArg Fin.val (S.core1_inj (h.trans S.core1_end.symm))
      · left; exact congrArg Fin.val (S.core1_inj (h.trans S.core1_start.symm))
    have hR_end : r.succ.val = 0 ∨ r.succ.val = S.a1 := by
      rcases hpR with h | h
      · right; exact congrArg Fin.val (S.core1_inj (h.trans S.core1_end.symm))
      · left; exact congrArg Fin.val (S.core1_inj (h.trans S.core1_start.symm))
    have := r.isLt; have := S.a1_ge_two
    simp only [Fin.val_castSucc, Fin.val_succ] at hL_end hR_end
    omega
  have hw_not_deep : w ∉ DeepSites D := by
    rw [bridge.deep_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hw_ne_d0, hw_ne_d1⟩
  have hw_bs : w ∈ BoundarySites D ∪ ShellSites D := by
    rcases site_trichotomy D w with hb | hs | hd
    · exact Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ hs
    · exact (hw_not_deep hd).elim
  have hg_nd : g ∈ nonDeepFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
    rw [Finset.disjoint_left]
    intro x hxg hxd
    rw [hgval, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxg
    rcases hxg with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core1_shell r.castSucc) hxd
    · exact Finset.disjoint_left.mp (disjoint_shell_deep D) (S.core1_shell r.succ) hxd
    · exact hw_not_deep hxd
  exact ⟨g, hg_nd, w, hw_bs, hgf, hgval⟩

/-- Dihedral involution swapping sector `0 ↔ sector 1` and `pX ↔ pY` on
`TwoDeepSectorData`. -/
def swapBoth (S : TwoDeepSectorData D bridge) : TwoDeepSectorData D bridge.swapBoth where
  a0 := S.a1
  a1 := S.a0
  a0_eq := S.a1_eq
  a1_eq := S.a0_eq
  a0_ge_two := S.a1_ge_two
  a1_ge_two := S.a0_ge_two
  core0 := S.core1
  core1 := S.core0
  core0_start := S.core1_start
  core0_end := S.core1_end
  core1_start := S.core0_start
  core1_end := S.core0_end
  core0_inj := S.core1_inj
  core1_inj := S.core0_inj
  core0_shell := S.core1_shell
  core1_shell := S.core0_shell
  core0_adj_d0 := S.core1_adj_d1
  core1_adj_d1 := S.core0_adj_d0
  core0_covers_d0 := S.core1_covers_d1
  core1_covers_d1 := S.core0_covers_d0
  dss0 := S.dss1
  dss1 := S.dss0
  dss0_inj := S.dss1_inj
  dss1_inj := S.dss0_inj
  dss0_val := S.dss1_val
  dss1_val := S.dss0_val
  dss0_edge := S.dss1_edge
  dss1_edge := S.dss0_edge
  dss0_image := by
    rw [S.dss1_image]
    unfold TwoDeepBridge.sector0Faces TwoDeepBridge.sector1Faces TwoDeepBridge.swapBoth
    dsimp only; rw [Finset.pair_comm]
  dss1_image := by
    rw [S.dss0_image]
    unfold TwoDeepBridge.sector0Faces TwoDeepBridge.sector1Faces TwoDeepBridge.swapBoth
    dsimp only; rw [Finset.pair_comm]

end TwoDeepSectorData

end

/-! ## Section 3: Exact `enumerateD2Buckets`, Mirror Invariance & Canonical Completeness -/

/-- Structurally recursive bounded existential search over `[i, i + steps)`. -/
def anyIdxAux : Nat → (Nat → Bool) → Nat → Bool
  | 0, _, _ => false
  | k + 1, p, i => if p i then true else anyIdxAux k p (i + 1)

/-- Computable bounded existential check `∃ i < n, p i = true`. -/
def anyIdx (n : Nat) (p : Nat → Bool) : Bool :=
  anyIdxAux n p 0

theorem anyIdxAux_iff (p : Nat → Bool) :
    ∀ steps i, anyIdxAux steps p i = true ↔ ∃ k, i ≤ k ∧ k < i + steps ∧ p k = true := by
  intro steps
  induction steps with
  | zero =>
    intro i
    simp only [anyIdxAux, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hk1 hk2 _; omega
  | succ s ih =>
    intro i
    simp only [anyIdxAux]
    cases hp : p i with
    | true =>
      simp only [↓reduceIte, true_iff]
      exact ⟨i, le_rfl, by omega, hp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨k, hk1, hk2, hpk⟩; exact ⟨k, by omega, by omega, hpk⟩
      · rintro ⟨k, hk1, hk2, hpk⟩
        have hne : k ≠ i := fun h => by subst h; rw [hp] at hpk; cases hpk
        exact ⟨k, by omega, by omega, hpk⟩

theorem anyIdx_iff (n : Nat) (p : Nat → Bool) :
    anyIdx n p = true ↔ ∃ k < n, p k = true := by
  rw [anyIdx, anyIdxAux_iff]
  constructor
  · rintro ⟨k, _, hk, hp⟩; exact ⟨k, by omega, hp⟩
  · rintro ⟨k, hk, hp⟩; exact ⟨k, Nat.zero_le _, by omega, hp⟩

/-- Exact feasibility test for placing `e` pure-shell pocket tips across `a`
sector steps using allowed `C4` (`+1`) and `C6` (`+2`) pocket blocks. -/
def eFeasibleOnSector (e a : Nat) (allowC4 allowC6 : Bool) : Bool :=
  let maxN6 := if allowC6 then e / 2 else 0
  anyIdx (maxN6 + 1) fun n6 =>
    let rem := e - 2 * n6
    (rem == 0 || allowC4) && n6 + rem ≤ a

/-- Exact `z_mode = 1` two-sector bucket feasibility predicate matching the
native kernel bucket enumerator bit-for-bit. -/
def bucketFeasibleE (a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Bool :=
  anyIdx (eTot + 1) fun e0 =>
    let e1v := eTot - e0
    eFeasibleOnSector e0 a0 allowC4 allowC6 &&
    eFeasibleOnSector e1v a1 allowC4 allowC6 &&
    (let hi0 := (a0 - 1) * gMaxCore + e0 * gMaxTip
     let hi1 := (a1 - 1) * gMaxCore + e1v * gMaxTip
     L0 ≤ hi0 && L1 ≤ hi1 &&
     (gMinMax == 0 || gX ≥ gMinMax || gY ≥ gMinMax ||
      (a0 ≥ 2 && L0 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (a1 ≥ 2 && L1 ≥ gMinMax && gMaxCore ≥ gMinMax) ||
      (e0 ≥ 1 && L0 ≥ gMinMax && gMaxTip ≥ gMinMax) ||
      (e1v ≥ 1 && L1 ≥ gMinMax && gMaxTip ≥ gMinMax)))

def enumL0Loop (a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Nat → Nat → Array D2Bucket → Array D2Bucket
  | 0, _, acc => acc
  | steps + 1, L0, acc =>
      let L1 := rem - L0
      let acc' :=
        if a0 == a1 && gX == gY && L0 > L1 then acc
        else if bucketFeasibleE a0 a1 L0 L1 gX gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 then
          acc.push ⟨a0, a1, L0, L1, gX, gY⟩
        else acc
      enumL0Loop a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps (L0 + 1) acc'

def enumGYLoop (a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Nat → Nat → Array D2Bucket → Array D2Bucket
  | 0, _, acc => acc
  | steps + 1, gY, acc =>
      let acc' :=
        if (gX > gY && a0 == a1) || gX + gY > B0 then acc
        else
          let rem := B0 - gX - gY
          enumL0Loop a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (rem + 1) 0 acc
      enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps (gY + 1) acc'

def enumGXLoop (a0 a1 B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Nat → Nat → Array D2Bucket → Array D2Bucket
  | 0, _, acc => acc
  | steps + 1, gX, acc =>
      let acc' := enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 (gMaxCore + 1) 0 acc
      enumGXLoop a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps (gX + 1) acc'

def enumAPairsLoop (aPairs : Array (Nat × Nat)) (B0 kTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) : Nat → Nat → Array D2Bucket → Option (Array D2Bucket)
  | 0, _, acc => some acc
  | steps + 1, i, acc =>
      if h : i < aPairs.size then
        let (a0, a1) := aPairs[i]
        if kTot < a0 + a1 then none
        else
          let acc' := enumGXLoop a0 a1 B0 (kTot - a0 - a1) gMaxCore gMaxTip gMinMax allowC4 allowC6
            (gMaxCore + 1) 0 acc
          enumAPairsLoop aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps (i + 1) acc'
      else some acc

/-- Exact `z_mode = 1` canonical two-deep bucket enumerator (`zMode != 1` rejected),
structurally recursive on `Nat` for native kernel reduction (`decide +kernel`). -/
def enumerateD2Buckets (aPairs : Array (Nat × Nat)) (N B : Nat)
    (gMaxCore gMaxTip gMinMax : Nat) (allowC4 allowC6 : Bool) (e1Flag zMode : Nat) :
    Option (Array D2Bucket) :=
  if zMode != 1 || e1Flag > 1 || B < e1Flag || N < B + 2 then none
  else enumAPairsLoop aPairs (B - e1Flag) (N - B - 2) gMaxCore gMaxTip gMinMax allowC4 allowC6
    aPairs.size 0 #[]

/-- Exact arithmetic characterization of `eFeasibleOnSector`. -/
theorem eFeasibleOnSector_iff (e a : Nat) (allowC4 allowC6 : Bool) :
    eFeasibleOnSector e a allowC4 allowC6 = true ↔
      ∃ n6 n4 : Nat, 2 * n6 + n4 = e ∧ n6 + n4 ≤ a ∧
        (0 < n6 → allowC6 = true) ∧ (0 < n4 → allowC4 = true) := by
  unfold eFeasibleOnSector
  rw [anyIdx_iff]
  constructor
  · rintro ⟨n6, hn6, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    have h2n6 : 2 * n6 ≤ e := by
      cases hc6 : allowC6 <;> rw [hc6] at hn6 <;> simp at hn6 <;> omega
    refine ⟨n6, e - 2 * n6, by omega, hcond.2, ?_, ?_⟩
    · intro hpos
      cases hc6 : allowC6
      · rw [hc6] at hn6; simp at hn6; omega
      · rfl
    · intro hpos
      rcases hcond.1 with h0 | hc4
      · omega
      · exact hc4
  · rintro ⟨n6, n4, hsum, hle, hc6, hc4⟩
    have hn6_lt : n6 < (if allowC6 then e / 2 else 0) + 1 := by
      by_cases h0 : n6 = 0
      · omega
      · have htrue : allowC6 = true := hc6 (by omega)
        simp [htrue]; omega
    refine ⟨n6, hn6_lt, ?_⟩
    have hrem : e - 2 * n6 = n4 := by omega
    simp only [hrem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨?_, hle⟩
    by_cases h40 : n4 = 0
    · exact Or.inl h40
    · exact Or.inr (hc4 (by omega))

/-- Any concrete list of `a` sector block kinds allowed by `(allowC4, allowC6)`
with total pocket count `e` certifies `eFeasibleOnSector e a allowC4 allowC6 = true`. -/
theorem eFeasibleOnSector_of_blockList (ks : List D2BlockKind) (allowC4 allowC6 : Bool)
    (hallow : ∀ k ∈ ks, match k with
      | .c2 => True
      | .c4 => allowC4 = true
      | .c6 _ => allowC6 = true) :
    eFeasibleOnSector (ks.map blockEarDelta).sum ks.length allowC4 allowC6 = true := by
  rw [eFeasibleOnSector_iff]
  induction ks with
  | nil =>
    exact ⟨0, 0, rfl, le_rfl, fun h => by omega, fun h => by omega⟩
  | cons hd tl ih =>
    obtain ⟨n6, n4, hsum, hle, hc6, hc4⟩ :=
      ih (fun k hk => hallow k (List.mem_cons_of_mem _ hk))
    have hhd := hallow hd List.mem_cons_self
    cases hd with
    | c2 =>
      refine ⟨n6, n4, ?_, by simp; omega, hc6, hc4⟩
      simp [blockEarDelta, hsum]
    | c4 =>
      refine ⟨n6, n4 + 1, ?_, by simp; omega, hc6, fun _ => hhd⟩
      simp [blockEarDelta]; omega
    | c6 _ =>
      refine ⟨n6 + 1, n4, ?_, by simp; omega, fun _ => hhd, hc4⟩
      simp [blockEarDelta]; omega

/-- `bucketFeasibleE` is invariant under `mirrorAxis` (swapping sectors `0 ↔ 1`). -/
theorem bucketFeasibleE_mirrorAxis {b : D2Bucket} {eTot gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (h : bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY eTot gMaxCore gMaxTip gMinMax
      allowC4 allowC6 = true) :
    bucketFeasibleE b.mirrorAxis.a0 b.mirrorAxis.a1 b.mirrorAxis.L0 b.mirrorAxis.L1
      b.mirrorAxis.gX b.mirrorAxis.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  dsimp only [D2Bucket.mirrorAxis] at h ⊢
  unfold bucketFeasibleE at h ⊢
  rw [anyIdx_iff] at h ⊢
  obtain ⟨e0, he0, hcond⟩ := h
  refine ⟨eTot - e0, by omega, ?_⟩
  have he0_eq : eTot - (eTot - e0) = e0 := by omega
  dsimp only at hcond ⊢
  rw [he0_eq]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond ⊢
  obtain ⟨⟨hf0, hf1⟩, ⟨hL0, hL1⟩, hmin⟩ := hcond
  refine ⟨⟨hf1, hf0⟩, ⟨hL1, hL0⟩, ?_⟩
  rcases hmin with (((((h0 | hx) | hy) | ha0) | ha1) | he0') | he1'
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy))))
  · exact Or.inl (Or.inl (Or.inr ha0))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ha1)))
  · exact Or.inr he0'
  · exact Or.inl (Or.inr he1')

/-- `bucketFeasibleE` is invariant under `mirrorPorts` (swapping `gX ↔ gY`). -/
theorem bucketFeasibleE_mirrorPorts {b : D2Bucket} {eTot gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (h : bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY eTot gMaxCore gMaxTip gMinMax
      allowC4 allowC6 = true) :
    bucketFeasibleE b.mirrorPorts.a0 b.mirrorPorts.a1 b.mirrorPorts.L0 b.mirrorPorts.L1
      b.mirrorPorts.gX b.mirrorPorts.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  dsimp only [D2Bucket.mirrorPorts] at h ⊢
  unfold bucketFeasibleE at h ⊢
  rw [anyIdx_iff] at h ⊢
  obtain ⟨e0, he0, hcond⟩ := h
  refine ⟨e0, he0, ?_⟩
  dsimp only at hcond ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond ⊢
  obtain ⟨⟨hf0, hf1⟩, ⟨hL0, hL1⟩, hmin⟩ := hcond
  refine ⟨⟨hf0, hf1⟩, ⟨hL0, hL1⟩, ?_⟩
  rcases hmin with (((((h0 | hx) | hy) | ha0) | ha1) | he0') | he1'
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ha0)))
  · exact Or.inl (Or.inl (Or.inr ha1))
  · exact Or.inl (Or.inr he0')
  · exact Or.inr he1'

/-- `bucketFeasibleE` is invariant under `mirrorSwap` (`mirrorAxis ∘ mirrorPorts`). -/
theorem bucketFeasibleE_mirrorSwap {b : D2Bucket} {eTot gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (h : bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY eTot gMaxCore gMaxTip gMinMax
      allowC4 allowC6 = true) :
    bucketFeasibleE b.mirrorSwap.a0 b.mirrorSwap.a1 b.mirrorSwap.L0 b.mirrorSwap.L1
      b.mirrorSwap.gX b.mirrorSwap.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  have h1 : b.mirrorSwap = b.mirrorAxis.mirrorPorts := by cases b; rfl
  rw [h1]
  exact bucketFeasibleE_mirrorPorts (bucketFeasibleE_mirrorAxis h)

/-- Explicit dihedral orbit decomposition of `b.canonicalize`. -/
theorem canonicalize_orbit (b : D2Bucket) :
    b.canonicalize = b ∨
    b.canonicalize = b.mirrorAxis ∨
    b.canonicalize = b.mirrorPorts ∨
    b.canonicalize = b.mirrorSwap := by
  rcases b with ⟨a0, a1, L0, L1, gX, gY⟩
  unfold D2Bucket.canonicalize D2Bucket.mirrorAxis D2Bucket.mirrorPorts D2Bucket.mirrorSwap
  dsimp only
  split_ifs <;> simp

/-- `bucketFeasibleE` is invariant under canonicalization `b ↦ b.canonicalize`. -/
theorem bucketFeasibleE_canonicalize {b : D2Bucket} {eTot gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (h : bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY eTot gMaxCore gMaxTip gMinMax
      allowC4 allowC6 = true) :
    bucketFeasibleE b.canonicalize.a0 b.canonicalize.a1 b.canonicalize.L0 b.canonicalize.L1
      b.canonicalize.gX b.canonicalize.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  rcases canonicalize_orbit b with heq | heq | heq | heq <;> rw [heq]
  · exact h
  · exact bucketFeasibleE_mirrorAxis h
  · exact bucketFeasibleE_mirrorPorts h
  · exact bucketFeasibleE_mirrorSwap h

/-- Canonicalization preserves `a0 + a1`, `L0 + L1 + gX + gY`, and `max gX gY ≤ gMaxCore`. -/
theorem canonicalize_preserves_invariants (b : D2Bucket) :
    b.canonicalize.a0 + b.canonicalize.a1 = b.a0 + b.a1 ∧
    b.canonicalize.L0 + b.canonicalize.L1 + b.canonicalize.gX + b.canonicalize.gY =
      b.L0 + b.L1 + b.gX + b.gY ∧
    max b.canonicalize.gX b.canonicalize.gY = max b.gX b.gY := by
  rcases canonicalize_orbit b with heq | heq | heq | heq <;> rw [heq]
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨by simp [D2Bucket.mirrorAxis]; omega, by simp [D2Bucket.mirrorAxis]; omega, rfl⟩
  · refine ⟨rfl, by simp [D2Bucket.mirrorPorts]; omega, by simp [D2Bucket.mirrorPorts, max_comm]⟩
  · refine ⟨by simp [D2Bucket.mirrorSwap]; omega, by simp [D2Bucket.mirrorSwap]; omega,
      by simp [D2Bucket.mirrorSwap, max_comm]⟩

/-! ### Loop-by-Loop Completeness & Soundness of `enumerateD2Buckets` -/

private theorem mem_toList_push {α : Type*} (arr : Array α) (x y : α) :
    y ∈ (arr.push x).toList ↔ y ∈ arr.toList ∨ y = x := by
  simp [Array.toList_push]

private theorem enumL0Loop_mem_iff
    (a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (b : D2Bucket) :
    ∀ steps L0Start acc,
      b ∈ (enumL0Loop a0 a1 gX gY rem eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps L0Start acc).toList ↔
        b ∈ acc.toList ∨
        (b.a0 = a0 ∧ b.a1 = a1 ∧ b.gX = gX ∧ b.gY = gY ∧
         L0Start ≤ b.L0 ∧ b.L0 < L0Start + steps ∧ b.L1 = rem - b.L0 ∧
         ¬ (a0 = a1 ∧ gX = gY ∧ b.L0 > b.L1) ∧
         bucketFeasibleE a0 a1 b.L0 b.L1 gX gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true) := by
  intro steps
  induction steps with
  | zero =>
    intro L0Start acc
    simp only [enumL0Loop]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, _, _, _, hlo, hhi, _⟩)
      · exact h
      · omega
  | succ s ih =>
    intro L0Start acc
    simp only [enumL0Loop]
    rw [ih]
    constructor
    · rintro (hacc | hnew)
      · cases hskip : (a0 == a1 && gX == gY && decide (L0Start > rem - L0Start)) with
        | true =>
          simp only [hskip, ↓reduceIte] at hacc
          exact Or.inl hacc
        | false =>
          simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hacc
          cases hfeas : bucketFeasibleE a0 a1 L0Start (rem - L0Start) gX gY eTot gMaxCore gMaxTip gMinMax
              allowC4 allowC6 with
          | true =>
            simp only [hfeas, ↓reduceIte, mem_toList_push] at hacc
            rcases hacc with h0 | rfl
            · exact Or.inl h0
            · right
              refine ⟨rfl, rfl, rfl, rfl, le_rfl, by dsimp only; omega, rfl, ?_, hfeas⟩
              intro hbad
              have ht : (a0 == a1 && gX == gY && decide (L0Start > rem - L0Start)) = true := by
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                exact ⟨⟨hbad.1, hbad.2.1⟩, hbad.2.2⟩
              rw [ht] at hskip; cases hskip
          | false =>
            simp only [hfeas, Bool.false_eq_true, ↓reduceIte] at hacc
            exact Or.inl hacc
      · right
        exact ⟨hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1, by omega, by omega,
          hnew.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.2⟩
    · rintro (hacc | ⟨ha0, ha1, hgX, hgY, hlo, hhi, hL1, hnskip, hfeas⟩)
      · left
        cases (a0 == a1 && gX == gY && decide (L0Start > rem - L0Start)) with
        | true => simpa using hacc
        | false =>
          cases bucketFeasibleE a0 a1 L0Start (rem - L0Start) gX gY eTot gMaxCore gMaxTip gMinMax
              allowC4 allowC6 with
          | true => simpa [mem_toList_push] using Or.inl hacc
          | false => simpa using hacc
      · by_cases heq : b.L0 = L0Start
        · left
          have hskipF : (a0 == a1 && gX == gY && decide (L0Start > rem - L0Start)) = false := by
            cases hc : (a0 == a1 && gX == gY && decide (L0Start > rem - L0Start)) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              exact (hnskip ⟨hc.1.1, hc.1.2, by rw [heq, hL1, heq]; exact hc.2⟩).elim
          have hbEq : b = ⟨a0, a1, L0Start, rem - L0Start, gX, gY⟩ := by
            rcases b with ⟨ba0, ba1, bL0, bL1, bgX, bgY⟩
            dsimp only at ha0 ha1 hgX hgY hL1 heq
            subst ha0 ha1 hgX hgY heq hL1; rfl
          have hfeas' : bucketFeasibleE a0 a1 L0Start (rem - L0Start) gX gY eTot gMaxCore gMaxTip gMinMax
              allowC4 allowC6 = true := by rw [← heq, ← hL1]; exact hfeas
          simp only [hskipF, Bool.false_eq_true, ↓reduceIte, hfeas', mem_toList_push]
          exact Or.inr hbEq
        · right
          exact ⟨ha0, ha1, hgX, hgY, by omega, by omega, hL1, hnskip, hfeas⟩

private theorem enumGYLoop_mem_iff
    (a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (b : D2Bucket) :
    ∀ steps gYStart acc,
      b ∈ (enumGYLoop a0 a1 gX B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps gYStart acc).toList ↔
        b ∈ acc.toList ∨
        (b.a0 = a0 ∧ b.a1 = a1 ∧ b.gX = gX ∧
         gYStart ≤ b.gY ∧ b.gY < gYStart + steps ∧
         ¬ (gX > b.gY ∧ a0 = a1) ∧ gX + b.gY ≤ B0 ∧
         b.L0 + b.L1 + gX + b.gY = B0 ∧
         ¬ (a0 = a1 ∧ gX = b.gY ∧ b.L0 > b.L1) ∧
         bucketFeasibleE a0 a1 b.L0 b.L1 gX b.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true) := by
  intro steps
  induction steps with
  | zero =>
    intro gYStart acc
    simp only [enumGYLoop]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, _, _, hlo, hhi, _⟩)
      · exact h
      · omega
  | succ s ih =>
    intro gYStart acc
    simp only [enumGYLoop]
    rw [ih]
    constructor
    · rintro (hacc | hnew)
      · cases hskip : ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) with
        | true =>
          simp only [hskip, ↓reduceIte] at hacc
          exact Or.inl hacc
        | false =>
          simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hacc
          rw [enumL0Loop_mem_iff] at hacc
          rcases hacc with h0 | ⟨ha0, ha1, hgX, hgY, _, hL0lt, hL1eq, hns2, hfeas⟩
          · exact Or.inl h0
          · have hnot : ¬ (gX > gYStart ∧ a0 = a1) ∧ ¬ (gX + gYStart > B0) := by
              constructor
              · rintro ⟨h1, h2⟩
                have ht : ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) = true := by
                  simp [h1, h2]
                rw [ht] at hskip; cases hskip
              · intro h3
                have ht : ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) = true := by
                  simp [h3]
                rw [ht] at hskip; cases hskip
            right
            refine ⟨ha0, ha1, hgX, by omega, by omega, ?_, by omega, by omega, ?_, ?_⟩
            · rw [hgY]; exact hnot.1
            · rw [hgY]; exact hns2
            · rw [hgY]; exact hfeas
      · right
        exact ⟨hnew.1, hnew.2.1, hnew.2.2.1, by omega, by omega, hnew.2.2.2.2.2.1,
          hnew.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.2.1,
          hnew.2.2.2.2.2.2.2.2.2⟩
    · rintro (hacc | ⟨ha0, ha1, hgX, hlo, hhi, hns1, hsumB, htot, hns2, hfeas⟩)
      · left
        cases ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) with
        | true => simpa using hacc
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [enumL0Loop_mem_iff]
          exact Or.inl hacc
      · by_cases heq : b.gY = gYStart
        · left
          have hskipF : ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) = false := by
            cases hc : ((decide (gX > gYStart) && a0 == a1) || decide (gX + gYStart > B0)) with
            | false => rfl
            | true =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              rcases hc with ⟨h1, h2⟩ | h3
              · exact (hns1 ⟨heq ▸ h1, h2⟩).elim
              · omega
          simp only [hskipF, Bool.false_eq_true, ↓reduceIte]
          rw [enumL0Loop_mem_iff]
          right
          refine ⟨ha0, ha1, hgX, heq, Nat.zero_le _, by omega, by omega, ?_, ?_⟩
          · rw [← heq]; exact hns2
          · rw [← heq]; exact hfeas
        · right
          exact ⟨ha0, ha1, hgX, by omega, by omega, hns1, hsumB, htot, hns2, hfeas⟩

private theorem enumGXLoop_mem_iff
    (a0 a1 B0 eTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) (b : D2Bucket) :
    ∀ steps gXStart acc,
      b ∈ (enumGXLoop a0 a1 B0 eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps gXStart acc).toList ↔
        b ∈ acc.toList ∨
        (b.a0 = a0 ∧ b.a1 = a1 ∧
         gXStart ≤ b.gX ∧ b.gX < gXStart + steps ∧ b.gY ≤ gMaxCore ∧
         ¬ (b.gX > b.gY ∧ a0 = a1) ∧
         b.L0 + b.L1 + b.gX + b.gY = B0 ∧
         ¬ (a0 = a1 ∧ b.gX = b.gY ∧ b.L0 > b.L1) ∧
         bucketFeasibleE a0 a1 b.L0 b.L1 b.gX b.gY eTot gMaxCore gMaxTip gMinMax allowC4 allowC6 = true) := by
  intro steps
  induction steps with
  | zero =>
    intro gXStart acc
    simp only [enumGXLoop]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, _, hlo, hhi, _⟩)
      · exact h
      · omega
  | succ s ih =>
    intro gXStart acc
    simp only [enumGXLoop]
    rw [ih]
    constructor
    · rintro (hacc | hnew)
      · rw [enumGYLoop_mem_iff] at hacc
        rcases hacc with h0 | ⟨ha0, ha1, hgX, _, hgYlt, hns1, _, htot, hns2, hfeas⟩
        · exact Or.inl h0
        · right
          refine ⟨ha0, ha1, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hgX]; exact hns1
          · rw [hgX]; exact htot
          · rw [hgX]; exact hns2
          · rw [hgX]; exact hfeas
      · right
        exact ⟨hnew.1, hnew.2.1, by omega, by omega, hnew.2.2.2.2.1, hnew.2.2.2.2.2.1,
          hnew.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.1, hnew.2.2.2.2.2.2.2.2⟩
    · rintro (hacc | ⟨ha0, ha1, hlo, hhi, hgYle, hns1, htot, hns2, hfeas⟩)
      · left; rw [enumGYLoop_mem_iff]; exact Or.inl hacc
      · by_cases heq : b.gX = gXStart
        · left
          rw [enumGYLoop_mem_iff]
          right
          refine ⟨ha0, ha1, heq, Nat.zero_le _, by omega, ?_, by omega, ?_, ?_, ?_⟩
          · rw [← heq]; exact hns1
          · rw [← heq]; exact htot
          · rw [← heq]; exact hns2
          · rw [← heq]; exact hfeas
        · right
          exact ⟨ha0, ha1, by omega, by omega, hgYle, hns1, htot, hns2, hfeas⟩

private theorem enumAPairsLoop_spec
    (aPairs : Array (Nat × Nat)) (B0 kTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) :
    ∀ steps i acc,
      i + steps = aPairs.size →
      (∀ j, i ≤ j → (hj : j < aPairs.size) → aPairs[j].1 + aPairs[j].2 ≤ kTot) →
      ∃ out : Array D2Bucket,
        enumAPairsLoop aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps i acc = some out ∧
        ∀ b : D2Bucket, b ∈ out.toList ↔
          b ∈ acc.toList ∨
          ∃ j, i ≤ j ∧ ∃ (hj : j < aPairs.size),
            b.a0 = aPairs[j].1 ∧ b.a1 = aPairs[j].2 ∧
            b.gX ≤ gMaxCore ∧ b.gY ≤ gMaxCore ∧
            ¬ (b.gX > b.gY ∧ b.a0 = b.a1) ∧
            b.L0 + b.L1 + b.gX + b.gY = B0 ∧
            ¬ (b.a0 = b.a1 ∧ b.gX = b.gY ∧ b.L0 > b.L1) ∧
            bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY (kTot - b.a0 - b.a1)
              gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  intro steps
  induction steps with
  | zero =>
    intro i acc his _
    refine ⟨acc, rfl, fun b => ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj1, hj2, _⟩)
      · exact h
      · omega
  | succ s ih =>
    intro i acc his hbound
    have hlt : i < aPairs.size := by omega
    have hle : aPairs[i].1 + aPairs[i].2 ≤ kTot := hbound i le_rfl hlt
    have hnot : ¬ (kTot < aPairs[i].1 + aPairs[i].2) := by omega
    let acc1 := enumGXLoop aPairs[i].1 aPairs[i].2 B0 (kTot - aPairs[i].1 - aPairs[i].2)
      gMaxCore gMaxTip gMinMax allowC4 allowC6 (gMaxCore + 1) 0 acc
    obtain ⟨out, hout, hiff⟩ := ih (i + 1) acc1 (by omega) (fun j hj hjl => hbound j (by omega) hjl)
    refine ⟨out, ?_, fun b => ?_⟩
    · simp only [enumAPairsLoop, hlt, ↓reduceDIte, hnot, ↓reduceIte]
      exact hout
    · rw [hiff]
      dsimp only [acc1]
      rw [enumGXLoop_mem_iff]
      constructor
      · rintro ((hacc | ⟨ha0, ha1, _, hgXlt, hgY, hns1, htot, hns2, hfeas⟩) | ⟨j, hj1, hj2, rest⟩)
        · exact Or.inl hacc
        · right
          refine ⟨i, le_rfl, hlt, ha0, ha1, by omega, hgY, ?_, htot, ?_, ?_⟩
          · rw [ha0, ha1]; exact hns1
          · rw [ha0, ha1]; exact hns2
          · rw [ha0, ha1]; exact hfeas
        · right
          exact ⟨j, by omega, hj2, rest⟩
      · rintro (hacc | ⟨j, hj1, hj2, ha0, ha1, hgX, hgY, hns1, htot, hns2, hfeas⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases heq : j = i
          · subst heq
            left; right
            refine ⟨ha0, ha1, Nat.zero_le _, by omega, hgY, ?_, htot, ?_, ?_⟩
            · rw [← ha0, ← ha1]; exact hns1
            · rw [← ha0, ← ha1]; exact hns2
            · rw [← ha0, ← ha1]; exact hfeas
          · right
            exact ⟨j, by omega, hj2, ha0, ha1, hgX, hgY, hns1, htot, hns2, hfeas⟩

private theorem enumAPairsLoop_some_bound
    (aPairs : Array (Nat × Nat)) (B0 kTot gMaxCore gMaxTip gMinMax : Nat)
    (allowC4 allowC6 : Bool) :
    ∀ steps i acc out,
      i + steps = aPairs.size →
      enumAPairsLoop aPairs B0 kTot gMaxCore gMaxTip gMinMax allowC4 allowC6 steps i acc = some out →
      ∀ j, i ≤ j → (hj : j < aPairs.size) → aPairs[j].1 + aPairs[j].2 ≤ kTot := by
  intro steps
  induction steps with
  | zero =>
    intro i _ _ his _ j hj1 hj2; omega
  | succ s ih =>
    intro i acc out his hloop j hj1 hj2
    have hlt : i < aPairs.size := by omega
    simp only [enumAPairsLoop, hlt, ↓reduceDIte] at hloop
    by_cases hbad : kTot < aPairs[i].1 + aPairs[i].2
    · simp [hbad] at hloop
    · simp only [hbad, ↓reduceIte] at hloop
      by_cases heq : j = i
      · subst heq; omega
      · exact ih (i + 1) _ out (by omega) hloop j (by omega) hj2

/-- **Canonical Bucket Enumeration Completeness Theorem (`enumerateD2Buckets_complete`)**:
for any canonical bucket `b` (`b.isCanonical = true`) whose `(a0, a1)` lies in
`aPairs` and which satisfies the fan caps, active-boundary partition
`L0 + L1 + gX + gY = B - e1Flag`, and `bucketFeasibleE`, `enumerateD2Buckets`
succeeds and contains `b`. -/
theorem enumerateD2Buckets_complete
    {aPairs : Array (Nat × Nat)} {N B gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {e1Flag : Nat}
    (he1 : e1Flag ≤ 1) (hBe1 : e1Flag ≤ B) (hNB : B + 2 ≤ N)
    (hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ N - B - 2)
    {b : D2Bucket}
    (hPairMem : (b.a0, b.a1) ∈ aPairs.toList)
    (hCanon : b.isCanonical = true)
    (hgX : b.gX ≤ gMaxCore) (hgY : b.gY ≤ gMaxCore)
    (hOuter : b.L0 + b.L1 + b.gX + b.gY = B - e1Flag)
    (hFeas : bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY (N - B - 2 - b.a0 - b.a1)
      gMaxCore gMaxTip gMinMax allowC4 allowC6 = true) :
    ∃ bkts : Array D2Bucket,
      enumerateD2Buckets aPairs N B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag 1 = some bkts ∧
      b ∈ bkts.toList := by
  have hguard : ((1 != 1) || decide (e1Flag > 1) || decide (B < e1Flag) || decide (N < B + 2)) = false := by
    simp [Nat.not_lt.mpr he1, Nat.not_lt.mpr hBe1, Nat.not_lt.mpr hNB]
  have hbound : ∀ j, 0 ≤ j → (hj : j < aPairs.size) → aPairs[j].1 + aPairs[j].2 ≤ N - B - 2 := by
    intro j _ hj
    exact hPairsLe aPairs[j] (Array.getElem_mem_toList hj)
  obtain ⟨out, hout, hiff⟩ := enumAPairsLoop_spec aPairs (B - e1Flag) (N - B - 2)
    gMaxCore gMaxTip gMinMax allowC4 allowC6 aPairs.size 0 #[] (Nat.zero_add _) hbound
  refine ⟨out, ?_, ?_⟩
  · unfold enumerateD2Buckets
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    exact hout
  · rw [hiff]
    right
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hPairMem
    have hj' : j < aPairs.size := by simpa using hj
    have hget' : aPairs[j] = (b.a0, b.a1) := by simpa using hget
    unfold D2Bucket.isCanonical at hCanon
    rw [Bool.and_eq_true, Bool.and_eq_true] at hCanon
    refine ⟨j, Nat.zero_le _, hj', by rw [hget'], by rw [hget'], hgX, hgY, ?_, hOuter, ?_, hFeas⟩
    · rintro ⟨hgt, hae⟩
      have h2 := hCanon.1.2
      simp only [hae, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
      omega
    · rintro ⟨hae, hge, hgt⟩
      have h3 := hCanon.2
      have hcond : (b.a0 == b.a1 && b.gX == b.gY) = true := by simp [hae, hge]
      simp only [hcond, ↓reduceIte, decide_eq_true_eq] at h3
      omega

/-- **Soundness of `enumerateD2Buckets`**: every bucket emitted by
`enumerateD2Buckets` belongs to `aPairs`, satisfies the fan caps, outer
partition `L0 + L1 + gX + gY = B - e1Flag`, canonical ordering (when `aPairs`
satisfies `a0 ≤ a1`), and `bucketFeasibleE = true` (plus `a0 + a1 ≤ N - B - 2`
for every `(a0, a1) ∈ aPairs.toList`). -/
theorem enumerateD2Buckets_sound
    {aPairs : Array (Nat × Nat)} {N B gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {e1Flag zMode : Nat} {bkts : Array D2Bucket}
    (henum : enumerateD2Buckets aPairs N B gMaxCore gMaxTip gMinMax allowC4 allowC6 e1Flag zMode =
      some bkts) :
    zMode = 1 ∧ e1Flag ≤ 1 ∧ e1Flag ≤ B ∧ B + 2 ≤ N ∧
    (∀ p ∈ aPairs.toList, p.1 + p.2 ≤ N - B - 2) ∧
    ∀ b ∈ bkts.toList,
      (b.a0, b.a1) ∈ aPairs.toList ∧
      b.gX ≤ gMaxCore ∧ b.gY ≤ gMaxCore ∧
      b.L0 + b.L1 + b.gX + b.gY = B - e1Flag ∧
      (b.a0 ≤ b.a1 → b.isCanonical = true) ∧
      bucketFeasibleE b.a0 b.a1 b.L0 b.L1 b.gX b.gY (N - B - 2 - b.a0 - b.a1)
        gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  unfold enumerateD2Buckets at henum
  by_cases hbad : ((zMode != 1) || decide (e1Flag > 1) || decide (B < e1Flag) || decide (N < B + 2)) = true
  · simp [hbad] at henum
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at henum
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_not, not_lt] at hbad
    obtain ⟨⟨⟨hz1, he1⟩, hBe1⟩, hNB⟩ := hbad
    have hb0 := enumAPairsLoop_some_bound aPairs (B - e1Flag) (N - B - 2) gMaxCore gMaxTip gMinMax
      allowC4 allowC6 aPairs.size 0 #[] bkts (Nat.zero_add _) henum
    have hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ N - B - 2 := by
      intro p hp
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
      have hj' : j < aPairs.size := by simpa using hj
      have hget' : aPairs[j] = p := by simpa using hget
      have := hb0 j (Nat.zero_le _) hj'
      rwa [hget'] at this
    obtain ⟨out', hout', hiff⟩ := enumAPairsLoop_spec aPairs (B - e1Flag) (N - B - 2)
      gMaxCore gMaxTip gMinMax allowC4 allowC6 aPairs.size 0 #[] (Nat.zero_add _) hb0
    have heqOut : out' = bkts := Option.some.inj (hout'.symm.trans henum)
    subst heqOut
    refine ⟨hz1, he1, hBe1, hNB, hPairsLe, fun b hb => ?_⟩
    rw [hiff] at hb
    rcases hb with hnil | ⟨j, _, hj, ha0, ha1, hgX, hgY, hns1, htot, hns2, hfeas⟩
    · simp at hnil
    · refine ⟨?_, hgX, hgY, htot, ?_, hfeas⟩
      · have hm : aPairs[j] ∈ aPairs.toList := Array.getElem_mem_toList hj
        have hp : aPairs[j] = (b.a0, b.a1) := Prod.ext ha0.symm ha1.symm
        rwa [hp] at hm
      · intro hale
        unfold D2Bucket.isCanonical
        rw [Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨decide_eq_true hale, ?_⟩, ?_⟩
        · by_cases hae : b.a0 = b.a1
          · have hc1 : (b.a0 == b.a1) = true := beq_iff_eq.mpr hae
            simp only [hc1, ↓reduceIte, decide_eq_true_eq]
            by_contra hgt; exact hns1 ⟨by omega, hae⟩
          · have hc1 : (b.a0 == b.a1) = false := beq_false_of_ne hae
            simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        · by_cases hboth : b.a0 = b.a1 ∧ b.gX = b.gY
          · have hc2 : (b.a0 == b.a1 && b.gX == b.gY) = true := by simp [hboth.1, hboth.2]
            simp only [hc2, ↓reduceIte, decide_eq_true_eq]
            by_contra hgt; exact hns2 ⟨hboth.1, hboth.2, by omega⟩
          · have hc2 : (b.a0 == b.a1 && b.gX == b.gY) = false := by
              cases h1 : (b.a0 == b.a1) <;> cases h2 : (b.gX == b.gY) <;> simp_all
            simp only [hc2, Bool.false_eq_true, ↓reduceIte]

/-! ### Physical Sector-Pocket & Cut-Chord Layout to `enumerateD2Buckets` Membership -/

/-- Exact region hosting the single excised `OOO` outer-ear cut chord when `e1 = 1`. -/
inductive D2CutRegion where
  | sec0
  | sec1
  | portX
  | portY
  deriving DecidableEq, Repr

/-- Concrete physical sector-pocket and `e1` cut-chord layout attached to
`S: TwoDeepSectorData D bridge`:
partitions `pureShellSites D` into sector-0 pockets (`pockets0`) and sector-1
pockets (`pockets1`) matching the sector step block kinds (`C2`/`C4`/`C6`), and
tracks the optional single `OOO` ear (`e1Flag = true → |oooBoundaryEdges D| = 2`). -/
structure PhysicalD2SectorLayout {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (bridge : TwoDeepBridge D) (S : TwoDeepSectorData D bridge) where
  pockets0 : Finset (Fin D.m)
  pockets1 : Finset (Fin D.m)
  pockets_disj : Disjoint pockets0 pockets1
  pockets_union : pockets0 ∪ pockets1 = pureShellSites D
  blockKind0 : Fin S.a0 → D2BlockKind
  blockKind1 : Fin S.a1 → D2BlockKind
  ears0_eq : ((List.finRange S.a0).map fun r => blockEarDelta (blockKind0 r)).sum = pockets0.card
  ears1_eq : ((List.finRange S.a1).map fun r => blockEarDelta (blockKind1 r)).sum = pockets1.card
  e1Flag : Bool
  cutRegion : Option D2CutRegion
  cut_iff : e1Flag = true ↔ cutRegion.isSome = true
  ooo_card : (oooBoundaryEdges D).card = if e1Flag then 2 else 0

namespace PhysicalD2SectorLayout

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
  {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge}

/-- Effective port `X` outer-boundary count (including `+1` if the `e1` cut lands at `pX`). -/
noncomputable def gXEff (L : PhysicalD2SectorLayout D bridge S) : Nat :=
  fanDegree D bridge.pX + if L.cutRegion = some .portX then 1 else 0

/-- Effective port `Y` outer-boundary count (including `+1` if the `e1` cut lands at `pY`). -/
noncomputable def gYEff (L : PhysicalD2SectorLayout D bridge S) : Nat :=
  fanDegree D bridge.pY + if L.cutRegion = some .portY then 1 else 0

/-- Effective sector-0 outer-boundary count `L0`. -/
noncomputable def L0 (L : PhysicalD2SectorLayout D bridge S) : Nat :=
  (∑ s ∈ S.internalCore0, fanDegree D s) +
  (∑ s ∈ L.pockets0, fanDegree D s) +
  if L.cutRegion = some .sec0 then 1 else 0

/-- Effective sector-1 outer-boundary count `L1`. -/
noncomputable def L1 (L : PhysicalD2SectorLayout D bridge S) : Nat :=
  (∑ s ∈ S.internalCore1, fanDegree D s) +
  (∑ s ∈ L.pockets1, fanDegree D s) +
  if L.cutRegion = some .sec1 then 1 else 0

/-- Physical `TwoDeepSectorDP.D2Bucket` extracted from `L`. -/
noncomputable def toBucket (L : PhysicalD2SectorLayout D bridge S) : D2Bucket where
  a0 := S.a0
  a1 := S.a1
  L0 := L.L0
  L1 := L.L1
  gX := L.gXEff
  gY := L.gYEff

/-- Exact outer-boundary conservation `L0 + L1 + gXEff + gYEff = D.B - e1Flag`
proved directly from `fanDegree_sum_add_ooo_eq_B` and `TwoDeepSectorData.shellSites_eq_union`. -/
theorem outer_sum_eq_B0 (L : PhysicalD2SectorLayout D bridge S) :
    L.L0 + L.L1 + L.gXEff + L.gYEff = D.B - (if L.e1Flag then 1 else 0) := by
  have hfan := fanDegree_sum_add_ooo_eq_B D
  have ⟨hun, hdisjDP⟩ := S.shellSites_eq_union
  rw [← S.deepShellSites_eq_union] at hun
  have hd0 := S.ports_disjoint_internalCore0
  have hd1 := Finset.disjoint_union_left.mpr
    ⟨S.ports_disjoint_internalCore1, S.internalCore0_disjoint_internalCore1⟩
  have hsum_shell : (∑ s ∈ ShellSites D, fanDegree D s) =
      fanDegree D bridge.pX + fanDegree D bridge.pY +
      (∑ s ∈ S.internalCore0, fanDegree D s) +
      (∑ s ∈ S.internalCore1, fanDegree D s) +
      (∑ s ∈ L.pockets0, fanDegree D s) +
      (∑ s ∈ L.pockets1, fanDegree D s) := by
    rw [hun, Finset.sum_union hdisjDP, S.deepShellSites_eq_union,
      Finset.sum_union hd1, Finset.sum_union hd0,
      Finset.sum_pair bridge.pX_ne_pY, ← L.pockets_union,
      Finset.sum_union L.pockets_disj]
    omega
  have hcut_sum :
      (if L.cutRegion = some .sec0 then 1 else 0) +
      (if L.cutRegion = some .sec1 then 1 else 0) +
      (if L.cutRegion = some .portX then 1 else 0) +
      (if L.cutRegion = some .portY then 1 else 0) =
      if L.e1Flag then 1 else 0 := by
    cases hr : L.cutRegion with
    | none =>
      have hf : L.e1Flag = false := by
        cases hb : L.e1Flag with
        | false => rfl
        | true =>
          have := L.cut_iff.mp hb
          simp [hr] at this
      simp [hf]
    | some reg =>
      have ht : L.e1Flag = true := L.cut_iff.mpr (by simp [hr])
      cases reg <;> simp [ht]
  unfold L0 L1 gXEff gYEff
  have hooo := L.ooo_card
  cases he1 : L.e1Flag <;> simp only [he1, ↓reduceIte, Bool.false_eq_true] at hcut_sum hooo ⊢ <;> omega

/-- Exact bucket feasibility `bucketFeasibleE = true` for `L.toBucket` directly
from per-site effective fan bounds on `D`. -/
theorem bucketFeasibleE_of_layout (L : PhysicalD2SectorLayout D bridge S)
    {gMaxCore gMaxTip gMinMax : Nat} {allowC4 allowC6 : Bool}
    (hAllow0 : ∀ r : Fin S.a0, match L.blockKind0 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true)
    (hAllow1 : ∀ r : Fin S.a1, match L.blockKind1 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true)
    (hL0Hi : L.L0 ≤ (S.a0 - 1) * gMaxCore + L.pockets0.card * gMaxTip)
    (hL1Hi : L.L1 ≤ (S.a1 - 1) * gMaxCore + L.pockets1.card * gMaxTip)
    (hMinMax : gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip)) :
    bucketFeasibleE L.toBucket.a0 L.toBucket.a1 L.toBucket.L0 L.toBucket.L1
      L.toBucket.gX L.toBucket.gY (shellCount D - S.a0 - S.a1)
      gMaxCore gMaxTip gMinMax allowC4 allowC6 = true := by
  have heTot : shellCount D - S.a0 - S.a1 = L.pockets0.card + L.pockets1.card := by
    have h1 := S.shellCount_eq_core_add_pure
    have h2 : (pureShellSites D).card = L.pockets0.card + L.pockets1.card := by
      rw [← L.pockets_union, Finset.card_union_of_disjoint L.pockets_disj]
    omega
  have hf0 : eFeasibleOnSector L.pockets0.card S.a0 allowC4 allowC6 = true := by
    have h := eFeasibleOnSector_of_blockList ((List.finRange S.a0).map L.blockKind0) allowC4 allowC6
      (fun k hk => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
        exact hAllow0 r)
    rw [List.map_map, List.length_map, List.length_finRange] at h
    simpa [Function.comp_def, L.ears0_eq] using h
  have hf1 : eFeasibleOnSector L.pockets1.card S.a1 allowC4 allowC6 = true := by
    have h := eFeasibleOnSector_of_blockList ((List.finRange S.a1).map L.blockKind1) allowC4 allowC6
      (fun k hk => by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
        exact hAllow1 r)
    rw [List.map_map, List.length_map, List.length_finRange] at h
    simpa [Function.comp_def, L.ears1_eq] using h
  unfold bucketFeasibleE toBucket
  dsimp only
  rw [anyIdx_iff]
  refine ⟨L.pockets0.card, by omega, ?_⟩
  have hsub : shellCount D - S.a0 - S.a1 - L.pockets0.card = L.pockets1.card := by omega
  rw [hsub]
  simp only [hf0, hf1, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨⟨hL0Hi, hL1Hi⟩, ?_⟩
  rcases hMinMax with h | h | h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
  · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)
  · exact Or.inr ⟨⟨h1, h2⟩, h3⟩

/-- **Canonical Physical Bucket Membership in `enumerateD2Buckets`**:
on ANY `d = 2` residual cover `D` with `TwoDeepBridge D` and
`PhysicalD2SectorLayout`, the canonicalized bucket `L.toBucket.canonicalize`
unconditionally belongs to `enumerateD2Buckets`. -/
theorem canonicalBucket_mem_enumerateD2Buckets {D : RadialStrictVoronoiCover 30 radius}
    (hReg : RegimeD2 D) {bridge : TwoDeepBridge D} {S : TwoDeepSectorData D bridge}
    (L : PhysicalD2SectorLayout D bridge S)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool}
    (hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2)
    (hPairMem : (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ aPairs.toList)
    (hgX : L.gXEff ≤ gMaxCore) (hgY : L.gYEff ≤ gMaxCore)
    (hAllow0 : ∀ r : Fin S.a0, match L.blockKind0 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true)
    (hAllow1 : ∀ r : Fin S.a1, match L.blockKind1 r with
      | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true)
    (hL0Hi : L.L0 ≤ (S.a0 - 1) * gMaxCore + L.pockets0.card * gMaxTip)
    (hL1Hi : L.L1 ≤ (S.a1 - 1) * gMaxCore + L.pockets1.card * gMaxTip)
    (hMinMax : gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
      (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
      (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
      (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
      (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip)) :
    ∃ bkts : Array D2Bucket,
      enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
        (if L.e1Flag then 1 else 0) 1 = some bkts ∧
      L.toBucket.canonicalize ∈ bkts.toList := by
  have hK : shellCount D = 30 - D.B - 2 := by have := hReg.2.2.2; omega
  have hinv := canonicalize_preserves_invariants L.toBucket
  have hBge : (if L.e1Flag then 1 else 0) ≤ D.B := by
    have h7 := DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction.seven_le_boundary D
    split_ifs <;> omega
  have hfeas0 := L.bucketFeasibleE_of_layout hAllow0 hAllow1 hL0Hi hL1Hi hMinMax
  have hfeasC := bucketFeasibleE_canonicalize hfeas0
  have heTotEq : 30 - D.B - 2 - L.toBucket.canonicalize.a0 - L.toBucket.canonicalize.a1 =
      shellCount D - S.a0 - S.a1 := by
    have hsumA : L.toBucket.canonicalize.a0 + L.toBucket.canonicalize.a1 = S.a0 + S.a1 := hinv.1
    omega
  rw [← heTotEq] at hfeasC
  have hgMaxC : max L.toBucket.canonicalize.gX L.toBucket.canonicalize.gY ≤ gMaxCore := by
    rw [hinv.2.2]; exact max_le hgX hgY
  refine enumerateD2Buckets_complete
    (he1 := by split_ifs <;> omega)
    (hBe1 := hBge)
    (hNB := by have := hReg.2.2.2; omega)
    hPairsLe hPairMem
    (D2Bucket.canonicalize_isCanonical L.toBucket)
    (le_trans (le_max_left _ _) hgMaxC)
    (le_trans (le_max_right _ _) hgMaxC)
    (hinv.2.1.trans L.outer_sum_eq_B0)
    hfeasC

end PhysicalD2SectorLayout

/-! ## Section 4: Delaunay Opposite-Angle Inequality & Apollonius Eq. (7)-(8) Cuts on `D` -/

noncomputable section

/-- Pure algebraic incircle identity for four points shifted to the circumcenter
`w` of `(U, V, A)` (`|U - w|² = |V - w|² = |A - w|² = r²`):
`orient U V A * dot (V - B) (U - B) + orient V U B * dot (U - A) (V - A) = (|B - w|² - r²) * orient U V A`. -/
private theorem delaunay_incircle_identity (U V A B w : Point) {rSq : ℝ}
    (hU : sqDist w U = rSq) (hV : sqDist w V = rSq) (hA : sqDist w A = rSq) :
    orient U V A * dot (vsub V B) (vsub U B) +
      orient V U B * dot (vsub U A) (vsub V A) =
    (sqDist w B - rSq) * orient U V A := by
  dsimp only [orient, cross, dot, vsub, sqDist] at hU hV hA ⊢
  have cU : (w.1 - U.1) ^ 2 + (w.2 - U.2) ^ 2 - rSq = 0 := by linarith
  have cV : (w.1 - V.1) ^ 2 + (w.2 - V.2) ^ 2 - rSq = 0 := by linarith
  have cA : (w.1 - A.1) ^ 2 + (w.2 - A.2) ^ 2 - rSq = 0 := by linarith
  linear_combination
    (-B.1 * U.2 + B.1 * V.2 + B.2 * U.1 - B.2 * V.1 - U.1 * V.2 + U.2 * V.1) * cA
    + (-A.1 * B.2 + A.1 * V.2 + A.2 * B.1 - A.2 * V.1 - B.1 * V.2 + B.2 * V.1) * cU
    + (A.1 * B.2 - A.1 * U.2 - A.2 * B.1 + A.2 * U.1 + B.1 * U.2 - B.2 * U.1) * cV

/-- **Delaunay Empty-Circle Opposite-Angle Inequality Directly on `D`**:
for ANY two actual Delaunay faces `f1, f2: D.Face` sharing an interior edge
`(u, v) ∈ directedEdges (positiveTriangle f1)` and
`(v, u) ∈ directedEdges (positiveTriangle f2)` with opposite vertices `a` and `b`,
the sum of opposite interior angles satisfies `faceVertexAngle f1 a + faceVertexAngle f2 b ≤ π`. -/
theorem delaunay_opposite_angle_sum_le_pi {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {f1 f2 : D.Face} {u v a b : Fin D.m}
    (h1_dir : (u, v) ∈ directedEdges (positiveTriangle f1))
    (h2_dir : (v, u) ∈ directedEdges (positiveTriangle f2))
    (hf1_val : f1.val = {u, v, a}) (hf2_val : f2.val = {v, u, b}) :
    faceVertexAngle f1 a + faceVertexAngle f2 b ≤ Real.pi := by
  have h1o := directed_edge_owners D.normalizedCover f1 h1_dir
  have h2o := directed_edge_owners D.normalizedCover f2 h2_dir
  let a' := h1o.choose; have ha' := h1o.choose_spec
  let b' := h2o.choose; have hb' := h2o.choose_spec
  have ha_eq : a' = a := by
    have hm : a' ∈ ({u, v, a} : Finset (Fin D.m)) := by rw [← hf1_val]; exact ha'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact (hm.resolve_left ha'.2.2.2.2.2.1.symm).resolve_left ha'.2.2.2.2.1.symm
  have hb_eq : b' = b := by
    have hm : b' ∈ ({v, u, b} : Finset (Fin D.m)) := by rw [← hf2_val]; exact hb'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact (hm.resolve_left hb'.2.2.2.2.2.1.symm).resolve_left hb'.2.2.2.2.1.symm
  subst ha_eq; subst hb_eq
  let U := D.center u; let V := D.center v
  let A := D.center a'; let B := D.center b'
  have hor1 : 0 < orient U V A := by
    have hcr : 0 < cross (vsub V U) (vsub A U) := ha'.2.2.2.2.2.2
    exact hcr
  have hor2 : 0 < orient V U B := by
    have hcr : 0 < cross (vsub U V) (vsub B V) := hb'.2.2.2.2.2.2
    exact hcr
  have hcrA : 0 < cross (vsub U A) (vsub V A) := by
    have : cross (vsub U A) (vsub V A) = orient U V A := by dsimp [orient, cross, vsub]; ring
    rwa [this]
  have hcrB : 0 < cross (vsub V B) (vsub U B) := by
    have : cross (vsub V B) (vsub U B) = orient V U B := by dsimp [orient, cross, vsub]; ring
    rwa [this]
  have hθA_eq : faceVertexAngle f1 a' = angle (vsub U A) (vsub V A) := by
    unfold faceVertexAngle
    rw [dite_eq_left_of_eq_true (eq_true ha'.1)]
    exact faceAngle_eq_of_vertices ⟨f1, ha'.1⟩ ha'.2.2.2.2.2.1 ha'.2.2.2.2.1
      ha'.2.2.2.1
      (hf1_val.trans (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
  have hθB_eq : faceVertexAngle f2 b' = angle (vsub V B) (vsub U B) := by
    unfold faceVertexAngle
    rw [dite_eq_left_of_eq_true (eq_true hb'.1)]
    exact faceAngle_eq_of_vertices ⟨f2, hb'.1⟩ hb'.2.2.2.2.2.1 hb'.2.2.2.2.1
      hb'.2.2.2.1
      (hf2_val.trans (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
  set θA := angle (vsub U A) (vsub V A)
  set θB := angle (vsub V B) (vsub U B)
  have hA_pos := angle_pos_lt_pi_of_cross_pos hcrA
  have hB_pos := angle_pos_lt_pi_of_cross_pos hcrB
  have hlenA1 : 0 < length (vsub U A) :=
    (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcrA).1
  have hlenA2 : 0 < length (vsub V A) :=
    (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcrA).2
  have hlenB1 : 0 < length (vsub V B) :=
    (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcrB).1
  have hlenB2 : 0 < length (vsub U B) :=
    (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcrB).2
  -- Empty-circle condition at `w = D.witness f1`
  let w := D.witness f1
  have hwU : VoronoiCell D.center u w := D.witness_nearest f1 ha'.2.1
  have hwV : VoronoiCell D.center v w := D.witness_nearest f1 ha'.2.2.1
  have hwA : VoronoiCell D.center a' w := D.witness_nearest f1 ha'.1
  have heqU : sqDist w U = sqDist w A := le_antisymm (hwU.2 a') (hwA.2 u)
  have heqV : sqDist w V = sqDist w A := le_antisymm (hwV.2 a') (hwA.2 v)
  have hleB : sqDist w A ≤ sqDist w B := hwA.2 b'
  have hid := delaunay_incircle_identity U V A B w heqU heqV rfl
  have hpoly_nn : 0 ≤ orient U V A * dot (vsub V B) (vsub U B) +
      orient V U B * dot (vsub U A) (vsub V A) := by
    rw [hid]
    exact mul_nonneg (sub_nonneg.mpr hleB) hor1.le
  have hsinA : orient U V A = length (vsub U A) * length (vsub V A) * Real.sin θA := by
    rw [show orient U V A = cross (vsub U A) (vsub V A) by dsimp [orient, cross, vsub]; ring]
    exact cross_eq_of_nonneg hcrA.le
  have hsinB : orient V U B = length (vsub V B) * length (vsub U B) * Real.sin θB := by
    rw [show orient V U B = cross (vsub V B) (vsub U B) by dsimp [orient, cross, vsub]; ring]
    exact cross_eq_of_nonneg hcrB.le
  have hdotA : dot (vsub U A) (vsub V A) = length (vsub U A) * length (vsub V A) * Real.cos θA :=
    gram _ _
  have hdotB : dot (vsub V B) (vsub U B) = length (vsub V B) * length (vsub U B) * Real.cos θB :=
    gram _ _
  have hsin_sum_nn : 0 ≤ Real.sin (θA + θB) := by
    have hprod_pos : 0 < length (vsub U A) * length (vsub V A) *
        (length (vsub V B) * length (vsub U B)) := by positivity
    rw [Real.sin_add]
    have hmul : 0 ≤ (length (vsub U A) * length (vsub V A) *
        (length (vsub V B) * length (vsub U B))) *
        (Real.sin θA * Real.cos θB + Real.cos θA * Real.sin θB) := by
      rw [hsinA, hsinB, hdotA, hdotB] at hpoly_nn
      linarith
    exact nonneg_of_mul_nonneg_right hmul hprod_pos
  rw [hθA_eq, hθB_eq]
  by_contra hgt
  have hlt1 : Real.pi < θA + θB := lt_of_not_ge hgt
  have hlt2 : θA + θB < 2 * Real.pi := by linarith [hA_pos.2, hB_pos.2]
  have hneg : Real.sin (θA + θB) < 0 := by
    have h1 : Real.sin (θA + θB) = -Real.sin (θA + θB - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
    have hpos : 0 < Real.sin (θA + θB - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  linarith

/-- Nonnegativity of any Delaunay opposite-angle cut `lam * (π - θ_a - θ_b)` for `lam ≥ 0`. -/
theorem delaunay_cut_nonneg {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {f1 f2 : D.Face} {u v a b : Fin D.m} {lam : ℝ} (hlam : 0 ≤ lam)
    (h1_dir : (u, v) ∈ directedEdges (positiveTriangle f1))
    (h2_dir : (v, u) ∈ directedEdges (positiveTriangle f2))
    (hf1_val : f1.val = {u, v, a}) (hf2_val : f2.val = {v, u, b}) :
    0 ≤ lam * (Real.pi - faceVertexAngle f1 a - faceVertexAngle f2 b) := by
  have h := delaunay_opposite_angle_sum_le_pi D h1_dir h2_dir hf1_val hf2_val
  nlinarith

/-! ### Exact `k`-Step CCW Boundary Arc `sin²(δ/2)` Identity & Apollonius Bridge Cut -/

/-- One positive-cross step rotates the normalized unit vector CCW by `angle p q`. -/
private theorem unit_step_rotation {p q : Point} (hcr : 0 < cross p q) :
    let lp := length p
    let lq := length q
    let δ := angle p q
    q.1 / lq = (p.1 / lp) * Real.cos δ - (p.2 / lp) * Real.sin δ ∧
    q.2 / lq = (p.1 / lp) * Real.sin δ + (p.2 / lp) * Real.cos δ := by
  intro lp lq δ
  have hlp : 0 < lp := (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcr).1
  have hlq : 0 < lq := (DiskCovering.Geometry.Basic.VectorAngle.lengths_pos_of_cross_pos hcr).2
  have hdot : p.1 * q.1 + p.2 * q.2 = lp * lq * Real.cos δ := gram p q
  have hcross : p.1 * q.2 - p.2 * q.1 = lp * lq * Real.sin δ := cross_eq_of_nonneg hcr.le
  have hsq : p.1 ^ 2 + p.2 ^ 2 = lp ^ 2 := (length_sq p).symm
  constructor
  · field_simp [hlp.ne', hlq.ne']
    have h1 : (p.1 ^ 2 + p.2 ^ 2) * q.1 = p.1 * (p.1 * q.1 + p.2 * q.2) - p.2 * (p.1 * q.2 - p.2 * q.1) := by ring
    rw [hsq, hdot, hcross] at h1
    have h2 : lp ^ 2 * q.1 = lp * lq * (p.1 * Real.cos δ - p.2 * Real.sin δ) := by linarith
    have h3 : lp * (q.1 * lp) = lp * (lq * (p.1 * Real.cos δ - p.2 * Real.sin δ)) := by linarith
    exact mul_left_cancel₀ hlp.ne' h3
  · field_simp [hlp.ne', hlq.ne']
    have h1 : (p.1 ^ 2 + p.2 ^ 2) * q.2 = p.1 * (p.1 * q.2 - p.2 * q.1) + p.2 * (p.1 * q.1 + p.2 * q.2) := by ring
    rw [hsq, hdot, hcross] at h1
    have h2 : lp ^ 2 * q.2 = lp * lq * (p.1 * Real.sin δ + p.2 * Real.cos δ) := by linarith
    have h3 : lp * (q.2 * lp) = lp * (lq * (p.1 * Real.sin δ + p.2 * Real.cos δ)) := by linarith
    exact mul_left_cancel₀ hlp.ne' h3

/-- **Exact `k`-Step CCW Boundary Arc Rotation & `sin²(δ/2)` Identity on `D`**:
for ANY starting owner `kStart: Fin D.B` and ANY step count `k: ℕ`, the cumulative
CCW boundary arc angle `δ_arc = ∑ t: Fin k, scaledPolarGap D (ownerStep D t.val kStart)`
satisfies `cos(angle O_{kStart} O_{kStart+k}) = cos(δ_arc)` and therefore
`sinHalfSq (angle O_{kStart} O_{kStart+k}) = sinHalfSq δ_arc` identically. -/
theorem boundary_arc_sinHalfSq_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (kStart : Fin D.B) (k : ℕ) :
    let p0 := scaledCenter D (D.boundary.owner kStart)
    let pk := scaledCenter D (D.boundary.owner (ownerStep D k kStart))
    let δArc := ∑ t : Fin k, scaledPolarGap D (ownerStep D t.val kStart)
    Real.cos (angle p0 pk) = Real.cos δArc ∧
    sinHalfSq (angle p0 pk) = sinHalfSq δArc := by
  intro p0 pk δArc
  have hB4 := lemma_B4_ccw_order D hU
  let p (m : ℕ) : Point := scaledCenter D (D.boundary.owner (ownerStep D m kStart))
  let lp (m : ℕ) : ℝ := length (p m)
  let δ (m : ℕ) : ℝ := ∑ t : Fin m, scaledPolarGap D (ownerStep D t.val kStart)
  have hrot : ∀ m : ℕ,
      (p m).1 / lp m = ((p 0).1 / lp 0) * Real.cos (δ m) - ((p 0).2 / lp 0) * Real.sin (δ m) ∧
      (p m).2 / lp m = ((p 0).1 / lp 0) * Real.sin (δ m) + ((p 0).2 / lp 0) * Real.cos (δ m) := by
    intro m
    induction m with
    | zero =>
      simp [δ]
    | succ j ih =>
      have hnext : D.boundary.next (ownerStep D j kStart) = ownerStep D (j + 1) kStart :=
        (Function.iterate_succ_apply' D.boundary.next j kStart).symm
      have hcr : 0 < cross (p j) (p (j + 1)) := by
        dsimp [p]; rw [← hnext]; exact hB4.2.1 (ownerStep D j kStart)
      have hang : angle (p j) (p (j + 1)) = scaledPolarGap D (ownerStep D j kStart) := by
        dsimp [p]; rw [← hnext]
        unfold scaledPolarGap Geometry.Basic.SignedAngle.value
        simp [(hB4.2.1 (ownerStep D j kStart)).le]
      have hstep := unit_step_rotation hcr
      have hδ : δ (j + 1) = δ j + scaledPolarGap D (ownerStep D j kStart) :=
        Fin.sum_univ_castSucc _
      rw [hδ, Real.cos_add, Real.sin_add]
      rw [hang] at hstep
      rcases ih with ⟨ih1, ih2⟩
      constructor
      · rw [hstep.1, ih1, ih2]; ring
      · rw [hstep.2, ih1, ih2]; ring
  have hl0 : 0 < lp 0 := scaled_owner_length_pos D hU kStart
  have hlk : 0 < lp k := scaled_owner_length_pos D hU (ownerStep D k kStart)
  have hsq0 : ((p 0).1 / lp 0) ^ 2 + ((p 0).2 / lp 0) ^ 2 = 1 := by
    have h := length_sq (p 0)
    dsimp only [sqNorm] at h
    have h' : (p 0).1 ^ 2 + (p 0).2 ^ 2 = lp 0 ^ 2 := h.symm
    field_simp [hl0.ne']
    linarith
  have hcos : Real.cos (angle p0 pk) = Real.cos δArc := by
    have hg := gram (p 0) (p k)
    dsimp only [dot] at hg
    have hg' : (p 0).1 * (p k).1 + (p 0).2 * (p k).2 = lp 0 * lp k * Real.cos (angle p0 pk) := hg
    have hdiv : ((p 0).1 / lp 0) * ((p k).1 / lp k) + ((p 0).2 / lp 0) * ((p k).2 / lp k) =
        Real.cos (angle p0 pk) := by
      field_simp [hl0.ne', hlk.ne']
      linarith
    rcases hrot k with ⟨h1, h2⟩
    rw [h1, h2] at hdiv
    change _ = Real.cos (δ k)
    linear_combination -hdiv + Real.cos (δ k) * hsq0
  refine ⟨hcos, ?_⟩
  rw [sinHalfSq_eq, sinHalfSq_eq, hcos]

/-- **Exact Eq. (8) Arc-Angle Interval Bounds on `D`**:
for `1 ≤ k ≤ D.B`, the `k`-step CCW boundary arc angle lies in
`[2π - (D.B - k) * (2 α_0), k * (2 α_0)]`. -/
theorem boundary_arc_span_bounds {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (kStart : Fin D.B) {k : ℕ} (hk : k ≤ D.B) :
    let δArc := ∑ t : Fin k, scaledPolarGap D (ownerStep D t.val kStart)
    2 * Real.pi - ((D.B - k : ℕ) : ℝ) * (2 * alphaMax Q0) ≤ δArc ∧
    δArc ≤ (k : ℝ) * (2 * alphaMax Q0) := by
  intro δArc
  have hgap_le (j : Fin D.B) : scaledPolarGap D j ≤ 2 * alphaMax Q0 := by
    have h1 := (lemma_B3_scaled D hU j).2
    have h2 := (scaledFootprintHalfAngle_mem D hU j).2
    have h3 := (scaledFootprintHalfAngle_mem D hU (D.boundary.next j)).2
    linarith
  have hhi : δArc ≤ (k : ℝ) * (2 * alphaMax Q0) := by
    calc
      δArc ≤ ∑ _t : Fin k, (2 * alphaMax Q0) :=
        Finset.sum_le_sum fun t _ => hgap_le (ownerStep D t.val kStart)
      _ = (k : ℝ) * (2 * alphaMax Q0) := by simp
  -- Complementary `(D.B - k)` steps sum with `δArc` to `2π`
  have hiter_val (m : ℕ) (x : Fin D.B) : (ownerStep D m x).val = (x.val + m) % D.B := by
    induction m generalizing x with
    | zero => simp [ownerStep, Nat.mod_eq_of_lt x.isLt]
    | succ m ih =>
      unfold ownerStep at ih ⊢
      rw [Function.iterate_succ_apply, ih]
      change ((x.val + 1) % D.B + m) % D.B = (x.val + (m + 1)) % D.B
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]
  have hstep_inj : Function.Injective (fun t : Fin D.B => ownerStep D t.val kStart) := by
    intro a b h
    have hv := congrArg Fin.val h
    rw [hiter_val, hiter_val] at hv
    have ha := a.isLt; have hb := b.isLt; have hk0 := kStart.isLt
    apply Fin.ext
    by_cases c1 : kStart.val + a.val < D.B <;> by_cases c2 : kStart.val + b.val < D.B
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_of_lt c1,
        show (kStart.val + b.val) % D.B = kStart.val + b.val - D.B by
          rw [← Nat.mod_eq_of_lt (show kStart.val + b.val - D.B < D.B by omega),
            ← Nat.add_mod_right (kStart.val + b.val - D.B) D.B,
            show kStart.val + b.val - D.B + D.B = kStart.val + b.val by omega]] at hv
      omega
    · rw [Nat.mod_eq_of_lt c2,
        show (kStart.val + a.val) % D.B = kStart.val + a.val - D.B by
          rw [← Nat.mod_eq_of_lt (show kStart.val + a.val - D.B < D.B by omega),
            ← Nat.add_mod_right (kStart.val + a.val - D.B) D.B,
            show kStart.val + a.val - D.B + D.B = kStart.val + a.val by omega]] at hv
      omega
    · rw [show (kStart.val + a.val) % D.B = kStart.val + a.val - D.B by
            rw [← Nat.mod_eq_of_lt (show kStart.val + a.val - D.B < D.B by omega),
              ← Nat.add_mod_right (kStart.val + a.val - D.B) D.B,
              show kStart.val + a.val - D.B + D.B = kStart.val + a.val by omega],
          show (kStart.val + b.val) % D.B = kStart.val + b.val - D.B by
            rw [← Nat.mod_eq_of_lt (show kStart.val + b.val - D.B < D.B by omega),
              ← Nat.add_mod_right (kStart.val + b.val - D.B) D.B,
              show kStart.val + b.val - D.B + D.B = kStart.val + b.val by omega]] at hv
      omega
  have htot : (∑ t : Fin D.B, scaledPolarGap D (ownerStep D t.val kStart)) = 2 * Real.pi := by
    have hbij : Function.Bijective (fun t : Fin D.B => ownerStep D t.val kStart) :=
      ⟨hstep_inj, Finite.injective_iff_surjective.mp hstep_inj⟩
    rw [Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)]
    exact (lemma_B4_ccw_order D hU).2.2.2
  have hsplit : (∑ t : Fin D.B, scaledPolarGap D (ownerStep D t.val kStart)) =
      δArc + ∑ t : Fin (D.B - k), scaledPolarGap D (ownerStep D (k + t.val) kStart) := by
    let e : Fin k ⊕ Fin (D.B - k) ≃ Fin D.B :=
      (finSumFinEquiv).trans (finCongr (by omega))
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun t _ => by simp [e])
      (Finset.sum_congr rfl fun t _ => by simp [e])
  have hcomp_le : (∑ t : Fin (D.B - k), scaledPolarGap D (ownerStep D (k + t.val) kStart)) ≤
      ((D.B - k : ℕ) : ℝ) * (2 * alphaMax Q0) := by
    calc
      _ ≤ ∑ _t : Fin (D.B - k), (2 * alphaMax Q0) :=
        Finset.sum_le_sum fun t _ => hgap_le _
      _ = ((D.B - k : ℕ) : ℝ) * (2 * alphaMax Q0) := by simp
  exact ⟨by linarith, hhi⟩

/-- **Apollonius Bridge-Midpoint Identity**: for any three points `P, U, V` and
midpoint `M = ((U.1 + V.1)/2, (U.2 + V.2)/2)`,
`|P - M|² / U² = 2 (|P - U|² / 4U²) + 2 (|P - V|² / 4U²) - (|U - V|² / 4U²)`. -/
theorem apollonius_midpoint_sqDist (P U V : Point) :
    let M : Point := ((U.1 + V.1) / 2, (U.2 + V.2) / 2)
    sqDist P M / upperRadius ^ 2 =
      2 * (sqDist P U / (4 * upperRadius ^ 2)) +
      2 * (sqDist P V / (4 * upperRadius ^ 2)) -
      (sqDist U V / (4 * upperRadius ^ 2)) := by
  intro M
  have hu : upperRadius ^ 2 ≠ 0 := pow_ne_zero 2 upperRadius_pos.ne'
  dsimp only [M, sqDist]
  field_simp [hu]
  ring

/-- **Physical 4-Segment Apollonius Bridge Cauchy-Midpoint Cut Directly on `D`**:
combines `apollonius_midpoint_sqDist`, `boundary_arc_sinHalfSq_eq`,
`TwoDeepSectorDP.eq78_cauchy_midpoint_bound`, and `checkD2Eq8Row_sound` along
the 4-segment path `O_{kX} — pX — m_DD — pY — O_{kY}` (`m_DD = (d0 + d1)/2`),
proving exact nonnegativity of the `gam`-weighted Eq. (7)-(8) midpoint cut. -/
theorem d2_bridge_midpoint_eq78_nonneg (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) (bridge : TwoDeepBridge D)
    {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true)
    (kStart : Fin D.B) (kSteps : ℕ)
    (hSwap : Bool)
    {wa100 wb100 wc100 wd100 : Nat}
    (hwa : 0 < wa100) (hwb : 0 < wb100) (hwc : 0 < wc100) (hwd : 0 < wd100)
    (hsum100 : wa100 + wb100 + wc100 + wd100 = 100)
    {gam : ℝ} (hgam : 0 ≤ gam)
    (hdLo : (row.dLoRaw : ℝ) / (S : ℝ) ≤
      ∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart))
    (hdHi : (∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart)) ≤
      (row.dHiRaw : ℝ) / (S : ℝ)) :
    let kEnd := ownerStep D kSteps kStart
    let kX := if hSwap then kEnd else kStart
    let kY := if hSwap then kStart else kEnd
    let qX := scaledCenter D (D.boundary.owner kX)
    let qY := scaledCenter D (D.boundary.owner kY)
    let pX := scaledCenter D bridge.pX
    let pY := scaledCenter D bridge.pY
    let d0 := scaledCenter D bridge.d0
    let d1 := scaledCenter D bridge.d1
    let sX := scaledNormRadius D (D.boundary.owner kX)
    let sY := scaledNormRadius D (D.boundary.owner kY)
    let δArc := ∑ t : Fin kSteps, scaledPolarGap D (ownerStep D t.val kStart)
    let wa := (wa100 : ℝ) / 100
    let wb := (wb100 : ℝ) / 100
    let wc := (wc100 : ℝ) / 100
    let wd := (wd100 : ℝ) / 100
    let Ak := (row.aNum : ℝ) / (eqDen : ℝ)
    let B0k := (row.b0Num : ℝ) / (eqDen : ℝ)
    let ck := (row.cNum : ℝ) / (eqDen : ℝ)
    0 ≤ gam * (
      (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
      (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
      (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) +
      (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) -
      4 * M0 ^ 2 * (Ak * δArc + B0k) -
      4 * M0 * ck * ((sX - M0) + (sY - M0))) := by
  intro kEnd kX kY qX qY pX pY d0 d1 sX sY δArc wa wb wc wd Ak B0k ck
  have hu : 0 < upperRadius := upperRadius_pos
  have hu2 : upperRadius ^ 2 ≠ 0 := pow_ne_zero 2 hu.ne'
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hsX : M0 ≤ sX := (lemma_B1_radial_band D hU kX).1.le
  have hsY : M0 ≤ sY := (lemma_B1_radial_band D hU kY).1.le
  have hrow_snd := checkD2Eq8Row_sound hRow hdLo hdHi
  have harc := boundary_arc_sinHalfSq_eq D hU kStart kSteps
  have hcos_xy : Real.cos (angle qX qY) = Real.cos δArc := by
    cases hSwap
    · exact harc.1
    · rw [angle_symm]; exact harc.1
  let mDD : Point := ((d0.1 + d1.1) / 2, (d0.2 + d1.2) / 2)
  let seg1 := length (vsub pX qX) / upperRadius
  let seg2 := length (vsub mDD pX) / upperRadius
  let seg3 := length (vsub pY mDD) / upperRadius
  let seg4 := length (vsub qY pY) / upperRadius
  let L : ℝ := length (vsub qY qX) / upperRadius
  have hL0 : 0 ≤ L := div_nonneg (length_nonneg _) hu.le
  have htri : L ≤ seg1 + seg2 + seg3 + seg4 := by
    have h4 := length_vsub_four_step qX pX mDD pY qY
    have hdiv := div_le_div_of_nonneg_right h4 hu.le
    simpa only [L, seg1, seg2, seg3, seg4, add_div] using hdiv
  have hcos_ineq : sX ^ 2 + sY ^ 2 - 2 * sX * sY * Real.cos δArc ≤ L ^ 2 := by
    have hsq := sqDist_div_U_sq_eq_chordSq qX qY
    rw [chordSq_eq_cos, hcos_xy] at hsq
    have hLsq : L ^ 2 = sqDist qX qY / upperRadius ^ 2 := by
      dsimp [L]
      rw [div_pow, length_sq, show sqNorm (vsub qY qX) = sqDist qX qY by
        dsimp [sqNorm, vsub, sqDist]; ring]
    rw [hLsq]
    exact le_of_eq hsq.symm
  have hwaR : 0 < wa := by dsimp [wa]; positivity
  have hwbR : 0 < wb := by dsimp [wb]; positivity
  have hwcR : 0 < wc := by dsimp [wc]; positivity
  have hwdR : 0 < wd := by dsimp [wd]; positivity
  have hsumR : wa + wb + wc + wd = 1 := by
    have hn : (wa100 : ℝ) + (wb100 : ℝ) + (wc100 : ℝ) + (wd100 : ℝ) = 100 := by
      exact_mod_cast hsum100
    dsimp [wa, wb, wc, wd]; linarith
  have hcs := eq78_cauchy_midpoint_bound hwaR hwbR hwcR hwdR hsumR hL0 htri
    hM0_pos hsX hsY hcos_ineq hrow_snd.1 hrow_snd.2.1 hrow_snd.2.2
  -- Rewrite `seg1²/wa + seg2²/wb + seg3²/wc + seg4²/wd` using Apollonius
  have hs1 : seg1 ^ 2 / wa = (4 / wa) * (sqDist qX pX / (4 * upperRadius ^ 2)) := by
    dsimp [seg1]
    rw [div_pow, length_sq, show sqNorm (vsub pX qX) = sqDist qX pX by dsimp [sqNorm, vsub, sqDist]; ring]
    field_simp [hu2, hwaR.ne']
  have hs4 : seg4 ^ 2 / wd = (4 / wd) * (sqDist pY qY / (4 * upperRadius ^ 2)) := by
    dsimp [seg4]
    rw [div_pow, length_sq, show sqNorm (vsub qY pY) = sqDist pY qY by dsimp [sqNorm, vsub, sqDist]; ring]
    field_simp [hu2, hwdR.ne']
  have hap2 := apollonius_midpoint_sqDist pX d0 d1
  have hap3 := apollonius_midpoint_sqDist pY d0 d1
  have hs2 : seg2 ^ 2 / wb =
      (2 / wb) * (sqDist pX d0 / (4 * upperRadius ^ 2)) +
      (2 / wb) * (sqDist pX d1 / (4 * upperRadius ^ 2)) -
      (1 / wb) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) := by
    have hsq2 : seg2 ^ 2 = sqDist pX mDD / upperRadius ^ 2 := by
      dsimp [seg2]
      rw [div_pow, length_sq, show sqNorm (vsub mDD pX) = sqDist pX mDD by dsimp [sqNorm, vsub, sqDist]; ring]
    rw [hsq2, hap2]
    field_simp [hwbR.ne']
  have hs3 : seg3 ^ 2 / wc =
      (2 / wc) * (sqDist pY d0 / (4 * upperRadius ^ 2)) +
      (2 / wc) * (sqDist pY d1 / (4 * upperRadius ^ 2)) -
      (1 / wc) * (sqDist d0 d1 / (4 * upperRadius ^ 2)) := by
    have hsq3 : seg3 ^ 2 = sqDist pY mDD / upperRadius ^ 2 := by
      dsimp [seg3]
      rw [div_pow, length_sq, show sqNorm (vsub pY mDD) = sqDist pY mDD by rfl]
    rw [hsq3, hap3]
    field_simp [hwcR.ne']
  rw [hs1, hs2, hs3, hs4] at hcs
  exact mul_nonneg hgam (by linarith)

/-- Direct wrapper on `ResidualTarget D` transferring `d2_physical_boundary_cycle_eq8_bound`. -/
theorem d2_boundary_cycle_eq8_of_residual (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true)
    (hGap : ∀ k : Fin D.B,
      (row.dLoRaw : ℝ) / (S : ℝ) ≤ scaledPolarGap D k ∧
      scaledPolarGap D k ≤ (row.dHiRaw : ℝ) / (S : ℝ)) :
    2 * Real.pi * ((row.aNum : ℝ) / (eqDen : ℝ)) +
      (D.B : ℝ) * ((row.b0Num : ℝ) / (eqDen : ℝ)) ≤
      ∑ k : Fin D.B, sinHalfSq (scaledPolarGap D k) :=
  d2_physical_boundary_cycle_eq8_bound D hT.1 hRow hGap

/-! ## Section 5: Forward `D2Realization D cert bktDP` Construction from Raw `D` -/

/-- Extract `0 < cert.den` and `checkD2BucketDP cert bktDP = true` from
`checkD2Bundle cert = true` and `bktDP ∈ cert.bucketDPs.toList`. -/
theorem checkD2Bundle_extract {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList) :
    0 < cert.den ∧
    cert.B + cert.K + 2 = cert.nTarget ∧
    checkD2BucketDP cert bktDP = true := by
  unfold checkD2Bundle at hBundle
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hBundle
  obtain ⟨⟨⟨⟨hden, _⟩, hsum⟩, _⟩, ⟨_, hAll⟩⟩ := hBundle
  exact ⟨hden, hsum, List.all_eq_true.mp hAll bktDP hMem⟩

private theorem runD2SectorDPAux_trans_some {cert : D2BundleCert} :
    ∀ {trans : List D2SectorTrans} {st st' : Array (Option Int) × Array (Option Int)},
      runD2SectorDPAux cert trans st = some st' →
      ∀ tr ∈ trans, ∃ w0 optW1, evalD2TransWeight cert tr = some (w0, optW1) := by
  intro trans
  induction trans with
  | nil => intro _ _ _ _ h; cases h
  | cons hd tl ih =>
    intro st st' hrun tr htr
    simp only [DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.runD2SectorDPAux] at hrun
    cases hrel : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.relaxD2Trans cert st hd with
    | none => simp [hrel] at hrun
    | some st1 =>
      simp only [hrel] at hrun
      rcases List.mem_cons.mp htr with rfl | htail
      · unfold DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.relaxD2Trans at hrel
        rcases st with ⟨dp0, dp1⟩
        dsimp only at hrel
        split_ifs at hrel
        cases hew : evalD2TransWeight cert tr with
        | none => simp [hew] at hrel
        | some p => exact ⟨p.1, p.2, rfl⟩
      · exact ih hrun tr htail

/-- Every transition in a verified bucket DP (`checkD2BucketDP = true`) has a
well-defined evaluated weight `(w0, optW1)`. -/
theorem checkD2BucketDP_trans_eval_some {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBkt : checkD2BucketDP cert bktDP = true) :
    (∀ tr ∈ bktDP.sec0Trans.toList, ∃ w0 optW1, evalD2TransWeight cert tr = some (w0, optW1)) ∧
    (∀ tr ∈ bktDP.sec1Trans.toList, ∃ w0 optW1, evalD2TransWeight cert tr = some (w0, optW1)) := by
  unfold checkD2BucketDP at hBkt
  simp only [Bool.and_eq_true] at hBkt
  have hmatch := hBkt.2
  cases hbf : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.faceBounds bktDP.baseFaceIdxs.toList with
  | none => simp [hbf] at hmatch
  | some baseF =>
    cases hdp0 : runD2SectorDP cert bktDP.sec0Nodes.size bktDP.sec0Trans with
    | none => simp [hbf, hdp0] at hmatch
    | some p0 =>
      cases hdp1 : runD2SectorDP cert bktDP.sec1Nodes.size bktDP.sec1Trans with
      | none => simp [hbf, hdp0, hdp1] at hmatch
      | some p1 =>
        unfold runD2SectorDP at hdp0 hdp1
        split_ifs at hdp0; split_ifs at hdp1
        exact ⟨runD2SectorDPAux_trans_some hdp0, runD2SectorDPAux_trans_some hdp1⟩

/-- If `cert.e1Flag = true` and `tr.cutOpts` is nonempty and `evalD2TransWeight cert tr = some (w0, optW1)`,
then `optW1 = some w1` for some `w1: Int`. -/
theorem evalD2TransWeight_cut_some {cert : D2BundleCert} {tr : D2SectorTrans}
    {w0 : Int} {optW1 : Option Int}
    (hew : evalD2TransWeight cert tr = some (w0, optW1))
    (he1 : cert.e1Flag = true) (hne : tr.cutOpts.toList ≠ []) :
    ∃ w1 : Int, optW1 = some w1 := by
  unfold evalD2TransWeight at hew
  cases hf : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.faceBounds tr.faceIdxs.toList with
  | none => simp [hf] at hew
  | some fSum =>
    cases hb : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.bndOrdBounds tr.bndIdxs.toList with
    | none => simp [hf, hb] at hew
    | some bSum =>
      have hneB : (!tr.cutOpts.isEmpty) = true := by
        cases h : tr.cutOpts.isEmpty with
        | false => rfl
        | true =>
          exfalso; apply hne
          rw [Array.isEmpty_iff] at h
          simp [h]
      simp only [hf, hb] at hew
      rw [he1, hneB] at hew
      simp only [Bool.and_self, ↓reduceIte] at hew
      cases hm : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.maxCutUpgrade cert.faceBounds cert.bndOrdBounds
          cert.bndCutBounds tr.cutOpts.toList with
      | none => simp [hm] at hew
      | some upg =>
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at hew
        exact ⟨_, hew.2.symm⟩

/-- Analogous cut-option existence for `evalD2FanWeight`. -/
theorem evalD2FanWeight_cut_some {cert : D2BundleCert} {fan : D2EndpointFan}
    {v0 : Int} {optV1 : Option Int}
    (hew : evalD2FanWeight cert fan = some (v0, optV1))
    (he1 : cert.e1Flag = true) (hne : fan.cutOpts.toList ≠ []) :
    ∃ v1 : Int, optV1 = some v1 := by
  unfold evalD2FanWeight at hew
  cases hf : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.faceBounds fan.faceIdxs.toList with
  | none => simp [hf] at hew
  | some fSum =>
    cases hb : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.bndOrdBounds fan.bndIdxs.toList with
    | none => simp [hf, hb] at hew
    | some bSum =>
      have hneB : (!fan.cutOpts.isEmpty) = true := by
        cases h : fan.cutOpts.isEmpty with
        | false => rfl
        | true =>
          exfalso; apply hne
          rw [Array.isEmpty_iff] at h
          simp [h]
      simp only [hf, hb] at hew
      rw [he1, hneB] at hew
      simp only [Bool.and_self, ↓reduceIte] at hew
      cases hm : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.maxCutUpgrade cert.faceBounds cert.bndOrdBounds
          cert.bndCutBounds fan.cutOpts.toList with
      | none => simp [hm] at hew
      | some upg =>
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at hew
        exact ⟨_, hew.2.symm⟩

/-- Exact fan evaluation existence on any active join of a verified bucket DP. -/
theorem checkD2BucketDP_join_fans_some {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBkt : checkD2BucketDP cert bktDP = true)
    {jn : D2JoinSpec} (hjn : jn ∈ bktDP.joins.toList)
    (hActive :
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
        (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
      (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
        (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
        (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true)) :
    (∃ vx0 optVx1, evalD2FanWeight cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) =
      some (vx0, optVx1)) ∧
    (∃ vy0 optVy1, evalD2FanWeight cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) =
      some (vy0, optVy1)) := by
  unfold checkD2BucketDP at hBkt
  simp only [Bool.and_eq_true] at hBkt
  have hmatch := hBkt.2
  cases hbf : DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sumIdxs cert.faceBounds bktDP.baseFaceIdxs.toList with
  | none => simp [hbf] at hmatch
  | some baseF =>
    cases hdp0 : runD2SectorDP cert bktDP.sec0Nodes.size bktDP.sec0Trans with
    | none => simp [hbf, hdp0] at hmatch
    | some p0 =>
      cases hdp1 : runD2SectorDP cert bktDP.sec1Nodes.size bktDP.sec1Trans with
      | none => simp [hbf, hdp0, hdp1] at hmatch
      | some p1 =>
        simp only [hbf, hdp0, hdp1] at hmatch
        have hok := List.all_eq_true.mp hmatch jn hjn
        simp only [Bool.and_eq_true] at hok
        have hactB :
            ((bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
              (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur == bktDP.eTot &&
             (!decide (3 ≤ cert.gMinMax) || bktDP.portGe3 ||
              (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 ||
              (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3)) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not]
          refine ⟨hActive.1, ?_⟩
          by_cases h3 : 3 ≤ cert.gMinMax
          · rcases hActive.2 h3 with hp | h0 | h1
            · exact Or.inl (Or.inl (Or.inr hp))
            · exact Or.inl (Or.inr h0)
            · exact Or.inr h1
          · exact Or.inl (Or.inl (Or.inl h3))
        have hchk := hok.2.2
        rw [hactB] at hchk
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hfx : evalD2FanWeight cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) with
        | none => rw [hfx] at hchk; simp at hchk
        | some px =>
          cases hfy : evalD2FanWeight cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) with
          | none => rw [hfx, hfy] at hchk; simp at hchk
          | some py => exact ⟨⟨px.1, px.2, rfl⟩, ⟨py.1, py.2, rfl⟩⟩

/-! ### Real-to-Integer Path & Fan Synthesizers -/

/-- Real weight of one sector transition `tr`, either ordinary (`optCut = none`)
or with a single `e1 = 1` cut-chord replacement (`optCut = some c`) replacing
`(c.ordFaceIdx, c.ordBndIdx)` with `(c.cutFaceIdx, c.cutBndIdx)`. -/
def evalD2StepReal (cert : D2BundleCert) (faceVal bndOrdVal bndCutVal : Nat → ℝ)
    (tr : D2SectorTrans) (optCut : Option D2CutOption) : ℝ :=
  let ang : ℝ := if tr.piAngleNum == 0 then 0 else ((tr.piAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi
  match optCut with
  | none =>
      (tr.faceIdxs.toList.map faceVal).sum +
      (tr.bndIdxs.toList.map bndOrdVal).sum + ang
  | some c =>
      ((tr.faceIdxs.toList.erase c.ordFaceIdx).map faceVal).sum + faceVal c.cutFaceIdx +
      (((tr.bndIdxs.toList.erase c.ordBndIdx).map bndOrdVal).sum + bndCutVal c.cutBndIdx) + ang

/-- Real weight of an endpoint fan `fan`, either ordinary (`optCut = none`) or
cut-chord upgraded (`optCut = some c`). -/
def evalD2EndpointFanReal (faceVal bndOrdVal bndCutVal : Nat → ℝ)
    (fan : D2EndpointFan) (optCut : Option D2CutOption) : ℝ :=
  match optCut with
  | none =>
      (fan.faceIdxs.toList.map faceVal).sum + (fan.bndIdxs.toList.map bndOrdVal).sum
  | some c =>
      ((fan.faceIdxs.toList.erase c.ordFaceIdx).map faceVal).sum + faceVal c.cutFaceIdx +
      (((fan.bndIdxs.toList.erase c.ordBndIdx).map bndOrdVal).sum + bndCutVal c.cutBndIdx)

/-- Exact placement of the single `e1 = 1` cut-chord option across the four
components of a `D2BucketDP` realization. -/
inductive D2CutPlacement where
  | sec0 (stepIdx : Nat) (opt : D2CutOption)
  | sec1 (stepIdx : Nat) (opt : D2CutOption)
  | portX (opt : D2CutOption)
  | portY (opt : D2CutOption)
  deriving DecidableEq, Repr

def D2CutPlacement.optSec0 : Option D2CutPlacement → Option (Nat × D2CutOption)
  | some (.sec0 idx c) => some (idx, c)
  | _ => none

def D2CutPlacement.optSec1 : Option D2CutPlacement → Option (Nat × D2CutOption)
  | some (.sec1 idx c) => some (idx, c)
  | _ => none

def D2CutPlacement.optPortX : Option D2CutPlacement → Option D2CutOption
  | some (.portX c) => some c
  | _ => none

def D2CutPlacement.optPortY : Option D2CutPlacement → Option D2CutOption
  | some (.portY c) => some c
  | _ => none

/-- Annotate a raw sector transition sequence `(trs: List (D2SectorTrans × Option D2CutOption))`
with exact DP cut-usage flags `(cuIn, cuOut)` and integer upper weights from
`evalD2TransWeight cert`. -/
def annotateSectorPath (cert : D2BundleCert) (cuStart : Bool) :
    List (D2SectorTrans × Option D2CutOption) → List (D2SectorTrans × Bool × Bool × Int)
  | [] => []
  | (tr, optCut) :: rest =>
      match evalD2TransWeight cert tr with
      | some (w0, optW1) =>
          match optCut, optW1 with
          | some _, some w1 =>
              (tr, cuStart, true, w1) :: annotateSectorPath cert true rest
          | _, _ =>
              (tr, cuStart, cuStart, w0) :: annotateSectorPath cert cuStart rest
      | none => []

theorem annotateSectorPath_spec (cert : D2BundleCert)
    {faceVal bndOrdVal bndCutVal : Nat → ℝ}
    (hden : cert.den ≠ 0)
    (horacle : D2OracleValid cert faceVal bndOrdVal bndCutVal) :
    ∀ (steps : List (D2SectorTrans × Option D2CutOption))
      (uStart uEnd : Nat) (cuStart : Bool),
      (∀ s ∈ steps, ∃ w0 optW1, evalD2TransWeight cert s.1 = some (w0, optW1)) →
      (∀ s ∈ steps, ∀ c, s.2 = some c →
        cert.e1Flag = true ∧ c ∈ s.1.cutOpts.toList ∧
        c.ordFaceIdx ∈ s.1.faceIdxs.toList ∧ c.ordBndIdx ∈ s.1.bndIdxs.toList) →
      (steps.countP (fun s => s.2.isSome) = 0 ∨
        (cuStart = false ∧ steps.countP (fun s => s.2.isSome) = 1)) →
      (steps.map Prod.fst).foldl
        (fun cur tr => if cur == some tr.src then some tr.dst else none) (some uStart) =
        some uEnd →
      let path := annotateSectorPath cert cuStart steps
      let cuEnd : Bool := cuStart || decide (steps.countP (fun s => s.2.isSome) = 1)
      path.map Prod.fst = steps.map Prod.fst ∧
      (∀ p ∈ path, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      path.foldl (fun cur p =>
        if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
        (some (uStart, cuStart)) = some (uEnd, cuEnd) ∧
      (steps.map fun s => evalD2StepReal cert faceVal bndOrdVal bndCutVal s.1 s.2).sum ≤
        (((path.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) := by
  intro steps
  induction steps with
  | nil =>
    intro uStart uEnd cuStart _ _ _ hwalk
    simp only [List.map_nil, List.foldl_nil, Option.some.injEq] at hwalk
    subst hwalk
    simp [annotateSectorPath]
  | cons hd tl ih =>
    intro uStart uEnd cuStart heval hcut hcnt hwalk
    rcases hd with ⟨tr, optCut⟩
    obtain ⟨w0, optW1, hew⟩ := heval (tr, optCut) List.mem_cons_self
    simp only [List.map_cons, List.foldl_cons] at hwalk
    have huEq : uStart = tr.src := by
      by_cases hm : (some uStart == some tr.src) = true
      · simpa using hm
      · have hf : (some uStart == some tr.src) = false := Bool.eq_false_iff.mpr hm
        have hnone : ∀ l : List D2SectorTrans,
            l.foldl (fun cur t => if cur == some t.src then some t.dst else none) none = none := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ihl => simpa using ihl
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hnone] at hwalk
        cases hwalk
    subst huEq
    simp only [beq_self_eq_true, ↓reduceIte] at hwalk
    cases optCut with
    | none =>
      have hcntTl : tl.countP (fun s => s.2.isSome) = 0 ∨
          (cuStart = false ∧ tl.countP (fun s => s.2.isSome) = 1) := by
        simpa [List.countP_cons] using hcnt
      have hrec := ih tr.dst uEnd cuStart
        (fun s hs => heval s (List.mem_cons_of_mem _ hs))
        (fun s hs => hcut s (List.mem_cons_of_mem _ hs))
        hcntTl hwalk
      have hpathEq : annotateSectorPath cert cuStart ((tr, none) :: tl) =
          (tr, cuStart, cuStart, w0) :: annotateSectorPath cert cuStart tl := by
        simp [annotateSectorPath, hew]
      have hrealLe : evalD2StepReal cert faceVal bndOrdVal bndCutVal tr none ≤ (w0 : ℝ) / (S : ℝ) :=
        evalD2TransReal_le_weight hden horacle hew
      rw [hpathEq]
      refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨w0, optW1, hew, Or.inl ⟨rfl, rfl⟩⟩
        · exact hrec.2.1 p htl
      · simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte, List.countP_cons,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hrec.2.2.1
      · simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith [hrec.2.2.2]
    | some c =>
      have ⟨he1, hcMem, hOrdF, hOrdB⟩ := hcut (tr, some c) List.mem_cons_self c rfl
      have hne : tr.cutOpts.toList ≠ [] := fun h => by rw [h] at hcMem; cases hcMem
      obtain ⟨w1, hw1Eq⟩ := evalD2TransWeight_cut_some hew he1 hne
      have hcuF : cuStart = false ∧ tl.countP (fun s => s.2.isSome) = 0 := by
        rcases hcnt with h0 | ⟨hf, h1⟩
        · simp at h0
        · simp only [List.countP_cons, Option.isSome_some, ↓reduceIte] at h1
          exact ⟨hf, by omega⟩
      have hrec := ih tr.dst uEnd true
        (fun s hs => heval s (List.mem_cons_of_mem _ hs))
        (fun s hs => hcut s (List.mem_cons_of_mem _ hs))
        (Or.inl hcuF.2) hwalk
      have hpathEq : annotateSectorPath cert cuStart ((tr, some c) :: tl) =
          (tr, cuStart, true, w1) :: annotateSectorPath cert true tl := by
        simp [annotateSectorPath, hew, hw1Eq]
      have hrealLe : evalD2StepReal cert faceVal bndOrdVal bndCutVal tr (some c) ≤
          (w1 : ℝ) / (S : ℝ) :=
        evalD2TransCutReal_le_w1 hden horacle (hw1Eq ▸ hew) hcMem hOrdF hOrdB
      rw [hpathEq]
      refine ⟨by simp [hrec.1], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨w0, optW1, hew, Or.inr ⟨he1, hcuF.1, rfl, hw1Eq⟩⟩
        · exact hrec.2.1 p htl
      · simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte, List.countP_cons,
          Option.isSome_some, ↓reduceIte, hcuF.1, hcuF.2, Nat.zero_add,
          Bool.false_or, decide_true]
        simpa [hcuF.2] using hrec.2.2.1
      · simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        linarith [hrec.2.2.2]

/-- Attach an optional single cut option at position `cutIdx` to a raw list of transitions. -/
def attachCutAt : List D2SectorTrans → Option (Nat × D2CutOption) →
    List (D2SectorTrans × Option D2CutOption)
  | [], _ => []
  | tr :: rest, none => (tr, none) :: attachCutAt rest none
  | tr :: rest, some (0, c) => (tr, some c) :: attachCutAt rest none
  | tr :: rest, some (k + 1, c) => (tr, none) :: attachCutAt rest (some (k, c))

theorem attachCutAt_map_fst :
    ∀ (trs : List D2SectorTrans) (opt : Option (Nat × D2CutOption)),
      (attachCutAt trs opt).map Prod.fst = trs
  | [], _ => rfl
  | _ :: rest, none => by simp [attachCutAt, attachCutAt_map_fst rest none]
  | _ :: rest, some (0, _) => by simp [attachCutAt, attachCutAt_map_fst rest none]
  | _ :: rest, some (k + 1, c) => by simp [attachCutAt, attachCutAt_map_fst rest (some (k, c))]

theorem attachCutAt_countP_none :
    ∀ (trs : List D2SectorTrans),
      (attachCutAt trs none).countP (fun s => s.2.isSome) = 0
  | [] => rfl
  | _ :: rest => by simp [attachCutAt, attachCutAt_countP_none rest]

theorem attachCutAt_countP_some :
    ∀ (trs : List D2SectorTrans) (idx : Nat) (c : D2CutOption),
      idx < trs.length →
      (attachCutAt trs (some (idx, c))).countP (fun s => s.2.isSome) = 1
  | [], _, _, h => by simp at h
  | _ :: rest, 0, c, _ => by simp [attachCutAt, attachCutAt_countP_none rest]
  | _ :: rest, k + 1, c, h => by
    simp only [attachCutAt, List.countP_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero]
    exact attachCutAt_countP_some rest k c (by simp at h; omega)

theorem attachCutAt_mem_none :
    ∀ (trs : List D2SectorTrans) (s : D2SectorTrans × Option D2CutOption),
      s ∈ attachCutAt trs none → s.1 ∈ trs ∧ s.2 = none
  | [], _, h => by cases h
  | tr :: rest, s, h => by
    simp only [attachCutAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨List.mem_cons_self, rfl⟩
    · have ih := attachCutAt_mem_none rest s htl
      exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

theorem attachCutAt_mem_some :
    ∀ (trs : List D2SectorTrans) (idx : Nat) (c : D2CutOption)
      (hidx : idx < trs.length) (s : D2SectorTrans × Option D2CutOption),
      s ∈ attachCutAt trs (some (idx, c)) →
      s.1 ∈ trs ∧ (∀ c', s.2 = some c' → s.1 = trs[idx] ∧ c' = c)
  | [], _, _, h, _, _ => by simp at h
  | tr :: rest, 0, c, _, s, h => by
    simp only [attachCutAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨List.mem_cons_self, fun c' hc => ⟨rfl, (Option.some.inj hc).symm⟩⟩
    · have ih := attachCutAt_mem_none rest s htl
      exact ⟨List.mem_cons_of_mem _ ih.1, fun _ hc => by rw [ih.2] at hc; cases hc⟩
  | tr :: rest, k + 1, c, hidx, s, h => by
    simp only [attachCutAt, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨List.mem_cons_self, fun _ hc => by cases hc⟩
    · have ih := attachCutAt_mem_some rest k c (by simp at hidx; omega) s htl
      exact ⟨List.mem_cons_of_mem _ ih.1, fun c' hc => by
        obtain ⟨h1, h2⟩ := ih.2 c' hc
        exact ⟨h1, h2⟩⟩

/-- Physical semantic binding between a concrete adjacent two-deep cover `D`
(with `bridge: TwoDeepBridge D`) and an active bucket DP record `bktDP` inside
`cert: D2BundleCert`:
supplies ONLY:
- the balanced `GlobalDualWeights D` (`W`, `hpsi`),
- the certified `Oracles.PhysicalBridge` oracle `O: D2PhysicalOracleCert D cert`,
- the concrete sector paths `sec0Path`, `sec1Path`, join `jn`, and `e1` cut placement
  `cutLoc` inside `bktDP`,
- and the real physical face/boundary decomposition inequality (which itself can
  be constructed directly from an explicit face/boundary partition + Delaunay
  and Eq. (7)-(8) cuts via `D2PhysicalBinding.ofPartitionDecomp`).

Every DP integer weight, `ValidSectorStep`, `D2OracleValid`, `cut_budget`,
`fanX_valid`, `fanY_valid`, `join_active`, and `dual_decomposition` of
`FlowAndDPRealization.D2Realization` is then proved AUTOMATICALLY by
`d2Realization_of_cover`. -/
structure D2PhysicalBinding (D : RadialStrictVoronoiCover 30 radius)
    (cert : D2BundleCert) (bktDP : D2BucketDP) (bridge : TwoDeepBridge D) where
  W : GlobalDualWeights D
  hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0
  oracleCert : D2PhysicalOracleCert D cert
  jn : D2JoinSpec
  jn_mem : jn ∈ bktDP.joins.toList
  sec0Path : List D2SectorTrans
  sec1Path : List D2SectorTrans
  sec0_sub : IsSubseq sec0Path bktDP.sec0Trans.toList
  sec1_sub : IsSubseq sec1Path bktDP.sec1Trans.toList
  sec0_walk :
    sec0Path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
      some jn.end0
  sec1_walk :
    sec1Path.foldl (fun cur tr => if cur == some tr.src then some tr.dst else none) (some 0) =
      some jn.end1
  ears_total :
    (sec0Path.map fun tr => blockEarDelta tr.blockKind).sum +
      (sec1Path.map fun tr => blockEarDelta tr.blockKind).sum = bktDP.eTot
  h3_active :
    3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true
  cutLoc : Option D2CutPlacement
  cut_valid :
    match cert.e1Flag, cutLoc with
    | false, none => True
    | true, some (.sec0 idx c) =>
        ∃ hidx : idx < sec0Path.length,
          c ∈ sec0Path[idx].cutOpts.toList ∧
          c.ordFaceIdx ∈ sec0Path[idx].faceIdxs.toList ∧
          c.ordBndIdx ∈ sec0Path[idx].bndIdxs.toList
    | true, some (.sec1 idx c) =>
        ∃ hidx : idx < sec1Path.length,
          c ∈ sec1Path[idx].cutOpts.toList ∧
          c.ordFaceIdx ∈ sec1Path[idx].faceIdxs.toList ∧
          c.ordBndIdx ∈ sec1Path[idx].bndIdxs.toList
    | true, some (.portX c) =>
        let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
        c ∈ fanX.cutOpts.toList ∧ c.ordFaceIdx ∈ fanX.faceIdxs.toList ∧ c.ordBndIdx ∈ fanX.bndIdxs.toList
    | true, some (.portY c) =>
        let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
        c ∈ fanY.cutOpts.toList ∧ c.ordFaceIdx ∈ fanY.faceIdxs.toList ∧ c.ordBndIdx ∈ fanY.bndIdxs.toList
    | _, _ => False
  real_decomposition :
    let sec0Steps := attachCutAt sec0Path (D2CutPlacement.optSec0 cutLoc)
    let sec1Steps := attachCutAt sec1Path (D2CutPlacement.optSec1 cutLoc)
    let fanXCut := D2CutPlacement.optPortX cutLoc
    let fanYCut := D2CutPlacement.optPortY cutLoc
    let fanX := bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩
    let fanY := bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
    (bktDP.baseFaceIdxs.toList.map oracleCert.faceVal).sum +
      (if bktDP.basePiAngleNum == 0 then 0
       else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
      (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
      (sec0Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
      (sec1Steps.map fun s => evalD2StepReal cert oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal s.1 s.2).sum +
      evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanX fanXCut +
      evalD2EndpointFanReal oracleCert.faceVal oracleCert.bndOrdVal oracleCert.bndCutVal fanY fanYCut

/-- **Atomic Partition-to-Real-Decomposition Helper**:
if `D`'s physical face + boundary sum plus nonnegative Delaunay opposite-angle
slacks (`delaunay_cut_nonneg`) and nonnegative Eq. (7)-(8) bridge-midpoint
slacks (`d2_bridge_midpoint_eq78_nonneg`) is bounded by the exact sum of base,
sector-0, sector-1, and port-`X`/port-`Y` real evaluations, then
`D2PhysicalBinding.real_decomposition` holds automatically. -/
theorem real_decomposition_of_cut_slacks {D : RadialStrictVoronoiCover 30 radius}
    {W : GlobalDualWeights D}
    {rhs delaunaySlack eq78Slack : ℝ}
    (hDel : 0 ≤ delaunaySlack)
    (hEq78 : 0 ≤ eq78Slack)
    (hPart : (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) +
        delaunaySlack + eq78Slack ≤ rhs) :
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤ rhs := by
  linarith

/-- Internal core theorem synthesizing all `Prop`-level DP path, cut-budget,
endpoint-fan, and real-to-integer decomposition proofs from `D2PhysicalBinding`
(avoiding large elimination from `Prop` into `Type`). -/
theorem d2PhysicalBinding_core {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) {bridge : TwoDeepBridge D}
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (B : D2PhysicalBinding D cert bktDP bridge) :
    let opt0 : Option (Nat × D2CutOption) := D2CutPlacement.optSec0 B.cutLoc
    let opt1 : Option (Nat × D2CutOption) := D2CutPlacement.optSec1 B.cutLoc
    let fanXCut : Option D2CutOption := D2CutPlacement.optPortX B.cutLoc
    let fanYCut : Option D2CutOption := D2CutPlacement.optPortY B.cutLoc
    let sec0Steps := attachCutAt B.sec0Path opt0
    let sec1Steps := attachCutAt B.sec1Path opt1
    let path0 := annotateSectorPath cert false sec0Steps
    let path1 := annotateSectorPath cert false sec1Steps
    let cu0 : Bool := decide (sec0Steps.countP (fun s => s.2.isSome) = 1)
    let cu1 : Bool := decide (sec1Steps.countP (fun s => s.2.isSome) = 1)
    let cx : Bool := fanXCut.isSome
    let cy : Bool := fanYCut.isSome
    ∃ wx wy : Int,
      ((bktDP.sec0Nodes.getD B.jn.end0 ⟨0, false, #[]⟩).eCur +
          (bktDP.sec1Nodes.getD B.jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
        (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
          (bktDP.sec0Nodes.getD B.jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
          (bktDP.sec1Nodes.getD B.jn.end1 ⟨0, false, #[]⟩).hasH3 = true)) ∧
      IsSubseq (path0.map Prod.fst) bktDP.sec0Trans.toList ∧
      IsSubseq (path1.map Prod.fst) bktDP.sec1Trans.toList ∧
      (∀ p ∈ path0, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ p ∈ path1, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      path0.foldl
        (fun cur p => if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
        (some (0, false)) = some (B.jn.end0, cu0) ∧
      path1.foldl
        (fun cur p => if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
        (some (0, false)) = some (B.jn.end1, cu1) ∧
      (if cert.e1Flag then
        (cu0 = true ∧ cu1 = false ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = true ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = true ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = true)
       else
        cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = false) ∧
      (∀ vx0 optVx1,
        evalD2FanWeight cert (bktDP.fansX.getD B.jn.fanXIdx ⟨#[], #[], #[], #[]⟩) = some (vx0, optVx1) →
        (cx = false ∧ wx = vx0) ∨ (cx = true ∧ optVx1 = some wx)) ∧
      (∀ vy0 optVy1,
        evalD2FanWeight cert (bktDP.fansY.getD B.jn.fanYIdx ⟨#[], #[], #[], #[]⟩) = some (vy0, optVy1) →
        (cy = false ∧ wy = vy0) ∨ (cy = true ∧ optVy1 = some wy)) ∧
      ((∑ f : D.Face, dualFaceWeight B.W f) + (∑ k : Fin D.B, dualBoundaryWeight B.W k) -
          2 * Real.pi * B.W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, B.W.p v) ≤
        (bktDP.baseFaceIdxs.toList.map B.oracleCert.faceVal).sum +
          (if bktDP.basePiAngleNum == 0 then 0
           else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
          (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
          (((path0.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
          (((path1.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
          (wx : ℝ) / (S : ℝ) + (wy : ℝ) / (S : ℝ)) := by
  intro opt0 opt1 fanXCut fanYCut sec0Steps sec1Steps path0 path1 cu0 cu1 cx cy
  obtain ⟨hdenPos, _, hBktOk⟩ := checkD2Bundle_extract hBundle hMem
  have hdenNe : cert.den ≠ 0 := ne_of_gt hdenPos
  have hBktSplit := hBktOk
  unfold checkD2BucketDP at hBktSplit
  simp only [Bool.and_eq_true] at hBktSplit
  have hcons0 := hBktSplit.1.1.1.1.2
  have hcons1 := hBktSplit.1.1.1.2
  have htel0 := d2_sector_path_flux_telescoping hcons0 B.sec0Path B.jn.end0
    (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_of_isSubseq B.sec0_sub) B.sec0_walk
  have htel1 := d2_sector_path_flux_telescoping hcons1 B.sec1Path B.jn.end1
    (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_of_isSubseq B.sec1_sub) B.sec1_walk
  have hJoinAct :
      (bktDP.sec0Nodes.getD B.jn.end0 ⟨0, false, #[]⟩).eCur +
        (bktDP.sec1Nodes.getD B.jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
      (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
        (bktDP.sec0Nodes.getD B.jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
        (bktDP.sec1Nodes.getD B.jn.end1 ⟨0, false, #[]⟩).hasH3 = true) :=
    ⟨by rw [← htel0.2.1, ← htel1.2.1]; exact B.ears_total, B.h3_active⟩
  have horacle : D2OracleValid cert B.oracleCert.faceVal B.oracleCert.bndOrdVal B.oracleCert.bndCutVal :=
    B.oracleCert.toOracleValid hT.1
  obtain ⟨hEval0, hEval1⟩ := checkD2BucketDP_trans_eval_some hBktOk
  obtain ⟨⟨vx0, optVx1, hfx⟩, ⟨vy0, optVy1, hfy⟩⟩ :=
    checkD2BucketDP_join_fans_some hBktOk B.jn_mem hJoinAct
  have hsteps0_eval : ∀ s ∈ sec0Steps, ∃ w0 optW1, evalD2TransWeight cert s.1 = some (w0, optW1) := by
    intro s hs
    have hm : s.1 ∈ B.sec0Path := by
      have hfst : s.1 ∈ sec0Steps.map Prod.fst := List.mem_map.mpr ⟨s, hs, rfl⟩
      rwa [attachCutAt_map_fst] at hfst
    exact hEval0 s.1 (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_of_isSubseq B.sec0_sub _ hm)
  have hsteps1_eval : ∀ s ∈ sec1Steps, ∃ w0 optW1, evalD2TransWeight cert s.1 = some (w0, optW1) := by
    intro s hs
    have hm : s.1 ∈ B.sec1Path := by
      have hfst : s.1 ∈ sec1Steps.map Prod.fst := List.mem_map.mpr ⟨s, hs, rfl⟩
      rwa [attachCutAt_map_fst] at hfst
    exact hEval1 s.1 (DiskCovering.N30.Lower.Residual.FlowDuality.Realization.mem_of_isSubseq B.sec1_sub _ hm)
  have hsteps0_cut : ∀ s ∈ sec0Steps, ∀ c, s.2 = some c →
      cert.e1Flag = true ∧ c ∈ s.1.cutOpts.toList ∧
      c.ordFaceIdx ∈ s.1.faceIdxs.toList ∧ c.ordBndIdx ∈ s.1.bndIdxs.toList := by
    intro s hs c hsc
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        have hs' : s ∈ attachCutAt B.sec0Path none := by
          simpa [sec0Steps, opt0, D2CutPlacement.optSec0, hcl] using hs
        have hnone := (attachCutAt_mem_none B.sec0Path s hs').2
        rw [hnone] at hsc; cases hsc
      | some loc =>
        rw [hcl] at hcv
        cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | sec0 idx c0 =>
          obtain ⟨hidx, hc1, hc2, hc3⟩ := hcv
          have hs' : s ∈ attachCutAt B.sec0Path (some (idx, c0)) := by
            simpa [sec0Steps, opt0, D2CutPlacement.optSec0, hcl] using hs
          obtain ⟨_, hmatch⟩ := attachCutAt_mem_some B.sec0Path idx c0 hidx s hs'
          obtain ⟨hs1, hceq⟩ := hmatch c hsc
          subst hceq
          exact ⟨rfl, hs1 ▸ hc1, hs1 ▸ hc2, hs1 ▸ hc3⟩
        | sec1 _ _ =>
          have hs' : s ∈ attachCutAt B.sec0Path none := by
            simpa [sec0Steps, opt0, D2CutPlacement.optSec0, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec0Path s hs').2
          rw [hnone] at hsc; cases hsc
        | portX _ =>
          have hs' : s ∈ attachCutAt B.sec0Path none := by
            simpa [sec0Steps, opt0, D2CutPlacement.optSec0, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec0Path s hs').2
          rw [hnone] at hsc; cases hsc
        | portY _ =>
          have hs' : s ∈ attachCutAt B.sec0Path none := by
            simpa [sec0Steps, opt0, D2CutPlacement.optSec0, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec0Path s hs').2
          rw [hnone] at hsc; cases hsc
  have hsteps1_cut : ∀ s ∈ sec1Steps, ∀ c, s.2 = some c →
      cert.e1Flag = true ∧ c ∈ s.1.cutOpts.toList ∧
      c.ordFaceIdx ∈ s.1.faceIdxs.toList ∧ c.ordBndIdx ∈ s.1.bndIdxs.toList := by
    intro s hs c hsc
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        have hs' : s ∈ attachCutAt B.sec1Path none := by
          simpa [sec1Steps, opt1, D2CutPlacement.optSec1, hcl] using hs
        have hnone := (attachCutAt_mem_none B.sec1Path s hs').2
        rw [hnone] at hsc; cases hsc
      | some loc =>
        rw [hcl] at hcv
        cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | sec1 idx c1 =>
          obtain ⟨hidx, hc1, hc2, hc3⟩ := hcv
          have hs' : s ∈ attachCutAt B.sec1Path (some (idx, c1)) := by
            simpa [sec1Steps, opt1, D2CutPlacement.optSec1, hcl] using hs
          obtain ⟨_, hmatch⟩ := attachCutAt_mem_some B.sec1Path idx c1 hidx s hs'
          obtain ⟨hs1, hceq⟩ := hmatch c hsc
          subst hceq
          exact ⟨rfl, hs1 ▸ hc1, hs1 ▸ hc2, hs1 ▸ hc3⟩
        | sec0 _ _ =>
          have hs' : s ∈ attachCutAt B.sec1Path none := by
            simpa [sec1Steps, opt1, D2CutPlacement.optSec1, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec1Path s hs').2
          rw [hnone] at hsc; cases hsc
        | portX _ =>
          have hs' : s ∈ attachCutAt B.sec1Path none := by
            simpa [sec1Steps, opt1, D2CutPlacement.optSec1, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec1Path s hs').2
          rw [hnone] at hsc; cases hsc
        | portY _ =>
          have hs' : s ∈ attachCutAt B.sec1Path none := by
            simpa [sec1Steps, opt1, D2CutPlacement.optSec1, hcl] using hs
          have hnone := (attachCutAt_mem_none B.sec1Path s hs').2
          rw [hnone] at hsc; cases hsc
  have hcnt0 : sec0Steps.countP (fun s => s.2.isSome) =
      match B.cutLoc with | some (.sec0 _ _) => 1 | _ => 0 := by
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => simp [sec0Steps, opt0, D2CutPlacement.optSec0, hcl, attachCutAt_countP_none]
      | some loc => rw [hcl] at hcv; cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | sec0 idx c0 =>
          obtain ⟨hidx, _⟩ := hcv
          simp only [sec0Steps, opt0, D2CutPlacement.optSec0, hcl]
          exact attachCutAt_countP_some B.sec0Path idx c0 hidx
        | sec1 _ _ => simp [sec0Steps, opt0, D2CutPlacement.optSec0, hcl, attachCutAt_countP_none]
        | portX _ => simp [sec0Steps, opt0, D2CutPlacement.optSec0, hcl, attachCutAt_countP_none]
        | portY _ => simp [sec0Steps, opt0, D2CutPlacement.optSec0, hcl, attachCutAt_countP_none]
  have hcnt1 : sec1Steps.countP (fun s => s.2.isSome) =
      match B.cutLoc with | some (.sec1 _ _) => 1 | _ => 0 := by
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => simp [sec1Steps, opt1, D2CutPlacement.optSec1, hcl, attachCutAt_countP_none]
      | some loc => rw [hcl] at hcv; cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | sec1 idx c1 =>
          obtain ⟨hidx, _⟩ := hcv
          simp only [sec1Steps, opt1, D2CutPlacement.optSec1, hcl]
          exact attachCutAt_countP_some B.sec1Path idx c1 hidx
        | sec0 _ _ => simp [sec1Steps, opt1, D2CutPlacement.optSec1, hcl, attachCutAt_countP_none]
        | portX _ => simp [sec1Steps, opt1, D2CutPlacement.optSec1, hcl, attachCutAt_countP_none]
        | portY _ => simp [sec1Steps, opt1, D2CutPlacement.optSec1, hcl, attachCutAt_countP_none]
  have hcnt0_or : sec0Steps.countP (fun s => s.2.isSome) = 0 ∨
      (false = false ∧ sec0Steps.countP (fun s => s.2.isSome) = 1) := by
    rw [hcnt0]; cases B.cutLoc with | none => left; rfl | some loc => cases loc <;> simp
  have hcnt1_or : sec1Steps.countP (fun s => s.2.isSome) = 0 ∨
      (false = false ∧ sec1Steps.countP (fun s => s.2.isSome) = 1) := by
    rw [hcnt1]; cases B.cutLoc with | none => left; rfl | some loc => cases loc <;> simp
  have hsp0 := annotateSectorPath_spec cert hdenNe horacle sec0Steps 0 B.jn.end0 false
    hsteps0_eval hsteps0_cut hcnt0_or (by rw [attachCutAt_map_fst]; exact B.sec0_walk)
  have hsp1 := annotateSectorPath_spec cert hdenNe horacle sec1Steps 0 B.jn.end1 false
    hsteps1_eval hsteps1_cut hcnt1_or (by rw [attachCutAt_map_fst]; exact B.sec1_walk)
  have hfanX_opt :
      ∃ wx : Int,
        ((cx = false ∧ wx = vx0) ∨ (cx = true ∧ optVx1 = some wx)) ∧
        evalD2EndpointFanReal B.oracleCert.faceVal B.oracleCert.bndOrdVal B.oracleCert.bndCutVal
          (bktDP.fansX.getD B.jn.fanXIdx ⟨#[], #[], #[], #[]⟩) fanXCut ≤ (wx : ℝ) / (S : ℝ) := by
    have hfw := evalD2FanReal_le_weights horacle hfx
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        exact ⟨vx0, Or.inl ⟨by simp [cx, fanXCut, D2CutPlacement.optPortX, hcl], rfl⟩,
          by simpa [evalD2EndpointFanReal, fanXCut, D2CutPlacement.optPortX, hcl] using hfw.1⟩
      | some loc => rw [hcl] at hcv; cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | portX c =>
          obtain ⟨hc1, hc2, hc3⟩ := hcv
          have hne : (bktDP.fansX.getD B.jn.fanXIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ≠ [] :=
            fun h => by rw [h] at hc1; cases hc1
          obtain ⟨vx1, hvx1⟩ := evalD2FanWeight_cut_some hfx he1 hne
          exact ⟨vx1, Or.inr ⟨by simp [cx, fanXCut, D2CutPlacement.optPortX, hcl], hvx1⟩, by
            simpa [evalD2EndpointFanReal, fanXCut, D2CutPlacement.optPortX, hcl] using
              hfw.2 vx1 hvx1 c hc1 hc2 hc3⟩
        | sec0 _ _ =>
          exact ⟨vx0, Or.inl ⟨by simp [cx, fanXCut, D2CutPlacement.optPortX, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanXCut, D2CutPlacement.optPortX, hcl] using hfw.1⟩
        | sec1 _ _ =>
          exact ⟨vx0, Or.inl ⟨by simp [cx, fanXCut, D2CutPlacement.optPortX, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanXCut, D2CutPlacement.optPortX, hcl] using hfw.1⟩
        | portY _ =>
          exact ⟨vx0, Or.inl ⟨by simp [cx, fanXCut, D2CutPlacement.optPortX, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanXCut, D2CutPlacement.optPortX, hcl] using hfw.1⟩
  have hfanY_opt :
      ∃ wy : Int,
        ((cy = false ∧ wy = vy0) ∨ (cy = true ∧ optVy1 = some wy)) ∧
        evalD2EndpointFanReal B.oracleCert.faceVal B.oracleCert.bndOrdVal B.oracleCert.bndCutVal
          (bktDP.fansY.getD B.jn.fanYIdx ⟨#[], #[], #[], #[]⟩) fanYCut ≤ (wy : ℝ) / (S : ℝ) := by
    have hfw := evalD2FanReal_le_weights horacle hfy
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none =>
        exact ⟨vy0, Or.inl ⟨by simp [cy, fanYCut, D2CutPlacement.optPortY, hcl], rfl⟩,
          by simpa [evalD2EndpointFanReal, fanYCut, D2CutPlacement.optPortY, hcl] using hfw.1⟩
      | some loc => rw [hcl] at hcv; cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => rw [hcl] at hcv; cases hcv
      | some loc =>
        rw [hcl] at hcv
        cases loc with
        | portY c =>
          obtain ⟨hc1, hc2, hc3⟩ := hcv
          have hne : (bktDP.fansY.getD B.jn.fanYIdx ⟨#[], #[], #[], #[]⟩).cutOpts.toList ≠ [] :=
            fun h => by rw [h] at hc1; cases hc1
          obtain ⟨vy1, hvy1⟩ := evalD2FanWeight_cut_some hfy he1 hne
          exact ⟨vy1, Or.inr ⟨by simp [cy, fanYCut, D2CutPlacement.optPortY, hcl], hvy1⟩, by
            simpa [evalD2EndpointFanReal, fanYCut, D2CutPlacement.optPortY, hcl] using
              hfw.2 vy1 hvy1 c hc1 hc2 hc3⟩
        | sec0 _ _ =>
          exact ⟨vy0, Or.inl ⟨by simp [cy, fanYCut, D2CutPlacement.optPortY, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanYCut, D2CutPlacement.optPortY, hcl] using hfw.1⟩
        | sec1 _ _ =>
          exact ⟨vy0, Or.inl ⟨by simp [cy, fanYCut, D2CutPlacement.optPortY, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanYCut, D2CutPlacement.optPortY, hcl] using hfw.1⟩
        | portX _ =>
          exact ⟨vy0, Or.inl ⟨by simp [cy, fanYCut, D2CutPlacement.optPortY, hcl], rfl⟩,
            by simpa [evalD2EndpointFanReal, fanYCut, D2CutPlacement.optPortY, hcl] using hfw.1⟩
  obtain ⟨wx, hwxValid, hwxLe⟩ := hfanX_opt
  obtain ⟨wy, hwyValid, hwyLe⟩ := hfanY_opt
  have hcutBudget :
      if cert.e1Flag then
        (cu0 = true ∧ cu1 = false ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = true ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = true ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = true)
      else
        cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = false := by
    have hcv := B.cut_valid
    cases he1 : cert.e1Flag with
    | false =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => simp [cu0, cu1, cx, cy, fanXCut, fanYCut, D2CutPlacement.optPortX,
          D2CutPlacement.optPortY, hcnt0, hcnt1, hcl]
      | some loc => rw [hcl] at hcv; cases loc <;> cases hcv
    | true =>
      rw [he1] at hcv
      cases hcl : B.cutLoc with
      | none => rw [hcl] at hcv; cases hcv
      | some loc =>
        cases loc <;> simp [cu0, cu1, cx, cy, fanXCut, fanYCut, D2CutPlacement.optPortX,
          D2CutPlacement.optPortY, hcnt0, hcnt1, hcl]
  refine ⟨wx, wy, hJoinAct,
    by rw [hsp0.1, attachCutAt_map_fst]; exact B.sec0_sub,
    by rw [hsp1.1, attachCutAt_map_fst]; exact B.sec1_sub,
    hsp0.2.1, hsp1.2.1,
    by simpa [cu0] using hsp0.2.2.1,
    by simpa [cu1] using hsp1.2.2.1,
    hcutBudget,
    fun vx0' optVx1' hfx' => by
      have heq := Option.some.inj (hfx'.symm.trans hfx)
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hwxValid,
    fun vy0' optVy1' hfy' => by
      have heq := Option.some.inj (hfy'.symm.trans hfy)
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hwyValid,
    ?_⟩
  have hdec := B.real_decomposition
  dsimp only at hdec
  linarith [hdec, hsp0.2.2.2, hsp1.2.2.2, hwxLe, hwyLe]

/-- **Forward `D2BucketRealization` Constructor Directly from Raw `D`** (works
for ALL four `e1` cut placements including `portX` and `portY`, independent of
`MatchesD2Bucket`):
automatically derives `join_active` from `d2_sector_path_flux_telescoping`,
constructs both annotated sector DP paths, proves `ValidSectorStep`, `cut_budget`,
`fanX_valid`, `fanY_valid`, `D2OracleValid`, and `telescoping`. -/
def d2BucketRealization_of_cover {D : RadialStrictVoronoiCover 30 radius}
    (hT : ResidualTarget D) {bridge : TwoDeepBridge D}
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (B : D2PhysicalBinding D cert bktDP bridge) :
    D2BucketRealization cert bktDP :=
  let opt0 : Option (Nat × D2CutOption) := D2CutPlacement.optSec0 B.cutLoc
  let opt1 : Option (Nat × D2CutOption) := D2CutPlacement.optSec1 B.cutLoc
  let fanXCut : Option D2CutOption := D2CutPlacement.optPortX B.cutLoc
  let fanYCut : Option D2CutOption := D2CutPlacement.optPortY B.cutLoc
  let sec0Steps := attachCutAt B.sec0Path opt0
  let sec1Steps := attachCutAt B.sec1Path opt1
  let path0 := annotateSectorPath cert false sec0Steps
  let path1 := annotateSectorPath cert false sec1Steps
  let cu0 : Bool := decide (sec0Steps.countP (fun s => s.2.isSome) = 1)
  let cu1 : Bool := decide (sec1Steps.countP (fun s => s.2.isSome) = 1)
  let cx : Bool := fanXCut.isSome
  let cy : Bool := fanYCut.isSome
  let hcore := d2PhysicalBinding_core hT hBundle hMem B
  let wx := hcore.choose
  let wy := hcore.choose_spec.choose
  let hc := hcore.choose_spec.choose_spec
  {
    faceVal := B.oracleCert.faceVal
    bndOrdVal := B.oracleCert.bndOrdVal
    bndCutVal := B.oracleCert.bndCutVal
    oracle := B.oracleCert.toOracleValid hT.1
    jn := B.jn
    jn_mem := B.jn_mem
    join_active := hc.1
    path0 := path0
    path1 := path1
    cu0 := cu0
    cu1 := cu1
    cx := cx
    cy := cy
    path0_sub := hc.2.1
    path1_sub := hc.2.2.1
    path0_steps := hc.2.2.2.1
    path1_steps := hc.2.2.2.2.1
    path0_walk := hc.2.2.2.2.2.1
    path1_walk := hc.2.2.2.2.2.2.1
    cut_budget := hc.2.2.2.2.2.2.2.1
    fanXWeight := wx
    fanYWeight := wy
    fanX_valid := hc.2.2.2.2.2.2.2.2.1
    fanY_valid := hc.2.2.2.2.2.2.2.2.2.1
    telescoping := le_trans (global_telescoping_nonneg D hT.1 B.W B.hpsi)
      hc.2.2.2.2.2.2.2.2.2.2
  }

/-- **Forward `FlowAndDPRealization.D2Realization D cert bktDP` Constructor from Raw `D`**:
constructs every field of `FlowAndDPRealization.D2Realization D cert bktDP`
directly from `D: RadialStrictVoronoiCover 30 radius`, `hT: ResidualTarget D`,
`hReg: RegimeD2 D`, `bridge: TwoDeepBridge D`, `hBundle: checkD2Bundle cert = true`,
`hMem: bktDP ∈ cert.bucketDPs.toList`, `hMatch: MatchesD2Bucket D cert bktDP bridge`,
and `B: D2PhysicalBinding D cert bktDP bridge`. -/
def d2Realization_of_cover (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (hMatch : MatchesD2Bucket D cert bktDP bridge)
    (B : D2PhysicalBinding D cert bktDP bridge) :
    D2Realization D cert bktDP :=
  let opt0 : Option (Nat × D2CutOption) := D2CutPlacement.optSec0 B.cutLoc
  let opt1 : Option (Nat × D2CutOption) := D2CutPlacement.optSec1 B.cutLoc
  let fanXCut : Option D2CutOption := D2CutPlacement.optPortX B.cutLoc
  let fanYCut : Option D2CutOption := D2CutPlacement.optPortY B.cutLoc
  let sec0Steps := attachCutAt B.sec0Path opt0
  let sec1Steps := attachCutAt B.sec1Path opt1
  let path0 := annotateSectorPath cert false sec0Steps
  let path1 := annotateSectorPath cert false sec1Steps
  let cu0 : Bool := decide (sec0Steps.countP (fun s => s.2.isSome) = 1)
  let cu1 : Bool := decide (sec1Steps.countP (fun s => s.2.isSome) = 1)
  let cx : Bool := fanXCut.isSome
  let cy : Bool := fanYCut.isSome
  let hcore := d2PhysicalBinding_core hT hBundle hMem B
  let wx := hcore.choose
  let wy := hcore.choose_spec.choose
  let hc := hcore.choose_spec.choose_spec
  D2Realization.ofOracleCert hT.1 hReg bridge hMatch B.W B.hpsi B.oracleCert
    B.jn B.jn_mem hc.1 path0 path1 cu0 cu1 cx cy
    hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.1 wx wy hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1
    hc.2.2.2.2.2.2.2.2.2.2

/-! ## Section 6: Unconditional Forward Exclusion Theorems & Pure-Kernel Self-Check -/

/-- **Unconditional Forward Two-Deep Exclusion Theorem (`d2_cover_excluded_of_bundles`)**:
on ANY `D: RadialStrictVoronoiCover 30 radius` with `ResidualTarget D` and
`RegimeD2 D`, splits via `twoDeepDecomposition_of_cover` into:
- non-adjacent `{u, v} ∉ voronoiEdges D.center` (refuted by `hNonAdj`), or
- adjacent `{u, v} ∈ voronoiEdges D.center` (`TwoDeepBridge.ofAdjacent`), where
  `d2Realization_of_cover` constructs `FlowAndDPRealization.D2Realization D cert bktDP`
  and directly invokes `FlowAndDPRealization.d2_physical_family_excluded` -> `False`. -/
theorem d2_cover_excluded_of_bundles (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {expectedBkts : List D2Bucket} {bundles : List D2BundleCert}
    (hPart : checkD2BundlePartition expectedBkts bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hNonAdj : NonAdjacentTwoDeep D → False)
    (hAdj : ∀ bridge : TwoDeepBridge D,
      ∃ b ∈ expectedBkts,
        ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
          bktDP.bucket = b →
          MatchesD2Bucket D cert bktDP bridge ∧
          Nonempty (D2PhysicalBinding D cert bktDP bridge)) : False := by
  cases hdec : twoDeepDecomposition_of_cover D hReg.2.1 with
  | nonAdjacent sep => exact hNonAdj sep
  | adjacent bridge =>
    obtain ⟨b, hbIn, hBind⟩ := hAdj bridge
    exact d2_physical_family_excluded D hT hReg hPart hAllBundles hbIn
      (fun cert hcert bktDP hbkt heq =>
        let hB := hBind cert hcert bktDP hbkt heq
        let B := Classical.choice hB.2
        d2Realization_of_cover D hT hReg bridge (List.all_eq_true.mp hAllBundles cert hcert) hbkt hB.1 B)

/-- **Forward Two-Deep Exclusion via `enumerateD2Buckets` Completeness**:
connects `PhysicalD2SectorLayout.canonicalBucket_mem_enumerateD2Buckets` directly
into `d2_physical_family_excluded` (covering both exact canonical buckets and
their dihedral mirror orbits without requiring external bucket enumeration). -/
theorem d2_cover_excluded_of_enum_bundles (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {aPairs : Array (Nat × Nat)} {gMaxCore gMaxTip gMinMax : Nat}
    {allowC4 allowC6 : Bool} {e1Flag : Bool}
    {bkts : Array D2Bucket} {bundles : List D2BundleCert}
    (hEnum : enumerateD2Buckets aPairs 30 D.B gMaxCore gMaxTip gMinMax allowC4 allowC6
      (if e1Flag then 1 else 0) 1 = some bkts)
    (hPart : checkD2BundlePartition bkts.toList bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hNonAdj : NonAdjacentTwoDeep D → False)
    (hAdjLayout : ∀ bridge : TwoDeepBridge D,
      let S := TwoDeepSectorData.ofBridge D bridge
      ∃ L : PhysicalD2SectorLayout D bridge S,
        L.e1Flag = e1Flag ∧
        (L.toBucket.canonicalize.a0, L.toBucket.canonicalize.a1) ∈ aPairs.toList ∧
        L.gXEff ≤ gMaxCore ∧ L.gYEff ≤ gMaxCore ∧
        (∀ r : Fin S.a0, match L.blockKind0 r with
          | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true) ∧
        (∀ r : Fin S.a1, match L.blockKind1 r with
          | .c2 => True | .c4 => allowC4 = true | .c6 _ => allowC6 = true) ∧
        L.L0 ≤ (S.a0 - 1) * gMaxCore + L.pockets0.card * gMaxTip ∧
        L.L1 ≤ (S.a1 - 1) * gMaxCore + L.pockets1.card * gMaxTip ∧
        (gMinMax = 0 ∨ gMinMax ≤ L.gXEff ∨ gMinMax ≤ L.gYEff ∨
          (2 ≤ S.a0 ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxCore) ∨
          (2 ≤ S.a1 ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxCore) ∨
          (1 ≤ L.pockets0.card ∧ gMinMax ≤ L.L0 ∧ gMinMax ≤ gMaxTip) ∨
          (1 ≤ L.pockets1.card ∧ gMinMax ≤ L.L1 ∧ gMinMax ≤ gMaxTip)) ∧
        (∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
          bktDP.bucket = L.toBucket.canonicalize →
          Nonempty (D2PhysicalBinding D cert bktDP bridge))) : False := by
  have hPairsLe : ∀ p ∈ aPairs.toList, p.1 + p.2 ≤ 30 - D.B - 2 :=
    (enumerateD2Buckets_sound hEnum).2.2.2.2.1
  cases hdec : twoDeepDecomposition_of_cover D hReg.2.1 with
  | nonAdjacent sep => exact hNonAdj sep
  | adjacent bridge =>
    obtain ⟨L, he1Eq, hPairMem, hgX, hgY, hA0, hA1, hL0, hL1, hMM, hBind⟩ := hAdjLayout bridge
    obtain ⟨bkts', hEnum', hbMem⟩ := L.canonicalBucket_mem_enumerateD2Buckets hReg hPairsLe
      hPairMem hgX hgY hA0 hA1 hL0 hL1 hMM
    rw [he1Eq] at hEnum'
    have hEqBkts : bkts' = bkts := Option.some.inj (hEnum'.symm.trans hEnum)
    subst hEqBkts
    exact d2_bucket_partition_excluded hPart hAllBundles hbMem
      (fun cert hcert bktDP hbkt heq =>
        let B := Classical.choice (hBind cert hcert bktDP hbkt heq)
        d2BucketRealization_of_cover hT (List.all_eq_true.mp hAllBundles cert hcert) hbkt B)

/-- **Forward Two-Deep Exclusion with `exclBkts` Complement** (directly invokes
`FlowAndDPRealization.d2_physical_family_complement_excluded`). -/
theorem d2_cover_excluded_of_complement_bundles (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hReg : RegimeD2 D)
    {expectedBkts : List D2Bucket} {bundles : List D2BundleCert} {excl : List D2Bucket}
    (hCov : checkD2FamilyComplement expectedBkts bundles excl = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    (hNonAdj : NonAdjacentTwoDeep D → False)
    (hAdj : ∀ bridge : TwoDeepBridge D,
      ∃ b ∈ expectedBkts,
        (∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
          bktDP.bucket = b →
          MatchesD2Bucket D cert bktDP bridge ∧
          Nonempty (D2PhysicalBinding D cert bktDP bridge)) ∧
        (b ∈ excl → False)) : False := by
  cases hdec : twoDeepDecomposition_of_cover D hReg.2.1 with
  | nonAdjacent sep => exact hNonAdj sep
  | adjacent bridge =>
    obtain ⟨b, hbIn, hBind, hExcl⟩ := hAdj bridge
    exact d2_physical_family_complement_excluded D hT hReg hCov hAllBundles hbIn
      (fun cert hcert bktDP hbkt heq =>
        let hB := hBind cert hcert bktDP hbkt heq
        let B := Classical.choice hB.2
        d2Realization_of_cover D hT hReg bridge (List.all_eq_true.mp hAllBundles cert hcert) hbkt hB.1 B) hExcl

/-- **Pure-Kernel Self-Check (`decide +kernel`)**: verifies that
`TwoDeepSectorDP.sampleD2Bucket = ⟨3, 3, 5, 5, 3, 3⟩` is canonical and appears
in `enumerateD2Buckets #[(3, 3)] 30 17 3 3 3 true true 1 1`. -/
theorem sampleD2Bucket_enumerate_self_check :
    sampleD2Bucket.isCanonical = true ∧
    (match enumerateD2Buckets #[(3, 3)] 30 17 3 3 3 true true 1 1 with
     | some bkts => bkts.toList.contains sampleD2Bucket
     | none => false) = true := by
  decide +kernel

end
end DiskCovering.N30.Lower.Residual.TwoDeep.ForwardRealization
