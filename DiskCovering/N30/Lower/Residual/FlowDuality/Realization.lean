module

public import DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
public import DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
public import DiskCovering.N30.Lower.Energy.FlowDuality
public import DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
import Mathlib.Tactic

@[expose] public section

/-!
Physical realization bridges directly on any prepared strict 30-disk competitor
`D: RadialStrictVoronoiCover 30 radius` (`ResidualTarget D`), connecting the
extracted Voronoi triangulation (`VoronoiGraphExtraction`) and certified scaled
oracle bounds and global telescoping conservation (`Oracles.PhysicalBridge`) into both:

1. **Flow-Duality Realization (`FlowDuality.K4Realization`)**:
   - Concrete four-layer Delaunay face decomposition (`DDD`, `DDS`, `DSS`,
     non-deep), deep-link cyclic run-length `(n_2, n_3)` dual slack from
     `VoronoiFullStar.exists_cycle` and `FlowDuality.k4_n2_n3_cyclic_bounds`,
     and type-indexed oracle construction `K4OracleValid` from certified
     `FaceSpec`, `BoundarySpec` (`C_ij`, `D_cut`, `C_e2`, `C_leaf`), and
     `PadSpec` (`T_pad`, CCW and CW) certificates on `D`.
   - Direct `K4PhysicalRealization D cert -> FlowDuality.K4Realization cert`
     driven by `Oracles.PhysicalBridge.global_telescoping_nonneg`, yielding
     `k4_physical_slice_excluded`, `k4_physical_complement_excluded`,
     `k4_physical_union_excluded`, and `k4_physical_family_excluded`.

2. **Two-Deep Sector DP Realization (`TwoDeepSectorDP.D2BucketRealization`)**:
   - Unconditional two-deep bridge extraction (`TwoDeepBridge.ofAdjacent`) for
     any adjacent deep pair `{d_0, d_1}`: unique shared `DDS` faces `{f_X, f_Y}`,
     distinct shell ports `{p_X, p_Y}`, exact `DSS` sector face counts
     `(deg(d_0) - 2, deg(d_1) - 2)`, port fan degrees `(g(p_X), g(p_Y))`, and
     dihedral orbit symmetry.
   - Direct Eq. (7)-(8) four-segment Cauchy-midpoint chord bound on `D` via
     `TwoDeepSectorDP.eq78_cauchy_midpoint_bound` and
     `Oracles.PhysicalBridge.scaled_boundary_cycle_eq8_sum`.
   - Direct `D2Realization D cert bktDP -> TwoDeepSectorDP.D2BucketRealization`
     driven by `Oracles.PhysicalBridge.global_telescoping_nonneg`, yielding
     `d2_physical_bucket_excluded`, `d2_physical_bundle_excluded`,
     `d2_physical_family_excluded`, and `d2_physical_family_complement_excluded`.
-/

namespace DiskCovering.N30.Lower.Residual.FlowDuality.Realization

open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 ResidualTarget upperRadius_pos Q0_gt_four)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff adjacent_of_face
   interior_degree_ge_four interior_edge_second_face_of_mem deep_neighbor_mem_interior)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaledCenter scaledNormRadius scaledPolarGap lemma_B1_radial_band lemma_B4_ccw_order)
open DiskCovering.N30.Lower.Exact.FixedInterval (S FixedIv)
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv (S_pos_real)
open DiskCovering.N30.Lower.Exact.CoordinateMVT (Box1 Box2 Box3 BoxTree sinHalfSq)
open DiskCovering.N30.Lower.Residual.Oracles.BoundaryOracle
  (BoundarySpec checkBoundaryTree autoCheckBoundary chordSq_eq_cos)
open DiskCovering.N30.Lower.Residual.Oracles.FaceAndRadialOracle
  (FaceSpec PadSpec checkFaceTree autoCheckFace checkPadTree autoCheckPad)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification (ValidK1Params)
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
   attachedLeafSites singlePocketCount doublePocketCount
   ear_cap_leaf_le_B pocket_counts_le_shell actualDelaunayFaces_card
   extractK1GraphParams extractK1GraphParams_valid
   deepFaces nonDeepFaces RegimeD2)
open DiskCovering.N30.Lower.Residual.Oracles.PhysicalBridge
  (AtScaleU30 ownerStep ownerPrev IsSymmetricFaceSpec
   boundaryEdgeWeight physicalTriangleWeight physicalFaceWeight physicalPadWeight
   GlobalDualWeights dualFaceWeight dualBoundaryWeight
   sqDist_div_U_sq_eq_chordSq
   ordinary_boundary_le_of_checkTree ordinary_boundary_le_of_autoCheck
   cut_chord_le_of_checkTree cut_chord_le_of_autoCheck
   dcut_boundary_domain ce2_boundary_domain cleaf_boundary_domain
   scaled_voronoiAdjacent_sqDist_lt scaled_two_step_sqDist_lt
   physicalTriangleWeight_le_of_checkTree physicalTriangleWeight_le_of_autoCheck
   physicalFaceWeight_le_of_checkTree physicalFaceWeight_le_of_autoCheck
   physicalPadWeight_le_of_checkTree physicalPadWeight_le_of_autoCheck
   leaf_pad_shoelace_replacement subfamily_telescoping_conservation
   scaled_boundary_cycle_eq8_sum global_telescoping_nonneg)
open DiskCovering.N30.Lower.Energy.FlowDuality
  (K4Kind IntCoreTuple K4PsiBlock K4FactoredC6Cert K4TransEdge K4SliceCert
   K4OracleValid K4CoreWitness K4Realization
   matGet checkK4PsiBlock checkK4FactoredC6 checkK4Slice checkCoreUnion
   checkK4Slice_header_invariants checkK4Slice_B0_le
   evalN23Term evalK4BudgetReal evalK4BudgetReal_B0_expanded evalK4EdgeReal
   k4_n2_n3_cyclic_bounds k4_psi_block_path_le k4_factored_c6_path_le
   k4_slice_excluded k4_union_excluded k4_complement_slice_excluded)
open DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier
  (D2Bucket D2Eq8Row D2GamEntry D2SectorTrans D2JoinSpec D2BucketDP D2BundleCert
   D2OracleValid D2BucketRealization ValidSectorStep IsSubseq
   checkD2Eq8Row checkD2Bundle checkD2BucketComplement checkD2BundlePartition
   checkD2Eq8Row_sound evalD2FanWeight eq78_cauchy_midpoint_bound
   d2_sector_path_flux_telescoping two_deep_sector_dp_excluded
   d2_mirror_invariance d2_complement_excluded d2_bucket_partition_excluded)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget (IncidentFace)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (step)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Delaunay Face Layering & Deep-Link Cyclic Run-Length Bounds -/

/-- Actual Delaunay faces with all `3` vertices in `DeepSites D` (`DDD` faces). -/
def dddFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => (f.val ∩ DeepSites D).card = 3)

/-- Actual Delaunay faces with exactly `2` vertices in `DeepSites D` (`DDS` faces). -/
def ddsFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => (f.val ∩ DeepSites D).card = 2)

/-- Actual Delaunay faces with exactly `1` vertex in `DeepSites D` (`DSS` faces). -/
def dssFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => (f.val ∩ DeepSites D).card = 1)

theorem mem_dddFaces_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (f : D.Face) :
    f ∈ dddFaces D ↔ f.val ⊆ DeepSites D := by
  simp only [dddFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc
    have hsub : f.val ∩ DeepSites D ⊆ f.val := Finset.inter_subset_left
    have heq : f.val ∩ DeepSites D = f.val :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hc, f.card])
    rw [← heq]
    exact Finset.inter_subset_right
  · intro hsub
    rw [Finset.inter_eq_left.mpr hsub, f.card]

theorem mem_nonDeepFaces_iff_card_zero {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) :
    f ∈ nonDeepFaces D ↔ (f.val ∩ DeepSites D).card = 0 := by
  simp only [nonDeepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- Every vertex of any face touching a deep site is an interior site (shell or deep),
never a boundary owner. -/
theorem deep_face_vertex_mem_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {f : D.Face} (hf : f ∈ deepFaces D) {v : Fin D.m} (hv : v ∈ f.val) :
    v ∈ ShellSites D ∪ DeepSites D := by
  rw [shell_union_deep_eq_interior D]
  have hnd : ¬ Disjoint f.val (DeepSites D) := (Finset.mem_filter.mp hf).2
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨z, hzf, hzd⟩ := hnd
  by_cases hzv : z = v
  · exact hzv ▸ DeepSites_subset_interior D hzd
  · exact deep_neighbor_mem_interior D hzd (adjacent_of_face D f hzv hzf hv)

/-- Pairwise disjointness of the four face layers (`DDD`, `DDS`, `DSS`, non-deep). -/
theorem face_layers_disjoint {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Disjoint (dddFaces D) (ddsFaces D) ∧
    Disjoint (dddFaces D) (dssFaces D) ∧
    Disjoint (dddFaces D) (nonDeepFaces D) ∧
    Disjoint (ddsFaces D) (dssFaces D) ∧
    Disjoint (ddsFaces D) (nonDeepFaces D) ∧
    Disjoint (dssFaces D) (nonDeepFaces D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [dddFaces, ddsFaces, dssFaces, mem_nonDeepFaces_iff_card_zero,
      actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

/-- Exact decomposition of `deepFaces D` into `DDD ∪ DDS ∪ DSS`. -/
theorem deepFaces_eq_layers {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    deepFaces D = dddFaces D ∪ ddsFaces D ∪ dssFaces D := by
  ext f
  have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq f.card)
  simp only [deepFaces, dddFaces, ddsFaces, dssFaces, actualDelaunayFaces,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  omega

/-- Exhaustive four-layer partition of all actual Delaunay faces of `D`. -/
theorem actualDelaunayFaces_eq_layers {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    actualDelaunayFaces D = dddFaces D ∪ ddsFaces D ∪ dssFaces D ∪ nonDeepFaces D := by
  ext f
  have hle : (f.val ∩ DeepSites D).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq f.card)
  simp only [dddFaces, ddsFaces, dssFaces, mem_nonDeepFaces_iff_card_zero,
    actualDelaunayFaces, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
  omega

/-- Exact four-layer sum decomposition for any real face weight on `D`. -/
theorem sum_faces_by_layer {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (g : D.Face → ℝ) :
    (∑ f : D.Face, g f) =
      (∑ f ∈ dddFaces D, g f) + (∑ f ∈ ddsFaces D, g f) +
      (∑ f ∈ dssFaces D, g f) + (∑ f ∈ nonDeepFaces D, g f) := by
  have hd := face_layers_disjoint D
  have h12 : Disjoint (dddFaces D) (ddsFaces D) := hd.1
  have h123 : Disjoint (dddFaces D ∪ ddsFaces D) (dssFaces D) :=
    Finset.disjoint_union_left.mpr ⟨hd.2.1, hd.2.2.2.1⟩
  have h1234 : Disjoint (dddFaces D ∪ ddsFaces D ∪ dssFaces D) (nonDeepFaces D) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd.2.2.1, hd.2.2.2.2.1⟩,
      hd.2.2.2.2.2⟩
  change (∑ f ∈ actualDelaunayFaces D, g f) = _
  rw [actualDelaunayFaces_eq_layers D, Finset.sum_union h1234, Finset.sum_union h123,
    Finset.sum_union h12]

/-- Whenever `deepCount D ≤ 2`, there are zero `DDD` faces (`dddFaces D = ∅`). -/
theorem dddFaces_empty_of_deepCount_le_two {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd : deepCount D ≤ 2) :
    dddFaces D = ∅ := by
  ext f
  simp only [mem_dddFaces_iff, Finset.notMem_empty, iff_false]
  intro hsub
  have hc := Finset.card_le_card hsub
  rw [f.card, DeepSites_card] at hc
  omega

theorem attachedLeafCount_le_shellCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    attachedLeafCount D ≤ shellCount D := by
  unfold attachedLeafCount attachedLeafSites
  rw [← ShellSites_card D]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Exact shell/deep split of the interior vertex angle sum inside
`Oracles.PhysicalBridge.global_telescoping_nonneg`. -/
theorem global_telescoping_nonneg_layer_split {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0) :
    0 ≤ (∑ f ∈ dddFaces D, dualFaceWeight W f) +
        (∑ f ∈ ddsFaces D, dualFaceWeight W f) +
        (∑ f ∈ dssFaces D, dualFaceWeight W f) +
        (∑ f ∈ nonDeepFaces D, dualFaceWeight W f) +
        (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L -
        2 * Real.pi * (∑ s ∈ ShellSites D, W.p s) -
        2 * Real.pi * (∑ v ∈ DeepSites D, W.p v) := by
  have hnn := global_telescoping_nonneg D hU W hpsi
  have hface := sum_faces_by_layer D (dualFaceWeight W)
  have hint : (∑ v ∈ D.interiorSites, W.p v) =
      (∑ s ∈ ShellSites D, W.p s) + (∑ v ∈ DeepSites D, W.p v) := by
    rw [← shell_union_deep_eq_interior D, Finset.sum_union (disjoint_shell_deep D)]
  rw [hface, hint] at hnn
  linarith

/-- **Physical Deep-Link `(n_2, n_3)` Run-Length & Dual-Slack Theorem on `D`**:
around ANY deep site `v ∈ DeepSites D` with `1 ≤ deepDegree D v`, its shell-neighbor
count `n_2 = shellNeighborDegree D v` and incident `DSS`-face count
`n_3 = (incidentFaces D v ∩ dssFaces D).card` satisfy the exact cyclic bounds
`t - b ≤ n_2 ≤ t - 1` and `t - 2b ≤ n_3 ≤ t - 2` (`t = siteDegree D v`,
`b = deepDegree D v`), and therefore nonnegative dual slack against `evalN23Term`
for all nonnegative `(mu2Lo, mu2Hi, mu3Lo, mu3Hi)`. -/
theorem deep_site_n2_n3_physical_bounds {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v : Fin D.m} (hv : v ∈ DeepSites D) (hb_pos : 1 ≤ deepDegree D v) :
    let t := siteDegree D v
    let b := deepDegree D v
    let n2 := shellNeighborDegree D v
    let n3 := (incidentFaces D v ∩ dssFaces D).card
    t - b ≤ n2 ∧ n2 ≤ t - 1 ∧ t - 2 * b ≤ n3 ∧ n3 ≤ t - 2 ∧
    ∀ mu2Lo mu2Hi mu3Lo mu3Hi : Int,
      0 ≤ mu2Lo → 0 ≤ mu2Hi → 0 ≤ mu3Lo → 0 ≤ mu3Hi →
      0 ≤ (mu2Lo - mu2Hi) * (n2 : Int) + (mu3Lo - mu3Hi) * (n3 : Int) +
          evalN23Term mu2Lo mu2Hi mu3Lo mu3Hi t b := by
  intro t b n2 n3
  have hv_int : v ∈ D.interiorSites := DeepSites_subset_interior D hv
  have hv_nb : v ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (mem_interiorSites_iff D v).mp hv_int
  have ht4 : 4 ≤ t := interior_degree_ge_four D hv_int
  obtain ⟨u, F, hcyc⟩ := exists_cycle (k := t) D.normalizedCover hv_nb rfl
  have hu_inj : Function.Injective (fun i : Fin t => (u i).val) := by
    intro i j hij
    have hu_eq : u i = u j := Subtype.ext hij
    have hF : F i = F j := by rw [(hcyc i).2, (hcyc j).2, hu_eq]
    exact F.injective hF
  have hu_image : Finset.univ.image (fun i : Fin t => (u i).val) = neighbors D.center v := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact mem_neighbors.mpr (u i).property
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  let mark : Fin t → Bool := fun i => decide ((u i).val ∈ DeepSites D)
  let nextIdx : Fin t → Fin t := fun i => ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩
  have hnext_eq (i : Fin t) : nextIdx i = finRotate t i := by
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  have hmark_card : (Finset.univ.filter fun i : Fin t => mark i = true).card = b := by
    have himg : (Finset.univ.filter fun i : Fin t => mark i = true).image (fun i => (u i).val) =
        neighbors D.center v ∩ DeepSites D := by
      ext w
      rw [Finset.mem_image, Finset.mem_inter, ← hu_image, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmi : (u i).val ∈ DeepSites D := by
          have := (Finset.mem_filter.mp hi).2
          simpa [mark] using this
        exact ⟨⟨i, Finset.mem_univ i, rfl⟩, hmi⟩
      · rintro ⟨⟨i, _, rfl⟩, hd⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [mark, hd]⟩, rfl⟩
    change (Finset.univ.filter fun i : Fin t => mark i = true).card =
      (neighbors D.center v ∩ DeepSites D).card
    rw [← himg, Finset.card_image_of_injective _ hu_inj]
  have hcyc_bnds := k4_n2_n3_cyclic_bounds (t := t) (by omega) mark b hmark_card hb_pos
  have hn2_eq : (Finset.univ.filter fun i : Fin t => mark i = false).card = n2 := by
    have himg : (Finset.univ.filter fun i : Fin t => mark i = false).image (fun i => (u i).val) =
        neighbors D.center v ∩ ShellSites D := by
      ext w
      rw [Finset.mem_image, Finset.mem_inter, ← hu_image, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hnotd : (u i).val ∉ DeepSites D := by
          have := (Finset.mem_filter.mp hi).2
          simpa [mark] using this
        have hmem : (u i).val ∈ neighbors D.center v := mem_neighbors.mpr (u i).property
        have hsub := (deep_site_degree_split D hv).1 hmem
        exact ⟨⟨i, Finset.mem_univ i, rfl⟩, (Finset.mem_union.mp hsub).resolve_right hnotd⟩
      · rintro ⟨⟨i, _, rfl⟩, hs⟩
        have hnotd : (u i).val ∉ DeepSites D :=
          fun hd => Finset.disjoint_left.mp (disjoint_shell_deep D) hs hd
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [mark, hnotd]⟩, rfl⟩
    change (Finset.univ.filter fun i : Fin t => mark i = false).card =
      (neighbors D.center v ∩ ShellSites D).card
    rw [← himg, Finset.card_image_of_injective _ hu_inj]
  have hn3_eq : (Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false).card =
      n3 := by
    let S3 := Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false
    have hF_inj : Function.Injective (fun i : Fin t => (F i).val) :=
      fun i j h => F.injective (Subtype.ext h)
    have hverts (i : Fin t) : (F i).val.val = {v, (u i).val, (u (nextIdx i)).val} := by
      rw [hnext_eq i, (hcyc i).2, (step D.normalizedCover hv_nb (u i)).complete_faces, (hcyc i).1]
    have hF_img : S3.image (fun i : Fin t => (F i).val) = incidentFaces D v ∩ dssFaces D := by
      ext f
      simp only [Finset.mem_image, S3, Finset.mem_filter, Finset.mem_univ, true_and, mark,
        decide_eq_false_iff_not, Finset.mem_inter, incidentFaces, dssFaces, actualDelaunayFaces]
      constructor
      · rintro ⟨i, ⟨hu1, hu2⟩, rfl⟩
        refine ⟨(F i).property, ?_⟩
        have hinter : (F i).val.val ∩ DeepSites D = {v} := by
          rw [hverts i]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx⟩
            · rfl
            · exact (hu1 hx).elim
            · exact (hu2 hx).elim
          · rintro rfl; exact ⟨Or.inl rfl, hv⟩
        rw [hinter, Finset.card_singleton]
      · rintro ⟨hvf, hc1⟩
        let i : Fin t := F.symm ⟨f, hvf⟩
        have hFi : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hvf⟩)
        refine ⟨i, ⟨?_, ?_⟩, hFi⟩
        · intro hu1
          have hne : (u i).val ≠ v := (u i).property.1.symm
          have hsub : ({v, (u i).val} : Finset (Fin D.m)) ⊆ f.val ∩ DeepSites D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [← hFi, hverts i]
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, hv⟩
            · exact Finset.mem_inter.mpr ⟨by simp, hu1⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hne.symm, hc1] at h2
          omega
        · intro hu2
          have hne : (u (nextIdx i)).val ≠ v := (u (nextIdx i)).property.1.symm
          have hsub : ({v, (u (nextIdx i)).val} : Finset (Fin D.m)) ⊆ f.val ∩ DeepSites D := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [← hFi, hverts i]
            rcases hx with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨by simp, hv⟩
            · exact Finset.mem_inter.mpr ⟨by simp, hu2⟩
          have h2 := Finset.card_le_card hsub
          rw [Finset.card_pair hne.symm, hc1] at h2
          omega
    change S3.card = (incidentFaces D v ∩ dssFaces D).card
    rw [← hF_img, Finset.card_image_of_injective _ hF_inj]
  dsimp only at hcyc_bnds
  change t - b ≤ (Finset.univ.filter fun i : Fin t => mark i = false).card ∧
      (Finset.univ.filter fun i : Fin t => mark i = false).card ≤ t - 1 ∧
      t - 2 * b ≤ (Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false).card ∧
      (Finset.univ.filter fun i : Fin t => mark i = false ∧ mark (nextIdx i) = false).card ≤ t - 2 at hcyc_bnds
  rw [hn2_eq, hn3_eq] at hcyc_bnds
  refine ⟨hcyc_bnds.1, hcyc_bnds.2.1, hcyc_bnds.2.2.1, hcyc_bnds.2.2.2, ?_⟩
  intro mu2Lo mu2Hi mu3Lo mu3Hi h2l h2h h3l h3h
  unfold evalN23Term DiskCovering.N30.Lower.Energy.FlowDuality.n23Bounds
  dsimp only
  have hl2 : ((t - b : Nat) : Int) ≤ (n2 : Int) := by exact_mod_cast hcyc_bnds.1
  have hu2 : (n2 : Int) ≤ ((t - 1 : Nat) : Int) := by exact_mod_cast hcyc_bnds.2.1
  have hl3 : ((t - 2 * b : Nat) : Int) ≤ (n3 : Int) := by exact_mod_cast hcyc_bnds.2.2.1
  have hu3 : (n3 : Int) ≤ ((t - 2 : Nat) : Int) := by exact_mod_cast hcyc_bnds.2.2.2
  have hterm2 : 0 ≤ mu2Lo * ((n2 : Int) - ((t - b : Nat) : Int)) +
      mu2Hi * (((t - 1 : Nat) : Int) - (n2 : Int)) := by nlinarith
  have hterm3 : 0 ≤ mu3Lo * ((n3 : Int) - ((t - 2 * b : Nat) : Int)) +
      mu3Hi * (((t - 2 : Nat) : Int) - (n3 : Int)) := by nlinarith
  linarith

/-! ## Section 2: Physical Voronoi-to-Oracle Certificate Bridges -/

/-- Finite supremum over a bucket of physical instances, falling back to `fallback`
when no physical instance on `D` occupies the slot. -/
def finsetSupOr {α : Type*} (s : Finset α) (g : α → ℝ) (fallback : ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h g else fallback

theorem le_finsetSupOr {α : Type*} {s : Finset α} {g : α → ℝ} {fallback : ℝ}
    {x : α} (hx : x ∈ s) :
    g x ≤ finsetSupOr s g fallback := by
  have hne : s.Nonempty := ⟨x, hx⟩
  simp only [finsetSupOr, hne, ↓reduceDIte]
  exact Finset.le_sup' g hx

theorem finsetSupOr_le {α : Type*} {s : Finset α} {g : α → ℝ} {fallback B : ℝ}
    (hfb : fallback ≤ B) (hall : ∀ x ∈ s, g x ≤ B) :
    finsetSupOr s g fallback ≤ B := by
  by_cases hne : s.Nonempty
  · simp only [finsetSupOr, hne, ↓reduceDIte]
    exact Finset.sup'_le hne g hall
  · simp only [finsetSupOr, hne, ↓reduceDIte]
    exact hfb

/-- A concrete actual Delaunay face instance on `D` matching a `FaceSpec`. -/
structure PhysicalFaceSlot (D : RadialStrictVoronoiCover 30 radius) (sp : FaceSpec) where
  face : D.Face
  v0 : Fin D.m
  v1 : Fin D.m
  v2 : Fin D.m
  h01 : v0 ≠ v1
  h12 : v1 ≠ v2
  h02 : v0 ≠ v2
  hv0 : v0 ∈ face.val
  hv1 : v1 ∈ face.val
  hv2 : v2 ∈ face.val

/-- Canonical positive-orientation `PhysicalFaceSlot` on any actual face `f: D.Face`. -/
def PhysicalFaceSlot.ofPositiveTriangle (D : RadialStrictVoronoiCover 30 radius)
    (sp : FaceSpec) (f : D.Face) : PhysicalFaceSlot D sp where
  face := f
  v0 := (positiveTriangle f).a
  v1 := (positiveTriangle f).b
  v2 := (positiveTriangle f).c
  h01 := (positiveTriangle_valid D.normalizedCover f).1.1
  h12 := (positiveTriangle_valid D.normalizedCover f).2.1.1
  h02 := (positiveTriangle_valid D.normalizedCover f).2.2.1.symm
  hv0 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  hv1 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  hv2 := by
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]

/-- Physical weight of a `PhysicalFaceSlot` on `D`. -/
def PhysicalFaceSlot.weight {D : RadialStrictVoronoiCover 30 radius} {sp : FaceSpec}
    (slot : PhysicalFaceSlot D sp) : ℝ :=
  physicalTriangleWeight sp
    (scaledCenter D slot.v0) (scaledCenter D slot.v1) (scaledCenter D slot.v2)

theorem PhysicalFaceSlot.ofPositiveTriangle_weight (D : RadialStrictVoronoiCover 30 radius)
    (sp : FaceSpec) (f : D.Face) :
    (PhysicalFaceSlot.ofPositiveTriangle D sp f).weight = physicalFaceWeight sp D f := rfl

theorem PhysicalFaceSlot.weight_le_of_checkTree {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {t : BoxTree 2}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : checkFaceTree sp boundRaw t = true)
    (slot : PhysicalFaceSlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  physicalTriangleWeight_le_of_checkTree D hU hord hcert
    slot.face slot.h01 slot.h12 slot.h02 slot.hv0 slot.hv1 slot.hv2

theorem PhysicalFaceSlot.weight_le_of_autoCheck {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : FaceSpec} {boundRaw : Int} {depth : Nat}
    (hord : sp.ordered = false ∨ IsSymmetricFaceSpec sp)
    (hcert : autoCheckFace sp boundRaw depth = true)
    (slot : PhysicalFaceSlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  physicalTriangleWeight_le_of_autoCheck D hU hord hcert
    slot.face slot.h01 slot.h12 slot.h02 slot.hv0 slot.hv1 slot.hv2

/-- Concrete physical boundary-edge / cut-chord / quad-cap / virtual-leaf-chord
instance on `D` covering all four boundary oracle classes (`C_ij`, `D_cut`,
`C_e2`, `C_leaf`). -/
inductive PhysicalBoundarySlot (D : RadialStrictVoronoiCover 30 radius) (sp : BoundarySpec) where
  | ordinary (k : Fin D.B) (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
  | cut1Skip (k : Fin D.B) (henf : sp.enforceLo = false) (hcm : 2 ≤ sp.cutMult)
      (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (ownerStep D 2 k)))
  | quad2Skip (k : Fin D.B) (henf : sp.enforceLo = false) (hcm : 4 ≤ sp.cutMult)
      (hlmax : (4 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hadj : VoronoiAdjacent D.center (D.boundary.owner k)
        (D.boundary.owner (ownerStep D 3 k)))
  | leafChord (r : ℕ) (k : Fin D.B) (u : Fin D.m)
      (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (henf : sp.enforceLo = false)
      (hcm : 2 * (r - 1) ≤ sp.cutMult) (hlmax : (16 : ℝ) ≤ (sp.lMaxSq : ℝ))
      (hau : VoronoiAdjacent D.center (D.boundary.owner k) u)
      (hub : VoronoiAdjacent D.center u (D.boundary.owner (ownerStep D r k)))

/-- Physical boundary weight of any `PhysicalBoundarySlot` on `D`. -/
def PhysicalBoundarySlot.weight {D : RadialStrictVoronoiCover 30 radius} {sp : BoundarySpec} :
    PhysicalBoundarySlot D sp → ℝ
  | .ordinary k _ => boundaryEdgeWeight sp D k (D.boundary.next k)
  | .cut1Skip k _ _ _ _ => boundaryEdgeWeight sp D k (ownerStep D 2 k)
  | .quad2Skip k _ _ _ _ => boundaryEdgeWeight sp D k (ownerStep D 3 k)
  | .leafChord r k _ _ _ _ _ _ _ _ => boundaryEdgeWeight sp D k (ownerStep D r k)

theorem PhysicalBoundarySlot.weight_le_of_checkTree {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {t : BoxTree 3}
    (hQ : AtScaleU30 sp) (hcert : checkBoundaryTree sp boundRaw t = true)
    (slot : PhysicalBoundarySlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) := by
  cases slot with
  | ordinary k hlmax =>
    exact ordinary_boundary_le_of_checkTree D hU hQ hlmax hcert k
  | cut1Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_checkTree D hU hQ henf (r := 2) (by omega) (by omega) hcm k hdist hcert
  | quad2Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 3 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_checkTree D hU hQ henf (r := 3) (by omega) (by omega) hcm k hdist hcert
  | leafChord r k u hr1 hr3 henf hcm hlmax hau hub =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_two_step_sqDist_lt D hU hau hub).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_checkTree D hU hQ henf hr1 hr3 hcm k hdist hcert

theorem PhysicalBoundarySlot.weight_le_of_autoCheck {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {sp : BoundarySpec} {boundRaw : Int} {depth : Nat}
    (hQ : AtScaleU30 sp) (hcert : autoCheckBoundary sp boundRaw depth = true)
    (slot : PhysicalBoundarySlot D sp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) := by
  cases slot with
  | ordinary k hlmax =>
    exact ordinary_boundary_le_of_autoCheck D hU hQ hlmax hcert k
  | cut1Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 2 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_autoCheck D hU hQ henf (r := 2) (by omega) (by omega) hcm k hdist hcert
  | quad2Skip k henf hcm hlmax hadj =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D 3 k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_voronoiAdjacent_sqDist_lt D hU hadj).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_autoCheck D hU hQ henf (r := 3) (by omega) (by omega) hcm k hdist hcert
  | leafChord r k u hr1 hr3 henf hcm hlmax hau hub =>
    have hdist : sqDist (scaledCenter D (D.boundary.owner k))
        (scaledCenter D (D.boundary.owner (ownerStep D r k))) ≤
        (sp.lMaxSq : ℝ) * upperRadius ^ 2 :=
      (scaled_two_step_sqDist_lt D hU hau hub).le.trans
        (mul_le_mul_of_nonneg_right hlmax (sq_nonneg _))
    exact cut_chord_le_of_autoCheck D hU hQ henf hr1 hr3 hcm k hdist hcert

/-- Virtual leaf pad parameters `(pP, pA, pD, lxAD, leAD, lxD, leD, lxA, leA)`
shared across CCW and CW orientations. -/
structure PadParams where
  pP : ℚ
  pA : ℚ
  pD : ℚ
  lxAD : ℚ
  leAD : ℚ
  lxD : ℚ
  leD : ℚ
  lxA : ℚ
  leA : ℚ
  deriving DecidableEq, Repr

def PadParams.toSpec (pp : PadParams) (ccw : Bool) : PadSpec :=
  ⟨pp.pP, pp.pA, pp.pD, pp.lxAD, pp.leAD, pp.lxD, pp.leD, pp.lxA, pp.leA, ccw⟩

/-- Concrete virtual leaf pad instance on Voronoi-adjacent sites `(vP, vA, vD)` of `D`. -/
structure PhysicalPadSlot (D : RadialStrictVoronoiCover 30 radius) (pp : PadParams) where
  vP : Fin D.m
  vA : Fin D.m
  vD : Fin D.m
  hPA : VoronoiAdjacent D.center vP vA
  hPD : VoronoiAdjacent D.center vP vD

def PhysicalPadSlot.weight {D : RadialStrictVoronoiCover 30 radius} {pp : PadParams}
    (slot : PhysicalPadSlot D pp) : ℝ :=
  physicalPadWeight pp.pP pp.pA pp.pD pp.lxAD pp.leAD pp.lxD pp.leD pp.lxA pp.leA
    (scaledCenter D slot.vP) (scaledCenter D slot.vA) (scaledCenter D slot.vD)

theorem PhysicalPadSlot.weight_le_of_checkTree {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {pp : PadParams} {boundRaw : Int} {tCCW tCW : BoxTree 3}
    (hCCW : checkPadTree (pp.toSpec true) boundRaw tCCW = true)
    (hCW : checkPadTree (pp.toSpec false) boundRaw tCW = true)
    (slot : PhysicalPadSlot D pp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  physicalPadWeight_le_of_checkTree D hU hCCW hCW slot.hPA slot.hPD

theorem PhysicalPadSlot.weight_le_of_autoCheck {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {pp : PadParams} {boundRaw : Int} {depth : Nat}
    (hCCW : autoCheckPad (pp.toSpec true) boundRaw depth = true)
    (hCW : autoCheckPad (pp.toSpec false) boundRaw depth = true)
    (slot : PhysicalPadSlot D pp) :
    slot.weight ≤ (boundRaw : ℝ) / (S : ℝ) :=
  physicalPadWeight_le_of_autoCheck D hU hCCW hCW slot.hPA slot.hPD

/-- Certified physical face/boundary/pad oracle backing every index of a
`K4SliceCert` directly on `D: RadialStrictVoronoiCover 30 radius`. Each index
may either be realized by concrete physical instances on `D` (evaluated via
`Oracles.PhysicalBridge` and certified by `checkFaceTree` / `checkBoundaryTree` /
`checkPadTree` or their adaptive counterparts) or remain unused on `D`. -/
structure K4PhysicalOracleCert (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert) where
  faceSpec : Nat → FaceSpec
  faceVal : Nat → ℝ
  face_sound : ∀ idx < cert.faceBounds.size,
    (∃ (slot : PhysicalFaceSlot D (faceSpec idx)),
      faceVal idx ≤ slot.weight ∧
      ((faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx)) ∧
      ((∃ t : BoxTree 2, checkFaceTree (faceSpec idx) (cert.faceBounds.getD idx 0) t = true) ∨
       (∃ depth : Nat, autoCheckFace (faceSpec idx) (cert.faceBounds.getD idx 0) depth = true))) ∨
    faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndSpec : Nat → BoundarySpec
  bndVal : Nat → ℝ
  bnd_sound : ∀ idx < cert.bndBounds.size,
    (∃ (slot : PhysicalBoundarySlot D (bndSpec idx)),
      bndVal idx ≤ slot.weight ∧
      AtScaleU30 (bndSpec idx) ∧
      ((∃ t : BoxTree 3, checkBoundaryTree (bndSpec idx) (cert.bndBounds.getD idx 0) t = true) ∨
       (∃ depth : Nat, autoCheckBoundary (bndSpec idx) (cert.bndBounds.getD idx 0) depth = true))) ∨
    bndVal idx ≤ (cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ)
  padParams : Nat → PadParams
  padVal : Nat → ℝ
  pad_sound : ∀ idx < cert.padBounds.size,
    (∃ (slot : PhysicalPadSlot D (padParams idx)),
      padVal idx ≤ slot.weight ∧
      ((∃ tCCW tCW : BoxTree 3,
          checkPadTree ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) tCCW = true ∧
          checkPadTree ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) tCW = true) ∨
       (∃ depth : Nat,
          autoCheckPad ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) depth = true ∧
          autoCheckPad ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) depth = true))) ∨
    padVal idx ≤ (cert.padBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Every `K4PhysicalOracleCert D cert` unconditionally yields `FlowDuality.K4OracleValid`. -/
theorem K4PhysicalOracleCert.toOracleValid {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hU : D.rho < upperRadius) (O : K4PhysicalOracleCert D cert) :
    K4OracleValid cert O.faceVal O.bndVal O.padVal where
  face_le idx hlt := by
    rcases O.face_sound idx hlt with ⟨slot, hle, hord, ⟨t, hcert⟩ | ⟨depth, hcert⟩⟩ | hdirect
    · exact hle.trans (slot.weight_le_of_checkTree hU hord hcert)
    · exact hle.trans (slot.weight_le_of_autoCheck hU hord hcert)
    · exact hdirect
  bnd_le idx hlt := by
    rcases O.bnd_sound idx hlt with ⟨slot, hle, hQ, ⟨t, hcert⟩ | ⟨depth, hcert⟩⟩ | hdirect
    · exact hle.trans (slot.weight_le_of_checkTree hU hQ hcert)
    · exact hle.trans (slot.weight_le_of_autoCheck hU hQ hcert)
    · exact hdirect
  pad_le idx hlt := by
    rcases O.pad_sound idx hlt with
      ⟨slot, hle, ⟨tCCW, tCW, h1, h2⟩ | ⟨depth, h1, h2⟩⟩ | hdirect
    · exact hle.trans (slot.weight_le_of_checkTree hU h1 h2)
    · exact hle.trans (slot.weight_le_of_autoCheck hU h1 h2)
    · exact hdirect

/-- Type-indexed bucket constructor for `K4OracleValid`: assigns each actual face
bucket `faceBucket idx`, boundary slot list `bndBucket idx`, and pad slot list
`padBucket idx` on `D` to its maximum physical weight (defaulting to the certified
bound when empty). Every individual actual instance is `≤` the resulting type
weight, and every type weight is `≤` the certified integer upper bound over `S`. -/
theorem k4OracleValid_of_physical_buckets {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {cert : K4SliceCert}
    (faceSpec : Nat → FaceSpec)
    (faceBucket : (idx : Nat) → Finset (PhysicalFaceSlot D (faceSpec idx)))
    (hFaceOrd : ∀ idx < cert.faceBounds.size,
      (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx))
    (hFaceCert : ∀ idx < cert.faceBounds.size,
      (∃ t : BoxTree 2, checkFaceTree (faceSpec idx) (cert.faceBounds.getD idx 0) t = true) ∨
      (∃ depth : Nat, autoCheckFace (faceSpec idx) (cert.faceBounds.getD idx 0) depth = true))
    (bndSpec : Nat → BoundarySpec)
    (bndBucket : (idx : Nat) → Finset (PhysicalBoundarySlot D (bndSpec idx)))
    (hBndQ : ∀ idx < cert.bndBounds.size, AtScaleU30 (bndSpec idx))
    (hBndCert : ∀ idx < cert.bndBounds.size,
      (∃ t : BoxTree 3, checkBoundaryTree (bndSpec idx) (cert.bndBounds.getD idx 0) t = true) ∨
      (∃ depth : Nat, autoCheckBoundary (bndSpec idx) (cert.bndBounds.getD idx 0) depth = true))
    (padParams : Nat → PadParams)
    (padBucket : (idx : Nat) → Finset (PhysicalPadSlot D (padParams idx)))
    (hPadCert : ∀ idx < cert.padBounds.size,
      (∃ tCCW tCW : BoxTree 3,
        checkPadTree ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) tCCW = true ∧
        checkPadTree ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) tCW = true) ∨
      (∃ depth : Nat,
        autoCheckPad ((padParams idx).toSpec true) (cert.padBounds.getD idx 0) depth = true ∧
        autoCheckPad ((padParams idx).toSpec false) (cert.padBounds.getD idx 0) depth = true)) :
    let faceVal (idx : Nat) : ℝ :=
      finsetSupOr (faceBucket idx) PhysicalFaceSlot.weight ((cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    let bndVal (idx : Nat) : ℝ :=
      finsetSupOr (bndBucket idx) PhysicalBoundarySlot.weight ((cert.bndBounds.getD idx 0 : ℝ) / (S : ℝ))
    let padVal (idx : Nat) : ℝ :=
      finsetSupOr (padBucket idx) PhysicalPadSlot.weight ((cert.padBounds.getD idx 0 : ℝ) / (S : ℝ))
    K4OracleValid cert faceVal bndVal padVal ∧
    (∀ idx (s : PhysicalFaceSlot D (faceSpec idx)), s ∈ faceBucket idx → s.weight ≤ faceVal idx) ∧
    (∀ idx (s : PhysicalBoundarySlot D (bndSpec idx)), s ∈ bndBucket idx → s.weight ≤ bndVal idx) ∧
    (∀ idx (s : PhysicalPadSlot D (padParams idx)), s ∈ padBucket idx → s.weight ≤ padVal idx) := by
  intro faceVal bndVal padVal
  refine ⟨⟨?_, ?_, ?_⟩, fun idx s hs => le_finsetSupOr hs,
    fun idx s hs => le_finsetSupOr hs, fun idx s hs => le_finsetSupOr hs⟩
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun s _ => ?_
    rcases hFaceCert idx hlt with ⟨t, hc⟩ | ⟨depth, hc⟩
    · exact s.weight_le_of_checkTree hU (hFaceOrd idx hlt) hc
    · exact s.weight_le_of_autoCheck hU (hFaceOrd idx hlt) hc
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun s _ => ?_
    rcases hBndCert idx hlt with ⟨t, hc⟩ | ⟨depth, hc⟩
    · exact s.weight_le_of_checkTree hU (hBndQ idx hlt) hc
    · exact s.weight_le_of_autoCheck hU (hBndQ idx hlt) hc
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun s _ => ?_
    rcases hPadCert idx hlt with ⟨tCCW, tCW, h1, h2⟩ | ⟨depth, h1, h2⟩
    · exact s.weight_le_of_checkTree hU h1 h2
    · exact s.weight_le_of_autoCheck hU h1 h2

/-- Certified physical face, ordinary-boundary, and 1-skip cut-chord oracle
backing every index of a `TwoDeepSectorDP.D2BundleCert` directly on `D`. -/
structure D2PhysicalOracleCert (D : RadialStrictVoronoiCover 30 radius) (cert : D2BundleCert) where
  faceSpec : Nat → FaceSpec
  faceVal : Nat → ℝ
  face_sound : ∀ idx < cert.faceBounds.size,
    (∃ (slot : PhysicalFaceSlot D (faceSpec idx)),
      faceVal idx ≤ slot.weight ∧
      ((faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx)) ∧
      ((∃ t : BoxTree 2, checkFaceTree (faceSpec idx) (cert.faceBounds.getD idx 0) t = true) ∨
       (∃ depth : Nat, autoCheckFace (faceSpec idx) (cert.faceBounds.getD idx 0) depth = true))) ∨
    faceVal idx ≤ (cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndOrdSpec : Nat → BoundarySpec
  bndOrdVal : Nat → ℝ
  bndOrd_sound : ∀ idx < cert.bndOrdBounds.size,
    (∃ (k : Fin D.B),
      bndOrdVal idx ≤ boundaryEdgeWeight (bndOrdSpec idx) D k (D.boundary.next k) ∧
      AtScaleU30 (bndOrdSpec idx) ∧
      (4 : ℝ) ≤ ((bndOrdSpec idx).lMaxSq : ℝ) ∧
      ((∃ t : BoxTree 3, checkBoundaryTree (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0) t = true) ∨
       (∃ depth : Nat, autoCheckBoundary (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0) depth = true))) ∨
    bndOrdVal idx ≤ (cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ)
  bndCutSpec : Nat → BoundarySpec
  bndCutVal : Nat → ℝ
  bndCut_sound : ∀ idx < cert.bndCutBounds.size,
    (∃ (slot : PhysicalBoundarySlot D (bndCutSpec idx)),
      bndCutVal idx ≤ slot.weight ∧
      AtScaleU30 (bndCutSpec idx) ∧
      ((∃ t : BoxTree 3, checkBoundaryTree (bndCutSpec idx) (cert.bndCutBounds.getD idx 0) t = true) ∨
       (∃ depth : Nat, autoCheckBoundary (bndCutSpec idx) (cert.bndCutBounds.getD idx 0) depth = true))) ∨
    bndCutVal idx ≤ (cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ)

/-- Every `D2PhysicalOracleCert D cert` unconditionally yields `TwoDeepSectorDP.D2OracleValid`. -/
theorem D2PhysicalOracleCert.toOracleValid {D : RadialStrictVoronoiCover 30 radius}
    {cert : D2BundleCert} (hU : D.rho < upperRadius) (O : D2PhysicalOracleCert D cert) :
    D2OracleValid cert O.faceVal O.bndOrdVal O.bndCutVal where
  face_le idx hlt := by
    rcases O.face_sound idx hlt with ⟨slot, hle, hord, ⟨t, hcert⟩ | ⟨depth, hcert⟩⟩ | hdirect
    · exact hle.trans (slot.weight_le_of_checkTree hU hord hcert)
    · exact hle.trans (slot.weight_le_of_autoCheck hU hord hcert)
    · exact hdirect
  bndOrd_le idx hlt := by
    rcases O.bndOrd_sound idx hlt with ⟨k, hle, hQ, hlmax, ⟨t, hcert⟩ | ⟨depth, hcert⟩⟩ | hdirect
    · exact hle.trans (ordinary_boundary_le_of_checkTree D hU hQ hlmax hcert k)
    · exact hle.trans (ordinary_boundary_le_of_autoCheck D hU hQ hlmax hcert k)
    · exact hdirect
  bndCut_le idx hlt := by
    rcases O.bndCut_sound idx hlt with ⟨slot, hle, hQ, ⟨t, hcert⟩ | ⟨depth, hcert⟩⟩ | hdirect
    · exact hle.trans (slot.weight_le_of_checkTree hU hQ hcert)
    · exact hle.trans (slot.weight_le_of_autoCheck hU hQ hcert)
    · exact hdirect

/-- Type-indexed bucket constructor for `TwoDeepSectorDP.D2OracleValid`:
assigns each actual face bucket, ordinary boundary-edge bucket, and cut-chord
bucket on `D` to its maximum physical weight (defaulting to the certified bound
when empty). -/
theorem d2OracleValid_of_physical_buckets {D : RadialStrictVoronoiCover 30 radius}
    (hU : D.rho < upperRadius) {cert : D2BundleCert}
    (faceSpec : Nat → FaceSpec)
    (faceBucket : (idx : Nat) → Finset (PhysicalFaceSlot D (faceSpec idx)))
    (hFaceOrd : ∀ idx < cert.faceBounds.size,
      (faceSpec idx).ordered = false ∨ IsSymmetricFaceSpec (faceSpec idx))
    (hFaceCert : ∀ idx < cert.faceBounds.size,
      (∃ t : BoxTree 2, checkFaceTree (faceSpec idx) (cert.faceBounds.getD idx 0) t = true) ∨
      (∃ depth : Nat, autoCheckFace (faceSpec idx) (cert.faceBounds.getD idx 0) depth = true))
    (bndOrdSpec : Nat → BoundarySpec)
    (bndOrdBucket : Nat → Finset (Fin D.B))
    (hOrdQ : ∀ idx < cert.bndOrdBounds.size, AtScaleU30 (bndOrdSpec idx))
    (hOrdL : ∀ idx < cert.bndOrdBounds.size, (4 : ℝ) ≤ ((bndOrdSpec idx).lMaxSq : ℝ))
    (hOrdCert : ∀ idx < cert.bndOrdBounds.size,
      (∃ t : BoxTree 3, checkBoundaryTree (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0) t = true) ∨
      (∃ depth : Nat, autoCheckBoundary (bndOrdSpec idx) (cert.bndOrdBounds.getD idx 0) depth = true))
    (bndCutSpec : Nat → BoundarySpec)
    (bndCutBucket : (idx : Nat) → Finset (PhysicalBoundarySlot D (bndCutSpec idx)))
    (hCutQ : ∀ idx < cert.bndCutBounds.size, AtScaleU30 (bndCutSpec idx))
    (hCutCert : ∀ idx < cert.bndCutBounds.size,
      (∃ t : BoxTree 3, checkBoundaryTree (bndCutSpec idx) (cert.bndCutBounds.getD idx 0) t = true) ∨
      (∃ depth : Nat, autoCheckBoundary (bndCutSpec idx) (cert.bndCutBounds.getD idx 0) depth = true)) :
    let faceVal (idx : Nat) : ℝ :=
      finsetSupOr (faceBucket idx) PhysicalFaceSlot.weight ((cert.faceBounds.getD idx 0 : ℝ) / (S : ℝ))
    let bndOrdVal (idx : Nat) : ℝ :=
      finsetSupOr (bndOrdBucket idx)
        (fun k => boundaryEdgeWeight (bndOrdSpec idx) D k (D.boundary.next k))
        ((cert.bndOrdBounds.getD idx 0 : ℝ) / (S : ℝ))
    let bndCutVal (idx : Nat) : ℝ :=
      finsetSupOr (bndCutBucket idx) PhysicalBoundarySlot.weight
        ((cert.bndCutBounds.getD idx 0 : ℝ) / (S : ℝ))
    D2OracleValid cert faceVal bndOrdVal bndCutVal ∧
    (∀ idx (s : PhysicalFaceSlot D (faceSpec idx)), s ∈ faceBucket idx → s.weight ≤ faceVal idx) ∧
    (∀ idx (k : Fin D.B), k ∈ bndOrdBucket idx →
      boundaryEdgeWeight (bndOrdSpec idx) D k (D.boundary.next k) ≤ bndOrdVal idx) ∧
    (∀ idx (s : PhysicalBoundarySlot D (bndCutSpec idx)), s ∈ bndCutBucket idx →
      s.weight ≤ bndCutVal idx) := by
  intro faceVal bndOrdVal bndCutVal
  refine ⟨⟨?_, ?_, ?_⟩, fun idx s hs => le_finsetSupOr hs,
    fun idx k hk => le_finsetSupOr
      (g := fun k => boundaryEdgeWeight (bndOrdSpec idx) D k (D.boundary.next k)) hk,
    fun idx s hs => le_finsetSupOr hs⟩
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun s _ => ?_
    rcases hFaceCert idx hlt with ⟨t, hc⟩ | ⟨depth, hc⟩
    · exact s.weight_le_of_checkTree hU (hFaceOrd idx hlt) hc
    · exact s.weight_le_of_autoCheck hU (hFaceOrd idx hlt) hc
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun k _ => ?_
    rcases hOrdCert idx hlt with ⟨t, hc⟩ | ⟨depth, hc⟩
    · exact ordinary_boundary_le_of_checkTree D hU (hOrdQ idx hlt) (hOrdL idx hlt) hc k
    · exact ordinary_boundary_le_of_autoCheck D hU (hOrdQ idx hlt) (hOrdL idx hlt) hc k
  · intro idx hlt
    refine finsetSupOr_le le_rfl fun s _ => ?_
    rcases hCutCert idx hlt with ⟨t, hc⟩ | ⟨depth, hc⟩
    · exact s.weight_le_of_checkTree hU (hCutQ idx hlt) hc
    · exact s.weight_le_of_autoCheck hU (hCutQ idx hlt) hc

/-! ## Section 3: Physical Voronoi Cover to `FlowDuality.K4Realization` -/

/-- Active outer-boundary count `B0(D) = D.B - a(D) - e1(D) - 2 * e2(D)`
extracted directly from `VoronoiGraphExtraction` after excising `a` attached
leaves, `e1` single-cut ears, and `e2` double-cut quad caps. -/
def activeBoundaryCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  D.B - attachedLeafCount D - singleEarCount D - 2 * quadCapCount D

/-- Exact conservation `activeBoundaryCount D + a + e1 + 2 * e2 = D.B` from
`VoronoiGraphExtraction.ear_cap_leaf_le_B`. -/
theorem activeBoundaryCount_add_excised {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    activeBoundaryCount D + attachedLeafCount D + singleEarCount D + 2 * quadCapCount D = D.B := by
  have h := ear_cap_leaf_le_B D
  unfold activeBoundaryCount
  omega

/-- Exact structural parameter match between the extracted Voronoi invariants of
`D` (`VoronoiGraphExtraction.extractK1GraphParams D` and `(dddFaces D).card`)
and a flow-duality slice certificate `cert: K4SliceCert`.
For standard and complement slices (`kind ∈ {101, 102}`), `cert.B = D.B` and
`singleEarCount D = cert.e1`, so `cert.B0 = activeBoundaryCount D`.
For leaf-cut `cut_mult = 4` slices (`kind = 103`, `m_orig = 3, a = 1, e2 = 0`),
`cert.B + 1 = D.B` and `singleEarCount D ∈ {cert.e1, cert.e1 + 1}`, yielding
active boundary count `cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2 = D.B - 1 - cert.a - cert.e1 - 2 * cert.e2`. -/
structure MatchesK4Family (D : RadialStrictVoronoiCover 30 radius) (cert : K4SliceCert) : Prop where
  m_eq : D.m = cert.nTarget
  BFull_eq : D.B = cert.BFull
  B_eq : if cert.kind = .v4fCm4 then cert.B + 1 = D.B else cert.B = D.B
  d_eq : deepCount D = cert.d
  e1_eq : if cert.kind = .v4fCm4 then
      singleEarCount D = cert.e1 ∨ singleEarCount D = cert.e1 + 1
    else singleEarCount D = cert.e1
  e2_eq : quadCapCount D = cert.e2
  a_eq : attachedLeafCount D = cert.a
  K_eq : shellCount D = cert.K + cert.a
  f_ge : cert.fLo ≤ (dddFaces D).card
  f_le : (dddFaces D).card ≤ cert.fHi
  c2_zero : cert.maxC2 = false → cert.a = 0 → doublePocketCount D = 0
  c2_le_one : cert.maxC2 = true → doublePocketCount D ≤ 1

/-- Every `MatchesK4Family D cert` automatically inherits the site conservation
`cert.BFull + cert.K + cert.a + cert.d = cert.nTarget` and valid extracted
Voronoi parameters from `VoronoiGraphExtraction`. -/
theorem MatchesK4Family.site_conservation {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hT : ResidualTarget D) (hF : MatchesK4Family D cert) :
    cert.BFull + cert.K + cert.a + cert.d = cert.nTarget ∧
    ValidK1Params (extractK1GraphParams D) := by
  have hpart := site_partition_card D
  rw [BoundarySites_card, ShellSites_card, DeepSites_card,
    hF.m_eq, hF.BFull_eq, hF.K_eq, hF.d_eq] at hpart
  exact ⟨by omega, extractK1GraphParams_valid D hT⟩

/-- Full bundle of concrete extracted Voronoi invariants (`BoundarySites`,
`ShellSites`, `DeepSites`, `actualDelaunayFaces`, `e_1`, `e_2`, `a`, `c_1`,
`c_2`, `g`) tied to a flow-duality slice certificate `cert`. -/
theorem MatchesK4Family.extracted_invariants {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hT : ResidualTarget D) (hF : MatchesK4Family D cert) :
    (BoundarySites D).card = cert.BFull ∧
    (ShellSites D).card = cert.K + cert.a ∧
    (DeepSites D).card = cert.d ∧
    (actualDelaunayFaces D).card + cert.BFull + 2 = 2 * cert.nTarget ∧
    2 * cert.e1 + 3 * cert.e2 + cert.a ≤ cert.BFull ∧
    singlePocketCount D + 2 * doublePocketCount D ≤ cert.K + cert.a ∧
    (∀ s ∈ ShellSites D, fanDegree D s ≤ maxFanDegree D) ∧
    (∑ s ∈ ShellSites D, fanDegree D s) + (oooBoundaryEdges D).card = cert.BFull := by
  have heuler := DiskCovering.N30.Lower.Geometry.GraphTopology.face_count_euler D
  have hea := ear_cap_leaf_le_B D
  have hp := pocket_counts_le_shell D
  have hfan := fanDegree_sum_add_ooo_eq_B D
  have he1Le : cert.e1 ≤ singleEarCount D := by
    have he1 := hF.e1_eq
    by_cases hk : cert.kind = .v4fCm4
    · simp only [hk, ↓reduceIte] at he1
      omega
    · simp only [hk, ↓reduceIte] at he1
      omega
  have _ := hT
  refine ⟨by rw [BoundarySites_card, hF.BFull_eq],
    by rw [ShellSites_card, hF.K_eq],
    by rw [DeepSites_card, hF.d_eq],
    by rw [actualDelaunayFaces_card, ← hF.BFull_eq, ← hF.m_eq]; exact heuler,
    by rw [← hF.e2_eq, ← hF.a_eq, ← hF.BFull_eq]; omega,
    by rw [← hF.K_eq]; exact hp.1.trans hp.2,
    fun s hs => fanDegree_le_maxFanDegree D hs,
    by rw [← hF.BFull_eq]; exact hfan⟩

/-- Exact active-boundary bridge for standard and complement slices (`kind ∈ {101, 102}`):
`VoronoiGraphExtraction.ear_cap_leaf_le_B` unconditionally yields
`cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B` and `cert.B0 = activeBoundaryCount D`. -/
theorem MatchesK4Family.activeB_standard {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hF : MatchesK4Family D cert) (hne : cert.kind ≠ .v4fCm4) :
    cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B ∧
    cert.B0 = activeBoundaryCount D ∧
    cert.B0 + cert.a + cert.e1 + 2 * cert.e2 = D.B := by
  have hB : cert.B = D.B := by simpa [hne] using hF.B_eq
  have he1 : singleEarCount D = cert.e1 := by simpa [hne] using hF.e1_eq
  have hea := ear_cap_leaf_le_B D
  have hact := activeBoundaryCount_add_excised D
  have hB0eq : cert.B0 = activeBoundaryCount D := by
    unfold K4SliceCert.B0 activeBoundaryCount
    rw [hB, hF.a_eq, he1, hF.e2_eq]
  refine ⟨?_, hB0eq, ?_⟩
  · rw [hB, ← hF.a_eq, ← he1, ← hF.e2_eq]; omega
  · rw [hB0eq, ← hF.a_eq, ← he1, ← hF.e2_eq]; exact hact

/-- Unified active-boundary conservation across all three flow-duality slice kinds
(`kind ∈ {101, 102, 103}`), bridging `VoronoiGraphExtraction`'s exact
`(D.B, attachedLeafCount D, singleEarCount D, quadCapCount D)` to
`cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2`. -/
theorem MatchesK4Family.activeB_conservation {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hF : MatchesK4Family D cert)
    (hB0 : cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B) :
    cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2 ∧
    cert.B0 + cert.a + cert.e1 + 2 * cert.e2 = cert.B ∧
    (cert.B0 : ℝ) = (cert.B : ℝ) - (cert.a : ℝ) - (cert.e1 : ℝ) - 2 * (cert.e2 : ℝ) ∧
    (cert.kind ≠ .v4fCm4 → cert.B0 = activeBoundaryCount D) ∧
    (cert.kind = .v4fCm4 → cert.B0 + 1 + cert.a + cert.e1 + 2 * cert.e2 = D.B) := by
  have hadd := cert.B0_add_excised hB0
  have hreal := cert.B0_cast_real hB0
  refine ⟨rfl, hadd, hreal, fun hne => (hF.activeB_standard hne).2.1, fun hk => ?_⟩
  have hB : cert.B + 1 = D.B := by simpa [hk] using hF.B_eq
  omega

/-- Excised-subfamily conservation and degree-4 leaf replacement directly on
`D: RadialStrictVoronoiCover 30 radius` (backing cut-chord, quad-cap, and
attached-leaf excision in flow-duality slices). -/
theorem k4_excised_subfamily_conservation (D : RadialStrictVoronoiCover 30 radius)
    (sub : Finset D.Face) (W : GlobalDualWeights D)
    (P A B Q X : Point) (θ θA : ℝ) :
    let flux : Fin D.m × Fin D.m → ℝ := fun e =>
      W.lx e * (sqDist (scaledCenter D e.1) (scaledCenter D e.2) / (4 * upperRadius ^ 2)) +
      W.le e * (length (vsub (scaledCenter D e.2) (scaledCenter D e.1)) / (2 * upperRadius))
    let phi : Fin D.m → ℝ := fun v =>
      W.phi1 v * scaledNormRadius D v + W.phi2 v * scaledNormRadius D v ^ 2
    ((∑ f ∈ sub, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledFaceArea D f / upperRadius ^ 2) =
      ∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary sub,
        DiskCovering.Geometry.Basic.cross (scaledCenter D e.1) (scaledCenter D e.2) /
          (2 * upperRadius ^ 2)) ∧
    ((∑ f ∈ sub, ∑ e ∈ directedEdges (positiveTriangle f), flux e) =
      ∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary sub, flux e) ∧
    ((∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary sub,
      (phi e.1 - phi e.2)) = 0) ∧
    ((DiskCovering.Geometry.Rod.orient P A X + DiskCovering.Geometry.Rod.orient X A B +
      DiskCovering.Geometry.Rod.orient X B Q + DiskCovering.Geometry.Rod.orient X Q P) / 2 -
      (DiskCovering.Geometry.Basic.cross A B + DiskCovering.Geometry.Basic.cross B Q) / 2 =
      DiskCovering.Geometry.Rod.orient P A Q / 2 - DiskCovering.Geometry.Basic.cross A Q / 2) ∧
    (θ + θA + (Real.pi - θ - θA) = Real.pi) ∧
    ((2 * Real.pi - θ) + (-θA) + (-(Real.pi - θ - θA)) = Real.pi) := by
  have hs := subfamily_telescoping_conservation D sub W
  have hl := leaf_pad_shoelace_replacement P A B Q X θ θA
  exact ⟨hs.1, hs.2.1, hs.2.2, hl.1, hl.2.1, hl.2.2⟩

/-- Concrete serialized `Psi`-block chain witness from state `a` to state `b`,
automatically bounded above by `matGet blk.matD a b blk.halfNeg` via
`FlowDuality.k4_psi_block_path_le`. -/
structure K4PsiPathWitness (blk : K4PsiBlock) (a b : Nat) where
  u : Nat
  v : Nat
  wFirst : Int
  wLast : Int
  midPath : List (Nat × Nat × Int)
  hFirst : (a, u, wFirst) ∈ blk.firstEdges.toList
  hMid : ∀ p ∈ midPath, p ∈ blk.midEdges.toList
  hWalk : midPath.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none)
    (some u) = some v
  hLast : (v, b, wLast) ∈ blk.lastEdges.toList

def K4PsiPathWitness.weight {blk : K4PsiBlock} {a b : Nat}
    (pw : K4PsiPathWitness blk a b) : Int :=
  pw.wFirst + (pw.midPath.map fun e => e.2.2).sum + pw.wLast

theorem K4PsiPathWitness.weight_le {blk : K4PsiBlock} {a b : Nat}
    (hchk : checkK4PsiBlock blk = true) (pw : K4PsiPathWitness blk a b) :
    (pw.weight : ℝ) / (S : ℝ) ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ) := by
  have h := (k4_psi_block_path_le hchk pw.hFirst pw.hMid pw.hWalk pw.hLast).2
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos_real.le

/-- Concrete factored `C6` Bellman-layer path witness, automatically bounded
above by `fc.outMax` via `FlowDuality.k4_factored_c6_path_le`. -/
structure K4FactoredC6PathWitness (fc : K4FactoredC6Cert) where
  hNonempty : ¬(fc.stepLayers.isEmpty && fc.layerTables.isEmpty)
  s0 : Nat
  w0 : Int
  sEnd : Nat
  steps : List (Nat × Nat × Int)
  hInit : (s0, w0) ∈ fc.initWeights.toList
  hw0 : fc.halfNeg < w0
  hLen : steps.length = fc.stepLayers.size
  hMem : ∀ (t : Nat) (ht : t < steps.length),
    steps[t] ∈ (fc.stepLayers.getD t #[]).toList ∧ fc.halfNeg < steps[t].2.2
  hWalk : steps.foldl (fun cur e => if cur == some e.1 then some e.2.1 else none)
    (some s0) = some sEnd

def K4FactoredC6PathWitness.weight {fc : K4FactoredC6Cert}
    (cw : K4FactoredC6PathWitness fc) : Int :=
  cw.w0 + (cw.steps.map fun e => e.2.2).sum

theorem K4FactoredC6PathWitness.weight_le {fc : K4FactoredC6Cert}
    (hchk : checkK4FactoredC6 fc = true) (cw : K4FactoredC6PathWitness fc) :
    (cw.weight : ℝ) / (S : ℝ) ≤ (fc.outMax : ℝ) / (S : ℝ) := by
  have h := k4_factored_c6_path_le hchk cw.hNonempty cw.hInit cw.hw0 cw.steps cw.sEnd
    cw.hLen cw.hMem cw.hWalk
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos_real.le

/-- Physical flow-duality realization directly on a strict competitor
`D: RadialStrictVoronoiCover 30 radius` against a slice certificate
`cert: K4SliceCert`:
- `family` binds `D`'s extracted Voronoi counts `(m, BFull, B, K, d, e_1, e_2, a, c_2, f)`
  directly to `cert` (and hence active boundary count `cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2`),
- `W` is a balanced dual weight assignment on `D` (`wL + wR ≤ 0`) whose global
  telescoping sum is unconditionally `≥ 0` by `Oracles.PhysicalBridge.global_telescoping_nonneg`,
- `oracle`, `psi_le`, `fc6_le` bind the physical face, boundary/cut/quad/leaf,
  virtual pad, `Psi` chain, and factored `C6` upper bounds,
- `core` witnesses the deep core at `fVal = (dddFaces D).card`,
- `cycleEdges` forms a closed cycle in `cert.edges`,
- `dual_decomposition` bounds `D`'s global telescoping sum above by the
  certificate's active-boundary budget `evalK4BudgetReal cert (dddFaces D).card`
  (weighted by `cert.B0 * Bp`) plus core residual and cycle edge sum. -/
structure K4PhysicalRealization (D : RadialStrictVoronoiCover 30 radius)
    (cert : K4SliceCert) where
  family : MatchesK4Family D cert
  W : GlobalDualWeights D
  hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0
  faceVal : Nat → ℝ
  bndVal : Nat → ℝ
  padVal : Nat → ℝ
  psiVal : Nat → Nat → Nat → ℝ
  fc6Val : Nat → ℝ
  oracle : K4OracleValid cert faceVal bndVal padVal
  psi_le : ∀ blkIdx a b, blkIdx < cert.psiBlocks.size →
    let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
    a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
    psiVal blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ)
  fc6_le : ∀ fc6Idx, fc6Idx < cert.fc6Certs.size →
    let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
    fc6Val fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ)
  coreTuple : Option IntCoreTuple
  core : K4CoreWitness cert faceVal (dddFaces D).card coreTuple
  startState : Nat
  cycleEdges : List K4TransEdge
  cycle_mem : ∀ e ∈ cycleEdges, e ∈ cert.edges.toList
  cycle_closed :
    cycleEdges.foldl (fun cur e => if cur == some e.src then some e.dst else none)
      (some startState) = some startState
  dual_decomposition :
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
    evalK4BudgetReal cert (dddFaces D).card +
      core.residual +
      (cycleEdges.map (evalK4EdgeReal cert faceVal bndVal padVal psiVal fc6Val)).sum

/-- Direct constructor of `K4PhysicalRealization D cert` from a certified
`K4PhysicalOracleCert D cert`, automatically transferring all face, boundary,
cut-chord, quad-cap, leaf-chord, and virtual leaf-pad bounds via `Oracles.PhysicalBridge`. -/
def K4PhysicalRealization.ofOracleCert {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hU : D.rho < upperRadius)
    (family : MatchesK4Family D cert)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (O : K4PhysicalOracleCert D cert)
    (psiVal : Nat → Nat → Nat → ℝ)
    (fc6Val : Nat → ℝ)
    (psi_le : ∀ blkIdx a b, blkIdx < cert.psiBlocks.size →
      let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
      a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
      psiVal blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ))
    (fc6_le : ∀ fc6Idx, fc6Idx < cert.fc6Certs.size →
      let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
      fc6Val fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ))
    (coreTuple : Option IntCoreTuple)
    (core : K4CoreWitness cert O.faceVal (dddFaces D).card coreTuple)
    (startState : Nat)
    (cycleEdges : List K4TransEdge)
    (cycle_mem : ∀ e ∈ cycleEdges, e ∈ cert.edges.toList)
    (cycle_closed :
      cycleEdges.foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some startState) = some startState)
    (dual_decomposition :
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
      evalK4BudgetReal cert (dddFaces D).card +
        core.residual +
        (cycleEdges.map (evalK4EdgeReal cert O.faceVal O.bndVal O.padVal psiVal fc6Val)).sum) :
    K4PhysicalRealization D cert where
  family := family
  W := W
  hpsi := hpsi
  faceVal := O.faceVal
  bndVal := O.bndVal
  padVal := O.padVal
  psiVal := psiVal
  fc6Val := fc6Val
  oracle := O.toOracleValid hU
  psi_le := psi_le
  fc6_le := fc6_le
  coreTuple := coreTuple
  core := core
  startState := startState
  cycleEdges := cycleEdges
  cycle_mem := cycle_mem
  cycle_closed := cycle_closed
  dual_decomposition := dual_decomposition

/-- Construct `K4PhysicalRealization D cert` directly from a certified
`K4PhysicalOracleCert D cert` plus concrete `Psi`-block and factored `C6`
path witnesses, automatically discharging `psi_le` and `fc6_le` from
`checkK4Slice cert = true`. -/
def K4PhysicalRealization.ofCertifiedPaths {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hU : D.rho < upperRadius) (hchk : checkK4Slice cert = true)
    (family : MatchesK4Family D cert)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (O : K4PhysicalOracleCert D cert)
    (psiVal : Nat → Nat → Nat → ℝ)
    (fc6Val : Nat → ℝ)
    (hPsiPaths : ∀ blkIdx a b, blkIdx < cert.psiBlocks.size →
      let blk := cert.psiBlocks.getD blkIdx ⟨0, -1, #[], #[], #[], #[], #[], #[]⟩
      a < blk.nT → b < blk.nT → blk.halfNeg < matGet blk.matD a b blk.halfNeg →
      (∃ pw : K4PsiPathWitness blk a b, psiVal blkIdx a b ≤ (pw.weight : ℝ) / (S : ℝ)) ∨
      psiVal blkIdx a b ≤ (matGet blk.matD a b blk.halfNeg : ℝ) / (S : ℝ))
    (hFc6Paths : ∀ fc6Idx, fc6Idx < cert.fc6Certs.size →
      let fc := cert.fc6Certs.getD fc6Idx ⟨0, -1, #[], #[], #[], 0⟩
      (∃ cw : K4FactoredC6PathWitness fc, fc6Val fc6Idx ≤ (cw.weight : ℝ) / (S : ℝ)) ∨
      fc6Val fc6Idx ≤ (fc.outMax : ℝ) / (S : ℝ))
    (coreTuple : Option IntCoreTuple)
    (core : K4CoreWitness cert O.faceVal (dddFaces D).card coreTuple)
    (startState : Nat)
    (cycleEdges : List K4TransEdge)
    (cycle_mem : ∀ e ∈ cycleEdges, e ∈ cert.edges.toList)
    (cycle_closed :
      cycleEdges.foldl (fun cur e => if cur == some e.src then some e.dst else none)
        (some startState) = some startState)
    (dual_decomposition :
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
      evalK4BudgetReal cert (dddFaces D).card +
        core.residual +
        (cycleEdges.map (evalK4EdgeReal cert O.faceVal O.bndVal O.padVal psiVal fc6Val)).sum) :
    K4PhysicalRealization D cert := by
  have hchk' := hchk
  unfold checkK4Slice at hchk'
  simp only [Bool.and_eq_true] at hchk'
  have hPsiAll : cert.psiBlocks.toList.all checkK4PsiBlock = true := hchk'.1.1.1.1.2
  have hFc6All : cert.fc6Certs.toList.all checkK4FactoredC6 = true := hchk'.1.1.1.2
  refine K4PhysicalRealization.ofOracleCert hU family W hpsi O psiVal fc6Val ?_ ?_
    coreTuple core startState cycleEdges cycle_mem cycle_closed dual_decomposition
  · intro blkIdx a b hlt blk ha hb hreach
    rcases hPsiPaths blkIdx a b hlt ha hb hreach with ⟨pw, hle⟩ | hdirect
    · have hmem : cert.psiBlocks[blkIdx] ∈ cert.psiBlocks.toList := Array.getElem_mem_toList hlt
      have hblkOk : checkK4PsiBlock blk = true := by
        simpa [blk, Array.getD, hlt] using List.all_eq_true.mp hPsiAll _ hmem
      exact hle.trans (pw.weight_le hblkOk)
    · exact hdirect
  · intro fc6Idx hlt fc
    rcases hFc6Paths fc6Idx hlt with ⟨cw, hle⟩ | hdirect
    · have hmem : cert.fc6Certs[fc6Idx] ∈ cert.fc6Certs.toList := Array.getElem_mem_toList hlt
      have hfcOk : checkK4FactoredC6 fc = true := by
        simpa [fc, Array.getD, hlt] using List.all_eq_true.mp hFc6All _ hmem
      exact hle.trans (cw.weight_le hfcOk)
    · exact hdirect

/-- **Active-Boundary Conservation Bridge**: combines `R.family` with
`checkK4Slice cert = true` to bridge `VoronoiGraphExtraction`'s exact
`(D.B, attachedLeafCount D, singleEarCount D, quadCapCount D)` to
`cert.B0 = cert.B - cert.a - cert.e1 - 2 * cert.e2` and its real-valued
`Bp`-budget contribution inside `evalK4BudgetReal`. -/
theorem K4PhysicalRealization.activeB_conservation {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hchk : checkK4Slice cert = true)
    (R : K4PhysicalRealization D cert) :
    cert.a + cert.e1 + 2 * cert.e2 ≤ cert.B ∧
    cert.B0 + cert.a + cert.e1 + 2 * cert.e2 = cert.B ∧
    (cert.kind ≠ .v4fCm4 → cert.B0 = activeBoundaryCount D) ∧
    (cert.kind = .v4fCm4 → cert.B0 + 1 + cert.a + cert.e1 + 2 * cert.e2 = D.B) ∧
    (cert.B0 : ℝ) * ((cert.Bp : ℝ) / (S : ℝ)) =
      ((cert.B : ℝ) - (cert.a : ℝ) - (cert.e1 : ℝ) - 2 * (cert.e2 : ℝ)) *
        ((cert.Bp : ℝ) / (S : ℝ)) := by
  have hB0 := checkK4Slice_B0_le hchk
  have hc := R.family.activeB_conservation hB0
  refine ⟨hB0, hc.2.1, hc.2.2.2.1, hc.2.2.2.2, ?_⟩
  rw [hc.2.2.1]

/-- **Core Bridge**: every `K4PhysicalRealization D cert` directly constructs a
genuine `FlowDuality.K4Realization cert`, discharging `telescoping` from
`Oracles.PhysicalBridge.global_telescoping_nonneg` at `fVal = (dddFaces D).card`. -/
def K4PhysicalRealization.toK4Realization {D : RadialStrictVoronoiCover 30 radius}
    {cert : K4SliceCert} (hU : D.rho < upperRadius) (R : K4PhysicalRealization D cert) :
    K4Realization cert where
  faceVal := R.faceVal
  bndVal := R.bndVal
  padVal := R.padVal
  psiVal := R.psiVal
  fc6Val := R.fc6Val
  oracle := R.oracle
  psi_le := R.psi_le
  fc6_le := R.fc6_le
  fVal := (dddFaces D).card
  hfLo := R.family.f_ge
  hfHi := R.family.f_le
  coreTuple := R.coreTuple
  core := R.core
  startState := R.startState
  cycleEdges := R.cycleEdges
  cycle_mem := R.cycle_mem
  cycle_closed := R.cycle_closed
  telescoping := by
    have hphys := global_telescoping_nonneg D hU R.W R.hpsi
    linarith [R.dual_decomposition]

/-- **Physical Flow-Duality Slice Exclusion Theorem**:
if `checkK4Slice cert = true` and a strict competitor `D` admits a
`K4PhysicalRealization D cert` whose core tuple lies outside
`cert.exclCoreTuples`, then `False`. -/
theorem k4_physical_slice_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (R : K4PhysicalRealization D cert)
    (hNotExcl : ∀ ct, R.coreTuple = some ct → ct ∉ cert.exclCoreTuples) : False :=
  k4_slice_excluded hchk (R.toK4Realization hT.1) hNotExcl

/-- **Physical Complement-Set Slice Exclusion Theorem**:
combines a certified complement-set slice (`checkK4Slice cert = true`) on `D`
with separate refutations for every excluded core tuple `ct ∈ cert.exclCoreTuples`. -/
theorem k4_physical_complement_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : K4SliceCert}
    (hchk : checkK4Slice cert = true)
    (R : K4PhysicalRealization D cert)
    {ct : IntCoreTuple} (hCore : R.coreTuple = some ct)
    (hExcl : ct ∈ cert.exclCoreTuples → False) : False :=
  k4_complement_slice_excluded hchk (R.toK4Realization hT.1) hCore hExcl

/-- **Physical Complement-Set Union Accounting Exclusion Theorem**:
given `checkCoreUnion parent peeled excl = true`, if a strict competitor `D` has
integer core tuple `ct ∈ parent`, every `ct ∈ peeled` is covered by a certified
flow-duality slice `cert` (`checkK4Slice cert = true`, `ct ∉ cert.exclCoreTuples`)
admitting `K4PhysicalRealization D cert`, and every `ct ∈ excl` is excluded
separately, then `False`. -/
theorem k4_physical_union_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {parent peeled excl : List IntCoreTuple}
    (hUnion : checkCoreUnion parent peeled excl = true)
    {ct : IntCoreTuple} (hInParent : ct ∈ parent)
    (hPeeledSlices : ct ∈ peeled →
      ∃ cert : K4SliceCert,
        checkK4Slice cert = true ∧
        ct ∉ cert.exclCoreTuples ∧
        ∃ R : K4PhysicalRealization D cert, R.coreTuple = some ct)
    (hExcl : ct ∈ excl → False) : False := by
  refine k4_union_excluded hUnion hInParent ?_ hExcl
  intro hInPeeled
  obtain ⟨cert, hchk, hnotEx, R, hcore⟩ := hPeeledSlices hInPeeled
  exact k4_physical_slice_excluded D hT hchk R (fun ct' h' => by
    have heq : ct' = ct := Option.some.inj (h'.symm.trans hcore)
    subst heq
    exact hnotEx)

/-- **Physical Multi-Slice Family Exclusion Theorem**:
if every slice in `slices` passes `checkK4Slice` and `D` falls into some slice
`cert ∈ slices` admitting a `K4PhysicalRealization D cert` whose core tuple is
not in `cert.exclCoreTuples`, then `False`. -/
theorem k4_physical_family_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {slices : List K4SliceCert}
    (hAllSlices : slices.all checkK4Slice = true)
    (hCovered : ∃ cert ∈ slices, ∃ R : K4PhysicalRealization D cert,
      ∀ ct, R.coreTuple = some ct → ct ∉ cert.exclCoreTuples) : False := by
  obtain ⟨cert, hMem, R, hNotExcl⟩ := hCovered
  have hchk : checkK4Slice cert = true := List.all_eq_true.mp hAllSlices cert hMem
  exact k4_physical_slice_excluded D hT hchk R hNotExcl

/-! ## Section 4: Physical Two-Deep Decomposition & Eq. (7)-(8) Bridge on `D` -/

/-- Exact physical two-deep bridge extracted directly from a `d = 2` Voronoi
cover `D` whose two deep sites `{d_0, d_1}` are Voronoi-adjacent:
- `{d_0, d_1} = DeepSites D`,
- `{f_X, f_Y} = ddsFaces D` are the unique two Delaunay faces sharing `{d_0, d_1}`,
- `{p_X, p_Y} ⊆ ShellSites D` are the two distinct shell port vertices opposite
  the deep-deep edge `{d_0, d_1}` in `f_X` and `f_Y`. -/
structure TwoDeepBridge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  d0 : Fin D.m
  d1 : Fin D.m
  d0_ne_d1 : d0 ≠ d1
  deep_eq : DeepSites D = {d0, d1}
  deep_adj : VoronoiAdjacent D.center d0 d1
  fX : D.Face
  fY : D.Face
  fX_ne_fY : fX ≠ fY
  dds_eq : ddsFaces D = {fX, fY}
  pX : Fin D.m
  pY : Fin D.m
  pX_shell : pX ∈ ShellSites D
  pY_shell : pY ∈ ShellSites D
  pX_ne_pY : pX ≠ pY
  fX_val : fX.val = {d0, d1, pX}
  fY_val : fY.val = {d0, d1, pY}
  d0_dir : (d0, d1) ∈ directedEdges (positiveTriangle fX)
  d1_dir : (d1, d0) ∈ directedEdges (positiveTriangle fY)

/-- **Unconditional Physical Two-Deep Bridge Extraction on `D`**:
whenever `deepCount D = 2` and two deep sites `d0, d1 ∈ DeepSites D` are
Voronoi-adjacent, the unique pair of shared `DDS` faces `{f_X, f_Y}` and
distinct shell ports `{p_X, p_Y}` exist unconditionally on `D`. -/
def TwoDeepBridge.ofAdjacent {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hd2 : deepCount D = 2) {d0 d1 : Fin D.m}
    (hd0 : d0 ∈ DeepSites D) (hd1 : d1 ∈ DeepSites D)
    (hadj : VoronoiAdjacent D.center d0 d1) : TwoDeepBridge D := by
  have hne : d0 ≠ d1 := hadj.1
  have hdeep_eq : DeepSites D = {d0, d1} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne, DeepSites_card, hd2]
  have hd0_int : d0 ∈ D.interiorSites := DeepSites_subset_interior D hd0
  have hd0_nb : d0 ∉ DiskCovering.Geometry.UnitDiskVoronoi.unitBoundaryCells D.center :=
    (mem_interiorSites_iff D d0).mp hd0_int
  let st := step D.normalizedCover hd0_nb ⟨d1, hadj⟩
  let fX : D.Face := st.face.val
  have hfX_dir : (d0, d1) ∈ directedEdges (positiveTriangle fX) := st.radial_edge
  have hfX_owners := directed_edge_owners D.normalizedCover fX hfX_dir
  have hd0_fX : d0 ∈ fX.val := hfX_owners.choose_spec.2.1
  have hd1_fX : d1 ∈ fX.val := hfX_owners.choose_spec.2.2.1
  have hsec := interior_edge_second_face_of_mem D hd0_int fX hd0_fX hd1_fX hne
  let fY : D.Face := hsec.choose
  have hfY_ne : fY ≠ fX := hsec.choose_spec.1
  have hd0_fY : d0 ∈ fY.val := hsec.choose_spec.2.1
  have hd1_fY : d1 ∈ fY.val := hsec.choose_spec.2.2
  have hfY_dir : (d1, d0) ∈ directedEdges (positiveTriangle fY) := by
    have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle fY)
      (positiveTriangle_valid D.normalizedCover fY) d0 d1).mpr
      ⟨hne, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
    rcases hor with hfor | hrev
    · exact (hfY_ne (directed_edge_unique D.normalizedCover fY fX (d0, d1) hfor hfX_dir)).elim
    · exact hrev
  have hfY_owners := directed_edge_owners D.normalizedCover fY hfY_dir
  let pX : Fin D.m := hfX_owners.choose
  let pY : Fin D.m := hfY_owners.choose
  have hpX_spec := hfX_owners.choose_spec
  have hpY_spec := hfY_owners.choose_spec
  have hfX_val : fX.val = {d0, d1, pX} :=
    face_vertices_of_three D.normalizedCover fX hne
      hpX_spec.2.2.2.2.2.1 hpX_spec.2.2.2.2.1 hd0_fX hd1_fX hpX_spec.1
  have hfY_val : fY.val = {d0, d1, pY} :=
    face_vertices_of_three D.normalizedCover fY hne
      hpY_spec.2.2.2.2.1 hpY_spec.2.2.2.2.2.1 hd0_fY hd1_fY hpY_spec.1
  have hpX_ne_pY : pX ≠ pY := by
    intro heq
    apply hfY_ne
    apply Subtype.ext
    rw [hfY_val, hfX_val, heq]
  have hpX_shell : pX ∈ ShellSites D := by
    have hpX_int : pX ∈ D.interiorSites :=
      deep_neighbor_mem_interior D hd0 (adjacent_of_face D fX hpX_spec.2.2.2.2.2.1 hd0_fX hpX_spec.1)
    rw [← shell_union_deep_eq_interior D, Finset.mem_union] at hpX_int
    refine hpX_int.resolve_right fun hdp => ?_
    rw [hdeep_eq] at hdp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdp
    rcases hdp with h | h
    · exact hpX_spec.2.2.2.2.2.1 h.symm
    · exact hpX_spec.2.2.2.2.1 h.symm
  have hpY_shell : pY ∈ ShellSites D := by
    have hpY_int : pY ∈ D.interiorSites :=
      deep_neighbor_mem_interior D hd0 (adjacent_of_face D fY hpY_spec.2.2.2.2.1 hd0_fY hpY_spec.1)
    rw [← shell_union_deep_eq_interior D, Finset.mem_union] at hpY_int
    refine hpY_int.resolve_right fun hdp => ?_
    rw [hdeep_eq] at hdp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdp
    rcases hdp with h | h
    · exact hpY_spec.2.2.2.2.1 h.symm
    · exact hpY_spec.2.2.2.2.2.1 h.symm
  have hdds_eq : ddsFaces D = {fX, fY} := by
    ext f
    simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hc2
      have hsub_eq : f.val ∩ DeepSites D = DeepSites D :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hc2, DeepSites_card, hd2])
      have hsub : DeepSites D ⊆ f.val := by
        rw [← hsub_eq]; exact Finset.inter_subset_left
      have h0f : d0 ∈ f.val := hsub (by rw [hdeep_eq]; simp)
      have h1f : d1 ∈ f.val := hsub (by rw [hdeep_eq]; simp)
      have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
        (positiveTriangle_valid D.normalizedCover f) d0 d1).mpr
        ⟨hne, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
      rcases hor with hfor | hrev
      · exact Or.inl (directed_edge_unique D.normalizedCover f fX (d0, d1) hfor hfX_dir)
      · exact Or.inr (directed_edge_unique D.normalizedCover f fY (d1, d0) hrev hfY_dir)
    · rintro (rfl | rfl)
      · have hinter : fX.val ∩ DeepSites D = {d0, d1} := by
          rw [hfX_val, hdeep_eq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hx⟩; exact hx
          · rintro (rfl | rfl) <;> simp
        rw [hinter, Finset.card_pair hne]
      · have hinter : fY.val ∩ DeepSites D = {d0, d1} := by
          rw [hfY_val, hdeep_eq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hx⟩; exact hx
          · rintro (rfl | rfl) <;> simp
        rw [hinter, Finset.card_pair hne]
  exact ⟨d0, d1, hne, hdeep_eq, hadj, fX, fY, hfY_ne.symm, hdds_eq,
    pX, pY, hpX_shell, hpY_shell, hpX_ne_pY, hfX_val, hfY_val, hfX_dir, hfY_dir⟩

namespace TwoDeepBridge

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}

theorem d0_mem_deep (B : TwoDeepBridge D) : B.d0 ∈ DeepSites D := by
  rw [B.deep_eq]; simp

theorem d1_mem_deep (B : TwoDeepBridge D) : B.d1 ∈ DeepSites D := by
  rw [B.deep_eq]; simp

theorem deepCount_eq_two (B : TwoDeepBridge D) : deepCount D = 2 := by
  rw [← DeepSites_card D, B.deep_eq, Finset.card_pair B.d0_ne_d1]

theorem ddsFaces_card (B : TwoDeepBridge D) : (ddsFaces D).card = 2 := by
  rw [B.dds_eq, Finset.card_pair B.fX_ne_fY]

theorem fX_mem_incident_d0 (B : TwoDeepBridge D) : B.fX ∈ incidentFaces D B.d0 := by
  simp [incidentFaces, actualDelaunayFaces, B.fX_val]

theorem fY_mem_incident_d0 (B : TwoDeepBridge D) : B.fY ∈ incidentFaces D B.d0 := by
  simp [incidentFaces, actualDelaunayFaces, B.fY_val]

theorem fX_mem_incident_d1 (B : TwoDeepBridge D) : B.fX ∈ incidentFaces D B.d1 := by
  simp [incidentFaces, actualDelaunayFaces, B.fX_val]

theorem fY_mem_incident_d1 (B : TwoDeepBridge D) : B.fY ∈ incidentFaces D B.d1 := by
  simp [incidentFaces, actualDelaunayFaces, B.fY_val]

/-- The `DSS` faces of sector `0` (incident to `d_0` but not `d_1`). -/
def sector0Faces (B : TwoDeepBridge D) : Finset D.Face :=
  incidentFaces D B.d0 \ {B.fX, B.fY}

/-- The `DSS` faces of sector `1` (incident to `d_1` but not `d_0`). -/
def sector1Faces (B : TwoDeepBridge D) : Finset D.Face :=
  incidentFaces D B.d1 \ {B.fX, B.fY}

/-- Exact `DSS` face count around `d_0`: `a_0 = deg(d_0) - 2 ≥ 2`. -/
theorem sector0Faces_card (B : TwoDeepBridge D) :
    B.sector0Faces.card = siteDegree D B.d0 - 2 ∧ 2 ≤ siteDegree D B.d0 - 2 := by
  have hsub : ({B.fX, B.fY} : Finset D.Face) ⊆ incidentFaces D B.d0 := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact B.fX_mem_incident_d0
    · exact B.fY_mem_incident_d0
  have hinc := incidentFaces_card_eq_degree_of_interior D (DeepSites_subset_interior D B.d0_mem_deep)
  have hdeg4 := interior_degree_ge_four D (DeepSites_subset_interior D B.d0_mem_deep)
  unfold sector0Faces
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair B.fX_ne_fY, hinc]
  exact ⟨rfl, by unfold siteDegree; omega⟩

/-- Exact `DSS` face count around `d_1`: `a_1 = deg(d_1) - 2 ≥ 2`. -/
theorem sector1Faces_card (B : TwoDeepBridge D) :
    B.sector1Faces.card = siteDegree D B.d1 - 2 ∧ 2 ≤ siteDegree D B.d1 - 2 := by
  have hsub : ({B.fX, B.fY} : Finset D.Face) ⊆ incidentFaces D B.d1 := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact B.fX_mem_incident_d1
    · exact B.fY_mem_incident_d1
  have hinc := incidentFaces_card_eq_degree_of_interior D (DeepSites_subset_interior D B.d1_mem_deep)
  have hdeg4 := interior_degree_ge_four D (DeepSites_subset_interior D B.d1_mem_deep)
  unfold sector1Faces
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair B.fX_ne_fY, hinc]
  exact ⟨rfl, by unfold siteDegree; omega⟩

/-- Exact disjoint partition `dssFaces D = sector0Faces ∪ sector1Faces` and
total count `(dssFaces D).card = (deg(d_0) - 2) + (deg(d_1) - 2)`. -/
theorem dssFaces_partition (B : TwoDeepBridge D) :
    Disjoint B.sector0Faces B.sector1Faces ∧
    dssFaces D = B.sector0Faces ∪ B.sector1Faces ∧
    (dssFaces D).card = (siteDegree D B.d0 - 2) + (siteDegree D B.d1 - 2) := by
  have hdisj : Disjoint B.sector0Faces B.sector1Faces := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    simp only [sector0Faces, sector1Faces, Finset.mem_sdiff, incidentFaces,
      actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and] at hf0 hf1
    have hdds : f ∈ ddsFaces D := by
      simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
      have hinter : f.val ∩ DeepSites D = {B.d0, B.d1} := by
        rw [B.deep_eq]
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩; exact hx
        · rintro (rfl | rfl)
          · exact ⟨hf0.1, Or.inl rfl⟩
          · exact ⟨hf1.1, Or.inr rfl⟩
      rw [hinter, Finset.card_pair B.d0_ne_d1]
    rw [B.dds_eq] at hdds
    exact hf0.2 hdds
  have hunion : dssFaces D = B.sector0Faces ∪ B.sector1Faces := by
    ext f
    simp only [dssFaces, sector0Faces, sector1Faces, incidentFaces, actualDelaunayFaces,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      ← B.dds_eq]
    constructor
    · intro hc1
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
      have hzf : z ∈ f.val ∧ z ∈ DeepSites D := Finset.mem_inter.mp (by rw [hz]; simp)
      have hnot_dds : f ∉ ddsFaces D := by
        simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [B.deep_eq, Finset.mem_insert, Finset.mem_singleton] at hzf
      rcases hzf.2 with rfl | rfl
      · exact Or.inl ⟨hzf.1, hnot_dds⟩
      · exact Or.inr ⟨hzf.1, hnot_dds⟩
    · rintro (⟨h0, hnot⟩ | ⟨h1, hnot⟩)
      · have hnot1 : B.d1 ∉ f.val := by
          intro h1
          apply hnot
          simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
          have hinter : f.val ∩ DeepSites D = {B.d0, B.d1} := by
            rw [B.deep_eq]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hx⟩; exact hx
            · rintro (rfl | rfl)
              · exact ⟨h0, Or.inl rfl⟩
              · exact ⟨h1, Or.inr rfl⟩
          rw [hinter, Finset.card_pair B.d0_ne_d1]
        have hinter : f.val ∩ DeepSites D = {B.d0} := by
          rw [B.deep_eq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxf, rfl | rfl⟩
            · rfl
            · exact (hnot1 hxf).elim
          · rintro rfl; exact ⟨h0, Or.inl rfl⟩
        rw [hinter, Finset.card_singleton]
      · have hnot0 : B.d0 ∉ f.val := by
          intro h0
          apply hnot
          simp only [ddsFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and]
          have hinter : f.val ∩ DeepSites D = {B.d0, B.d1} := by
            rw [B.deep_eq]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hx⟩; exact hx
            · rintro (rfl | rfl)
              · exact ⟨h0, Or.inl rfl⟩
              · exact ⟨h1, Or.inr rfl⟩
          rw [hinter, Finset.card_pair B.d0_ne_d1]
        have hinter : f.val ∩ DeepSites D = {B.d1} := by
          rw [B.deep_eq]
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxf, rfl | rfl⟩
            · exact (hnot0 hxf).elim
            · rfl
          · rintro rfl; exact ⟨h1, Or.inr rfl⟩
        rw [hinter, Finset.card_singleton]
  refine ⟨hdisj, hunion, ?_⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, B.sector0Faces_card.1, B.sector1Faces_card.1]

/-- Extract the physical `TwoDeepSectorDP.D2Bucket` associated to a `TwoDeepBridge D`
and boundary-sector outer-owner counts `(L0, L1)`. -/
def extractBucket (B : TwoDeepBridge D) (L0 L1 : ℕ) : D2Bucket where
  a0 := siteDegree D B.d0 - 2
  a1 := siteDegree D B.d1 - 2
  L0 := L0
  L1 := L1
  gX := fanDegree D B.pX
  gY := fanDegree D B.pY

/-- Dihedral involution swapping both deep sites `(d_0 ↔ d_1)` and both port
sites `(p_X ↔ p_Y)` directly on the physical bridge `TwoDeepBridge D`. -/
def swapBoth (B : TwoDeepBridge D) : TwoDeepBridge D where
  d0 := B.d1
  d1 := B.d0
  d0_ne_d1 := B.d0_ne_d1.symm
  deep_eq := by rw [B.deep_eq, Finset.pair_comm]
  deep_adj := B.deep_adj.symm
  fX := B.fY
  fY := B.fX
  fX_ne_fY := B.fX_ne_fY.symm
  dds_eq := by rw [B.dds_eq, Finset.pair_comm]
  pX := B.pY
  pY := B.pX
  pX_shell := B.pY_shell
  pY_shell := B.pX_shell
  pX_ne_pY := B.pX_ne_pY.symm
  fX_val := by rw [B.fY_val]; ext x; simp; tauto
  fY_val := by rw [B.fX_val]; ext x; simp; tauto
  d0_dir := B.d1_dir
  d1_dir := B.d0_dir

theorem swapBoth_extractBucket (B : TwoDeepBridge D) (L0 L1 : ℕ) :
    B.swapBoth.extractBucket L1 L0 = (B.extractBucket L0 L1).mirrorSwap := rfl

end TwoDeepBridge

/-! ### Physical Eq. (7)-(8) Four-Segment Cauchy-Midpoint Bound on `D` -/

/-- Planar triangle inequality for `length (vsub · ·)`. -/
private theorem length_vsub_triangle (p q r : Point) :
    length (vsub r p) ≤ length (vsub q p) + length (vsub r q) := by
  have h1 : length (vsub r p) ^ 2 ≤ (length (vsub q p) + length (vsub r q)) ^ 2 := by
    rw [length_sq, add_sq, length_sq, length_sq]
    have hsplit : sqNorm (vsub r p) =
        sqNorm (vsub q p) + sqNorm (vsub r q) +
        2 * DiskCovering.Geometry.Basic.dot (vsub q p) (vsub r q) := by
      dsimp [sqNorm, vsub, DiskCovering.Geometry.Basic.dot]; ring
    have hcs := DiskCovering.Geometry.Basic.dot_le_length_mul (vsub q p) (vsub r q)
    linarith
  nlinarith [length_nonneg (vsub r p), length_nonneg (vsub q p), length_nonneg (vsub r q)]

/-- Four-segment planar triangle inequality for any 5-point path `q0-q1-q2-q3-q4`. -/
theorem length_vsub_four_step (q0 q1 q2 q3 q4 : Point) :
    length (vsub q4 q0) ≤
      length (vsub q1 q0) + length (vsub q2 q1) +
      length (vsub q3 q2) + length (vsub q4 q3) := by
  have h1 := length_vsub_triangle q0 q1 q4
  have h2 := length_vsub_triangle q1 q2 q4
  have h3 := length_vsub_triangle q2 q3 q4
  linarith

/-- **Physical Eq. (7)-(8) Four-Segment Cauchy-Midpoint Bound Directly on `D`**:
for any two boundary owners `(kX, kY)` connected by any four-segment chain
`O_{kX} - u_1 - u_2 - u_3 - O_{kY}` in the scaled Voronoi diagram of `D`,
certified Eq. (8) row (`checkD2Eq8Row = true`) containing `δ = angle(c'_{kX}, c'_{kY})`,
and positive percentage weights `wa100 + wb100 + wc100 + wd100 = 100`, the
weighted sum of squared normalized segment lengths satisfies the exact
Cauchy-midpoint lower bound at radial floor `M_0 = Q_0 - 1`. -/
theorem d2_physical_eq78_cauchy_bound (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true)
    (kX kY : Fin D.B) (u1 u2 u3 : Fin D.m)
    {wa100 wb100 wc100 wd100 : Nat}
    (hwa : 0 < wa100) (hwb : 0 < wb100) (hwc : 0 < wc100) (hwd : 0 < wd100)
    (hsum100 : wa100 + wb100 + wc100 + wd100 = 100)
    (hdLo : (row.dLoRaw : ℝ) / (S : ℝ) ≤
      angle (scaledCenter D (D.boundary.owner kX)) (scaledCenter D (D.boundary.owner kY)))
    (hdHi : angle (scaledCenter D (D.boundary.owner kX)) (scaledCenter D (D.boundary.owner kY)) ≤
      (row.dHiRaw : ℝ) / (S : ℝ)) :
    let q0 := scaledCenter D (D.boundary.owner kX)
    let q1 := scaledCenter D u1
    let q2 := scaledCenter D u2
    let q3 := scaledCenter D u3
    let q4 := scaledCenter D (D.boundary.owner kY)
    let d1 := length (vsub q1 q0) / upperRadius
    let d2 := length (vsub q2 q1) / upperRadius
    let d3 := length (vsub q3 q2) / upperRadius
    let d4 := length (vsub q4 q3) / upperRadius
    let sX := scaledNormRadius D (D.boundary.owner kX)
    let sY := scaledNormRadius D (D.boundary.owner kY)
    let δ := angle q0 q4
    4 * M0 ^ 2 * (((row.aNum : ℝ) / (eqDen : ℝ)) * δ + (row.b0Num : ℝ) / (eqDen : ℝ)) +
      4 * M0 * ((row.cNum : ℝ) / (eqDen : ℝ)) * ((sX - M0) + (sY - M0)) ≤
      d1 ^ 2 / ((wa100 : ℝ) / 100) + d2 ^ 2 / ((wb100 : ℝ) / 100) +
      d3 ^ 2 / ((wc100 : ℝ) / 100) + d4 ^ 2 / ((wd100 : ℝ) / 100) := by
  intro q0 q1 q2 q3 q4 d1 d2 d3 d4 sX sY δ
  have hu : 0 < upperRadius := upperRadius_pos
  have hM0_pos : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
  have hsX := (lemma_B1_radial_band D hU kX).1.le
  have hsY := (lemma_B1_radial_band D hU kY).1.le
  have hrow_snd := checkD2Eq8Row_sound hRow hdLo hdHi
  let L : ℝ := length (vsub q4 q0) / upperRadius
  have hL0 : 0 ≤ L := div_nonneg (length_nonneg _) hu.le
  have htri : L ≤ d1 + d2 + d3 + d4 := by
    have h4 := length_vsub_four_step q0 q1 q2 q3 q4
    have hdiv := div_le_div_of_nonneg_right h4 hu.le
    simpa only [L, d1, d2, d3, d4, add_div] using hdiv
  have hcos : sX ^ 2 + sY ^ 2 - 2 * sX * sY * Real.cos δ ≤ L ^ 2 := by
    have hsq := sqDist_div_U_sq_eq_chordSq q0 q4
    rw [chordSq_eq_cos] at hsq
    have hLsq : L ^ 2 = sqDist q0 q4 / upperRadius ^ 2 := by
      dsimp [L]
      rw [div_pow, length_sq, show sqNorm (vsub q4 q0) = sqDist q0 q4 by
        dsimp [sqNorm, vsub, sqDist]; ring]
    rw [hLsq]
    exact le_of_eq hsq.symm
  have hwaR : (0 : ℝ) < (wa100 : ℝ) / 100 := by positivity
  have hwbR : (0 : ℝ) < (wb100 : ℝ) / 100 := by positivity
  have hwcR : (0 : ℝ) < (wc100 : ℝ) / 100 := by positivity
  have hwdR : (0 : ℝ) < (wd100 : ℝ) / 100 := by positivity
  have hsumR : (wa100 : ℝ) / 100 + (wb100 : ℝ) / 100 + (wc100 : ℝ) / 100 + (wd100 : ℝ) / 100 = 1 := by
    have hnatR : (wa100 : ℝ) + (wb100 : ℝ) + (wc100 : ℝ) + (wd100 : ℝ) = 100 := by
      exact_mod_cast hsum100
    linarith
  exact eq78_cauchy_midpoint_bound hwaR hwbR hwcR hwdR hsumR hL0 htri
    hM0_pos hsX hsY hcos hrow_snd.1 hrow_snd.2.1 hrow_snd.2.2

/-- **Boundary-Cycle Summed Eq. (8) Minorant Directly from `checkD2Eq8Row`**:
whenever every consecutive scaled polar gap `scaledPolarGap D k` lies in
`[row.dLoRaw / S, row.dHiRaw / S]` for a certified `D2Eq8Row`, the full boundary
cycle satisfies `2π A + B · B0 ≤ ∑_k sin²(δ'_k / 2)`. -/
theorem d2_physical_boundary_cycle_eq8_bound (D : RadialStrictVoronoiCover 30 radius)
    (hU : D.rho < upperRadius) {B0 : Nat} {eqDen : Int} {row : D2Eq8Row}
    (hRow : checkD2Eq8Row B0 eqDen row = true)
    (hGap : ∀ k : Fin D.B,
      (row.dLoRaw : ℝ) / (S : ℝ) ≤ scaledPolarGap D k ∧
      scaledPolarGap D k ≤ (row.dHiRaw : ℝ) / (S : ℝ)) :
    2 * Real.pi * ((row.aNum : ℝ) / (eqDen : ℝ)) +
      (D.B : ℝ) * ((row.b0Num : ℝ) / (eqDen : ℝ)) ≤
      ∑ k : Fin D.B, sinHalfSq (scaledPolarGap D k) := by
  have hpt (k : Fin D.B) :
      ((row.aNum : ℝ) / (eqDen : ℝ)) * scaledPolarGap D k + (row.b0Num : ℝ) / (eqDen : ℝ) ≤
        sinHalfSq (scaledPolarGap D k) :=
    (checkD2Eq8Row_sound hRow (hGap k).1 (hGap k).2).1
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (lemma_B4_ccw_order D hU).2.2.2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- Direct wrapper transferring `Oracles.PhysicalBridge.scaled_boundary_cycle_eq8_sum`
onto any 30-disk strict competitor `D` satisfying `ResidualTarget D`. -/
theorem boundary_cycle_eq8_sum_of_residual (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {aIv b0Iv cIv : FixedIv} {A B0 c : ℝ}
    (hA : aIv.Contains A) (hB0 : b0Iv.Contains B0) (hc : cIv.Contains c)
    {depth : Nat} {seg : Box1}
    (hcert : DiskCovering.N30.Lower.Exact.CoordinateMVT.checkEq8Interval aIv b0Iv cIv depth seg = true)
    (hseg : ∀ k : Fin D.B, seg.Contains (scaledPolarGap D k)) :
    2 * Real.pi * A + (D.B : ℝ) * B0 ≤ ∑ k : Fin D.B, sinHalfSq (scaledPolarGap D k) :=
  scaled_boundary_cycle_eq8_sum D hT.1 hA hB0 hc hcert hseg

/-! ## Section 5: Physical `d = 2` Cover to `TwoDeepSectorDP.D2BucketRealization` -/

/-- Exact structural bucket match between a `d = 2` strict competitor `D`
equipped with a physical `TwoDeepBridge D` and a bucket DP record `bktDP` inside
`cert: D2BundleCert`. -/
structure MatchesD2Bucket (D : RadialStrictVoronoiCover 30 radius)
    (cert : D2BundleCert) (bktDP : D2BucketDP) (bridge : TwoDeepBridge D) : Prop where
  m_eq : D.m = cert.nTarget
  B_eq : D.B = cert.B
  K_eq : shellCount D = cert.K
  bucket_eq : bktDP.bucket = bridge.extractBucket bktDP.bucket.L0 bktDP.bucket.L1
  outer_partition :
    bktDP.bucket.L0 + bktDP.bucket.L1 + bktDP.bucket.gX + bktDP.bucket.gY =
      D.B - (if cert.e1Flag then 1 else 0)
  e1_match : singleEarCount D = if cert.e1Flag then 1 else 0

/-- Physical two-deep sector DP realization directly on a `d = 2` competitor
`D: RadialStrictVoronoiCover 30 radius` against a certified bundle `cert` and
active bucket record `bktDP`:
- `regime` confirms `RegimeD2 D` (`m = 30, d = 2, K = 28 - B ≥ 7`),
- `bridge` is the concrete physical `TwoDeepBridge D` (`{d_0, d_1}`, `{f_X, f_Y}`,
  `{p_X, p_Y}`),
- `bucket_match` matches `bktDP.bucket` to `bridge`'s exact sector face counts
  and port fan degrees,
- `W` is a balanced dual weight assignment on `D` (`wL + wR ≤ 0`) whose global
  telescoping sum is unconditionally `≥ 0` by `Oracles.PhysicalBridge.global_telescoping_nonneg`,
- `oracle` certifies face, ordinary-boundary, and cut-chord bounds,
- `path0, path1, jn, fanXWeight, fanYWeight` give the realized two-sector DAG
  traversal and join,
- `dual_decomposition` bounds `D`'s physical global telescoping sum above by
  the bucket's base + sector 0 + sector 1 + endpoint fan total. -/
structure D2Realization (D : RadialStrictVoronoiCover 30 radius)
    (cert : D2BundleCert) (bktDP : D2BucketDP) where
  regime : RegimeD2 D
  bridge : TwoDeepBridge D
  bucket_match : MatchesD2Bucket D cert bktDP bridge
  W : GlobalDualWeights D
  hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0
  faceVal : Nat → ℝ
  bndOrdVal : Nat → ℝ
  bndCutVal : Nat → ℝ
  oracle : D2OracleValid cert faceVal bndOrdVal bndCutVal
  jn : D2JoinSpec
  jn_mem : jn ∈ bktDP.joins.toList
  join_active :
    (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
    (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
      (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true)
  path0 : List (D2SectorTrans × Bool × Bool × Int)
  path1 : List (D2SectorTrans × Bool × Bool × Int)
  cu0 : Bool
  cu1 : Bool
  cx : Bool
  cy : Bool
  path0_sub : IsSubseq (path0.map Prod.fst) bktDP.sec0Trans.toList
  path1_sub : IsSubseq (path1.map Prod.fst) bktDP.sec1Trans.toList
  path0_steps : ∀ p ∈ path0, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2
  path1_steps : ∀ p ∈ path1, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2
  path0_walk :
    path0.foldl (fun cur p =>
      if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
      (some (0, false)) = some (jn.end0, cu0)
  path1_walk :
    path1.foldl (fun cur p =>
      if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
      (some (0, false)) = some (jn.end1, cu1)
  cut_budget :
    if cert.e1Flag then
      (cu0 = true ∧ cu1 = false ∧ cx = false ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = true ∧ cx = false ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = false ∧ cx = true ∧ cy = false) ∨
      (cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = true)
    else
      cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = false
  fanXWeight : Int
  fanYWeight : Int
  fanX_valid :
    ∀ vx0 optVx1, evalD2FanWeight cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) =
      some (vx0, optVx1) →
      (cx = false ∧ fanXWeight = vx0) ∨ (cx = true ∧ optVx1 = some fanXWeight)
  fanY_valid :
    ∀ vy0 optVy1, evalD2FanWeight cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) =
      some (vy0, optVy1) →
      (cy = false ∧ fanYWeight = vy0) ∨ (cy = true ∧ optVy1 = some fanYWeight)
  dual_decomposition :
    (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
      2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
    (bktDP.baseFaceIdxs.toList.map faceVal).sum +
      (if bktDP.basePiAngleNum == 0 then 0
       else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
      (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
      (((path0.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
      (((path1.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
      (fanXWeight : ℝ) / (S : ℝ) + (fanYWeight : ℝ) / (S : ℝ)

/-- Direct constructor of `D2Realization D cert bktDP` from a certified
`D2PhysicalOracleCert D cert`, automatically transferring all face, ordinary-boundary,
and cut-chord oracle bounds via `Oracles.PhysicalBridge`. -/
def D2Realization.ofOracleCert {D : RadialStrictVoronoiCover 30 radius}
    {cert : D2BundleCert} {bktDP : D2BucketDP} (hU : D.rho < upperRadius)
    (regime : RegimeD2 D)
    (bridge : TwoDeepBridge D)
    (bucket_match : MatchesD2Bucket D cert bktDP bridge)
    (W : GlobalDualWeights D)
    (hpsi : ∀ k : Fin D.B, W.wL k + W.wR (ownerPrev D k) ≤ 0)
    (O : D2PhysicalOracleCert D cert)
    (jn : D2JoinSpec) (jn_mem : jn ∈ bktDP.joins.toList)
    (join_active :
      (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).eCur +
        (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).eCur = bktDP.eTot ∧
      (3 ≤ cert.gMinMax → bktDP.portGe3 = true ∨
        (bktDP.sec0Nodes.getD jn.end0 ⟨0, false, #[]⟩).hasH3 = true ∨
        (bktDP.sec1Nodes.getD jn.end1 ⟨0, false, #[]⟩).hasH3 = true))
    (path0 path1 : List (D2SectorTrans × Bool × Bool × Int))
    (cu0 cu1 cx cy : Bool)
    (path0_sub : IsSubseq (path0.map Prod.fst) bktDP.sec0Trans.toList)
    (path1_sub : IsSubseq (path1.map Prod.fst) bktDP.sec1Trans.toList)
    (path0_steps : ∀ p ∈ path0, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2)
    (path1_steps : ∀ p ∈ path1, ValidSectorStep cert p.1 p.2.1 p.2.2.1 p.2.2.2)
    (path0_walk :
      path0.foldl (fun cur p =>
        if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
        (some (0, false)) = some (jn.end0, cu0))
    (path1_walk :
      path1.foldl (fun cur p =>
        if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
        (some (0, false)) = some (jn.end1, cu1))
    (cut_budget :
      if cert.e1Flag then
        (cu0 = true ∧ cu1 = false ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = true ∧ cx = false ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = true ∧ cy = false) ∨
        (cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = true)
      else
        cu0 = false ∧ cu1 = false ∧ cx = false ∧ cy = false)
    (fanXWeight fanYWeight : Int)
    (fanX_valid :
      ∀ vx0 optVx1, evalD2FanWeight cert (bktDP.fansX.getD jn.fanXIdx ⟨#[], #[], #[], #[]⟩) =
        some (vx0, optVx1) →
        (cx = false ∧ fanXWeight = vx0) ∨ (cx = true ∧ optVx1 = some fanXWeight))
    (fanY_valid :
      ∀ vy0 optVy1, evalD2FanWeight cert (bktDP.fansY.getD jn.fanYIdx ⟨#[], #[], #[], #[]⟩) =
        some (vy0, optVy1) →
        (cy = false ∧ fanYWeight = vy0) ∨ (cy = true ∧ optVy1 = some fanYWeight))
    (dual_decomposition :
      (∑ f : D.Face, dualFaceWeight W f) + (∑ k : Fin D.B, dualBoundaryWeight W k) -
        2 * Real.pi * W.L - 2 * Real.pi * (∑ v ∈ D.interiorSites, W.p v) ≤
      (bktDP.baseFaceIdxs.toList.map O.faceVal).sum +
        (if bktDP.basePiAngleNum == 0 then 0
         else ((bktDP.basePiAngleNum : ℝ) / (cert.den : ℝ)) * Real.pi) +
        (bktDP.baseB0Raw : ℝ) / (S : ℝ) +
        (((path0.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
        (((path1.map fun p => p.2.2.2).sum : Int) : ℝ) / (S : ℝ) +
        (fanXWeight : ℝ) / (S : ℝ) + (fanYWeight : ℝ) / (S : ℝ)) :
    D2Realization D cert bktDP where
  regime := regime
  bridge := bridge
  bucket_match := bucket_match
  W := W
  hpsi := hpsi
  faceVal := O.faceVal
  bndOrdVal := O.bndOrdVal
  bndCutVal := O.bndCutVal
  oracle := O.toOracleValid hU
  jn := jn
  jn_mem := jn_mem
  join_active := join_active
  path0 := path0
  path1 := path1
  cu0 := cu0
  cu1 := cu1
  cx := cx
  cy := cy
  path0_sub := path0_sub
  path1_sub := path1_sub
  path0_steps := path0_steps
  path1_steps := path1_steps
  path0_walk := path0_walk
  path1_walk := path1_walk
  cut_budget := cut_budget
  fanXWeight := fanXWeight
  fanYWeight := fanYWeight
  fanX_valid := fanX_valid
  fanY_valid := fanY_valid
  dual_decomposition := dual_decomposition

/-- **Core Bridge**: every `D2Realization D cert bktDP` directly constructs a
genuine `TwoDeepSectorDP.D2BucketRealization cert bktDP`, discharging
`telescoping` from `Oracles.PhysicalBridge.global_telescoping_nonneg`. -/
def D2Realization.toBucketRealization {D : RadialStrictVoronoiCover 30 radius}
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hU : D.rho < upperRadius) (R : D2Realization D cert bktDP) :
    D2BucketRealization cert bktDP where
  faceVal := R.faceVal
  bndOrdVal := R.bndOrdVal
  bndCutVal := R.bndCutVal
  oracle := R.oracle
  jn := R.jn
  jn_mem := R.jn_mem
  join_active := R.join_active
  path0 := R.path0
  path1 := R.path1
  cu0 := R.cu0
  cu1 := R.cu1
  cx := R.cx
  cy := R.cy
  path0_sub := R.path0_sub
  path1_sub := R.path1_sub
  path0_steps := R.path0_steps
  path1_steps := R.path1_steps
  path0_walk := R.path0_walk
  path1_walk := R.path1_walk
  cut_budget := R.cut_budget
  fanXWeight := R.fanXWeight
  fanYWeight := R.fanYWeight
  fanX_valid := R.fanX_valid
  fanY_valid := R.fanY_valid
  telescoping := by
    have hphys := global_telescoping_nonneg D hU R.W R.hpsi
    linarith [R.dual_decomposition]

/-- Helper: every element of a subsequence `IsSubseq xs ys` belongs to `ys`. -/
theorem mem_of_isSubseq {α : Type*} :
    ∀ {xs ys : List α}, IsSubseq xs ys → ∀ x ∈ xs, x ∈ ys
  | _, _, .nil _, _, hx => nomatch hx
  | _, _, .skip h, x, hx => List.mem_cons_of_mem _ (mem_of_isSubseq h x hx)
  | _, _, .cons h, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_isSubseq h x hxt)

/-- **Physical Sector-Path Flux Conservation**: for any `D2Realization` against a
certified bundle (`checkD2Bundle cert = true`), both sector paths `path0` and
`path1` automatically satisfy exact ear-count and flux-vector telescoping via
`TwoDeepSectorDP.d2_sector_path_flux_telescoping`. -/
theorem D2Realization.sector_flux_conserved {D : RadialStrictVoronoiCover 30 radius}
    {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (R : D2Realization D cert bktDP) :
    ((R.path0.map Prod.fst).map fun tr => DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.blockEarDelta tr.blockKind).sum =
      (bktDP.sec0Nodes.getD R.jn.end0 ⟨0, false, #[]⟩).eCur ∧
    ((R.path1.map Prod.fst).map fun tr => DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.blockEarDelta tr.blockKind).sum =
      (bktDP.sec1Nodes.getD R.jn.end1 ⟨0, false, #[]⟩).eCur ∧
    (∀ k < bktDP.baseFlux.size,
      ((R.path0.map Prod.fst).map fun tr => tr.fluxDelta.getD k 0).sum =
        (bktDP.sec0Nodes.getD R.jn.end0 ⟨0, false, #[]⟩).fluxVec.getD k 0) ∧
    (∀ k < bktDP.baseFlux.size,
      ((R.path1.map Prod.fst).map fun tr => tr.fluxDelta.getD k 0).sum =
        (bktDP.sec1Nodes.getD R.jn.end1 ⟨0, false, #[]⟩).fluxVec.getD k 0) := by
  unfold checkD2Bundle at hBundle
  simp only [Bool.and_eq_true] at hBundle
  have hBktOk := List.all_eq_true.mp hBundle.2.2 bktDP hMem
  unfold DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.checkD2BucketDP at hBktOk
  simp only [Bool.and_eq_true] at hBktOk
  have hcons0 := hBktOk.1.1.1.1.2
  have hcons1 := hBktOk.1.1.1.2
  have hwalk_forget :
      ∀ (l : List (D2SectorTrans × Bool × Bool × Int))
        (u0 u1 : Nat) (c0 c1 : Bool),
        l.foldl (fun cur p =>
          if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
          (some (u0, c0)) = some (u1, c1) →
        (l.map Prod.fst).foldl (fun cur tr =>
          if cur == some tr.src then some tr.dst else none) (some u0) = some u1 := by
    intro l
    induction l with
    | nil =>
      intro u0 u1 c0 c1 hw
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hw
      simp [hw.1]
    | cons hd tl ih =>
      intro u0 u1 c0 c1 hw
      rcases hd with ⟨tr, ci, co, wi⟩
      simp only [List.foldl_cons, List.map_cons] at hw ⊢
      have hm : u0 = tr.src ∧ c0 = ci := by
        by_cases h : (some (u0, c0) == some (tr.src, ci)) = true
        · simpa using h
        · have hf : (some (u0, c0) == some (tr.src, ci)) = false := Bool.eq_false_iff.mpr h
          have hnone : ∀ xs : List (D2SectorTrans × Bool × Bool × Int),
              xs.foldl (fun cur p =>
                if cur == some (p.1.src, p.2.1) then some (p.1.dst, p.2.2.1) else none)
                none = none := by
            intro xs; induction xs with
            | nil => rfl
            | cons _ _ ixs => simpa using ixs
          simp only [hf, Bool.false_eq_true, ↓reduceIte, hnone] at hw
          cases hw
      rcases hm with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte] at hw ⊢
      exact ih tr.dst u1 co c1 hw
  have h0 := d2_sector_path_flux_telescoping hcons0 (R.path0.map Prod.fst) R.jn.end0
    (mem_of_isSubseq R.path0_sub) (hwalk_forget R.path0 0 R.jn.end0 false R.cu0 R.path0_walk)
  have h1 := d2_sector_path_flux_telescoping hcons1 (R.path1.map Prod.fst) R.jn.end1
    (mem_of_isSubseq R.path1_sub) (hwalk_forget R.path1 0 R.jn.end1 false R.cu1 R.path1_walk)
  exact ⟨h0.2.1, h1.2.1, h0.2.2, h1.2.2⟩

/-- **Physical Two-Deep Bucket Exclusion Theorem**:
if `checkD2Bundle cert = true`, `bktDP ∈ cert.bucketDPs`, and `D` admits
`D2Realization D cert bktDP`, then `False`. -/
theorem d2_physical_bucket_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {cert : D2BundleCert} {bktDP : D2BucketDP}
    (hBundle : checkD2Bundle cert = true)
    (hMem : bktDP ∈ cert.bucketDPs.toList)
    (R : D2Realization D cert bktDP) : False :=
  two_deep_sector_dp_excluded hBundle hMem (R.toBucketRealization hT.1)

/-- **Physical Two-Deep Bundle Exclusion Theorem (with `exclBkts` Complement)**:
if `checkD2Bundle cert = true`, `checkD2BucketComplement expectedBkts cert = true`,
and a `d = 2` competitor `D` falls into bucket `b ∈ expectedBkts` (admitting a
`D2Realization D cert bktDP` whenever `b` is active in `cert`, and excluded
separately whenever `b ∈ cert.exclBkts`), then `False`. -/
theorem d2_physical_bundle_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (_hReg : RegimeD2 D)
    {expectedBkts : List D2Bucket} {cert : D2BundleCert}
    (hComp : checkD2BucketComplement expectedBkts cert = true)
    (hBundle : checkD2Bundle cert = true)
    {b : D2Bucket} (hbIn : b ∈ expectedBkts)
    (hActiveReal : ∀ bktDP ∈ cert.bucketDPs.toList,
      bktDP.bucket = b → D2Realization D cert bktDP)
    (hExcl : b ∈ cert.exclBkts → False) : False :=
  d2_complement_excluded hComp hBundle hbIn
    (fun bktDP hm heq => (hActiveReal bktDP hm heq).toBucketRealization hT.1) hExcl

/-- **Physical Two-Deep Multi-Bundle Family Exclusion Theorem**:
if every bundle in `bundles` passes `checkD2Bundle`, the bundles partition
`expectedBkts` (`checkD2BundlePartition expectedBkts bundles = true`), and a
`d = 2` competitor `D` falls into bucket `b ∈ expectedBkts` admitting a
`D2Realization D cert bktDP` on its covering bundle record, then `False`. -/
theorem d2_physical_family_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (_hReg : RegimeD2 D)
    {expectedBkts : List D2Bucket} {bundles : List D2BundleCert}
    (hPart : checkD2BundlePartition expectedBkts bundles = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    {b : D2Bucket} (hbIn : b ∈ expectedBkts)
    (hReal : ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
      bktDP.bucket = b → D2Realization D cert bktDP) : False :=
  d2_bucket_partition_excluded hPart hAllBundles hbIn
    (fun cert hc bktDP hb heq => (hReal cert hc bktDP hb heq).toBucketRealization hT.1)

/-- Exact multi-bundle + residual-complement check: every bucket in
`expectedBkts` is either actively certified in some bundle of `bundles` or
listed in `excl`. -/
def checkD2FamilyComplement (expectedBkts : List D2Bucket)
    (bundles : List D2BundleCert) (excl : List D2Bucket) : Bool :=
  expectedBkts.all fun b =>
    (bundles.any fun cert => (cert.bucketDPs.toList.map (fun x => x.bucket)).contains b) ||
    excl.contains b

/-- **Physical Two-Deep Multi-Bundle + Excluded-Buckets Family Exclusion Theorem**:
covers the case where a bucket family `expectedBkts` is partitioned across
certified bundles `bundles` plus a residual complement list `excl` discharged by
another backend (such as flow duality or Hermitian obstruction). -/
theorem d2_physical_family_complement_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (_hReg : RegimeD2 D)
    {expectedBkts : List D2Bucket} {bundles : List D2BundleCert} {excl : List D2Bucket}
    (hCov : checkD2FamilyComplement expectedBkts bundles excl = true)
    (hAllBundles : bundles.all checkD2Bundle = true)
    {b : D2Bucket} (hbIn : b ∈ expectedBkts)
    (hReal : ∀ cert ∈ bundles, ∀ bktDP ∈ cert.bucketDPs.toList,
      bktDP.bucket = b → D2Realization D cert bktDP)
    (hExcl : b ∈ excl → False) : False := by
  have hMem := List.all_eq_true.mp hCov b hbIn
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hMem
  rcases hMem with hAny | hEx
  · obtain ⟨cert, hcertMem, hbInCert⟩ := List.any_eq_true.mp hAny
    simp only [decide_eq_true_eq] at hbInCert
    obtain ⟨bktDP, hbktMem, hbktEq⟩ := List.mem_map.mp hbInCert
    have hchk := List.all_eq_true.mp hAllBundles cert hcertMem
    exact two_deep_sector_dp_excluded hchk hbktMem
      ((hReal cert hcertMem bktDP hbktMem hbktEq).toBucketRealization hT.1)
  · exact hExcl hEx

/-- **Dihedral Mirror-Orbit Physical Exclusion Theorem**:
when a two-deep bucket property `P` on `D` is invariant under `mirrorAxis` and
`mirrorPorts`, excluding every canonical bucket (`b.isCanonical = true`) via
certified `TwoDeepSectorDP` bundles excludes all buckets `b`. -/
theorem d2_physical_mirror_excluded {P : D2Bucket → Prop}
    (hAxis : ∀ b, P b → P b.mirrorAxis)
    (hPorts : ∀ b, P b → P b.mirrorPorts)
    (hCanon : ∀ b, b.isCanonical = true → ¬ P b)
    (b : D2Bucket) : ¬ P b :=
  d2_mirror_invariance hAxis hPorts hCanon b

/-! ## Section 6: End-to-End Instantiation Checks Against Pure-Kernel Certificates -/

/-- End-to-end instantiation check connecting `k4_physical_slice_excluded` to
`FlowDuality.sampleK4Slice_certified`. -/
theorem sampleK4_physical_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (R : K4PhysicalRealization D DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4Cert) :
    False :=
  k4_physical_slice_excluded D hT DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4Slice_certified R (by
    intro ct _
    simp [DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4Cert])

/-- End-to-end instantiation check connecting `k4_physical_slice_excluded` to
`FlowDuality.sampleK4ExcisedSlice_certified` (`a = 1, e1 = 1, e2 = 1`, `B0 = 13 ≠ B = 17`). -/
theorem sampleK4Excised_physical_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (R : K4PhysicalRealization D DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4ExcisedCert) :
    False :=
  k4_physical_slice_excluded D hT DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4ExcisedSlice_certified R (by
    intro ct _
    simp [DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4ExcisedCert, DiskCovering.N30.Lower.Energy.FlowDuality.sampleK4Cert])

/-- End-to-end instantiation check connecting `d2_physical_bucket_excluded` to
`TwoDeepSectorDP.sampleD2Bundle_certified`. -/
theorem sampleD2_physical_excluded (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D)
    (R : D2Realization D DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sampleD2Bundle DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sampleD2BucketDP) :
    False :=
  d2_physical_bucket_excluded D hT DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sampleD2Bundle_certified.1
    (by simp [DiskCovering.N30.Lower.Residual.TwoDeep.SectorVerifier.sampleD2Bundle]) R

end
end DiskCovering.N30.Lower.Residual.FlowDuality.Realization
