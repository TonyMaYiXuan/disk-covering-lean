module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.N30.Lower.Geometry.GraphTopology
public import DiskCovering.N30.Lower.Geometry.FixedScaleBridge
public import DiskCovering.N30.Lower.Geometry.StarAreaReduction
public import DiskCovering.N30.Lower.Geometry.DeepGraphClassification
public import DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
public import DiskCovering.Geometry.Radial.BoundaryEarCount
public import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
public import DiskCovering.Geometry.Basic.ActualFaceSupport

@[expose] public section

/-!
Continuous-to-discrete Voronoi graph extraction bridge directly on any
prepared strict competitor `D: RadialStrictVoronoiCover 30 radius` satisfying
`ResidualTarget D`:

1. **Concrete Site Partition & Actual Graph Extraction**:
   Exhaustive pairwise-disjoint partition of `Fin D.m` into `BoundarySites D`
   (`B`), `ShellSites D` (`K`), and `DeepSites D` (`d`), with `m = B + K + d`,
   `d ≥ 1`, `K ≥ 7`, actual finite Voronoi edge and Delaunay face sets
   (`voronoiEdges D.center`, `actualDelaunayFaces D`), exact incidence
   handshaking, Euler counts (`F = 2m - B - 2`, `E = 3m - B - 3`), minimum
   interior degree `≥ 4`, and no separating 3-cycles.
2. **Concrete Combinatorial Invariants on `D`**:
   Exact geometric extraction from `D`'s clipped Voronoi dual of boundary
   single `OOO` ears (`e_1`), quadrilateral `OOO` caps (`e_2`), attached leaves
   (`a`), pure-shell single/paired pockets (`c_1`, `c_2`), `SOO` fan degrees
   `g(s)` & zero-fans, and deep-star degrees `deg_D(v)`, proving
   `ValidK1Params (extractK1GraphParams D)` unconditionally.
3. **Direct Area-Deficit & `deep_star_deg_cap` / `m = 29` Bounds on `D`**:
   Exact unscaled star-polygon area telescoping, unconditional global deficit
   and interior degree caps directly from `VoronoiStarArea` +
   `FewCenters.priced_boundary_flux` (zero abstract hypotheses), sharp
   `deepStarRowsU30` soundness, and direct `m = 29` `-2 A_0` degree &
   no-adjacent-deg-4-deep theorems on `D`.
4. **Direct `OB1`–`OB3` Core Winding Bounds on `D`**:
   Direct Euclidean `SS`-chord barrier avoiding the central disk of radius
   `1 - 4 D.rho`, exact directed-boundary winding `+1` (`2π`) of the deep-core
   face patch via `DirectedBoundary` / `VoronoiPatchWinding` /
   `BoundaryCenterWinding`, unconditional core perimeter lower bound `≥ 5`,
   and unconditional `5 ≤ deg(v₀)` for every `d = 1` competitor.
5. **Exact Structural Regime Partition**:
   Mutually exclusive and exhaustive classification of every `ResidualTarget D`
   into the seven explicit structural regimes (`m = 29`, `d = 1` clean,
   `d = 1` nonclean, `d = 2`, `d = 3`, `d = 4`, `d ≥ 5`), with a master
   reduction directly to `NoStrictCover 30 radius`.
-/

namespace DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction

open DiskCovering.N30.Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.N30.Lower.Classification
  (diagram_faces priced_boundary_flux)
open DiskCovering.N30.Lower.Residual.Interface
  (Q0 M0 S0 ResidualTarget residual_target no_strict_cover_of_residual
   rho_lt_upperRadius rho_ge_lower rho_pos inv_rho_lt_five
   upperRadius_pos upperRadius_lt_quarter upperRadius_lt_one Q0_gt_four
   boundary_add_eleven_le)
open DiskCovering.N30.Lower.Geometry.GraphTopology
  (shellCount deepCount mem_interiorSites_iff interiorSites_eq
   three_cycle_is_face three_cycle_mem_faces interior_degree_ge_four
   interior_incident_faces_ge_four adjacent_of_face interior_edge_second_face_of_mem
   site_decomposition face_count_euler edge_count_euler
   deep_neighbor_mem_interior deep_nonempty shell_ge_seven)
open DiskCovering.N30.Lower.Geometry.FixedScaleBridge
  (scaleFactor scaleFactor_pos_lt_one scaledFaceArea scaledSectorArea
   polarGap polarGap_sum scaledPolarGap lemma_B4_ccw_order lemma_B5_area_telescoping
   cross_smul)
open DiskCovering.N30.Lower.Geometry.StarAreaReduction
  (A0 C1 A0_bounds A0_pos face_area_le_A0 face_deficit_nonneg
   lemma_2B_numeric_constant lemma_2B_no_adjacent_deg4_deep)
open DiskCovering.N30.Lower.Geometry.DeepGraphClassification
  (K1GraphParams ValidK1Params residual_graph_conservation
   deepCount_le_m_sub_B_sub_seven ob1_segment_avoids_origin_disk
   ob3CoreWindingRHS starDeficit starDeficitLo starDeficitLo_sound
   starDeficit_seven_gt_fifth interior_star_deficit_lower
   interior_star_deficit_le_global interior_deg_lt_of_deficit_cap
   disjoint_stars_excluded_of_deficit_cap single_deg4_deficit_gt
   a0Iv a0Iv_contains
   delta44 delta44Plus delta444 delta444Plus delta45
   twentyNine_deficit_shift twentyNine_b17_e1_deg_cap_and_no_deg4
   twentyNine_b16_e0_beats_quad_thresholds)
open DiskCovering.N30.Lower.Residual.Frontend.IntervalChecks
  (deepStarRowsU30 checkDeepStarBudgetU30 checkDeepStarBudgetU30_ok
   ob3ExcludedTuples ob3_winding_u30_lt_pi c1Iv c1Iv_contains)
open DiskCovering.N30.Lower.Residual.Frontend.CandidateExit
  (MatchesCandidateLeaf candidate_leaf_excluded)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic
  (cross length length_nonneg length_sq sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.Basic.VectorAngle (angle angle_mem_Icc gram)
open DiskCovering.Geometry.Basic.SignedAngle
open DiskCovering.Geometry.Basic.ActualFaceSupport
  (FaceCombination origin_face_has_no_boundary_owner)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree (neighbors mem_neighbors self_not_neighbor)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink (Neighbor siteGraph)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
  (positiveTriangle positiveTriangle_vertices positiveTriangle_valid
   directedEdges directed_or_swap_iff directed_edge_owners directed_edge_unique
   face_vertices_of_three)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
  (IncidentFace incident_card_eq_neighbor_card)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar (step)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar (exists_cycle step_edges)
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding
  (boundary_turn_zero edge_turn_antisymm)
open DiskCovering.Geometry.CentralPatch.CentralBarrier
  (shellSites deepSites shell_far deep_contains_origin)
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount (boundary_center_far)
open DiskCovering.Geometry.Radial.BoundaryFaceOrientation
  (outerEdges outer_edge_face full_boundary_eq_outer outer_turn_one)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence
  (boundary_pair_face_unique)
open DiskCovering.Geometry.Radial.BoundaryEarCount (twice_card_le_of_no_adjacent)
open DiskCovering.Geometry.Radial.BoundaryPathSpan (edge_length)
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
  (allEdges boundaryEdges boundary_partition sum_faces_eq_boundary)
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Concrete Site Partition and Actual Voronoi Graph Extraction -/

/-- The `B` boundary-owner sites of `D`. -/
def BoundarySites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  D.boundaryOwners

/-- The `K` shell sites of `D` (interior sites adjacent to at least one boundary owner). -/
def ShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  shellSites D.center

/-- The `d` deep sites of `D` (interior sites with no boundary-owner neighbor). -/
def DeepSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  deepSites D.center

/-- Actual finite set of clipped Delaunay (3-owner Voronoi) faces of `D`. -/
def actualDelaunayFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  Finset.univ

/-- Actual finite list of clipped Voronoi edges of `D`. -/
def voronoiEdgeList {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    List (Finset (Fin D.m)) :=
  (voronoiEdges D.center).toList

/-- Actual finite list of clipped Delaunay faces of `D`. -/
def actualDelaunayFaceList {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : List D.Face :=
  (actualDelaunayFaces D).toList

/-- Finite set of actual Voronoi edges incident to site `v`. -/
def incidentEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) :
    Finset (Finset (Fin D.m)) :=
  (voronoiEdges D.center).filter (fun e => v ∈ e)

/-- Finite set of actual Delaunay faces incident to site `v`. -/
def incidentFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) :
    Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => v ∈ f.val)

/-- Actual Voronoi dual degree of site `v` in `D`. -/
def siteDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (neighbors D.center v).card

/-- Deep-subgraph degree `deg_D(v)`: number of deep neighbors of `v`. -/
def deepDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (neighbors D.center v ∩ DeepSites D).card

/-- Shell-neighbor degree: number of shell neighbors of `v`. -/
def shellNeighborDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (v : Fin D.m) : ℕ :=
  (neighbors D.center v ∩ ShellSites D).card

theorem BoundarySites_eq_unitBoundaryCells {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) :
    BoundarySites D = unitBoundaryCells D.center := rfl

theorem BoundarySites_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (BoundarySites D).card = D.B :=
  D.boundary_count.symm

theorem ShellSites_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (ShellSites D).card = shellCount D := rfl

theorem DeepSites_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (DeepSites D).card = deepCount D := rfl

theorem actualDelaunayFaces_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (actualDelaunayFaces D).card = D.faces.card := by
  simp [actualDelaunayFaces, RadialStrictVoronoiCover.faces,
    DiskCovering.Geometry.Basic.PreparedCover.faces]

theorem mem_BoundarySites_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.m) :
    i ∈ BoundarySites D ↔ ∃ k : Fin D.B, D.boundary.owner k = i :=
  D.owner_iff i

theorem mem_ShellSites_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.m) :
    i ∈ ShellSites D ↔
      i ∈ D.interiorSites ∧ ∃ o ∈ BoundarySites D, VoronoiAdjacent D.center i o := by
  simp only [ShellSites, shellSites, Finset.mem_filter, ← interiorSites_eq D,
    BoundarySites_eq_unitBoundaryCells]

theorem mem_DeepSites_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (i : Fin D.m) :
    i ∈ DeepSites D ↔
      i ∈ D.interiorSites ∧ ∀ o ∈ BoundarySites D, ¬ VoronoiAdjacent D.center i o := by
  simp only [DeepSites, deepSites, Finset.mem_sdiff, ← interiorSites_eq D,
    shellSites, Finset.mem_filter, BoundarySites_eq_unitBoundaryCells]
  constructor
  · rintro ⟨hi, hns⟩
    refine ⟨hi, fun o ho hadj => hns ⟨hi, o, ho, hadj⟩⟩
  · rintro ⟨hi, hno⟩
    exact ⟨hi, fun ⟨_, o, ho, hadj⟩ => hno o ho hadj⟩

theorem ShellSites_subset_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    ShellSites D ⊆ D.interiorSites := by
  intro i hi
  exact ((mem_ShellSites_iff D i).mp hi).1

theorem DeepSites_subset_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    DeepSites D ⊆ D.interiorSites := by
  intro i hi
  exact ((mem_DeepSites_iff D i).mp hi).1

theorem disjoint_boundary_shell {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Disjoint (BoundarySites D) (ShellSites D) := by
  rw [Finset.disjoint_left]
  intro i hb hs
  have hint : i ∈ D.interiorSites := ShellSites_subset_interior D hs
  exact ((mem_interiorSites_iff D i).mp hint) hb

theorem disjoint_boundary_deep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Disjoint (BoundarySites D) (DeepSites D) := by
  rw [Finset.disjoint_left]
  intro i hb hd
  have hint : i ∈ D.interiorSites := DeepSites_subset_interior D hd
  exact ((mem_interiorSites_iff D i).mp hint) hb

theorem disjoint_shell_deep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Disjoint (ShellSites D) (DeepSites D) := by
  rw [Finset.disjoint_left]
  intro i hs hd
  exact (Finset.mem_sdiff.mp hd).2 hs

theorem shell_union_deep_eq_interior {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    ShellSites D ∪ DeepSites D = D.interiorSites := by
  ext i
  simp only [Finset.mem_union, mem_ShellSites_iff, mem_DeepSites_iff]
  by_cases hi : i ∈ D.interiorSites
  · by_cases hex : ∃ o ∈ BoundarySites D, VoronoiAdjacent D.center i o
    · simp [hi, hex]
    · push Not at hex
      simp only [hi, true_and, iff_true]
      exact Or.inr hex
  · simp [hi]

/-- Exact exhaustive three-layer partition `BoundarySites ∪ ShellSites ∪ DeepSites = univ`. -/
theorem site_partition_univ {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    BoundarySites D ∪ ShellSites D ∪ DeepSites D = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hb : i ∈ BoundarySites D
  · exact Or.inl (Or.inl hb)
  · have hi : i ∈ D.interiorSites := (mem_interiorSites_iff D i).mpr hb
    rw [← shell_union_deep_eq_interior D, Finset.mem_union] at hi
    rcases hi with hs | hd
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hd

theorem site_trichotomy {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) :
    i ∈ BoundarySites D ∨ i ∈ ShellSites D ∨ i ∈ DeepSites D := by
  have h := Finset.mem_univ i
  rw [← site_partition_univ D] at h
  simp only [Finset.mem_union] at h
  tauto

/-- Exact cardinality conservation `m = |BoundarySites| + |ShellSites| + |DeepSites|`. -/
theorem site_partition_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    D.m = (BoundarySites D).card + (ShellSites D).card + (DeepSites D).card := by
  rw [BoundarySites_card, ShellSites_card, DeepSites_card]
  exact site_decomposition D

/-- Bijection between Voronoi neighbors of `v` and actual Voronoi edges incident to `v`. -/
theorem incidentEdges_card_eq_degree {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (v : Fin D.m) :
    (incidentEdges D v).card = siteDegree D v := by
  have himg : (neighbors D.center v).image (fun w => ({v, w} : Finset (Fin D.m))) =
      incidentEdges D v := by
    ext e
    simp only [Finset.mem_image, mem_neighbors, incidentEdges, Finset.mem_filter,
      mem_voronoiEdges_iff]
    constructor
    · rintro ⟨w, hvw, rfl⟩
      exact ⟨(mem_voronoiEdges_iff D.center {v, w}).mp ((pair_mem_voronoiEdges_iff D.center v w).mpr hvw),
        by simp⟩
    · rintro ⟨⟨hcard, hp⟩, hve⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve
      rcases hve with rfl | rfl
      · refine ⟨b, (pair_mem_voronoiEdges_iff D.center v b).mp
          ((mem_voronoiEdges_iff D.center {v, b}).mpr ⟨hcard, hp⟩), rfl⟩
      · refine ⟨a, (pair_mem_voronoiEdges_iff D.center v a).mp
          ((mem_voronoiEdges_iff D.center {v, a}).mpr
            ⟨by simpa only [Finset.pair_comm] using hcard,
              by simpa only [Finset.pair_comm] using hp⟩),
          Finset.pair_comm v a⟩
  rw [← himg, Finset.card_image_of_injOn]
  · rfl
  · intro w₁ hw₁ w₂ hw₂ heq
    dsimp only at heq
    have hne₁ : v ≠ w₁ := (mem_neighbors.mp hw₁).1
    have hm : w₁ ∈ ({v, w₂} : Finset (Fin D.m)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hne₁.symm

/-- For every interior site `v`, the number of incident actual Delaunay faces equals its degree. -/
theorem incidentFaces_card_eq_degree_of_interior {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {v : Fin D.m} (hv : v ∈ D.interiorSites) :
    (incidentFaces D v).card = siteDegree D v := by
  have heq : (incidentFaces D v).card = Fintype.card (IncidentFace D.center v) := by
    rw [Fintype.card_subtype]
    rfl
  rw [heq]
  exact incident_card_eq_neighbor_card D.normalizedCover ((mem_interiorSites_iff D v).mp hv)

/-- Exact Voronoi dual handshaking identity `∑ v, deg(v) = 2 |E|`. -/
theorem actual_handshaking {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ v : Fin D.m, siteDegree D v) = 2 * (voronoiEdges D.center).card := by
  calc
    (∑ v : Fin D.m, siteDegree D v)
        = ∑ v : Fin D.m, (incidentEdges D v).card :=
          Finset.sum_congr rfl fun v _ => (incidentEdges_card_eq_degree D v).symm
    _ = ∑ v : Fin D.m, ∑ e ∈ voronoiEdges D.center, if v ∈ e then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [incidentEdges, Finset.card_filter]
    _ = ∑ e ∈ voronoiEdges D.center, ∑ v : Fin D.m, if v ∈ e then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ e ∈ voronoiEdges D.center, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hc : e.card = 2 := ((mem_voronoiEdges_iff D.center e).mp he).1
          rw [← Finset.card_filter]
          simpa using hc
    _ = 2 * (voronoiEdges D.center).card := by simp [Nat.mul_comm]

/-- Exact face-incidence double count `∑ v, |incidentFaces v| = 3 |F|`. -/
theorem actual_face_incidence_sum {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ v : Fin D.m, (incidentFaces D v).card) = 3 * D.faces.card := by
  calc
    (∑ v : Fin D.m, (incidentFaces D v).card)
        = ∑ v : Fin D.m, ∑ f ∈ actualDelaunayFaces D, if v ∈ f.val then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [incidentFaces, Finset.card_filter]
    _ = ∑ f ∈ actualDelaunayFaces D, ∑ v : Fin D.m, if v ∈ f.val then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ f ∈ actualDelaunayFaces D, 3 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.card_filter]
          simpa using f.card
    _ = 3 * D.faces.card := by
          simp [actualDelaunayFaces_card, Nat.mul_comm]

/-- Deep-site degree decomposes strictly into deep neighbors plus shell neighbors
(deep sites have no boundary-owner neighbors). -/
theorem deep_site_degree_split {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    neighbors D.center v ⊆ ShellSites D ∪ DeepSites D ∧
    siteDegree D v = deepDegree D v + shellNeighborDegree D v := by
  have hsub : neighbors D.center v ⊆ ShellSites D ∪ DeepSites D := by
    intro w hw
    rw [shell_union_deep_eq_interior D]
    exact deep_neighbor_mem_interior D hv (mem_neighbors.mp hw)
  refine ⟨hsub, ?_⟩
  have hpart : neighbors D.center v =
      (neighbors D.center v ∩ DeepSites D) ∪ (neighbors D.center v ∩ ShellSites D) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hw
      rcases Finset.mem_union.mp (hsub hw) with hs | hd
      · exact Or.inr ⟨hw, hs⟩
      · exact Or.inl ⟨hw, hd⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint (neighbors D.center v ∩ DeepSites D)
      (neighbors D.center v ∩ ShellSites D) :=
    (disjoint_shell_deep D).symm.mono Finset.inter_subset_right Finset.inter_subset_right
  unfold siteDegree deepDegree shellNeighborDegree
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj]

theorem deepDegree_lt_deepCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {v : Fin D.m} (hv : v ∈ DeepSites D) :
    deepDegree D v < deepCount D := by
  have hsub : neighbors D.center v ∩ DeepSites D ⊆ (DeepSites D).erase v := by
    intro w hw
    obtain ⟨hn, hd⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_erase.mpr ⟨(mem_neighbors.mp hn).1.symm, hd⟩
  have hc := Finset.card_le_card hsub
  have her : ((DeepSites D).erase v).card + 1 = (DeepSites D).card :=
    Finset.card_erase_add_one hv
  unfold deepDegree
  rw [← DeepSites_card D]
  omega

/-- Every deep site serving the origin exists under `ResidualTarget D`. -/
theorem exists_origin_deep_site (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ∃ v ∈ DeepSites D, VoronoiCell D.center v (0, 0) := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  have hq : D.rho < 1 / 4 := hT.1.trans upperRadius_lt_quarter
  exact deep_contains_origin (L := 1 / 4) D.covering hq
    (by norm_num) (by norm_num) (by linarith)

/-- No actual Voronoi face containing the origin can contain any boundary owner. -/
theorem origin_face_no_boundary_site (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (f : D.Face) (H : FaceCombination D.base f (0, 0))
    {i : Fin D.m} (hi : i ∈ f.val) : i ∉ BoundarySites D :=
  origin_face_has_no_boundary_owner D.base
    (hT.1.trans (upperRadius_lt_quarter.trans (by norm_num))) f H hi

/-- Master bundle of concrete Voronoi graph invariants directly on any
`D: RadialStrictVoronoiCover 30 radius` with `ResidualTarget D`. -/
theorem extracted_core_invariants (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    D.m = (BoundarySites D).card + (ShellSites D).card + (DeepSites D).card ∧
    1 ≤ (DeepSites D).card ∧
    7 ≤ (ShellSites D).card ∧
    (∀ v ∈ DeepSites D, 4 ≤ siteDegree D v) ∧
    (∀ v ∈ ShellSites D, 4 ≤ siteDegree D v) ∧
    (∀ a b c : Fin D.m,
      VoronoiAdjacent D.center a b →
      VoronoiAdjacent D.center b c →
      VoronoiAdjacent D.center c a →
      ∃ f ∈ actualDelaunayFaces D, f.val = {a, b, c}) ∧
    (actualDelaunayFaces D).card + D.B + 2 = 2 * D.m ∧
    (voronoiEdges D.center).card + D.B + 3 = 3 * D.m := by
  have hc := residual_graph_conservation D hT
  refine ⟨site_partition_card D, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_, hc.2.2.2.2.2⟩
  · intro v hv
    exact interior_degree_ge_four D (DeepSites_subset_interior D hv)
  · intro v hv
    exact interior_degree_ge_four D (ShellSites_subset_interior D hv)
  · intro a b c hab hbc hca
    obtain ⟨f, hf⟩ := three_cycle_is_face D hab hbc hca
    exact ⟨f, Finset.mem_univ f, hf⟩
  · rw [actualDelaunayFaces_card]
    exact hc.2.2.2.2.1

/-! ### Section 2: Boundary Cycle Indexing, Ears (`e_1, e_2`), Leaves (`a`), Pockets (`c_1, c_2`), and Fans (`g`) -/

/-- Forward shift on the CCW boundary-owner cycle `Fin D.B`. -/
def boundaryShift {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) (r : ℕ) : Fin D.B :=
  ⟨(k.val + r) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩

/-- Predecessor on the CCW boundary-owner cycle `Fin D.B`. -/
def boundaryPrev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : Fin D.B :=
  ⟨(k.val + D.B - 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩

theorem boundaryShift_zero {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : boundaryShift D k 0 = k := by
  apply Fin.ext
  simp [boundaryShift, Nat.mod_eq_of_lt k.isLt]

theorem boundaryShift_one {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : boundaryShift D k 1 = D.boundary.next k := rfl

theorem boundaryShift_add {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) (r s : ℕ) :
    boundaryShift D (boundaryShift D k r) s = boundaryShift D k (r + s) := by
  apply Fin.ext
  simp only [boundaryShift, Nat.mod_add_mod, Nat.add_assoc]

theorem boundaryNext_prev {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : D.boundary.next (boundaryPrev D k) = k := by
  have hpos := D.boundary.count_pos
  have hk := k.isLt
  apply Fin.ext
  change ((k.val + D.B - 1) % D.B + 1) % D.B = k.val
  rw [Nat.mod_add_mod, show k.val + D.B - 1 + 1 = k.val + D.B by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem boundaryPrev_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : boundaryPrev D (D.boundary.next k) = k := by
  have hpos := D.boundary.count_pos
  have hk := k.isLt
  apply Fin.ext
  change ((k.val + 1) % D.B + D.B - 1) % D.B = k.val
  by_cases h : k.val + 1 < D.B
  · rw [Nat.mod_eq_of_lt h, show k.val + 1 + D.B - 1 = k.val + D.B by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hlast : k.val + 1 = D.B := by omega
    rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : D.B - 1 < D.B)]
    omega

theorem boundaryPrev_injective {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Function.Injective (boundaryPrev D) := by
  intro a b h
  have := congrArg D.boundary.next h
  rwa [boundaryNext_prev, boundaryNext_prev] at this

theorem boundaryShift_eq_iff {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) {r s : ℕ} (hr : r < D.B) (hs : s < D.B) :
    boundaryShift D k r = boundaryShift D k s ↔ r = s := by
  constructor
  · intro h
    have hv : (k.val + r) % D.B = (k.val + s) % D.B := congrArg Fin.val h
    have hk := k.isLt
    by_cases h1 : k.val + r < D.B <;> by_cases h2 : k.val + s < D.B
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1,
        show (k.val + s) % D.B = k.val + s - D.B by
          rw [← Nat.mod_eq_of_lt (show k.val + s - D.B < D.B by omega),
            ← Nat.add_mod_right (k.val + s - D.B) D.B,
            show k.val + s - D.B + D.B = k.val + s by omega]] at hv
      omega
    · rw [Nat.mod_eq_of_lt h2,
        show (k.val + r) % D.B = k.val + r - D.B by
          rw [← Nat.mod_eq_of_lt (show k.val + r - D.B < D.B by omega),
            ← Nat.add_mod_right (k.val + r - D.B) D.B,
            show k.val + r - D.B + D.B = k.val + r by omega]] at hv
      omega
    · rw [show (k.val + r) % D.B = k.val + r - D.B by
            rw [← Nat.mod_eq_of_lt (show k.val + r - D.B < D.B by omega),
              ← Nat.add_mod_right (k.val + r - D.B) D.B,
              show k.val + r - D.B + D.B = k.val + r by omega],
          show (k.val + s) % D.B = k.val + s - D.B by
            rw [← Nat.mod_eq_of_lt (show k.val + s - D.B < D.B by omega),
              ← Nat.add_mod_right (k.val + s - D.B) D.B,
              show k.val + s - D.B + D.B = k.val + s by omega]] at hv
      omega
  · rintro rfl; rfl

theorem seven_le_boundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    7 ≤ D.B :=
  D.boundary.seven_le_count D.normalizedCover D.rho_half

/-- Every boundary edge `(O_k, O_{k+1})` belongs to a unique actual Voronoi face. -/
theorem exists_unique_boundary_edge_face {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    ∃! f : D.Face,
      D.boundary.owner k ∈ f.val ∧ D.boundary.owner (D.boundary.next k) ∈ f.val := by
  obtain ⟨f, hf⟩ := outer_edge_face D.boundary D.normalizedCover D.rho_half k
  obtain ⟨_, _, ha, hb, _, _, _, _⟩ := directed_edge_owners D.normalizedCover f hf
  refine ⟨f, ⟨ha, hb⟩, ?_⟩
  intro g ⟨hga, hgb⟩
  have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
    D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; omega) k
  exact boundary_pair_face_unique D.normalizedCover hne (D.boundary.switch_unit k)
    (D.boundary.switch_cells k).1 (D.boundary.switch_cells k).2 g f hga hgb ha hb

/-- The canonical unique Voronoi face incident to the `k`-th boundary edge `(O_k, O_{k+1})`. -/
def boundaryEdgeFace {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : D.Face :=
  (exists_unique_boundary_edge_face D k).choose

theorem boundaryEdgeFace_mem_left {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    D.boundary.owner k ∈ (boundaryEdgeFace D k).val :=
  (exists_unique_boundary_edge_face D k).choose_spec.1.1

theorem boundaryEdgeFace_mem_right {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    D.boundary.owner (D.boundary.next k) ∈ (boundaryEdgeFace D k).val :=
  (exists_unique_boundary_edge_face D k).choose_spec.1.2

theorem boundaryEdgeFace_unique {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) {f : D.Face}
    (h1 : D.boundary.owner k ∈ f.val)
    (h2 : D.boundary.owner (D.boundary.next k) ∈ f.val) :
    f = boundaryEdgeFace D k :=
  (exists_unique_boundary_edge_face D k).choose_spec.2 f ⟨h1, h2⟩

/-- The canonical third (apex) site of the unique face on the `k`-th boundary edge. -/
def boundaryEdgeApex {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : Fin D.m :=
  (face_exists_third_label (boundaryEdgeFace D k)
    (D.boundary.owner k) (D.boundary.owner (D.boundary.next k))).choose

theorem boundaryEdgeApex_spec {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    boundaryEdgeApex D k ∈ (boundaryEdgeFace D k).val ∧
    boundaryEdgeApex D k ≠ D.boundary.owner k ∧
    boundaryEdgeApex D k ≠ D.boundary.owner (D.boundary.next k) :=
  (face_exists_third_label (boundaryEdgeFace D k)
    (D.boundary.owner k) (D.boundary.owner (D.boundary.next k))).choose_spec

theorem boundaryEdgeFace_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    (boundaryEdgeFace D k).val =
      {D.boundary.owner k, D.boundary.owner (D.boundary.next k), boundaryEdgeApex D k} := by
  have hsp := boundaryEdgeApex_spec D k
  have hne : D.boundary.owner k ≠ D.boundary.owner (D.boundary.next k) :=
    D.boundary.neighbor_labels_ne (by have h7 : 7 ≤ D.boundary.count := seven_le_boundary D; omega) k
  exact face_vertices_of_three D.normalizedCover (boundaryEdgeFace D k)
    hne hsp.2.1.symm hsp.2.2.symm
    (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k) hsp.1

/-- The apex of any boundary edge is never a deep site: it is either a boundary
owner (`OOO` boundary edge) or a shell site (`SOO` boundary edge). -/
theorem boundaryEdgeApex_mem_boundary_or_shell {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (k : Fin D.B) :
    boundaryEdgeApex D k ∈ BoundarySites D ∨ boundaryEdgeApex D k ∈ ShellSites D := by
  have hsp := boundaryEdgeApex_spec D k
  rcases site_trichotomy D (boundaryEdgeApex D k) with hb | hs | hd
  · exact Or.inl hb
  · exact Or.inr hs
  · exfalso
    have hadj : VoronoiAdjacent D.center (boundaryEdgeApex D k) (D.boundary.owner k) :=
      adjacent_of_face D (boundaryEdgeFace D k) hsp.2.1 hsp.1 (boundaryEdgeFace_mem_left D k)
    exact ((mem_DeepSites_iff D (boundaryEdgeApex D k)).mp hd).2
      (D.boundary.owner k) (D.boundary.owner_boundary k) hadj

/-- Boundary edge `k` belongs to an `OOO` face (its apex is a boundary owner). -/
def isOOOBoundaryEdge {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : Prop :=
  boundaryEdgeApex D k ∈ BoundarySites D

/-- Finite set of `OOO` boundary-edge indices on `Fin D.B`. -/
def oooBoundaryEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.B) :=
  Finset.univ.filter (isOOOBoundaryEdge D)

/-- `SOO` boundary edges supported by a shell site `s`: all boundary edges whose
unique boundary face has apex `s`. -/
def shellBoundaryEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (s : Fin D.m) : Finset (Fin D.B) :=
  Finset.univ.filter (fun k => boundaryEdgeApex D k = s)

/-- `SOO` fan degree `g(s)` of a shell site `s`. -/
def fanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (s : Fin D.m) : ℕ :=
  (shellBoundaryEdges D s).card

/-- Zero-fan shell sites (`g(s) = 0`): shell sites adjacent to the boundary yet
supporting zero `SOO` boundary faces. -/
def zeroFanSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (ShellSites D).filter (fun s => fanDegree D s = 0)

/-- Number of zero-fan shell sites. -/
def zeroFanCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (zeroFanSites D).card

/-- Maximum `SOO` fan degree `gMax` across all shell sites of `D`. -/
def maxFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (ShellSites D).sup (fanDegree D)

theorem fanDegree_le_maxFanDegree {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {s : Fin D.m} (hs : s ∈ ShellSites D) :
    fanDegree D s ≤ maxFanDegree D :=
  Finset.le_sup (f := fanDegree D) hs

/-- Exact boundary-edge partition law:
`∑ s ∈ ShellSites D, g(s) + |oooBoundaryEdges D| = B`. -/
theorem fanDegree_sum_add_ooo_eq_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (∑ s ∈ ShellSites D, fanDegree D s) + (oooBoundaryEdges D).card = D.B := by
  have hpart : (Finset.univ : Finset (Fin D.B)) =
      (ShellSites D).biUnion (shellBoundaryEdges D) ∪ oooBoundaryEdges D := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
      shellBoundaryEdges, oooBoundaryEdges, Finset.mem_filter, true_and, true_iff]
    rcases boundaryEdgeApex_mem_boundary_or_shell D k with hb | hs
    · exact Or.inr hb
    · exact Or.inl ⟨boundaryEdgeApex D k, hs, rfl⟩
  have hdisj_shell : (↑(ShellSites D) : Set (Fin D.m)).PairwiseDisjoint (shellBoundaryEdges D) := by
    intro s₁ _ s₂ _ hne
    change Disjoint (shellBoundaryEdges D s₁) (shellBoundaryEdges D s₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have e1 : boundaryEdgeApex D k = s₁ := (Finset.mem_filter.mp hk₁).2
    have e2 : boundaryEdgeApex D k = s₂ := (Finset.mem_filter.mp hk₂).2
    exact hne (e1.symm.trans e2)
  have hdisj_ooo : Disjoint ((ShellSites D).biUnion (shellBoundaryEdges D)) (oooBoundaryEdges D) := by
    rw [Finset.disjoint_left]
    intro k hks hko
    obtain ⟨s, hs, hk⟩ := Finset.mem_biUnion.mp hks
    have he : boundaryEdgeApex D k = s := (Finset.mem_filter.mp hk).2
    have hb : boundaryEdgeApex D k ∈ BoundarySites D := (Finset.mem_filter.mp hko).2
    exact Finset.disjoint_left.mp (disjoint_boundary_shell D) (he ▸ hb) hs
  have hcard : D.B = ((ShellSites D).biUnion (shellBoundaryEdges D) ∪ oooBoundaryEdges D).card := by
    rw [← hpart]; simp
  rw [Finset.card_union_of_disjoint hdisj_ooo, Finset.card_biUnion hdisj_shell] at hcard
  exact hcard.symm

/-- Raw `OOO` boundary ear tip at index `k`: the two consecutive boundary edges
`prev k` and `k` share the same unique Voronoi face `{O_{k-1}, O_k, O_{k+1}}`. -/
def isRawOOOEars {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Prop :=
  boundaryEdgeFace D (boundaryPrev D k) = boundaryEdgeFace D k

/-- Forward quadrilateral `OOO` cap rooted at ear tip `k`: the next boundary edge
`next k` closes the second `OOO` face `{O_{k-1}, O_{k+1}, O_{k+2}}`. -/
def isForwardQuadCap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Prop :=
  isRawOOOEars D k ∧
  D.boundary.owner (boundaryPrev D k) ∈ (boundaryEdgeFace D (D.boundary.next k)).val

/-- Backward quadrilateral `OOO` cap rooted at ear tip `k`: the preceding boundary
edge `prev (prev k)` closes the second `OOO` face `{O_{k-2}, O_{k-1}, O_{k+1}}`. -/
def isBackwardQuadCap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Prop :=
  isRawOOOEars D k ∧
  D.boundary.owner (D.boundary.next k) ∈
    (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val

/-- Quadrilateral `OOO` cap rooted at ear tip `k` (`e_2`). -/
def isQuadCap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Prop :=
  isForwardQuadCap D k ∨ isBackwardQuadCap D k

/-- Standalone single `OOO` ear rooted at ear tip `k` (`e_1`). -/
def isSingleEar {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (k : Fin D.B) : Prop :=
  isRawOOOEars D k ∧ ¬ isQuadCap D k

/-- Finite set of all raw `OOO` ear tips. -/
def rawOOOEars {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.B) :=
  Finset.univ.filter (isRawOOOEars D)

/-- Finite set of standalone single `OOO` ear indices (`e_1`). -/
def singleEarIndices {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.B) :=
  Finset.univ.filter (isSingleEar D)

/-- Finite set of quadrilateral `OOO` cap indices (`e_2`). -/
def quadCapIndices {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.B) :=
  Finset.univ.filter (isQuadCap D)

/-- Count `e_1` of single `OOO` ears on `D`. -/
def singleEarCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (singleEarIndices D).card

/-- Count `e_2` of quadrilateral `OOO` caps on `D`. -/
def quadCapCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (quadCapIndices D).card

/-- Attached leaf shell sites (`a`): shell sites that are interior leaves
(at most one interior neighbor) supporting at least one `SOO` boundary face. -/
def attachedLeafSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (ShellSites D).filter (fun s =>
    (neighbors D.center s ∩ D.interiorSites).card ≤ 1 ∧ 1 ≤ fanDegree D s)

/-- Count `a` of attached leaves on `D`. -/
def attachedLeafCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (attachedLeafSites D).card

/-- Pure-shell pocket sites (`s_out`): shell sites with no deep-site neighbor. -/
def pureShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (ShellSites D).filter (fun s => ∀ v ∈ DeepSites D, ¬ VoronoiAdjacent D.center s v)

/-- Deep-adjacent shell sites (the inner shell ring `R`). -/
def deepShellSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (ShellSites D).filter (fun s => ∃ v ∈ DeepSites D, VoronoiAdjacent D.center s v)

/-- Single-vertex pure-shell pockets (`c_1`): isolated vertices of `G[pureShellSites D]`. -/
def singlePocketSites {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset (Fin D.m) :=
  (pureShellSites D).filter (fun s => ∀ t ∈ pureShellSites D, ¬ VoronoiAdjacent D.center s t)

/-- Paired pure-shell pockets (`c_2`): isolated `K_2` edges in `G[pureShellSites D]`. -/
def doublePocketEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Finset (Finset (Fin D.m)) :=
  (voronoiEdges D.center).filter (fun e =>
    ∃ s₁ s₂ : Fin D.m, s₁ ∈ pureShellSites D ∧ s₂ ∈ pureShellSites D ∧ s₁ ≠ s₂ ∧
      e = {s₁, s₂} ∧
      neighbors D.center s₁ ∩ pureShellSites D = {s₂} ∧
      neighbors D.center s₂ ∩ pureShellSites D = {s₁})

/-- Count `c_1` of single pure-shell pockets on `D`. -/
def singlePocketCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (singlePocketSites D).card

/-- Count `c_2` of paired pure-shell pockets on `D`. -/
def doublePocketCount {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℕ :=
  (doublePocketEdges D).card

/-! #### Exact Geometric Conservation Proofs for `(e_1, e_2, a, c_1, c_2)` on `D` -/

private theorem shift_prev_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    boundaryShift D (boundaryPrev D (boundaryPrev D k)) 1 = boundaryPrev D k ∧
    boundaryShift D (boundaryPrev D (boundaryPrev D k)) 2 = k ∧
    boundaryShift D (boundaryPrev D (boundaryPrev D k)) 3 = D.boundary.next k ∧
    boundaryShift D (boundaryPrev D (boundaryPrev D k)) 4 = boundaryShift D k 2 := by
  have h1 : boundaryShift D (boundaryPrev D (boundaryPrev D k)) 1 = boundaryPrev D k := by
    rw [boundaryShift_one, boundaryNext_prev]
  have h2 : boundaryShift D (boundaryPrev D (boundaryPrev D k)) 2 = k := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← boundaryShift_add, h1, boundaryShift_one, boundaryNext_prev]
  have h3 : boundaryShift D (boundaryPrev D (boundaryPrev D k)) 3 = D.boundary.next k := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ← boundaryShift_add, h2, boundaryShift_one]
  have h4 : boundaryShift D (boundaryPrev D (boundaryPrev D k)) 4 = boundaryShift D k 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, ← boundaryShift_add, h2]
  exact ⟨h1, h2, h3, h4⟩

private theorem owner_five_distinct {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    let m2 := boundaryPrev D (boundaryPrev D k)
    let m1 := boundaryPrev D k
    let p1 := D.boundary.next k
    let p2 := boundaryShift D k 2
    m2 ≠ m1 ∧ m2 ≠ k ∧ m2 ≠ p1 ∧ m2 ≠ p2 ∧
    m1 ≠ k ∧ m1 ≠ p1 ∧ m1 ≠ p2 ∧ k ≠ p1 ∧ k ≠ p2 ∧ p1 ≠ p2 := by
  have h7 := seven_le_boundary D
  obtain ⟨h1, h2, h3, h4⟩ := shift_prev_eq D k
  intro m2 m1 p1 p2
  have h0 : boundaryShift D m2 0 = m2 := boundaryShift_zero D m2
  have h1' : boundaryShift D m2 1 = m1 := h1
  have h2' : boundaryShift D m2 2 = k := h2
  have h3' : boundaryShift D m2 3 = p1 := h3
  have h4' : boundaryShift D m2 4 = p2 := h4
  have hne {r s : ℕ} (hr : r < 5) (hs : s < 5) (hrs : r ≠ s) :
      boundaryShift D m2 r ≠ boundaryShift D m2 s :=
    (boundaryShift_eq_iff D m2 (by omega) (by omega)).not.mpr hrs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0 ▸ h1' ▸ hne (by decide) (by decide) (by decide)
  · exact h0 ▸ h2' ▸ hne (by decide) (by decide) (by decide)
  · exact h0 ▸ h3' ▸ hne (by decide) (by decide) (by decide)
  · exact h0 ▸ h4' ▸ hne (by decide) (by decide) (by decide)
  · exact h1' ▸ h2' ▸ hne (by decide) (by decide) (by decide)
  · exact h1' ▸ h3' ▸ hne (by decide) (by decide) (by decide)
  · exact h1' ▸ h4' ▸ hne (by decide) (by decide) (by decide)
  · exact h2' ▸ h3' ▸ hne (by decide) (by decide) (by decide)
  · exact h2' ▸ h4' ▸ hne (by decide) (by decide) (by decide)
  · exact h3' ▸ h4' ▸ hne (by decide) (by decide) (by decide)

theorem rawOOOEars_face_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k : Fin D.B} (hk : isRawOOOEars D k) :
    (boundaryEdgeFace D k).val =
      {D.boundary.owner (boundaryPrev D k), D.boundary.owner k,
        D.boundary.owner (D.boundary.next k)} := by
  have hd := owner_five_distinct D k
  have hprev : D.boundary.owner (boundaryPrev D k) ∈ (boundaryEdgeFace D k).val := by
    rw [← hk]
    exact boundaryEdgeFace_mem_left D (boundaryPrev D k)
  exact face_vertices_of_three D.normalizedCover (boundaryEdgeFace D k)
    (D.owner_injective.ne hd.2.2.2.2.1)
    (D.owner_injective.ne hd.2.2.2.2.2.1)
    (D.owner_injective.ne hd.2.2.2.2.2.2.2.1)
    hprev (boundaryEdgeFace_mem_left D k) (boundaryEdgeFace_mem_right D k)

theorem forwardQuadCap_face_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k : Fin D.B} (hk : isForwardQuadCap D k) :
    (boundaryEdgeFace D (D.boundary.next k)).val =
      {D.boundary.owner (boundaryPrev D k), D.boundary.owner (D.boundary.next k),
        D.boundary.owner (boundaryShift D k 2)} := by
  have hd := owner_five_distinct D k
  have hnext2 : D.boundary.next (D.boundary.next k) = boundaryShift D k 2 := by
    rw [← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
  have hr : D.boundary.owner (boundaryShift D k 2) ∈
      (boundaryEdgeFace D (D.boundary.next k)).val := by
    rw [← hnext2]; exact boundaryEdgeFace_mem_right D (D.boundary.next k)
  exact face_vertices_of_three D.normalizedCover (boundaryEdgeFace D (D.boundary.next k))
    (D.owner_injective.ne hd.2.2.2.2.2.1)
    (D.owner_injective.ne hd.2.2.2.2.2.2.1)
    (D.owner_injective.ne hd.2.2.2.2.2.2.2.2.2)
    hk.2 (boundaryEdgeFace_mem_left D (D.boundary.next k)) hr

theorem backwardQuadCap_face_val {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k : Fin D.B} (hk : isBackwardQuadCap D k) :
    (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val =
      {D.boundary.owner (boundaryPrev D (boundaryPrev D k)),
        D.boundary.owner (boundaryPrev D k),
        D.boundary.owner (D.boundary.next k)} := by
  have hd := owner_five_distinct D k
  have hr : D.boundary.owner (boundaryPrev D k) ∈
      (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k))).val := by
    have h := boundaryEdgeFace_mem_right D (boundaryPrev D (boundaryPrev D k))
    rwa [boundaryNext_prev] at h
  exact face_vertices_of_three D.normalizedCover
    (boundaryEdgeFace D (boundaryPrev D (boundaryPrev D k)))
    (D.owner_injective.ne hd.1)
    (D.owner_injective.ne hd.2.2.1)
    (D.owner_injective.ne hd.2.2.2.2.2.1)
    (boundaryEdgeFace_mem_left D (boundaryPrev D (boundaryPrev D k))) hr hk.2

/-- Two consecutive boundary indices cannot both be raw `OOO` ear tips. -/
theorem rawOOOEars_not_next {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k : Fin D.B} (hk : isRawOOOEars D k) :
    ¬ isRawOOOEars D (D.boundary.next k) := by
  intro hnext
  have hd := owner_five_distinct D k
  have hnext2 : D.boundary.next (D.boundary.next k) = boundaryShift D k 2 := by
    rw [← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
  have hmem : D.boundary.owner (boundaryShift D k 2) ∈ (boundaryEdgeFace D k).val := by
    rw [← hnext2]
    have h1 := boundaryEdgeFace_mem_right D (D.boundary.next k)
    have h2 : boundaryEdgeFace D (D.boundary.next k) = boundaryEdgeFace D k := by
      have := hnext.symm
      rwa [boundaryPrev_next] at this
    rwa [h2] at h1
  rw [rawOOOEars_face_val D hk] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact hd.2.2.2.2.2.2.1 (D.owner_injective h).symm
  · exact hd.2.2.2.2.2.2.2.2.1 (D.owner_injective h).symm
  · exact hd.2.2.2.2.2.2.2.2.2 (D.owner_injective h).symm

/-- Direct pigeonhole bound `2 * |rawOOOEars D| ≤ B` via `BoundaryEarCount`. -/
theorem twice_rawOOOEars_le_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    2 * (rawOOOEars D).card ≤ D.B :=
  twice_card_le_of_no_adjacent (rawOOOEars D) D.boundary.next D.boundary.next_injective
    (fun k hk => by
      simp only [rawOOOEars, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact rawOOOEars_not_next D hk)

/-- The cyclic indices of the boundary edges owned exclusively by an ear tip `k`:
`2` edges for a single `OOO` ear, `3` edges for a quadrilateral `OOO` cap. -/
def earOwnedEdges {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) : Finset (Fin D.B) :=
  if isForwardQuadCap D k then
    {boundaryPrev D k, k, D.boundary.next k}
  else if isBackwardQuadCap D k then
    {boundaryPrev D (boundaryPrev D k), boundaryPrev D k, k}
  else
    {boundaryPrev D k, k}

theorem earOwnedEdges_card {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (k : Fin D.B) :
    (earOwnedEdges D k).card = if isQuadCap D k then 3 else 2 := by
  have hd := owner_five_distinct D k
  unfold earOwnedEdges isQuadCap
  by_cases hf : isForwardQuadCap D k
  · simp [hf, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1]
  · by_cases hb : isBackwardQuadCap D k
    · simp [hf, hb, hd.1, hd.2.1, hd.2.2.2.2.1]
    · simp [hf, hb, hd.2.2.2.2.1]

/-- Helper: cyclic triple pattern `{a-1, a, a+1}` uniquely identifies its center
and cannot equal a `(2, 1)`-gap triple `{b-1, b+1, b+2}` or `{b-2, b-1, b+1}`
whenever `7 ≤ B`. -/
private theorem triple_pattern_ident {B : ℕ} (h7 : 7 ≤ B)
    (next prev : Fin B → Fin B)
    (hnext : ∀ x : Fin B, (next x).val = (x.val + 1) % B)
    (hprev : ∀ x : Fin B, next (prev x) = x) :
    (∀ a b : Fin B, ({prev a, a, next a} : Finset (Fin B)) = {prev b, b, next b} → a = b) ∧
    (∀ a b : Fin B, ({prev a, a, next a} : Finset (Fin B)) ≠ {prev b, next b, next (next b)}) ∧
    (∀ a b : Fin B, ({prev a, a, next a} : Finset (Fin B)) ≠ {prev (prev b), prev b, next b}) ∧
    (∀ a b : Fin B, ({prev a, next a, next (next a)} : Finset (Fin B)) =
      {prev b, next b, next (next b)} → a = b) ∧
    (∀ a b : Fin B, ({prev (prev a), prev a, next a} : Finset (Fin B)) =
      {prev (prev b), prev b, next b} → a = b) ∧
    (∀ a b : Fin B, ({prev a, next a, next (next a)} : Finset (Fin B)) ≠
      {prev (prev b), prev b, next b}) := by
  have hprev_val (x : Fin B) : (prev x).val = (x.val + B - 1) % B := by
    have h1 := hnext (prev x)
    rw [hprev x] at h1
    have hx := x.isLt
    have hp := (prev x).isLt
    by_cases h0 : x.val = 0
    · rw [h0] at h1 ⊢
      have : (prev x).val = B - 1 := by
        by_contra hne
        have hlt : (prev x).val + 1 < B := by omega
        rw [Nat.mod_eq_of_lt hlt] at h1; omega
      rw [this, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have : (prev x).val = x.val - 1 := by
        by_cases hlt : (prev x).val + 1 < B
        · rw [Nat.mod_eq_of_lt hlt] at h1; omega
        · have he : (prev x).val + 1 = B := by omega
          rw [he, Nat.mod_self] at h1; omega
      rw [this, show x.val + B - 1 = (x.val - 1) + B by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hdist_eq (x y : Fin B) :
      ((x.val + B - y.val) % B) = 1 ↔ next y = x := by
    have hx := x.isLt; have hy := y.isLt
    constructor
    · intro h
      apply Fin.ext; rw [hnext y]
      by_cases hxy : y.val ≤ x.val
      · rw [show x.val + B - y.val = (x.val - y.val) + B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        have hyB : y.val + 1 = B := by omega
        rw [hyB, Nat.mod_self]; omega
    · intro h
      have hv := congrArg Fin.val h; rw [hnext y] at hv
      by_cases hlt : y.val + 1 < B
      · rw [Nat.mod_eq_of_lt hlt] at hv
        rw [show x.val + B - y.val = 1 + B by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · have hyB : y.val + 1 = B := by omega
        rw [hyB, Nat.mod_self] at hv
        rw [← hv, zero_add, show B - y.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  -- Count adjacent pairs `(u, v)` with `next u = v` inside a 3-element Finset `T`.
  let adjPairs (T : Finset (Fin B)) : Finset (Fin B) := T.filter (fun u => next u ∈ T)
  have hmem_iff (T : Finset (Fin B)) (u : Fin B) : u ∈ adjPairs T ↔ u ∈ T ∧ next u ∈ T :=
    Finset.mem_filter
  have hnext_inj : Function.Injective next := by
    intro u v h; apply Fin.ext
    have hu := u.isLt; have hv := v.isLt
    have h' := congrArg Fin.val h; rw [hnext u, hnext v] at h'
    by_cases h1 : u.val + 1 < B <;> by_cases h2 : v.val + 1 < B
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'; omega
    · rw [Nat.mod_eq_of_lt h1, show v.val + 1 = B by omega, Nat.mod_self] at h'; omega
    · rw [Nat.mod_eq_of_lt h2, show u.val + 1 = B by omega, Nat.mod_self] at h'; omega
    · omega
  have hprev_inj : Function.Injective prev := by
    intro u v h; have := congrArg next h; rwa [hprev, hprev] at this
  have hnext_ne_n (x : Fin B) (k : ℕ) (hk0 : 0 < k) (hk : k < B) :
      (next^[k] x) ≠ x := by
    have hiter (m : ℕ) (z : Fin B) : (next^[m] z).val = (z.val + m) % B := by
      induction m generalizing z with
      | zero => simp [Nat.mod_eq_of_lt z.isLt]
      | succ m ih =>
        rw [Function.iterate_succ_apply, ih, hnext z, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m]
    intro he
    have hv := congrArg Fin.val he; rw [hiter k x] at hv
    have hx := x.isLt
    by_cases hlt : x.val + k < B
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show (x.val + k) % B = x.val + k - B by
        rw [← Nat.mod_eq_of_lt (show x.val + k - B < B by omega),
          ← Nat.add_mod_right (x.val + k - B) B,
          show x.val + k - B + B = x.val + k by omega]] at hv
      omega
  have hnot_next_in_tri (x : Fin B) : next (next x) ∉ ({prev x, x, next x} : Finset (Fin B)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg next h; rw [hprev x] at this
      exact hnext_ne_n x 3 (by omega) (by omega) this
    · exact hnext_ne_n x 2 (by omega) (by omega)
    · exact hnext_ne_n (next x) 1 (by omega) (by omega)
  have h_adj_A (x : Fin B) : adjPairs {prev x, x, next x} = {prev x, x} := by
    ext u
    simp only [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hu2⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot_next_in_tri x (by simpa using hu2)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Or.inr (Or.inl (hprev x))⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have h_adj_F (x : Fin B) : adjPairs {prev x, next x, next (next x)} = {next x} := by
    ext u
    simp only [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hu2⟩
      · rw [hprev x] at hu2
        rcases hu2 with h | h | h
        · have := congrArg next h; rw [hprev x] at this
          exact (hnext_ne_n x 1 (by omega) (by omega) this).elim
        · exact (hnext_ne_n x 1 (by omega) (by omega) h.symm).elim
        · exact (hnext_ne_n x 2 (by omega) (by omega) h.symm).elim
      · rfl
      · rcases hu2 with h | h | h
        · have := congrArg next h; rw [hprev x] at this
          exact (hnext_ne_n x 4 (by omega) (by omega) this).elim
        · exact (hnext_ne_n (next x) 2 (by omega) (by omega) h).elim
        · exact (hnext_ne_n (next (next x)) 1 (by omega) (by omega) h).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  have h_adj_B (x : Fin B) : adjPairs {prev (prev x), prev x, next x} = {prev (prev x)} := by
    ext u
    simp only [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hu2⟩
      · rfl
      · rw [hprev x] at hu2
        rcases hu2 with h | h | h
        · have := congrArg next (congrArg next h); rw [hprev, hprev] at this
          exact (hnext_ne_n x 2 (by omega) (by omega) this).elim
        · have := congrArg next h; rw [hprev] at this
          exact (hnext_ne_n x 1 (by omega) (by omega) this).elim
        · exact (hnext_ne_n x 1 (by omega) (by omega) h.symm).elim
      · rcases hu2 with h | h | h
        · have := congrArg next (congrArg next h); rw [hprev, hprev] at this
          exact (hnext_ne_n x 4 (by omega) (by omega) this).elim
        · have := congrArg next h; rw [hprev] at this
          exact (hnext_ne_n x 3 (by omega) (by omega) this).elim
        · exact (hnext_ne_n (next x) 1 (by omega) (by omega) h).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inr (Or.inl (hprev (prev x)))⟩
  have hcard_pair (x : Fin B) : ({prev x, x} : Finset (Fin B)).card = 2 := by
    have hne : prev x ≠ x := fun h =>
      hnext_ne_n x 1 (by omega) (by omega)
        (by change next x = x; conv_lhs => rw [← h]; exact hprev x)
    simp [hne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b heq
    have hadj := congrArg adjPairs heq
    rw [h_adj_A a, h_adj_A b] at hadj
    have hmem : a ∈ ({prev b, b} : Finset (Fin B)) := by rw [← hadj]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have hpb : prev (prev b) ∈ ({prev b, b} : Finset (Fin B)) := by rw [← hadj]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpb
      rcases hpb with h | h
      · have := congrArg next h; rw [hprev, hprev] at this
        exact (hnext_ne_n b 1 (by omega) (by omega)
          (by change next b = b; conv_lhs => rw [← this]; exact hprev b)).elim
      · have := congrArg next (congrArg next h); rw [hprev, hprev] at this
        exact (hnext_ne_n b 2 (by omega) (by omega) this.symm).elim
    · rfl
  · intro a b heq
    have hc := congrArg (fun T => (adjPairs T).card) heq
    rw [h_adj_A a, h_adj_F b, hcard_pair, Finset.card_singleton] at hc
    omega
  · intro a b heq
    have hc := congrArg (fun T => (adjPairs T).card) heq
    rw [h_adj_A a, h_adj_B b, hcard_pair, Finset.card_singleton] at hc
    omega
  · intro a b heq
    have hadj := congrArg adjPairs heq
    rw [h_adj_F a, h_adj_F b, Finset.singleton_inj] at hadj
    exact hnext_inj hadj
  · intro a b heq
    have hadj := congrArg adjPairs heq
    rw [h_adj_B a, h_adj_B b, Finset.singleton_inj] at hadj
    exact hprev_inj (hprev_inj hadj)
  · intro a b heq
    have hadj := congrArg adjPairs heq
    rw [h_adj_F a, h_adj_B b, Finset.singleton_inj] at hadj
    have hpa : prev a ∈ ({prev (prev b), prev b, next b} : Finset (Fin B)) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
    rcases hpa with h | h | h
    · have hna : prev a = next a := h.trans hadj.symm
      have h2 : next^[2] a = a := by
        change next (next a) = a
        rw [← hna, hprev a]
      exact hnext_ne_n a 2 (by omega) (by omega) h2
    · have hab : a = b := hprev_inj h
      subst hab
      have h3 : next^[3] a = a := by
        change next (next (next a)) = a
        rw [hadj, hprev, hprev]
      exact hnext_ne_n a 3 (by omega) (by omega) h3
    · have h5 : next^[5] (prev (prev b)) = prev (prev b) := by
        change next (next (next (next (next (prev (prev b)))))) = prev (prev b)
        rw [hprev (prev b), hprev b, ← h, hprev a, hadj]
      exact hnext_ne_n (prev (prev b)) 5 (by omega) (by omega) h5

private theorem earOwnedEdges_face_image {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) {k j : Fin D.B}
    (hk : isRawOOOEars D k) (hj : j ∈ earOwnedEdges D k) :
    (boundaryEdgeFace D j).val =
        ({boundaryPrev D k, k, D.boundary.next k} : Finset (Fin D.B)).image D.boundary.owner ∨
      (isForwardQuadCap D k ∧ (boundaryEdgeFace D j).val =
        ({boundaryPrev D k, D.boundary.next k,
          D.boundary.next (D.boundary.next k)} : Finset (Fin D.B)).image D.boundary.owner) ∨
      (isBackwardQuadCap D k ∧ (boundaryEdgeFace D j).val =
        ({boundaryPrev D (boundaryPrev D k), boundaryPrev D k,
          D.boundary.next k} : Finset (Fin D.B)).image D.boundary.owner) := by
  have hnext2 : D.boundary.next (D.boundary.next k) = boundaryShift D k 2 := by
    rw [← boundaryShift_one, ← boundaryShift_one, boundaryShift_add]
  have h_ear_val : (boundaryEdgeFace D k).val =
      ({boundaryPrev D k, k, D.boundary.next k} : Finset (Fin D.B)).image D.boundary.owner := by
    rw [rawOOOEars_face_val D hk]
    simp [Finset.image_insert]
  unfold earOwnedEdges at hj
  by_cases hf : isForwardQuadCap D k
  · simp only [hf, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · left; rw [hk]; exact h_ear_val
    · left; exact h_ear_val
    · right; left; refine ⟨hf, ?_⟩
      rw [forwardQuadCap_face_val D hf, ← hnext2]
      simp [Finset.image_insert]
  · simp only [hf, ↓reduceIte] at hj
    by_cases hb : isBackwardQuadCap D k
    · simp only [hb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · right; right; refine ⟨hb, ?_⟩
        rw [backwardQuadCap_face_val D hb]
        simp [Finset.image_insert]
      · left; rw [hk]; exact h_ear_val
      · left; exact h_ear_val
    · simp only [hb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · left; rw [hk]; exact h_ear_val
      · left; exact h_ear_val

/-- Every edge owned by an ear or quadrilateral cap is an `OOO` boundary edge. -/
theorem earOwnedEdges_subset_ooo {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {k : Fin D.B} (hk : isRawOOOEars D k) :
    earOwnedEdges D k ⊆ oooBoundaryEdges D := by
  intro j hj
  simp only [oooBoundaryEdges, Finset.mem_filter, Finset.mem_univ, true_and, isOOOBoundaryEdge]
  have hmem : boundaryEdgeApex D j ∈ (boundaryEdgeFace D j).val := (boundaryEdgeApex_spec D j).1
  rcases earOwnedEdges_face_image D hk hj with h | ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    rw [h] at hmem
    obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hmem
    rw [← hidx]
    exact D.boundary.owner_boundary idx

/-- Distinct raw `OOO` ear tips own pairwise-disjoint boundary-edge sets. -/
theorem earOwnedEdges_pairwiseDisjoint {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    (↑(rawOOOEars D) : Set (Fin D.B)).PairwiseDisjoint (earOwnedEdges D) := by
  have hpat := triple_pattern_ident (seven_le_boundary D) D.boundary.next (boundaryPrev D)
    (fun _ => rfl) (boundaryNext_prev D)
  intro k₁ hk₁ k₂ hk₂ hne
  have hr₁ : isRawOOOEars D k₁ := (Finset.mem_filter.mp hk₁).2
  have hr₂ : isRawOOOEars D k₂ := (Finset.mem_filter.mp hk₂).2
  change Disjoint (earOwnedEdges D k₁) (earOwnedEdges D k₂)
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 := earOwnedEdges_face_image D hr₁ hj₁
  have h2 := earOwnedEdges_face_image D hr₂ hj₂
  have hinj := Finset.image_injective D.owner_injective
  rcases h1 with e1 | ⟨_, e1⟩ | ⟨_, e1⟩ <;> rcases h2 with e2 | ⟨_, e2⟩ | ⟨_, e2⟩
  · exact hne (hpat.1 k₁ k₂ (hinj (e1.symm.trans e2)))
  · exact hpat.2.1 k₁ k₂ (hinj (e1.symm.trans e2))
  · exact hpat.2.2.1 k₁ k₂ (hinj (e1.symm.trans e2))
  · exact hpat.2.1 k₂ k₁ (hinj (e2.symm.trans e1))
  · exact hne (hpat.2.2.2.1 k₁ k₂ (hinj (e1.symm.trans e2)))
  · exact hpat.2.2.2.2.2 k₁ k₂ (hinj (e1.symm.trans e2))
  · exact hpat.2.2.1 k₂ k₁ (hinj (e2.symm.trans e1))
  · exact hpat.2.2.2.2.2 k₂ k₁ (hinj (e2.symm.trans e1))
  · exact hne (hpat.2.2.2.2.1 k₁ k₂ (hinj (e1.symm.trans e2)))

/-- Exact boundary-edge budget for ears and quadrilateral caps:
`2 e_1 + 3 e_2 ≤ |oooBoundaryEdges D|`. -/
theorem ear_cap_edges_le_ooo {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    2 * singleEarCount D + 3 * quadCapCount D ≤ (oooBoundaryEdges D).card := by
  have hsub : (rawOOOEars D).biUnion (earOwnedEdges D) ⊆ oooBoundaryEdges D := by
    intro j hj
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
    exact earOwnedEdges_subset_ooo D (Finset.mem_filter.mp hk).2 hjk
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion (earOwnedEdges_pairwiseDisjoint D)] at hcard
  have hsplit : rawOOOEars D = singleEarIndices D ∪ quadCapIndices D := by
    ext k
    simp only [rawOOOEars, singleEarIndices, quadCapIndices, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, isSingleEar, isQuadCap]
    constructor
    · intro hr
      by_cases hq : isForwardQuadCap D k ∨ isBackwardQuadCap D k
      · exact Or.inr hq
      · exact Or.inl ⟨hr, hq⟩
    · rintro (⟨hr, _⟩ | (⟨hr, _⟩ | ⟨hr, _⟩)) <;> exact hr
  have hdisj : Disjoint (singleEarIndices D) (quadCapIndices D) := by
    rw [Finset.disjoint_left]
    intro k hs hq
    exact (Finset.mem_filter.mp hs).2.2 (Finset.mem_filter.mp hq).2
  rw [hsplit, Finset.sum_union hdisj] at hcard
  have hs1 : (∑ k ∈ singleEarIndices D, (earOwnedEdges D k).card) = 2 * singleEarCount D := by
    calc
      _ = ∑ _k ∈ singleEarIndices D, 2 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [earOwnedEdges_card D k, ite_eq_right (Finset.mem_filter.mp hk).2.2]
      _ = 2 * singleEarCount D := by simp [singleEarCount, Nat.mul_comm]
  have hs2 : (∑ k ∈ quadCapIndices D, (earOwnedEdges D k).card) = 3 * quadCapCount D := by
    calc
      _ = ∑ _k ∈ quadCapIndices D, 3 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [earOwnedEdges_card D k, ite_eq_left (Finset.mem_filter.mp hk).2]
      _ = 3 * quadCapCount D := by simp [quadCapCount, Nat.mul_comm]
  rw [hs1, hs2] at hcard
  exact hcard

/-- Exact boundary-edge budget including attached leaves:
`2 e_1 + 3 e_2 + a ≤ B` (and hence `e_1 + 2 e_2 + a ≤ B`). -/
theorem ear_cap_leaf_le_B {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    2 * singleEarCount D + 3 * quadCapCount D + attachedLeafCount D ≤ D.B := by
  have h1 := ear_cap_edges_le_ooo D
  have h2 := fanDegree_sum_add_ooo_eq_B D
  have hleaf : attachedLeafCount D ≤ ∑ s ∈ ShellSites D, fanDegree D s := by
    have hsub : attachedLeafSites D ⊆ ShellSites D := Finset.filter_subset _ _
    calc
      attachedLeafCount D = ∑ _s ∈ attachedLeafSites D, 1 := by simp [attachedLeafCount]
      _ ≤ ∑ s ∈ attachedLeafSites D, fanDegree D s :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2.2
      _ ≤ ∑ s ∈ ShellSites D, fanDegree D s :=
            Finset.sum_le_sum_of_subset hsub
  omega

/-- Exact pure-shell pocket conservation `c_1 + 2 c_2 ≤ |pureShellSites D| ≤ K`. -/
theorem pocket_counts_le_shell {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    singlePocketCount D + 2 * doublePocketCount D ≤ (pureShellSites D).card ∧
    (pureShellSites D).card ≤ shellCount D := by
  have hsub_shell : pureShellSites D ⊆ ShellSites D := Finset.filter_subset _ _
  refine ⟨?_, Finset.card_le_card hsub_shell⟩
  have hdisj_edges :
      (↑(doublePocketEdges D) : Set (Finset (Fin D.m))).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨_, s₁, s₂, hs₁, hs₂, hsne, rfl, hn₁, hn₂⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, t₁, t₂, ht₁, ht₂, htne, rfl, hm₁, hm₂⟩ := Finset.mem_filter.mp he₂
    change Disjoint ({s₁, s₂} : Finset (Fin D.m)) {t₁, t₂}
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · have : ({s₂} : Finset (Fin D.m)) = {t₂} := hn₁.symm.trans hm₁
      have heq := Finset.singleton_injective this
      exact hne (by rw [heq])
    · have : ({s₂} : Finset (Fin D.m)) = {t₁} := hn₁.symm.trans hm₂
      have heq := Finset.singleton_injective this
      exact hne (by rw [heq, Finset.pair_comm])
    · have : ({s₁} : Finset (Fin D.m)) = {t₂} := hn₂.symm.trans hm₁
      have heq := Finset.singleton_injective this
      exact hne (by rw [heq, Finset.pair_comm])
    · have : ({s₁} : Finset (Fin D.m)) = {t₁} := hn₂.symm.trans hm₂
      have heq := Finset.singleton_injective this
      exact hne (by rw [heq])
  let dblVerts : Finset (Fin D.m) := (doublePocketEdges D).biUnion id
  have hdbl_card : dblVerts.card = 2 * doublePocketCount D := by
    rw [Finset.card_biUnion hdisj_edges]
    calc
      (∑ e ∈ doublePocketEdges D, e.card) = ∑ _e ∈ doublePocketEdges D, 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            exact ((mem_voronoiEdges_iff D.center e).mp (Finset.mem_filter.mp he).1).1
      _ = 2 * doublePocketCount D := by simp [doublePocketCount, Nat.mul_comm]
  have hdbl_sub : dblVerts ⊆ pureShellSites D := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨_, s₁, s₂, hs₁, hs₂, _, rfl, _, _⟩ := Finset.mem_filter.mp he
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl <;> assumption
  have hdisj_sd : Disjoint (singlePocketSites D) dblVerts := by
    rw [Finset.disjoint_left]
    intro x hxs hxd
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hxd
    obtain ⟨heEdge, s₁, s₂, hs₁, hs₂, hsne, rfl, _, _⟩ := Finset.mem_filter.mp he
    have hadj : VoronoiAdjacent D.center s₁ s₂ :=
      (pair_mem_voronoiEdges_iff D.center s₁ s₂).mp heEdge
    have hno := (Finset.mem_filter.mp hxs).2
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxe
    rcases hxe with rfl | rfl
    · exact hno s₂ hs₂ hadj
    · exact hno s₁ hs₁ hadj.symm
  have hunion_sub : singlePocketSites D ∪ dblVerts ⊆ pureShellSites D :=
    Finset.union_subset (Finset.filter_subset _ _) hdbl_sub
  have hc := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj_sd, hdbl_card] at hc
  exact hc

/-- Concrete extraction of `K1GraphParams` directly from `D`'s actual Voronoi graph. -/
def extractK1GraphParams {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : K1GraphParams where
  m := D.m
  B := D.B
  K := shellCount D
  d := deepCount D
  e1 := singleEarCount D
  e2 := quadCapCount D
  a := attachedLeafCount D
  c1 := singlePocketCount D
  c2 := doublePocketCount D
  gMax := maxFanDegree D

/-- **K1 Extraction Soundness Theorem**: for EVERY strict competitor
`D: RadialStrictVoronoiCover 30 radius` with `ResidualTarget D`, its extracted
Voronoi parameter record `extractK1GraphParams D` satisfies `ValidK1Params`. -/
theorem extractK1GraphParams_valid (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    ValidK1Params (extractK1GraphParams D) := by
  have hc := residual_graph_conservation D hT
  have hea := ear_cap_leaf_le_B D
  have hp := pocket_counts_le_shell D
  refine ⟨hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2, hc.1, hc.2.1, hc.2.2.1,
    boundary_add_eleven_le D hT.1, ?_, ?_⟩
  · dsimp [extractK1GraphParams]; omega
  · dsimp [extractK1GraphParams]; omega

theorem extractK1GraphParams_totalFaces (D : RadialStrictVoronoiCover 30 radius) :
    (extractK1GraphParams D).totalFaces = D.faces.card := by
  have hf := face_count_euler D
  unfold K1GraphParams.totalFaces extractK1GraphParams
  dsimp only
  omega

/-! ### Section 3: Direct Area-Deficit, `deep_star_deg_cap`, and `m = 29` Bounds on `D` -/

/-- Exact total area of all actual clipped Voronoi faces of `D`. -/
def totalFaceArea {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℝ :=
  ∑ f : D.Face, VoronoiStarArea.area f

/-- Exact global equilateral-face area deficit of `D`. -/
def totalAreaDeficit {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : ℝ :=
  ∑ f : D.Face, (A0 * D.rho ^ 2 - VoronoiStarArea.area f)

/-- Exact unscaled star-polygon area telescoping directly on `D`. -/
theorem totalFaceArea_eq_boundary_cross {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) :
    totalFaceArea D =
      (∑ k : Fin D.B, cross (D.center (D.boundary.owner k))
        (D.center (D.boundary.owner (D.boundary.next k)))) / 2 := by
  let wt : Fin D.m × Fin D.m → ℝ := fun e => cross (D.center e.1) (D.center e.2)
  have hsum := sum_faces_eq_boundary
    (Finset.univ : Finset D.Face) (fun f => directedEdges (positiveTriangle f)) wt
    (fun f _ g _ e hf hg => directed_edge_unique D.normalizedCover f g e hf hg)
    (fun e _ => by dsimp [wt, cross]; ring)
  rw [(diagram_faces D).1] at hsum
  have hcycle : (∑ e ∈ outerEdges D.boundary, wt e) =
      ∑ k : Fin D.B, wt (D.boundary.owner k, D.boundary.owner (D.boundary.next k)) := by
    rw [outerEdges, Finset.sum_image]
    intro i _ j _ he
    exact D.boundary.owner_injective (congrArg Prod.fst he)
  rw [hcycle] at hsum
  unfold totalFaceArea VoronoiStarArea.area
  rw [← Finset.sum_div, hsum]

theorem scaledFaceArea_eq_sq_mul_area {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) :
    scaledFaceArea D f = scaleFactor D.rho ^ 2 * VoronoiStarArea.area f := by
  unfold scaledFaceArea VoronoiStarArea.area DiskCovering.N30.Lower.Geometry.FixedScaleBridge.scaledCenter
  have hsum : (∑ e ∈ directedEdges (positiveTriangle f),
      cross (scaleFactor D.rho • D.center e.1) (scaleFactor D.rho • D.center e.2)) =
      scaleFactor D.rho ^ 2 *
        ∑ e ∈ directedEdges (positiveTriangle f), cross (D.center e.1) (D.center e.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => cross_smul _ _ _
  rw [hsum]
  ring

theorem totalFaceArea_eq_scaled_sectors {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (hU : D.rho < upperRadius) :
    totalFaceArea D = (∑ k : Fin D.B, scaledSectorArea D k) / scaleFactor D.rho ^ 2 := by
  have hlam := (scaleFactor_pos_lt_one D.radius_nonneg hU).1
  have hsq : scaleFactor D.rho ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have htel := lemma_B5_area_telescoping D
  rw [← htel]
  have hmul : (∑ f : D.Face, scaledFaceArea D f) = scaleFactor D.rho ^ 2 * totalFaceArea D := by
    unfold totalFaceArea
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => scaledFaceArea_eq_sq_mul_area D f
  rw [hmul, mul_div_cancel_left₀ _ hsq]

theorem totalAreaDeficit_eq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    totalAreaDeficit D = (D.faces.card : ℝ) * (A0 * D.rho ^ 2) - totalFaceArea D := by
  have hF : Fintype.card D.Face = D.faces.card := Fintype.card_coe _
  unfold totalAreaDeficit totalFaceArea
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hF, nsmul_eq_mul]

/-- Every deep or shell star's area deficit is bounded above by `totalAreaDeficit D`. -/
theorem deep_star_deficit_lower (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) {k : ℕ} (hk6 : 6 ≤ k)
    (hdeg : k ≤ siteDegree D z) :
    starDeficit k * D.rho ^ 2 ≤ totalAreaDeficit D :=
  (interior_star_deficit_lower D hz hk6 hdeg).trans (interior_star_deficit_le_global D z)

/-- Direct degree-8 star loss on any interior site of `D` from `VoronoiStarArea.eight_le_loss`. -/
theorem interior_deg_eight_loss (D : RadialStrictVoronoiCover 30 radius)
    {z : Fin D.m} (hz : z ∈ D.interiorSites) (hdeg : 8 ≤ siteDegree D z) :
    (7354 / 10000 : ℝ) * D.rho ^ 2 ≤ totalAreaDeficit D :=
  (VoronoiStarArea.eight_le_loss D.normalizedCover ((mem_interiorSites_iff D z).mp hz) hdeg).trans
    (interior_star_deficit_le_global D z)

/-- **Unconditional Global Area-Deficit Bound Directly on `D`** (zero abstract
hypotheses!): combines `FewCenters.priced_boundary_flux` with exact star-polygon
telescoping `totalFaceArea_eq_boundary_cross` and `D.rho < upperRadius`. -/
theorem unconditional_totalAreaDeficit_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    totalAreaDeficit D ≤
      (((D.faces.card : ℝ) * A0 -
        ((Classification.AngleSupport.slope : ℝ) * Real.pi -
          (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2) * D.rho ^ 2) := by
  have hflux := priced_boundary_flux Classification.AngleSupport.checked
    (by norm_num [Classification.AngleSupport.slope])
    (by norm_num [Classification.AngleSupport.charge, upperRadiusQ]) D hT.1
  have harea_lo : (Classification.AngleSupport.slope : ℝ) * Real.pi -
      (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2) ≤ totalFaceArea D := by
    rw [totalFaceArea_eq_boundary_cross D]
    linarith
  have hB_le : (D.B : ℝ) ≤ 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> norm_num [h]
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> norm_num [h]
  have hpi := Real.pi_gt_d4
  have hnum_pos : 0 ≤ (Classification.AngleSupport.slope : ℝ) * Real.pi -
      (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2) := by
    norm_num [Classification.AngleSupport.slope, Classification.AngleSupport.charge, upperRadiusQ]
    nlinarith
  have hrho_sq : D.rho ^ 2 ≤ upperRadius ^ 2 :=
    pow_le_pow_left₀ D.radius_nonneg hT.1.le 2
  have hu2 : 0 < upperRadius ^ 2 := sq_pos_of_pos upperRadius_pos
  have hscaled : (((Classification.AngleSupport.slope : ℝ) * Real.pi -
      (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2) * D.rho ^ 2 ≤
      totalFaceArea D := by
    have h1 : (((Classification.AngleSupport.slope : ℝ) * Real.pi -
        (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2) * D.rho ^ 2 ≤
        (((Classification.AngleSupport.slope : ℝ) * Real.pi -
          (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2) * upperRadius ^ 2 :=
      mul_le_mul_of_nonneg_left hrho_sq (div_nonneg hnum_pos hu2.le)
    rw [div_mul_cancel₀ _ hu2.ne'] at h1
    exact h1.trans harea_lo
  rw [totalAreaDeficit_eq D]
  linarith

/-- Concrete numeric unconditional deficit cap for ALL residual `m = 30` covers. -/
theorem unconditional_deficit_le_52_10 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    totalAreaDeficit D ≤ (52 / 10 : ℝ) * D.rho ^ 2 := by
  have hbase := unconditional_totalAreaDeficit_le D hT
  have he := face_count_euler D
  have hF_B : (D.faces.card : ℝ) + (D.B : ℝ) ≤ 58 := by
    have hm : D.m ≤ 30 := D.within_budget
    exact_mod_cast (show D.faces.card + D.B ≤ 58 by omega)
  have hB_lo : (15 : ℝ) ≤ (D.B : ℝ) := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> norm_num [h]
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> norm_num [h]
  have hB_hi : (D.B : ℝ) ≤ 19 := by
    rcases hT.2.2.1 with hm29 | hm30
    · have hB := hT.2.2.2.1 hm29
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h <;> norm_num [h]
    · have hB := hT.2.2.2.2 hm30
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with h | h | h | h | h <;> norm_num [h]
  have hA := A0_bounds.2
  have hpi := Real.pi_gt_d4
  have hcoeff : (D.faces.card : ℝ) * A0 -
      ((Classification.AngleSupport.slope : ℝ) * Real.pi -
        (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2 ≤ 52 / 10 := by
    have hFA : (D.faces.card : ℝ) * A0 ≤ (58 - (D.B : ℝ)) * (1299039 / 10 ^ 6) := by
      have h1 : (D.faces.card : ℝ) ≤ 58 - (D.B : ℝ) := by linarith
      nlinarith [A0_pos]
    norm_num [Classification.AngleSupport.slope, Classification.AngleSupport.charge, upperRadius, upperRadiusQ] at hFA ⊢
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

/-- Concrete numeric unconditional deficit cap for ALL residual `m = 29` covers
(`-2 A_0` drop directly from `F = 56 - B`). -/
theorem unconditional_deficit_m29_le_26_10 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    totalAreaDeficit D ≤ (26 / 10 : ℝ) * D.rho ^ 2 := by
  have hbase := unconditional_totalAreaDeficit_le D hT
  have he := face_count_euler D
  have hF_B : (D.faces.card : ℝ) + (D.B : ℝ) = 56 := by
    exact_mod_cast (show D.faces.card + D.B = 56 by omega)
  have hB_hi : (D.B : ℝ) ≤ 18 := by
    have hB := hT.2.2.2.1 hm29
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with h | h | h <;> norm_num [h]
  have hA := A0_bounds.2
  have hpi := Real.pi_gt_d4
  have hcoeff : (D.faces.card : ℝ) * A0 -
      ((Classification.AngleSupport.slope : ℝ) * Real.pi -
        (D.B : ℝ) * ((Classification.AngleSupport.charge : ℝ) / 2)) / upperRadius ^ 2 ≤ 26 / 10 := by
    have hFA : (D.faces.card : ℝ) * A0 ≤ (56 - (D.B : ℝ)) * (1299039 / 10 ^ 6) := by
      have h1 : (D.faces.card : ℝ) = 56 - (D.B : ℝ) := by linarith
      rw [h1]; nlinarith [A0_pos]
    norm_num [Classification.AngleSupport.slope, Classification.AngleSupport.charge, upperRadius, upperRadiusQ] at hFA ⊢
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D.rho))

private theorem starDeficitLo_9_gt : 137 * S / 100 + 1 < starDeficitLo 9 := by decide +kernel
private theorem starDeficitLo_11_gt : 26 * S / 10 + 1 < starDeficitLo 11 := by decide +kernel
private theorem starDeficitLo_13_gt : 52 * S / 10 + 1 < starDeficitLo 13 := by decide +kernel

private theorem rat_lt_starDeficit_of_lo {num den k : Nat} (hd : 0 < den) (hk : 0 < k)
    (hchk : (num : Int) * S / (den : Int) + 1 < starDeficitLo k) :
    (num : ℝ) / (den : ℝ) < starDeficit k := by
  have hsnd := starDeficitLo_sound hk
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  have hdeq : (num : Int) * S = (den : Int) * ((num : Int) * S / (den : Int)) +
      ((num : Int) * S) % (den : Int) := (Int.mul_ediv_add_emod ((num : Int) * S) (den : Int)).symm
  have hmod : ((num : Int) * S) % (den : Int) < (den : Int) :=
    Int.emod_lt_of_pos _ (by exact_mod_cast hd)
  have hdeqR : (num : ℝ) * (S : ℝ) =
      (den : ℝ) * (((num : Int) * S / (den : Int) : Int) : ℝ) +
      ((((num : Int) * S) % (den : Int) : Int) : ℝ) := by exact_mod_cast hdeq
  have hmodR : ((((num : Int) * S) % (den : Int) : Int) : ℝ) < (den : ℝ) := by exact_mod_cast hmod
  have hstR : (((num : Int) * S / (den : Int) : Int) : ℝ) + 1 < (starDeficitLo k : ℝ) := by
    exact_mod_cast hchk
  have hlt : (num : ℝ) / (den : ℝ) < (starDeficitLo k : ℝ) / (S : ℝ) := by
    rw [div_lt_div_iff₀ hdR S_pos_real]
    nlinarith
  exact hlt.trans_le hsnd

/-- **Unconditional Interior Degree Cap on Every Residual Cover `D`**:
every interior site (deep or shell) of any `D: RadialStrictVoronoiCover 30 radius`
has Voronoi degree `≤ 12` unconditionally. -/
theorem unconditional_interior_deg_le_twelve (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {z : Fin D.m} (hz : z ∈ D.interiorSites) :
    siteDegree D z ≤ 12 := by
  have h13 : (52 / 10 : ℝ) < starDeficit 13 :=
    rat_lt_starDeficit_of_lo (num := 52) (den := 10) (k := 13)
      (by decide) (by decide) starDeficitLo_13_gt
  have hlt := interior_deg_lt_of_deficit_cap D (rho_pos D)
    (unconditional_deficit_le_52_10 D hT) (by decide) h13 hz
  unfold siteDegree
  omega

/-- **Unconditional `m = 29` Interior Degree Cap & No-Adjacent-Deg-4-Deep Directly on `D`**:
for EVERY `m = 29` strict competitor `D`, every interior site has degree `≤ 10`
and no two adjacent deep sites both have degree `4` (zero extra assumptions!). -/
theorem unconditional_m29_deg_le_ten_and_no_adj44 (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hm29 : D.m = 29) :
    (∀ z ∈ D.interiorSites, siteDegree D z ≤ 10) ∧
    (∀ d₁ ∈ DeepSites D, ∀ d₂ ∈ DeepSites D,
      VoronoiAdjacent D.center d₁ d₂ → siteDegree D d₁ = 4 → siteDegree D d₂ = 4 → False) := by
  have hcap := unconditional_deficit_m29_le_26_10 D hT hm29
  have h11 : (26 / 10 : ℝ) < starDeficit 11 :=
    rat_lt_starDeficit_of_lo (num := 26) (den := 10) (k := 11)
      (by decide) (by decide) starDeficitLo_11_gt
  refine ⟨?_, ?_⟩
  · intro z hz
    have hlt := interior_deg_lt_of_deficit_cap D (rho_pos D) hcap (by decide) h11 hz
    unfold siteDegree
    omega
  · intro d₁ hd₁ d₂ hd₂ hadj hdeg₁ hdeg₂
    exact lemma_2B_no_adjacent_deg4_deep D (rho_pos D) hcap (by norm_num)
      hd₁ hd₂ hadj hdeg₁ hdeg₂

/-- **Sharp `deep_star_deg_cap` Soundness Bridge on `D`**:
every row `(B, e, duN, duD, exDeg) ∈ Frontend.IntervalChecks.deepStarRowsU30`
certifies on `D` (whenever `totalAreaDeficit D ≤ (duN / duD) D.rho²`):
1. No two adjacent deep sites both have `deg = 4`, and
2. No two face-disjoint interior sites both have `deg ≥ exDeg`. -/
theorem deepStarBudgetRow_sound (D : RadialStrictVoronoiCover 30 radius)
    {B e : ℕ} {duN duD : Int} {exDeg : ℕ}
    (hRow : (B, e, duN, duD, exDeg) ∈ deepStarRowsU30)
    (hcap : totalAreaDeficit D ≤ ((duN : ℝ) / (duD : ℝ)) * D.rho ^ 2) :
    (∀ d₁ ∈ DeepSites D, ∀ d₂ ∈ DeepSites D,
      VoronoiAdjacent D.center d₁ d₂ → siteDegree D d₁ = 4 → siteDegree D d₂ = 4 → False) ∧
    (∀ z₁ ∈ D.interiorSites, ∀ z₂ ∈ D.interiorSites,
      (∀ f : D.Face, ¬ (z₁ ∈ f.val ∧ z₂ ∈ f.val)) →
      exDeg ≤ siteDegree D z₁ → exDeg ≤ siteDegree D z₂ → False) := by
  have hduD_pos : (0 : Int) < duD := by
    simp only [deepStarRowsU30, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
    rcases hRow with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ |
      ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ |
      ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> decide
  have hex6 : 6 ≤ exDeg := by
    simp only [deepStarRowsU30, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hRow
    rcases hRow with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> decide
  have hchk := checkDeepStarBudgetU30_ok
  unfold checkDeepStarBudgetU30 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hrowOk := List.all_eq_true.mp hchk.2 (B, e, duN, duD, exDeg) hRow
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrowOk
  have hduC := FixedIv.ofFrac_contains hduD_pos.ne' (num := duN)
  have hdu_lt_2s : (duN : ℝ) / (duD : ℝ) < starDeficit exDeg + starDeficit exDeg := by
    have h1 := hduC.2
    have h2 : ((FixedIv.ofFrac duN duD).hi : ℝ) / (S : ℝ) <
        ((2 * starDeficitLo exDeg : Int) : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hrowOk.1) S_pos_real
    have h3 := starDeficitLo_sound (k := exDeg) (by omega)
    push_cast at h2
    rw [mul_div_assoc] at h2
    linarith
  have hdu_lt_adj : (duN : ℝ) / (duD : ℝ) < 10 * A0 - 4 * C1 := by
    have h10 : (FixedIv.scaleInt 10 a0Iv).Contains (10 * A0) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 10 a0Iv_contains
    have h4 : (FixedIv.scaleInt 4 c1Iv).Contains (4 * C1) := by
      simpa only [Int.cast_ofNat] using FixedIv.scaleInt_contains 4 c1Iv_contains
    have hsub := FixedIv.sub_contains h10 h4
    have hlt : ((FixedIv.ofFrac duN duD).hi : ℝ) / (S : ℝ) <
        ((FixedIv.sub (FixedIv.scaleInt 10 a0Iv) (FixedIv.scaleInt 4 c1Iv)).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hrowOk.2) S_pos_real
    exact lt_of_le_of_lt hduC.2 (hlt.trans_le hsub.1)
  refine ⟨?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂ hadj hd1 hd2
    have h1 := DiskCovering.N30.Lower.Geometry.StarAreaReduction.lemma_2B_adjacent_deg4_deep_deficit D (rho_pos D)
      hd₁ hd₂ hadj hd1 hd2
    have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
    change totalAreaDeficit D ≤ _ at hcap
    change _ ≤ totalAreaDeficit D at h1
    nlinarith
  · intro z₁ hz₁ z₂ hz₂ hdisj hd1 hd2
    exact disjoint_stars_excluded_of_deficit_cap D (rho_pos D) hcap
      hz₁ hz₂ hdisj hex6 hex6 hd1 hd2 hdu_lt_2s

/-- **Direct `m = 29` `-2 A_0` Star-Deficit Theorems on `D`**:
1. Under the `B = 17, e_1 = 1` shift (`D30 = 277/100`), every interior site of
   `D` satisfies `deg ≤ 6` and no adjacent `deg = 4` deep pair exists.
2. Under the `B = 16, e = 0` shift (`D30 ≤ 3965/1000`), `D29` beats all five
   quadrilateral deficit thresholds AND every interior site of `D` satisfies `deg ≤ 8`. -/
theorem twentyNine_star_deficit_direct (D : RadialStrictVoronoiCover 30 radius)
    (hm29 : D.m = 29) (hB : D.B ≤ 18) :
    (∀ {L_out : ℝ},
      L_out * D.rho ^ 2 ≤ totalFaceArea D →
      ((2 * 30 - D.B - 2 : ℕ) : ℝ) * A0 - L_out ≤ 277 / 100 →
      (∀ z ∈ D.interiorSites, siteDegree D z ≤ 6) ∧
      (∀ d₁ ∈ DeepSites D, ∀ d₂ ∈ DeepSites D,
        VoronoiAdjacent D.center d₁ d₂ → siteDegree D d₁ = 4 → siteDegree D d₂ = 4 → False)) ∧
    (∀ {L_out D30 : ℝ},
      L_out * D.rho ^ 2 ≤ totalFaceArea D →
      ((2 * 30 - D.B - 2 : ℕ) : ℝ) * A0 - L_out ≤ D30 →
      D30 ≤ 3965 / 1000 →
      (∀ z ∈ D.interiorSites, siteDegree D z ≤ 8) ∧
      D30 - 2 * A0 < delta45 ∧ D30 - 2 * A0 < delta44 ∧
      D30 - 2 * A0 < delta44Plus ∧ D30 - 2 * A0 < delta444 ∧ D30 - 2 * A0 < delta444Plus) := by
  constructor
  · intro L_out hArea h30
    have hshift := twentyNine_deficit_shift D hm29 hB hArea h30
    have hcor := twentyNine_b17_e1_deg_cap_and_no_deg4 D hshift
    refine ⟨hcor.1, ?_⟩
    intro d₁ hd₁ d₂ hd₂ hadj hd1 hd2
    have hdef := DiskCovering.N30.Lower.Geometry.StarAreaReduction.lemma_2B_adjacent_deg4_deep_deficit D (rho_pos D)
      hd₁ hd₂ hadj hd1 hd2
    have hρ2 : 0 < D.rho ^ 2 := sq_pos_of_pos (rho_pos D)
    nlinarith [hcor.2.2]
  · intro L_out D30 hArea h30 hle
    have hshift := twentyNine_deficit_shift D hm29 hB hArea h30
    have hq := twentyNine_b16_e0_beats_quad_thresholds hle
    have hD29 : D30 - 2 * A0 < 137 / 100 := by linarith [A0_bounds.1]
    have h9 : (137 / 100 : ℝ) < starDeficit 9 :=
      rat_lt_starDeficit_of_lo (num := 137) (den := 100) (k := 9)
        (by decide) (by decide) starDeficitLo_9_gt
    refine ⟨?_, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
    intro z hz
    have hlt := interior_deg_lt_of_deficit_cap D (rho_pos D) hshift (by decide) (hD29.trans h9) hz
    unfold siteDegree
    omega

/-! ### Section 4: Direct `OB1`–`OB3` Core Winding Bounds on `D` -/

/-- Exact bridge identifying `VoronoiFace.positiveEdges` (`DirectedBoundary`)
with `directedEdges (positiveTriangle f)` (`VoronoiFaceOrientation`). -/
theorem positiveEdges_eq_directedEdges {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (f : D.Face) :
    f.positiveEdges = directedEdges (positiveTriangle f) := by
  unfold VoronoiFace.positiveEdges VoronoiFace.positiveSecond VoronoiFace.positiveThird
    VoronoiFace.originalOrientation positiveTriangle directedEdges
  have hor : cross (vsub (D.center (f.labels 1)) (D.center (f.labels 0)))
      (vsub (D.center (f.labels 2)) (D.center (f.labels 0))) =
      DiskCovering.Geometry.Rod.orient (D.center (f.labels 0))
        (D.center (f.labels 1)) (D.center (f.labels 2)) := rfl
  rw [hor]
  split_ifs <;> rfl

/-- Exact bridge identifying `actualDirectedBoundary S` with
`boundaryEdges S (fun f => directedEdges (positiveTriangle f))`. -/
theorem actualDirectedBoundary_eq_boundaryEdges {n : ℕ} {R : ℝ}
    (D : RadialStrictVoronoiCover n R) (S : Finset D.Face) :
    actualDirectedBoundary S =
      boundaryEdges S (fun f => directedEdges (positiveTriangle f)) := by
  have hall : actualDirectedEdges S = allEdges S (fun f => directedEdges (positiveTriangle f)) := by
    unfold actualDirectedEdges allEdges
    exact Finset.biUnion_congr rfl fun f _ => positiveEdges_eq_directedEdges D f
  unfold actualDirectedBoundary boundaryEdges
  rw [hall]

/-- Elementary planar chord-angle bound: if two points `p, q` both lie at radius
`≥ Rmin > 0` and at distance `≤ 2 ρ` (`0 ≤ ρ ≤ Rmin`), then
`angle p q ≤ 2 * arcsin(ρ / Rmin)`. -/
theorem angle_le_two_arcsin_of_chord_bound {p q : Point} {Rmin ρ : ℝ}
    (hR : 0 < Rmin) (hρ0 : 0 ≤ ρ)
    (hp : Rmin ≤ length p) (hq : Rmin ≤ length q)
    (hdist : sqDist p q ≤ 4 * ρ ^ 2) :
    angle p q ≤ 2 * Real.arcsin (ρ / Rmin) := by
  have hθ := angle_mem_Icc p q
  have hcos_half : 1 - Real.cos (angle p q) = 2 * Real.sin (angle p q / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (angle p q / 2)
    have h2 := Real.sin_sq_add_cos_sq (angle p q / 2)
    rw [show 2 * (angle p q / 2) = angle p q by ring] at h1
    linarith
  have hsq : sqDist p q = (length p - length q) ^ 2 +
      4 * length p * length q * Real.sin (angle p q / 2) ^ 2 := by
    have h1 : sqDist p q = length p ^ 2 + length q ^ 2 -
        2 * (length p * length q * Real.cos (angle p q)) := by
      rw [sqDist_eq, ← length_sq p, ← length_sq q, ← gram p q]
    rw [h1]
    linear_combination 2 * length p * length q * hcos_half
  have hR2 : Rmin ^ 2 ≤ length p * length q := by nlinarith
  have hsin2 : 4 * Rmin ^ 2 * Real.sin (angle p q / 2) ^ 2 ≤ 4 * ρ ^ 2 := by
    have hnn := sq_nonneg (Real.sin (angle p q / 2))
    nlinarith [sq_nonneg (length p - length q)]
  have hsin_nn : 0 ≤ Real.sin (angle p q / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_le : Real.sin (angle p q / 2) ≤ ρ / Rmin := by
    rw [le_div_iff₀ hR]
    nlinarith [mul_nonneg hsin_nn hR.le]
  have has := Real.arcsin_le_arcsin hsin_le
  rw [Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])] at has
  linarith

/-- **OB1 (Direct `SS`/Outer Chord Barrier on `D`)**:
every actual Voronoi edge `{u, v}` between shell or boundary sites avoids the
central disk of radius `1 - 4 D.rho` at every convex combination on the segment
`[D.center u, D.center v]`. -/
theorem ob1_voronoi_edge_avoids_central_disk (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {u v : Fin D.m}
    (hu : u ∈ BoundarySites D ∪ ShellSites D)
    (hv : v ∈ BoundarySites D ∪ ShellSites D)
    (hadj : VoronoiAdjacent D.center u v) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - 4 * D.rho) ^ 2 <
      sqNorm ((1 - t) * (D.center u).1 + t * (D.center v).1,
        (1 - t) * (D.center u).2 + t * (D.center v).2) := by
  have hρ : 0 < D.rho := rho_pos D
  have hQ4 : (4 : ℝ) < 1 / D.rho := by
    rw [lt_div_iff₀ hρ]
    linarith [hT.1.trans upperRadius_lt_quarter]
  have hfar (x : Fin D.m) (hx : x ∈ BoundarySites D ∪ ShellSites D) :
      1 - 3 * D.rho ≤ length (D.center x) := by
    rcases Finset.mem_union.mp hx with hb | hs
    · linarith [boundary_center_far D.covering hb]
    · exact shell_far D.covering hs
  have hlen_u := hfar u hu
  have hlen_v := hfar v hv
  have hed : length (vsub (D.center u) (D.center v)) ≤ 2 * D.rho :=
    edge_length D.covering hadj
  let u' : Point := (1 / D.rho) • D.center u
  let v' : Point := (1 / D.rho) • D.center v
  have hinv_pos : 0 < 1 / D.rho := div_pos one_pos hρ
  have hsq_u : (1 / D.rho - 3) ^ 2 ≤ sqNorm u' := by
    rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.sqNorm_smul, ← length_sq (D.center u)]
    have h1 : 1 / D.rho - 3 = (1 / D.rho) * (1 - 3 * D.rho) := by field_simp [hρ.ne']
    rw [h1, mul_pow]
    have h13 : 0 ≤ 1 - 3 * D.rho := by linarith [hT.1.trans upperRadius_lt_quarter]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h13 hlen_u 2) (sq_nonneg _)
  have hsq_v : (1 / D.rho - 3) ^ 2 ≤ sqNorm v' := by
    rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.sqNorm_smul, ← length_sq (D.center v)]
    have h1 : 1 / D.rho - 3 = (1 / D.rho) * (1 - 3 * D.rho) := by field_simp [hρ.ne']
    rw [h1, mul_pow]
    have h13 : 0 ≤ 1 - 3 * D.rho := by linarith [hT.1.trans upperRadius_lt_quarter]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h13 hlen_v 2) (sq_nonneg _)
  have hdist' : sqDist u' v' ≤ 4 := by
    rw [DiskCovering.N30.Lower.Geometry.FixedScaleBridge.sqDist_smul]
    have hsd : sqDist (D.center u) (D.center v) ≤ (2 * D.rho) ^ 2 := by
      have : sqDist (D.center u) (D.center v) = length (vsub (D.center u) (D.center v)) ^ 2 := by
        rw [length_sq]; dsimp [sqDist, sqNorm, vsub]
      rw [this]
      exact pow_le_pow_left₀ (length_nonneg _) hed 2
    have hmul := mul_le_mul_of_nonneg_left hsd (sq_nonneg (1 / D.rho))
    have heq : (1 / D.rho) ^ 2 * (2 * D.rho) ^ 2 = 4 := by field_simp [hρ.ne']; ring
    linarith
  have hob1 := ob1_segment_avoids_origin_disk hQ4 hsq_u hsq_v hdist' ht0 ht1
  have hpt : ((1 - t) * u'.1 + t * v'.1, (1 - t) * u'.2 + t * v'.2) =
      (1 / D.rho) • ((1 - t) * (D.center u).1 + t * (D.center v).1,
        (1 - t) * (D.center u).2 + t * (D.center v).2) := by
    ext <;> dsimp [u', v', Prod.smul_mk] <;> ring
  rw [hpt, DiskCovering.N30.Lower.Geometry.FixedScaleBridge.sqNorm_smul] at hob1
  have h4eq : (1 / D.rho - 4) ^ 2 = (1 / D.rho) ^ 2 * (1 - 4 * D.rho) ^ 2 := by
    field_simp [hρ.ne']
  rw [h4eq] at hob1
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hinv_pos)).mp hob1

/-- Every actual `SS` Voronoi edge has signed polar angle at most `2 * arcsin(1 / (Q0 - 3))`. -/
theorem ss_edge_signedAngle_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {u v : Fin D.m}
    (hu : u ∈ ShellSites D) (hv : v ∈ ShellSites D)
    (hadj : VoronoiAdjacent D.center u v) :
    Geometry.Basic.SignedAngle.value (D.center u) (D.center v) ≤ 2 * Real.arcsin (1 / (Q0 - 3)) := by
  have hρ : 0 < D.rho := rho_pos D
  have hq : D.rho < 1 / 4 := hT.1.trans upperRadius_lt_quarter
  have hR : 0 < 1 - 3 * D.rho := by linarith
  have hed : sqDist (D.center u) (D.center v) ≤ 4 * D.rho ^ 2 := by
    have h1 := edge_length D.covering hadj
    have hsq : sqDist (D.center u) (D.center v) = length (vsub (D.center u) (D.center v)) ^ 2 := by
      rw [length_sq]; dsimp [sqDist, sqNorm, vsub]
    rw [hsq]
    nlinarith [length_nonneg (vsub (D.center u) (D.center v))]
  have hang := angle_le_two_arcsin_of_chord_bound hR hρ.le
    (shell_far D.covering hu) (shell_far D.covering hv) hed
  have hratio : D.rho / (1 - 3 * D.rho) ≤ 1 / (Q0 - 3) := by
    have hQ3 : 0 < Q0 - 3 := by linarith [Q0_gt_four]
    rw [div_le_div_iff₀ hR hQ3]
    have h1 : D.rho * Q0 < 1 := by
      unfold Q0
      rw [mul_one_div, div_lt_one upperRadius_pos]
      exact hT.1
    linarith
  have hmon := Real.arcsin_le_arcsin hratio
  have hval : Geometry.Basic.SignedAngle.value (D.center u) (D.center v) ≤
      angle (D.center u) (D.center v) := by
    rw [← Geometry.Basic.SignedAngle.abs_value]
    exact le_abs_self _
  linarith

/-- Every actual `OO` boundary chord (or boundary edge) has signed polar angle at most
`2 * arcsin(1 / M0)`. -/
theorem oo_chord_signedAngle_le (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) {u v : Fin D.m}
    (hu : u ∈ BoundarySites D) (hv : v ∈ BoundarySites D)
    (hadj : VoronoiAdjacent D.center u v) :
    Geometry.Basic.SignedAngle.value (D.center u) (D.center v) ≤ 2 * Real.arcsin (1 / M0) := by
  have hρ : 0 < D.rho := rho_pos D
  have hR : 0 < 1 - D.rho := by linarith [hT.1.trans upperRadius_lt_quarter]
  have hed : sqDist (D.center u) (D.center v) ≤ 4 * D.rho ^ 2 := by
    have h1 := edge_length D.covering hadj
    have hsq : sqDist (D.center u) (D.center v) = length (vsub (D.center u) (D.center v)) ^ 2 := by
      rw [length_sq]; dsimp [sqDist, sqNorm, vsub]
    rw [hsq]
    nlinarith [length_nonneg (vsub (D.center u) (D.center v))]
  have hang := angle_le_two_arcsin_of_chord_bound hR hρ.le
    (boundary_center_far D.covering hu) (boundary_center_far D.covering hv) hed
  have hratio : D.rho / (1 - D.rho) ≤ 1 / M0 := by
    have hM0 : 0 < M0 := by unfold M0; linarith [Q0_gt_four]
    rw [div_le_div_iff₀ hR hM0]
    unfold M0 Q0
    have h1 : D.rho * (1 / upperRadius) < 1 := by
      rw [mul_one_div, div_lt_one upperRadius_pos]; exact hT.1
    linarith
  have hmon := Real.arcsin_le_arcsin hratio
  have hval : Geometry.Basic.SignedAngle.value (D.center u) (D.center v) ≤
      angle (D.center u) (D.center v) := by
    rw [← Geometry.Basic.SignedAngle.abs_value]
    exact le_abs_self _
  linarith

/-- The finite subfamily of all actual Delaunay faces touching at least one deep site. -/
def deepFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => ¬ Disjoint f.val (DeepSites D))

/-- The complementary finite subfamily of all non-deep Delaunay faces. -/
def nonDeepFaces {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) : Finset D.Face :=
  (actualDelaunayFaces D).filter (fun f => Disjoint f.val (DeepSites D))

/-- Directed boundary of the deep-core face patch `deepFaces D`. -/
def deepCoreBoundary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) :
    Finset (Fin D.m × Fin D.m) :=
  actualDirectedBoundary (deepFaces D)

/-- Every directed edge on the boundary of the deep-core patch is an actual `SS`
shell-to-shell Voronoi edge whose opposite directed edge lies in `nonDeepFaces D`. -/
theorem deepCoreBoundary_edges_are_SS {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    {e : Fin D.m × Fin D.m} (he : e ∈ deepCoreBoundary D) :
    e.1 ∈ ShellSites D ∧ e.2 ∈ ShellSites D ∧ VoronoiAdjacent D.center e.1 e.2 ∧
    e.swap ∈ allEdges (nonDeepFaces D) (fun f => directedEdges (positiveTriangle f)) := by
  rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D] at he
  obtain ⟨heIn, heNotRev⟩ := Finset.mem_filter.mp he
  obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heIn
  rcases e with ⟨u, v⟩
  obtain ⟨_, _, hu, hv, huv, _, _, _⟩ := directed_edge_owners D.normalizedCover f hef
  have hnotdisj : ¬ Disjoint f.val (DeepSites D) := (Finset.mem_filter.mp hf).2
  rw [Finset.not_disjoint_iff] at hnotdisj
  obtain ⟨z, hzf, hzd⟩ := hnotdisj
  have hnot_deep_endpoint {x y : Fin D.m} (hxf : x ∈ f.val) (hyf : y ∈ f.val) (hxy : x ≠ y)
      (hdir : (x, y) = (u, v) ∨ (y, x) = (u, v)) : x ∉ DeepSites D := by
    intro hxd
    have hxint : x ∈ D.interiorSites := DeepSites_subset_interior D hxd
    obtain ⟨g, hgf, hgx, hgy⟩ := interior_edge_second_face_of_mem D hxint f hxf hyf hxy
    have hgu' : u ∈ g.val := by
      rcases hdir with h | h
      · have : x = u := congrArg Prod.fst h; exact this ▸ hgx
      · have : y = u := congrArg Prod.fst h; exact this ▸ hgy
    have hgv' : v ∈ g.val := by
      rcases hdir with h | h
      · have : y = v := congrArg Prod.snd h; exact this ▸ hgy
      · have : x = v := congrArg Prod.snd h; exact this ▸ hgx
    have hg_deep : g ∈ deepFaces D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
      rw [Finset.not_disjoint_iff]
      exact ⟨x, hgx, hxd⟩
    have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
      (positiveTriangle_valid D.normalizedCover g) u v).mpr
      ⟨huv, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
    rcases hor with hfor | hrev
    · exact hgf (directed_edge_unique D.normalizedCover g f (u, v) hfor hef)
    · exact heNotRev (Finset.mem_biUnion.mpr ⟨g, hg_deep, hrev⟩)
  have hu_nd : u ∉ DeepSites D := hnot_deep_endpoint hu hv huv (Or.inl rfl)
  have hv_nd : v ∉ DeepSites D := hnot_deep_endpoint hv hu huv.symm (Or.inr rfl)
  have hu_int : u ∈ D.interiorSites := by
    have hzu : z ≠ u := fun h => hu_nd (h ▸ hzd)
    exact deep_neighbor_mem_interior D hzd (adjacent_of_face D f hzu hzf hu)
  have hv_int : v ∈ D.interiorSites := by
    have hzv : z ≠ v := fun h => hv_nd (h ▸ hzd)
    exact deep_neighbor_mem_interior D hzd (adjacent_of_face D f hzv hzf hv)
  have hu_sh : u ∈ ShellSites D := by
    rw [← shell_union_deep_eq_interior D, Finset.mem_union] at hu_int
    exact hu_int.resolve_right hu_nd
  have hv_sh : v ∈ ShellSites D := by
    rw [← shell_union_deep_eq_interior D, Finset.mem_union] at hv_int
    exact hv_int.resolve_right hv_nd
  obtain ⟨g, hgf, hgu, hgv⟩ := interior_edge_second_face_of_mem D hu_int f hu hv huv
  have hor := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle g)
    (positiveTriangle_valid D.normalizedCover g) u v).mpr
    ⟨huv, by rwa [positiveTriangle_vertices], by rwa [positiveTriangle_vertices]⟩
  have hrev : (v, u) ∈ directedEdges (positiveTriangle g) := by
    rcases hor with hfor | hrev
    · exact (hgf (directed_edge_unique D.normalizedCover g f (u, v) hfor hef)).elim
    · exact hrev
  have hg_nd : g ∈ nonDeepFaces D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, ?_⟩
    by_contra hnot
    exact heNotRev (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hnot⟩, hrev⟩)
  exact ⟨hu_sh, hv_sh, adjacent_of_face D f huv hu hv,
    Finset.mem_biUnion.mpr ⟨g, hg_nd, hrev⟩⟩

/-- **OB3 Core Winding Identity Directly on `D`**:
via `DirectedBoundary`, `VoronoiPatchWinding`, and `BoundaryCenterWinding`,
the directed boundary of the deep-core face patch winds exactly `+1` full turn
(`2π` radians) around the origin. -/
theorem deepCoreBoundary_winding_two_pi (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    (∑ e ∈ deepCoreBoundary D, Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 1 ∧
    (∑ e ∈ deepCoreBoundary D, Geometry.Basic.SignedAngle.value (D.center e.1) (D.center e.2)) = 2 * Real.pi := by
  have hq : D.rho < 1 / 4 := hT.1.trans upperRadius_lt_quarter
  have hout : ∀ f ∈ nonDeepFaces D, ∀ i ∈ f.val, D.rho < length (D.center i) := by
    intro f hf i hi
    have hdisj := (Finset.mem_filter.mp hf).2
    have hind : i ∉ DeepSites D := Finset.disjoint_left.mp hdisj hi
    rcases site_trichotomy D i with hb | hs | hd
    · linarith [boundary_center_far D.covering hb]
    · linarith [shell_far D.covering hs]
    · exact (hind hd).elim
  have hpart_faces : deepFaces D ∪ nonDeepFaces D = Finset.univ := by
    ext f
    simp only [deepFaces, nonDeepFaces, actualDelaunayFaces, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Classical.em _).symm
  have hdisj_edges :
      Disjoint (allEdges (deepFaces D) (fun f => directedEdges (positiveTriangle f)))
        (allEdges (nonDeepFaces D) (fun f => directedEdges (positiveTriangle f))) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he₁
    obtain ⟨g, hg, heg⟩ := Finset.mem_biUnion.mp he₂
    have hfg := directed_edge_unique D.normalizedCover f g e hef heg
    subst hfg
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hrev_in : ∀ e ∈ boundaryEdges (deepFaces D) (fun f => directedEdges (positiveTriangle f)),
      e.swap ∈ allEdges (nonDeepFaces D) (fun f => directedEdges (positiveTriangle f)) := by
    intro e he
    rw [← actualDirectedBoundary_eq_boundaryEdges D] at he
    exact (deepCoreBoundary_edges_are_SS D he).2.2.2
  have hp := boundary_partition (deepFaces D) (nonDeepFaces D)
    (fun f => directedEdges (positiveTriangle f)) hdisj_edges hrev_in
  rw [hpart_faces, full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half] at hp
  let v : Fin D.m × Fin D.m → ℝ := fun e => Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)
  have hzero : (∑ e ∈ boundaryEdges (nonDeepFaces D)
      (fun f => directedEdges (positiveTriangle f)), v e) = 0 :=
    boundary_turn_zero D.normalizedCover (nonDeepFaces D) hout
  have houter : (∑ e ∈ outerEdges D.boundary, v e) = 1 :=
    outer_turn_one D.boundary D.normalizedCover D.rho_half
  have hrev_sum : (∑ e ∈ (boundaryEdges (deepFaces D)
      (fun f => directedEdges (positiveTriangle f))).image Prod.swap, v e) =
      -(∑ e ∈ deepCoreBoundary D, v e) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), ← Finset.sum_neg_distrib,
      deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D]
    refine Finset.sum_congr rfl fun e he => ?_
    have hanti := edge_turn_antisymm D.normalizedCover (nonDeepFaces D) hout e.swap (hrev_in e he)
    change v e.swap + v e = 0 at hanti
    linarith
  rw [hp.1, Finset.sum_union hp.2, houter, hrev_sum] at hzero
  have hturn : (∑ e ∈ deepCoreBoundary D, Geometry.Basic.SignedAngle.turn (D.center e.1) (D.center e.2)) = 1 := by
    linarith
  refine ⟨hturn, ?_⟩
  change (∑ e ∈ deepCoreBoundary D, Geometry.Basic.SignedAngle.value (D.center e.1) (D.center e.2) / (2 * Real.pi)) = 1 at hturn
  rw [← Finset.sum_div] at hturn
  simpa only [one_mul] using (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hturn

/-- **OB3 Unconditional Core Perimeter Bound Directly on `D`**:
combining `deepCoreBoundary_winding_two_pi`, `ss_edge_signedAngle_le`, and
`Frontend.IntervalChecks.ob3_winding_u30_lt_pi` proves `5 ≤ |deepCoreBoundary D|`
unconditionally on every residual competitor `D`. -/
theorem ob3_deepCoreBoundary_card_ge_five (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    5 ≤ (deepCoreBoundary D).card := by
  have h2pi := (deepCoreBoundary_winding_two_pi D hT).2
  have hle : (∑ e ∈ deepCoreBoundary D, Geometry.Basic.SignedAngle.value (D.center e.1) (D.center e.2)) ≤
      ((deepCoreBoundary D).card : ℝ) * (2 * Real.arcsin (1 / (Q0 - 3))) := by
    calc
      _ ≤ ∑ _e ∈ deepCoreBoundary D, (2 * Real.arcsin (1 / (Q0 - 3))) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hss := deepCoreBoundary_edges_are_SS D he
            exact ss_edge_signedAngle_le D hT hss.1 hss.2.1 hss.2.2.1
      _ = _ := by simp
  have hpi_le : Real.pi ≤ ((deepCoreBoundary D).card : ℝ) * Real.arcsin (1 / (Q0 - 3)) := by
    linarith
  have h4 : ob3CoreWindingRHS Q0 4 4 0 < Real.pi :=
    ob3_winding_u30_lt_pi (by simp [ob3ExcludedTuples])
  have h4' : (4 : ℝ) * Real.arcsin (1 / (Q0 - 3)) < Real.pi := by
    simpa [ob3CoreWindingRHS] using h4
  have has_nn : 0 ≤ Real.arcsin (1 / (Q0 - 3)) := by
    have hpos : (0 : ℝ) ≤ 1 / (Q0 - 3) := div_nonneg zero_le_one (by linarith [Q0_gt_four])
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hpos
  by_contra hlt
  have hle4 : ((deepCoreBoundary D).card : ℝ) ≤ 4 := by exact_mod_cast (show (deepCoreBoundary D).card ≤ 4 by omega)
  nlinarith

/-- **Direct `d = 1` OB3 Deep-Degree Theorem on `D`**:
whenever `deepCount D = 1`, the unique deep site `v₀` has `deepCoreBoundary D`
bijective with its `deg(v₀)` link edges, hence unconditionally `5 ≤ siteDegree D v₀`. -/
theorem one_deep_site_degree_ge_five (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) :
    5 ≤ siteDegree D v₀ := by
  have hdeep_eq : DeepSites D = {v₀} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd1
    have hv_eq : v₀ = w := by
      have : v₀ ∈ ({w} : Finset (Fin D.m)) := by rwa [← hw]
      exact Finset.mem_singleton.mp this
    unfold DeepSites
    rw [hw, hv_eq]
  have hdeepFaces_iff (f : D.Face) : f ∈ deepFaces D ↔ v₀ ∈ f.val := by
    simp only [deepFaces, actualDelaunayFaces, Finset.mem_filter, Finset.mem_univ, true_and,
      hdeep_eq, Finset.disjoint_singleton_right, not_not]
  have hv₀_nb : v₀ ∉ unitBoundaryCells D.center :=
    (mem_interiorSites_iff D v₀).mp (DeepSites_subset_interior D hv₀)
  obtain ⟨v, F, hcyc⟩ := exists_cycle D.normalizedCover hv₀_nb rfl
  let k := siteDegree D v₀
  have hsub : deepCoreBoundary D ⊆ Finset.univ.image (fun i : Fin k => ((v i).val, (v (finRotate k i)).val)) := by
    intro e he
    have hss := deepCoreBoundary_edges_are_SS D he
    rw [deepCoreBoundary, actualDirectedBoundary_eq_boundaryEdges D] at he
    obtain ⟨heIn, _⟩ := Finset.mem_filter.mp he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp heIn
    have hvf : v₀ ∈ f.val := (hdeepFaces_iff f).mp hf
    let i : Fin k := F.symm ⟨f, hvf⟩
    have hFi : (F i).val = f := congrArg Subtype.val (F.apply_symm_apply ⟨f, hvf⟩)
    rw [← hFi, (hcyc i).2, step_edges D.normalizedCover hv₀_nb (v i), (hcyc i).1] at hef
    simp only [Finset.mem_insert, Finset.mem_singleton] at hef
    rcases hef with rfl | rfl | rfl
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hss.1 hv₀).elim
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact (Finset.disjoint_left.mp (disjoint_shell_deep D) hss.2.1 hv₀).elim
  have hcard_le : (deepCoreBoundary D).card ≤ k := by
    calc
      (deepCoreBoundary D).card
          ≤ (Finset.univ.image (fun i : Fin k => ((v i).val, (v (finRotate k i)).val))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have h5 := ob3_deepCoreBoundary_card_ge_five D hT
  omega

/-- **Direct Mixed `(k, h, j)` OB3 Core Winding Exclusion on `D`**:
any origin-enclosing directed edge set `E` on `D` whose signed-angle sum is `2π`
and whose total angle upper bound is `2 * ob3CoreWindingRHS Q0 k h j` is
impossible whenever `(k, h, j) ∈ Frontend.IntervalChecks.ob3ExcludedTuples`. -/
theorem ob3_core_excluded_on_cover (D : RadialStrictVoronoiCover 30 radius)
    {E : Finset (Fin D.m × Fin D.m)} {k h j : ℕ}
    (hTuple : (k, h, j) ∈ ob3ExcludedTuples)
    (hwind : (∑ e ∈ E, Geometry.Basic.SignedAngle.value (D.center e.1) (D.center e.2)) = 2 * Real.pi)
    (hub : (∑ e ∈ E, Geometry.Basic.SignedAngle.value (D.center e.1) (D.center e.2)) ≤
      2 * ob3CoreWindingRHS Q0 k h j) : False := by
  have hlt := ob3_winding_u30_lt_pi hTuple
  linarith

/-! ### Section 5: Exact Structural Regime Partition of Every `ResidualTarget D` -/

/-- Exact concrete structural regimes partitioning every `ResidualTarget D`. -/
inductive ResidualStructuralRegime where
  | m29
  | d1Clean
  | d1Nonclean
  | d2
  | d3
  | d4
  | dGe5
  deriving DecidableEq, Repr

/-- `m = 29` regime (`B ∈ {16, 17, 18}`, `1 ≤ d ≤ 22 - B`, unconditional `deg ≤ 10`,
no adjacent `deg = 4` deep pair). -/
def RegimeM29 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 29 ∧ D.B ∈ ({16, 17, 18} : Finset ℕ) ∧
  1 ≤ deepCount D ∧ deepCount D + D.B + 7 ≤ 29

/-- `m = 30, d = 1` clean ring regime (`e_1 = e_2 = a = 0`, unique deep site has
`5 ≤ deg(v₀) ≤ K = 29 - B`). -/
def RegimeD1Clean (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ deepCount D = 1 ∧
  singleEarCount D = 0 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 ∧
  (∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ shellCount D)

/-- `m = 30, d = 1` nonclean regime (`d = 1` with at least one `OOO` ear, quad cap,
or attached leaf; unique deep site still satisfies `5 ≤ deg(v₀)`). -/
def RegimeD1Nonclean (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ deepCount D = 1 ∧
  (0 < singleEarCount D ∨ 0 < quadCapCount D ∨ 0 < attachedLeafCount D) ∧
  (∀ v₀ ∈ DeepSites D, 5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ shellCount D)

/-- `m = 30, d = 2` regime (`K = 28 - B ≥ 7`). -/
def RegimeD2 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ deepCount D = 2 ∧ 7 ≤ shellCount D ∧ D.B + shellCount D = 28

/-- `m = 30, d = 3` regime (`K = 27 - B ≥ 7`). -/
def RegimeD3 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ deepCount D = 3 ∧ 7 ≤ shellCount D ∧ D.B + shellCount D = 27

/-- `m = 30, d = 4` regime (`K = 26 - B ≥ 7`; includes the `21` `B = 16, K = 10`
candidate leaves already discharged by `Frontend.CandidateExit`). -/
def RegimeD4 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ deepCount D = 4 ∧ 7 ≤ shellCount D ∧ D.B + shellCount D = 26

/-- `m = 30, d ≥ 5` regime (`5 ≤ d ≤ 8`, `B ∈ {15, 16, 17, 18}`, `B = 19` excluded). -/
def RegimeDGe5 (D : RadialStrictVoronoiCover 30 radius) : Prop :=
  D.m = 30 ∧ 5 ≤ deepCount D ∧ deepCount D ≤ 8 ∧
  7 ≤ shellCount D ∧ D.B ∈ ({15, 16, 17, 18} : Finset ℕ)

/-- Predicate associating each `ResidualStructuralRegime` tag to its concrete
geometric predicate on `D`. -/
def InStructuralRegime (D : RadialStrictVoronoiCover 30 radius) :
    ResidualStructuralRegime → Prop
  | .m29 => RegimeM29 D
  | .d1Clean => RegimeD1Clean D
  | .d1Nonclean => RegimeD1Nonclean D
  | .d2 => RegimeD2 D
  | .d3 => RegimeD3 D
  | .d4 => RegimeD4 D
  | .dGe5 => RegimeDGe5 D

/-- Concrete classifier assigning every `D` to its exact structural regime. -/
def classifyRegime (D : RadialStrictVoronoiCover 30 radius) : ResidualStructuralRegime :=
  if D.m = 29 then .m29
  else if deepCount D = 1 then
    if singleEarCount D = 0 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0 then .d1Clean
    else .d1Nonclean
  else if deepCount D = 2 then .d2
  else if deepCount D = 3 then .d3
  else if deepCount D = 4 then .d4
  else .dGe5

/-- Every `d = 1` deep site has `5 ≤ deg(v₀) ≤ shellCount D`. -/
theorem one_deep_degree_bounds (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) (hd1 : deepCount D = 1)
    {v₀ : Fin D.m} (hv₀ : v₀ ∈ DeepSites D) :
    5 ≤ siteDegree D v₀ ∧ siteDegree D v₀ ≤ shellCount D := by
  have h5 := one_deep_site_degree_ge_five D hT hd1 hv₀
  have hsp := (deep_site_degree_split D hv₀).2
  have hdd := deepDegree_lt_deepCount D hv₀
  have hd0 : deepDegree D v₀ = 0 := by omega
  have hsh_le : shellNeighborDegree D v₀ ≤ shellCount D :=
    Finset.card_le_card Finset.inter_subset_right
  omega

/-- **Soundness of `classifyRegime`**: every `ResidualTarget D` satisfies the
concrete geometric predicate of `classifyRegime D`. -/
theorem classifyRegime_sound (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    InStructuralRegime D (classifyRegime D) := by
  have hc := residual_graph_conservation D hT
  unfold classifyRegime
  by_cases hm29 : D.m = 29
  · simp only [hm29, ↓reduceIte, InStructuralRegime]
    exact ⟨hm29, hT.2.2.2.1 hm29, hc.2.1, by omega⟩
  · have hm30 : D.m = 30 := hT.2.2.1.resolve_left hm29
    have hB30 := hT.2.2.2.2 hm30
    simp only [hm29, ↓reduceIte]
    by_cases hd1 : deepCount D = 1
    · simp only [hd1, ↓reduceIte]
      by_cases hcl : singleEarCount D = 0 ∧ quadCapCount D = 0 ∧ attachedLeafCount D = 0
      · simp only [hcl, InStructuralRegime]
        exact ⟨hm30, hd1, hcl.1, hcl.2.1, hcl.2.2,
          fun v₀ hv₀ => one_deep_degree_bounds D hT hd1 hv₀⟩
      · simp only [hcl, ↓reduceIte, InStructuralRegime]
        refine ⟨hm30, hd1, ?_, fun v₀ hv₀ => one_deep_degree_bounds D hT hd1 hv₀⟩
        by_contra hnone
        push Not at hnone
        exact hcl ⟨by omega, by omega, by omega⟩
    · simp only [hd1, ↓reduceIte]
      by_cases hd2 : deepCount D = 2
      · simp only [hd2, ↓reduceIte, InStructuralRegime]
        exact ⟨hm30, hd2, hc.2.2.1, by omega⟩
      · simp only [hd2, ↓reduceIte]
        by_cases hd3 : deepCount D = 3
        · simp only [hd3, ↓reduceIte, InStructuralRegime]
          exact ⟨hm30, hd3, hc.2.2.1, by omega⟩
        · simp only [hd3, ↓reduceIte]
          by_cases hd4 : deepCount D = 4
          · simp only [hd4, ↓reduceIte, InStructuralRegime]
            exact ⟨hm30, hd4, hc.2.2.1, by omega⟩
          · simp only [hd4, ↓reduceIte, InStructuralRegime]
            have hd5 : 5 ≤ deepCount D := by omega
            have hB_in : D.B ∈ ({15, 16, 17, 18} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hB30 ⊢
              rcases hB30 with h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
              · omega
            have hd8 : deepCount D ≤ 8 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hB_in
              rcases hB_in with h | h | h | h <;> omega
            exact ⟨hm30, hd5, hd8, hc.2.2.1, hB_in⟩

/-- **Exact Exhaustive Case-Partition Theorem** on every `ResidualTarget D`. -/
theorem structural_regime_partition (D : RadialStrictVoronoiCover 30 radius)
    (hT : ResidualTarget D) :
    RegimeM29 D ∨ RegimeD1Clean D ∨ RegimeD1Nonclean D ∨
    RegimeD2 D ∨ RegimeD3 D ∨ RegimeD4 D ∨ RegimeDGe5 D := by
  have h := classifyRegime_sound D hT
  cases hr : classifyRegime D <;> rw [hr] at h <;> dsimp [InStructuralRegime] at h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- **Mutual Exclusivity of All Seven Structural Regimes**. -/
theorem structural_regime_exclusive (D : RadialStrictVoronoiCover 30 radius)
    {r₁ r₂ : ResidualStructuralRegime}
    (h₁ : InStructuralRegime D r₁) (h₂ : InStructuralRegime D r₂) :
    r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> dsimp [InStructuralRegime, RegimeM29, RegimeD1Clean,
    RegimeD1Nonclean, RegimeD2, RegimeD3, RegimeD4, RegimeDGe5] at h₁ h₂
  all_goals first | rfl | omega

/-- **Master Structural-Regime Reduction to `NoStrictCover 30 radius`**
(automatically discharging all `21/21` `RegimeD4` candidate leaves via
`Frontend.CandidateExit.candidate_leaf_excluded`). -/
theorem no_strict_cover_of_structural_regimes
    (hM29 : ∀ D, ResidualTarget D → RegimeM29 D → False)
    (hD1Clean : ∀ D, ResidualTarget D → RegimeD1Clean D → False)
    (hD1Nonclean : ∀ D, ResidualTarget D → RegimeD1Nonclean D → False)
    (hD2 : ∀ D, ResidualTarget D → RegimeD2 D → False)
    (hD3 : ∀ D, ResidualTarget D → RegimeD3 D → False)
    (hD4NonCand : ∀ D, ResidualTarget D → RegimeD4 D →
      (∀ (hB : D.B = 16) (k : Fin 21), ¬ MatchesCandidateLeaf D hB k) → False)
    (hDGe5 : ∀ D, ResidualTarget D → RegimeDGe5 D → False) :
    NoStrictCover 30 radius := by
  apply no_strict_cover_of_residual
  intro D hT
  rcases structural_regime_partition D hT with h | h | h | h | h | h | h
  · exact hM29 D hT h
  · exact hD1Clean D hT h
  · exact hD1Nonclean D hT h
  · exact hD2 D hT h
  · exact hD3 D hT h
  · exact hD4NonCand D hT h (fun hB k hMatch => candidate_leaf_excluded k D hB hMatch)
  · exact hDGe5 D hT h

end
end DiskCovering.N30.Lower.Geometry.VoronoiGraphExtraction
