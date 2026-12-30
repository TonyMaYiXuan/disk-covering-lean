module

public import DiskCovering.N30.Lower.Residual.Interface
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
public import DiskCovering.Geometry.CentralPatch.CentralBarrier

@[expose] public section

/-!
Voronoi triangulation topology directly on `D: RadialStrictVoronoiCover`:
- Every 3-clique of Voronoi-adjacent sites is an actual face in `D.faces`
  (no separating triangles).
- Every interior site has degree at least 4 and at least 4 incident faces.
- Exact Euler face/edge counts and `m = B + K + d` boundary/shell/deep
  site accounting.
-/

namespace DiskCovering.N30.Lower.Geometry.GraphTopology
open DiskCovering.N30.Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification (diagram_faces)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Number of shell sites (interior sites adjacent to a boundary owner). -/
def shellCount : ℕ := (shellSites D.center).card

/-- Number of deep sites (interior sites with no boundary-owner neighbor). -/
def deepCount : ℕ := (deepSites D.center).card

theorem mem_interiorSites_iff (i : Fin D.m) :
    i ∈ D.interiorSites ↔ i ∉ unitBoundaryCells D.center := by
  simp [RadialStrictVoronoiCover.interiorSites, RadialStrictVoronoiCover.boundaryOwners,
    DiskCovering.Geometry.Basic.PreparedCover.boundaryOwners]

theorem interiorSites_eq :
    D.interiorSites = DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center := by
  ext i
  rw [mem_interiorSites_iff, DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites]

/-- Every 3-clique in the clipped Voronoi dual of `D` is an actual face. -/
theorem three_cycle_is_face {a b c : Fin D.m}
    (hab : VoronoiAdjacent D.center a b)
    (hbc : VoronoiAdjacent D.center b c)
    (hca : VoronoiAdjacent D.center c a) :
    ∃ f : D.Face, f.val = {a, b, c} :=
  normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points hab hbc hca

/-- Membership form of `three_cycle_is_face` in `D.faces`. -/
theorem three_cycle_mem_faces {a b c : Fin D.m}
    (hab : VoronoiAdjacent D.center a b)
    (hbc : VoronoiAdjacent D.center b c)
    (hca : VoronoiAdjacent D.center c a) :
    ({a, b, c} : Finset (Fin D.m)) ∈ D.faces :=
  normalized_three_cycle_mem_faces D.normalizedCover D.prepared.private_points hab hbc hca

/-- No Voronoi 3-clique strictly encloses any other site of `D`. -/
theorem no_enclosed_site {a b c v : Fin D.m}
    (hab : VoronoiAdjacent D.center a b)
    (hbc : VoronoiAdjacent D.center b c)
    (hca : VoronoiAdjacent D.center c a)
    (habv : 0 < DiskCovering.Geometry.Basic.cross
      (DiskCovering.Geometry.Basic.vsub (D.center a) (D.center v))
      (DiskCovering.Geometry.Basic.vsub (D.center b) (D.center v)))
    (hbcv : 0 < DiskCovering.Geometry.Basic.cross
      (DiskCovering.Geometry.Basic.vsub (D.center b) (D.center v))
      (DiskCovering.Geometry.Basic.vsub (D.center c) (D.center v)))
    (hcav : 0 < DiskCovering.Geometry.Basic.cross
      (DiskCovering.Geometry.Basic.vsub (D.center c) (D.center v))
      (DiskCovering.Geometry.Basic.vsub (D.center a) (D.center v))) :
    False :=
  no_strictly_enclosed_site D.covering D.prepared.private_points hab hbc hca habv hbcv hcav

/-- Every interior site of `D` has at least four Voronoi neighbors. -/
theorem interior_degree_ge_four {i : Fin D.m} (hi : i ∈ D.interiorSites) :
    4 ≤ (neighbors D.center i).card :=
  interior_degree_at_least_four D.normalizedCover D.prepared.private_points i
    ((mem_interiorSites_iff D i).mp hi)

/-- Every interior site of `D` is incident to at least four Voronoi faces. -/
theorem interior_incident_faces_ge_four {i : Fin D.m} (hi : i ∈ D.interiorSites) :
    4 ≤ Fintype.card (IncidentFace D.center i) := by
  rw [incident_card_eq_neighbor_card D.normalizedCover ((mem_interiorSites_iff D i).mp hi)]
  exact interior_degree_ge_four D hi

/-- Distinct sites of an actual face are Voronoi-adjacent. -/
theorem adjacent_of_face (f : D.Face) {a b : Fin D.m}
    (hab : a ≠ b) (ha : a ∈ f.val) (hb : b ∈ f.val) :
    VoronoiAdjacent D.center a b :=
  ⟨hab, D.witness f, D.witness_nearest f ha, D.witness_nearest f hb⟩

/-- Every interior edge belongs to a second distinct face. -/
theorem interior_edge_second_face_of_mem {i j : Fin D.m}
    (hi : i ∈ D.interiorSites) (f : D.Face)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hij : i ≠ j) :
    ∃ g : D.Face, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val :=
  interior_edge_second_face D.normalizedCover ((mem_interiorSites_iff D i).mp hi) f hif hjf hij

/-- Exact site decomposition `m = B + K + d`. -/
theorem site_decomposition :
    D.m = D.B + shellCount D + deepCount D := by
  have hbi := Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D
  have hsd := shell_card_add_deep_card D.center
  rw [← interiorSites_eq D] at hsd
  unfold shellCount deepCount
  omega

/-- Exact Euler face count `|F| + B + 2 = 2m`. -/
theorem face_count_euler :
    D.faces.card + D.B + 2 = 2 * D.m :=
  (diagram_faces D).2

/-- Exact Euler edge count `|E| + B + 3 = 3m`. -/
theorem edge_count_euler :
    (voronoiEdges D.center).card + D.B + 3 = 3 * D.m := by
  have he : (D.m : ℤ) - ((voronoiEdges D.center).card : ℤ) + (D.faces.card : ℤ) = 1 :=
    D.actual_euler
  have hf : D.faces.card + D.B + 2 = 2 * D.m := face_count_euler D
  omega

/-- Every deep neighbor of a deep site is an interior site. -/
theorem deep_neighbor_mem_interior {i j : Fin D.m}
    (hi : i ∈ deepSites D.center) (hij : VoronoiAdjacent D.center i j) :
    j ∈ D.interiorSites := by
  rw [interiorSites_eq D]
  have hsd := Finset.mem_sdiff.mp hi
  exact DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior
    hsd.1 hsd.2 hij

/-- When `D.rho < 1/4`, at least one deep site serves the origin. -/
theorem deep_nonempty (hquarter : D.rho < 1 / 4) : 1 ≤ deepCount D := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  obtain ⟨i, hi, _⟩ := deep_contains_origin (L := 1 / 4) D.covering hquarter
    (by norm_num) (by norm_num) (by linarith)
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-- Below `upperRadius`, the shell layer contains at least seven sites. -/
theorem shell_ge_seven (hU : D.rho < upperRadius) : 7 ≤ shellCount D := by
  let _ : NeZero D.m := ⟨ne_of_gt D.positive⟩
  have hquarter : D.rho < 1 / 4 := hU.trans DiskCovering.N30.Lower.Residual.Interface.upperRadius_lt_quarter
  have hsmall : 4 * (D.rho / (1 / 2)) ^ 2 < 431 / 500 := by
    have hu : D.rho < 22 / 100 :=
      hU.trans (by norm_num [upperRadius, upperRadiusQ])
    have hr0 : 0 ≤ D.rho := D.radius_nonneg
    nlinarith
  exact seven_shell (L := 1 / 2) D.covering (by norm_num) (by norm_num) (by linarith) hsmall

end
end DiskCovering.N30.Lower.Geometry.GraphTopology
