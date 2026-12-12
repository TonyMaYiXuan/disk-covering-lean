module

public import DiskCovering.N16.Lower.Classification.BoundaryAngleWeight
public import DiskCovering.N16.Lower.Classification.CommonAnchor
public import DiskCovering.N16.Lower.Classification.TwoCoreInnerWinding
public import DiskCovering.N16.Lower.Classification.ActualLinks

@[expose] public section

/-! An edge of an actual face at an actual boundary owner has its true
principal-angle weight, including a nonconsecutive boundary chord. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

theorem twoCore_boundary_face_edge_weight (ρ : ℝ) (s : TwoCoreInput ρ)
    (f : VoronoiFace s.centers) (u v : Fin 16) (hne : u ≠ v)
    (hu : u.val < s.B) (huf : u ∈ f.val) (hvf : v ∈ f.val) :
    boundaryAngleWeight s.centers (u,v) =
      signedIncrement (s.centers u) (s.centers v) := by
  obtain ⟨q,hq,hcell⟩ := (s.boundary_owners u).mpr hu
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  have hsq := cell_distance_le s.cover hcell
  have hlength : length (vsub q (s.centers u))^2 = sqDist q (s.centers u) := by
    rw [length_sq]
    dsimp [sqDist,sqNorm,vsub]
  have hqrod : length (vsub q (s.centers u)) ≤ ρ := by
    nlinarith [length_nonneg (vsub q (s.centers u)),s.cover.1]
  have hrods := f.witness_rods s.cover s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple
  have hfar := boundary_supported_witness_far hq s.cover.1 hsmall hqrod (hrods.2 u huf)
  have hball (i : Fin 16) (hi : i ∈ f.val) : sqDist (s.centers i) f.witness ≤ ρ^2 := by
    have hrod := hrods.2 i hi
    have hlen : length (vsub f.witness (s.centers i))^2 =
        sqDist (s.centers i) f.witness := by
      rw [length_sq]
      dsimp [sqDist,sqNorm,vsub]
      ring
    nlinarith [length_nonneg (vsub f.witness (s.centers i)),s.cover.1]
  exact boundaryAngleWeight_eq_signed s.centers (u,v) hne hfar
    (hball u huf) (hball v hvf)

/-- The endpoints of a real dual edge belong to an actual face; no witness
is supplied by the finite ring or substituted for the original centers. -/
theorem twoCore_boundary_adj_weight (ρ : ℝ) (s : TwoCoreInput ρ)
    (u v : Fin 16) (hu : u.val < s.B)
    (hadj : (actualLinkSkeleton s.centers).Adj u v) :
    boundaryAngleWeight s.centers (u,v) =
      signedIncrement (s.centers u) (s.centers v) := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,huf,hvf⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple u v hadj
  rw [f.linkTriangle_vertices] at huf hvf
  have hne : u ≠ v := by
    change voronoiDualGraph s.centers u v at hadj
    exact hadj.1
  exact twoCore_boundary_face_edge_weight ρ s f u v hne hu huf hvf

/-- Two distinct sites in a listed input row are adjacent in the actual
Voronoi skeleton of that same input. -/
theorem twoCore_face_pair_actual_adj (ρ : ℝ) (s : TwoCoreInput ρ)
    (h : Fin s.faces.length) (u v : Fin 16) (hne : u ≠ v)
    (hu : u.val ∈ faceVertices (s.faces.get h))
    (hv : v.val ∈ faceVertices (s.faces.get h)) :
    (actualLinkSkeleton s.centers).Adj u v := by
  have hrow : ActualFace s.centers (s.faces.get h) :=
    (s.faces_complete _).mp (List.get_mem s.faces h)
  let f : VoronoiFace s.centers := ⟨rowSites (s.faces.get h),actualFace_sites_mem hrow⟩
  have hbounds := actualFace_bounds hrow
  have huf : u ∈ f.val := (rowSites_mem_iff _ (by omega) (by omega) hbounds.2.2 u).mpr hu
  have hvf : v ∈ f.val := (rowSites_mem_iff _ (by omega) (by omega) hbounds.2.2 v).mpr hv
  have he : s(u,v) ∈ f.linkTriangle.edges :=
    (f.linkTriangle_edge u v).mpr ⟨hne,huf,hvf⟩
  have he' : s(u,v) ∈ (actualLinkSkeleton s.centers).edgeSet :=
    (f.linkTriangle.valid_iff_edges_subset (actualLinkSkeleton s.centers)).mp
      (f.linkTriangle_valid s.general_position.no_three) _ he
  simpa only [SimpleGraph.mem_edgeSet] using he'

end
end DiskCovering.N16.Lower.Classification
