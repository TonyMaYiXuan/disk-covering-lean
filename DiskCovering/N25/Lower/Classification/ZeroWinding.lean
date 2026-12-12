module

public import DiskCovering.N25.Lower.Classification.CentralContainment
public import DiskCovering.Geometry.Basic.SignedAngle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding

@[expose] public section

/-! Exact zero signed turn on original shell faces.  All sides use the
same principal signed-angle function, so shared sides cancel consistently. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_quarter)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators
noncomputable section

theorem Prepared25.shell_edge_turn_antisymm {ρ : ℝ} (C : Prepared25 ρ)
    {a b : Fin C.m} (ha : a∈shellSites C.center) (hb : b∈shellSites C.center)
    (hab : VoronoiAdjacent C.center a b) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center a) (C.center b)=
      -DiskCovering.Geometry.Basic.SignedAngle.turn (C.center b) (C.center a) := by
  obtain ⟨_,w,hwa,hwb⟩ := hab
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness C.cover.1
    (C.shell_center_outside ha) (C.shell_center_outside hb)
    (cell_distance_le C.cover hwa) (cell_distance_le C.cover hwb)

theorem Prepared25.shell_face_turn_zero {ρ : ℝ} (C : Prepared25 ρ)
    (f : VoronoiFace C.center) (hS : ∀ i∈f.val,i∈shellSites C.center) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (f.labels 0)) (C.center (f.labels 1))+
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (f.labels 1)) (C.center (f.labels 2))+
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (f.labels 2)) (C.center (f.labels 0))=0 := by
  apply DiskCovering.Geometry.Basic.SignedAngle.triangle_turn_zero_of_common_witness (w := f.witness) C.cover.1
  · exact C.shell_center_outside (hS _ (f.labels_mem 0))
  · exact C.shell_center_outside (hS _ (f.labels_mem 1))
  · exact C.shell_center_outside (hS _ (f.labels_mem 2))
  · exact cell_distance_le C.cover (f.witness_mem C.normalizedCover.no_three_collinear _ (f.labels_mem 0))
  · exact cell_distance_le C.cover (f.witness_mem C.normalizedCover.no_three_collinear _ (f.labels_mem 1))
  · exact cell_distance_le C.cover (f.witness_mem C.normalizedCover.no_three_collinear _ (f.labels_mem 2))

theorem Prepared25.nondeep_center_outside {ρ : ℝ} (C : Prepared25 ρ)
    {i : Fin C.m} (hi : i∉deepSites C.center) : ρ<length (C.center i) := by
  classical
  by_cases ho : i∈unitBoundaryCells C.center
  · have hfar:=boundary_center_far C.cover ho
    have hρ:=C.radius_lt.trans radius_lt_quarter
    linarith
  · have hI:=mem_interiorSites.mpr ho
    have hS : i∈shellSites C.center := by
      by_contra hnot
      exact hi (Finset.mem_sdiff.mpr ⟨hI,hnot⟩)
    exact C.shell_center_outside hS

/-- A face meeting a deep site is wholly inside the true central block.
This uses the actual adjacency supplied by its single face witness. -/
theorem Prepared25.face_not_central_has_no_deep {ρ : ℝ} (C : Prepared25 ρ)
    (f : VoronoiFace C.center) (hf : ¬f.val⊆C.centralBlock) :
    ∀ i∈f.val,i∉deepSites C.center := by
  intro i hi hideep
  apply hf
  intro j hj
  by_cases hji : j=i
  · subst j
    exact C.deep_in_centralBlock hideep
  · exact C.centralCutData.deep_neighbors i (C.deep_in_centralBlock hideep)
      (Finset.mem_sdiff.mp hideep).2 j
      ⟨Ne.symm hji,f.witness,
        f.witness_mem C.normalizedCover.no_three_collinear i hi,
        f.witness_mem C.normalizedCover.no_three_collinear j hj⟩

def Prepared25.exteriorFaces {ρ : ℝ} (C : Prepared25 ρ) :
    Finset (VoronoiFace C.center) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.exteriorFaces C.center C.centralBlock

/-- The disk-specific deep-containment argument supplies the common geometric premise. -/
theorem Prepared25.exterior_vertex_outside {ρ : ℝ} (C : Prepared25 ρ)
    (f : VoronoiFace C.center) (hf : f ∈ C.exteriorFaces) :
    ∀ i ∈ f.val, ρ < length (C.center i) := by
  intro i hi
  exact C.nondeep_center_outside
    (C.face_not_central_has_no_deep f (Finset.mem_filter.mp hf).2 i hi)

theorem Prepared25.exterior_face_turn_zero {ρ : ℝ} (C : Prepared25 ρ)
    (f : VoronoiFace C.center) (hf : f ∈ C.exteriorFaces) :
    (∑ e ∈ directedEdges (positiveTriangle f),
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)) = 0 :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.face_turn_zero C.normalizedCover f (C.exterior_vertex_outside f hf)

theorem Prepared25.exterior_edge_turn_antisymm {ρ : ℝ} (C : Prepared25 ρ)
    (e : Fin C.m × Fin C.m)
    (he : e ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.allEdges C.exteriorFaces
      (fun f => directedEdges (positiveTriangle f))) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2) +
      DiskCovering.Geometry.Basic.SignedAngle.turn (C.center e.2) (C.center e.1) = 0 :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.edge_turn_antisymm C.normalizedCover C.exteriorFaces
    (C.exterior_vertex_outside) e he

theorem Prepared25.exterior_boundary_turn_zero {ρ : ℝ} (C : Prepared25 ρ) :
    (∑ e ∈ DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral.boundaryEdges C.exteriorFaces
      (fun f => directedEdges (positiveTriangle f)),
        DiskCovering.Geometry.Basic.SignedAngle.turn (C.center e.1) (C.center e.2)) = 0 :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.boundary_turn_zero C.normalizedCover C.exteriorFaces
    (C.exterior_vertex_outside)


end
end DiskCovering.N25.Lower.Classification
