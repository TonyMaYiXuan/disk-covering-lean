module

public import DiskCovering.N26.Lower.B16.Ring.Fans

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Minimality.FullRim
open Uniform.Residual.B16Uniform.Census DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16) (cut : Fin A.rim.size)

def outerTriples : List (Finset Center) := (List.finRange 16).flatMap fun i =>
  (List.finRange 16).flatMap fun j => (List.finRange 16).filterMap fun k =>
    if i<j ∧ j<k then some (Classification.Uniform.triple i.val j.val k.val) else none

def capTriangles : List (Finset Center) := outerTriples.filter fun s =>
  decide (s.image (label D A hb cut)∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (unitBoundaryCells D.center))

def allFaces (full : originalBlock A.root=interiorSites D.center) :=
  centralNet (positions D A hb cut) (centralCode D A hb cut) ++
    fanFaces D A hb full cut ++ capTriangles D A hb cut

theorem all_faces_real (small : A.rim.size≤10) (full : originalBlock A.root=interiorSites D.center) :
    Nonempty (RealizationOf D (allFaces D A hb cut full)) := by
  obtain ⟨T,lab⟩ := labelled_central D A hb small cut
  refine ⟨⟨T.arc,T.forward,T.label,T.outer,?_⟩⟩
  intro f hf
  rcases List.mem_append.mp hf with inside|ear
  · rcases List.mem_append.mp inside with core|fan
    · exact T.faces f core
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp fan
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      refine ⟨A.middleFace _ j,?_⟩
      rw [lab]
      exact fanFace_real D A hb full cut small i j
  · have known : f.image (label D A hb cut)∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (unitBoundaryCells D.center) :=
      of_decide_eq_true (List.mem_filter.mp ear).2
    let t : D.Face := ⟨_,(Finset.mem_filter.mp known).1⟩
    refine ⟨t,?_⟩
    rw [lab]
    exact fun v hv => Finset.mem_image_of_mem _ hv

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring
