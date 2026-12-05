module

public import DiskCovering.N27.Lower.Classification.DeepContainment
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi TwoLayerBoundaryCount CentralPatchBoundary

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- A boundary supporter and the first shell endpoint share the actual
outside-face witness. -/
theorem central_support_left_adj
    (D : CentralPatchBoundary.Data C.centers C.block) (i : Fin D.size) :
    VoronoiAdjacent C.centers (D.support i) (D.vertex i) :=
  D.support_left_adj C.prepared.normalizedCover C.cutData.interior i

/-- The same outside-face witness joins the supporter to the next shell
endpoint, preserving the original center labels. -/
theorem central_support_right_adj
    (D : CentralPatchBoundary.Data C.centers C.block) (i : Fin D.size) :
    VoronoiAdjacent C.centers (D.support i) (D.vertex (finRotate D.size i)) :=
  D.support_right_adj C.prepared.normalizedCover C.cutData.interior i

end
end DiskCovering.N27.Classification.ActualCompetitor
