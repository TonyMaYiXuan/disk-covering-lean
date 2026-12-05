module

public import DiskCovering.N27.Lower.Classification.Competitor
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- Each triangle of actual adjacencies has a face on the same three site labels. -/
theorem clique_has_actual_face {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) :
    ∃ f : C.Face, f.val = {i, j, k} :=
  VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    C.prepared.normalizedCover C.prepared.private_points hij hjk hki

/-- The phase source uses the witness of this original face for all three rods. -/
def cliqueFace {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) : C.Face :=
  (C.clique_has_actual_face hij hjk hki).choose

theorem cliqueFace_labels {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i) :
    (C.cliqueFace hij hjk hki).val = {i, j, k} :=
  (C.clique_has_actual_face hij hjk hki).choose_spec

theorem cliqueFace_rods {i j k : Fin C.siteCount}
    (hij : VoronoiAdjacent C.centers i j)
    (hjk : VoronoiAdjacent C.centers j k)
    (hki : VoronoiAdjacent C.centers k i)
    {z : Fin C.siteCount} (hz : z ∈ ({i, j, k} : Finset (Fin C.siteCount))) :
    sqDist (C.faceWitness (C.cliqueFace hij hjk hki)) (C.centers z) ≤ C.coveringRadius ^ 2 := by
  apply C.faceWitness_rods
  rwa [C.cliqueFace_labels]

end
end DiskCovering.N27.Classification.ActualCompetitor
