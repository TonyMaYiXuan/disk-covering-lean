module

public import DiskCovering.Geometry.CentralPatch.CentralPatchBoundaryData

@[expose] public section

/-! Adjacency of each actual rim endpoint to its outside-face supporter. -/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

open DiskCovering.Geometry.UnitDiskVoronoi Rod.TwoLayerBoundaryCount
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)} {r : ℝ}

theorem Data.support_left_adj (h : Radial.RadialNormalization.NormalizedCover c r)
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size) :
    VoronoiAdjacent c (D.support i) (D.vertex i) := by
  have hs : D.support i ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  have hv : D.vertex i ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  refine ⟨?_, (D.outsideFace i).witness,
    (D.outsideFace i).witness_mem h.no_three_collinear _ hs,
    (D.outsideFace i).witness_mem h.no_three_collinear _ hv⟩
  intro he
  have hi := hQI (Finset.mem_inter.mp (D.vertex_mem i)).1
  exact (mem_interiorSites.mp hi) (he ▸ D.support_outer i)

theorem Data.support_right_adj (h : Radial.RadialNormalization.NormalizedCover c r)
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size) :
    VoronoiAdjacent c (D.support i) (D.vertex (finRotate D.size i)) := by
  have hs : D.support i ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  have hv : D.vertex (finRotate D.size i) ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  refine ⟨?_, (D.outsideFace i).witness,
    (D.outsideFace i).witness_mem h.no_three_collinear _ hs,
    (D.outsideFace i).witness_mem h.no_three_collinear _ hv⟩
  intro he
  have hi := hQI (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size i))).1
  exact (mem_interiorSites.mp hi) (he ▸ D.support_outer i)

end
end DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
