module

public import DiskCovering.N25.Lower.Classification.B16Layers
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler

@[expose] public section

/-! Exact counts of the original central-block vertices, edges and faces. -/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchEuler
noncomputable section

theorem Prepared25.central_euler_card {ρ : ℝ} (C : Prepared25 ρ) :
    (faceSets C.center C.centralBlock).card + C.centralBlock.card =
      (edges C.center C.centralBlock).card + 1 :=
  euler_card C.normalizedCover C.originSite C.deep_in_centralBlock

theorem Prepared25.central_face_count {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    (faceSets C.center C.centralBlock).card + D.size + 2 = 2 * C.centralBlock.card :=
  face_count C.normalizedCover C.originSite (Finset.mem_sdiff.mp C.originSite_deep).2
    C.deep_in_centralBlock (Nat.le_trans (by decide : 3 ≤ 8) C.central_block_eight) D

theorem Prepared25.central_edge_count {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) :
    (edges C.center C.centralBlock).card + D.size + 3 = 3 * C.centralBlock.card :=
  edge_count C.normalizedCover C.originSite (Finset.mem_sdiff.mp C.originSite_deep).2
    C.deep_in_centralBlock (Nat.le_trans (by decide : 3 ≤ 8) C.central_block_eight) D

/-- The B16 finite gate sees exactly the actual sixteen internal edges. -/
theorem Prepared25.b16_central_edges_card {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : (edges C.center C.centralBlock).card = 16 := by
  have he := C.central_edge_count C.centralBoundary
  have hQ : C.centralBlock.card = 9 := by
    rw [C.b16_central_eq_interior hB]
    exact (C.b16_layer_counts hB).2.1
  rw [C.b16_central_boundary_size hB, hQ] at he
  omega

theorem Prepared25.b16_central_faces_card {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count = 16) : (faceSets C.center C.centralBlock).card = 8 := by
  have hf := C.central_face_count C.centralBoundary
  have hQ : C.centralBlock.card = 9 := by
    rw [C.b16_central_eq_interior hB]
    exact (C.b16_layer_counts hB).2.1
  rw [C.b16_central_boundary_size hB, hQ] at hf
  omega


end
end DiskCovering.N25.Lower.Classification
