module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
The original-label output of the central-block boundary construction.
This record retains the actual inside and outside Voronoi faces of every
rim edge.  Its completeness field refers to the boundary computed from
all actual faces contained in the block.  Signed winding is proved
separately from the actual exterior face family.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount
open UnitDiskVoronoi.VoronoiFaceOrientation FiniteComplex.FiniteBoundaryIntegral
open scoped Classical
noncomputable section

def faces {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (VoronoiFace c) := Finset.univ.filter (fun f => f.val ⊆ Q)

def rim {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  boundaryEdges (faces c Q) (fun f => directedEdges (positiveTriangle f))

structure Data {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) where
  size : ℕ
  size_ge_three : 3 ≤ size
  vertex : Fin size ↪ Fin n
  vertex_image : Finset.univ.image vertex = Q ∩ shellSites c
  insideFace : Fin size → VoronoiFace c
  outsideFace : Fin size → VoronoiFace c
  inside_subset : ∀ i, (insideFace i).val ⊆ Q
  inside_edge : ∀ i, (vertex i, vertex (finRotate size i)) ∈
    directedEdges (positiveTriangle (insideFace i))
  outside_edge : ∀ i, (vertex (finRotate size i), vertex i) ∈
    directedEdges (positiveTriangle (outsideFace i))
  support : Fin size → Fin n
  support_outer : ∀ i, support i ∈ unitBoundaryCells c
  outside_vertices : ∀ i, (outsideFace i).val =
    {vertex i, vertex (finRotate size i), support i}
  rim_complete : rim c Q = Finset.univ.image
    (fun i => (vertex i, vertex (finRotate size i)))

theorem Data.vertex_mem {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) (i : Fin D.size) : D.vertex i ∈ Q ∩ shellSites c := by
  rw [← D.vertex_image]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem Data.size_eq_shell_card {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (D : Data c Q) : D.size = (Q ∩ shellSites c).card := by
  rw [← D.vertex_image, Finset.card_image_of_injective _ D.vertex.injective]
  simp

theorem Data.consecutive_ne {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    {r : ℝ} (h : Radial.RadialNormalization.NormalizedCover c r)
    (D : Data c Q) (i : Fin D.size) :
    D.vertex i ≠ D.vertex (finRotate D.size i) := by
  obtain ⟨_, _, _, _, hne, _⟩ := directed_edge_owners h (D.insideFace i) (D.inside_edge i)
  exact hne

theorem Data.outside_not_subset {n : ℕ} {c : Fin n → Point} {Q : Finset (Fin n)}
    (hQI : Q ⊆ interiorSites c) (D : Data c Q) (i : Fin D.size) :
    ¬ (D.outsideFace i).val ⊆ Q := by
  intro hs
  have hm : D.support i ∈ (D.outsideFace i).val := by
    rw [D.outside_vertices]
    simp
  exact (mem_interiorSites.mp (hQI (hs hm))) (D.support_outer i)

end
end DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
