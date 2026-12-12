module

public import DiskCovering.N25.Lower.Classification.CentralBoundary
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Geometry.CentralPatch.CentralPatchSupport

@[expose] public section

/-! Seven actual central rim edges have seven distinct original outer
supporters.  Only the proved block-shell outer-neighbour quota is used. -/

namespace DiskCovering.N25.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section

theorem Prepared25.central_support_left_adj {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) :
    VoronoiAdjacent C.center (D.support i) (D.vertex i) :=
  DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.support_left_adj
    C.normalizedCover C.centralCutData.interior D i

theorem Prepared25.central_support_right_adj {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) :
    VoronoiAdjacent C.center (D.support i) (D.vertex (finRotate D.size i)) :=
  DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.support_right_adj
    C.normalizedCover C.centralCutData.interior D i

theorem Prepared25.central_support_injective_of_seven {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hsize : D.size = 7) :
    Function.Injective D.support := by
  have hshell : C.centralShell.card = 7 := D.size_eq_shell_card.symm.trans hsize
  intro i j hij
  let N := C.centralShell.filter (VoronoiAdjacent C.center (D.support i))
  have hquota := C.block_outer_neighbor_quota C.centralCutData (D.support_outer i)
  change N.card + 5 ≤ C.centralShell.card at hquota
  rw [hshell] at hquota
  have hN : N.card ≤ 2 := by omega
  have hp (t : Fin D.size) (ht : D.support t = D.support i) :
      ({D.vertex t, D.vertex (finRotate D.size t)} : Finset (Fin C.m)) ⊆ N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨D.vertex_mem t,
        by rw [← ht]; exact C.central_support_left_adj D t⟩
    · have he := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_filter.mpr ⟨D.vertex_mem (finRotate D.size t),
        by rw [← ht]; exact C.central_support_right_adj D t⟩
  have heq (t : Fin D.size) (ht : D.support t = D.support i) :
      N = {D.vertex t, D.vertex (finRotate D.size t)} := by
    apply (Finset.eq_of_subset_of_card_le (hp t ht) ?_).symm
    rw [Finset.card_pair (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne C.normalizedCover D t)]
    exact hN
  have hpair : ({D.vertex i, D.vertex (finRotate D.size i)} : Finset (Fin C.m)) =
      {D.vertex j, D.vertex (finRotate D.size j)} :=
    (heq i rfl).symm.trans (heq j hij.symm)
  have hi : (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim C.center C.centralBlock := by
    rw [D.rim_complete]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hj : (D.vertex j, D.vertex (finRotate D.size j)) ∈ rim C.center C.centralBlock := by
    rw [D.rim_complete]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have he := rim_order_of_edge_eq C.normalizedCover hi hj (Subtype.ext hpair)
  exact D.vertex.injective he.1

def Prepared25.centralSupporter {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) : Fin C.boundary.count :=
  (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex C.boundary) ⟨D.support i, D.support_outer i⟩

@[simp] theorem Prepared25.centralSupporter_owner {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (i : Fin D.size) :
    C.boundary.owner (C.centralSupporter D i) = D.support i :=
  (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.owner_ownerIndex C.boundary) _

theorem Prepared25.centralSupporter_injective_of_seven {ρ : ℝ} (C : Prepared25 ρ)
    (D : Data C.center C.centralBlock) (hsize : D.size = 7) :
    Function.Injective (C.centralSupporter D) := by
  intro i j hij
  apply C.central_support_injective_of_seven D hsize
  have hh := congrArg C.boundary.owner hij
  simpa only [C.centralSupporter_owner] using hh


end
end DiskCovering.N25.Lower.Classification
