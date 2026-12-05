module

public import DiskCovering.N27.Lower.Classification.CycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks

@[expose] public section

/-! The complete links of the original N27 faces are those of the shared
radial diagram on the same centers and the same owner cycle. -/
namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi
open ActualFaceGeometry FiniteLinkEuler
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

private def radialDiagram : RadialDiagram C.centers C.coveringRadius :=
  ⟨C.prepared.normalizedCover, C.radius_lt_half, C.ownerCycle⟩

theorem ownerNext_eq_rotate (i : Fin C.ownerCycle.count) :
    C.ownerCycle.next i = finRotate C.ownerCycle.count i := by
  apply Fin.ext
  simpa [RadialBoundaryCycle.BoundaryCycle.next] using
    (FiniteDirectedCycles.finRotate_val i).symm

theorem ownerCycle_count_ge_fourteen : 14 ≤ C.ownerCycle.count := by
  rw [C.ownerCycle_count]
  exact C.owners_range.1

def ownerBoundaryPairs : Finset (Finset (Fin C.siteCount)) :=
  C.ownerCycle.boundaryEdges

theorem ownerCycle_step_adjacent (i : Fin C.ownerCycle.count) :
    (actualLinkSkeleton C.centers).Adj (C.ownerCycle.owner i)
      (C.ownerCycle.owner (C.ownerCycle.next i)) :=
  C.radialDiagram.boundaryCycleIndex_step_edge i

theorem pair_mem_ownerBoundaryPairs_iff {i j : Fin C.siteCount} (hij : i ≠ j) :
    ({i,j} : Finset (Fin C.siteCount)) ∈ C.ownerBoundaryPairs ↔
      ∃ p, sqNorm p = 1 ∧ VoronoiCell C.centers i p ∧ VoronoiCell C.centers j p :=
  C.radialDiagram.pair_mem_boundaryEdges_iff C.prepared.general_position.no_boundary_three hij

theorem actualLink_edge_has_face (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    ∃ f : C.Face, i ∈ (Face.linkTriangle f).vertices ∧ j ∈ (Face.linkTriangle f).vertices :=
  C.radialDiagram.actualLink_edge_has_face C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i j hadj

theorem actualLink_pair_incidence (i j : Fin C.siteCount)
    (hadj : (actualLinkSkeleton C.centers).Adj i j) :
    (Finset.univ.filter (fun f : C.Face => s(i,j) ∈ (Face.linkTriangle f).edges)).card =
      if ({i,j} : Finset (Fin C.siteCount)) ∈ C.ownerBoundaryPairs then 1 else 2 :=
  C.radialDiagram.actualLink_pair_incidence C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i j hadj

theorem actualLink_boundary_edges_at_owner (i : Fin C.ownerCycle.count) (e : Sym2 (Fin C.siteCount)) :
    (e.toFinset ∈ C.ownerBoundaryPairs ∧ C.ownerCycle.owner i ∈ e) ↔
      e = s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∨
      e = s(C.ownerCycle.owner ((finRotate C.ownerCycle.count).symm i), C.ownerCycle.owner i) :=
  C.radialDiagram.actualLink_boundary_edges_at_owner i e

theorem actualLink_boundary_faces_reachable
    (i : Fin C.ownerCycle.count) (f g : C.Face)
    (hf : s(C.ownerCycle.owner ((finRotate C.ownerCycle.count).symm i),
      C.ownerCycle.owner i) ∈ (Face.linkTriangle f).edges)
    (hg : s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∈
      (Face.linkTriangle g).edges) :
    (FiniteLinkGraph.faceGraph
      (fun f : C.Face => fun e => e ∈ (Face.linkTriangle f).edges)).Reachable f g :=
  C.radialDiagram.actualLink_boundary_faces_reachable C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i f g hf hg

theorem actualLink_boundary_face_unique (i : Fin C.ownerCycle.count) :
    ∃! f : C.Face, s(C.ownerCycle.owner i,
      C.ownerCycle.owner (C.ownerCycle.next i)) ∈ (Face.linkTriangle f).edges :=
  C.radialDiagram.actualLink_boundary_face_unique C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i

def actualLink_boundaryFace (i : Fin C.ownerCycle.count) : C.Face :=
  (C.actualLink_boundary_face_unique i).choose

theorem actualLink_boundaryFace_incident (i : Fin C.ownerCycle.count) :
    s(C.ownerCycle.owner i, C.ownerCycle.owner (C.ownerCycle.next i)) ∈
      (Face.linkTriangle (C.actualLink_boundaryFace i)).edges :=
  (C.actualLink_boundary_face_unique i).choose_spec.1

theorem actualLink_faces_connected :
    (FiniteLinkGraph.faceGraph
      (fun f : C.Face => fun e => e ∈ (Face.linkTriangle f).edges)).Connected :=
  C.radialDiagram.actualLink_faces_connected C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three

theorem actualLink_vertex_has_face (i : Fin C.siteCount) :
    ∃ f : C.Face, i ∈ (Face.linkTriangle f).vertices := by
  have hm : 2 ≤ C.siteCount := by
    have hp := C.owner_nonowner_partition
    have hb := C.owners_range.1
    omega
  exact C.radialDiagram.actualLink_vertex_has_face hm C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three i

theorem actualLink_connected (v : Fin C.siteCount) :
    ∀ a b, (actualLinkSkeleton C.centers).Adj v a →
      (actualLinkSkeleton C.centers).Adj v b →
      (triangleLinkGraph (fun f : C.Face => Face.linkTriangle f) v).Reachable a b :=
  C.radialDiagram.actualLink_connected C.prepared.general_position.no_three
    C.prepared.general_position.no_four C.prepared.general_position.no_boundary_three v



end
end DiskCovering.N27.Classification.ActualCompetitor
