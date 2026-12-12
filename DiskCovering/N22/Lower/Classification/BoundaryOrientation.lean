module

public import DiskCovering.N22.Lower.Classification.ActualFreeEdge
public import DiskCovering.N22.Lower.Classification.BoundaryBounds
public import DiskCovering.Geometry.Radial.RadialBoundaryAdjacency
public import DiskCovering.Geometry.Radial.BoundaryFaceIncidence
import DiskCovering.Geometry.Radial.BoundaryFaceOrientation

@[expose] public section

/-!
The boundary owner order has the positive orientation of the actual center
complex.  At a genuine switch the distance difference crosses upward; the
inner endpoint of its bisector therefore lies to the left of the oriented
site edge.  The exclusive third site of the same actual face lies on that
same side.  No radial ordering of the center polygon is assumed.
-/

namespace DiskCovering.N22.Lower.Classification
open Geometry.Basic (cross vsub)

open Geometry.UnitDiskVoronoi Filter
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped Topology
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

/-- The ordered switch is the lower crossing of its oriented bisector,
including at the final cyclic seam. -/
theorem boundary_transition_cross_negative (i : Fin D.B) :
    cross (vsub (D.center (D.boundary.owner (D.boundary.next i)))
      (D.center (D.boundary.owner i))) (D.boundary.switch i)<0 :=
  Geometry.Radial.BoundaryFaceOrientation.switch_cross_negative D.boundary D.normalizedCover D.rho_half i

theorem boundary_face_third_left (i : Fin D.B) (f : D.Face)
    (ha : D.boundary.owner i∈f.val)
    (hb : D.boundary.owner (D.boundary.next i)∈f.val)
    (k : Fin D.m) (hk : k∈f.val)
    (hka : k≠D.boundary.owner i) (hkb : k≠D.boundary.owner (D.boundary.next i)) :
    0<cross
      (vsub (D.center (D.boundary.owner (D.boundary.next i))) (D.center (D.boundary.owner i)))
      (vsub (D.center k) (D.center (D.boundary.owner i))) :=
  Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left D.boundary D.normalizedCover D.rho_half
    i f ha hb hk hka hkb

/-- The original counterclockwise owner pair is the positive edge of its
actual unique incident triangle. -/
theorem boundary_face_forward (i : Fin D.B) (f : D.Face)
    (ha : D.boundary.owner i∈f.val)
    (hb : D.boundary.owner (D.boundary.next i)∈f.val) :
    (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈f.positiveEdges := by
  have hcount : 13 ≤ D.boundary.count := D.thirteen_le_boundary
  have hab := D.boundary.neighbor_labels_ne (by omega) i
  rcases (f.positive_edge_iff_pair
    (D.boundary.owner i, D.boundary.owner (D.boundary.next i)) hab).mpr ⟨ha,hb⟩ with hf | hf
  · exact hf
  · obtain ⟨_,k,hbk,hak,_,_,hk,hrev⟩ :=
      f.positive_edge_side D.prepared.general_position.no_three _ hf
    have hpos := D.boundary_face_third_left i f ha hb k hk hak.symm hbk.symm
    have heq :
        cross (vsub (D.center (D.boundary.owner i))
          (D.center (D.boundary.owner (D.boundary.next i))))
          (vsub (D.center k) (D.center (D.boundary.owner (D.boundary.next i)))) =
        -cross (vsub (D.center (D.boundary.owner (D.boundary.next i)))
          (D.center (D.boundary.owner i))) (vsub (D.center k) (D.center (D.boundary.owner i))) := by
      dsimp [cross,vsub]
      ring
    change 0<cross (vsub (D.center (D.boundary.owner i))
      (D.center (D.boundary.owner (D.boundary.next i))))
      (vsub (D.center k) (D.center (D.boundary.owner (D.boundary.next i)))) at hrev
    rw [heq] at hrev
    linarith

theorem exists_boundary_face_forward (i : Fin D.B) :
    ∃ f : D.Face,
      (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈f.positiveEdges := by
  have hcount : 13 ≤ D.boundary.count := D.thirteen_le_boundary
  have hab := D.boundary.neighbor_labels_ne (by omega) i
  obtain ⟨q,k,_,hka,hkb,hqa,hqb,hqk⟩ := boundary_switch_has_inner_triple
    D.normalizedCover D.rho_half hab (D.boundary.switch_unit i)
      (D.boundary.switch_cells i).1 (D.boundary.switch_cells i).2
  obtain ⟨f,hf,_⟩ := D.triple_tie_exhaustive hab hkb.symm hka.symm hqa hqb hqk
  exact ⟨f,D.boundary_face_forward i f (by rw [hf]; simp) (by rw [hf]; simp)⟩

end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
