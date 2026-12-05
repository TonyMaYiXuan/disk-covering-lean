module

public import DiskCovering.Energy.SupportCapacity.SupportCircleCapacity



@[expose] public section

/-! Consecutive real center edges with one common outer supporter use
one signed-angle branch.  Their combined turn has the G capacity of that
supporter's single original boundary arc. -/

namespace DiskCovering.SupportCapacityGeometry

open UnitDiskVoronoi RadialNormalization SupportCapacity SignedAngle
open UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

theorem adjacent_sqDist_le {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (hc : covers n c r) {a b : Fin n} (hab : VoronoiAdjacent c a b) :
    sqDist (c a) (c b)≤(2*r)^2 := by
  obtain ⟨_,w,hwa,hwb⟩:=hab
  have hd:=edgeLength_le_of_common_disk hc.1 (cell_distance_le hc hwa)
    (cell_distance_le hc hwb)
  have hs : (edgeLength (c a) (c b))^2=sqDist (c a) (c b) := length_sq _
  have hn : 0≤edgeLength (c a) (c b) := length_nonneg _
  nlinarith

theorem boundary_neighbor_dot_pos {n : ℕ} {c : Fin n→Point} {R r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hR : R<1/2)
    (hc : covers n c r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) {p : Fin n} (hp : VoronoiAdjacent c (C.owner i) p) :
    0<dot (c (C.owner i)) (c p) := by
  have hd:=adjacent_sqDist_le hc hp
  have hT:=(radial_bounds hr hbound (C.arcShare_physical h hR hc i)).2.2.2.2
  have hend:=boundary_arc_endpoint_bounds C hc i
  have hn:=arc_center_norm (boundaryPoint_sqNorm _) hend.1 hend.2
  have hrad : outerRadius r (C.arcShare i)=r*radialT r (C.arcShare i) := by
    unfold radialT
    field_simp [hr.ne']
  rw [hrad] at hn
  have hfar : 2*r<length (c (C.owner i)) := by nlinarith
  have hh:=SignedAngle.dot_pos_of_common_disk (by positivity : 0≤2*r) hfar
    (by simpa only [sqDist_swap] using hd)
  have he : dot (c (C.owner i)) (c p)=dot (c p) (c (C.owner i)) := by
    dsimp [dot]; ring
  rwa [he]

theorem boundary_neighbors_turn_add {n : ℕ} {c : Fin n→Point} {R r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hR : R<1/2)
    (hc : covers n c r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (a b d : Fin n)
    (ha : VoronoiAdjacent c (C.owner i) a)
    (hb : VoronoiAdjacent c (C.owner i) b)
    (hd : VoronoiAdjacent c (C.owner i) d) :
    SignedAngle.turn (c a) (c b)+SignedAngle.turn (c b) (c d)=
      SignedAngle.turn (c a) (c d) :=
  SignedAngle.turn_add_of_halfPlane
    (boundary_neighbor_dot_pos C h hR hc hr hbound i ha)
    (boundary_neighbor_dot_pos C h hR hc hr hbound i hb)
    (boundary_neighbor_dot_pos C h hR hc hr hbound i hd)

theorem boundary_neighbors_turn_G {n : ℕ} {c : Fin n→Point} {R r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hR : R<1/2)
    (hc : covers n c r) (hr : 0<r) (hbound : 17*r^2≤1)
    (i : Fin C.count) (a b d : Fin n)
    (ha : VoronoiAdjacent c (C.owner i) a)
    (hb : VoronoiAdjacent c (C.owner i) b)
    (hd : VoronoiAdjacent c (C.owner i) d) :
    SignedAngle.turn (c a) (c b)+SignedAngle.turn (c b) (c d)≤G r (C.arcShare i) := by
  rw [boundary_neighbors_turn_add C h hR hc hr hbound i a b d ha hb hd]
  have hh:=le_abs_self (SignedAngle.turn (c a) (c d))
  rw [SignedAngle.abs_turn] at hh
  exact hh.trans (boundary_neighbors_G C h hR hc hr hbound i a d ha hd)


end
end DiskCovering.SupportCapacityGeometry
