module

public import DiskCovering.N23.Upper.Incidence
public import DiskCovering.N23.Upper.InactiveBounds
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

namespace DiskCovering.N23.Upper
open Root (U actualPoint boundary outerOrder pointAt_boundary pointAt_center radius_lt_U radius_pos upperRadiusQ)
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
open Geometry.Circle (CircularCap)
open Geometry.Rod.MeshCertificate

theorem actual_center (i : Fin 23) : actualPoint i.val = centers i :=
  pointAt_center Root.exactRoot i

theorem actual_boundary (i : Fin 15) : actualPoint (46+i.val) = boundary i :=
  pointAt_boundary Root.exactRoot i

theorem center_triangle_covered (a b c : Fin 23) (q p : Point)
    (hp : (Geometry.Rod.MeshCertificate.Face.mk a.val b.val c.val).Contains actualPoint p)
    (ha : sqDist q (centers a) ≤ radius^2)
    (hb : sqDist q (centers b) ≤ radius^2)
    (hc : sqDist q (centers c) ≤ radius^2) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  change InTriangle (actualPoint a.val) (actualPoint b.val) (actualPoint c.val) p at hp
  rw [actual_center,actual_center,actual_center] at hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have hbound : ∀ i : Fin 3, sqDist q (![centers a,centers b,centers c] i) ≤ radius^2 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨i,_,hi⟩ := common_witness_covers Finset.univ w
    ![centers a,centers b,centers c] q p radius
    (fun i _ => hw i) (by simpa using hs) (by simpa using hx) (by simpa using hy)
    (fun i _ => hbound i)
  refine ⟨![a,b,c] i,?_⟩
  fin_cases i <;> simpa using hi

theorem switching_face_covered (i : Fin 15) (p : Point)
    (hp : (Geometry.Rod.MeshCertificate.Face.mk (outerOrder i).val (46+i.val)
      (outerOrder (nextIndex i)).val).normalize.Contains actualPoint p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (actualPoint (outerOrder i).val) (actualPoint (46+i.val))
    (actualPoint (outerOrder (nextIndex i)).val) p at hp
  rw [actual_center,actual_boundary,actual_center] at hp
  have hp' : InTriangle (centers (outerOrder i))
      (centers (outerOrder (nextIndex i))) (boundary i) p :=
    triangle_reverse.mp (triangle_cycle.mp hp)
  obtain h | h := Geometry.Basic.switching_triangle_covered
    (boundary_owner_contact i).le (boundary_next_owner_contact i).le hp'
  · exact ⟨outerOrder i,h⟩
  · exact ⟨outerOrder (nextIndex i),h⟩

theorem owner_face_covered (i : Fin 15) (p : Point)
    (hp : (Geometry.Rod.MeshCertificate.Face.mk (46+i.val) (46+(nextIndex i).val)
      (outerOrder (nextIndex i)).val).normalize.Contains actualPoint p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  rw [Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  change InTriangle (actualPoint (46+i.val)) (actualPoint (46+(nextIndex i).val))
    (actualPoint (outerOrder (nextIndex i)).val) p at hp
  rw [actual_boundary,actual_boundary,actual_center] at hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have hbound : ∀ k : Fin 3,
      sqDist (![boundary i,boundary (nextIndex i),centers (outerOrder (nextIndex i))] k)
        (centers (outerOrder (nextIndex i))) ≤ radius^2 := by
    intro k
    fin_cases k
    · exact (boundary_next_owner_contact i).le
    · exact (boundary_owner_contact (nextIndex i)).le
    · simpa [sqDist] using sq_nonneg radius
  refine ⟨outerOrder (nextIndex i),?_⟩
  exact disk_contains_barycentric w
    ![boundary i,boundary (nextIndex i),centers (outerOrder (nextIndex i))]
    p (centers (outerOrder (nextIndex i))) radius hw hs hx hy hbound

theorem radius_sq_lt_one : radius^2 < 1 := by
  have hp := radius_pos
  have hu := radius_lt_U
  have hU : U < 1 := by norm_num [U,upperRadiusQ]
  nlinarith

theorem cap_covered (i : Fin 15) (p : Point)
    (hp : CircularCap (boundary i) (boundary (nextIndex i)) p) :
    ∃ j, sqDist p (centers j) ≤ radius^2 := by
  exact ⟨outerOrder (nextIndex i), Geometry.Circle.CircularCap.distance_le
    (boundary_unit i) (boundary_unit (nextIndex i)) radius_sq_lt_one
    (boundary_next_owner_contact i).le (boundary_owner_contact (nextIndex i)).le hp⟩

end DiskCovering.N23.Upper
