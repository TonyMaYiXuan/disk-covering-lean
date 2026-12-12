module

public import DiskCovering.N14.Upper.LocalCoverage

@[expose] public section

/-! Generated actual consumers for the 34 terminal triangles. Each
branch uses the same original center/anchor labels and common point. -/
namespace DiskCovering.N14.Upper
open Geometry.Basic (switching_triangle_covered)
open Root.Realization
open Geometry.Rod.MeshCertificate

theorem terminal_covers (f : Face) (hf : f ∈ Input.terminalFaces)
    (p : Point) (hp : f.Contains actualPoint p) :
    ∃ i, sqDist p (centers i) ≤ radius^2 := by
  simp only [Input.terminalFaces, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact owner_triangle_covered 1 p hp
  · exact owner_triangle_covered 2 p hp
  · exact owner_triangle_covered 3 p hp
  · exact owner_triangle_covered 4 p hp
  · exact owner_triangle_covered 6 p hp
  · exact owner_triangle_covered 7 p hp
  · exact owner_triangle_covered 8 p hp
  · exact owner_triangle_covered 9 p hp
  · exact switching_triangle_covered 0 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 0 0 1 10
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 9 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 1 0 9 10
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p (Geometry.Rod.MeshCertificate.triangle_reverse.mp (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp))
  · exact switching_triangle_covered 1 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 2 1 2 11
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 2 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 4 2 3 11
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 3 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact switching_triangle_covered 4 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 6 4 5 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact center_triangle_covered 5 3 4 11
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 5 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 8 5 6 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 6 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 9 6 7 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 7 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 11 7 8 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact switching_triangle_covered 8 p (Geometry.Rod.MeshCertificate.triangle_reverse.mp hp)
  · exact center_triangle_covered 12 8 9 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact center_triangle_covered 3 1 10 11
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p (Geometry.Rod.MeshCertificate.triangle_reverse.mp (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp))
  · exact center_triangle_covered 13 9 10 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact center_triangle_covered 7 4 11 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p (Geometry.Rod.MeshCertificate.triangle_reverse.mp (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp))
  · exact center_triangle_covered 10 6 12 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p (Geometry.Rod.MeshCertificate.triangle_reverse.mp (Geometry.Rod.MeshCertificate.triangle_cycle.mp hp))
  · exact center_triangle_covered 14 10 11 12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp
  · exact center_triangle_covered 15 10 12 13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp

end DiskCovering.N14.Upper
