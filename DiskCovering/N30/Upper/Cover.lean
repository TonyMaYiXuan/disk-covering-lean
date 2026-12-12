module

public import DiskCovering.N30.Root.Comparison
meta import DiskCovering.N30.Root.Comparison
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Configuration
import DiskCovering.N30.Upper.Atlas.Exact
meta import DiskCovering.N30.Configuration
meta import DiskCovering.N30.Upper.Atlas.Exact

@[expose] public section

namespace DiskCovering.N30

namespace Upper
open Root (radius radius_pos)
open Geometry.Basic (InTriangle)
open Atlas

private theorem face_partition : ∀ i : Fin 42,
    (∃ k : Fin 24, positiveFace k = i) ∨ (∃ k : Fin 8, slackFaceIndex k = i) ∨
      (∃ k : Fin 10, missingFace k = i) := by native_decide

private theorem site_triangle_covered (i : Fin 42) {p : Point}
    (hp : InTriangle (centers (siteFaces i).a) (centers (siteFaces i).b)
      (centers (siteFaces i).c) p) : ∃ j : Fin 30, sqDist p (centers j) ≤ radius^2 := by
  rcases face_partition i with ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact positive_triangle_covered k hp
  · exact slack_triangle_covered k hp
  · exact missing_triangle_covered k hp

private theorem in_domain {p : Point} (hp : inUnitDisk p) : Mem domain p := by
  have h : p.1^2 + p.2^2 ≤ 1 := by simpa [inUnitDisk,sqDist] using hp
  have hx : p.1^2 ≤ 1 := by linarith only [h,sq_nonneg p.2]
  have hy : p.2^2 ≤ 1 := by linarith only [h,sq_nonneg p.1]
  have hx' := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hx)
  have hy' := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hy)
  simpa only [Mem,domain,Exact.Interval.Contains,Rat.cast_neg,Rat.cast_one] using And.intro hx' hy'

end Upper

open Root (radius radius_pos)
open Upper Upper.Atlas in
/-- Every point of the closed unit disk is in one of the 42 covered original
site triangles or in a verified single-site or two-site boundary region. -/
public theorem covers_optimal : covers 30 centers radius := by
  refine ⟨radius_pos.le, ?_⟩
  intro p hp
  rcases atlas.sound domain accepted hp (in_domain hp) with ⟨i, h⟩ | h
  · exact site_triangle_covered i h
  · exact h

theorem optimalRadius_30_upper : optimalRadius 30 ≤ radius :=
  csInf_le (feasible_bddBelow 30) (show feasible 30 radius from ⟨centers, covers_optimal⟩)

end DiskCovering.N30
