module

public import DiskCovering.N3.Root.ExactRoot
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.Geometry.Basic.RegularPolygonLower

namespace DiskCovering.N3.Lower
open DiskCovering.N3.Root (radius radius_sq sqrt_three_sq)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (sqNorm)

private noncomputable def testVertices : Fin 3 → Point :=
  ![(1 / 2, Real.sqrt 3 / 2), (-1, 0), (1 / 2, -Real.sqrt 3 / 2)]

/-- The boundary polygon excludes every smaller covering radius. -/
public theorem no_strict_cover : NoStrictCover 3 radius := by
  intro c r hc hlt
  refine Geometry.Basic.RegularPolygonLower.not_covers_of_polygon hc hlt (a := 1 / 2) ?_ testVertices ?_ ?_ ?_
  · rw [radius_sq]
    norm_num
  · intro i
    fin_cases i <;> norm_num [testVertices, sqNorm] <;> nlinarith only [sqrt_three_sq]
  · intro i
    fin_cases i <;> norm_num [testVertices]
  · intro i j hij
    rw [radius_sq]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals norm_num [testVertices, sqDist]; nlinarith only [sqrt_three_sq]

end DiskCovering.N3.Lower
