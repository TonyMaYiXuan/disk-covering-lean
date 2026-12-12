module

public import DiskCovering.N4.Root.ExactRoot
public import DiskCovering.Proof.StrictCompetitor
import DiskCovering.Geometry.Basic.RegularPolygonLower

namespace DiskCovering.N4.Lower
open DiskCovering.N4.Root (radius radius_sq)
open DiskCovering.Proof (NoStrictCover)
open Geometry.Basic (sqNorm)

private noncomputable def testVertices : Fin 4 → Point :=
  ![(radius, radius), (-radius, radius), (-radius, -radius), (radius, -radius)]

/-- The boundary polygon excludes every smaller covering radius. -/
public theorem no_strict_cover : NoStrictCover 4 radius := by
  intro c r hc hlt
  refine Geometry.Basic.RegularPolygonLower.not_covers_of_polygon hc hlt (a := radius) ?_ testVertices ?_ ?_ ?_
  · rw [radius_sq]
    norm_num
  · intro i
    fin_cases i <;> norm_num [testVertices, sqNorm, radius_sq]
  · have hr : 0 ≤ radius := by unfold radius; positivity
    intro i
    fin_cases i <;> simp [testVertices] <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals norm_num [testVertices, sqDist]; nlinarith only [radius_sq]

end DiskCovering.N4.Lower
