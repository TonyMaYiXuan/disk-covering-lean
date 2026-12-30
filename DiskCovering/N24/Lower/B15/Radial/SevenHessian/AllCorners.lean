module

public import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Indices
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block000
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block001
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block002
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block003
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block004
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block005
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block006
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block007
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block008
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block009
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block010
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block011
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block012
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block013
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block014
import DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners.Block015

/-! Certified nonnegativity of the seven-variable radial Hessian across all
sixteen radial-corner blocks. This is an independent certified result retained
alongside (not consumed by) `optimalRadius_24`. -/

namespace DiskCovering.N24.Lower.B15.Radial.SevenHessian
open DiskCovering.N24.Lower.B15.Radial.SevenHessian.Corners (cornerBlock000 cornerBlock001 cornerBlock002 cornerBlock003 cornerBlock004 cornerBlock005 cornerBlock006 cornerBlock007 cornerBlock008 cornerBlock009 cornerBlock010 cornerBlock011 cornerBlock012 cornerBlock013 cornerBlock014 cornerBlock015)

private theorem checked_block (block : Fin 16) : cornerBlockCheck block = true := by
  fin_cases block
  · exact cornerBlock000
  · exact cornerBlock001
  · exact cornerBlock002
  · exact cornerBlock003
  · exact cornerBlock004
  · exact cornerBlock005
  · exact cornerBlock006
  · exact cornerBlock007
  · exact cornerBlock008
  · exact cornerBlock009
  · exact cornerBlock010
  · exact cornerBlock011
  · exact cornerBlock012
  · exact cornerBlock013
  · exact cornerBlock014
  · exact cornerBlock015

/-- The sixteen computed blocks cover all radial corners and all sorted angular tuples. -/
public theorem all_checked (c : Corner) (v : Index) : check c v = true := by
  exact all_of_rows (corner_rows c (corner_of_blocks checked_block c)) v

public theorem all_sound (c : Corner) (v : Index) (x : Axis → ℝ) :
    0 ≤ ∑ i, ∑ j, (matrix c v i j : ℝ) * x i * x j :=
  check_sound c v (all_checked c v) x

end DiskCovering.N24.Lower.B15.Radial.SevenHessian
