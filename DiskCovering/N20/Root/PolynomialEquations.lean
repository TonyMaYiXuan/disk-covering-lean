module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.N20.Root.PolynomialData
public import DiskCovering.N20.Root.PolynomialModel

meta import DiskCovering.Basic
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.N20.Root.Input
meta import DiskCovering.N20.Root.PolynomialCoefficients
meta import DiskCovering.N20.Root.PolynomialData
meta import DiskCovering.N20.Root.PolynomialModel
meta import DiskCovering.N20.Root.Quadratic
meta import DiskCovering.N20.Root.QuadraticInput
meta import DiskCovering.N20.Root.System

@[expose] public section

/-! The actual sparse table is checked against the same geometric system
at every original row index. -/
namespace DiskCovering.N20.Root.PolynomialData

open Quadratic
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkRow (i : Index) : Bool :=
  (polynomials i).checkCoefficients (PolynomialModel.row i)

private theorem Block000 : FiniteRangeCheck.check checkRow 0 25 = true := by native_decide
private theorem Block001 : FiniteRangeCheck.check checkRow 25 25 = true := by native_decide
private theorem Block002 : FiniteRangeCheck.check checkRow 50 25 = true := by native_decide
private theorem Block003 : FiniteRangeCheck.check checkRow 75 25 = true := by native_decide
private theorem Block004 : FiniteRangeCheck.check checkRow 100 25 = true := by native_decide
private theorem Block005 : FiniteRangeCheck.check checkRow 125 25 = true := by native_decide
private theorem Block006 : FiniteRangeCheck.check checkRow 150 25 = true := by native_decide
private theorem Block007 : FiniteRangeCheck.check checkRow 175 25 = true := by native_decide

private theorem block_checked (block : Fin 8) :
    FiniteRangeCheck.check checkRow (block.val * 25) 25 = true := by
  fin_cases block
  · exact Block000
  · exact Block001
  · exact Block002
  · exact Block003
  · exact Block004
  · exact Block005
  · exact Block006
  · exact Block007

theorem actual_check (i : Index) : checkRow i = true :=
  FiniteRangeCheck.all_of_blocks checkRow 25 8 (by decide) (by decide) block_checked i

theorem polynomials_eq_equations (z : Vector) :
    (fun i : Index => (polynomials i).eval z) = equations z := by
  funext i
  exact ((polynomials i).eval_eq_of_checked (PolynomialModel.row i) z (actual_check i)).trans
    (PolynomialModel.row_eval i z)

end DiskCovering.N20.Root.PolynomialData
