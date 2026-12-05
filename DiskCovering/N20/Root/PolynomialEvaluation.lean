module

public import DiskCovering.N20.Root.PolynomialEquations
public import DiskCovering.N20.Root.Quadratic

@[expose] public section

namespace DiskCovering.N20.Root.PolynomialData

/-- The checker's vector evaluator is the actual geometric equation system. -/
theorem evaluate_eq_equations (z : Vector) :
    Quadratic.evaluate polynomials z = equations z :=
  polynomials_eq_equations z

end DiskCovering.N20.Root.PolynomialData
