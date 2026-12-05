module

public import DiskCovering.Exact.Root.PolynomialExpr

@[expose] public section

/-! Compatibility aliases for the shared rational polynomial expression provider. -/

namespace DiskCovering.N21.Root

export DiskCovering.PolynomialExpr (Expr)

namespace Expr

export DiskCovering.PolynomialExpr.Expr (
  const
  var
  add
  neg
  mul
  eval
  partialDerivative
  sq
  eval_cast
)

end Expr
end DiskCovering.N21.Root
