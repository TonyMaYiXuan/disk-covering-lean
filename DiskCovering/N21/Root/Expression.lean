module

public import DiskCovering.Exact.Root.PolynomialExpr

@[expose] public section

/-! Compatibility aliases for the shared rational polynomial expression provider. -/

namespace DiskCovering.N21.Root

export Exact.Root.PolynomialExpr (Expr)

namespace Expr

export Exact.Root.PolynomialExpr.Expr (const var add neg mul eval partialDerivative sq eval_cast)

end Expr
end DiskCovering.N21.Root
