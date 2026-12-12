module

public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

/-! Computable matrix definitions for an oriented anchor area with an
additional cycle-chord price.  The continuous identities and all geometric
soundness proofs live in `ConvexWindingArea`; matrix checkers only need this
module.  `debit` is the conductance subtracted on each directed cycle edge.
It is `scale * c / 4` when the geometric quantity is `A + c/4 * sum |dq|^2`.
The definitions also allow a larger rational debit for outward rounding. -/

namespace DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix

variable {b : ℕ}

/-- Symmetric conductances of the directed cycle, retaining multiplicities.
No injectivity or nonzero-edge premise on `next` is needed. -/
def cycleConductance (next : Fin b → Fin b) (debit : ℚ)
    (i j : Fin b) : ℚ :=
  (if next i = j then debit else 0) + (if next j = i then debit else 0)

/-- Subtracting these cycle conductances subtracts the cycle Laplacian
from the real diagonal blocks of the area matrix. -/
def debitedResponse (next : Fin b → Fin b) (debit : ℚ)
    (W : Fin b → Fin b → ℚ) : Fin b → Fin b → ℚ :=
  fun i j => W i j - cycleConductance next debit i j

/-- Realification of `L(W) + diag(price) - scale*H - debit*L(cycle)`.
For `debit = scale*c/4`, it bounds `scale * (A + c/4 * sum |dq|^2)`. -/
def responseMatrix (next : Fin b → Fin b) (scale debit : ℚ)
    (W : Fin b → Fin b → ℚ) (price : Fin b → ℚ) :
    Fin (b + b) → Fin (b + b) → ℚ :=
  Energy.Analytic.CircleAnchorArea.responseMatrix next scale (debitedResponse next debit W) price

end DiskCovering.N23.Lower.Geometry.ConvexWindingMatrix
