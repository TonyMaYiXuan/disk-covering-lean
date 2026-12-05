module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! One closed rational difference constraint on cyclic phases. -/
namespace DiskCovering.PhaseDifference

structure Difference (n : ℕ) where
  left : Fin n
  right : Fin n
  upper : ℚ
  deriving DecidableEq, Repr

namespace Difference

def Holds {n : ℕ} (c : Difference n) (θ : Fin n → ℝ) : Prop :=
  θ c.right - θ c.left ≤ (c.upper : ℝ)

end Difference
end DiskCovering.PhaseDifference
