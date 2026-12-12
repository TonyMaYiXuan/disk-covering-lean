module

public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Reciprocal intervals for an input with a positive lower endpoint. -/

namespace DiskCovering.Exact.Interval

def positiveInvBounds (a : Bounds) : Bounds := ⟨a.hi⁻¹, a.lo⁻¹⟩

theorem positiveInvBounds_contains {a : Bounds} {x : ℝ}
    (ha : 0 < a.lo) (hx : Contains a x) :
    Contains (positiveInvBounds a) x⁻¹ :=
  inv ⟨Or.inl ha, le_rfl, le_rfl⟩ hx

end DiskCovering.Exact.Interval
