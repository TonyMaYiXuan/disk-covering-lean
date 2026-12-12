module

public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

/-! Horner bounds with interval coefficients.  Each coefficient can retain
the same additional real parameters throughout a branch. -/
namespace DiskCovering.Exact.Interval.IntervalPolynomial


def evaluate (coefficients : List ℝ) (x : ℝ) : ℝ :=
  coefficients.foldr (fun c rest => c + x * rest) 0
def enclose (coefficients : List Bounds) (x : Bounds) : Bounds :=
  coefficients.foldr (fun c rest => addBounds c (mulBounds x rest)) (pointBounds 0)

theorem enclose_sound {coefficients : List Bounds} {actual : List ℝ}
    (hcoefficients : List.Forall₂ Contains coefficients actual)
    {x : ℝ} {box : Bounds} (hx : Contains box x) :
    Contains (enclose coefficients box) (evaluate actual x) := by
  induction hcoefficients with
  | nil => simpa only [enclose, evaluate, List.foldr_nil, Rat.cast_zero] using
      pointBounds_contains 0
  | @cons a value as values ha hrest ih =>
      exact addBounds_contains ha (mulBounds_contains hx ih)

def positiveInverse (a : Bounds) : Bounds := ⟨a.hi⁻¹, a.lo⁻¹⟩

theorem positiveInverse_sound {a : Bounds} {x : ℝ}
    (ha : 0 < a.lo) (hx : Contains a x) : Contains (positiveInverse a) x⁻¹ :=
  DiskCovering.Exact.Interval.inv ⟨Or.inl ha, le_rfl, le_rfl⟩ hx

theorem scale_left_sound {a : Bounds} {x : ℝ} (hx : Contains a x) (q : ℚ) :
    Contains (scaleBounds a q) ((q : ℝ) * x) := by
  simpa only [mul_comm] using scaleBounds_contains hx q

end DiskCovering.Exact.Interval.IntervalPolynomial
