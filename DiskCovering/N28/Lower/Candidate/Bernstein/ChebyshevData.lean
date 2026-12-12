module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
noncomputable section

/-- Rational coefficient and power of the radius for each Taylor term. -/
def terms : ℕ → List (ℚ × ℕ)
  | 0 => [(1/1, 0), (-1/4, 2), (1/64, 4), (-1/2304, 6), (1/147456, 8), (-1/14745600, 10), (1/2123366400, 12)]
  | 1 => [(1/1, 1), (-1/8, 3), (1/192, 5), (-1/9216, 7), (1/737280, 9), (-1/88473600, 11)]
  | 2 => [(-1/4, 2), (1/48, 4), (-1/1536, 6), (1/92160, 8), (-1/8847360, 10), (1/1238630400, 12)]
  | 3 => [(-1/24, 3), (1/384, 5), (-1/15360, 7), (1/1105920, 9), (-1/123863040, 11)]
  | 4 => [(1/192, 4), (-1/3840, 6), (1/184320, 8), (-1/15482880, 10), (1/1981808640, 12)]
  | 5 => [(1/1920, 5), (-1/46080, 7), (1/2580480, 9), (-1/247726080, 11)]
  | 6 => [(-1/23040, 6), (1/645120, 8), (-1/41287680, 10), (1/4459069440, 12)]
  | 7 => [(-1/322560, 7), (1/10321920, 9), (-1/743178240, 11)]
  | 8 => [(1/5160960, 8), (-1/185794560, 10), (1/14863564800, 12)]
  | 9 => [(1/92897280, 9), (-1/3715891200, 11)]
  | 10 => [(-1/1857945600, 10), (1/81749606400, 12)]
  | 11 => [(-1/40874803200, 11)]
  | 12 => [(1/980995276800, 12)]
  | _ => []

open Exact.Interval
def coeff (R : ℝ) (k : ℕ) : ℝ := ((terms k).map fun (q,n) => R^n * (q : ℝ)).sum

def evaluateBounds (b : Bounds) : List (ℚ × ℕ) → Bounds
  | [] => pointBounds 0
  | (q,n) :: ts => addBounds (scaleBounds (nonnegativePowBounds b n) q) (evaluateBounds b ts)

def coeffB (b : Bounds) (k : ℕ) : Bounds := evaluateBounds b (terms k)

theorem coeffB_sound {b : Bounds} {R : ℝ} (hb : 0 ≤ b.lo) (hr : Contains b R)
    (k : ℕ) : Contains (coeffB b k) (coeff R k) := by
  unfold coeffB coeff
  generalize terms k = ts
  induction ts with
  | nil => simpa [evaluateBounds] using (pointBounds_contains (0 : ℚ))
  | cons x xs ih =>
    rcases x with ⟨q,n⟩
    exact addBounds_contains (scaleBounds_contains (nonnegativePowBounds_contains hb hr n) q) ih

def T (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | k+2 => 2*z*T z (k+1)-T z k

def cosTaylor (y : ℝ) := (1:ℝ)*y^0/1 + (-1:ℝ)*y^2/2 + (1:ℝ)*y^4/24 + (-1:ℝ)*y^6/720 + (1:ℝ)*y^8/40320 + (-1:ℝ)*y^10/3628800 + (1:ℝ)*y^12/479001600
def cosTail (R : ℝ) := |coeff R 4| + |coeff R 6| + |coeff R 8| + |coeff R 10| + |coeff R 12|
theorem cos_reexpand (R z : ℝ) : cosTaylor (R*z) =
    coeff R 0*T z 0 + coeff R 2*T z 2 + coeff R 4*T z 4 + coeff R 6*T z 6 + coeff R 8*T z 8 + coeff R 10*T z 10 + coeff R 12*T z 12 := by
  norm_num [cosTaylor,coeff,terms,T] ; ring

def sinTaylor (y : ℝ) := (1:ℝ)*y^1/1 + (-1:ℝ)*y^3/6 + (1:ℝ)*y^5/120 + (-1:ℝ)*y^7/5040 + (1:ℝ)*y^9/362880 + (-1:ℝ)*y^11/39916800
def sinTail (R : ℝ) := |coeff R 3| + |coeff R 5| + |coeff R 7| + |coeff R 9| + |coeff R 11|
theorem sin_reexpand (R z : ℝ) : sinTaylor (R*z) =
    coeff R 1*T z 1 + coeff R 3*T z 3 + coeff R 5*T z 5 + coeff R 7*T z 7 + coeff R 9*T z 9 + coeff R 11*T z 11 := by
  norm_num [sinTaylor,coeff,terms,T] ; ring

end
end DiskCovering.N28.Lower.Candidate.Bernstein.Chebyshev
