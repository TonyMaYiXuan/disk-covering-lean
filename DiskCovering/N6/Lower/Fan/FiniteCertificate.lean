module

public import DiskCovering.N6.Lower.Fan.FiniteCertificateSemantics
public import DiskCovering.N6.Lower.Fan.FiniteMatrixCheck
public import DiskCovering.N6.Lower.Fan.FiniteRodCheck

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Interval FiniteIntervals FourierData

/-- The checked representatives give a matrix bound for every ordered tuple. -/
theorem matrix_checks : ∀ t : Tuple,
    GramDomination.check (matrix t) (certificate t)=true := by
  have h : ∀ t : Tuple, matrixCheck t=true := cached_matrix_all
  intro t
  simpa only [matrixCheck_eq] using h t

/-- The complete scalar gate for every actual harmonic rod. -/
theorem rod_checks : ∀ (t : Tuple) (e : Edge),
    (∑ k : PairMode, rodUpper e k t) ≤ (169/100 : ℚ)*StressCircuit.b3.lo := by
  have h : ∀ t : Tuple, rodCheck t=true := cached_rod_all
  intro t
  apply of_decide_eq_true
  simpa only [rodCheck_eq] using h t

theorem finite_matrix_lower (t : Tuple) (h : Direction → ℝ) :
    (gamma : ℝ)*(∑ i, h i^2) ≤
      -2*(kappa : ℝ)*(-h 0)*(h 3-h 4)+
        ∑ m : Mode, (lower m t : ℝ)*(∑ i, (freq m i : ℝ)*h i)^2 :=
  finite_matrix_lower_of matrix_checks t h

end DiskCovering.N6.Lower.Fan.FiniteCertificate
