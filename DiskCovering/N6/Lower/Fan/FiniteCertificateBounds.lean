module

public import DiskCovering.N6.Lower.Fan.FiniteCertificatePolynomials

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Interval FiniteIntervals FourierData

noncomputable section

theorem lower_sound (m : Mode) (t : Tuple) : (lower m t : ℝ) ≤
    (-Fourier.coefficient m)*QuarticSimplex.cosinePolar (vertex m) (center m) (R m) t-
      |-Fourier.coefficient m| * TrigonometricQuartic.error (center m) (R m) := by
  have hround := roundDown_le
    ((mulBounds (negBounds (coefficientBox m)) (polarBounds m t)).lo-
      absUpper (coefficientBox m)*errorUpper m)
  have hp := (mulBounds_contains (negBounds_contains (Fourier.coefficientBox_contains m))
    (polarBounds_contains m t)).1
  have hc := absUpper_sound (Fourier.coefficientBox_contains m)
  have he := errorUpper_sound m
  have herr : 0 ≤ TrigonometricQuartic.error (center m) (R m) := by
    unfold TrigonometricQuartic.error
    have hr : (0 : ℝ) ≤ R m := by exact_mod_cast R_nonneg m
    positivity
  have hmul := mul_le_mul hc he herr (by exact_mod_cast absUpper_nonneg (coefficientBox m))
  have hR : (lower m t : ℝ) ≤
      ((mulBounds (negBounds (coefficientBox m)) (polarBounds m t)).lo : ℝ)-
        (absUpper (coefficientBox m) : ℝ)*(errorUpper m : ℝ) := by
    exact_mod_cast hround
  rw [abs_neg]
  linarith

theorem rodUpper_sound (e : Edge) (k : PairMode) (t : Tuple) :
    Fourier.rodCoefficient e k * QuarticSimplex.cosinePolar
      (vertex (pairToMode k)) (center (pairToMode k)) (R (pairToMode k)) t+
      |Fourier.rodCoefficient e k| * TrigonometricQuartic.error
        (center (pairToMode k)) (R (pairToMode k)) ≤ (rodUpper e k t : ℝ) := by
  have hp := (mulBounds_contains (Fourier.rodBox_contains e k)
    (polarBounds_contains (pairToMode k) t)).2
  have hc := absUpper_sound (Fourier.rodBox_contains e k)
  have he := errorUpper_sound (pairToMode k)
  have herr : 0 ≤ TrigonometricQuartic.error (center (pairToMode k)) (R (pairToMode k)) := by
    unfold TrigonometricQuartic.error
    have hr : (0 : ℝ) ≤ R (pairToMode k) := by exact_mod_cast R_nonneg (pairToMode k)
    positivity
  have hmul := mul_le_mul hc he herr (by exact_mod_cast absUpper_nonneg (rodBox e k))
  dsimp only [rodUpper]
  push_cast
  linarith

end
end DiskCovering.N6.Lower.Fan.FiniteCertificate
