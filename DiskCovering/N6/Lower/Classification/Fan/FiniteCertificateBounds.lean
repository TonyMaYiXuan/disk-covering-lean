module

public import DiskCovering.N6.Lower.Classification.Fan.FiniteCertificatePolynomials

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
open scoped BigOperators Matrix
open DiskCovering.Exact.Interval DiskCovering.N6.Lower.Classification.Fan.FiniteIntervals DiskCovering.N6.Lower.Classification.Fan.FourierData

noncomputable section

theorem lower_sound (m : Mode) (t : Tuple) : (lower m t : ℝ) ≤
    (-DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m)*DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar (vertex m) (center m) (R m) t-
      |-DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficient m| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error (center m) (R m) := by
  have hround := roundDown_le
    ((mulBounds (negBounds (coefficientBox m)) (polarBounds m t)).lo-
      absUpper (coefficientBox m)*errorUpper m)
  have hp := (mulBounds_contains (negBounds_contains (DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficientBox_contains m))
    (polarBounds_contains m t)).1
  have hc := absUpper_sound (DiskCovering.N6.Lower.Classification.Fan.Fourier.coefficientBox_contains m)
  have he := errorUpper_sound m
  have herr : 0 ≤ DiskCovering.Energy.Analytic.TrigonometricQuartic.error (center m) (R m) := by
    unfold DiskCovering.Energy.Analytic.TrigonometricQuartic.error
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
    DiskCovering.N6.Lower.Classification.Fan.Fourier.rodCoefficient e k * DiskCovering.Energy.Simplex.QuarticSimplex.cosinePolar
      (vertex (pairToMode k)) (center (pairToMode k)) (R (pairToMode k)) t+
      |DiskCovering.N6.Lower.Classification.Fan.Fourier.rodCoefficient e k| * DiskCovering.Energy.Analytic.TrigonometricQuartic.error
        (center (pairToMode k)) (R (pairToMode k)) ≤ (rodUpper e k t : ℝ) := by
  have hp := (mulBounds_contains (DiskCovering.N6.Lower.Classification.Fan.Fourier.rodBox_contains e k)
    (polarBounds_contains (pairToMode k) t)).2
  have hc := absUpper_sound (DiskCovering.N6.Lower.Classification.Fan.Fourier.rodBox_contains e k)
  have he := errorUpper_sound (pairToMode k)
  have herr : 0 ≤ DiskCovering.Energy.Analytic.TrigonometricQuartic.error (center (pairToMode k)) (R (pairToMode k)) := by
    unfold DiskCovering.Energy.Analytic.TrigonometricQuartic.error
    have hr : (0 : ℝ) ≤ R (pairToMode k) := by exact_mod_cast R_nonneg (pairToMode k)
    positivity
  have hmul := mul_le_mul hc he herr (by exact_mod_cast absUpper_nonneg (rodBox e k))
  dsimp only [rodUpper]
  push_cast
  linarith

end
end DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
