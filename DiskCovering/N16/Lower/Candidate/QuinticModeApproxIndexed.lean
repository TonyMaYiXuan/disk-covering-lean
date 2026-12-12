module

public import DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Candidate.QuinticCoefficientFast
open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerInput
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticFourierBinding
open DiskCovering.N16.Lower.Candidate.QuinticPhaseSemantics
open DiskCovering.N16.Lower.Candidate.QuinticFourierScale
open DiskCovering.N16.Lower.Candidate.QuinticIndexedFourier

abbrev ModeIndex := Fin 2278

def indexedCoefficient (m : ModeIndex) : ℚ :=
  (7/10 : ℚ) * (pairGrouped m : ℚ) / (scaleInt : ℚ)^3 +
    (3/20 : ℚ) /
        ((DiskCovering.N16.Lower.Candidate.IntegerInput.target : ℚ) / (scaleInt : ℚ)) *
      (foldSum quarticContributions m.val : ℚ) / (scaleInt : ℚ)^5

theorem indexedCoefficient_eq_fast (m : ModeIndex) :
    indexedCoefficient m = fastCoefficient m := by
  unfold indexedCoefficient
  rw [← fast_coefficient_indexed m]

theorem mode_coefficient_approx_indexed (m : ModeIndex) :
    |((modes m).u : ℝ) / (modeCoefficientScale : ℝ) +
        indexedCoefficient m * (modeParitySign m : ℝ) *
          Real.cos (modePhase m)| ≤
      (modeCoefficientError : ℝ) +
        |indexedCoefficient m| * (Exact.Interval.RationalTrig.radianError : ℝ) ∧
    |((modes m).v : ℝ) / (modeCoefficientScale : ℝ) -
        indexedCoefficient m * (modeParitySign m : ℝ) *
          Real.sin (modePhase m)| ≤
      (modeCoefficientError : ℝ) +
        |indexedCoefficient m| * (Exact.Interval.RationalTrig.radianError : ℝ) := by
  rw [indexedCoefficient_eq_fast]
  exact mode_coefficient_approx m

end DiskCovering.N16.Lower.Candidate.QuinticModeApproxIndexed
