module

public import DiskCovering.N6.Lower.Fan.LowerBoundConditional
public import DiskCovering.N6.Lower.Fan.Convexity

@[expose] public section

/-! The actual finite gates close the fan lower bound. -/

namespace DiskCovering.N6.Lower.Fan.LowerBound

open DiskCovering.SixDisk
open scoped BigOperators
open FourierData FiniteCertificate
noncomputable section

theorem target_variance_nonneg (η : Fin 7 → ℝ)
    (hcycle : η 6 = η 0+2*Real.pi) (hzero : η 0 = 0)
    (hsharp : ∀ i, AngleSimplex.gap η i ≤ 2*Real.arcsin radius) :
    0 ≤ targetVarianceGap edges Stress.weight
      (Fourier.net (fun i => η i.castSucc)) radius (3/16) :=
  target_variance_nonneg_of matrix_checks η hcycle hzero hsharp

theorem fan_radius_le {σ : ℝ} (M : FanRods radius σ) : radius ≤ σ :=
  fan_radius_le_of matrix_checks rod_checks M

end
end DiskCovering.N6.Lower.Fan.LowerBound
