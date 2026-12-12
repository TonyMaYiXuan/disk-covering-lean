module

public import DiskCovering.N6.Lower.Classification.Fan.LowerBoundConditional
public import DiskCovering.N6.Lower.Classification.Fan.Convexity

@[expose] public section

/-! The actual finite gates close the fan lower bound. -/

namespace DiskCovering.N6.Lower.Classification.Fan.LowerBound
open Root (radius)
open DiskCovering.Energy.Harmonic (targetVarianceGap)

open Geometry.SixDisk
open scoped BigOperators
open DiskCovering.N6.Lower.Classification.Fan.FourierData DiskCovering.N6.Lower.Classification.Fan.FiniteCertificate
noncomputable section

theorem target_variance_nonneg (η : Fin 7 → ℝ)
    (hcycle : η 6 = η 0+2*Real.pi) (hzero : η 0 = 0)
    (hsharp : ∀ i, DiskCovering.N6.Lower.Classification.Fan.AngleSimplex.gap η i ≤ 2*Real.arcsin radius) :
    0 ≤ targetVarianceGap edges DiskCovering.N6.Lower.Classification.Fan.Stress.weight
      (DiskCovering.N6.Lower.Classification.Fan.Fourier.net (fun i => η i.castSucc)) radius (3/16) :=
  target_variance_nonneg_of matrix_checks η hcycle hzero hsharp

theorem fan_radius_le {σ : ℝ} (M : FanRods radius σ) : radius ≤ σ :=
  fan_radius_le_of matrix_checks rod_checks M

end
end DiskCovering.N6.Lower.Classification.Fan.LowerBound
