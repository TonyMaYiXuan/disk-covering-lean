module

public import DiskCovering.N11.Root.ExactRoot
public import DiskCovering.Exact.Root.PolynomialModel

@[expose] public section

namespace DiskCovering.N11
noncomputable section

open IntervalHorner

/-- Import adapter only: the covering target remains `radius`. -/
def inverseRadius : ℝ := 1/radius

theorem inverseRadius_positive : 0 < inverseRadius := one_div_pos.mpr radius_positive

theorem inverse_radius_equation : eval inverseRadiusCoeffs inverseRadius = 0 := by
  rw [inverse_coefficients]
  exact reciprocal_root radiusCoeffs radius_positive.ne' radius_equation


end
end DiskCovering.N11
