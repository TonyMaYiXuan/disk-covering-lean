module

public import DiskCovering.N28.Lower.Classification.OwnerArea
public import DiskCovering.N28.Lower.Classification.OwnerConvexity

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.OwnerArea

open Energy.SupportCapacity DiskCovering.N28.Lower.Classification.OwnerConvexity

/-- The checker encloses the inward radius in units of the working radius.
This identity transfers the enclosed area difference to the continuous
radial profile used in the Jensen bound. -/
theorem gap_eq (r a b f : ℚ) (hr : 0 < r) :
    gap r a b f =
      (b : ℝ) * areaTerm (r : ℝ) (a : ℝ) - (f : ℝ) * Real.sqrt 3 := by
  have hpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let t := Real.pi * (a : ℝ)
  have factor : 1 - (1/(r:ℝ))^2 * Real.sin t^2 =
      ((r:ℝ)^2 - Real.sin t^2)/(r:ℝ)^2 := by
    field_simp [hpos.ne']
  simp only [OwnerArea.gap, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
    areaTerm, radialT, outerRadius, radialRoot]
  change _ * ((1/(r:ℝ))*Real.cos t - Real.sqrt (1-(1/(r:ℝ))^2*Real.sin t^2))^2 *
      Real.sin (Real.pi*(2*(a:ℝ))) - _ =
    _ * (((Real.cos t - Real.sqrt ((r:ℝ)^2 - Real.sin t^2))/(r:ℝ))^2 *
      Real.sin (2*Real.pi*(a:ℝ))) - _
  rw [factor, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hpos.le,
    show Real.pi * (2 * (a:ℝ)) = 2 * Real.pi * (a:ℝ) by ring]
  ring

end DiskCovering.N28.Lower.Classification.OwnerArea
