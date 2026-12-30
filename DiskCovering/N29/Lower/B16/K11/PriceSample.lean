module

public import DiskCovering.N29.Lower.B16.K11.PolynomialCheck
meta import DiskCovering.N29.Lower.B16.K11.PolynomialCheck

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
theorem first_cubic : (polynomial 287).isSome = true ∧ Signed.checkFast 287 = true := by native_decide
theorem original_quadratic : (polynomial 3779).isSome = true ∧ Signed.checkFast 3779 = true := by native_decide

theorem remainder (i : Id) (no : (polynomial i).isSome = true → Signed.checkFast i = false) : i ≠ 287 ∧ i ≠ 3779 := by
  constructor
  · rintro rfl; have h := no first_cubic.1; rw [first_cubic.2] at h; contradiction
  · rintro rfl; have h := no original_quadratic.1; rw [original_quadratic.2] at h; contradiction
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price
