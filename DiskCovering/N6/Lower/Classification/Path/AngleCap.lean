module

public import DiskCovering.N6.Root.Actual
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import DiskCovering.N6.Root.Actual
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section
/-! A strict rational bound on twice the actual angular half-width.  The
one finite sine check is bound to the common exact Taylor checker; the
actual radius is bound to its original unique root box. -/

namespace DiskCovering.N6.Lower.Classification.Path
open Root (boxRadius exactRoot_mem rCenter radius)

noncomputable section

private theorem sine_check :
    Exact.Interval.RationalTrig.checkSinRadian (59/100) (5563/10000) (5564/10000) = true := by
  native_decide

theorem radius_lt_139_250 : radius < (139/250 : ℝ) := by
  have h : (((rCenter+boxRadius : ℚ) : ℝ)) < (139/250 : ℝ) := by
    norm_num [rCenter, boxRadius]
  exact exactRoot_mem.2.2.2.2.2.trans_lt h

theorem two_arcsin_radius_lt_59_50 :
    2 * Real.arcsin radius < (59/50 : ℝ) := by
  have hr := radius_lt_139_250
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound (59/100)
    (5563/10000) (5564/10000) sine_check).1
  norm_num at hs
  have harg : (59/100 : ℝ) ∈ Set.Ioc (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> linarith [Real.pi_gt_three]
  have ha : Real.arcsin radius < (59/100 : ℝ) :=
    (Real.arcsin_lt_iff_lt_sin' harg).mpr (by linarith)
  linarith

end
end DiskCovering.N6.Lower.Classification.Path
