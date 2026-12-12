module

public import DiskCovering.N12.Root.Radius
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
meta import DiskCovering.N12.Root.Radius
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section
/-! Exact scalar margins used by both the metric certificates and the full
angle domains.  The root here is the actual degree-37 root, not the midpoint
of the KKT box. -/

namespace DiskCovering.N12.Root

def squaredThreshold : ℚ := 814971 / 6250000
def angleCap : ℚ := 73891 / 100000
def radiusUpperRational : ℚ := 36110297 / 100000000

private def rationalHorner : List ℤ → ℚ → ℚ
  | [], _ => 0
  | a :: cs, x => a + x * rationalHorner cs x

private theorem rationalHorner_cast (cs : List ℤ) (x : ℚ) :
    (rationalHorner cs x : ℝ) = Exact.Interval.IntervalHorner.eval cs x := by
  induction cs with
  | nil => simp [rationalHorner, Exact.Interval.IntervalHorner.eval]
  | cons a cs ih => simp [rationalHorner, Exact.Interval.IntervalHorner.eval, ih]

private theorem radius_upper_sign :
    rationalHorner radiusCoeffs radiusUpperRational < 0 := by
  native_decide

theorem radius_lt_rational_upper : radius < (radiusUpperRational : ℝ) := by
  apply above_radius_of_negative
  · norm_num [radiusUpperRational, radiusLower, radiusUpper]
  · rw [← rationalHorner_cast]
    exact_mod_cast radius_upper_sign

theorem radius_sq_lt_threshold : radius ^ 2 < (814971 : ℝ) / 6250000 := by
  have hu := radius_lt_rational_upper
  have hp := radius_positive
  norm_num [radiusUpperRational] at hu
  have hs : radius ^ 2 < ((36110297 : ℝ) / 100000000)^2 := by
    nlinarith
  exact hs.trans (by norm_num)

theorem radius_sq_lt_squaredThreshold : radius ^ 2 < (squaredThreshold : ℝ) := by
  simpa [squaredThreshold] using radius_sq_lt_threshold

private theorem sin_angle_aux_lower :
    (361103 : ℝ) / 1000000 ≤ Real.sin (184727 / 500000) := by
  have h := (Exact.Interval.RationalTrig.sinRadianBounds_sound
    (184727/500000) (361103/1000000) (369454/1000000)
    (by native_decide)).1
  norm_num at h ⊢
  exact h

theorem radius_arcsin_upper : Real.arcsin radius ≤ (184727 : ℝ) / 500000 := by
  have hx : radius ∈ Set.Icc (-1) 1 :=
    ⟨by linarith [radius_positive], radius_lt_one.le⟩
  have hb : (184727/500000 : ℝ) ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  apply (Real.arcsin_le_iff_le_sin hx hb).2
  have hu := radius_lt_rational_upper
  norm_num [radiusUpperRational] at hu
  exact (show radius ≤ (361103 : ℝ)/1000000 by linarith).trans
    sin_angle_aux_lower

theorem radius_full_arc_cap :
    2 * Real.arcsin radius < (73891 : ℝ) / 100000 := by
  linarith [radius_arcsin_upper]

theorem radius_full_arc_cap' : 2 * Real.arcsin radius < (angleCap : ℝ) := by
  simpa [angleCap] using radius_full_arc_cap

theorem angleCap_positive : (0 : ℝ) < (angleCap : ℝ) := by
  norm_num [angleCap]

theorem four_angleCap_lt_pi : 4 * (angleCap : ℝ) < Real.pi := by
  norm_num [angleCap]
  linarith [Real.pi_gt_three]

theorem eight_angleCap_lt_two_pi : 8 * (angleCap : ℝ) < 2 * Real.pi := by
  linarith [four_angleCap_lt_pi]

end DiskCovering.N12.Root
