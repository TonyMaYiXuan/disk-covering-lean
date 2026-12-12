module

public import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
public import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.N19.Lower.Energy.Scalar.BasicBounds
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate

@[expose] public section

/-!
The N19 adapter of the parameter-uniform F/G provider.  The only numerical
premise of that provider is 0 < r ≤ 2/7, proved here for the same exact
radius √(1/13) as the covering construction.  The physical endpoint is
included by continuity; derivative theorems are used only in the interior.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.Model.FGConcavity
open Classification.Model (A F G T)
open Root (radius radius_pos radius_sq)

open DiskCovering.Energy.SupportCapacity.RadialCalculus DiskCovering.Energy.SupportCapacity.CapacityCalculus
noncomputable section

theorem radius_le_two_sevenths : radius ≤ 2 / 7 :=
  DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_le_two_sevenths

theorem T_eq_radial (a : ℝ) : T a = radial radius a := rfl

theorem F_eq_single (a : ℝ) : F a = single radius a := rfl

theorem G_eq_repeated (a : ℝ) : G a = repeated radius a := rfl

theorem F_concave : ConcaveOn ℝ (Set.Icc 0 A) F :=
  single_concaveOn radius_pos radius_le_two_sevenths

theorem G_concave : ConcaveOn ℝ (Set.Icc 0 A) G :=
  repeated_concaveOn radius_pos radius_le_two_sevenths

theorem F_nonneg {a : ℝ} (ha : a ∈ Set.Icc 0 A) : 0 ≤ F a := by
  have ht := closed_radial_lower radius_pos radius_le_two_sevenths ha
  have hi : 0 ≤ 1 / (T a - 1) := by
    apply div_nonneg (by norm_num)
    change 5 / 2 ≤ T a at ht
    linarith
  exact div_nonneg (Real.arcsin_nonneg.mpr hi) Real.pi_pos.le

theorem F_antitone : AntitoneOn F (Set.Icc 0 A) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (continuousOn_single radius_pos radius_le_two_sevenths)
    (fun a ha => (hasDerivAt_single radius_pos radius_le_two_sevenths ha).hasDerivWithinAt)
  intro a ha
  obtain ⟨hs, hc, hrad⟩ := interior_bounds radius_pos radius_le_two_sevenths ha
  have ht := radial_lower radius_pos radius_le_two_sevenths hc.le hrad.le
  have hfirst : 0 ≤ radialFirst radius a := by
    unfold radialFirst DiskCovering.Energy.SupportCapacity.radialFirst
    have ht0 : 0 ≤ DiskCovering.Energy.SupportCapacity.radialT radius a := by
      change 5 / 2 ≤ DiskCovering.Energy.SupportCapacity.radialT radius a at ht
      linarith
    exact div_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hs.le) ht0)
      (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg
    (outerFirst_nonpos (b := 1) (by norm_num) (by linarith)) hfirst

/-- A finite, exact trigonometric gate locating the interior tangent anchor. -/
theorem tangentAnchor_sin_check :
    Exact.Interval.RationalTrig.checkSinTurn (1 / 24) (25 / 100) (26 / 100) = true := by
  native_decide

theorem A_gt_one_twelfth : 1 / 12 < A := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound
    (1 / 24) (25 / 100) (26 / 100) tangentAnchor_sin_check).2
  have he : 2 * Real.pi * ((1 / 24 : ℚ) : ℝ) = Real.pi / 12 := by
    norm_num; ring
  rw [he] at hs
  norm_num at hs
  have hr : (26 / 100 : ℝ) < radius := by
    nlinarith [radius_sq, radius_pos]
  have harc : Real.pi / 12 < Real.arcsin radius :=
    (Real.lt_arcsin_iff_sin_lt
      (show Real.pi / 12 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show radius ∈ Set.Icc (-1 : ℝ) 1 from
        ⟨by linarith [radius_pos], DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le⟩)).mpr
      (by norm_num at hr; exact hs.trans_lt hr)
  unfold A
  apply (lt_div_iff₀ Real.pi_pos).mpr
  nlinarith

/-- The exact contact point of the fixed single-owner support line. -/
def tangentAnchor : ℝ := 1 / 6 - A

theorem tangentAnchor_interior :
    tangentAnchor ∈ interior (Set.Icc (0 : ℝ) A) := by
  rw [interior_Icc]
  exact ⟨by dsimp [tangentAnchor]; linarith [DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt],
    by dsimp [tangentAnchor]; linarith [A_gt_one_twelfth]⟩

theorem tangentAnchor_angle :
    Real.pi * tangentAnchor = Real.pi / 6 - Real.arcsin radius := by
  unfold tangentAnchor A
  field_simp [Real.pi_ne_zero]

private theorem cos_arcsin_radius :
    Real.cos (Real.arcsin radius) = 2 * Real.sqrt 3 * radius := by
  apply DiskCovering.Energy.SupportCapacity.nonneg_eq_of_sq_eq (Real.cos_arcsin_nonneg _)
    (by have := radius_pos; positivity)
  rw [Real.cos_arcsin, Real.sq_sqrt (show 0 ≤ 1 - radius ^ 2 by nlinarith [radius_sq])]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), radius_sq]
  norm_num

theorem tangentAnchor_sin :
    Real.sin (Real.pi * tangentAnchor) = Real.sqrt 3 * radius / 2 := by
  rw [tangentAnchor_angle, Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six,
    cos_arcsin_radius, Real.sin_arcsin
      (by linarith [radius_pos] : -1 ≤ radius) DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le]
  ring

theorem tangentAnchor_cos :
    Real.cos (Real.pi * tangentAnchor) = 7 * radius / 2 := by
  rw [tangentAnchor_angle, Real.cos_sub, Real.sin_pi_div_six, Real.cos_pi_div_six,
    cos_arcsin_radius, Real.sin_arcsin
      (by linarith [radius_pos] : -1 ≤ radius) DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le]
  calc
    Real.sqrt 3 / 2 * (2 * Real.sqrt 3 * radius) + 1 / 2 * radius =
        (Real.sqrt 3) ^ 2 * radius + radius / 2 := by ring
    _ = 7 * radius / 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

theorem tangentAnchor_root :
    Real.sqrt (radius ^ 2 - Real.sin (Real.pi * tangentAnchor) ^ 2) = radius / 2 := by
  rw [tangentAnchor_sin]
  have he : radius ^ 2 - (Real.sqrt 3 * radius / 2) ^ 2 = (radius / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [he, Real.sqrt_sq (by have := radius_pos; positivity : 0 ≤ radius / 2)]

theorem tangentAnchor_T : T tangentAnchor = 3 := by
  unfold T
  rw [tangentAnchor_cos, tangentAnchor_root]
  field_simp [radius_pos.ne']; ring

theorem tangentAnchor_F : F tangentAnchor = 1 / 6 := by
  unfold F
  rw [tangentAnchor_T]
  have hasin : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num]
  rw [hasin]
  field_simp [Real.pi_ne_zero]

theorem tangentAnchor_radialFirst :
    radialFirst radius tangentAnchor = 3 * Real.pi * Real.sqrt 3 := by
  change Real.pi * Real.sin (Real.pi * tangentAnchor) * T tangentAnchor /
    Real.sqrt (radius ^ 2 - Real.sin (Real.pi * tangentAnchor) ^ 2) = _
  rw [tangentAnchor_root, tangentAnchor_sin, tangentAnchor_T]
  field_simp [radius_pos.ne']

theorem tangentAnchor_singleFirst : singleFirst radius tangentAnchor = -(3 / 2) := by
  unfold singleFirst outerFirst
  change -1 / (Real.pi * (T tangentAnchor - 1) *
    Real.sqrt ((T tangentAnchor - 1) ^ 2 - 1 ^ 2)) *
    radialFirst radius tangentAnchor = _
  rw [tangentAnchor_T, tangentAnchor_radialFirst]
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num,
    show (2 : ℝ) ^ 2 - 1 ^ 2 = 3 by norm_num]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

theorem hasDerivAt_F_tangentAnchor : HasDerivAt F (-(3 / 2)) tangentAnchor := by
  have h := hasDerivAt_single radius_pos radius_le_two_sevenths tangentAnchor_interior
  rw [tangentAnchor_singleFirst] at h
  exact h

/-- The prescribed line is an exact tangent, supported over the complete
physical closed interval by the common concavity theorem. -/
theorem F_tangent {a : ℝ} (ha : a ∈ Set.Icc 0 A) :
    F a ≤ 5 / 12 - 3 * A / 2 - 3 * a / 2 := by
  have ht := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.le_tangent F_concave
    (interior_subset tangentAnchor_interior) ha hasDerivAt_F_tangentAnchor
  rw [tangentAnchor_F] at ht
  dsimp [tangentAnchor] at ht
  linarith

end
end DiskCovering.N19.Lower.Energy.Scalar.Model.FGConcavity
