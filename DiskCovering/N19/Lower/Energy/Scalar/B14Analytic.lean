module

public import DiskCovering.N19.Lower.Energy.Scalar.B14Anchors
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
public import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
public import DiskCovering.Energy.Analytic.ArccosConcavity

@[expose] public section

/-!
B14: actual derivatives, the physical lens domain, and full-domain support
lines from the original two exact anchors.  Only F concavity is passed in
this module; B14Actual instantiates it with the wider-domain F/G provider.
No topology or finite sample is used as a substitute for concavity.
-/

namespace DiskCovering.N19.Lower.Energy.Scalar.B14Analytic
open Root (radius radius_pos)

open Classification.Model DiskCovering.N19.Lower.Energy.Scalar.B14Anchors DiskCovering.N19.Lower.Energy.Scalar.B14AnchorData
noncomputable section

theorem T_eq_radial (a : ℝ) : T a = DiskCovering.Energy.SupportCapacity.radialT radius a := rfl

theorem interior_trig {a : ℝ} (ha : a ∈ Set.Ioo 0 A) :
    0 < Real.cos (Real.pi * a) ∧
      0 < radius ^ 2 - Real.sin (Real.pi * a) ^ 2 := by
  have h0 : 0 < Real.pi * a := mul_pos Real.pi_pos ha.1
  have hA : Real.pi * a < Real.arcsin radius := by
    have h := (lt_div_iff₀ Real.pi_pos).mp ha.2
    nlinarith
  have hhalf := hA.trans_le (Real.arcsin_le_pi_div_two radius)
  have hspos := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hslt : Real.sin (Real.pi * a) < radius := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi * a)
      (Real.arcsin_le_pi_div_two radius) hA
    simpa only [Real.sin_arcsin (by linarith [radius_pos] : -1 ≤ radius)
      DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.radius_lt_one.le] using h
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩, ?_⟩
  have hp := mul_pos (sub_pos.mpr hslt)
    (show 0 < radius + Real.sin (Real.pi * a) by linarith [radius_pos])
  nlinarith

theorem hasDerivAt_T {a : ℝ} (ha : a ∈ Set.Ioo 0 A) :
    HasDerivAt T (DiskCovering.Energy.SupportCapacity.radialFirst radius a) a :=
  DiskCovering.Energy.SupportCapacity.hasDerivAt_radialT radius_pos.ne' (interior_trig ha).2

theorem T_convex : ConvexOn ℝ (Set.Icc 0 A) T := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (DiskCovering.Energy.SupportCapacity.continuous_radialT radius).continuousOn
    (f' := DiskCovering.Energy.SupportCapacity.radialFirst radius)
    (f'' := DiskCovering.Energy.SupportCapacity.radialSecond radius)
  · intro a ha
    apply (hasDerivAt_T ?_).hasDerivWithinAt
    simpa only [interior_Icc] using ha
  · intro a ha
    have ha' : a ∈ Set.Ioo 0 A := by simpa only [interior_Icc] using ha
    exact (DiskCovering.Energy.SupportCapacity.hasDerivAt_radialFirst radius_pos.ne'
      (interior_trig ha').2).hasDerivWithinAt
  · intro a ha
    have ha' : a ∈ Set.Ioo 0 A := by simpa only [interior_Icc] using ha
    have hc := (interior_trig ha').1
    have hT : 0 < DiskCovering.Energy.SupportCapacity.radialT radius a := by
      have hh := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha'.1.le, ha'.2.le⟩).1
      change 0 < T a
      linarith
    have hroot : 0 ≤ DiskCovering.Energy.SupportCapacity.radialRoot radius a := Real.sqrt_nonneg _
    unfold DiskCovering.Energy.SupportCapacity.radialSecond
    exact div_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) hT.le)
        (add_nonneg (mul_nonneg hc.le (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) hroot))) (pow_nonneg hroot 3)

theorem hasDerivAt_F {a : ℝ} (ha : a ∈ Set.Ioo 0 A) :
    HasDerivAt F (fSlope a) a := by
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha.1.le, ha.2.le⟩).1
  have hq := Real.sqrt_pos.mpr (interior_trig ha).2
  have hu : 0 < T a - 1 := by linarith
  have hv : 0 < Real.sqrt ((T a - 1) ^ 2 - 1) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have h := (DiskCovering.Energy.SupportCapacity.hasDerivAt_profile (j := 1) (c := 1)
    (T := T a) (by norm_num) (by linarith)).comp a (hasDerivAt_T ha)
  change HasDerivAt F _ a at h
  apply h.congr_deriv
  change DiskCovering.Energy.SupportCapacity.profileFirst 1 1 (T a) *
    DiskCovering.Energy.SupportCapacity.radialFirst radius a = fSlope a
  simp only [DiskCovering.Energy.SupportCapacity.profileFirst, DiskCovering.Energy.SupportCapacity.profileRoot,
    DiskCovering.Energy.SupportCapacity.radialFirst, DiskCovering.Energy.SupportCapacity.radialRoot, ← T_eq_radial, fSlope]
  norm_num only [one_pow] at ⊢
  field_simp [Real.pi_ne_zero, hq.ne', hu.ne', hv.ne']

/-- The exact physical lens domain.  It includes T=3 by continuity. -/
def Jdomain : Set ℝ := {a ∈ Set.Icc (0 : ℝ) A | T a ≤ 3}

theorem Jdomain_convex : Convex ℝ Jdomain := T_convex.convex_le 3

theorem J_concave (hF : ConcaveOn ℝ (Set.Icc 0 A) F) :
    ConcaveOn ℝ Jdomain J := by
  have hinner : ConvexOn ℝ Jdomain (fun a => (T a - 1) / 2) := by
    refine ⟨Jdomain_convex, ?_⟩
    intro x hx y hy s t hs ht hst
    have h := T_convex.2 hx.1 hy.1 hs ht hst
    simp only [smul_eq_mul] at h ⊢
    nlinarith
  have harg : ∀ a ∈ Jdomain, (T a - 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro a ha
    have hlo := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ha.1).1
    exact ⟨by linarith, by linarith [ha.2]⟩
  have hcos := DiskCovering.Energy.Analytic.ArccosConcavity.comp_convex hinner harg
  refine ⟨Jdomain_convex, ?_⟩
  intro x hx y hy s t hs ht hst
  have hf := hF.2 hx.1 hy.1 hs ht hst
  have hh := hcos.2 hx hy hs ht hst
  simp only [smul_eq_mul] at hf hh ⊢
  have hdiv := div_le_div_of_nonneg_right hh Real.pi_pos.le
  simp only [add_div, mul_div_assoc] at hdiv
  dsimp only [J]
  nlinarith

theorem hasDerivAt_J {a : ℝ} (ha : a ∈ Set.Ioo 0 A) (hT3 : T a < 3) :
    HasDerivAt J (jSlope a) a := by
  have hT := (DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.T_bounds ⟨ha.1.le, ha.2.le⟩).1
  have hq := Real.sqrt_pos.mpr (interior_trig ha).2
  have hu0 : 0 < (T a - 1) / 2 := by linarith
  have hu1 : (T a - 1) / 2 < 1 := by linarith
  have hv0 : 0 < 4 - (T a - 1) ^ 2 := by nlinarith
  have hv := Real.sqrt_pos.mpr hv0
  have hroot : Real.sqrt (1 - ((T a - 1) / 2) ^ 2) =
      Real.sqrt (4 - (T a - 1) ^ 2) / 2 := by
    have hs := Real.sq_sqrt hv0.le
    have he : 1 - ((T a - 1) / 2) ^ 2 =
        (Real.sqrt (4 - (T a - 1) ^ 2) / 2) ^ 2 := by nlinarith
    rw [he, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  have hi := ((hasDerivAt_T ha).sub_const 1).div_const 2
  have hc := ((Real.hasDerivAt_arccos (by linarith : (T a - 1) / 2 ≠ -1)
    (by linarith : (T a - 1) / 2 ≠ 1)).comp a hi).div_const Real.pi
  have hj := ((hasDerivAt_F ha).add hc).div_const 2
  change HasDerivAt J _ a at hj
  apply hj.congr_deriv
  simp only [hroot, jSlope, DiskCovering.Energy.SupportCapacity.radialFirst,
    DiskCovering.Energy.SupportCapacity.radialRoot, ← T_eq_radial]
  field_simp [Real.pi_ne_zero, hq.ne', hv.ne']; ring

theorem F_line (hconc : ConcaveOn ℝ (Set.Icc 0 A) F)
    {a : ℝ} (ha : a ∈ Set.Icc 0 A) : F a ≤ 2291 / 10000 - (2 / 3) * a := by
  have h := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.sound (c := lineF)
    (f := F) (S := Set.Icc 0 A) (d := fSlope (2 / 45)) (x := a)
    lineF_check hconc
    (by simpa [lineF] using
      (show (2 / 45 : ℝ) ∈ Set.Icc 0 A from ⟨F_anchor_mem.1.le, F_anchor_mem.2.le⟩)) ha
    (by simpa [Aplus] using
      (show 0 ≤ a ∧ a ≤ Aplus from ⟨ha.1, ha.2.trans DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt_Aplus.le⟩))
    (by
      have hv := F_value
      norm_num [lineF] at hv ⊢
      exact hv)
    (by simpa [lineF] using hasDerivAt_F F_anchor_mem)
    (by simpa [lineF] using F_slope)
  norm_num [lineF] at h
  exact h

theorem J_line (hconc : ConcaveOn ℝ (Set.Icc 0 A) F)
    {a : ℝ} (ha : a ∈ Jdomain) : J a ≤ 1099 / 5000 - (2 / 3) * a := by
  have h := DiskCovering.Energy.Analytic.ConcaveSupportCertificate.sound (c := lineJ)
    (f := J) (S := Jdomain) (d := jSlope (1 / 32)) (x := a)
    lineJ_check (J_concave hconc)
    (by simpa [lineJ] using (show (1 / 32 : ℝ) ∈ Jdomain from
      ⟨⟨J_anchor_mem.1.le, J_anchor_mem.2.le⟩, J_anchor_radial_lt.le⟩)) ha
    (by simpa [Aplus] using (show 0 ≤ a ∧ a ≤ Aplus from
      ⟨ha.1.1, ha.1.2.trans DiskCovering.N19.Lower.Energy.Scalar.BasicBounds.A_lt_Aplus.le⟩))
    (by simpa [lineJ] using J_value)
    (by simpa [lineJ] using hasDerivAt_J J_anchor_mem J_anchor_radial_lt)
    (by simpa [lineJ] using J_slope)
  norm_num [lineJ] at h
  exact h

end
end DiskCovering.N19.Lower.Energy.Scalar.B14Analytic
