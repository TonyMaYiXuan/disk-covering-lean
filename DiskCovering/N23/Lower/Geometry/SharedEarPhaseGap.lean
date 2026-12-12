module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseLower

@[expose] public section

/-! A root endpoint has a strictly smaller port allowance than an ear
tip. The gap is uniform on the original closed arc domain. -/
namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase
open Root (U)

open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def doubleDifference (T : ℝ) : ℝ := profile 1 2 T-2*profile 1 1 T
def doubleDifferenceFirst (T : ℝ) : ℝ := profileFirst 1 2 T-2*profileFirst 1 1 T

theorem doubleDifference_hasDerivAt {T : ℝ} (hT : 3 < T) :
    HasDerivAt doubleDifference (doubleDifferenceFirst T) T :=
  (hasDerivAt_profile (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hT] : 2 < T-1)).sub
    ((hasDerivAt_profile (by norm_num : (0 : ℝ) < 1)
      (by linarith only [hT] : 1 < T-1)).const_mul 2)

theorem doubleDifferenceFirst_neg {T : ℝ} (hT : 3 < T) :
    doubleDifferenceFirst T < 0 := by
  have hL : 0 < T-1 := by linarith only [hT]
  have h1 := profileRoot_pos (by norm_num : (0 : ℝ) < 1)
    (by linarith only [hT] : 1 < T-1)
  have h2 := profileRoot_pos (by norm_num : (0 : ℝ) < 2)
    (by linarith only [hT] : 2 < T-1)
  have hs1 : (profileRoot 1 1 T)^2=(T-1)^2-1^2 :=
    Real.sq_sqrt (profile_radicand_pos (by norm_num : (0 : ℝ) < 1)
      (by linarith only [hT] : 1 < T-1)).le
  have hs2 : (profileRoot 1 2 T)^2=(T-1)^2-2^2 :=
    Real.sq_sqrt (profile_radicand_pos (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hT] : 2 < T-1)).le
  have hroot : profileRoot 1 2 T < profileRoot 1 1 T := by
    nlinarith only [hs1,hs2,h1,h2]
  have hpay := mul_pos (mul_pos Real.pi_pos hL) (sub_pos.mpr hroot)
  unfold doubleDifferenceFirst profileFirst
  have he : 2*(-(1:ℝ)/(Real.pi*(T-1)*profileRoot 1 1 T)) =
      -(2:ℝ)/(Real.pi*(T-1)*profileRoot 1 1 T) := by ring
  rw [he]
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hpay]

theorem doubleDifference_strictAnti : StrictAntiOn doubleDifference (Set.Ioi (3 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun T hT => (doubleDifference_hasDerivAt hT).continuousAt.continuousWithinAt)
  intro T hT
  have ht : 3 < T := by simpa only [interior_Ioi,Set.mem_Ioi] using hT
  rw [(doubleDifference_hasDerivAt ht).deriv]
  exact doubleDifferenceFirst_neg ht

theorem doubleDifference_at_upper : (93 : ℝ)/5000 ≤ doubleDifference (31/8) := by
  have hsW := checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.wideFloor_checked
  have hsWR : (DiskCovering.N23.Lower.Geometry.SharedEarPhaseData.wideFloor.hi : ℝ) ≤ (16 : ℝ)/23 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.wideFloor_comparison.le
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  have hW := Real.arcsin_le_arcsin (hsW.2.trans hsWR)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hW
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hW
  have hsN := checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalCeiling_checked
  have hsNR : (8 : ℝ)/23 ≤ (DiskCovering.N23.Lower.Geometry.SharedEarPhaseData.normalCeiling.lo : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalCeiling_comparison.le
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  have hN := Real.arcsin_le_arcsin (hsNR.trans hsN.1)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hN
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hN
  unfold doubleDifference profile
  norm_num only
  apply (mul_le_mul_iff_of_pos_right Real.pi_pos).mp
  field_simp [Real.pi_ne_zero]
  nlinarith only [hW,hN,Real.pi_pos]

theorem wide_sub_two_normal_lower {a : ℝ} (ha : a ∈ physicalDomain U) :
    (93 : ℝ)/5000 ≤ wide a-2*normal a := by
  obtain ⟨_,hupper,hT,_⟩ := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hm := doubleDifference_strictAnti hT
    (by norm_num : (31/8 : ℝ) ∈ Set.Ioi 3) hupper
  have h := doubleDifference_at_upper.trans hm.le
  norm_num only [doubleDifference, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span,
    Rat.cast_one, Rat.cast_ofNat] at h ⊢
  exact h

theorem endpoint_gap {a : ℝ} (ha : a ∈ physicalDomain U) :
    (1 : ℝ)/250 < (44271/50000 : ℝ)*(wide a-2*normal a)/4 := by
  have h := wide_sub_two_normal_lower ha
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
