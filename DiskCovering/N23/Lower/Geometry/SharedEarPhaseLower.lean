module

public import DiskCovering.N23.Lower.Geometry.SharedEarPhase
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck

@[expose] public section

/-! Uniform positive losses on the full physical arc interval. The
wide-minus-narrow profile is proved decreasing in its actual radial
argument, then bounded at the single endpoint 31/8. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase
open Root (U)

open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def profileDifference (T : ℝ) : ℝ := profile 1 2 T-profile 1 1 T
def profileDifferenceFirst (T : ℝ) : ℝ := profileFirst 1 2 T-profileFirst 1 1 T

theorem profileDifference_hasDerivAt {T : ℝ} (hT : 3 < T) :
    HasDerivAt profileDifference (profileDifferenceFirst T) T :=
  (hasDerivAt_profile (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hT] : 2 < T-1)).sub
    (hasDerivAt_profile (by norm_num : (0 : ℝ) < 1)
      (by linarith only [hT] : 1 < T-1))

theorem profileDifferenceFirst_neg {T : ℝ} (hT : 3 < T) :
    profileDifferenceFirst T < 0 := by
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
  have hpay := mul_pos (mul_pos Real.pi_pos hL)
    (show 0 < 2*profileRoot 1 1 T-profileRoot 1 2 T by linarith only [hroot,h1])
  unfold profileDifferenceFirst profileFirst
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hpay]

theorem profileDifference_strictAnti : StrictAntiOn profileDifference (Set.Ioi (3 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun T hT => (profileDifference_hasDerivAt hT).continuousAt.continuousWithinAt)
  intro T hT
  have ht : 3 < T := by simpa only [interior_Ioi,Set.mem_Ioi] using hT
  rw [(profileDifference_hasDerivAt ht).deriv]
  exact profileDifferenceFirst_neg ht

theorem normal_lower {a : ℝ} (ha : a ∈ physicalDomain U) :
    (14 : ℝ)/125 ≤ normal a := by
  obtain ⟨_,hupper,hT,_⟩ := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hL : 0 < radialT U a-1 := by linarith only [hT]
  have hr : (8 : ℝ)/23 ≤ 1/(radialT U a-1) :=
    (le_div_iff₀ hL).mpr (by nlinarith only [hupper])
  have hs := checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalFloor_checked
  have hsR : (DiskCovering.N23.Lower.Geometry.SharedEarPhaseData.normalFloor.hi : ℝ) ≤ (8 : ℝ)/23 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalFloor_comparison.le
  have h := Real.arcsin_le_arcsin ((hs.2.trans hsR).trans hr)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at h
  simp only [normal, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, Nat.cast_one, profile]
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith only [h]

theorem difference_at_upper : (128 : ℝ)/1000 ≤ profileDifference (31/8) := by
  have hsW := checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.wideFloor_checked
  have hsWR : (DiskCovering.N23.Lower.Geometry.SharedEarPhaseData.wideFloor.hi : ℝ) ≤ (16 : ℝ)/23 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.wideFloor_comparison.le
  have hW := Real.arcsin_le_arcsin (hsW.2.trans hsWR)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hW
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hW
  have hsN := checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalCeiling_checked
  have hsNR : (8 : ℝ)/23 ≤ (DiskCovering.N23.Lower.Geometry.SharedEarPhaseData.normalCeiling.lo : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedEarPhaseCheck.normalCeiling_comparison.le
  have hN := Real.arcsin_le_arcsin (hsNR.trans hsN.1)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hN
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hN
  unfold profileDifference profile
  norm_num only
  rw [←sub_div]
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith only [hW,hN,Real.pi_pos]

theorem loss_lower {a : ℝ} (ha : a ∈ physicalDomain U) :
    (4 : ℝ)/125 ≤ loss a := by
  obtain ⟨_,hupper,hT,_⟩ := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hm := profileDifference_strictAnti hT
    (by norm_num : (31/8 : ℝ) ∈ Set.Ioi 3) hupper
  have hl := difference_at_upper.trans hm.le
  simp only [loss, wide, normal, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span,
    Nat.cast_one, Nat.cast_ofNat]
  change (128 : ℝ)/1000 ≤ profile 1 2 (radialT U a)-profile 1 1 (radialT U a) at hl
  linarith only [hl]

theorem uniform_phase_price {a b p v η : ℝ}
    (ha : a ∈ physicalDomain U) (hb : b ∈ physicalDomain U)
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hv : v ≤ phasePort a p+phasePort b p) :
    v-η*p ≤ port a+port b-η/2+η^2/(16*(8/125 : ℝ)) :=
  phase_price ha hb hp hv (by norm_num)
    (by linarith only [loss_lower ha,loss_lower hb])

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
