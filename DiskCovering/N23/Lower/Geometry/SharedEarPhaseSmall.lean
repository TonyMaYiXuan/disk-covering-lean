module

public import DiskCovering.N23.Lower.Residual.R1.CappedMixed.SmallCheck
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseExact
public import DiskCovering.N23.Lower.Geometry.RadialLogConvex

@[expose] public section

/-! The stronger original phase loss when each endpoint footprint is at
most .06. The fixed trigonometric gates are independent of this monotone
continuous comparison. -/

namespace DiskCovering.N23.Lower.Geometry.SharedEarPhase
open Root (U U_lt_third upperRadiusQ)

open Energy.SupportCapacity Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.SharedEarShadow
open Residual.R1.CappedMixed.SmallData Residual.R1.CappedMixed.SmallCheck
noncomputable section

theorem small_arc_physical : (3/50 : ℝ) ∈ physicalDomain U := by
  have h := anchor_mem_third point_checked U_lt_third
  norm_num [point] at h
  exact ⟨by norm_num,h.le⟩

theorem small_radial_upper : radialT U (3/50) < 10/3 := by
  have h := (radial_contains point_checked).1.2
  have hhi : ((radial upperRadiusQ point).hi : ℝ) < 10/3 := by
    have hcast := (Rat.cast_lt (K:=ℝ)).mpr radial_gate
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  norm_num [point] at h
  exact h.trans_lt hhi

theorem small_difference : (9/50 : ℝ) ≤ profileDifference (10/3) := by
  have hn := checkSinPi_sound normal_checked
  have hw := checkSinPi_sound wide_checked
  have hng : (3/7 : ℝ) ≤ Real.sin (Real.pi*(1411/10000)) :=
    (show (3/7 : ℝ) ≤ (normalSin.lo : ℝ) by
      have hcast := (Rat.cast_le (K:=ℝ)).mpr normal_gate
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
      exact hcast).trans
      (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hn.1)
  have hwg : Real.sin (Real.pi*(327/1000)) ≤ (6/7 : ℝ) :=
    (show Real.sin (Real.pi*(327/1000)) ≤ (wideSin.hi : ℝ) by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using hw.2).trans
      (by
        have hcast := (Rat.cast_le (K:=ℝ)).mpr wide_gate
        norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
        exact hcast)
  have hN := Real.arcsin_le_arcsin hng
  have hW := Real.arcsin_le_arcsin hwg
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hN
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at hW
  unfold profileDifference profile
  norm_num only
  rw [←sub_div]
  apply (le_div_iff₀ Real.pi_pos).mpr
  nlinarith only [hN,hW,Real.pi_pos]

theorem loss_small {a : ℝ} (ha : a ∈ physicalDomain U) (hsmall : a ≤ 3/50) :
    (9/200 : ℝ) ≤ loss a := by
  have hrad := DiskCovering.N23.Lower.Geometry.RadialLogConvex.radial_monotone ha small_arc_physical hsmall
  have hT := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha).2.2.1
  have hd := profileDifference_strictAnti hT
    (by norm_num : (10/3 : ℝ) ∈ Set.Ioi 3) (hrad.trans_lt small_radial_upper)
  have h := small_difference.trans hd.le
  norm_num only [loss, wide, normal, basicCapacity, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span,
    Rat.cast_one, Rat.cast_ofNat]
  change (9/50 : ℝ) ≤ profile 1 2 (radialT U a)-profile 1 1 (radialT U a) at h
  linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.SharedEarPhase
