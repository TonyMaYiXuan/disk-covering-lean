module

public import DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
public import DiskCovering.N23.Lower.Geometry.VariableShadow
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Full original-arc soundness of each variable-span affine bound.
Every value proposal is independently accepted by the exact sine gate;
the complete derivative-error rectangle pays for the entire arc. -/
namespace DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
open Root (U U_lt_third gapCap)

open Energy.SupportCapacity Exact.Interval Energy.SupportCapacity.TangentCertificate
noncomputable section

theorem span_mem {d : Certificate} (h : check d = true) :
    (d.span : ℝ) ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨by exact_mod_cast (facts h).2.1,by exact_mod_cast (facts h).2.2.1⟩

theorem shifted_sound {d : Certificate} (h : check d = true) :
    Contains (shifted d) (radialT U d.base.anchor-1) := by
  have ht := Energy.SupportCapacity.TangentCertificate.shifted_contains (base_checked h)
  rw [(facts h).1] at ht
  change Contains (shifted d) (radialT U d.base.anchor-((1 : ℚ) : ℝ)) at ht
  simpa only [Rat.cast_one] using ht

theorem root_sound {d : Certificate} (h : check d = true) :
    Contains d.profileRoot (Energy.SupportCapacity.profileRoot 1 d.span (radialT U d.base.anchor)) := by
  rcases facts h with ⟨hk,hc,hc₂,hy,hy₂,hx,hr,hd,hv,hb⟩
  have hx0 : 0 ≤ (shifted d).lo := by linarith only [hc,hx]
  have harg := subBounds_contains (nonnegativePowBounds_contains hx0 (shifted_sound h) 2)
    (pointBounds_contains (d.span^2))
  have hh := Exact.Interval.sqrt hr harg
  simpa only [radicand,Energy.SupportCapacity.profileRoot,Rat.cast_pow] using hh

theorem negativeSlope_sound {d : Certificate} (h : check d = true) :
    Contains (negativeSlope d) (-DiskCovering.N23.Lower.Geometry.VariableShadow.first d.span d.base.anchor) := by
  rcases facts h with ⟨hk,hc,hc₂,hy,hy₂,hx,hr,hd,hv,hb⟩
  have hbase := base_checked h
  have hbc := hbase
  unfold Energy.SupportCapacity.TangentCertificate.check at hbc
  simp only [Bool.and_eq_true] at hbc
  have hs := checkSinPi_sound hbc.1.1.2
  obtain ⟨hT,hR⟩ := Energy.SupportCapacity.TangentCertificate.radial_contains hbase
  have hden := mulBounds_contains (mulBounds_contains hR (shifted_sound h)) (root_sound h)
  have hnum := mulBounds_contains (scaleBounds_contains hs d.span) hT
  have hh := mulBounds_contains hnum (positiveInvBounds_contains hd hden)
  have ha := Energy.SupportCapacity.TangentCertificate.anchor_mem_third hbase U_lt_third
  have hspan : (0 : ℝ) < d.span := by have ht := (span_mem h).1; linarith only [ht]
  have hxl : (d.span : ℝ) < ((shifted d).lo : ℝ) := by exact_mod_cast hx
  have hX : (d.span : ℝ) < radialT U d.base.anchor-1 := hxl.trans_le (shifted_sound h).1
  have hRp : 0 < radialRoot U d.base.anchor := Real.sqrt_pos.mpr (DiskCovering.N23.Lower.Geometry.EarCurvature.radicand_pos ha)
  have hWp := profileRoot_pos hspan hX
  change Contains (negativeSlope d)
    ((Real.sin (Real.pi*(d.base.anchor : ℝ))*(d.span : ℝ)*radialT U d.base.anchor)*
      (radialRoot U d.base.anchor*(radialT U d.base.anchor-1)*
        Energy.SupportCapacity.profileRoot 1 d.span (radialT U d.base.anchor))⁻¹) at hh
  have he : (Real.sin (Real.pi*(d.base.anchor : ℝ))*(d.span : ℝ)*radialT U d.base.anchor)*
      (radialRoot U d.base.anchor*(radialT U d.base.anchor-1)*
        Energy.SupportCapacity.profileRoot 1 d.span (radialT U d.base.anchor))⁻¹ =
      -DiskCovering.N23.Lower.Geometry.VariableShadow.first d.span d.base.anchor := by
    unfold DiskCovering.N23.Lower.Geometry.VariableShadow.first profileFirst radialFirst
    field_simp [Real.pi_ne_zero,hRp.ne',hWp.ne',(hspan.trans hX).ne']
  simpa only [he] using hh

theorem value_upper {d : Certificate} (h : check d = true) :
    DiskCovering.N23.Lower.Geometry.VariableShadow.value d.span d.base.anchor ≤ (d.value : ℝ) := by
  rcases facts h with ⟨hk,hc,hc₂,hy,hy₂,hx,hr,hd,hv,hb⟩
  have hsin := checkSinPi_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
  have hX := shifted_sound h
  have hspan : (0 : ℝ) < d.span := by have ht := (span_mem h).1; linarith only [ht]
  have hxl : (d.span : ℝ) < ((shifted d).lo : ℝ) := by exact_mod_cast hx
  have hg : (d.span : ℝ)/((shifted d).lo : ℝ) ≤ (d.sinValue.lo : ℝ) := by exact_mod_cast hv
  have hrati := (div_le_div_of_nonneg_left hspan.le (hspan.trans hxl) hX.1).trans
    (hg.trans hsin.1)
  have ha := Real.arcsin_le_arcsin hrati
  have hy0 : (0 : ℝ) ≤ d.value := by exact_mod_cast hy
  have hy1 : (d.value : ℝ) ≤ 1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hy₂
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcast
    exact hcast
  rw [Real.arcsin_sin (by nlinarith only [hy0,Real.pi_pos])
    (by nlinarith only [hy1,Real.pi_pos])] at ha
  unfold DiskCovering.N23.Lower.Geometry.VariableShadow.value profile
  exact (div_le_iff₀ Real.pi_pos).mpr (by nlinarith only [ha])

theorem affine_bound {d : Certificate} (h : check d = true) {a : ℝ}
    (ha : a ∈ physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.VariableShadow.value d.span a ≤ (d.intercept : ℝ)-(d.price : ℝ)*a := by
  have hpoint := Energy.SupportCapacity.TangentCertificate.anchor_mem_third (base_checked h) U_lt_third
  have ht := DiskCovering.N23.Lower.Geometry.VariableShadow.tangent (span_mem h) hpoint ha
  have hv := value_upper h
  have hd := negativeSlope_sound h
  have he := subBounds_contains (pointBounds_contains d.price) hd
  have hr : Contains ⟨-d.base.anchor,gapCap-d.base.anchor⟩ (a-(d.base.anchor : ℝ)) := by
    constructor
    · push_cast
      linarith only [ha.1]
    · push_cast
      linarith only [ha.2,DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap]
  have hm := (mulBounds_contains he hr).2
  have hf := (facts h).2.2.2.2.2.2.2.2.2
  have hb : (d.value : ℝ)+(d.price : ℝ)*(d.base.anchor : ℝ)+
      ((slopeError d).hi : ℝ) ≤ (d.intercept : ℝ) := by exact_mod_cast hf
  change ((d.price : ℝ)- -DiskCovering.N23.Lower.Geometry.VariableShadow.first d.span d.base.anchor)*
    (a-(d.base.anchor : ℝ)) ≤ ((slopeError d).hi : ℝ) at hm
  nlinarith only [ht,hv,hm,hb]

end
end DiskCovering.N23.Lower.Geometry.VariableShadowCertificate
