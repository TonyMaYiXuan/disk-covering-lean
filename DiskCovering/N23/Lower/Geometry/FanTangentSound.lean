module

public import DiskCovering.N23.Lower.Geometry.FanTangentSource
public import DiskCovering.N23.Lower.Geometry.FanFootprint

@[expose] public section

/-! Complete-domain soundness for one fixed rational tangent. The
certificate encloses its value, derivative and whole error rectangle. -/
namespace DiskCovering.N23.Lower.Geometry.FanTangent

open Exact.Interval Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.FanFootprint
noncomputable section

theorem sin_contains {d : Certificate} (h : check d = true) :
    Contains d.sinAnchor (Real.sin (Real.pi*(d.anchor : ℝ))) := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  exact checkSinPi_sound h.1.2

theorem anchor_mem {d : Certificate} (h : check d = true) :
    (d.anchor : ℝ) ∈ Set.Ico (lowerAngle/Real.pi) (1/2) := by
  obtain ⟨ha0,ha1,hw,hv0,hv1,hs,_⟩ := facts h
  have ha0R : (0 : ℝ) < d.anchor := by exact_mod_cast ha0
  have ha1R : (d.anchor : ℝ) < 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (show (d.anchor : ℝ) < ((1/2 : ℚ) : ℝ) from Rat.cast_lt.mpr ha1)
  have hsLo : (1/5 : ℝ) ≤ (d.sinAnchor.lo : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (show ((1/5 : ℚ) : ℝ) ≤ (d.sinAnchor.lo : ℝ) from Rat.cast_le.mpr hs)
  have hsR := hsLo.trans (sin_contains h).1
  have hh := Real.arcsin_le_arcsin hsR
  rw [Real.arcsin_sin (by nlinarith only [ha0R,Real.pi_pos])
    (by nlinarith only [ha1R,Real.pi_pos])] at hh
  exact ⟨(div_le_iff₀ Real.pi_pos).mpr (by simpa only [lowerAngle,mul_comm] using hh),ha1R⟩

theorem radical_contains {d : Certificate} (h : check d = true) :
    Contains d.radical (root (Real.sin (Real.pi*(d.anchor : ℝ)))) := by
  obtain ⟨_,_,_,_,_,hs,hr,_⟩ := facts h
  have hsq := nonnegativePowBounds_contains (by linarith : (0 : ℚ) ≤ d.sinAnchor.lo)
    (sin_contains h) 2
  apply Exact.Interval.sqrt hr
  simpa only [radicalArgument,sineSquare,Rat.cast_ofNat,Rat.cast_one,mul_comm] using
    subBounds_contains (scaleBounds_contains hsq 49) (pointBounds_contains 1)

theorem derivative_contains {d : Certificate} (h : check d = true) :
    Contains (derivative d) (turnFirst d.anchor) := by
  obtain ⟨_,_,_,_,_,hs,_,hd,_⟩ := facts h
  have hsq := nonnegativePowBounds_contains (by linarith : (0 : ℚ) ≤ d.sinAnchor.lo)
    (sin_contains h) 2
  have hnum := subBounds_contains (pointBounds_contains 1) (scaleBounds_contains hsq 7)
  have hden := mulBounds_contains (sin_contains h) (radical_contains h)
  have hh := mulBounds_contains hnum (positiveInvBounds_contains hd hden)
  simpa only [derivative,sineSquare,denominator,turnFirst,profileFirst,
    Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,mul_comm] using hh

theorem argument_contains {d : Certificate} (h : check d = true) :
    Contains (cosineArgument d) (argument (Real.sin (Real.pi*(d.anchor : ℝ)))) := by
  obtain ⟨_,_,_,_,_,hs,_⟩ := facts h
  have hsq := nonnegativePowBounds_contains (by linarith : (0 : ℚ) ≤ d.sinAnchor.lo)
    (sin_contains h) 2
  have hnum := addBounds_contains (pointBounds_contains 1) (scaleBounds_contains hsq 7)
  have hsin := positiveInvBounds_contains (by linarith : (0 : ℚ) < d.sinAnchor.lo) (sin_contains h)
  have hh := scaleBounds_contains (mulBounds_contains hnum hsin) (1/8)
  convert hh using 1 <;> first | rfl | (unfold argument;push_cast;ring)

theorem value_upper {d : Certificate} (h : check d = true) :
    turn d.anchor ≤ (d.value : ℝ) := by
  obtain ⟨_,_,_,hv0,hv1,_,_,_,hc,_⟩ := facts h
  have hcos : Contains d.cosValue (Real.cos (Real.pi*(d.value : ℝ))) := by
    unfold check at h
    simp only [Bool.and_eq_true] at h
    exact checkCosPi_sound h.2
  have hv0R : (0 : ℝ) ≤ d.value := by exact_mod_cast hv0
  have hv1R : (d.value : ℝ) ≤ 1 := by exact_mod_cast hv1
  have hcR : (d.cosValue.hi : ℝ) ≤ ((cosineArgument d).lo : ℝ) := by exact_mod_cast hc
  have hh := Real.arccos_le_arccos (hcos.2.trans (hcR.trans (argument_contains h).1))
  rw [Real.arccos_cos (by positivity) (by nlinarith only [hv1R,Real.pi_pos])] at hh
  exact (div_le_iff₀ Real.pi_pos).mpr (by simpa only [turn,value,mul_comm] using hh)

theorem affine_bound {d : Certificate} (h : check d = true) {x : ℝ}
    (hx : x ∈ turnDomain) : (d.weight : ℝ)*turn x+(d.price : ℝ)*x ≤ (d.bound : ℝ) := by
  obtain ⟨_,_,hw,_,_,_,_,_,_,hbound⟩ := facts h
  have hwR : (0 : ℝ) ≤ d.weight := by exact_mod_cast hw
  have htan := mul_le_mul_of_nonneg_left (turn_tangent (anchor_mem h) hx) hwR
  have hv := mul_le_mul_of_nonneg_left (value_upper h) hwR
  have hderiv := addBounds_contains (scaleBounds_contains (derivative_contains h) d.weight)
    (pointBounds_contains d.price)
  have hx0 : 0 ≤ x := (div_nonneg lowerAngle_nonneg Real.pi_pos.le).trans hx.1
  have hrect : Contains ⟨-d.anchor,1/2-d.anchor⟩ (x-(d.anchor : ℝ)) := by
    constructor <;> push_cast <;> linarith only [hx0,hx.2]
  have herr := (mulBounds_contains hderiv hrect).2
  have hbR : (d.weight : ℝ)*(d.value : ℝ)+(d.price : ℝ)*(d.anchor : ℝ)+
      ((error d).hi : ℝ) ≤ (d.bound : ℝ) := by exact_mod_cast hbound
  change (turnFirst d.anchor*(d.weight : ℝ)+(d.price : ℝ))*(x-(d.anchor : ℝ)) ≤
    ((error d).hi : ℝ) at herr
  nlinarith only [htan,hv,herr,hbR]

end
end DiskCovering.N23.Lower.Geometry.FanTangent
