module

public import DiskCovering.Energy.SupportCapacity.SupportCapacityTangentCertificate
public import DiskCovering.Energy.SupportCapacity.SupportCapacityThird

@[expose] public section

/-! The existing exact tangent checker, consumed on the broader F/G/D
radius domain.  Its rational fields and arithmetic are unchanged.  The
new part is the proved full-domain curvature theorem, not a new oracle. -/
namespace DiskCovering.Energy.SupportCapacity.TangentCertificate

open Exact.Interval
noncomputable section

theorem anchor_mem_third {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hr3 : (r:ℝ) < 1/3) :
    (d.anchor:ℝ) ∈ Set.Ico 0 (maxArc r) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hrest⟩ := check_facts h
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have haR : (0:ℝ) ≤ d.anchor := by exact_mod_cast ha0
  have haR1 : (d.anchor:ℝ) ≤ 1/2 := by
    have hh : (d.anchor : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast ha1
    norm_num at hh ⊢
    exact hh
  have hs := checkSinPi_sound (show checkSinPi d.anchor d.sinAnchor=true by
    unfold check at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.2)
  have hsin : Real.sin (Real.pi*(d.anchor:ℝ)) < (r:ℝ) :=
    hs.2.trans_lt (by exact_mod_cast hshi)
  refine ⟨haR,?_⟩
  by_contra hn
  have hle : Real.arcsin (r:ℝ) ≤ Real.pi*(d.anchor:ℝ) := by
    have hmax : maxArc (r:ℝ) ≤ d.anchor := le_of_not_gt hn
    have hh := mul_le_mul_of_nonneg_left hmax Real.pi_pos.le
    simpa [maxArc,div_eq_mul_inv,Real.pi_ne_zero,mul_assoc,mul_comm,mul_left_comm] using hh
  have hsinle := Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (r:ℝ))
    (show Real.pi*(d.anchor:ℝ) ≤ Real.pi/2 by nlinarith [Real.pi_pos]) hle
  rw [Real.sin_arcsin (by linarith : -1 ≤ (r:ℝ)) (by linarith : (r:ℝ) ≤ 1)] at hsinle
  linarith

/-- Point value enclosure needs only the finite check, not a radius-bound
premise or global concavity. -/
theorem value_upper_checked {r A : ℚ} {d : Certificate}
    (h : check r A d=true) : basicCapacity d.kind r d.anchor ≤ (d.value:ℝ) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hvalue,hrest⟩ := check_facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hsy := checkSinPi_sound hc.2
  have hx := shifted_contains h
  have hspan : (0:ℝ) < d.kind.span := (d.kind.parameters).1
  have hXr : (d.kind.span:ℝ) < ((shifted r d).lo:ℝ) := by exact_mod_cast hX
  have hvalueR : (d.kind.span:ℝ)/((shifted r d).lo:ℝ) ≤ (d.sinValue.lo:ℝ) := by
    exact_mod_cast hvalue
  have hratio : (d.kind.span:ℝ)/(radialT r d.anchor-(d.kind.shift:ℝ)) ≤
      Real.sin (Real.pi*(d.value:ℝ)) :=
    (div_le_div_of_nonneg_left hspan.le (hspan.trans hXr) hx.1).trans
      (hvalueR.trans hsy.1)
  have harc := Real.arcsin_le_arcsin hratio
  have hyR0 : (0:ℝ) ≤ d.value := by exact_mod_cast hy0
  have hyR1 : (d.value:ℝ) ≤ 1/2 := by
    have hh : (d.value : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast hy1
    norm_num at hh ⊢
    exact hh
  rw [Real.arcsin_sin (by nlinarith [Real.pi_pos] :
    -(Real.pi/2) ≤ Real.pi*(d.value:ℝ))
    (by nlinarith [Real.pi_pos] : Real.pi*(d.value:ℝ) ≤ Real.pi/2)] at harc
  unfold basicCapacity profile
  exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith)

theorem negativeSlope_contains_third {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hr3 : (r:ℝ) < 1/3)
    (hkind : DiskCovering.Energy.SupportCapacity.ThirdRadius.Admissible d.kind) :
    Contains (negativeSlope r d) (-basicFirst d.kind r d.anchor) := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hrest⟩ := check_facts h
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs := checkSinPi_sound hc.1.1.2
  obtain ⟨ht,hv⟩ := radial_contains h
  have hx := shifted_contains h
  have hw := profile_contains h
  have hd := mulBounds_contains (mulBounds_contains hv hx) hw
  have hn := mulBounds_contains (scaleBounds_contains hs (d.kind.span:ℚ)) ht
  have hh := mulBounds_contains hn (positiveInvBounds_contains hden hd)
  have ha := anchor_mem_third h hr3
  obtain ⟨hcR,hXR⟩ := DiskCovering.Energy.SupportCapacity.ThirdRadius.basic_profile_domain hkind hrR hr3 ⟨ha.1,ha.2.le⟩
  have hvp : 0 < radialRoot (r:ℝ) d.anchor :=
    Real.sqrt_pos.mpr (DiskCovering.Energy.SupportCapacity.ThirdRadius.radicand_pos hrR hr3 ha.1 ha.2)
  have hwp := profileRoot_pos hcR hXR
  simp only [Rat.cast_natCast] at hh
  change Contains (negativeSlope r d)
    ((Real.sin (Real.pi*(d.anchor:ℝ)) * (d.kind.span:ℝ) * radialT r d.anchor) *
      (radialRoot r d.anchor * (radialT r d.anchor-(d.kind.shift:ℝ)) *
        profileRoot d.kind.shift d.kind.span (radialT r d.anchor))⁻¹) at hh
  have heq : (Real.sin (Real.pi*(d.anchor:ℝ)) * (d.kind.span:ℝ) * radialT r d.anchor) *
      (radialRoot r d.anchor * (radialT r d.anchor-(d.kind.shift:ℝ)) *
        profileRoot d.kind.shift d.kind.span (radialT r d.anchor))⁻¹ =
      -basicFirst d.kind r d.anchor := by
    unfold basicFirst profileFirst radialFirst
    field_simp [Real.pi_ne_zero,hvp.ne',hwp.ne',(hcR.trans hXR).ne']
  simpa only [heq] using hh

/-- Same checker, same line, entire physical interval, including its right
endpoint. The rational A only bounds the slope-error rectangle. -/
theorem sound_third {r A : ℚ} {d : Certificate}
    (h : check r A d=true) (hr3 : (r:ℝ) < 1/3)
    (hkind : DiskCovering.Energy.SupportCapacity.ThirdRadius.Admissible d.kind)
    (hArc : maxArc (r:ℝ) ≤ (A:ℝ)) {a : ℝ} (ha : a ∈ physicalDomain r) :
    basicCapacity d.kind r a ≤ (d.intercept:ℝ)-(d.price:ℝ)*a := by
  obtain ⟨hr,ha0,ha1,hy0,hy1,hs0,hshi,hroot,hX,hW,hden,hvalue,hP,hQ,hline⟩ := check_facts h
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have htan := DiskCovering.Energy.SupportCapacity.ThirdRadius.le_tangent hkind hrR hr3 (anchor_mem_third h hr3) ha
  have hv := value_upper_checked h
  have hd := negativeSlope_contains_third h hr3 hkind
  have he := subBounds_contains (pointBounds_contains d.price) hd
  have hrect : Contains ⟨-d.anchor,A-d.anchor⟩ (a-(d.anchor:ℝ)) := by
    constructor
    · push_cast
      linarith [ha.1]
    · push_cast
      linarith [ha.2,hArc]
  have hm := (mulBounds_contains he hrect).2
  have hPr : (d.value:ℝ)+(d.price:ℝ)*(d.anchor:ℝ)+
      ((slopeError r A d).hi:ℝ) ≤ (d.intercept:ℝ) := by exact_mod_cast hP
  change ((d.price:ℝ)- -basicFirst d.kind r d.anchor)*(a-(d.anchor:ℝ)) ≤
    ((slopeError r A d).hi:ℝ) at hm
  nlinarith

end
end DiskCovering.Energy.SupportCapacity.TangentCertificate
