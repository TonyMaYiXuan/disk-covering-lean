module

public import DiskCovering.N23.Lower.Geometry.NormalHomogeneousPath

@[expose] public section

/-! Full homogeneous normal-angle bound, including zero phases and
saturation of one source angle. Threshold support is first proved for
ordinary sine tangents and then transported inward along the radial path. -/
namespace DiskCovering.N23.Lower.Geometry.NormalHomogeneous

noncomputable section

theorem angle_le_product_arcsin {w t v : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (Real.pi / 6))
    (hs : Real.sin (2*w) ≤ 2 * Real.sin t * Real.sin v) :
    2*w ≤ Real.arcsin (2 * Real.sin t * Real.sin v) := by
  have h := Real.arcsin_le_arcsin hs
  rwa [Real.arcsin_sin
    (show -(Real.pi/2) ≤ 2*w by linarith only [hw.1, Real.pi_pos])
    (show 2*w ≤ Real.pi/2 by linarith only [hw.2, Real.pi_pos])] at h

private theorem finish_scaled {L w z b : ℝ} (hL : 0 < L)
    (hw : 2*w ≤ z) (hz : z ≤ (Real.pi/3)/L)
    (hb : Real.pi/6 ≤ L*b) : w ≤ b := by
  have hz' := (le_div_iff₀ hL).mp hz
  have hw' := mul_le_mul_of_nonneg_right hw hL.le
  have h : w*L ≤ b*L := by nlinarith only [hz', hw', hb]
  exact (mul_le_mul_iff_of_pos_right hL).mp h

private theorem homogeneous_ordered {β γ t v w : ℝ}
    (_hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : 0 < t) (hv : 0 < v) (htv : t ≤ v) (hvhalf : v ≤ Real.pi/2)
    (hw : w ∈ Set.Icc (0 : ℝ) (Real.pi/6))
    (hs : Real.sin (2*w) ≤ 2 * Real.sin t * Real.sin v)
    (hboundary : ∀ a ∈ halfDomain, ∀ b ∈ halfDomain,
      Real.sin (Real.pi/3) ≤ 2 * Real.sin a * Real.sin b →
        Real.pi/6 ≤ β*a+γ*b) : w ≤ β*t+γ*v := by
  have hthalf : t ≤ Real.pi/2 := htv.trans hvhalf
  by_cases hlarge : Real.sin (Real.pi/3) ≤ 2 * Real.sin t * Real.sin v
  · exact hw.2.trans (hboundary t ⟨ht.le, hthalf⟩ v ⟨hv.le, hvhalf⟩ hlarge)
  have horiginal : 2 * Real.sin t * Real.sin v < Real.sin (Real.pi/3) :=
    lt_of_not_ge hlarge
  have hwarg := angle_le_product_arcsin hw hs
  let k := Real.pi/(2*v)
  have hk0 : 0 < k := by dsimp only [k]; positivity
  have hk1 : 1 ≤ k := by
    apply (one_le_div (show 0 < 2*v by positivity)).mpr
    linarith only [hvhalf]
  have hkv : k*v = Real.pi/2 := by
    dsimp only [k]
    field_simp [hv.ne']
  have hkt : k*t ≤ Real.pi/2 := by
    have h := mul_le_mul_of_nonneg_left htv hk0.le
    rwa [hkv] at h
  by_cases hreach : Real.sin (Real.pi/3) ≤ 2 * Real.sin (k*t) * Real.sin (k*v)
  · have hcont : Continuous (fun x : ℝ => 2 * Real.sin (x*t) * Real.sin (x*v)) := by
      fun_prop
    obtain ⟨L, hL, htarget⟩ := intermediate_value_Icc hk1 hcont.continuousOn
      (show Real.sin (Real.pi/3) ∈ Set.Icc
        (2 * Real.sin (1*t) * Real.sin (1*v))
        (2 * Real.sin (k*t) * Real.sin (k*v)) by
          simpa only [one_mul, Set.mem_Icc] using And.intro horiginal.le hreach)
    have hL0 : 0 < L := by linarith only [hL.1]
    have hLt : L*t ≤ Real.pi/2 :=
      (mul_le_mul_of_nonneg_right hL.2 ht.le).trans hkt
    have hLv : L*v ≤ Real.pi/2 := by
      have h := mul_le_mul_of_nonneg_right hL.2 hv.le
      rwa [hkv] at h
    change 2 * Real.sin (L*t) * Real.sin (L*v) = Real.sin (Real.pi/3) at htarget
    have hratio := unclipped_scale_bound ht hv hL.1 hLt hLv htarget.le
    rw [htarget, arcsin_threshold] at hratio
    have hline := hboundary (L*t) ⟨by positivity, hLt⟩
      (L*v) ⟨by positivity, hLv⟩ htarget.ge
    apply finish_scaled hL0 hwarg hratio
    nlinarith only [hline]
  · let a₀ := Real.arcsin (Real.sin (Real.pi/3)/2)
    have ha₀0 : 0 < a₀ := Real.arcsin_pos.mpr (div_pos threshold_pos (by norm_num))
    have ha₀half : a₀ ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
    have hsa₀ : Real.sin a₀ = Real.sin (Real.pi/3)/2 := by
      apply Real.sin_arcsin
      · linarith only [threshold_pos]
      · linarith only [threshold_lt_one]
    have hsmall : Real.sin (k*t) ≤ Real.sin (Real.pi/3)/2 := by
      have h := (lt_of_not_ge hreach).le
      rw [hkv, Real.sin_pi_div_two, mul_one] at h
      linarith only [h]
    have hkt₀ : k*t ≤ a₀ := by
      have h := Real.arcsin_le_arcsin hsmall
      rwa [Real.arcsin_sin
        (show -(Real.pi/2) ≤ k*t by linarith only [Real.pi_pos, mul_nonneg hk0.le ht.le]) hkt] at h
    let L := a₀/t
    have hL0 : 0 < L := div_pos ha₀0 ht
    have hkL : k ≤ L := (le_div_iff₀ ht).mpr hkt₀
    have hL1 : 1 ≤ L := hk1.trans hkL
    have hLt : L*t = a₀ := div_mul_cancel₀ _ ht.ne'
    have hfirst := unclipped_scale_bound ht hv hk1 hkt hkv.le (lt_of_not_ge hreach).le
    rw [hkv, Real.sin_pi_div_two, mul_one] at hfirst
    have hlast : 2 * Real.sin (L*t) = Real.sin (Real.pi/3) := by
      rw [hLt, hsa₀]
      ring
    have hsecond := saturated_scale_bound ht hk0 hkL
      (hLt.le.trans ha₀half) hlast.le
    rw [hlast, arcsin_threshold] at hsecond
    have hratio := hfirst.trans hsecond
    have hline := hboundary (L*t) ⟨by positivity, hLt.le.trans ha₀half⟩
      (Real.pi/2) ⟨by positivity, le_rfl⟩
      (by rw [Real.sin_pi_div_two, mul_one, hlast])
    have hLv : Real.pi/2 ≤ L*v := by
      have h := mul_le_mul_of_nonneg_right hkL hv.le
      rwa [hkv] at h
    have hpay := mul_le_mul_of_nonneg_left hLv hγ
    apply finish_scaled hL0 hwarg hratio
    nlinarith only [hline, hpay]

/-- Any nonnegative supporting line for the threshold product extends
homogeneously to every smaller normal angle. -/
theorem homogeneous_of_threshold {β γ t v w : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t ∈ halfDomain) (hv : v ∈ halfDomain)
    (hw : w ∈ Set.Icc (0 : ℝ) (Real.pi/6))
    (hs : Real.sin (2*w) ≤ 2 * Real.sin t * Real.sin v)
    (hboundary : ∀ a ∈ halfDomain, ∀ b ∈ halfDomain,
      Real.sin (Real.pi/3) ≤ 2 * Real.sin a * Real.sin b →
        Real.pi/6 ≤ β*a+γ*b) : w ≤ β*t+γ*v := by
  by_cases ht0 : t = 0
  · have h := angle_le_product_arcsin hw hs
    rw [ht0, Real.sin_zero, mul_zero, zero_mul, Real.arcsin_zero] at h
    have hpay := add_nonneg (mul_nonneg hβ ht.1) (mul_nonneg hγ hv.1)
    linarith only [h, hpay]
  by_cases hv0 : v = 0
  · have h := angle_le_product_arcsin hw hs
    rw [hv0, Real.sin_zero, mul_zero, Real.arcsin_zero] at h
    have hpay := add_nonneg (mul_nonneg hβ ht.1) (mul_nonneg hγ hv.1)
    linarith only [h, hpay]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  rcases le_total t v with htv | hvt
  · exact homogeneous_ordered hβ hγ htpos hvpos htv hv.2 hw hs hboundary
  · have h := homogeneous_ordered hγ hβ hvpos htpos hvt ht.2 hw
      (by nlinarith only [hs])
      (by
        intro a ha b hb hp
        have h := hboundary b hb a ha (by nlinarith only [hp])
        linarith only [h])
    linarith only [h]

theorem homogeneous_below_threshold {q y t v w : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hcontact : 2 * Real.sin q * Real.sin y ≤ Real.sin (Real.pi/3))
    (ht : t ∈ halfDomain) (hv : v ∈ halfDomain)
    (hw : w ∈ Set.Icc (0 : ℝ) (Real.pi/6))
    (hs : Real.sin (2*w) ≤ 2 * Real.sin t * Real.sin v) :
    w ≤ beta q y*t+gamma q y*v := by
  apply homogeneous_of_threshold (prices_nonneg hq hy).1
    (prices_nonneg hq hy).2 ht hv hw hs
  intro a ha b hb hp
  apply threshold_line hq hy ha hb
  linarith only [hp,hcontact]

/-- The exact tangent prices from the supplied anchor q and y. The
normal-face consumer substitutes the actual radial cone and chord phase. -/
theorem homogeneous {q y t v w : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hy : y ∈ Set.Ioo (0 : ℝ) (Real.pi/2))
    (hcontact : 2 * Real.sin q * Real.sin y = Real.sin (Real.pi/3))
    (ht : t ∈ halfDomain) (hv : v ∈ halfDomain)
    (hw : w ∈ Set.Icc (0 : ℝ) (Real.pi/6))
    (hs : Real.sin (2*w) ≤ 2 * Real.sin t * Real.sin v) :
    w ≤ beta q y*t+gamma q y*v :=
  homogeneous_below_threshold hq hy hcontact.le ht hv hw hs

end
end DiskCovering.N23.Lower.Geometry.NormalHomogeneous
