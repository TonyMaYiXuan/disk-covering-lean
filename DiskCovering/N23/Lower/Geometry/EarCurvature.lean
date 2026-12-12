module

public import DiskCovering.N23.Lower.Geometry.EarCurvatureData
public import DiskCovering.Energy.SupportCapacity.SupportCapacityEnvelope
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths

@[expose] public section

/-! Full-domain concavity of the actual E/J priced maxima at the fixed N23
upper radius.  The old 17 r² bound is not used: it fails at this radius.
J is reduced to two exact degree-ten Bernstein identities; E has a uniform
elementary logarithmic-curvature bound.  The square-root endpoint is included
by continuity, and the optimizer/maximum statements use the shared genuine
angular capacities. -/

namespace DiskCovering.N23.Lower.Geometry.EarCurvature
open Root (U upperRadiusQ)
open Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.EarCurvatureData
open scoped BigOperators
noncomputable section

theorem upper_pos : 0 < U := by norm_num [U,upperRadiusQ]
theorem upper_lt_quarter : U < 1/4 := by norm_num [U,upperRadiusQ]
theorem upper_le_two_sevenths : U ≤ 2/7 := by norm_num [U,upperRadiusQ]

theorem closed_trig {a : ℝ} (ha : a ∈ physicalDomain U) :
    0 ≤ Real.sin (Real.pi*a) ∧ Real.sin (Real.pi*a) ≤ U ∧
      0 < Real.cos (Real.pi*a) := by
  have ht0 : 0 ≤ Real.pi*a := mul_nonneg Real.pi_pos.le ha.1
  have htA : Real.pi*a ≤ Real.arcsin U := by
    have h := (le_div_iff₀ Real.pi_pos).mp ha.2
    simpa only [mul_comm] using h
  have hhalf : Real.pi*a < Real.pi/2 :=
    htA.trans_lt (Real.arcsin_lt_pi_div_two.mpr (by linarith [upper_lt_quarter]))
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*a)
    (Real.arcsin_le_pi_div_two U) htA
  rw [Real.sin_arcsin (by linarith [upper_pos]) (by linarith [upper_lt_quarter])] at hs
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]),hs,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hhalf⟩⟩

theorem root_bounds {a : ℝ} (ha : a ∈ physicalDomain U) :
    0 ≤ radialRoot U a ∧ radialRoot U a ≤ U ∧
      radialRoot U a^2 = U^2-Real.sin (Real.pi*a)^2 := by
  obtain ⟨hs0,hsU,_⟩ := closed_trig ha
  have hrad : 0 ≤ U^2-Real.sin (Real.pi*a)^2 := by nlinarith [upper_pos]
  have hq0 : 0 ≤ radialRoot U a := Real.sqrt_nonneg _
  have hq2 : radialRoot U a^2 = U^2-Real.sin (Real.pi*a)^2 := Real.sq_sqrt hrad
  exact ⟨hq0,by nlinarith [sq_nonneg (Real.sin (Real.pi*a)),upper_pos],hq2⟩

theorem closed_radial {a : ℝ} (ha : a ∈ physicalDomain U) :
    1/U-1 ≤ radialT U a ∧ radialT U a < 31/8 ∧ 3 < radialT U a ∧
      0 ≤ radialK U a ∧ radialK U a ≤ 1 ∧
      (massQ : ℝ) = radialT U a^2+2*radialT U a*radialK U a := by
  obtain ⟨_,_,hc⟩ := closed_trig ha
  obtain ⟨hq0,hqU,hq2⟩ := root_bounds ha
  have hcircle := Real.sin_sq_add_cos_sq (Real.pi*a)
  have hgap : 1-U ≤ Real.cos (Real.pi*a)-radialRoot U a := by
    have hprod := mul_nonneg (show 0 ≤ 1-U by linarith [upper_lt_quarter])
      (sub_nonneg.mpr hqU)
    nlinarith
  have hlow : 1/U-1 ≤ radialT U a := by
    change 1/U-1 ≤ (Real.cos (Real.pi*a)-radialRoot U a)/U
    apply (le_div_iff₀ upper_pos).mpr
    have hid : (1/U-1)*U = 1-U := by field_simp [upper_pos.ne']
    rw [hid]
    exact hgap
  have hmin : (3 : ℝ) < 1/U-1 := by norm_num [U,upperRadiusQ]
  have hT : 3 < radialT U a := hmin.trans_le hlow
  have hT0 : 0 < radialT U a := by linarith
  have hk0 : 0 ≤ radialK U a := div_nonneg hq0 upper_pos.le
  have hk1 : radialK U a ≤ 1 := (div_le_one upper_pos).mpr hqU
  have hfund : U^2*(radialT U a^2+2*radialT U a*radialK U a) = 1-U^2 := by
    unfold radialT outerRadius radialK
    field_simp [upper_pos.ne']
    nlinarith only [hq2,hcircle]
  have hrel : (massQ : ℝ) = radialT U a^2+2*radialT U a*radialK U a := by
    rw [mass_cast]
    apply (mul_left_cancel₀ (pow_ne_zero 2 upper_pos.ne'))
    calc
      U^2*(1/U^2-1) = 1-U^2 := by field_simp [upper_pos.ne']
      _ = _ := hfund.symm
  have hmass : (massQ : ℝ) < (31/8 : ℝ)^2 := by
    norm_num [massQ,upperRadiusQ]
  have hprod : 0 ≤ 2*radialT U a*radialK U a := by positivity
  have hhi : radialT U a < 31/8 := by
    by_contra! hn
    have hsq := mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ radialT U a+31/8 by linarith)
    nlinarith only [hrel,hmass,hprod,hsq]
  exact ⟨hlow,hhi,hT,hk0,hk1,hrel⟩

theorem radicand_pos {a : ℝ} (ha : a ∈ Set.Ico 0 (maxArc U)) :
    0 < U^2-Real.sin (Real.pi*a)^2 := by
  have hs0 := (closed_trig ⟨ha.1,ha.2.le⟩).1
  have ht : Real.pi*a < Real.arcsin U := by
    have h := (lt_div_iff₀ Real.pi_pos).mp ha.2
    simpa only [mul_comm] using h
  have hs := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi/2) ≤ Real.pi*a by nlinarith [Real.pi_pos,ha.1])
    (Real.arcsin_le_pi_div_two U) ht
  rw [Real.sin_arcsin (by linarith [upper_pos]) (by linarith [upper_lt_quarter])] at hs
  have hprod := mul_pos (sub_pos.mpr hs) (show 0 < U+Real.sin (Real.pi*a) by
    linarith [upper_pos])
  nlinarith only [hprod]

theorem radial_interior {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    0 < radialK U a ∧ radialK U a < 1 ∧ 0 < radialFirst U a := by
  have hinside : a ∈ interior (Set.Icc (0 : ℝ) (Real.arcsin U/Real.pi)) := by
    simpa only [interior_Icc,maxArc] using ha
  obtain ⟨hs,_,_⟩ := Energy.SupportCapacity.RadialCalculus.interior_bounds upper_pos upper_le_two_sevenths hinside
  have hq0 : 0 < radialRoot U a := Real.sqrt_pos.mpr (radicand_pos ⟨ha.1.le,ha.2⟩)
  have hq2 := (root_bounds ⟨ha.1.le,ha.2.le⟩).2.2
  have hqU : radialRoot U a < U := by nlinarith [upper_pos]
  have hT := (closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1
  have hT0 : 0 < radialT U a := by linarith
  exact ⟨div_pos hq0 upper_pos,(div_lt_one upper_pos).mpr hqU,
    by unfold radialFirst; positivity⟩

private theorem ratio_algebra {r s c q T k : ℝ}
    (hr : r ≠ 0) (hT : T ≠ 0) (hk : k ≠ 0) (hk2 : 1-k^2 ≠ 0)
    (hq : q=r*k) (hc : c=r*(T+k)) (hs : s^2=r^2*(1-k^2)) :
    Real.pi^2*T*(c*r^2+s^2*q)/q^3 =
      radialRatio T k*(Real.pi*s*T/q)^2 := by
  rw [hq,hc]
  simp only [div_pow,mul_pow]
  rw [hs]
  unfold radialRatio
  field_simp [hr,hT,hk,hk2]
  ring

theorem radialSecond_eq_ratio {a : ℝ} (ha : a ∈ Set.Ioo 0 (maxArc U)) :
    radialSecond U a = radialRatio (radialT U a) (radialK U a)*(radialFirst U a)^2 := by
  obtain ⟨hk0,hk1,_⟩ := radial_interior ha
  have hT : 0 < radialT U a := by linarith [(closed_radial ⟨ha.1.le,ha.2.le⟩).2.2.1]
  have hq2 := (root_bounds ⟨ha.1.le,ha.2.le⟩).2.2
  have hk2 : 1-radialK U a^2 ≠ 0 := by
    have hp := mul_pos (sub_pos.mpr hk1) (show 0 < 1+radialK U a by linarith)
    nlinarith
  have hq : radialRoot U a = U*radialK U a := by unfold radialK; field_simp [upper_pos.ne']
  have hc : Real.cos (Real.pi*a) = U*(radialT U a+radialK U a) := by
    unfold radialT outerRadius radialK
    field_simp [upper_pos.ne']
    ring
  have hs : Real.sin (Real.pi*a)^2 = U^2*(1-radialK U a^2) := by
    unfold radialK
    field_simp [upper_pos.ne']
    nlinarith only [hq2]
  exact ratio_algebra upper_pos.ne' hT.ne' hk0.ne' hk2 hq hc hs

private theorem radialRatio_gt_two {T k : ℝ} (hT : 0 < T) (hk0 : 0 < k) (hk1 : k < 1) :
    2 < radialRatio T k := by
  have hsq : 0 ≤ (k-1/2)^2*(k+1) := mul_nonneg (sq_nonneg _) (by linarith)
  have hp : 0 ≤ 1-2*k+2*k^3 := by nlinarith
  have hk2 : k^2 < 1 := by nlinarith
  have hsmall : 0 < k*(2-k^2) := mul_pos hk0 (by linarith)
  have hlarge := mul_nonneg hT.le hp
  unfold radialRatio
  apply (lt_div_iff₀ (show 0 < T*k*(1-k^2) by positivity)).mpr
  nlinarith only [hsmall,hlarge]

private theorem priced_E_ratio_lt_two {T η : ℝ}
    (hT : 3 < T) (hT4 : T < 4) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    pricedRatio 1 ((1+η)^2) η T < 2 := by
  have hB : comparisonB (T-1) ≤ 7/6 := by
    rw [comparisonB_decompose (by linarith : 1 < T-1)]
    have h₁ : (1 : ℝ)/(T-1) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₂ : (1 : ℝ)/(2*(T-1-1)) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₃ : (1 : ℝ)/(2*(T-1+1)) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith only [h₁,h₂,h₃]
  have hη2 : η^2 ≤ 9/100 := by nlinarith [hη.1,hη.2]
  have hz2 : (T-1)^2 ≤ 9 := by nlinarith
  have hfix : 0 ≤ (3/10-η)*(8*η+2/5) :=
    mul_nonneg (sub_nonneg.mpr hη.2) (by linarith [hη.1])
  have hrest := mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hz2)
  have hden : 22/25 ≤ (1+η)^2-η^2*(T-1)^2 := by nlinarith only [hfix,hrest]
  have hnum : (T-1)*η^2 ≤ 27/100 := by
    have h := mul_nonneg (show 0 ≤ 3-(T-1) by linarith) (sq_nonneg η)
    nlinarith only [h,hη2]
  have hextra : (T-1)*η^2/((1+η)^2-η^2*(T-1)^2) ≤ 27/88 := by
    apply (div_le_iff₀ (show 0 < (1+η)^2-η^2*(T-1)^2 by linarith)).mpr
    nlinarith only [hden,hnum]
  unfold pricedRatio
  linarith only [hB,hextra]

def positiveDenominator (T k : ℝ) : ℝ :=
  8*T^4*k*(1-k^2)*(T-2)*((T-2)^2-1)*(100-9*(T-2)^2)

theorem curvature_polynomial_identity {T k m : ℝ}
    (hT : T ≠ 0) (hk : k ≠ 0) (hk2 : 1-k^2 ≠ 0)
    (hy : T-2 ≠ 0) (hy2 : (T-2)^2-1 ≠ 0) (hd : 100-9*(T-2)^2 ≠ 0)
    (hm : m = T^2+2*T*k) :
    positiveDenominator T k*
      (radialRatio T k-comparisonB (T-2)-9*(T-2)/(100-9*(T-2)^2)) =
        polynomial m T := by
  rw [hm]
  unfold positiveDenominator radialRatio comparisonB polynomial
  have hd' : 64 + T * 36 - T^2 * 9 ≠ 0 := by
    convert hd using 1; ring
  field_simp [hT,hk,hk2,hy,hy2,hd]
  ring_nf
  field_simp [hd']
  ring

theorem priced_J_ratio_lt_radial {T k η : ℝ}
    (hlo : 1/U-1 ≤ T) (hhi : T < 31/8) (hT : 3 < T)
    (hk0 : 0 < k) (hk1 : k < 1) (hm : (massQ : ℝ)=T^2+2*T*k)
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    pricedRatio 2 1 η T < radialRatio T k := by
  have hT0 : 0 < T := by linarith
  have hy0 : 0 < T-2 := by linarith
  have hy1 : 1 < T-2 := by linarith
  have hy2 : 0 < (T-2)^2-1 := by nlinarith
  have hy4 : (T-2)^2 < 4 := by nlinarith
  have hk2 : 0 < 1-k^2 := by nlinarith
  have hd : 0 < 100-9*(T-2)^2 := by nlinarith
  have hp := polynomial_positive hlo hhi.le
  have hden : 0 < positiveDenominator T k := by
    unfold positiveDenominator
    positivity
  have hid := curvature_polynomial_identity (by linarith : T ≠ 0) hk0.ne' hk2.ne'
    hy0.ne' hy2.ne' hd.ne' hm
  have hgap : 0 < radialRatio T k-comparisonB (T-2)-9*(T-2)/(100-9*(T-2)^2) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hden.le hn
    rw [hid] at hh
    linarith only [hp,hh]
  have hη2 : η^2 ≤ 9/100 := by nlinarith [hη.1,hη.2]
  have hprice : η*(T-2) < 1 := by
    have hh := mul_le_mul hη.2 (show T-2 ≤ 2 by linarith) hy0.le (by norm_num : (0 : ℝ) ≤ 3/10)
    linarith only [hh]
  have hQ : 0 < 1-η^2*(T-2)^2 := by
    simpa only [priceFactor,Energy.SupportCapacity.PricedKind.shift,Nat.cast_ofNat,one_pow] using
      local_price_radicand_pos .J hT hη.1 hprice
  have hextra : (T-2)*η^2/(1-η^2*(T-2)^2) ≤ 9*(T-2)/(100-9*(T-2)^2) := by
    apply (div_le_div_iff₀ hQ hd).mpr
    have hh := mul_nonneg hy0.le (show 0 ≤ 9-100*η^2 by nlinarith only [hη2])
    nlinarith only [hh]
  unfold pricedRatio
  linarith only [hgap,hextra]

theorem price_comparison (kind : PricedKind) {η a : ℝ}
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    pricedRatio kind.shift ((priceFactor kind η)^2) η (radialT U a) <
      radialRatio (radialT U a) (radialK U a) := by
  obtain ⟨hlow,hhi,hT,hk0,hk1,hm⟩ := closed_radial ⟨ha.1.le,ha.2.le⟩
  obtain ⟨hkpos,hklt,_⟩ := radial_interior ha
  cases kind with
  | E =>
    simpa [Energy.SupportCapacity.PricedKind.shift, priceFactor] using
      (priced_E_ratio_lt_two hT (by linarith) hη).trans
        (radialRatio_gt_two (show 0 < radialT U a by linarith) hkpos hklt)
  | J =>
    simpa only [Energy.SupportCapacity.PricedKind.shift,priceFactor,Nat.cast_ofNat,one_pow] using
      priced_J_ratio_lt_radial hlow hhi hT hkpos hklt hm hη

theorem local_price {η a : ℝ} (ha : a ∈ physicalDomain U)
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) : η*(radialT U a-2) < 1 := by
  have hb := closed_radial ha
  have hh := mul_le_mul hη.2 (show radialT U a-2 ≤ 2 by linarith [hb.2.1])
    (show 0 ≤ radialT U a-2 by linarith [hb.2.2.1]) (by norm_num : (0 : ℝ) ≤ 3/10)
  linarith only [hh]

theorem profile_domain (kind : PricedKind) {η a : ℝ} (ha : a ∈ physicalDomain U)
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    1 < radialT U a-(kind.shift : ℝ) ∧
      0 < (priceFactor kind η)^2-η^2*(radialT U a-(kind.shift : ℝ))^2 := by
  have hT := (closed_radial ha).2.2.1
  have hj : (kind.shift : ℝ) ≤ 2 := by cases kind <;> norm_num [Energy.SupportCapacity.PricedKind.shift]
  exact ⟨by linarith,local_price_radicand_pos kind hT hη.1 (local_price ha hη)⟩

theorem hasDerivAt_pricedEnvelope (kind : PricedKind) {η a : ℝ}
    (ha : a ∈ Set.Ico 0 (maxArc U)) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    HasDerivAt (pricedEnvelope kind U η) (envelopeFirst kind U η a) a := by
  have hT := (closed_radial ⟨ha.1,ha.2.le⟩).2.2.1
  exact (hasDerivAt_envelopeProfile kind hT hη.1
    (local_price ⟨ha.1,ha.2.le⟩ hη)).comp a
      (Energy.SupportCapacity.hasDerivAt_radialT upper_pos.ne' (radicand_pos ha))

theorem hasDerivAt_envelopeFirst (kind : PricedKind) {η a : ℝ}
    (ha : a ∈ Set.Ico 0 (maxArc U)) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    HasDerivAt (envelopeFirst kind U η) (envelopeSecond kind U η a) a := by
  obtain ⟨hy,hQ⟩ := profile_domain kind ⟨ha.1,ha.2.le⟩ hη
  have hrad := radicand_pos ha
  have h₁ := (hasDerivAt_pricedFirst hy hQ).comp a
    (Energy.SupportCapacity.hasDerivAt_radialT upper_pos.ne' hrad)
  have h₂ := Energy.SupportCapacity.hasDerivAt_radialFirst upper_pos.ne' hrad
  convert h₁.mul h₂ using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; unfold envelopeSecond; ring)

theorem envelopeSecond_neg (kind : PricedKind) {η a : ℝ}
    (ha : a ∈ Set.Ioo 0 (maxArc U)) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    envelopeSecond kind U η a < 0 := by
  obtain ⟨hy,hQ⟩ := profile_domain kind ⟨ha.1.le,ha.2.le⟩ hη
  have hfirst := (radial_interior ha).2.2
  have hratio := price_comparison kind ha hη
  have hp := pricedFirst_neg hy hQ
  have hid : envelopeSecond kind U η a =
      pricedFirst kind.shift ((priceFactor kind η)^2) η (radialT U a)*
        (radialRatio (radialT U a) (radialK U a)-
          pricedRatio kind.shift ((priceFactor kind η)^2) η (radialT U a))*(radialFirst U a)^2 := by
    unfold envelopeSecond pricedSecond
    rw [radialSecond_eq_ratio ha]
    ring
  rw [hid]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp (sub_pos.mpr hratio))
    (sq_pos_of_pos hfirst)

theorem pricedEnvelope_continuousOn (kind : PricedKind) {η : ℝ} (hη0 : 0 ≤ η) :
    ContinuousOn (pricedEnvelope kind U η) (physicalDomain U) := by
  intro a ha
  exact ((envelopeProfile_continuousAt kind (closed_radial ha).2.2.1 hη0).comp
    (continuous_radialT U).continuousAt).continuousWithinAt

/-- Full physical interval, including a = 0 and the square-root endpoint. -/
theorem pricedEnvelope_concaveOn (kind : PricedKind) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    ConcaveOn ℝ (physicalDomain U) (pricedEnvelope kind U η) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (pricedEnvelope_continuousOn kind hη.1)
    (fun a ha => (hasDerivAt_pricedEnvelope kind (by
      have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη).hasDerivWithinAt)
    (fun a ha => (hasDerivAt_envelopeFirst kind (by
      have hi : a ∈ Set.Ioo 0 (maxArc U) := by simpa only [physicalDomain,interior_Icc] using ha
      exact ⟨hi.1.le,hi.2⟩) hη).hasDerivWithinAt)
  intro a ha
  apply (envelopeSecond_neg kind ?_ hη).le
  simpa only [physicalDomain,interior_Icc] using ha

theorem pricedEnvelope_le_tangent (kind : PricedKind) {η a₀ a : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (ha₀ : a₀ ∈ Set.Ico 0 (maxArc U)) (ha : a ∈ physicalDomain U) :
    pricedEnvelope kind U η a ≤
      pricedEnvelope kind U η a₀+envelopeFirst kind U η a₀*(a-a₀) := by
  have hc := pricedEnvelope_concaveOn kind hη
  have hd := hasDerivAt_pricedEnvelope kind ha₀ hη
  have ha₀' : a₀ ∈ physicalDomain U := ⟨ha₀.1,ha₀.2.le⟩
  by_cases hright : a₀ < a
  · have hs := hc.slope_le_of_hasDerivAt ha₀' ha hright hd
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr hright)).mp hs
    linarith
  · by_cases hleft : a < a₀
    · have hs := hc.le_slope_of_hasDerivAt ha ha₀' hleft hd
      rw [slope_def_field] at hs
      have hm := (le_div_iff₀ (sub_pos.mpr hleft)).mp hs
      nlinarith
    · have he : a=a₀ := le_antisymm (le_of_not_gt hright) (le_of_not_gt hleft)
      simp [he]

theorem pricedEnvelope_maximum (kind : PricedKind) {η a u : ℝ}
    (ha : a ∈ physicalDomain U) (hη : η ∈ Set.Icc (0 : ℝ) (3/10))
    (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity kind U a u-η*u ≤ pricedEnvelope kind U η a :=
  envelopeProfile_maximum kind (closed_radial ha).2.2.1 hη.1 (local_price ha hη).le u hu

theorem pricedEnvelope_isGreatest (kind : PricedKind) {η a : ℝ}
    (ha : a ∈ physicalDomain U) (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) :
    IsGreatest ((fun u => chordCapacity kind U a u-η*u) '' Set.Icc (0 : ℝ) (1/2))
      (pricedEnvelope kind U η a) :=
  envelopeProfile_isGreatest kind (closed_radial ha).2.2.1 hη.1 (local_price ha hη).le

theorem chordCapacity_le_tangent (kind : PricedKind) {η a₀ a u : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (3/10)) (ha₀ : a₀ ∈ Set.Ico 0 (maxArc U))
    (ha : a ∈ physicalDomain U) (hu : u ∈ Set.Icc (0 : ℝ) (1/2)) :
    chordCapacity kind U a u ≤
      pricedEnvelope kind U η a₀+envelopeFirst kind U η a₀*(a-a₀)+η*u := by
  have hm := pricedEnvelope_maximum kind ha hη hu
  have ht := pricedEnvelope_le_tangent kind hη ha₀ ha
  linarith only [hm,ht]

end
end DiskCovering.N23.Lower.Geometry.EarCurvature
