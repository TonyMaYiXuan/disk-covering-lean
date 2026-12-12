module

public import DiskCovering.N23.Lower.Geometry.NormalAnchorSource
public import DiskCovering.N23.Lower.Geometry.NormalHomogeneousActual

@[expose] public section

/-! A fixed rational point gate feeds the full homogeneous normal-face
theorem, with its original endpoint and chord phase. -/
namespace DiskCovering.N23.Lower.Geometry.NormalAnchor
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg)

open Exact.Interval Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry Energy.SupportCapacity.TangentCertificate
noncomputable section

def realDenominator (d : Certificate) : ℝ :=
  6*((d.q : ℝ)*(Real.cos (Real.pi*(d.q : ℝ))/Real.sin (Real.pi*(d.q : ℝ)))+
    (d.y : ℝ)*(Real.cos (Real.pi*(d.y : ℝ))/Real.sin (Real.pi*(d.y : ℝ))))

theorem bounds {d : Certificate} (h : check d = true) :
    2*Real.sin (Real.pi*(d.q : ℝ))*Real.sin (Real.pi*(d.y : ℝ)) ≤ Real.sin (Real.pi/3) ∧
    DiskCovering.N23.Lower.Geometry.NormalHomogeneous.beta (Real.pi*(d.q : ℝ)) (Real.pi*(d.y : ℝ)) ≤ (d.betaUpper : ℝ) ∧
    DiskCovering.N23.Lower.Geometry.NormalHomogeneous.gamma (Real.pi*(d.q : ℝ)) (Real.pi*(d.y : ℝ)) ≤ (d.gammaUpper : ℝ) := by
  obtain ⟨hq0,hq1,hy0,hy1,hqs,hys,hden,hprod,hbeta,hgamma⟩ := facts h
  have hc := h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hsq := checkSinPi_sound hc.1.1.1.1.2
  have hcq := checkCosPi_sound hc.1.1.1.2
  have hsy := checkSinPi_sound hc.1.1.2
  have hcy := checkCosPi_sound hc.1.2
  have hst := checkSinPi_sound hc.2
  have hctq := mulBounds_contains hcq (positiveInvBounds_contains hqs hsq)
  have hcty := mulBounds_contains hcy (positiveInvBounds_contains hys hsy)
  have hd : Contains (denominator d) (realDenominator d) := by
    have hh := scaleBounds_contains (addBounds_contains
      (scaleBounds_contains hctq d.q) (scaleBounds_contains hcty d.y)) 6
    change Contains (denominator d) _ at hh
    convert hh using 1
    norm_num only [realDenominator, div_eq_mul_inv, Rat.cast_ofNat]
    ring
  have hdpos : 0 < realDenominator d :=
    (show (0 : ℝ) < ((denominator d).lo : ℝ) by exact_mod_cast hden).trans_le hd.1
  have hdenEq : DiskCovering.N23.Lower.Geometry.NormalHomogeneous.phaseDenominator (Real.pi*(d.q : ℝ)) (Real.pi*(d.y : ℝ)) =
      (Real.pi/6)*realDenominator d := by
    unfold DiskCovering.N23.Lower.Geometry.NormalHomogeneous.phaseDenominator DiskCovering.N23.Lower.Geometry.NormalHomogeneous.elastic realDenominator
    ring
  have hb := (mulBounds_contains hctq (positiveInvBounds_contains hden hd)).2
  have hg := (mulBounds_contains hcty (positiveInvBounds_contains hden hd)).2
  have hbeq : DiskCovering.N23.Lower.Geometry.NormalHomogeneous.beta (Real.pi*(d.q : ℝ)) (Real.pi*(d.y : ℝ)) =
      (Real.cos (Real.pi*(d.q : ℝ))/Real.sin (Real.pi*(d.q : ℝ)))*(realDenominator d)⁻¹ := by
    unfold DiskCovering.N23.Lower.Geometry.NormalHomogeneous.beta
    rw [hdenEq]
    field_simp [Real.pi_ne_zero,hdpos.ne']
  have hgeq : DiskCovering.N23.Lower.Geometry.NormalHomogeneous.gamma (Real.pi*(d.q : ℝ)) (Real.pi*(d.y : ℝ)) =
      (Real.cos (Real.pi*(d.y : ℝ))/Real.sin (Real.pi*(d.y : ℝ)))*(realDenominator d)⁻¹ := by
    unfold DiskCovering.N23.Lower.Geometry.NormalHomogeneous.gamma
    rw [hdenEq]
    field_simp [Real.pi_ne_zero,hdpos.ne']
  have hp := (scaleBounds_contains (mulBounds_contains hsq hsy) 2).2
  have hpR : ((product d).hi : ℝ) ≤ (d.sinThreshold.lo : ℝ) := by exact_mod_cast hprod
  have hbR : ((beta d).hi : ℝ) ≤ (d.betaUpper : ℝ) := by exact_mod_cast hbeta
  have hgR : ((gamma d).hi : ℝ) ≤ (d.gammaUpper : ℝ) := by exact_mod_cast hgamma
  refine ⟨?_,?_,?_⟩
  · have ht : (d.sinThreshold.lo : ℝ) ≤ Real.sin (Real.pi/3) := by
      have h := hst.1
      norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,one_mul] at h ⊢
      exact h
    norm_num only [Rat.cast_ofNat] at hp
    change (Real.sin (Real.pi*(d.q : ℝ))*Real.sin (Real.pi*(d.y : ℝ)))*(2:ℝ) ≤
      ((product d).hi : ℝ) at hp
    nlinarith only [hp,hpR,ht]
  · rw [hbeq]
    exact hb.trans hbR
  · rw [hgeq]
    exact hg.trans hgR

theorem actual {d : Certificate} (h : check d = true) {A B : Point} {a p : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hA : U < length A) (hE : viewShare A B ≤ E U a p)
    (hphase : Real.sin (Real.pi*p) = edgeLength A B/(2*U)) :
    viewShare A B ≤ (d.betaUpper : ℝ)*(Real.arcsin (U/length A)/Real.pi)+(d.gammaUpper : ℝ)*p := by
  obtain ⟨hq0,hq1,hy0,hy1,_⟩ := facts h
  have hq0R : (0 : ℝ) < d.q := by exact_mod_cast hq0
  have hq1R : (d.q : ℝ) < 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hq1
  have hy0R : (0 : ℝ) < d.y := by exact_mod_cast hy0
  have hy1R : (d.y : ℝ) < 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr hy1
  have hq : Real.pi*(d.q : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.pi/2) := by
    constructor <;> nlinarith only [Real.pi_pos,hq0R,hq1R]
  have hy : Real.pi*(d.y : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.pi/2) := by
    constructor <;> nlinarith only [Real.pi_pos,hy0R,hy1R]
  obtain ⟨hproduct,hb,hg⟩ := bounds h
  have hn := DiskCovering.N23.Lower.Geometry.NormalHomogeneous.actual_normal ha hp hA hE hphase hq hy hproduct
  have hx : 0 ≤ Real.arcsin (U/length A)/Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    have hr : 0 ≤ U/length A := div_nonneg U_pos.le (length_nonneg A)
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
  have hb' := mul_le_mul_of_nonneg_right hb hx
  have hg' := mul_le_mul_of_nonneg_right hg hp.1
  linarith only [hn,hb',hg']

end
end DiskCovering.N23.Lower.Geometry.NormalAnchor
