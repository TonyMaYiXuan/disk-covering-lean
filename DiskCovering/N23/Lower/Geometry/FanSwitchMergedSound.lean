module

public import DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate
public import DiskCovering.N23.Lower.Geometry.MergedFanPhase
public import DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent
public import DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope

@[expose] public section

/-! Continuous soundness of the six prescribed merged fan-switch rows.
Only the original endpoint product, common owner and original signed
turn/phase resource are accepted from the physical parent domain. -/
namespace DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate
open Root (U gapCap)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry Exact.Interval
open Energy.SupportCapacity.TangentCertificate DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate
noncomputable section

theorem facts {d : Certificate} {n : ℚ} (h : check d n = true) : Facts d n := by
  rw [check,Bool.and_eq_true_iff] at h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).1

theorem point_checked {d : Certificate} {n : ℚ} (h : check d n = true) :
    DiskCovering.N23.Lower.Geometry.RepeatedNormalPointCertificate.check d.point = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem phase_ratio {d : Certificate} {n : ℚ} (h : check d n = true)
    {O A B : Point} (hO : 3*U ≤ length O)
    (hA : sqDist O A ≤ (2*U)^2) (hB : sqDist O B ≤ (2*U)^2)
    (hproduct : U^2*(d.product : ℝ) ≤ length A*length B) :
    (d.ratio : ℝ)*viewShare A B ≤ 2*DiskCovering.N23.Lower.Geometry.NNGeometry.mergedPhase U A B := by
  rcases facts h with ⟨hprod,hq,hqr,hθ,hθ₁,hbalance,hweight,hgate,hview,hsqrt,hprice,hbudget⟩
  have hr := Exact.Interval.sqrt hsqrt (pointBounds_contains d.product)
  have hprod0 : (0 : ℝ) ≤ d.product := by exact_mod_cast hprod
  have hsq := Real.sq_sqrt hprod0
  have hq0 : (0 : ℝ) < d.ratio := by exact_mod_cast hq
  have hqr' : (d.ratio : ℝ) ≤ d.root.lo := by exact_mod_cast hqr
  have hroot : (d.root.lo : ℝ)^2 ≤ d.product := by
    nlinarith only [hr.1,hsq,Real.sqrt_nonneg (d.product : ℝ),hq0,hqr']
  have hm := mul_le_mul_of_nonneg_left hroot (sq_nonneg U)
  have hp : U^2*(d.root.lo : ℝ)^2 ≤ length A*length B := hm.trans hproduct
  rw [check,Bool.and_eq_true_iff] at h
  have hs := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.2).2
  have hsin := checkSinPi_sound hs.1
  have hvs := checkSinPi_sound hs.2
  have hV : (viewMax : ℝ) ∈ Set.Ioc (0 : ℝ) (1/3) := by norm_num [viewMax]
  have hg : ((d.root.lo : ℝ) ≤ 2 ∧
      Real.sin ((d.ratio : ℝ)*Real.pi*(viewMax : ℝ)/2) ≤
        (d.root.lo : ℝ)*Real.sin (Real.pi*(viewMax : ℝ))/2) ∨
      (2 : ℝ) ≤ d.root.lo := by
    rcases hgate with hh | hh
    · left
      have hrat : (d.sine.hi : ℝ) ≤ (d.root.lo : ℝ)*(d.viewSine.lo : ℝ)/2 := by
        exact_mod_cast hh.2
      have hm := mul_le_mul_of_nonneg_left hvs.1 (hq0.le.trans hqr')
      have he : Real.pi*((d.ratio*viewMax/2 : ℚ) : ℝ) =
          (d.ratio : ℝ)*Real.pi*(viewMax : ℝ)/2 := by push_cast; ring
      rw [he] at hsin
      exact ⟨by exact_mod_cast hh.1, by linarith only [hsin.2,hrat,hm]⟩
    · exact Or.inr (by exact_mod_cast hh)
  have hv : (2/3 : ℝ) ≤ Real.sin (Real.pi*(viewMax : ℝ)) :=
    (show (2/3 : ℝ) ≤ (d.viewSine.lo : ℝ) by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hview).trans hvs.1
  exact DiskCovering.N23.Lower.Geometry.MergedFanPhase.actual_ratio hq0.le hqr' hV hg hv hO hA hB hp

theorem excludes {d : Certificate} {n : ℚ} (h : check d n = true)
    {a v p : ℝ} (ha : a ∈ physicalDomain U)
    (hnet : v-(d.point.eta : ℝ)*p ≤ DiskCovering.N23.Lower.Geometry.RepeatedNormalEnvelope.value d.point.eta a)
    (hratio : (d.ratio : ℝ)*v ≤ p)
    (hdemand : 1 ≤ 2*(eta : ℝ)+(DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price : ℝ)*
      (3*(gapCap : ℝ)-1)+4*(n : ℝ)+(d.limit : ℝ)+
        (v-(eta : ℝ)*p)+((d.weight : ℝ)-DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price)*a) : False := by
  rcases facts h with ⟨hprod,hq,hqr,hθ,hθ₁,hbalance,hweight,hgate,hview,hsqrt,hprice,hbudget⟩
  have hθ' : (d.theta : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hθ.le,by exact_mod_cast hθ₁⟩
  have hq' : (0 : ℝ) < d.ratio := by exact_mod_cast hq
  have hb : (d.theta : ℝ)*(d.point.eta : ℝ)*(d.ratio : ℝ)+1-d.theta =
      (eta : ℝ)*(d.ratio : ℝ) := by exact_mod_cast hbalance
  have hweighted := DiskCovering.N23.Lower.Geometry.NormalFanPhase.interpolated_net_of_bound hθ' hq' hb hnet hratio
  have hH := DiskCovering.N23.Lower.Geometry.RepeatedShadowTangent.affine_bound (point_checked h) hprice
    DiskCovering.N23.Lower.Geometry.CapEndpointEnvelope.maxArc_le_gapCap ha
  have hH' := mul_le_mul_of_nonneg_left hH hθ'.1
  have hw : (d.theta : ℝ)*(d.price : ℝ) =
      (d.weight : ℝ)-(DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price : ℝ) := by exact_mod_cast hweight
  have hwa := congrArg (fun t : ℝ => t*a) hw
  have hfinal : 2*(eta : ℝ)+(DiskCovering.N23.Lower.Geometry.FanSwitchPriceCertificate.price : ℝ)*(3*(gapCap : ℝ)-1)+
      4*(n : ℝ)+(d.limit : ℝ)+(d.theta : ℝ)*(d.cost : ℝ) < 1 := by exact_mod_cast hbudget
  nlinarith only [hweighted,hH',hwa,hfinal,hdemand]

end
end DiskCovering.N23.Lower.Geometry.FanSwitchMergedCertificate
