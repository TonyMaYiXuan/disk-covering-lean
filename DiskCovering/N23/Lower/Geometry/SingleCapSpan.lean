module

public import DiskCovering.Exact.Interval.ScalarTrigInterval
public import DiskCovering.N23.Lower.Geometry.SingleCapSpanCheck
public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile
public import DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope
public import DiskCovering.N23.Lower.Geometry.TallFanPhase

@[expose] public section

/-! Fixed radial thresholds and the exact secant/tangent reduction of
the same-witness half-chord projection. No angle is rounded before the
continuous inequalities are established. -/
namespace DiskCovering.N23.Lower.Geometry.SingleCapSpan
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Exact.Interval DiskCovering.N23.Lower.Geometry.SingleCapSpanData DiskCovering.N23.Lower.Geometry.SingleCapSpanCheck
noncomputable section

theorem four_tall {p : Point} {δ : ℝ}
    (hδ : δ∈Set.Icc (263/1000 : ℝ) (1/2))
    (hquad : 1+(length p)^2-2*length p*Real.cos (Real.pi*δ)≤(3*U)^2) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U<length p := by
  have hc:=Energy.SupportCapacity.TangentCertificate.checkCosPi_sound fourCos_checked
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hc
  have hm:=Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0≤Real.pi*(263/1000))
    (by nlinarith only [hδ.2,Real.pi_pos] : Real.pi*δ≤Real.pi)
    (by nlinarith only [hδ.1,Real.pi_pos] : Real.pi*(263/1000)≤Real.pi*δ)
  have h₁ : DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U≤(fourCos.hi : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr fixed_comparisons.1
    norm_num only [DiskCovering.N23.Lower.Geometry.TallFanPhase.tall, U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have h₂ : (3*U)^2<1+(DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U)^2-
      2*(DiskCovering.N23.Lower.Geometry.TallFanPhase.tall*U)*(fourCos.hi : ℝ) := by
    have hcast := (Rat.cast_lt (K:=ℝ)).mpr fixed_comparisons.2.1
    norm_num only [DiskCovering.N23.Lower.Geometry.TallFanPhase.tall, U, Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    linarith only [hcast]
  apply DiskCovering.N23.Lower.Geometry.TwoAnchorRadial.radius_gt_of_quadratic hquad
    (mul_nonneg (by norm_num [DiskCovering.N23.Lower.Geometry.TallFanPhase.tall]) U_pos.le) h₁ _ h₂
  exact hm.trans hc.2

theorem omega_le {a : ℝ} (ha : a∈physicalDomain U) :
    DiskCovering.N23.Lower.Geometry.AdjacentFanEnvelope.value a≤(21/50 : ℝ) := by
  have hT:=DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial ha
  have hc:=Energy.SupportCapacity.TangentCertificate.checkCosPi_sound omegaCos_checked
  have hcR : (omegaCos.hi : ℝ)<1/4 := by
    have hcast := (Rat.cast_lt (K:=ℝ)).mpr fixed_comparisons.2.2.1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have harg : Real.cos (Real.pi*(21/50))≤(radialT U a-1)/8 := by
    norm_num only [Rat.cast_div,Rat.cast_ofNat] at hc
    linarith only [hc.2,hcR,hT.2.2.1]
  have h:=Real.arccos_le_arccos harg
  rw [Real.arccos_cos (by positivity)
    (by nlinarith only [Real.pi_pos] : Real.pi*(21/50)≤Real.pi)] at h
  exact (div_le_iff₀ Real.pi_pos).mpr (by
    change Real.arccos ((radialT U a-1)/8)≤(21/50)*Real.pi
    simpa only [mul_comm] using h)

theorem sine_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=Real.cos) (f'':=fun x=>-Real.sin x)
    (convex_Icc _ _) Real.continuous_sin.continuousOn
  · intro x _
    exact (Real.hasDerivAt_sin x).hasDerivWithinAt
  · intro x _
    exact (Real.hasDerivAt_cos x).hasDerivWithinAt
  · intro x hx
    have hi : x∈Set.Ioo (0 : ℝ) Real.pi := by simpa only [interior_Icc] using hx
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hi.1.le hi.2.le)

theorem projection_secant {δ : ℝ} (hδ : δ∈Set.Icc (401/1000 : ℝ) (21/50)) :
    4*(projectionLo.lo : ℝ)+(projectionSlope : ℝ)*(δ-401/1000)≤
      4*Real.sin (Real.pi*(δ-1/20)) := by
  let t : ℝ:=(δ-401/1000)/(19/1000)
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hδ.1) (by norm_num)
  have ht1 : t≤1 := by dsimp only [t];linarith only [hδ.2]
  have hs:=sine_concave.2
    (show Real.pi*(351/1000)∈Set.Icc (0 : ℝ) Real.pi by
      constructor <;> nlinarith only [Real.pi_pos])
    (show Real.pi*(37/100)∈Set.Icc (0 : ℝ) Real.pi by
      constructor <;> nlinarith only [Real.pi_pos])
    (show 0≤1-t by linarith only [ht1]) ht0 (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at hs
  have he : (1-t)*(Real.pi*(351/1000))+t*(Real.pi*(37/100))=Real.pi*(δ-1/20) := by
    dsimp only [t]
    ring
  rw [he] at hs
  have hl:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound projectionLo_checked
  have hh:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound projectionHi_checked
  have h₀:=mul_le_mul_of_nonneg_left hl.1 (show 0≤1-t by linarith only [ht1])
  have h₁:=mul_le_mul_of_nonneg_left hh.1 ht0
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at h₀ h₁
  have hc : (projectionSlope : ℝ)=4*((projectionHi.lo : ℝ)-(projectionLo.lo : ℝ))/(19/1000) := by
    norm_num [projectionSlope,projectionHi,projectionLo]
  rw [hc]
  dsimp only [t] at hs h₀ h₁
  nlinarith only [hs,h₀,h₁]

theorem projection_tangent {p : ℝ} (hp : p∈Set.Icc (0 : ℝ) (1/2)) :
    Real.sin (Real.pi*(p+1/20))≤(projectionPhaseSin.hi : ℝ)+
      (projectionDerivative.hi : ℝ)*p-(projectionDerivative.lo : ℝ)*(1663/5000) := by
  have ht:=Energy.Analytic.ConcaveSupportCertificate.le_tangent sine_concave
    (show Real.pi*(1913/5000)∈Set.Icc (0 : ℝ) Real.pi by
      constructor <;> nlinarith only [Real.pi_pos])
    (show Real.pi*(p+1/20)∈Set.Icc (0 : ℝ) Real.pi by
      constructor <;> nlinarith only [hp.1,hp.2,Real.pi_pos])
    (Real.hasDerivAt_sin (Real.pi*(1913/5000)))
  have hs:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound projectionPhaseSin_checked
  have hc:=Energy.SupportCapacity.TangentCertificate.checkCosPi_sound projectionPhaseCos_checked
  have hd:=mulBounds_contains Exact.Interval.ScalarTrigInterval.pi_contains hc
  have he : Exact.Interval.mulBounds Exact.Interval.ScalarTrigInterval.piBounds projectionPhaseCos=projectionDerivative := by
    decide +kernel
  rw [he] at hd
  have hp':=mul_le_mul_of_nonneg_right hd.2 hp.1
  have hq:=mul_le_mul_of_nonneg_right hd.1 (show (0 : ℝ)≤1663/5000 by norm_num)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs hc hd hp' hq
  nlinarith only [ht,hs.2,hp',hq]

theorem projection_price {δ p l : ℝ}
    (hδ : δ∈Set.Icc (401/1000 : ℝ) (21/50))
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hl : 0≤l)
    (hprojection : 4*Real.sin (Real.pi*(δ-1/20))+
      l*Real.sin (Real.pi/20)≤3+Real.sin (Real.pi*(p+1/20))) :
    δ≤(199219/500000 : ℝ)-(29339/1000000)*l+(212423/1000000)*p := by
  obtain ⟨_,_,_,ha,_,hd,hγ,hconst,_⟩:=fixed_comparisons
  have haR : 0<(projectionSlope : ℝ) := by exact_mod_cast ha
  have hdR : (projectionDerivative.hi : ℝ)≤(projectionSlope : ℝ)*(212423/1000000) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hd
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hγR : (projectionSlope : ℝ)*(29339/1000000)≤(projectionGamma.lo : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hγ
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hconstR : 3+(projectionPhaseSin.hi : ℝ)-
      (projectionDerivative.lo : ℝ)*(1663/5000)-4*(projectionLo.lo : ℝ)+
      (projectionSlope : ℝ)*(401/1000)≤(projectionSlope : ℝ)*(199219/500000) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hconst
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hg:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound projectionGamma_checked
  have hγmul:=mul_le_mul_of_nonneg_right (hγR.trans hg.1) hl
  have hdmul:=mul_le_mul_of_nonneg_right hdR hp.1
  have hs:=projection_secant hδ
  have ht:=projection_tangent hp
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hγmul
  rw [show Real.pi*(1/20)=Real.pi/20 by ring] at hγmul
  have hpay : (projectionSlope : ℝ)*δ≤(projectionSlope : ℝ)*
      ((199219/500000)-(29339/1000000)*l+(212423/1000000)*p) := by
    nlinarith only [hprojection,hs,ht,hγmul,hdmul,hconstR]
  exact (mul_le_mul_iff_of_pos_left haR).mp hpay

end
end DiskCovering.N23.Lower.Geometry.SingleCapSpan
