module

public import DiskCovering.N23.Lower.Geometry.TallFanPhaseSource
public import DiskCovering.N23.Lower.Geometry.TallFanPhase

@[expose] public section

/-! The fixed tall-center phase tangent is a bound on the complete
closed physical phase interval. Its stationary point is not assumed. -/
namespace DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate
open Energy.SupportCapacity Exact.Interval
noncomputable section

theorem phase_bound {d : Certificate} (h : check d=true)
    {p : ℝ} (hp : p∈Set.Icc (0 : ℝ) (1/2)) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.phase p-(d.eta : ℝ)*p≤(d.intercept : ℝ) := by
  obtain ⟨hq0,hq1,hv0,hv1,hs0,hsqrt,hr0,hval,hgate⟩:=check_facts h
  have hc:=h
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  have hs:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.1.1.2
  have hcos:=Energy.SupportCapacity.TangentCertificate.checkCosPi_sound hc.1.2
  have hv:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hc.2
  have hq : (d.phase : ℝ)∈Set.Icc (0 : ℝ) (1/2) := by
    refine ⟨by exact_mod_cast hq0, ?_⟩
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hq1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hvR0 : (0 : ℝ)≤d.value := by exact_mod_cast hv0
  have hvR1 : (d.value : ℝ)≤1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hv1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hvalue : DiskCovering.N23.Lower.Geometry.TallFanPhase.phase d.phase≤(d.value : ℝ)/2 := by
    have hvalR : (d.sinPhase.hi : ℝ)≤(53/50 : ℝ)*(d.sinValue.lo : ℝ) := by
      have hcast := (Rat.cast_le (K:=ℝ)).mpr hval
      norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
      exact hcast
    have hr : (2/DiskCovering.N23.Lower.Geometry.TallFanPhase.tall)*Real.sin (Real.pi*(d.phase : ℝ))≤
        Real.sin (Real.pi*(d.value : ℝ)) := by
      unfold DiskCovering.N23.Lower.Geometry.TallFanPhase.tall
      nlinarith only [hs.2,hv.1,hvalR]
    have hm:=Real.arcsin_le_arcsin hr
    rw [Real.arcsin_sin (by nlinarith only [hvR0,Real.pi_pos])
      (by nlinarith only [hvR1,Real.pi_pos])] at hm
    unfold DiskCovering.N23.Lower.Geometry.TallFanPhase.phase
    exact (div_le_iff₀ (show 0<2*Real.pi by positivity)).mpr (by nlinarith only [hm])
  have hr:=Exact.Interval.sqrt hsqrt
    (subBounds_contains (pointBounds_contains ((53/50 : ℚ)^2))
      (nonnegativePowBounds_contains hs0 hs 2))
  have hr' : Contains d.root (Jroot (DiskCovering.N23.Lower.Geometry.TallFanPhase.tall/2) (Real.pi*d.phase)) := by
    norm_num only [radicand,Jroot,DiskCovering.N23.Lower.Geometry.TallFanPhase.tall,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] at hr ⊢
    exact hr
  have hd:=scaleBounds_contains
    (mulBounds_contains hcos (positiveInvBounds_contains hr0 hr')) (1/2)
  have hd' : Contains (derivative d) (DiskCovering.N23.Lower.Geometry.TallFanPhase.phaseFirst d.phase) := by
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hd
    change Contains (derivative d)
      ((Real.cos (Real.pi*(d.phase : ℝ))*(Jroot (DiskCovering.N23.Lower.Geometry.TallFanPhase.tall/2)
        (Real.pi*d.phase))⁻¹)*(1/2 : ℝ)) at hd
    convert hd using 1
    change (Real.cos (Real.pi*(d.phase : ℝ))/Jroot (DiskCovering.N23.Lower.Geometry.TallFanPhase.tall/2+2-2)
      (Real.pi*d.phase))/2 = _
    rw [show DiskCovering.N23.Lower.Geometry.TallFanPhase.tall/2+2-2=DiskCovering.N23.Lower.Geometry.TallFanPhase.tall/2 by ring]
    ring
  have her:=subBounds_contains hd' (pointBounds_contains d.eta)
  have hpR : Contains ⟨-d.phase,1/2-d.phase⟩ (p-(d.phase : ℝ)) := by
    constructor <;> push_cast <;> linarith only [hp.1,hp.2]
  have herror:=(mulBounds_contains her hpR).2
  have ht:=DiskCovering.N23.Lower.Geometry.TallFanPhase.phase_le_tangent hq hp
  have hgateR : (d.value : ℝ)/2-(d.eta : ℝ)*(d.phase : ℝ)+((error d).hi : ℝ)≤
      (d.intercept : ℝ) := by exact_mod_cast hgate
  change (DiskCovering.N23.Lower.Geometry.TallFanPhase.phaseFirst d.phase-(d.eta : ℝ))*(p-(d.phase : ℝ))≤
    ((error d).hi : ℝ) at herror
  nlinarith only [hvalue,ht,herror,hgateR]

theorem tip_bound {b : ℚ} {s : Bounds}
    (hs : Energy.SupportCapacity.TangentCertificate.checkSinPi b s=true)
    (hb0 : 0≤b) (hb1 : b≤1/2) (hvalue : (25/53 : ℚ)≤s.lo) :
    DiskCovering.N23.Lower.Geometry.TallFanPhase.tip≤(b : ℝ) := by
  have hsin:=Energy.SupportCapacity.TangentCertificate.checkSinPi_sound hs
  have hb0R : (0 : ℝ)≤b := by exact_mod_cast hb0
  have hb1R : (b : ℝ)≤1/2 := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hb1
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hval : (25/53 : ℝ)≤(s.lo : ℝ) := by
    have hcast := (Rat.cast_le (K:=ℝ)).mpr hvalue
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hm:=Real.arcsin_le_arcsin (hval.trans hsin.1)
  rw [Real.arcsin_sin (by nlinarith only [hb0R,Real.pi_pos])
    (by nlinarith only [hb1R,Real.pi_pos])] at hm
  unfold DiskCovering.N23.Lower.Geometry.TallFanPhase.tip DiskCovering.N23.Lower.Geometry.TallFanPhase.tall
  apply (div_le_iff₀ Real.pi_pos).mpr
  norm_num only [one_div_div] at hm ⊢
  nlinarith only [hm]

end
end DiskCovering.N23.Lower.Geometry.TallFanPhaseCertificate
