module

public import DiskCovering.N23.Lower.R1.CappedScalarSource
public import DiskCovering.N23.Lower.R1.FiveRootIntervalSound
public import DiskCovering.N23.Lower.Geometry.ShadowTangentSound
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseExact

@[expose] public section

/-! Soundness of the capped scalar affine-line certificates. The finite
record never contains a real inequality. Each real function and every
global supporting line are reconstructed from the analytic providers. -/

namespace DiskCovering.N23.R1.CappedScalarSound

open DiskCovering.Interval SupportCapacity SupportCapacity.TangentCertificate Geometry
open CappedScalarSource
noncomputable section

def atomValue : Atom → ℝ → ℝ
  | .basic d => basicCapacity d.kind U
  | .normal d => pricedEnvelope .E U d.eta
  | .repeated d => RepeatedNormalEnvelope.value d.eta
  | .oneEnd _ => OneCapEnvelope.allowance
  | .phase η k _ => fun _ => SharedEarPhase.phaseMaximum η k
  | .constant q => fun _ => q
  | .linear => id

def value (ds : List Term) (a : ℝ) : ℝ :=
  (ds.map (fun d => (d.weight : ℝ)*atomValue d.atom a)).sum

private theorem basic_concave {d : TangentCertificate.Certificate}
    (hk : d.kind=.F ∨ d.kind=.C ∨ d.kind=.G ∨ d.kind=.D) :
    ConcaveOn ℝ (physicalDomain U) (basicCapacity d.kind U) := by
  rcases hk with h | h | h | h
  · simpa only [h] using SharedEarShadow.concaveOn_normal
  · simpa only [h] using SharedEarShadow.concaveOn_wide
  · rw [h]
    exact ThirdRadius.concaveOn_capacity (by simp [ThirdRadius.Admissible]) U_pos U_lt_third
  · rw [h]
    exact ThirdRadius.concaveOn_capacity (by simp [ThirdRadius.Admissible]) U_pos U_lt_third

private theorem basic_tangent {d : TangentCertificate.Certificate}
    (hd : TangentCertificate.check upperRadiusQ gapCap d=true)
    (hk : d.kind=.F ∨ d.kind=.C ∨ d.kind=.G ∨ d.kind=.D)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    basicCapacity d.kind U a ≤ (d.value : ℝ)+basicFirst d.kind U d.anchor*(a-d.anchor) := by
  obtain ⟨_,_,_,_,_,_,_,_,hX,_,_,_,_,_,_⟩ := TangentCertificate.check_facts hd
  have hat := anchor_mem_third hd U_lt_third
  have hx := shifted_contains hd
  have hc : (0 : ℝ) < d.kind.span := d.kind.parameters.1
  have hXR : (d.kind.span : ℝ) < radialT U d.anchor-(d.kind.shift : ℝ) :=
    (show (d.kind.span : ℝ) < ((shifted upperRadiusQ d).lo : ℝ) by
      exact_mod_cast hX).trans_le hx.1
  have hderiv : HasDerivAt (basicCapacity d.kind U)
      (basicFirst d.kind U d.anchor) d.anchor :=
    (hasDerivAt_profile hc hXR).comp (d.anchor : ℝ)
      (hasDerivAt_radialT U_pos.ne' (EarCurvature.radicand_pos hat))
  exact (ConcaveSupportCertificate.le_tangent (basic_concave hk)
    ⟨hat.1,hat.2.le⟩ ha hderiv).trans
      (add_le_add_left (value_upper_checked hd) _)

private theorem oneEnd_tangent {d : OneCapPriceCertificate.CapPoint}
    (hd : OneCapPriceCertificate.capCheck d=true) {a : ℝ} (ha : a ∈ physicalDomain U) :
    ∃ s : ℝ, Contains (atomSlope (.oneEnd d)) s ∧
      OneCapEnvelope.allowance a ≤ (atomUpper (.oneEnd d) : ℝ)+s*(a-d.normal.anchor) := by
  let x := (d.normal.anchor : ℝ)
  let v := (Real.sin (Real.pi*x)*radialT U x*
    ((OneCapEnvelope.distance x)^2+9*U^2-1)*U)/
    (4*radialRoot U x*(OneCapEnvelope.distance x)^2*
      OneCapEnvelope.profileRoot (OneCapEnvelope.distance x))
  let s := 1/2-v
  have hx := EarPriceCertificate.anchor_mem (OneCapPriceCertificate.cap_parts hd).1
  have hr := OneCapEnvelope.distance_mem ⟨hx.1,hx.2.le⟩
  have hp := OneCapEnvelope.profile_le_tangent hr (OneCapEnvelope.distance_mem ha)
  have hR := OneCapEnvelope.distance_le_tangent hx ha
  have hm := mul_le_mul_of_nonpos_left
    (show U*radialFirst U x*(a-x) ≤ OneCapEnvelope.distance a-OneCapEnvelope.distance x by
      linarith only [hR]) (OneCapEnvelope.profileFirst_nonpos hr)
  have he := OneCapEnvelope.first_eq hx
  change envelopeFirst .E U (1/8) x+1/2+
      OneCapEnvelope.profileFirst (OneCapEnvelope.distance x)*(U*radialFirst U x)=
    envelopeFirst .E U (1/8) x+1/2-v at he
  have hvalue := OneCapPriceCertificate.cap_profile_upper hd
  have hs := subBounds_contains (pointBounds_contains (1/2 : ℚ))
    (OneCapPriceCertificate.capNegative_contains hd)
  refine ⟨s,?_,?_⟩
  · simpa only [atomSlope,s,v,x,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hs
  · dsimp only [atomUpper,OneCapEnvelope.allowance,s,x] at *
    push_cast
    have hdv : OneCapEnvelope.profileFirst (OneCapEnvelope.distance x) *
        (U*radialFirst U x) = -v := by linarith only [he]
    have hprod := congrArg (fun y : ℝ => y*(a-x)) hdv
    nlinarith only [hp,hm,hprod,hvalue]

theorem atom_tangent {d : Atom} (hd : atomCheck d=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    ∃ s : ℝ, Contains (atomSlope d) s ∧
      atomValue d a ≤ (atomUpper d : ℝ)+s*(a-atomAnchor d) := by
  cases d with
  | basic d =>
    obtain ⟨hd,hk⟩ := Bool.and_eq_true_iff.mp hd
    have hk' := of_decide_eq_true hk
    refine ⟨basicFirst d.kind U d.anchor,?_,basic_tangent hd hk' ha⟩
    have h := scaleBounds_contains (ShadowTangentSound.negativeSlope_contains hd) (-1)
    simpa only [atomSlope,Rat.cast_neg,Rat.cast_one,neg_mul,mul_neg,mul_one,one_mul,neg_neg] using h
  | normal d =>
    obtain ⟨hd,hk⟩ := Bool.and_eq_true_iff.mp hd
    have hk' : d.kind=.E := of_decide_eq_true hk
    have ht := EarCurvature.pricedEnvelope_le_tangent .E
      (EarPriceCertificate.eta_mem hd) (EarPriceCertificate.anchor_mem hd) ha
    have hv := EarPriceCertificate.envelope_upper hd
    rw [hk'] at hv
    have hs := scaleBounds_contains (EarPriceCertificate.negativeSlope_sound hd) (-1)
    rw [hk'] at hs
    refine ⟨envelopeFirst .E U d.eta d.anchor,?_,?_⟩
    · simpa only [atomSlope,Rat.cast_neg,Rat.cast_one,neg_mul,mul_neg,mul_one,one_mul,neg_neg] using hs
    · dsimp only [atomValue,atomUpper,atomAnchor]
      push_cast
      linarith only [ht,hv]
  | repeated d =>
    have ht := RepeatedNormalEnvelope.value_le_tangent
      (RepeatedNormalPriceCertificate.eta_mem hd)
      (RepeatedNormalPriceCertificate.anchor_mem hd) ha
    have hv := RepeatedNormalPriceCertificate.envelope_upper hd
    have hs := scaleBounds_contains (RepeatedNormalPriceCertificate.negativeSlope_sound hd) (-1)
    refine ⟨RepeatedNormalEnvelope.first d.eta d.anchor,?_,?_⟩
    · simpa only [atomSlope,Rat.cast_neg,Rat.cast_one,neg_mul,mul_neg,mul_one,one_mul,neg_neg] using hs
    · exact ht.trans (add_le_add_left hv _)
  | oneEnd d => exact oneEnd_tangent hd ha
  | phase η k c =>
    have h := FiveRootIntervalSound.expression_sound hd
      (show Contains ⟨0,0⟩ (0 : ℝ) by constructor <;> norm_num)
    have he : FiveRootIntervalSound.evaluate (phaseExpression η k) 0=
        SharedEarPhase.phaseMaximum η k := by
      simp only [phaseExpression,FiveRootIntervalSound.evaluate,SharedEarPhase.phaseMaximum]
      push_cast
      ring
    rw [he] at h
    refine ⟨0,(by simpa only [atomSlope, sumLines, Rat.cast_zero] using! pointBounds_contains 0),?_⟩
    simpa only [atomValue,atomUpper,zero_mul,add_zero] using h.2
  | constant q =>
    exact ⟨0,(by simpa only [atomSlope, sumLines, Rat.cast_zero] using! pointBounds_contains 0),by simp only [atomValue,atomUpper,zero_mul,add_zero,le_refl]⟩
  | linear =>
    exact ⟨1,(by simpa only [atomSlope, sumLines, Rat.cast_one] using! pointBounds_contains 1),by
      simp only [atomValue,atomUpper,atomAnchor,id_eq,Rat.cast_zero,sub_zero,one_mul,zero_add,le_refl]⟩

theorem atom_line {d : Atom} (hd : atomCheck d=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    ∃ b s : ℝ, Contains (atomLine d).intercept b ∧ Contains (atomLine d).slope s ∧
      atomValue d a ≤ b+s*a := by
  obtain ⟨s,hs,ht⟩ := atom_tangent hd ha
  refine ⟨(atomUpper d : ℝ)-s*(atomAnchor d : ℝ),s,?_,hs,?_⟩
  · exact subBounds_contains (pointBounds_contains (atomUpper d))
      (scaleBounds_contains hs (atomAnchor d))
  · nlinarith only [ht]

theorem term_line {d : Term} (hd : termCheck d=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    ∃ b s : ℝ, Contains (termLine d).intercept b ∧ Contains (termLine d).slope s ∧
      (d.weight : ℝ)*atomValue d.atom a ≤ b+s*a := by
  obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp hd
  have hw' : (0 : ℝ) ≤ d.weight := by exact_mod_cast (of_decide_eq_true hw : 0 ≤ d.weight)
  obtain ⟨b,s,hb,hs,ht⟩ := atom_line hc ha
  refine ⟨b*(d.weight : ℝ),s*(d.weight : ℝ),
    scaleBounds_contains hb d.weight,scaleBounds_contains hs d.weight,?_⟩
  have h := mul_le_mul_of_nonneg_left ht hw'
  nlinarith only [h]

theorem sum_line {ds : List Term} (hd : ds.all termCheck=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) :
    ∃ b s : ℝ, Contains (sumLines ds).intercept b ∧ Contains (sumLines ds).slope s ∧
      value ds a ≤ b+s*a := by
  induction ds with
  | nil => exact ⟨0,0,(by simpa only [atomSlope, sumLines, Rat.cast_zero] using! pointBounds_contains 0),(by simpa only [atomSlope, sumLines, Rat.cast_zero] using! pointBounds_contains 0),by simp [value]⟩
  | cons d ds ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hd
    obtain ⟨b,s,hb,hs,ht⟩ := term_line hd.1 ha
    obtain ⟨c,t,hc,ht',hu⟩ := ih hd.2
    refine ⟨b+c,s+t,addBounds_contains hb hc,addBounds_contains hs ht',?_⟩
    simp only [value,List.map_cons,List.sum_cons] at *
    nlinarith only [ht,hu]

theorem soundOn {ds : List Term} {lo hi bound : ℚ}
    (hd : CappedScalarSource.checkOn ds lo hi bound=true)
    {a : ℝ} (ha : a ∈ physicalDomain U) (hlo : (lo : ℝ) ≤ a) (hhi : a ≤ (hi : ℝ)) :
    value ds a ≤ (bound : ℝ) := by
  obtain ⟨hc,hb⟩ := Bool.and_eq_true_iff.mp hd
  have hbound : (upperOn ds lo hi : ℝ) ≤ (bound : ℝ) := by
    exact_mod_cast (of_decide_eq_true hb : upperOn ds lo hi ≤ bound)
  obtain ⟨b,s,hintercept,hs,ht⟩ := sum_line hc ha
  have hbox : Contains ⟨lo,hi⟩ a := ⟨hlo,hhi⟩
  have hm := (mulBounds_contains hs hbox).2
  have hupper : b+s*a ≤ (upperOn ds lo hi : ℝ) := by
    dsimp only [upperOn]
    push_cast
    linarith only [hintercept.2,hm]
  exact ht.trans (hupper.trans hbound)

theorem sound {ds : List Term} {bound : ℚ}
    (hd : CappedScalarSource.check ds bound=true) {a : ℝ} (ha : a ∈ physicalDomain U) :
    value ds a ≤ (bound : ℝ) :=
  soundOn hd ha (by simpa only [Rat.cast_zero] using ha.1)
    (ha.2.trans CapEndpointEnvelope.maxArc_le_gapCap)

end
end DiskCovering.N23.R1.CappedScalarSound
