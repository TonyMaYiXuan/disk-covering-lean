module

public import DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice
public import DiskCovering.N23.Lower.Geometry.EarChordDistance
public import DiskCovering.Energy.Analytic.PolarEnvelope

@[expose] public section

/-! A continuous phase loss for a far endpoint of an actual normal
chord.  A single checked endpoint inequality at beta implies the whole
angle interval, by concavity of a difference of two sines.  For B >= 2
ordinary sine concavity gives the stronger factor B without a loss.
The original chord, actual phase and radial lower bound are kept.
No pointwise numerical saving is substituted for a global envelope.
-/
namespace DiskCovering.N23.Lower.Geometry.FarNormalPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def endpoint (ε B : ℝ) : ℝ :=
  B*Real.sin (Real.pi/3)-2*Real.sin ((B-ε)*Real.pi/6)

def endpointFirst (ε B : ℝ) : ℝ :=
  Real.sin (Real.pi/3)-Real.pi/3*Real.cos ((B-ε)*Real.pi/6)

theorem hasDerivAt_endpoint (ε B : ℝ) :
    HasDerivAt (endpoint ε) (endpointFirst ε B) B := by
  have h₁ := (hasDerivAt_id B).mul_const (Real.sin (Real.pi/3))
  have hi := (((hasDerivAt_id B).sub_const ε).mul_const Real.pi).div_const 6
  have h₂ := hi.sin.const_mul (2 : ℝ)
  convert h₁.sub h₂ using 1 <;> first | rfl | (simp only [endpointFirst,id_eq]; ring)

private theorem cosine_quarter_le_three_quarters : Real.cos (Real.pi/4)≤3/4 := by
  rw [Real.cos_pi_div_four]
  nlinarith only [Real.sqrt_nonneg (2 : ℝ),Real.sq_sqrt (show (0 : ℝ)≤2 by norm_num)]

private theorem sine_third_ge_five_sixths : (5/6 : ℝ)≤Real.sin (Real.pi/3) := by
  rw [Real.sin_pi_div_three]
  nlinarith only [Real.sqrt_nonneg (3 : ℝ),Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)]

theorem endpointFirst_nonneg {ε B : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤B-ε) (hB : B≤2) :
    0≤endpointFirst ε B := by
  have hangle0 : Real.pi/4≤(B-ε)*Real.pi/6 := by nlinarith [Real.pi_pos]
  have hangle1 : (B-ε)*Real.pi/6≤Real.pi := by nlinarith [Real.pi_pos]
  have hc : Real.cos ((B-ε)*Real.pi/6)≤3/4 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hangle1 hangle0).trans
      cosine_quarter_le_three_quarters
  have hm := mul_le_mul_of_nonneg_left hc (show 0≤Real.pi/3 by positivity)
  have hpi : Real.pi<(22/7 : ℝ) := by linarith [Real.pi_lt_d20]
  dsimp only [endpointFirst]
  linarith only [hm,hpi,sine_third_ge_five_sixths]

theorem endpoint_monotone {β ε : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤β-ε) :
    MonotoneOn (endpoint ε) (Set.Icc β 2) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (by unfold endpoint;fun_prop)
  · intro B hB
    exact (hasDerivAt_endpoint ε B).hasDerivWithinAt
  · intro B hB
    have hm : B∈Set.Icc β 2 := interior_subset hB
    exact endpointFirst_nonneg hε (by linarith only [hlo,hm.1]) hm.2

/-- This is the only trigonometric point premise. The finite input
provider proves it from a rational sine interval and squared comparison.
-/
theorem endpoint_nonneg_of_base {β ε B : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤β-ε) (hβ : β≤2)
    (hbase : (β-ε)*Real.pi/6≤Real.arcsin (Real.sqrt 3*β/4))
    (hB : B∈Set.Icc β 2) : 0≤endpoint ε B := by
  have hβ0 : 0≤β := by linarith only [hε,hlo]
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ)≤3 by norm_num)
  have hsle : Real.sqrt (3 : ℝ)≤2 := by nlinarith only [hs0,hs2]
  have hx0 : 0≤Real.sqrt 3*β/4 := by positivity
  have hx1 : Real.sqrt 3*β/4≤1 := by
    have hm := mul_le_mul hsle hβ hβ0 (by norm_num : (0 : ℝ)≤2)
    nlinarith only [hm]
  have ha0 : -(Real.pi/2)≤(β-ε)*Real.pi/6 := by
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two ha0
    (Real.arcsin_le_pi_div_two _) hbase
  rw [Real.sin_arcsin (by linarith only [hx0]) hx1] at hsin
  have he : 0≤endpoint ε β := by
    dsimp only [endpoint]
    rw [Real.sin_pi_div_three]
    nlinarith only [hsin]
  exact he.trans ((endpoint_monotone hε hlo) ⟨le_rfl,hβ⟩ hB hB.1)

def sineDifference (B ε θ : ℝ) : ℝ :=
  B*Real.sin θ-2*Real.sin ((B-ε)/2*θ)

def sineDifferenceFirst (B ε θ : ℝ) : ℝ :=
  B*Real.cos θ-(B-ε)*Real.cos ((B-ε)/2*θ)

def sineDifferenceSecond (B ε θ : ℝ) : ℝ :=
  -B*Real.sin θ+2*((B-ε)/2)^2*Real.sin ((B-ε)/2*θ)

theorem hasDerivAt_sineDifference (B ε θ : ℝ) :
    HasDerivAt (sineDifference B ε) (sineDifferenceFirst B ε θ) θ := by
  have hi := (hasDerivAt_id θ).const_mul ((B-ε)/2)
  have h := ((Real.hasDerivAt_sin θ).const_mul B).sub (hi.sin.const_mul (2 : ℝ))
  convert h using 1 <;> first | rfl | (simp only [sineDifferenceFirst,id_eq]; ring)

theorem hasDerivAt_sineDifferenceFirst (B ε θ : ℝ) :
    HasDerivAt (sineDifferenceFirst B ε) (sineDifferenceSecond B ε θ) θ := by
  have hi := (hasDerivAt_id θ).const_mul ((B-ε)/2)
  have h := ((Real.hasDerivAt_cos θ).const_mul B).sub (hi.cos.const_mul (B-ε))
  convert h using 1 <;> first | rfl | (simp only [sineDifferenceSecond,id_eq]; ring)

theorem sineDifferenceSecond_nonpos {B ε θ : ℝ}
    (hε : 0≤ε) (hB : B∈Set.Icc ε 2) (hθ : θ∈Set.Icc (0 : ℝ) (Real.pi/3)) :
    sineDifferenceSecond B ε θ≤0 := by
  let k := (B-ε)/2
  have hk0 : 0≤k := by dsimp only [k];linarith only [hB.1]
  have hk1 : k≤1 := by dsimp only [k];linarith only [hε,hB.2]
  have hkθ0 : 0≤k*θ := mul_nonneg hk0 hθ.1
  have hkθ : k*θ≤θ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) hθ.1]
  have hs : Real.sin (k*θ)≤Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hkθ0,Real.pi_pos])
      (by linarith only [hθ.2,Real.pi_pos]) hkθ
  have hs0 : 0≤Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith only [hθ.2,Real.pi_pos])
  have hcoef : 2*k^2≤B := by
    have hp := mul_nonneg hk0 (sub_nonneg.mpr hk1)
    have he : 2*k=B-ε := by dsimp only [k];ring
    nlinarith only [hp,he,hε]
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0≤2*k^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hcoef hs0
  change -B*Real.sin θ+2*k^2*Real.sin (k*θ)≤0
  linarith only [h₁,h₂]

theorem sineDifference_concave {B ε : ℝ}
    (hε : 0≤ε) (hB : B∈Set.Icc ε 2) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi/3)) (sineDifference B ε) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (by unfold sineDifference;fun_prop)
    (fun θ _=>(hasDerivAt_sineDifference B ε θ).hasDerivWithinAt)
    (fun θ _=>(hasDerivAt_sineDifferenceFirst B ε θ).hasDerivWithinAt)
  intro θ hθ
  exact sineDifferenceSecond_nonpos hε hB (interior_subset hθ)

theorem sineDifference_nonneg {β ε B θ : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤β-ε) (hβ : β≤2)
    (hbase : (β-ε)*Real.pi/6≤Real.arcsin (Real.sqrt 3*β/4))
    (hB : B∈Set.Icc β 2) (hθ : θ∈Set.Icc (0 : ℝ) (Real.pi/3)) :
    0≤sineDifference B ε θ := by
  have hB' : B∈Set.Icc ε 2 := ⟨by linarith only [hlo,hB.1],hB.2⟩
  have he : sineDifference B ε (Real.pi/3)=endpoint ε B := by
    dsimp only [sineDifference,endpoint]
    rw [show (B-ε)/2*(Real.pi/3)=(B-ε)*Real.pi/6 by ring]
  have hh := Energy.Analytic.PolarEnvelope.concave_chord_lower (sineDifference_concave hε hB')
    (by positivity : (0 : ℝ)<Real.pi/3) hθ
    (show (0 : ℝ)≤sineDifference B ε 0 by simp [sineDifference])
    (show (0 : ℝ)≤sineDifference B ε (Real.pi/3) by
      rw [he]
      exact endpoint_nonneg_of_base hε hlo hβ hbase hB)
  simpa only [sub_zero,sub_self,zero_div,zero_mul,zero_add] using hh

private theorem sine_half_chord {θ : ℝ} (hθ : θ∈Set.Icc (0 : ℝ) (Real.pi/2)) :
    2*θ≤Real.pi*Real.sin θ := by
  have hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi/2)) Real.sin := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    exact DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
      ⟨hx.1,by linarith only [hx.2,Real.pi_pos]⟩
      ⟨hy.1,by linarith only [hy.2,Real.pi_pos]⟩ ha hb hab
  have h := Energy.Analytic.PolarEnvelope.concave_chord_lower hc
    (by positivity : (0 : ℝ)<Real.pi/2) hθ le_rfl le_rfl
  rw [Real.sin_zero,Real.sin_pi_div_two] at h
  have he : (0 : ℝ)+(1-0)/(Real.pi/2-0)*(θ-0)=2*θ/Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at h
  simpa only [mul_comm (Real.sin θ) Real.pi] using (div_le_iff₀ Real.pi_pos).mp h

private theorem large_factor_phase {B θ u : ℝ}
    (hB : 2≤B) (hθ : θ∈Set.Icc (0 : ℝ) (Real.pi/3))
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hsin : B*Real.sin θ/2≤Real.sin (Real.pi*u)) :
    B*θ/2≤Real.pi*u := by
  have hB0 : 0<B := by linarith only [hB]
  have hline := sine_half_chord
    (show θ∈Set.Icc (0 : ℝ) (Real.pi/2) from
      ⟨hθ.1,by linarith only [hθ.2,Real.pi_pos]⟩)
  have hmul := mul_le_mul_of_nonneg_left hline hB0.le
  have hbSin : B*Real.sin θ≤2 := by linarith only [hsin,Real.sin_le_one (Real.pi*u)]
  have hpiMul := mul_le_mul_of_nonneg_left hbSin Real.pi_pos.le
  have hX : B*θ/2∈Set.Icc (0 : ℝ) (Real.pi/2) :=
    ⟨div_nonneg (mul_nonneg hB0.le hθ.1) (by norm_num),
      by nlinarith only [hmul,hpiMul]⟩
  have ht0 : 0≤2/B := by positivity
  have ht1 : 2/B≤1 := (div_le_one hB0).mpr hB
  have hh := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_concaveOn.2
    (show (0 : ℝ)∈Set.Icc (0 : ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show B*θ/2∈Set.Icc (0 : ℝ) Real.pi from
      ⟨hX.1,by linarith only [hX.2,Real.pi_pos]⟩)
    (sub_nonneg.mpr ht1) ht0 (show (1-2/B)+(2/B)=1 by ring)
  change (1-2/B)*Real.sin 0+(2/B)*Real.sin (B*θ/2)≤
    Real.sin ((1-2/B)*0+(2/B)*(B*θ/2)) at hh
  have harg : (1-2/B)*0+(2/B)*(B*θ/2)=θ := by
    field_simp [hB0.ne']
    ring
  rw [harg,Real.sin_zero,mul_zero,zero_add] at hh
  have hm := mul_le_mul_of_nonneg_left hh (show 0≤B/2 by positivity)
  have hc : (B/2)*((2/B)*Real.sin (B*θ/2))=Real.sin (B*θ/2) := by
    field_simp [hB0.ne']
  rw [hc] at hm
  have hs : Real.sin (B*θ/2)≤Real.sin (Real.pi*u) := by
    nlinarith only [hm,hsin]
  have ha := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith only [hX.1,Real.pi_pos]) hX.2,
    Real.arcsin_sin (by nlinarith [Real.pi_pos,hu.1])
      (by nlinarith [Real.pi_pos,hu.2])] at ha
  exact ha

/-- Global scalar statement on all original normal views v and phases
u.  The B >= 2 branch imposes no upper bound on B. -/
theorem linear_phase_of_sine {β ε B v u : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤β-ε) (hβ : β≤2)
    (hbase : (β-ε)*Real.pi/6≤Real.arcsin (Real.sqrt 3*β/4))
    (hB : β≤B) (hv : v∈Set.Icc (0 : ℝ) (1/6))
    (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hsin : B*Real.sin (2*Real.pi*v)/2≤Real.sin (Real.pi*u)) :
    (B-ε)*v≤u := by
  have hθ : 2*Real.pi*v∈Set.Icc (0 : ℝ) (Real.pi/3) := by
    constructor <;> nlinarith [Real.pi_pos,hv.1,hv.2]
  by_cases hB2 : B≤2
  · have hdiff := sineDifference_nonneg hε hlo hβ hbase ⟨hB,hB2⟩ hθ
    have hs : Real.sin ((B-ε)/2*(2*Real.pi*v))≤Real.sin (Real.pi*u) := by
      dsimp only [sineDifference] at hdiff
      linarith only [hdiff,hsin]
    have hk0 : 0≤(B-ε)/2 := by linarith only [hlo,hB]
    have hk1 : (B-ε)/2≤1 := by linarith only [hε,hB2]
    have harg0 : 0≤(B-ε)/2*(2*Real.pi*v) := mul_nonneg hk0 hθ.1
    have harg1 : (B-ε)/2*(2*Real.pi*v)≤Real.pi/2 := by
      have hm := mul_le_mul_of_nonneg_right hk1 hθ.1
      nlinarith only [hm,hθ.2,Real.pi_pos]
    have ha := Real.arcsin_le_arcsin hs
    rw [Real.arcsin_sin (by linarith only [harg0,Real.pi_pos]) harg1,
      Real.arcsin_sin (by nlinarith [Real.pi_pos,hu.1])
        (by nlinarith [Real.pi_pos,hu.2])] at ha
    have hm : Real.pi*((B-ε)*v)≤Real.pi*u := by nlinarith only [ha]
    exact le_of_mul_le_mul_left hm Real.pi_pos
  · have ha := large_factor_phase (le_of_not_ge hB2) hθ hu hsin
    have hbv : B*v≤u := by
      have hm : Real.pi*(B*v)≤Real.pi*u := by nlinarith only [ha]
      exact le_of_mul_le_mul_left hm Real.pi_pos
    have hεv := mul_nonneg hε hv.1
    nlinarith only [hbv,hεv]

private theorem endpoint_projection {p q : Point}
    (hθ : DiskCovering.Geometry.Basic.VectorAngle.angle p q∈Set.Icc (0 : ℝ) Real.pi) :
    length p*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q)≤edgeLength p q := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hc := congrArg (fun z : ℝ=>(length p)^2*z)
    (Real.sin_sq_add_cos_sq (DiskCovering.Geometry.Basic.VectorAngle.angle p q))
  have hd := DiskCovering.N23.Lower.Geometry.EarChordDistance.chord_square p q
  have hid : (edgeLength p q)^2=(length p*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q))^2+
      (length q-length p*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q))^2 := by
    nlinarith only [hc,hd]
  apply (sq_le_sq₀ (mul_nonneg (length_nonneg p) hs) (show 0 ≤ edgeLength p q from length_nonneg _)).mp
  nlinarith only [hid,sq_nonneg (length q-length p*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q))]

/-- Actual same-point chord transport. The E bound supplies the true
angle <= pi/3; projection supplies the sine relation to the true phase.
-/
theorem normal_net_of_radial {p q : Point} {β ε B η a u : ℝ}
    (hε : 0≤ε) (hlo : 3/2≤β-ε) (hβ : β≤2)
    (hbase : (β-ε)*Real.pi/6≤Real.arcsin (Real.sqrt 3*β/4))
    (hB : β≤B) (hη : 0≤η) (ht : 0≤1-η*(B-ε))
    (ha : a∈physicalDomain U) (hu : u∈Set.Icc (0 : ℝ) (1/2))
    (hp : U*B≤length p) (hE : viewShare p q≤E U a u)
    (hphase : Real.sin (Real.pi*u)=edgeLength p q/(2*U)) :
    viewShare p q-η*u≤(1-η*(B-ε))*pricedEnvelope .E U 0 a := by
  have hv0 : 0≤viewShare p q :=
    div_nonneg (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).1 (by positivity)
  have hv1 : viewShare p q≤1/6 := hE.trans (DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth ha hu)
  have hs0 : 0≤Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).1
      (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q).2
  have hprojection := endpoint_projection (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q)
  have hm := mul_le_mul_of_nonneg_right hp hs0
  have hlen : edgeLength p q=2*U*Real.sin (Real.pi*u) := by
    rw [hphase]
    field_simp [U_pos.ne']
  have hmul : U*(B*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q))≤U*(2*Real.sin (Real.pi*u)) := by
    nlinarith only [hm,hprojection,hlen]
  have hs := le_of_mul_le_mul_left hmul U_pos
  have hangle : 2*Real.pi*viewShare p q=DiskCovering.Geometry.Basic.VectorAngle.angle p q := by
    unfold viewShare
    field_simp [Real.pi_ne_zero]
  have hsin : B*Real.sin (2*Real.pi*viewShare p q)/2≤Real.sin (Real.pi*u) := by
    rw [hangle]
    linarith only [hs]
  have hlin := linear_phase_of_sine hε hlo hβ hbase hB ⟨hv0,hv1⟩ hu hsin
  have hcost := mul_le_mul_of_nonneg_left hlin hη
  have hzero := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha
    (by norm_num : (0 : ℝ)∈Set.Icc (0 : ℝ) (3/10)) hu
  change E U a u-0*u≤pricedEnvelope .E U 0 a at hzero
  have hview : viewShare p q≤pricedEnvelope .E U 0 a := by
    linarith only [hE,hzero]
  have hmview := mul_le_mul_of_nonneg_left hview ht
  nlinarith only [hcost,hmview]

end
end DiskCovering.N23.Lower.Geometry.FarNormalPhase
