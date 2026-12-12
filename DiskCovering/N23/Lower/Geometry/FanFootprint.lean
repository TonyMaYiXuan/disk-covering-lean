module

public import DiskCovering.Geometry.Circle.CircleDiskCapacity
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-! Concavity of the quarter-radius comparison footprint on the full
range needed by actual three-step fan vertices. The lower sine bound is
1/5, so shallow ear tips need not be root neighbors. This module contains
no four-root classification, finite data or certificate imports. -/
namespace DiskCovering.N23.Lower.Geometry.FanFootprint

open scoped BigOperators
noncomputable section

def lowerAngle : ℝ:=Real.arcsin (1/5)
def domain : Set ℝ:=Set.Icc lowerAngle (Real.pi/2)
def argument (s : ℝ) : ℝ:=(1+7*s^2)/(8*s)
def root (s : ℝ) : ℝ:=Real.sqrt (49*s^2-1)
def profileFirst (s : ℝ) : ℝ:=(1-7*s^2)/(s*root s)
def profileSecond (s : ℝ) : ℝ:=(1-91*s^2)/(s^2*(root s)^3)
def value (θ : ℝ) : ℝ:=Real.arccos (argument (Real.sin θ))/Real.pi
def first (θ : ℝ) : ℝ:=profileFirst (Real.sin θ)/Real.pi
def second (θ : ℝ) : ℝ:=
  Real.cos θ*(1-91*(Real.sin θ)^2)/(Real.pi*(Real.sin θ)^2*(root (Real.sin θ))^3)

theorem lowerAngle_nonneg : 0≤lowerAngle := by
  simpa only [lowerAngle,Real.arcsin_zero] using
    Real.arcsin_le_arcsin (show (0 : ℝ)≤1/5 by norm_num)

theorem sin_bounds {θ : ℝ} (hθ : θ∈domain) :
    (1/5 : ℝ)≤Real.sin θ ∧ Real.sin θ≤1 := by
  have h:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (1/5 : ℝ)) hθ.2 hθ.1
  rw [Real.sin_arcsin (by norm_num : (-1 : ℝ)≤1/5)
    (by norm_num : (1/5 : ℝ)≤1)] at h
  exact ⟨h,Real.sin_le_one _⟩

theorem interior_trig {θ : ℝ} (hθ : θ∈Set.Ico lowerAngle (Real.pi/2)) :
    (1/5 : ℝ)≤Real.sin θ ∧ Real.sin θ<1 ∧ 0<Real.cos θ := by
  have h0 : 0≤θ:=lowerAngle_nonneg.trans hθ.1
  have hs:=Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(Real.pi/2)≤θ by linarith [Real.pi_pos]) (le_refl (Real.pi/2)) hθ.2
  rw [Real.sin_pi_div_two] at hs
  exact ⟨(sin_bounds ⟨hθ.1,hθ.2.le⟩).1,hs,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ.2⟩⟩

theorem argument_mem {s : ℝ} (hs : s∈Set.Icc (1/5 : ℝ) 1) :
    argument s∈Set.Icc (0 : ℝ) 1 := by
  have hs0 : 0<s:=by linarith [hs.1]
  have hp:=mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤7*s-1 by linarith [hs.1])
  refine ⟨by unfold argument;positivity,?_⟩
  unfold argument
  apply (div_le_one (show 0<8*s by positivity)).2
  nlinarith only [hp]

theorem argument_lt_one {s : ℝ} (hs : (1/5 : ℝ)≤s) (hs1 : s<1) :
    argument s<1 := by
  have hp:=mul_pos (sub_pos.mpr hs1) (show 0<7*s-1 by linarith)
  unfold argument
  apply (div_lt_one (show 0<8*s by linarith)).2
  nlinarith only [hp]

theorem square_lower {s : ℝ} (hs : (1/5 : ℝ)≤s) : (1/25 : ℝ)≤s^2 := by
  have h:=mul_nonneg (sub_nonneg.mpr hs) (show 0≤s+1/5 by linarith)
  nlinarith only [h]

theorem root_pos {s : ℝ} (hs : (1/5 : ℝ)≤s) : 0<root s := by
  unfold root
  apply Real.sqrt_pos.mpr
  linarith only [square_lower hs]

theorem root_sq {s : ℝ} (hs : (1/5 : ℝ)≤s) : (root s)^2=49*s^2-1 :=
  Real.sq_sqrt (by linarith only [square_lower hs])

theorem hasDerivAt_argument {s : ℝ} (hs : s≠0) :
    HasDerivAt argument ((7*s^2-1)/(8*s^2)) s := by
  have hn:=(((hasDerivAt_id s).pow 2).const_mul (7 : ℝ)).const_add 1
  have hd:=(hasDerivAt_id s).const_mul (8 : ℝ)
  convert hn.div hd (by simpa using mul_ne_zero (by norm_num : (8 : ℝ)≠0) hs) using 1 <;> try rfl
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hs]; ring

theorem acos_root_normalize {θ : ℝ}
    (hθ : θ∈Set.Ico lowerAngle (Real.pi/2)) :
    Real.sqrt (1-(argument (Real.sin θ))^2)=
      Real.cos θ*root (Real.sin θ)/(8*Real.sin θ) := by
  obtain ⟨hs,hs1,hc⟩:=interior_trig hθ
  have hs0 : 0<Real.sin θ:=by linarith
  have hz0:=root_pos hs
  have hq2:=root_sq hs
  have hcos2 : (Real.cos θ)^2=1-(Real.sin θ)^2:=by
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  have halg : 1-(argument (Real.sin θ))^2=
      ((1-(Real.sin θ)^2)*(49*(Real.sin θ)^2-1))/(64*(Real.sin θ)^2) := by
    unfold argument
    field_simp [hs0.ne']
    ring
  have hid : 1-(argument (Real.sin θ))^2=
      (Real.cos θ*root (Real.sin θ)/(8*Real.sin θ))^2 := by
    rw [halg,div_pow,mul_pow,mul_pow,hcos2,hq2]
    norm_num
  rw [hid,Real.sqrt_sq (by positivity)]

theorem hasDerivAt_value {θ : ℝ}
    (hθ : θ∈Set.Ico lowerAngle (Real.pi/2)) : HasDerivAt value (first θ) θ := by
  obtain ⟨hs,hs1,hc⟩:=interior_trig hθ
  have hs0 : 0<Real.sin θ:=by linarith
  have harg:=argument_mem ⟨hs,hs1.le⟩
  have harg1:=argument_lt_one hs hs1
  have hinner:=(hasDerivAt_argument hs0.ne').comp θ (Real.hasDerivAt_sin θ)
  have h:=((Real.hasDerivAt_arccos
    (show argument (Real.sin θ)≠-1 by linarith [harg.1])
    harg1.ne).comp θ hinner).div_const Real.pi
  change HasDerivAt value _ θ at h
  apply h.congr_deriv
  rw [acos_root_normalize hθ]
  unfold first profileFirst
  field_simp [hs0.ne',hc.ne',(root_pos hs).ne',Real.pi_ne_zero]
  ring

theorem hasDerivAt_root {s : ℝ} (hs : (1/5 : ℝ)≤s) :
    HasDerivAt root (49*s/root s) s := by
  have hr : 0<49*s^2-1:=by linarith only [square_lower hs]
  have h:=((((hasDerivAt_id s).pow 2).const_mul (49 : ℝ)).sub_const 1).sqrt hr.ne'
  convert h using 1 <;> try rfl
  simp only [root,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

private theorem profile_second_algebra {s z : ℝ} (hs : s≠0) (hz : z≠0)
    (hz2 : z^2=49*s^2-1) :
    ((-14*s)*(s*z)-(1-7*s^2)*(z+s*(49*s/z)))/(s*z)^2=
      (1-91*s^2)/(s^2*z^3) := by
  have halg : ((-14*s)*(s*z)-(1-7*s^2)*(z+s*(49*s/z)))/(s*z)^2=
      (-(7*s^2+1)*z^2+343*s^4-49*s^2)/(s^2*z^3) := by
    field_simp [hs,hz]
    ring
  have hn : -(7*s^2+1)*z^2+343*s^4-49*s^2=1-91*s^2 := by rw [hz2];ring
  rw [halg,hn]

theorem hasDerivAt_profileFirst {s : ℝ} (hs : (1/5 : ℝ)≤s) :
    HasDerivAt profileFirst (profileSecond s) s := by
  have hs0 : 0<s:=by linarith
  have hz:=root_pos hs
  have hn:=(((hasDerivAt_id s).pow 2).const_mul (7 : ℝ)).const_sub 1
  have hd:=(hasDerivAt_id s).mul (hasDerivAt_root hs)
  have h:=hn.div hd (mul_ne_zero hs0.ne' hz.ne')
  change HasDerivAt profileFirst _ s at h
  apply h.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold profileSecond
  convert profile_second_algebra hs0.ne' hz.ne' (root_sq hs) using 1; ring

theorem hasDerivAt_first {θ : ℝ}
    (hθ : θ∈Set.Ico lowerAngle (Real.pi/2)) : HasDerivAt first (second θ) θ := by
  have hs:=(interior_trig hθ).1
  have h:=((hasDerivAt_profileFirst hs).comp θ (Real.hasDerivAt_sin θ)).div_const Real.pi
  change HasDerivAt first _ θ at h
  apply h.congr_deriv
  unfold profileSecond second
  have hs0 : 0<Real.sin θ:=by linarith
  field_simp [Real.pi_ne_zero,hs0.ne',(root_pos hs).ne']

theorem second_nonpos {θ : ℝ} (hθ : θ∈Set.Ioo lowerAngle (Real.pi/2)) : second θ≤0 := by
  obtain ⟨hs,hs1,hc⟩:=interior_trig ⟨hθ.1.le,hθ.2⟩
  have hn : 1-91*(Real.sin θ)^2≤0:=by linarith only [square_lower hs]
  have hz:=root_pos hs
  unfold second
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le hn)
    (by positivity)

theorem continuousOn_value : ContinuousOn value domain := by
  have hinner : ContinuousOn (fun θ : ℝ=>argument (Real.sin θ)) domain := by
    apply ContinuousOn.div
      ((continuous_const.add (continuous_const.mul (Real.continuous_sin.pow 2))).continuousOn)
      ((continuous_const.mul Real.continuous_sin).continuousOn)
    intro θ hθ
    have hs:=(sin_bounds hθ).1
    have hs0 : 0<Real.sin θ:=by linarith
    exact mul_ne_zero (by norm_num : (8 : ℝ)≠0) hs0.ne'
  exact (Real.continuous_arccos.comp_continuousOn hinner).div_const Real.pi

theorem concaveOn_value : ConcaveOn ℝ domain value := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) continuousOn_value
    (fun θ hθ=>(hasDerivAt_value (by
      have hi : θ∈Set.Ioo lowerAngle (Real.pi/2):=by simpa only [domain,interior_Icc] using hθ
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
    (fun θ hθ=>(hasDerivAt_first (by
      have hi : θ∈Set.Ioo lowerAngle (Real.pi/2):=by simpa only [domain,interior_Icc] using hθ
      exact ⟨hi.1.le,hi.2⟩)).hasDerivWithinAt)
  intro θ hθ
  apply second_nonpos
  simpa only [domain,interior_Icc] using hθ

theorem tangent_at {a θ : ℝ}
    (ha : a ∈ Set.Ico lowerAngle (Real.pi / 2)) (hθ : θ ∈ domain) :
    value θ ≤ value a + first a * (θ - a) := by
  have ha' : a ∈ domain := ⟨ha.1, ha.2.le⟩
  have hd := hasDerivAt_value ha
  by_cases hlt : a < θ
  · have h := concaveOn_value.slope_le_of_hasDerivAt ha' hθ hlt hd
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
    linarith only [h']
  · by_cases hgt : θ < a
    · have h := concaveOn_value.le_slope_of_hasDerivAt hθ ha' hgt hd
      rw [slope_def_field] at h
      have h' := (le_div_iff₀ (sub_pos.mpr hgt)).mp h
      nlinarith only [h']
    · have he : θ = a := le_antisymm (le_of_not_gt hlt) (le_of_not_gt hgt)
      simp only [he, sub_self, mul_zero, add_zero, le_refl]

def turnDomain : Set ℝ := Set.Icc (lowerAngle / Real.pi) (1 / 2)
def turn (x : ℝ) : ℝ := value (Real.pi * x)
def turnFirst (x : ℝ) : ℝ := profileFirst (Real.sin (Real.pi * x))

theorem angle_mem_turn {x : ℝ} (hx : x ∈ turnDomain) : Real.pi * x ∈ domain := by
  constructor
  · have h := (div_le_iff₀ Real.pi_pos).mp hx.1
    nlinarith only [h]
  · nlinarith only [hx.2, Real.pi_pos]

theorem concaveOn_turn : ConcaveOn ℝ turnDomain turn := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := concaveOn_value.2 (angle_mem_turn hx) (angle_mem_turn hy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a * (Real.pi * x) + b * (Real.pi * y) =
      Real.pi * (a * x + b * y) := by ring
  simpa only [turn, he] using h

theorem turn_tangent {a x : ℝ}
    (ha : a ∈ Set.Ico (lowerAngle / Real.pi) (1 / 2))
    (hx : x ∈ turnDomain) :
    turn x ≤ turn a + turnFirst a * (x - a) := by
  have ha' : Real.pi * a ∈ Set.Ico lowerAngle (Real.pi / 2) := by
    exact ⟨(angle_mem_turn ⟨ha.1, ha.2.le⟩).1,
      by nlinarith only [ha.2, Real.pi_pos]⟩
  have h := tangent_at ha' (angle_mem_turn hx)
  have he : first (Real.pi * a) * (Real.pi * x - Real.pi * a) =
      turnFirst a * (x - a) := by
    unfold first turnFirst
    field_simp [Real.pi_ne_zero]
  simpa only [turn, he] using h

/-- Unit-disk radial comparison at a fixed upper radius. The factor in
its exact numerator is positive throughout r ∈ [1/5,1/4), d ≤ 1. -/
theorem width_le_turn {r d : ℝ} (hr : (1 / 5 : ℝ) ≤ r)
    (hr4 : r < 1 / 4) (hd : r < d) (hd1 : d ≤ 1) :
    DiskCovering.Geometry.Circle.CircleDiskCapacity.width 1 (3 * r) d ≤
      turn (Real.arcsin (r / d) / Real.pi) := by
  have hr0 : 0 < r := by linarith only [hr]
  have hd0 : 0 < d := hr0.trans hd
  have hratio0 : 0 < r / d := div_pos hr0 hd0
  have hratio1 : r / d < 1 := (div_lt_one hd0).mpr hd
  have hsin : Real.sin (Real.arcsin (r / d)) = r / d :=
    Real.sin_arcsin (by linarith only [hratio0]) hratio1.le
  let c := (d^2 + 1 - (3*r)^2) / (2*d)
  let q := (d^2 + 7*r^2) / (8*r*d)
  have hd2 : d^2 ≤ 1 := by nlinarith only [hd0, hd1]
  have hr2 : (1 / 25 : ℝ) ≤ r^2 := by nlinarith only [hr]
  have hpos : 0 < (1 - 4*r) * (4*r + 9*r^2 - d^2) :=
    mul_pos (by linarith only [hr4]) (by linarith only [hr, hr2, hd2])
  have hid : 8*r*d*(c-q) = (1-4*r)*(4*r+9*r^2-d^2) := by
    dsimp only [c, q]
    field_simp [hr0.ne', hd0.ne']
    ring
  have hcomp : q ≤ c := by
    by_contra hn
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*r*d by positivity)
      (show c-q ≤ 0 by linarith only [hn])
    rw [hid] at hneg
    linarith only [hneg, hpos]
  have hq : argument (r/d) = q := by
    dsimp only [argument, q]
    field_simp [hr0.ne', hd0.ne']
  unfold turn value
  have hcancel : Real.pi * (Real.arcsin (r / d) / Real.pi) =
      Real.arcsin (r / d) := by field_simp
  rw [hcancel, hsin, hq]
  simp only [DiskCovering.Geometry.Circle.CircleDiskCapacity.width, one_pow, mul_one]
  exact div_le_div_of_nonneg_right (Real.arccos_le_arccos hcomp) Real.pi_pos.le

theorem radial_angle_mem {r d : ℝ} (hr : (1 / 5 : ℝ) ≤ r)
    (hd : r < d) (hd1 : d ≤ 1) :
    Real.arcsin (r / d) / Real.pi ∈ turnDomain := by
  have hr0 : 0 < r := by linarith only [hr]
  have hd0 : 0 < d := hr0.trans hd
  have hratio : (1 / 5 : ℝ) ≤ r / d := by
    apply (le_div_iff₀ hd0).mpr
    linarith only [hr, hd1]
  constructor
  · exact div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hratio) Real.pi_pos.le
  · apply (div_le_iff₀ Real.pi_pos).mpr
    have h := Real.arcsin_le_pi_div_two (r / d)
    linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.FanFootprint
