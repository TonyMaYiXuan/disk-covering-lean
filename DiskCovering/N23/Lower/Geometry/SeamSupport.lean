module

public import DiskCovering.N23.Lower.Geometry.B13FanPrice
public import DiskCovering.N23.Lower.Geometry.StarPrice
public import DiskCovering.Energy.SupportCapacity.SupportCapacityAngular

@[expose] public section

/-! B13 seam objectives on their entire parameter box. Convexity is proved
only for one explicit one-variable function. Three elementary tangent
identities then yield ML, LL and special-edge supports. Summing first and
charging the combined gradient preserves cancellations at shared vertices. -/
namespace DiskCovering.N23.Lower.Geometry.SeamSupport
open Root (U U_lt_half U_pos upperRadiusQ)

open Set DiskCovering.N23.Lower.Geometry.B13FanPrice
open scoped BigOperators
noncomputable section

def lambda : ℝ := 23/20

def maxAngle : ℝ := Real.arccos (U/2)
def domain : Set ℝ := Icc 0 maxAngle

def denominator (x : ℝ) : ℝ := 1-2*U*Real.cos x+U^2

def angle (x : ℝ) : ℝ := Real.arctan (U*Real.sin x/(1-U*Real.cos x))

def angleFirst (x : ℝ) : ℝ := U*(Real.cos x-U)/denominator x

def angleSecond (x : ℝ) : ℝ := -U*(1-U^2)*Real.sin x/(denominator x)^2

theorem angle_den_pos (x : ℝ) : 0<1-U*Real.cos x := by
  have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one x) U_pos.le
  nlinarith [U_lt_half]

theorem denominator_identity (x : ℝ) :
    denominator x=(1-U*Real.cos x)^2+(U*Real.sin x)^2 := by
  have h := congrArg (fun t : ℝ => U^2*t) (Real.sin_sq_add_cos_sq x)
  unfold denominator
  nlinarith

theorem denominator_pos (x : ℝ) : 0<denominator x := by
  rw [denominator_identity]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (angle_den_pos x)) (sq_nonneg _)

theorem maxAngle_half : maxAngle≤Real.pi/2 :=
  Real.arccos_le_pi_div_two.mpr (div_nonneg U_pos.le (by norm_num))

theorem domain_half {x : ℝ} (hx : x∈domain) : x∈Icc (0 : ℝ) (Real.pi/2) :=
  ⟨hx.1,hx.2.trans maxAngle_half⟩

theorem denominator_le_one {x : ℝ} (hx : x∈domain) : denominator x≤1 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hx.1
    (show maxAngle≤Real.pi from maxAngle_half.trans (by linarith [Real.pi_pos])) hx.2
  have hr : -1≤U/2 ∧ U/2≤1 := by constructor <;> linarith [U_pos,U_lt_half]
  rw [maxAngle,Real.cos_arccos hr.1 hr.2] at hc
  have hh := mul_le_mul_of_nonneg_left hc U_pos.le
  unfold denominator
  nlinarith

theorem hasDerivAt_angle (x : ℝ) : HasDerivAt angle (angleFirst x) x := by
  have hf : HasDerivAt (fun t : ℝ => U*Real.sin t) (U*Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul U
  have hg : HasDerivAt (fun t : ℝ => 1-U*Real.cos t) (U*Real.sin x) x :=
    (((Real.hasDerivAt_cos x).const_mul U).const_sub 1).congr_deriv (by ring)
  have hh := Energy.SupportCapacity.arctan_quotient_deriv hf hg (ne_of_gt (angle_den_pos x))
  rw [← denominator_identity] at hh
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)).congr_deriv ?_
  unfold angleFirst
  have hc := congrArg (fun t : ℝ => U^2*t) (Real.sin_sq_add_cos_sq x)
  congr 1
  nlinarith

theorem hasDerivAt_denominator (x : ℝ) :
    HasDerivAt denominator (2*U*Real.sin x) x := by
  have hh : HasDerivAt (fun t : ℝ => (1 - 2*U*Real.cos t) + U^2) (2*U*Real.sin x) x :=
    ((((Real.hasDerivAt_cos x).const_mul (2*U)).const_sub 1).add_const (U^2)).congr_deriv
      (by ring)
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by unfold denominator; ring)

theorem hasDerivAt_angleFirst (x : ℝ) : HasDerivAt angleFirst (angleSecond x) x := by
  have hf : HasDerivAt (fun t : ℝ => U*(Real.cos t-U)) (-U*Real.sin x) x :=
    (((Real.hasDerivAt_cos x).sub_const U).const_mul U).congr_deriv (by ring)
  have hh := hf.div (hasDerivAt_denominator x) (ne_of_gt (denominator_pos x))
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by
      unfold angleFirst; simp only [Pi.div_apply])).congr_deriv ?_
  unfold angleSecond denominator
  ring

def h (mu x : ℝ) : ℝ := U*Real.sin x/2-mu*angle x

def hFirst (mu x : ℝ) : ℝ := U*Real.cos x/2-mu*angleFirst x

def hSecond (mu x : ℝ) : ℝ :=
  U*Real.sin x*(mu*(1-U^2)/(denominator x)^2-1/2)

theorem hasDerivAt_h (mu x : ℝ) : HasDerivAt (h mu) (hFirst mu x) x := by
  have hh := (((Real.hasDerivAt_sin x).const_mul U).div_const 2).sub
    ((hasDerivAt_angle x).const_mul mu)
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by unfold h; rfl)).congr_deriv ?_
  unfold hFirst
  ring

theorem hasDerivAt_hFirst (mu x : ℝ) : HasDerivAt (hFirst mu) (hSecond mu x) x := by
  have hh := (((Real.hasDerivAt_cos x).const_mul U).div_const 2).sub
    ((hasDerivAt_angleFirst x).const_mul mu)
  refine (hh.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by unfold hFirst; rfl)).congr_deriv ?_
  unfold hSecond angleSecond
  ring

theorem hSecond_nonneg {mu x : ℝ} (hmu : 1/2≤mu*(1-U^2)) (hx : x∈domain) :
    0≤hSecond mu x := by
  have hD := denominator_pos x
  have hD1 := denominator_le_one hx
  have hD2 : (denominator x)^2≤1 := by nlinarith
  have hquot : 1/2≤mu*(1-U^2)/(denominator x)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hD)).mpr (by nlinarith)
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx.1
    ((domain_half hx).2.trans (by linarith [Real.pi_pos]))
  exact mul_nonneg (mul_nonneg U_pos.le hs) (sub_nonneg.mpr hquot)

theorem h_convex {mu : ℝ} (hmu : 1/2≤mu*(1-U^2)) : ConvexOn ℝ domain (h mu) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=hFirst mu) (f'':=hSecond mu)
    (convex_Icc _ _)
  · intro x _
    exact (hasDerivAt_h mu x).continuousAt.continuousWithinAt
  · intro x _
    exact (hasDerivAt_h mu x).hasDerivWithinAt
  · intro x _
    exact (hasDerivAt_hFirst mu x).hasDerivWithinAt
  · intro x hx
    exact hSecond_nonneg hmu (interior_subset hx)

theorem h_tangent {mu a x : ℝ} (hmu : 1/2≤mu*(1-U^2)) (ha : a∈domain) (hx : x∈domain) :
    h mu a+hFirst mu a*(x-a)≤h mu x := by
  have hc := h_convex hmu
  by_cases hr : a<x
  · have hh := hc.le_slope_of_hasDerivAt ha hx hr (hasDerivAt_h mu a)
    rw [slope_def_field] at hh
    have hm := (le_div_iff₀ (sub_pos.mpr hr)).mp hh
    linarith
  · by_cases hl : x<a
    · have hh := hc.slope_le_of_hasDerivAt hx ha hl (hasDerivAt_h mu a)
      rw [slope_def_field] at hh
      have hm := (div_le_iff₀ (sub_pos.mpr hl)).mp hh
      nlinarith
    · have he : x=a := le_antisymm (le_of_not_gt hr) (le_of_not_gt hl)
      simp [he]

def ml (x y : ℝ) : ℝ :=
  h (lambda+q*U^2) x+h lambda y-U^2/2*Real.sin (x+y)+
    U^2/2*((p-q)*x+(p+q)*y)+q*U^2*Real.pi/2

def mlLeft (x y : ℝ) : ℝ :=
  hFirst (lambda+q*U^2) x-U^2/2*Real.cos (x+y)+U^2/2*(p-q)

def mlRight (x y : ℝ) : ℝ :=
  hFirst lambda y-U^2/2*Real.cos (x+y)+U^2/2*(p+q)

def ll (x y : ℝ) : ℝ := h lambda x+h lambda y-U^2/2*Real.sin (x+y)

def llLeft (x y : ℝ) : ℝ := hFirst lambda x-U^2/2*Real.cos (x+y)
def llRight (x y : ℝ) : ℝ := hFirst lambda y-U^2/2*Real.cos (x+y)

theorem lambda_condition : 1/2≤lambda*(1-U^2) := by norm_num [lambda,U,upperRadiusQ]

theorem marked_condition : 1/2≤(lambda+q*U^2)*(1-U^2) := by
  norm_num [lambda,q,U,upperRadiusQ]

private theorem sine_support {a b x y : ℝ}
    (ha : a∈domain) (hb : b∈domain) (hx : x∈domain) (hy : y∈domain) :
    -U^2/2*Real.sin (a+b)-U^2/2*Real.cos (a+b)*((x-a)+(y-b))≤
      -U^2/2*Real.sin (x+y) := by
  have hh := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show a+b∈Icc (0 : ℝ) Real.pi by
      constructor <;> linarith [(domain_half ha).1,(domain_half ha).2,(domain_half hb).1,(domain_half hb).2])
    (show x+y∈Icc (0 : ℝ) Real.pi by
      constructor <;> linarith [(domain_half hx).1,(domain_half hx).2,(domain_half hy).1,(domain_half hy).2])
  have hm := mul_le_mul_of_nonpos_left hh (show -U^2/2≤0 by nlinarith [sq_nonneg U])
  nlinarith

theorem ml_tangent {a b x y : ℝ}
    (ha : a∈domain) (hb : b∈domain) (hx : x∈domain) (hy : y∈domain) :
    ml a b+mlLeft a b*(x-a)+mlRight a b*(y-b)≤ml x y := by
  have h1 := h_tangent marked_condition ha hx
  have h2 := h_tangent lambda_condition hb hy
  have h3 := sine_support ha hb hx hy
  unfold ml mlLeft mlRight
  nlinarith

theorem ll_tangent {a b x y : ℝ}
    (ha : a∈domain) (hb : b∈domain) (hx : x∈domain) (hy : y∈domain) :
    ll a b+llLeft a b*(x-a)+llRight a b*(y-b)≤ll x y := by
  have h1 := h_tangent lambda_condition ha hx
  have h2 := h_tangent lambda_condition hb hy
  have h3 := sine_support ha hb hx hy
  unfold ll llLeft llRight
  nlinarith

def H1 (x : ℝ) : ℝ := DiskCovering.N23.Lower.Geometry.StarPrice.F x+x/2
def H1First (x : ℝ) : ℝ := Real.cos x+Real.cos (2*x)+1/2

theorem H1_tangent {a x : ℝ}
    (ha : a∈Icc (0 : ℝ) (Real.pi/2)) (hx : x∈Icc (0 : ℝ) (Real.pi/2)) :
    H1 x≤H1 a+H1First a*(x-a) := by
  have h1 := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩ ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩
  have h2 := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent
    (show 2*a∈Icc (0 : ℝ) Real.pi by constructor <;> linarith [ha.1,ha.2])
    (show 2*x∈Icc (0 : ℝ) Real.pi by constructor <;> linarith [hx.1,hx.2])
  unfold H1 H1First
  rw [DiskCovering.N23.Lower.Geometry.StarPrice.F_sine x,DiskCovering.N23.Lower.Geometry.StarPrice.F_sine a]
  nlinarith

def special (x y : ℝ) : ℝ := ll x y-U^2*H1 ((x+y)/2)
def specialLeft (x y : ℝ) : ℝ := llLeft x y-U^2/2*H1First ((x+y)/2)
def specialRight (x y : ℝ) : ℝ := llRight x y-U^2/2*H1First ((x+y)/2)

theorem special_tangent {a b x y : ℝ}
    (ha : a∈domain) (hb : b∈domain) (hx : x∈domain) (hy : y∈domain) :
    special a b+specialLeft a b*(x-a)+specialRight a b*(y-b)≤special x y := by
  have hh := H1_tangent
    (show (a+b)/2∈Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> linarith [(domain_half ha).1,(domain_half ha).2,(domain_half hb).1,(domain_half hb).2])
    (show (x+y)/2∈Icc (0 : ℝ) (Real.pi/2) by
      constructor <;> linarith [(domain_half hx).1,(domain_half hx).2,(domain_half hy).1,(domain_half hy).2])
  have hp := mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr (sq_nonneg U))
  have hbnd := ll_tangent ha hb hx hy
  unfold special specialLeft specialRight
  nlinarith

end

inductive Kind where
  | mlLeft | mlRight | ll | special
  deriving DecidableEq, Repr

structure Edge (n : ℕ) where
  left : Fin n
  right : Fin n
  kind : Kind
  deriving DecidableEq, Repr

noncomputable section

def value : Kind→ℝ→ℝ→ℝ
  | .mlLeft,x,y => ml x y
  | .mlRight,x,y => ml y x
  | .ll,x,y => ll x y
  | .special,x,y => special x y

def gradLeft : Kind→ℝ→ℝ→ℝ
  | .mlLeft,x,y => mlLeft x y
  | .mlRight,x,y => mlRight y x
  | .ll,x,y => llLeft x y
  | .special,x,y => specialLeft x y

def gradRight : Kind→ℝ→ℝ→ℝ
  | .mlLeft,x,y => mlRight x y
  | .mlRight,x,y => mlLeft y x
  | .ll,x,y => llRight x y
  | .special,x,y => specialRight x y

theorem value_tangent (k : Kind) {a b x y : ℝ}
    (ha : a∈domain) (hb : b∈domain) (hx : x∈domain) (hy : y∈domain) :
    value k a b+gradLeft k a b*(x-a)+gradRight k a b*(y-b)≤value k x y := by
  cases k
  · exact ml_tangent ha hb hx hy
  · have hh := ml_tangent hb ha hy hx
    simpa only [value,gradLeft,gradRight,add_assoc,add_left_comm,add_comm] using hh
  · exact ll_tangent ha hb hx hy
  · exact special_tangent ha hb hx hy

def total {n m : ℕ} (edges : Fin m→Edge n) (x : Fin n→ℝ) : ℝ :=
  ∑ e,value (edges e).kind (x (edges e).left) (x (edges e).right)

def gradient {n m : ℕ} (edges : Fin m→Edge n) (x : Fin n→ℝ) (i : Fin n) : ℝ :=
  ∑ e, ((if (edges e).left=i then gradLeft (edges e).kind (x (edges e).left) (x (edges e).right) else 0)+
    (if (edges e).right=i then gradRight (edges e).kind (x (edges e).left) (x (edges e).right) else 0))

theorem gradient_pairing {n m : ℕ} (edges : Fin m→Edge n) (a z : Fin n→ℝ) :
    (∑ i,gradient edges a i*z i)=
      ∑ e,(gradLeft (edges e).kind (a (edges e).left) (a (edges e).right)*z (edges e).left+
        gradRight (edges e).kind (a (edges e).left) (a (edges e).right)*z (edges e).right) := by
  classical
  unfold gradient
  simp_rw [Finset.sum_mul,add_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib]
  have hl : (∑ i,(if (edges e).left=i then gradLeft (edges e).kind
      (a (edges e).left) (a (edges e).right) else 0)*z i)=
      gradLeft (edges e).kind (a (edges e).left) (a (edges e).right)*z (edges e).left := by
    rw [Finset.sum_eq_single (edges e).left]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  have hr : (∑ i,(if (edges e).right=i then gradRight (edges e).kind
      (a (edges e).left) (a (edges e).right) else 0)*z i)=
      gradRight (edges e).kind (a (edges e).left) (a (edges e).right)*z (edges e).right := by
    rw [Finset.sum_eq_single (edges e).right]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  rw [hl,hr]

/-- Shared-radius coordinates are charged only after their gradient
contributions from both incident edges have been added. -/
theorem whole_box_lower {n m : ℕ} (edges : Fin m→Edge n) (a x : Fin n→ℝ)
    (ha : ∀ i,a i∈domain) (hx : ∀ i,x i∈domain) :
    total edges a-Real.pi/2*(∑ i,|gradient edges a i|)≤total edges x := by
  have ht := Finset.sum_le_sum (fun e (_ : e∈Finset.univ) =>
    value_tangent (edges e).kind (ha (edges e).left) (ha (edges e).right)
      (hx (edges e).left) (hx (edges e).right))
  have hid := gradient_pairing edges a (fun i=>x i-a i)
  have hlocal (i : Fin n) : -(Real.pi/2)*|gradient edges a i|≤
      gradient edges a i*(x i-a i) := by
    have hdiff : |x i-a i|≤Real.pi/2 := abs_le.mpr
      ⟨by linarith [(domain_half (hx i)).1,(domain_half (ha i)).2],
       by linarith [(domain_half (hx i)).2,(domain_half (ha i)).1]⟩
    have hh := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (gradient edges a i))
    have hn := neg_le_abs (gradient edges a i*(x i-a i))
    rw [abs_mul] at hn
    nlinarith
  have hb := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>hlocal i)
  rw [← Finset.mul_sum] at hb
  simp only [Finset.sum_add_distrib] at ht hid
  unfold total
  nlinarith

end
end DiskCovering.N23.Lower.Geometry.SeamSupport
