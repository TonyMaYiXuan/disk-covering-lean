module

public import DiskCovering.N29.Lower.B15.K12.LensCurve

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep (fee markedRoof)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open DiskCovering.N29.Lower.Classification.B17Unit22 DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle Geometry.Basic.VectorAngle B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
noncomputable section

def aux (z : ℝ) := (288/529)*(7/20)^2/z
def price (d : ℝ) := if 2≤d^2 then min (markedRoof d)
    (apexCap d (77/100-7/40)+(7/40)*Real.pi+aux (d^2)*(d/2)) else markedRoof d

private theorem loss {z s x : ℝ} (large : 2≤z) (s0 : 0<s) (s1 : s≤1)
    (x0 : 0≤x) (x1 : x≤Real.pi/2) :
    (7/20)*x-(z/s)*(Real.sin x)^2/2≤aux z*s := by
  have z0 : 0<z := by linarith only [large]
  have y0 : 0<z/s := div_pos z0 s0
  have big : 2≤z/s := (le_div_iff₀ s0).mpr (by linarith only [large,s1])
  have h := allowance y0 (by norm_num : (0:ℝ)≤7/20) x0 x1
  unfold skewAllowance at h
  apply h.trans
  apply (min_le_right _ _).trans
  apply max_le
  · unfold aux;field_simp [z0.ne',s0.ne'];ring_nf;exact le_rfl
  · have lim : (57/800:ℝ)*(z/s)+max (((7/20)-(29/80)*(z/s))/2)
        (((7/20)-(29/80)*(z/s))*(top:ℝ)) ≤ 0 := by
      rw [add_max]
      apply max_le <;> norm_num [top] <;> linarith only [big]
    have amt : 0≤aux z*s := by unfold aux;positivity
    apply le_trans _ amt
    convert lim using 1; ring_nf

private theorem penalty {a b ω R d A : ℝ} (sum : a+b+ω=Real.pi) (ω0 : 0<Real.sin ω)
    (area : A=2*R^2*Real.sin a*Real.sin b*Real.sin ω) (side : d=2*R*Real.sin ω) :
    A+(d^2/Real.sin ω)*(Real.sin ((a-b)/2))^2/2=R^2*(Real.sin (2*ω)/2+Real.sin ω) := by
  let x := (a-b)/2
  have cosω : Real.cos ω= -(Real.cos a*Real.cos b-Real.sin a*Real.sin b) := by
    rw [show ω=Real.pi-(a+b) by linarith only [sum],Real.cos_pi_sub,Real.cos_add]
  have c := congrArg Real.cos (show 2*x=a-b by dsimp [x];ring)
  rw [Real.cos_two_mul,Real.cos_sub] at c
  have tr := Real.sin_sq_add_cos_sq x
  have e : R^2*(Real.sin (2*ω)/2+Real.sin ω)-A=2*R^2*Real.sin ω*(Real.sin x)^2 := by
    rw [Real.sin_two_mul,cosω,area]
    linear_combination (norm := ring_nf) (R^2*Real.sin ω)*c-2*(R^2*Real.sin ω)*tr
  have sc : d^2/Real.sin ω=4*R^2*Real.sin ω := by rw [side];field_simp [ω0.ne'];ring
  rw [sc];change A+_*(Real.sin x)^2/2=_
  nlinarith only [e]

theorem tip {a b ω d R A : ℝ} (sum : a+b+ω=Real.pi) (a0 : 0≤a) (b0 : 0≤b)
    (wr : ω∈Set.Ioo (0:ℝ) Real.pi) (dp : 0<d) (r0 : 0≤R) (r1 : R≤1) (side : d=2*R*Real.sin ω)
    (area : A=2*R^2*Real.sin a*Real.sin b*Real.sin ω)
    (old : A+(77/100)*ω+(7/20)*a ≤ markedRoof d ∧ A+(77/100)*ω+(7/20)*b ≤ markedRoof d) :
    A+(77/100)*ω+(7/20)*a≤price d ∧ A+(77/100)*ω+(7/20)*b≤price d := by
  by_cases big : 2≤d^2
  · let x:=(a-b)/2
    have hi : |x|≤Real.pi/2 := by apply abs_le.mpr;dsimp [x];constructor <;> linarith only [a0,b0,sum,wr.1]
    have sine := Real.sin_pos_of_pos_of_lt_pi wr.1 wr.2
    have paid := loss big sine (Real.sin_le_one ω) (abs_nonneg x) hi
    have same : (Real.sin |x|)^2=(Real.sin x)^2 := by
      rcases le_total 0 x with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,Real.sin_neg,neg_sq]
    rw [same] at paid
    have small : 16*aux (d^2)≤d^2 := by
      unfold aux
      rw [show 16*((288/529:ℝ)*(7/20)^2/d^2)=16*((288/529:ℝ)*(7/20)^2)/d^2 by ring]
      apply (div_le_iff₀ (sq_pos_of_pos dp)).mpr
      have z:=mul_le_mul big big (by norm_num : (0:ℝ)≤2) (sq_nonneg d)
      norm_num at z ⊢;linarith only [z]
    have nn : 0≤aux (d^2) := by unfold aux;positivity
    have support:=endpoint dp r0 r1 wr side (77/100-7/40) (aux (d^2)) nn small
    have fee:=penalty sum sine area side
    change A+_*((Real.sin x)^2)/2=_ at fee
    have l:=le_abs_self x;have h:=neg_le_abs x
    dsimp only [x] at l h
    simp only [price,ite_eq_left big,le_min_iff]
    exact ⟨⟨old.1,by linarith only [sum,fee,paid,support,l]⟩,⟨old.2,by linarith only [sum,fee,paid,support,h]⟩⟩
  · simpa only [price,ite_eq_right big] using old

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab.Lens
