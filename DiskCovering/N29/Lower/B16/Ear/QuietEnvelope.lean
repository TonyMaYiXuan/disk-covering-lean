module

public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
public import DiskCovering.Geometry.Circle.HarmonicCapTree
meta import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
meta import DiskCovering.Geometry.Circle.HarmonicCapTree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
open Exact.Interval Geometry.Circle.HarmonicCapTree
def top : ℚ:=1571/1000
def slope (B : Bounds) := max (B.lo*(1-B.hi^2/6)) (1-(top-B.lo)^2/2)
def test (B : Bounds) := decide (0≤B.lo ∧ B.hi≤top ∧ 0≤slope B ∧ 0≤1-B.hi^2/6 ∧
  (29/40:ℚ)*B.hi-57/400≤(slope B)^2)
def run (B : Bounds) : ℕ→Bool
  | 0=>test B
  | k+1=>test B || (run (leftHalf B) k && run (rightHalf B) k)

theorem envelope_first : run ⟨1/2,top⟩ 7=true:=by native_decide

noncomputable section
theorem test_sound {B : Bounds} {t : ℝ} (ok : test B=true) (inB : Contains B t)
    (angle : t≤Real.pi/2) : (29/40:ℝ)*t-57/400≤(Real.sin t)^2 := by
  obtain ⟨lo,hi,sign,coef,bill⟩:=of_decide_eq_true ok
  have a : 0≤(B.lo:ℝ):=by exact_mod_cast lo
  have z:=a.trans inB.1
  have first : (B.lo:ℝ)*(1-(B.hi:ℝ)^2/6)≤Real.sin t:=by
    have cs : 0≤1-(B.hi:ℝ)^2/6:=by exact_mod_cast coef
    have cube:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ z inB.2 2) z
    nlinarith only [Real.sin_ge_sub_cube z,cube,mul_le_mul_of_nonneg_right inB.1 cs]
  have pre : 0≤Real.pi/2-t:=by linarith only [angle]
  have du : Real.pi/2-t≤(top:ℝ)-B.lo:=by norm_num [top];linarith only [Real.pi_lt_d6,inB.1]
  have sq:=pow_le_pow_left₀ pre du 2
  have co:=Real.one_sub_sq_div_two_le_cos (x:=Real.pi/2-t)
  rw [Real.cos_pi_div_two_sub] at co
  have second : 1-((top:ℝ)-B.lo)^2/2≤Real.sin t:=by linarith only [sq,co]
  have sn : (slope B:ℝ)≤Real.sin t:=by unfold slope;push_cast;exact max_le first second
  have ns : 0≤(slope B:ℝ):=by exact_mod_cast sign
  have bound : (29/40:ℝ)*B.hi-57/400≤(slope B:ℝ)^2 := by
    have h := (Rat.cast_le (K := ℝ)).2 bill
    push_cast at h
    exact h
  linarith only [pow_le_pow_left₀ ns sn 2,bound,inB.2]

theorem run_sound {B : Bounds} {t : ℝ} (k : ℕ) (ok : run B k=true) (box : Contains B t)
    (angle : t≤Real.pi/2) : (29/40:ℝ)*t-57/400≤(Real.sin t)^2 := by
  induction k generalizing B with
  | zero=>exact test_sound ok box angle
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with goal|both
    · exact test_sound goal box angle
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
    rcases midpoint_cases box with hl|hr
    · exact ih l hl
    · exact ih r hr

def skewAllowance (z h : ℝ) := min (h*(top:ℝ))
  (max ((288/529:ℝ)*h^2/z) ((57/800:ℝ)*z+max ((h-29*z/80)/2) ((h-29*z/80)*(top:ℝ))))

theorem allowance {t h z : ℝ} (zp : 0<z) (hp : 0≤h) (t0 : 0≤t) (tm : t≤Real.pi/2) :
    h*t-z*(Real.sin t)^2/2≤skewAllowance z h := by
  have pi : Real.pi/2≤(top:ℝ):=by norm_num [top];linarith only [Real.pi_lt_d6]
  have tu:=tm.trans pi
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left tu hp,mul_nonneg zp.le (sq_nonneg (Real.sin t))]
  by_cases small : t≤1/2
  · apply le_trans _ (le_max_left _ _)
    have sq:=pow_le_pow_left₀ t0 small 2
    have cube:=mul_le_mul_of_nonneg_right sq t0
    have lower : (23/24:ℝ)*t≤Real.sin t:=by nlinarith only [Real.sin_ge_sub_cube t0,cube]
    have ss:=pow_le_pow_left₀ (mul_nonneg (by norm_num) t0) lower 2
    apply (le_div_iff₀ zp).mpr
    nlinarith only [sq_nonneg ((23/24:ℝ)*z*t-(24/23:ℝ)*h),
      mul_le_mul_of_nonneg_left ss (sq_nonneg z)]
  · apply le_trans _ (le_max_right _ _)
    have box : Contains ⟨1/2,top⟩ t:=⟨by norm_num;exact (le_of_not_ge small),tu⟩
    have line:=mul_le_mul_of_nonneg_left (run_sound 7 envelope_first box tm) zp.le
    have linear : h*t-z*(Real.sin t)^2/2≤(57/800:ℝ)*z+(h-29*z/80)*t:=by nlinarith only [line]
    apply linear.trans; apply add_le_add_right
    by_cases sign : 0≤h-29*z/80
    · exact le_trans (mul_le_mul_of_nonneg_left tu sign) (le_max_right _ _)
    · apply le_trans _ (le_max_left _ _)
      have eq : (h-29*z/80)/2=(h-29*z/80)*(1/2):=by ring
      rw [eq];exact mul_le_mul_of_nonpos_left (le_of_not_ge small) (le_of_not_ge sign)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Quiet
