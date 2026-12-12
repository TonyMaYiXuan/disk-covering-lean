module

public import DiskCovering.N29.Lower.B17.Fan.NormalProbe

@[expose] public section

/-! Sharp endpoint control when the shell is strictly inside the owner
radius. The two angular upper bounds use one and the same pair of legs.
The negative sine term keeps its actual value at the chosen angular ceiling. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
open DiskCovering.N29.Lower.B17.B17Unit22 (energy)
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary

theorem quadratic_min {x l h C : ℝ} (xl : l≤x) (xh : x≤h) :
    let z := max l (min h C)
    z^2-2*C*z≤x^2-2*C*x := by
  by_cases cLow : C≤l
  · rw [max_eq_left ((min_le_right _ _).trans cLow)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr xl) (show 0≤x+l-2*C by linarith only [cLow,xl])]
  · by_cases cHi : h≤C
    · rw [min_eq_left cHi,max_eq_right (xl.trans xh)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr xh) (show 0≤2*C-h-x by linarith only [cHi,xh])]
    · rw [min_eq_right (le_of_not_ge cHi),max_eq_right (le_of_not_ge cLow)]
      nlinarith only [sq_nonneg (x-C)]

private theorem inverse_cos {lo hi : ℝ} (l : lo∈Set.Icc (0:ℝ) Real.pi) (h : hi∈Set.Icc (0:ℝ) Real.pi)
    (test : Real.cos hi≤Real.cos lo) : lo≤hi := by
  have t := Real.arccos_le_arccos test
  rwa [Real.arccos_cos l.1 l.2,Real.arccos_cos h.1 h.2] at t

/-- A lower owner radius is used throughout. No discretization of the
endpoint ordinate, circumcircle center, or physical angle is assumed. -/
theorem sharp_for (e : ℝ) (et : 0≤e) {S u σ a b v g A B : ℝ} (shellpos : 0<S) (positive : S<σ)
    (owner : σ≤u) (budget : S*u/2≤(price:ℝ)-(eta:ℝ)) (av : a∈Set.Icc (0:ℝ) (61/100))
    (bv : b∈Set.Icc (0:ℝ) Real.pi) (vr : v∈Set.Icc (0:ℝ) 2)
    (xy : u*Real.cos a-S=v*Real.cos b) (yy : u*Real.sin a=v*Real.sin b)
    (dist : v^2=(u-S)^2+2*u*S*(1-Real.cos a))
    (value : |g|=|S*u*Real.sin a/2-e*b-((price:ℝ)-(eta:ℝ))*a|)
    (ar : A∈Set.Icc (0:ℝ) (Real.pi/2)) (br : B∈Set.Icc (0:ℝ) Real.pi)
    (testA : 2*σ*S*Real.cos A≤σ^2+S^2-4) (testB : 4*S*Real.cos B≤σ^2-S^2-4) :
    |g|≤((price:ℝ)-(eta:ℝ))*A+e*B-S*σ*Real.sin A/2 := by
  have sp := shellpos.trans positive
  have up := sp.trans_le owner
  have vp : 0<v := by
    by_contra fail
    have zero := le_antisymm (le_of_not_gt fail) vr.1
    rw [zero] at dist
    nlinarith only [dist,sq_pos_of_pos (sub_pos.mpr (positive.trans_le owner)),
      mul_nonneg (show 0≤2*u*S by positivity) (sub_nonneg.mpr (Real.cos_le_one a))]
  have v2 := (sq_le_sq₀ vr.1 (by norm_num : (0:ℝ)≤2)).mpr vr.2
  have dcos := mul_le_mul_of_nonneg_left (Real.cos_le_one A) shellpos.le
  have move := mul_nonneg (sub_nonneg.mpr owner) (show 0≤u+σ-2*S*Real.cos A by nlinarith only [dcos,positive,owner])
  have ua : Real.cos A≤Real.cos a := (le_of_mul_le_mul_left (a:=2*u*S) (by nlinarith only [move,testA,dist,v2]) (by positivity))
  have radians : a∈Set.Icc (0:ℝ) Real.pi := ⟨av.1,by linarith only [av.2,Real.pi_gt_three]⟩
  have aa := inverse_cos radians ⟨ar.1,by linarith only [ar.2,Real.pi_pos]⟩ ua
  have energy : u^2=S^2+v^2+2*S*v*Real.cos b := by
    have cx := congrArg (fun z : ℝ => z^2) (show u*Real.cos a=S+v*Real.cos b by linarith only [xy])
    have cy := congrArg (fun z : ℝ => z^2) yy
    have q := congrArg (fun z : ℝ => u^2*z) (Real.sin_sq_add_cos_sq a)
    have r := congrArg (fun z : ℝ => v^2*z) (Real.sin_sq_add_cos_sq b)
    nlinarith only [cx,cy,q,r]
  have st := (sq_le_sq₀ shellpos.le sp.le).mpr positive.le
  have ut := (sq_le_sq₀ sp.le up.le).mpr owner
  have adv := mul_nonneg (sub_nonneg.mpr vr.2) (show 0≤σ^2-S^2+2*v by linarith only [st,vr.1])
  have boundB : Real.cos B≤Real.cos b := by
    apply le_of_mul_le_mul_left (a:=4*S*v) _ (by positivity)
    nlinarith only [adv,energy,ut,mul_le_mul_of_nonneg_right testB vp.le]
  have bb := inverse_cos bv br boundB
  have lam : 0≤(price:ℝ)-(eta:ℝ) := by norm_num [price,eta]
  have sin0 := Real.sin_nonneg_of_nonneg_of_le_pi av.1 radians.2
  have floorCoeff := mul_le_mul_of_nonneg_left owner shellpos.le
  have delta := (le_abs_self (Real.sin A-Real.sin a)).trans (Real.abs_sin_sub_sin_le A a)
  rw [abs_of_nonneg (sub_nonneg.mpr aa)] at delta
  have negG : S*u*Real.sin a/2-e*b-((price:ℝ)-(eta:ℝ))*a≤0 := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.sin_le av.1) (mul_nonneg shellpos.le up.le),
        mul_le_mul_of_nonneg_right budget av.1,mul_nonneg et bv.1]
  rw [value,abs_of_nonpos negG]
  nlinarith only [mul_le_mul_of_nonneg_left delta (mul_nonneg shellpos.le sp.le),
    mul_le_mul_of_nonneg_right floorCoeff sin0,mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr aa),
    mul_le_mul_of_nonneg_right floorCoeff (sub_nonneg.mpr aa),mul_le_mul_of_nonneg_left bb et]

theorem sharp {S u σ a b v g A B : ℝ} (shellpos : 0<S) (positive : S<σ)
    (owner : σ≤u) (budget : S*u/2≤(price:ℝ)-(eta:ℝ)) (av : a∈Set.Icc (0:ℝ) (61/100))
    (bv : b∈Set.Icc (0:ℝ) Real.pi) (vr : v∈Set.Icc (0:ℝ) 2)
    (xy : u*Real.cos a-S=v*Real.cos b) (yy : u*Real.sin a=v*Real.sin b)
    (dist : v^2=(u-S)^2+2*u*S*(1-Real.cos a))
    (value : |g|=|S*u*Real.sin a/2-(eta:ℝ)*b-((price:ℝ)-(eta:ℝ))*a|)
    (ar : A∈Set.Icc (0:ℝ) (Real.pi/2)) (br : B∈Set.Icc (0:ℝ) Real.pi)
    (testA : 2*σ*S*Real.cos A≤σ^2+S^2-4) (testB : 4*S*Real.cos B≤σ^2-S^2-4) :
    |g|≤((price:ℝ)-(eta:ℝ))*A+(eta:ℝ)*B-S*σ*Real.sin A/2 := sharp_for (eta:ℝ) (by norm_num [eta]) shellpos positive owner budget av bv vr xy yy dist value ar br testA testB

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
