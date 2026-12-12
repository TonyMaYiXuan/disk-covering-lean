module

public import DiskCovering.N24.Lower.B16.RadialVariance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace DiskCovering.N24.Lower.B16.RadialMiddle
open DiskCovering.N24.Lower.B16.RadialVariance
noncomputable section

private theorem sine_square {q u a : ℝ} (hcos : (q+1)*u*Real.cos a=q+u^2) :
    ((q+1)*u*Real.sin a)^2=radicand q u := by
  calc
    _ = ((q+1)*u)^2-((q+1)*u*Real.cos a)^2 := by
      nlinarith only [congrArg (fun t : ℝ=>((q+1)*u)^2*t) (Real.sin_sq_add_cos_sq a)]
    _ = _ := by rw [hcos];unfold radicand;ring

theorem middle_ge {u v h : ℝ} (hv : 1≤v) (o : v≤u) (hi : u≤1+h) (small : h≤2/7) :
    4≤middle u v := by
  have a : 0≤u-v := sub_nonneg.mpr o
  have b : 0≤4-9*(u-v) := by linarith only [hi,small,hv]
  have c : 0≤u+1 := by linarith only [hv,o]
  unfold middle
  nlinarith only [mul_nonneg a b,mul_nonneg c (sub_nonneg.mpr hv)]

/-- Convert the checked sign and square back to the midpoint cosine. All
square roots use the same positive midpoint radius. -/
theorem sector {h u v a b : ℝ} (hh : 0<h) (small : h≤2/7)
    (hv : 1≤v) (o : v≤u) (hi : u≤1+h)
    (ha : a∈Set.Icc (0:ℝ) (Real.pi/2)) (hb : b∈Set.Icc (0:ℝ) (Real.pi/2))
    (aCos : (((1+h)^2+1)*u)*Real.cos a=(1+h)^2+u^2)
    (bCos : (((1+h)^2+1)*v)*Real.cos b=(1+h)^2+v^2) :
    (1+h)^2+middle u v/4≤(((1+h)^2+1)*Real.sqrt (middle u v/4))*Real.cos ((a+b)/2) := by
  let q:=(1+h)^2
  let t:=middle u v
  let x:=(q+1)*u*Real.sin a
  let y:=(q+1)*v*Real.sin b
  have q0 : 0<q+1 := by dsimp [q];positivity
  have du : 0<u := by linarith only [hv,o]
  have dv : 0<v := by linarith only [hv]
  have tu : 4≤t := middle_ge hv o hi small
  have dt : 0≤t := by linarith
  have dx : 0≤x := mul_nonneg (mul_nonneg q0.le du.le)
    (Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2,Real.pi_pos]))
  have dy : 0≤y := mul_nonneg (mul_nonneg q0.le dv.le)
    (Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2,Real.pi_pos]))
  have sx : x^2=radicand q u := sine_square aCos
  have sy : y^2=radicand q v := sine_square bCos
  obtain ⟨p,P⟩:=ordered hh small hv o hi
  change 0≤signPoly q u v at p
  change 0≤(signPoly q u v)^2-4*t^2*radicand q u*radicand q v at P
  rw [←sx,←sy] at P
  have projected : 2*t*x*y≤signPoly q u v :=
    (sq_le_sq₀ (by positivity) p).mp (by nlinarith only [P])
  let m:=(a+b)/2
  have sqm : 2*(Real.cos m)^2=1+Real.cos (a+b) := by
    rw [show a+b=2*m by dsimp [m];ring,Real.cos_two_mul];ring
  have Aeq : A q u v-x*y=(q+1)^2*u*v*(1+Real.cos (a+b)) := by
    rw [Real.cos_add,A,←aCos,←bCos]
    dsimp only [x,y]
    ring
  have base : u*v*(4*q+t)^2≤2*t*((q+1)^2*u*v*(2*(Real.cos m)^2)) := by
    change 2*t*x*y≤2*A q u v*t-u*v*(4*q+t)^2 at projected
    rw [sqm,←Aeq]
    nlinarith only [projected]
  have sq : (q+t/4)^2 ≤ (q+1)^2*(t/4)*(Real.cos m)^2 :=
    (mul_le_mul_iff_right₀ (mul_pos du dv)).mp (by nlinarith only [base])
  have cm : 0≤Real.cos m := Real.cos_nonneg_of_mem_Icc
    ⟨by dsimp [m]; linarith [ha.1,hb.1,Real.pi_pos],by dsimp [m];linarith [ha.2,hb.2]⟩
  change q+t/4 ≤ ((q+1)*Real.sqrt (t/4))*Real.cos m
  apply (sq_le_sq₀ (by dsimp [q];positivity) (mul_nonneg (mul_nonneg q0.le (Real.sqrt_nonneg _)) cm)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤t/4)]
  exact sq

end
end DiskCovering.N24.Lower.B16.RadialMiddle
