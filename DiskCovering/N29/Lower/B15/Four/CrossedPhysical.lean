module

public import DiskCovering.N29.Lower.B15.Four.CrossedAngle
public import DiskCovering.N29.Lower.Classification.AnnularPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
open K10.Classification.OwnerAnnulus.Fifteen.Ten (inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S price)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vadd vsmul vsub)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

private theorem positive_near {Z H : Point} {q : ℝ} (q1 : 1<q) (h : length H=q) (close : sqDist Z H≤1) : 0<length Z := by
  have l:=length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1) (by simpa using close : sqDist Z H≤1^2)
  have tri:=length_vsub_triangle H Z (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap H Z,h] at tri
  linarith only [l,tri,q1]

/-- At a shared handover of norm q, the geometric mean of the two actual
owner radii controls the common chord. The argument uses Cauchy on b*A+a*B
and works when the two physical owner radii differ. -/
theorem polar {A B H : Point} {q : ℝ} (q1 : 1<q) (hand : length H=q)
    (hitA : sqDist A H≤1) (hitB : sqDist B H≤1) :
    let t:=angle A B/2
    let u:=q*Real.sin t
    let s:=Real.sqrt (length A*length B)
    0≤u ∧ u≤1 ∧ 0≤s ∧ Real.sqrt (q^2-u^2)-Real.sqrt (1-u^2)≤s ∧
    (s*u/q)^2≤sqDist A B/4 ∧ angle A B=2*Real.arcsin (u/q) := by
  let a:=length A;let b:=length B;let t:=angle A B/2
  let s:=Real.sqrt (a*b);let u:=q*Real.sin t
  have ap : 0<a := positive_near q1 hand hitA
  have bp : 0<b := positive_near q1 hand hitB
  have qp : 0<q := by linarith only [q1]
  have ss : s^2=a*b:=Real.sq_sqrt (mul_pos ap bp).le
  have sp : 0<s:=Real.sqrt_pos.mpr (mul_pos ap bp)
  have ta : 2*t=angle A B := by dsimp [t];ring
  have ab:=angle_mem_Icc A B
  have t0 : 0≤t := by linarith only [ta,ab.1]
  have t1 : t≤Real.pi/2 := by linarith only [ta,ab.2]
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi t0 (t1.trans (by linarith [Real.pi_pos]))
  have cs := Real.cos_nonneg_of_mem_Icc (show t∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos,t0],t1⟩)
  have unit:=Real.sin_sq_add_cos_sq t
  have gram : dot A B=a*b*(2*(Real.cos t)^2-1) := by
    rw [Geometry.Basic.VectorAngle.gram,←ta,Real.cos_two_mul]
  have a2 : sqNorm A=a^2 := (length_sq _).symm
  have b2 : sqNorm B=b^2 := (length_sq _).symm
  have h2 : sqNorm H=q^2 := by rw [←length_sq,hand]
  let v:=vadd (vsmul b A) (vsmul a B)
  have vn : sqNorm v=b^2*sqNorm A+a^2*sqNorm B+2*a*b*dot A B := by dsimp [v,vadd,vsmul,sqNorm,dot];ring
  have len : length v=2*a*b*Real.cos t :=
    (sq_eq_sq₀ (length_nonneg _) (mul_nonneg (by positivity) cs)).mp (by rw [length_sq,vn,a2,b2,gram];ring)
  have vh : dot v H=b*dot A H+a*dot B H := by dsimp [v,vadd,vsmul,dot];ring
  have line:=dot_le_length_mul v H
  rw [vh,len,hand] at line
  have expand (x y : Point) : sqDist x y=sqNorm x+sqNorm y-2*dot x y := by dsimp [sqDist,sqNorm,dot];ring
  rw [expand,a2,h2] at hitA
  rw [expand,b2,h2] at hitB
  have A' := mul_le_mul_of_nonneg_left hitA bp.le
  have B' := mul_le_mul_of_nonneg_left hitB ap.le
  have factor : 0<a*b+q^2-1 := by nlinarith only [mul_pos ap bp,q1,sq_nonneg (q-1)]
  have amgm : 2*s≤a+b := by
    apply (sq_le_sq₀ (by positivity) (add_pos ap bp).le).mp
    nlinarith only [ss,sq_nonneg (a-b)]
  have lower:=mul_le_mul_of_nonneg_right amgm factor.le
  have joint : s*(s^2+q^2-1)≤s*(2*q*s*Real.cos t) := by
    rw [show s*(2*q*s*Real.cos t)=2*q*s^2*Real.cos t by ring,ss]
    nlinarith only [line,lower,A',B']
  have price:=le_of_mul_le_mul_left joint sp
  have qunit:=congrArg (fun x : ℝ=>q^2*x) unit
  have quad : (s-q*Real.cos t)^2≤1-u^2 := by dsimp [u];nlinarith only [qunit,price]
  have inside : 0≤1-u^2 := (sq_nonneg _).trans quad
  have us : 0≤u := mul_nonneg qp.le sn
  have uh : u≤1 := by nlinarith only [inside,sq_nonneg (u-1)]
  have sqrt1 := Real.sq_sqrt inside
  have delta : q*Real.cos t-s≤Real.sqrt (1-u^2) := Real.le_sqrt_of_sq_le (by nlinarith only [quad])
  have cos : Real.sqrt (q^2-u^2)=q*Real.cos t := by
    have id : q^2-u^2=(q*Real.cos t)^2 := by dsimp [u];nlinarith only [qunit]
    rw [id,Real.sqrt_sq (mul_nonneg qp.le cs)]
  have rat : u/q=Real.sin t := by dsimp [u];field_simp [qp.ne']
  have sd : (s*u/q)^2≤sqDist A B/4 := by
    have g:=congrArg (fun x : ℝ=>a*b*x) unit
    rw [show s*u/q=s*(u/q) by ring,rat,mul_pow,ss,expand,a2,b2,gram]
    nlinarith only [g,sq_nonneg (a-b)]
  have phase : angle A B=2*Real.arcsin (u/q) := by
    rw [rat,Real.arcsin_sin (by linarith [Real.pi_pos,t0]) t1];exact ta.symm
  exact ⟨us,uh,sp.le,by rw [cos];linarith only [delta],sd,phase⟩

theorem support {A B H W S : Point} (hand : length H=(Q0:ℝ))
    (a : sqDist A H≤1) (b : sqDist B H≤1) (c : sqDist A W≤1) (d : sqDist B W≤1) (e : sqDist S W≤1) :
    sqDist H S+41*angle A B<21453/1000 := by
  obtain ⟨l,h,sp,obs,leg,phase⟩:=polar (by norm_num [Q0,Root.cap]) hand a b
  have len:=lens (by norm_num : (0:ℝ)≤1) (by simpa using a) (by simpa using b) (by simpa using c) (by simpa using d) (by simpa using e)
  have price:=sound (a:=0) (b:=1) (by simpa using l) (by simpa using h) sp obs leg (by simpa using len.2)
    (length_nonneg (vsub H S)) phase 16 checked
  change length (vsub H S)^2+41*angle A B<_ at price
  rw [length_sq] at price
  exact price

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
