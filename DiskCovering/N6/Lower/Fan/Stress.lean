module

public import DiskCovering.N6.Lower.Fan.Model
public import DiskCovering.N6.Lower.Fan.StressCircuit
public import DiskCovering.N6.Lower.Fan.ContactDerivative

@[expose] public section

/-! Positive equilibrium stress at the actual stationary root.
The two stationarity equations are used only for the two nontrivial
boundary torques. No assertion of symmetry for an arbitrary competitor
enters this module. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace DiskCovering.N6.Lower.Fan.Stress
open scoped BigOperators
open StressCircuit
noncomputable section

def u : ℝ := StressCircuit.u exactRoot
def v : ℝ := StressCircuit.v exactRoot
def wc : ℝ := StressCircuit.wc exactRoot
def xc : ℝ := StressCircuit.xc exactRoot
def y : ℝ := StressCircuit.y exactRoot
def z : ℝ := StressCircuit.z exactRoot
def ell : ℝ := StressCircuit.ell exactRoot
def m : ℝ := StressCircuit.m exactRoot
def k : ℝ := StressCircuit.k exactRoot
def turn : ℝ := StressCircuit.turn exactRoot
def ex : ℝ := StressCircuit.ex exactRoot
def ey : ℝ := StressCircuit.ey exactRoot
def fx : ℝ := StressCircuit.fx exactRoot
def fy : ℝ := StressCircuit.fy exactRoot
def den : ℝ := StressCircuit.den exactRoot
def total : ℝ := StressCircuit.total exactRoot

def rawWeight : Edge → ℝ :=
  ![u,v,v,wc,xc,y,y,xc,wc,v,v,u,z,1,ell,z,ell,1]
def weight (e : Edge) : ℝ := rawWeight e / total

def cross (p q : Point) : ℝ := p.1*q.2-p.2*q.1

theorem px1_binding : StressCircuit.px1 exactRoot = x1 a radius := by
  simp only [StressCircuit.px1,f13,f12,f11,f10,f9,f8,f7,f6,f5,f4,f3,f2,f0,
    a,radius,x1,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,pow_two,sub_eq_add_neg]
  ring

theorem py1_binding : StressCircuit.py1 exactRoot = y1 a radius := by
  simpa only [StressCircuit.py1,StressCircuit.px1,f17,f16,f15,f14,f5,
    Rat.cast_one,y1,pow_two,sub_eq_add_neg] using
    congrArg (fun x : ℝ => Real.sqrt (1-x*x)) px1_binding

theorem px2_binding : StressCircuit.px2 exactRoot = x2 b radius := by
  simp only [StressCircuit.px2,f23,f22,f21,f20,f19,f18,f10,f7,f5,f3,f2,f1,
    b,radius,x2,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,pow_two,sub_eq_add_neg]
  ring

theorem py2_binding : StressCircuit.py2 exactRoot = y2 b radius := by
  simpa only [StressCircuit.py2,StressCircuit.px2,f27,f26,f25,f24,f5,
    Rat.cast_one,y2,pow_two,sub_eq_add_neg] using
    congrArg (fun x : ℝ => Real.sqrt (1-x*x)) px2_binding

theorem m_binding : m=(a+b)/2 := by
  simp only [m,StressCircuit.m,f30,f29,f28,f10,f0,f1,a,b,Rat.cast_ofNat,
    div_eq_mul_inv]

theorem k_binding : k=y3 a b radius := by
  have hk : k=Real.sqrt (radius^2-m^2) := by
    simp only [k,StressCircuit.k,f37,f36,f35,f34,f3,f2,radius,
      m,StressCircuit.m,pow_two,sub_eq_add_neg]
  rw [hk,m_binding]
  rfl

theorem turn_binding : turn=2*radius*Real.sqrt (1-radius^2) := by
  simp only [turn,StressCircuit.turn,f41,f40,f39,f38,f10,f7,f5,f3,f2,
    radius,Rat.cast_one,Rat.cast_ofNat,pow_two,sub_eq_add_neg]; ring

private theorem factor_binding : f44 exactRoot=1-2*radius^2 := by
  simp only [f44,f43,f42,f10,f5,f3,f2,radius,
    Rat.cast_one,Rat.cast_ofNat,pow_two,sub_eq_add_neg]; ring

theorem px5_binding : StressCircuit.px5 exactRoot = x5 a radius := by
  change f47 exactRoot = _
  rw [f47,f45,f46,factor_binding]
  change StressCircuit.px1 exactRoot*(1-2*radius^2)+
    turn*StressCircuit.py1 exactRoot = x5 a radius
  rw [px1_binding,py1_binding,turn_binding]
  simp only [x5]
  ring

theorem py5_binding : StressCircuit.py5 exactRoot = y5 a radius := by
  change f51 exactRoot = _
  rw [f51,f48,f50,f49,factor_binding]
  change StressCircuit.py1 exactRoot*(1-2*radius^2)+
    -(turn*StressCircuit.px1 exactRoot) = y5 a radius
  rw [px1_binding,py1_binding,turn_binding]
  simp only [y5]
  ring

theorem px4_binding : StressCircuit.px4 exactRoot = x4 a b radius := by
  have hpx2 : f23 exactRoot = x2 b radius := px2_binding
  simp only [StressCircuit.px4,f54,f53,f52,f33,f32,f31,f29,f10,f1,f0,
    x4,x3,hpx2,a,b,Rat.cast_ofNat,
    div_eq_mul_inv,sub_eq_add_neg]

theorem py4_binding : StressCircuit.py4 exactRoot = y4 a b radius := by
  change StressCircuit.py2 exactRoot+k=y4 a b radius
  rw [py2_binding,k_binding]
  rfl

theorem ex_binding : ex=x2 b radius-b := by
  have hpx2 : f23 exactRoot = x2 b radius := px2_binding
  simp only [ex,StressCircuit.ex,f56,f53,f1,hpx2,b,sub_eq_add_neg]
theorem ey_binding : ey=y2 b radius := py2_binding

theorem fx_binding : fx=x5 a radius-x4 a b radius := by
  simp only [fx,StressCircuit.fx,f58,f57,← px5_binding,← px4_binding,
    StressCircuit.px5,StressCircuit.px4,sub_eq_add_neg]
theorem fy_binding : fy=y5 a radius-y4 a b radius := by
  simp only [fy,StressCircuit.fy,f60,f59,← py5_binding,← py4_binding,
    StressCircuit.py5,StressCircuit.py4,sub_eq_add_neg]

theorem den_formula : den= -fx*k-fy*m := by
  simp only [den,StressCircuit.den,f65,f64,f63,f62,f61,fx,fy,m,k,
    StressCircuit.fx,StressCircuit.fy,StressCircuit.m,StressCircuit.k]
  ring

theorem wc_formula : wc=(-ex*k-ey*m)/den := by
  simp only [wc,StressCircuit.wc,f71,f70,f69,f68,f67,f66,f61,
    ex,ey,m,k,den,StressCircuit.ex,StressCircuit.ey,StressCircuit.m,
    StressCircuit.k,StressCircuit.den,div_eq_mul_inv]
  ring

theorem xc_formula : xc=(fx*ey-fy*ex)/den := by
  simp only [xc,StressCircuit.xc,f76,f75,f74,f73,f72,f70,
    fx,fy,ex,ey,den,StressCircuit.fx,StressCircuit.fy,StressCircuit.ex,
    StressCircuit.ey,StressCircuit.den,div_eq_mul_inv]
  ring

theorem z_formula : z=(ey/k+ex/m)/2 := by
  simp only [z,StressCircuit.z,f82,f81,f80,f79,f78,f77,f29,f10,
    ey,k,ex,m,StressCircuit.ey,StressCircuit.k,StressCircuit.ex,
    StressCircuit.m,div_eq_mul_inv,Rat.cast_ofNat]

theorem ell_formula : ell=(ey/k-ex/m)/2 := by
  simp only [ell,StressCircuit.ell,f85,f84,f83,f80,f79,f78,f77,f29,f10,
    ey,k,ex,m,StressCircuit.ey,StressCircuit.k,StressCircuit.ex,
    StressCircuit.m,div_eq_mul_inv,Rat.cast_ofNat,sub_eq_add_neg]

theorem u_formula : u=z*m/(-a-x1 a radius) := by
  have hpx1 : f13 exactRoot = x1 a radius := px1_binding
  simp only [u,StressCircuit.u,f90,f89,f88,f87,f86,f31,f0,
    z,StressCircuit.z,m,StressCircuit.m,hpx1,
    a,div_eq_mul_inv,sub_eq_add_neg]

theorem y_formula : y=ell*m/ex := by
  simp only [y,StressCircuit.y,f93,f92,f91,ell,StressCircuit.ell,
    m,StressCircuit.m,ex,StressCircuit.ex,div_eq_mul_inv]

theorem v_formula : v=2*u*a*(y1 a radius)/turn := by
  have hpy1 : f17 exactRoot = y1 a radius := py1_binding
  simp only [v,StressCircuit.v,f98,f97,f96,f95,f94,f10,f0,
    u,StressCircuit.u,turn,StressCircuit.turn,hpy1,
    a,Rat.cast_ofNat,div_eq_mul_inv]; ring

theorem total_formula : total=∑ e, rawWeight e := by
  simp [total,StressCircuit.total,f117,f116,f115,f114,f113,f112,
    f111,f110,f109,f108,f107,f106,f105,f104,f103,f102,f101,f100,f99,
    rawWeight,u,v,wc,xc,y,z,ell,StressCircuit.u,StressCircuit.v,
    StressCircuit.wc,StressCircuit.xc,StressCircuit.y,StressCircuit.z,
    StressCircuit.ell,f5,Rat.cast_one,Rat.cast_zero,Fin.sum_univ_succ]; ring

theorem u_pos : 0 < u := StressCircuit.u_pos exactRoot exactRoot_mem
theorem v_pos : 0 < v := StressCircuit.v_pos exactRoot exactRoot_mem
theorem wc_pos : 0 < wc := StressCircuit.wc_pos exactRoot exactRoot_mem
theorem xc_pos : 0 < xc := StressCircuit.xc_pos exactRoot exactRoot_mem
theorem y_pos : 0 < y := StressCircuit.y_pos exactRoot exactRoot_mem
theorem z_pos : 0 < z := StressCircuit.z_pos exactRoot exactRoot_mem
theorem ell_pos : 0 < ell := StressCircuit.ell_pos exactRoot exactRoot_mem
theorem m_pos : 0 < m := StressCircuit.m_pos exactRoot exactRoot_mem
theorem k_pos : 0 < k := StressCircuit.k_pos exactRoot exactRoot_mem
theorem turn_pos : 0 < turn := StressCircuit.turn_pos exactRoot exactRoot_mem
theorem ex_pos : 0 < ex := StressCircuit.ex_pos exactRoot exactRoot_mem
theorem ey_pos : 0 < ey := StressCircuit.ey_pos exactRoot exactRoot_mem
theorem total_pos : 0 < total := StressCircuit.total_pos exactRoot exactRoot_mem

theorem den_ne : den ≠ 0 := ne_of_lt (StressCircuit.den_neg exactRoot exactRoot_mem)
theorem y1_pos : 0 < N6.y1 a radius := by
  rw [← py1_binding]
  exact StressCircuit.py1_pos exactRoot exactRoot_mem
theorem y2_pos : 0 < N6.y2 b radius := by
  rw [← py2_binding]
  exact StressCircuit.py2_pos exactRoot exactRoot_mem

theorem a_gap_pos : 0 < -a-x1 a radius := by
  have hpx1 : f13 exactRoot = x1 a radius := px1_binding
  have h := StressCircuit.range88 exactRoot exactRoot_mem
  have hpos : 0 < StressCircuit.f88 exactRoot :=
    lt_of_lt_of_le (by norm_num [StressCircuit.b88]) h.1
  simpa only [StressCircuit.f88,StressCircuit.f87,StressCircuit.f31,
    StressCircuit.f0,hpx1,a,sub_eq_add_neg] using hpos

theorem weight_pos (e : Edge) : 0 < weight e := by
  apply div_pos _ total_pos
  fin_cases e <;> norm_num [rawWeight]
  all_goals
    first
    | exact u_pos
    | exact v_pos
    | exact wc_pos
    | exact xc_pos
    | exact y_pos
    | exact z_pos
    | exact ell_pos

theorem weight_sum : ∑ e, weight e=1 := by
  simp_rw [weight]
  rw [← Finset.sum_div,← total_formula,div_self total_pos.ne']

theorem weight_binding (e : Edge) : weight e = ![
  StressCircuit.weight0 exactRoot,StressCircuit.weight1 exactRoot,
  StressCircuit.weight2 exactRoot,StressCircuit.weight3 exactRoot,
  StressCircuit.weight4 exactRoot,StressCircuit.weight5 exactRoot,
  StressCircuit.weight6 exactRoot,StressCircuit.weight7 exactRoot,
  StressCircuit.weight8 exactRoot,StressCircuit.weight9 exactRoot,
  StressCircuit.weight10 exactRoot,StressCircuit.weight11 exactRoot,
  StressCircuit.weight12 exactRoot,StressCircuit.weight13 exactRoot,
  StressCircuit.weight14 exactRoot,StressCircuit.weight15 exactRoot,
  StressCircuit.weight16 exactRoot,StressCircuit.weight17 exactRoot] e := by
  fin_cases e <;> first
    | rfl
    | simp [weight, rawWeight, StressCircuit.weight13, StressCircuit.weight17,
        f125, f118, f5, total, StressCircuit.total, one_div]

/-- The complete free-node balance reduces to these six scalar equations. -/
theorem force_equations :
    wc*fx+xc*m=ex ∧ wc*fy-xc*k=ey ∧
    (z-ell)*m=ex ∧ (z+ell)*k=ey ∧
    u*(-a-x1 a radius)=z*m ∧ y*ex=ell*m := by
  have hm := m_pos.ne'
  have hk := k_pos.ne'
  have hd : -fx*k-fy*m ≠ 0 := by simpa only [den_formula] using den_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wc_formula,xc_formula]
    field_simp [den_ne]
    rw [den_formula]
    ring
  · rw [wc_formula,xc_formula]
    field_simp [den_ne]
    rw [den_formula]
    ring
  · rw [z_formula,ell_formula]
    field_simp [hm,hk]; ring
  · rw [z_formula,ell_formula]
    field_simp [hm,hk]; ring
  · rw [u_formula]
    exact div_mul_cancel₀ _ a_gap_pos.ne'
  · rw [y_formula]
    exact div_mul_cancel₀ _ ex_pos.ne'

theorem root_stationary_a : deriv (fun t => contactResidual t b radius) a=0 := by
  have h := congrArg (fun p : Point3 => p.1.2) exactRoot_zero
  simpa [rootSystem,a,b,radius] using h

theorem root_stationary_b : deriv (fun t => contactResidual a t radius) b=0 := by
  have h := congrArg (fun p : Point3 => p.2) exactRoot_zero
  simpa [rootSystem,a,b,radius] using h

theorem da_formula : ContactDerivative.da a radius=(-a-x1 a radius)/a := by
  simp only [ContactDerivative.da,x1]
  field_simp [a_pos.ne']
  ring

theorem db_formula : ContactDerivative.db b radius=-ex/b := by
  rw [ex_binding]
  simp only [ContactDerivative.db,x2]
  field_simp [b_pos.ne']
  ring

theorem da_pos : 0 < ContactDerivative.da a radius := by
  rw [da_formula]
  exact div_pos a_gap_pos a_pos

theorem db_ne : ContactDerivative.db b radius ≠ 0 := by
  rw [db_formula]
  exact div_ne_zero (neg_ne_zero.mpr ex_pos.ne') b_pos.ne'

/-- Actual stationarity, rewritten in the geometric coordinates. -/
theorem stationary_torques :
    wc*((x5 a radius)*fy-(y5 a radius)*fx)=v*turn/2 ∧
    xc*((x2 b radius)*k+(y2 b radius)*m)=b*y*(y2 b radius) := by
  have hy1sq : (y1 a radius)^2=1-(x1 a radius)^2 :=
    Real.sq_sqrt radicand1_nonneg
  have hy2sq : (y2 b radius)^2=1-(x2 b radius)^2 :=
    Real.sq_sqrt radicand2_nonneg
  have hk0 : 0 < radius^2-((a+b)/2)^2 := by
    rw [← Real.sq_sqrt radicand3_nonneg]
    change 0 < (N6.y3 a b radius)^2
    rw [← k_binding]
    exact sq_pos_of_pos k_pos
  have h1 : 0 < 1-(x1 a radius)^2 := by
    rw [← hy1sq]
    exact sq_pos_of_pos y1_pos
  have h2 : 0 < 1-(x2 b radius)^2 := by
    rw [← hy2sq]
    exact sq_pos_of_pos y2_pos
  have hkne : N6.y3 a b radius ≠ 0 := by
    rw [← k_binding]
    exact k_pos.ne'
  have ha := ContactDerivative.contactResidual_deriv_a a b radius a_pos.ne' h1 hk0
  have hb := ContactDerivative.contactResidual_deriv_b a b radius b_pos.ne' h2 hk0
  rw [root_stationary_a] at ha
  rw [root_stationary_b] at hb
  have hfa :
      -(ContactDerivative.da a radius)/(y1 a radius)*
          ((x5 a radius)*fy-(y5 a radius)*fx)+
        (fx+m*fy/k)/2=0 := by
    rw [fx_binding,fy_binding,m_binding,k_binding]
    simp only [x5,y5] at ha ⊢
    field_simp [y1_pos.ne',hkne] at ha ⊢
    nlinarith only [ha]
  have hfb : fx*(1-2*ContactDerivative.db b radius)+
      fy*(2*(x2 b radius)*ContactDerivative.db b radius/(y2 b radius)+m/k)=0 := by
    rw [fx_binding,fy_binding,m_binding,k_binding]
    field_simp [y2_pos.ne',hkne] at hb ⊢
    nlinarith only [hb]
  obtain ⟨he0,he1,hq0,hq1,hu,hy⟩ := force_equations
  have hsum : m*z=ex*(1+y) := by
    linear_combination hq0 - hy
  constructor
  · have htwo : wc*(fx+m*fy/k)=2*m*z := by
      field_simp [k_pos.ne']
      linear_combination k*he0 + m*he1 - k*hq0 - m*hq1
    have hbal :
        -(ContactDerivative.da a radius)/(y1 a radius)*
          (wc*((x5 a radius)*fy-(y5 a radius)*fx))+m*z=0 := by
      linear_combination wc*hfa - (1/2 : ℝ)*htwo
    have htor : wc*((x5 a radius)*fy-(y5 a radius)*fx)=
        m*z*(y1 a radius)/(ContactDerivative.da a radius) := by
      field_simp [da_pos.ne',y1_pos.ne'] at hbal ⊢
      nlinarith only [hbal]
    rw [htor,v_formula,da_formula,mul_comm m z,← hu]
    field_simp [turn_pos.ne',a_pos.ne',a_gap_pos.ne']
  · let d : ℝ := ContactDerivative.db b radius
    have he : ex = -b*d := by
      dsimp [d]
      rw [db_formula]
      field_simp [b_pos.ne']
    have hx2 : x2 b radius=ex+b := by rw [ex_binding]; ring
    rw [hx2,← ey_binding]
    have hfb' : fx*(1-2*d)+fy*(2*(ex+b)*d/ey+m/k)=0 := by
      simpa only [d,hx2,ey_binding] using hfb
    have hscaled : fx*(1-2*d)*ey*k+fy*(2*(ex+b)*d*k+m*ey)=0 := by
      field_simp [ey_pos.ne',k_pos.ne'] at hfb' ⊢
      nlinarith only [hfb']
    have hWF : wc*fx=ex-xc*m := by linarith only [he0]
    have hWG : wc*fy=ey+xc*k := by linarith only [he1]
    have hc : (ex-xc*m)*(1-2*d)*ey*k+
        (ey+xc*k)*(2*(ex+b)*d*k+m*ey)=0 := by
      calc
        _ = wc*(fx*(1-2*d)*ey*k+fy*(2*(ex+b)*d*k+m*ey)) := by
          rw [← hWF,← hWG]
          ring
        _ = 0 := by rw [hscaled,mul_zero]
    have hEQ : ex*k+m*ey=2*m*z*k := by
      linear_combination -k*hq0 - m*hq1
    have haux : m*z+b*d = -b*y*d := by rw [hsum,he]; ring
    have hid : (ex-xc*m)*(1-2*d)*ey*k+
        (ey+xc*k)*(2*(ex+b)*d*k+m*ey) =
        ey*(ex*k+m*ey)+2*d*k*(b*ey+xc*((ex+b)*k+m*ey)) := by ring
    rw [hid,hEQ] at hc
    have hgroup : ey*(2*m*z*k)+2*d*k*(b*ey+xc*((ex+b)*k+m*ey)) =
        2*k*(ey*(m*z+b*d)+d*xc*((ex+b)*k+m*ey)) := by ring
    rw [hgroup,haux] at hc
    have hzero : (2*k)*(d*(xc*((ex+b)*k+ey*m)-b*y*ey))=0 := by
      convert hc using 1; ring
    have hd : d*(xc*((ex+b)*k+ey*m)-b*y*ey)=0 :=
      (mul_eq_zero.mp hzero).resolve_left
        (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) k_pos.ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (show d ≠ 0 from db_ne))

theorem ear_torque :
    (x1 a radius)*(y5 a radius)-(y1 a radius)*(x5 a radius)=-turn := by
  have hunit : (x1 a radius)^2+(y1 a radius)^2=1 := by
    simpa [sqDist,point1] using actual_contacts.1
  rw [x5,y5,turn_binding]
  linear_combination -(2*radius*Real.sqrt (1-radius^2))*hunit

/-- Free equilibrium before the fixed orthogonal normalization. -/
theorem raw_free_balance (i : Free) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight rawPoint) (Fin.natAdd 6 i)=(0,0) := by
  obtain ⟨he0,he1,hq0,hq1,hu,hy⟩ := force_equations
  simp only [ex_binding,ey_binding,fx_binding,fy_binding,m_binding,k_binding,x3,x4,y4]
    at he0 he1 hq0 hq1 hu hy
  fin_cases i <;> apply Prod.ext <;>
    simp [divergence,scalarDivergence,weightedForce,weight,rawWeight,
      edges,rawPoint,pointA,pointB,pointC,pointD,point1,point2,point3,point5,
      mirror,vsmul,vsub,x3,x4,y4,Fin.sum_univ_succ] <;>
    field_simp [total_pos.ne'] <;> nlinarith [he0,he1,hq0,hq1,hu,hy]

/-- All six anchor resultants are radial. The two middle torques are
exact consequences of g_a=g_b=0, with every canceled divisor proved nonzero. -/
theorem raw_boundary_tangent (i : Anchor) :
    cross (rawPoint (Fin.castAdd 8 i))
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges weight rawPoint) (Fin.castAdd 8 i))=0 := by
  obtain ⟨h5,h2⟩ := stationary_torques
  have h1 : u*a*(y1 a radius)=v*turn/2 := by
    rw [v_formula]
    field_simp [turn_pos.ne']
  have hear := ear_torque
  have hearv := congrArg (fun s : ℝ => v*s) hear
  simp only [fx_binding,fy_binding,x3,x4,y4] at h5
  simp only [m_binding,k_binding] at h2
  fin_cases i <;>
    simp [cross,divergence,scalarDivergence,weightedForce,weight,rawWeight,
      edges,rawPoint,pointA,pointB,pointC,pointD,point1,point2,point3,point5,
      mirror,vsmul,vsub,x3,x4,y4,Fin.sum_univ_succ] <;>
    field_simp [total_pos.ne'] <;> nlinarith only [h1,h5,h2,hearv]

private theorem scalar_divergence_linear (source target : Edge → Vertex)
    (α β : ℝ) (f g : Edge → ℝ) (v : Vertex) :
    scalarDivergence source target (fun e => α*f e+β*g e) v =
      α*scalarDivergence source target f v+β*scalarDivergence source target g v := by
  have hs (s : Edge → Vertex) :
      (∑ e, if s e=v then α*f e+β*g e else 0) =
        α*(∑ e, if s e=v then f e else 0)+
        β*(∑ e, if s e=v then g e else 0) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  unfold scalarDivergence
  rw [hs source,hs target]
  ring

private theorem normalize_divergence (v : Vertex) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight candidatePoint) v =
    normalizePoint (divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight rawPoint) v) := by
  have hx (e : Edge) : (weightedForce edges weight candidatePoint e).1 =
      x1 a radius*(weightedForce edges weight rawPoint e).1+
        y1 a radius*(weightedForce edges weight rawPoint e).2 := by
    simp only [weightedForce,candidatePoint,normalizePoint,vsmul,vsub]
    ring
  have hy (e : Edge) : (weightedForce edges weight candidatePoint e).2 =
      y1 a radius*(weightedForce edges weight rawPoint e).1+
        (-x1 a radius)*(weightedForce edges weight rawPoint e).2 := by
    simp only [weightedForce,candidatePoint,normalizePoint,vsmul,vsub]
    ring
  apply Prod.ext
  · simp only [divergence,normalizePoint]
    simp_rw [hx]
    exact scalar_divergence_linear _ _ _ _ _ _ _
  · simp only [divergence,normalizePoint]
    simp_rw [hy]
    rw [scalar_divergence_linear]
    ring

theorem candidate_free_balance (i : Free) :
    divergence (fun e => (edges e).1) (fun e => (edges e).2)
      (weightedForce edges weight candidatePoint) (Fin.natAdd 6 i)=(0,0) := by
  rw [normalize_divergence,raw_free_balance]
  simp [normalizePoint]

theorem candidate_boundary_tangent (i : Anchor) :
    cross (candidatePoint (Fin.castAdd 8 i))
      (divergence (fun e => (edges e).1) (fun e => (edges e).2)
        (weightedForce edges weight candidatePoint) (Fin.castAdd 8 i))=0 := by
  rw [normalize_divergence]
  have hid (p q : Point) : cross (normalizePoint p) (normalizePoint q)=
      -((x1 a radius)^2+(y1 a radius)^2)*cross p q := by
    simp [normalizePoint,cross]
    ring
  rw [candidatePoint,hid,raw_boundary_tangent,mul_zero]

end
end DiskCovering.N6.Lower.Fan.Stress
