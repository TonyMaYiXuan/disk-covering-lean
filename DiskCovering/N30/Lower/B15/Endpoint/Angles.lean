module

public import DiskCovering.N30.Lower.B15.Endpoint.Polynomial
public import DiskCovering.N30.Lower.B15.PhysicalLongCells
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
meta import DiskCovering.N30.Lower.B15.Endpoint.Polynomial
meta import DiskCovering.N30.Lower.B15.PhysicalLongCells
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Endpoint
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)

open Classification.OwnerWindows DiskCovering.N30.Lower.B15.PhysicalLongCells Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi
noncomputable section

def beta (q v : ℝ) := Real.arctan (Real.sin v/(q-Real.cos v))

private theorem trig_gates :
    Exact.Interval.RationalTrig.checkCosRadian (1/3) 0 (189/200)=true ∧
    Exact.Interval.RationalTrig.checkSinRadian (11/50) (21804/100000) 1=true ∧
    Exact.Interval.RationalTrig50.checkSinPi (1/15) ⟨201/1000,21/100⟩=true := by native_decide

private theorem max_alpha {r : ℝ} (hr : 0≤r) (hU : r<upperRadius) :
    0≤Real.arcsin r ∧ Real.arcsin r≤11/50 := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ trig_gates.2.1).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hs
  refine ⟨Real.arcsin_nonneg.mpr hr,?_⟩
  apply (Real.arcsin_le_iff_le_sin (by
    constructor
    · linarith
    · exact hU.le.trans (by norm_num [upperRadius,upperRadiusQ]))
    (by constructor <;> nlinarith [Real.pi_gt_three])).mpr
  have hu : upperRadius < 21804/100000 := by norm_num [upperRadius,upperRadiusQ]
  linarith

theorem endpoint_radius_bounds {n : Nat} (D : RadialStrictVoronoiCover n radius) (hB : D.B=15) :
    1/5<D.rho ∧ 9/2≤1/D.rho ∧ 1/D.rho≤5 := by
  have hs := (Exact.Interval.RationalTrig50.checkSinPi_sound trig_gates.2.2).1
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hs
  have hlow : 1/5<D.rho := by
    by_contra! hn
    have hh (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i<(1/15 : ℝ) := (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D)
      (by norm_num) (by linarith) i
    let : Nonempty (Fin D.B) := ⟨⟨0,by omega⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hh i)
    rw [(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] at hsum
    norm_num [hB] at hsum
  have hp : 0<D.rho := by linarith
  have hU := D.rho_lt.trans radius_lt_upperRadius
  refine ⟨hlow,(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr (by linarith)⟩
  norm_num [upperRadius,upperRadiusQ] at hU
  linarith

private theorem beta_bounds {q v : ℝ} (hq : 9/2≤q) (hv : 0≤v) (hV : v≤Real.pi) :
    0≤beta q v ∧ beta q v ≤ Real.sin v/(q-Real.cos v) := by
  have h := Real.sin_nonneg_of_mem_Icc ⟨hv,hV⟩
  have hd : 0<q-Real.cos v := by linarith [Real.cos_le_one v]
  have hn : 0≤beta q v := Real.arctan_nonneg.mpr (div_nonneg h hd.le)
  have hb := Real.le_tan hn (Real.arctan_lt_pi_div_two _)
  simpa only [beta,Real.tan_arctan] using And.intro hn hb

private theorem beta_uniform {q v : ℝ} (hq : 9/2≤q) (hv : 0≤v) (hV : v≤Real.pi) :
    beta q v≤2/7 ∧ beta q v≤2*v/7 := by
  have hh := (beta_bounds hq hv hV).2
  have hd : 7/2≤q-Real.cos v := by linarith [Real.cos_le_one v]
  have hpos : 0<q-Real.cos v := by linarith
  constructor <;> apply hh.trans <;> apply (div_le_iff₀ hpos).mpr
  · linarith [Real.sin_le_one v]
  · nlinarith only [Real.sin_le hv,mul_le_mul_of_nonneg_left hd hv]

private theorem trig_comparison (m q v gamma X Y scale : ℝ) (hscale : 0<scale)
    (ht : 0<q-Real.cos v)
    (hc : Real.cos gamma=X/scale) (hs : Real.sin gamma=Y/scale)
    (hpoly : b m q (Real.cos v)*Y < Real.sin v*a m q (Real.cos v)*X) :
    0<m*Real.sin v*Real.cos (2*beta q v+gamma)-
      (q-m*Real.cos v)*Real.sin (2*beta q v+gamma) := by
  let y:=Real.sin v
  let c:=Real.cos v
  let t:=q-c
  let cb:=Real.cos (beta q v)
  let gain := cb^2/t^2
  have ht' : 0<t := ht
  have hcb : 0<cb := Real.cos_arctan_pos _
  have hy : y^2=1-c^2 := by linarith only [Real.sin_sq_add_cos_sq v]
  have hratio : Real.sin (beta q v)=(y/t)*cb := by
    have htan : Real.tan (beta q v)=y/t := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff (ne_of_gt hcb)).mp htan
  have cos2 : Real.cos (2*beta q v)=(t^2-y^2)*gain := by
    rw [Real.cos_two_mul',hratio]
    change cb^2-(y/t*cb)^2=(t^2-y^2)*(cb^2/t^2)
    field_simp [ht'.ne']
  have sin2 : Real.sin (2*beta q v)=2*y*t*gain := by
    rw [Real.sin_two_mul,hratio]
    change 2*(y/t*cb)*cb=2*y*t*(cb^2/t^2)
    field_simp [ht'.ne']
  have hA : m*y*(t^2-y^2)-(q-m*c)*(2*y*t)=y*a m q c := by
    rw [hy]
    dsimp only [a,t]
    ring
  have hB : m*y*(2*y*t)+(q-m*c)*(t^2-y^2)=b m q c := by
    dsimp only [b,t]
    linear_combination (2*m*(q-c)-(q-m*c))*hy
  have heq : m*y*Real.cos (2*beta q v+gamma)-(q-m*c)*Real.sin (2*beta q v+gamma)=
      gain/scale*(y*a m q c*X-b m q c*Y) := by
    rw [Real.cos_add,Real.sin_add,cos2,sin2,hc,hs,←hA,←hB]
    ring
  change 0<m*y*Real.cos (2*beta q v+gamma)-(q-m*c)*Real.sin (2*beta q v+gamma)
  rw [heq]
  exact mul_pos (div_pos (div_pos (sq_pos_of_pos hcb) (sq_pos_of_pos ht')) hscale)
    (sub_pos.mpr hpoly)

private theorem square_cut {p t : ℝ} (hp : 0≤p) (h : 0<p^2-t^2) : t<p := by
  by_contra! hn
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (hp.trans hn) hp),h]

private theorem compare {q v r : ℝ} (hq : 9/2≤q) (hQ : q≤5) (hr : 0<r) (hqr : q*r=1)
    (hv : 1/3≤v) (hV : v≤Real.pi/2) (m : Nat) (hm : m=3 ∨ m=4)
    (hc : (m : ℝ)≤q*Real.cos v) :
    let s : ℝ := if m=3 then 1 else 3
    let g := 2*beta q v+s*Real.arcsin r
    0<(m : ℝ)*Real.sin v*Real.cos g-(q-m*Real.cos v)*Real.sin g := by
  let c:=Real.cos v
  let y:=Real.sin v
  let alpha:=Real.arcsin r
  let z:=q*Real.cos alpha
  have hq0 : 0<q := by linarith
  have hr1 : r<1 := by
    by_contra! hn
    have hmul:=mul_le_mul_of_nonneg_left hn hq0.le
    nlinarith only [hqr,hq,hmul]
  have hs : Real.sin alpha=r := Real.sin_arcsin (by linarith) hr1.le
  have hcos0 : 0<Real.cos alpha := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.arcsin_nonneg.mpr hr.le,Real.pi_pos],
     Real.arcsin_lt_pi_div_two.mpr hr1⟩
  have hz : 0<z := mul_pos hq0 hcos0
  have hx : Real.cos alpha=z/q := (eq_div_iff hq0.ne').mpr (by dsimp only [z]; ring)
  have hy : 0<y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hyy : y^2=1-c^2 := by linarith only [Real.sin_sq_add_cos_sq v]
  have hzz : z^2=q^2-1 := by
    have hh:=Real.sin_sq_add_cos_sq alpha
    rw [hs] at hh
    dsimp only [z]
    linear_combination q^2*hh-(q*r+1)*hqr
  have cUpper : c≤189/200 := by
    have hrad := (Exact.Interval.RationalTrig.cosRadianBounds_sound _ _ _ trig_gates.1).2
    norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] at hrad
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos]) hv).trans hrad
  have ht : 0<q-c := by linarith [Real.cos_le_one v]
  have sq_of_A (M : ℝ) (hM : 0≤M-2) (hMc : 0≤c) (hqM : M < (M-2)*q^2) : 0<a M q c := by
    dsimp [a]
    nlinarith only [hqM,mul_nonneg hq0.le hMc]
  have c0 : 0≤c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hV⟩
  rcases hm with rfl|rfl
  · have h3 : (3 : ℝ) ≤ q*c := by
      norm_num at hc
      exact hc
    have cL : 3/5≤c := by nlinarith only [h3,mul_le_mul_of_nonneg_right hQ c0]
    have hA : 0<a 3 q c := sq_of_A 3 (by norm_num) c0 (by nlinarith [sq_nonneg (q-9/2)])
    have hP:=positive3 q c hq hQ cL cUpper
    have hsq : 0<(y*a 3 q c*z)^2-(b 3 q c*1)^2 := by
      simp only [mul_pow,hyy,hzz,mul_one]
      exact hP
    have hb := square_cut (mul_nonneg (mul_nonneg hy.le hA.le) hz.le) hsq
    have gs : Real.sin alpha=1/q := by rw [hs]; exact (eq_div_iff hq0.ne').mpr (by linarith)
    simpa [alpha] using trig_comparison 3 q v alpha z 1 q hq0 ht hx gs hb
  · have h4 : (4 : ℝ) ≤ q*c := by
      norm_num at hc
      exact hc
    have cL : 4/5≤c := by nlinarith only [h4,mul_le_mul_of_nonneg_right hQ c0]
    have hA : 0<a 4 q c := sq_of_A 4 (by norm_num) c0 (by nlinarith [sq_nonneg (q-9/2)])
    have hfactor : 0<q^2-4 := by nlinarith [sq_nonneg (q-9/2)]
    have hP:=positive4 q c hq hQ cL cUpper
    have hsq : 0<(y*a 4 q c*(z*(q^2-4)))^2-(b 4 q c*(3*q^2-4))^2 := by
      simp only [mul_pow,hyy,hzz]
      unfold poly4 at hP
      linarith only [hP]
    have hb := square_cut (mul_nonneg (mul_nonneg hy.le hA.le) (mul_pos hz hfactor).le) hsq
    have gs : Real.sin (3*alpha)=(3*q^2-4)/q^3 := by
      rw [Real.sin_three_mul,hs]
      apply (eq_div_iff (pow_ne_zero _ hq0.ne')).mpr
      linear_combination (3*q^2-4*((q*r)^2+q*r+1))*hqr
    have gc : Real.cos (3*alpha)=(z*(q^2-4))/q^3 := by
      rw [Real.cos_three_mul,hx]
      field_simp [hq0.ne']
      linear_combination 4 * hzz
    simpa [alpha] using trig_comparison 4 q v (3*alpha) (z*(q^2-4)) (3*q^2-4)
      (q^3) (by positivity) ht gc gs hb

/-- In the entire six/eight rod residual domain the two common-end
inequalities force v < 1/3. The estimate uses the same q in both inequalities. -/
theorem mean_angle_small {q r theta v : ℝ} (hq : 9/2≤q) (hQ : q≤5) (hr : 0<r)
    (hqr : q*r=1) (hU : r<upperRadius) (ht : 0<theta) (hv : 0≤v) (htv : theta+v≤Real.pi/2)
    (m s : Nat) (hm : m=3 ∨ m=4) (hs : (s : ℝ)≤(if m=3 then 1 else 3))
    (paid : theta≤2*beta q v+s*Real.arcsin r)
    (projection : m*Real.sin (theta+v)≤q*Real.sin theta) : v<1/3 := by
  by_contra! hh
  let M : ℝ := m
  let S : ℝ := if m=3 then 1 else 3
  let gamma:=2*beta q v+S*Real.arcsin r
  have hV : v≤Real.pi/2 := by linarith
  have htpi : theta<Real.pi := by linarith [Real.pi_pos]
  have hy := Real.sin_nonneg_of_mem_Icc ⟨hv,by linarith [Real.pi_pos]⟩
  have hcos := Real.cos_nonneg_of_mem_Icc (x:=v) ⟨by linarith [Real.pi_pos],hV⟩
  have hθ := Real.sin_pos_of_pos_of_lt_pi ht htpi
  have hdir : Real.sin theta≤Real.cos v*Real.sin (theta+v) := by
    have hcs := Real.cos_nonneg_of_mem_Icc (x:=theta+v) ⟨by linarith [Real.pi_pos],htv⟩
    have he := Real.sin_sub (theta+v) v
    rw [add_sub_cancel_right] at he
    nlinarith only [he,mul_nonneg hy hcs]
  have hM : 0≤M := Nat.cast_nonneg _
  have hc : M≤q*Real.cos v := by
    apply (mul_le_mul_iff_left₀ hθ).mp
    nlinarith only [mul_le_mul_of_nonneg_left hdir hM,mul_le_mul_of_nonneg_left projection hcos]
  have hA:=max_alpha hr.le hU
  have hS0 : 0≤S := by dsimp only [S]; split <;> norm_num
  have hS3 : S≤3 := by dsimp only [S]; split <;> norm_num
  have hbudget := (beta_uniform hq hv (by linarith [Real.pi_pos])).1
  have hh' : theta≤gamma := by
    dsimp only [gamma]
    change (s : ℝ)≤S at hs
    linarith only [paid,mul_le_mul_of_nonneg_right hs hA.1]
  have hγ : gamma≤Real.pi/2 := by
    have hx := mul_le_mul hS3 hA.2 hA.1 (by norm_num)
    dsimp only [gamma]
    linarith [Real.pi_gt_three]
  have co := Real.cos_le_cos_of_nonneg_of_le_pi ht.le (hγ.trans (by linarith [Real.pi_pos])) hh'
  have si := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hγ hh'
  have hmax : M≤4 := by rcases hm with e|e <;> norm_num [M,e]
  have htpos : 0≤q-M*Real.cos v := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one v) hM,hmax,hq]
  have L:=mul_le_mul_of_nonneg_left co (mul_nonneg hM hy)
  have R:=mul_le_mul_of_nonneg_left si htpos
  have H:=compare hq hQ hr hqr hh hV m hm hc
  change 0<M*Real.sin v*Real.cos gamma-(q-M*Real.cos v)*Real.sin gamma at H
  change M*Real.sin (theta+v)≤q*Real.sin theta at projection
  rw [Real.sin_add] at projection
  nlinarith only [H,L,R,projection]

private theorem complementary : ∀ i j : Fin 15,steps i j+steps j i = if i=j then 0 else 15 := by
  native_decide

/-- Starting with one physical stress-cell walk, the responsibility count, its
half-turn angle, and both endpoint inequalities refer to the same ordered switches.
Every four-, six-, and eight-rod cell in the common-end domain is excluded. -/
theorem common_end_exit {n : Nat} (D : RadialStrictVoronoiCover n radius) (hb : D.B=15)
    (l : LengthBand) (i j : Fin 15) (s : Nat) (hs : 0<s) (hcount : steps i j=s+2)
    (hshort : delta D i j≤1/2) (path : Joins D hb l i j)
    (v : ℝ) (hv : 0≤v) (htop : Real.pi*delta D i j+v≤Real.pi/2)
    (paid : Real.pi*delta D i j ≤ 2*beta (1/D.rho) v+s*Real.arcsin D.rho)
    (projected : (l.steps : ℝ)/2*Real.sin (Real.pi*delta D i j+v)≤
      (1/D.rho)*Real.sin (Real.pi*delta D i j)) : False := by
  let q:=1/D.rho
  let theta:=Real.pi*delta D i j
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨hR,hq,hQ⟩:=endpoint_radius_bounds D hb
  have hp : 0<D.rho := by linarith
  have inv : q*D.rho=1 := by dsimp only [q]; field_simp
  have hα:=(max_alpha hp.le hU).2
  have hsR : 1≤(s : ℝ) := by exact_mod_cast hs
  have hne : i≠j := by
    intro he
    subst j
    have hh : ∀ a : Fin 15,steps a a=0 := by decide +kernel
    rw [hh] at hcount
    omega
  have sum:=complementary i j
  rw [ite_eq_right hne,hcount] at sum
  have count : (steps j i : ℝ) + s = 13 := by exact_mod_cast (show steps j i+s=13 by omega)
  have window:=actual_window_upper D hb j i
  have hpmax : Real.pi*(maxTurn : ℝ)≤11/50 := by
    norm_num [maxTurn]
    linarith [Real.pi_lt_d4]
  have hcomp:=mul_le_mul_of_nonneg_left window Real.pi_pos.le
  have hlim:=mul_le_mul_of_nonneg_left hpmax (Nat.cast_nonneg (steps j i) : 0≤(steps j i : ℝ))
  have hwind := congrArg (fun x : ℝ => Real.pi*x) (swap_delta D hne)
  have circle : Real.pi≤theta+(13-(s : ℝ))*(11/50) := by
    dsimp only [theta,Function.comp_apply] at hwind ⊢
    nlinarith only [hcomp,hlim,hwind,count]
  have htheta : 0<theta := by linarith [Real.pi_gt_three]
  have hcase:=residual D hb l i j s hs hcount hshort path
  have vs : v<1/3 := by
    rcases hcase with ⟨rfl,rfl⟩|⟨rfl,slo,shi⟩
    · exact mean_angle_small hq hQ hp inv hU htheta hv htop 3 1 (Or.inl rfl) (by norm_num)
        paid (by
          norm_num [theta, q]
          norm_num [Classification.OwnerWindows.LengthBand.steps] at projected
          exact projected)
    · exact mean_angle_small hq hQ hp inv hU htheta hv htop 4 s (Or.inr rfl) (by
        norm_num
        exact_mod_cast shi) paid (by
          norm_num [theta, q]
          norm_num [Classification.OwnerWindows.LengthBand.steps] at projected
          exact projected)
  have hbeta := (beta_uniform hq hv (by linarith [Real.pi_pos] : v≤Real.pi)).2
  have ht := mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg s)
  change theta≤2*beta q v+s*Real.arcsin D.rho at paid
  linarith only [circle,hbeta,ht,paid,vs,Real.pi_gt_d2]

end
end DiskCovering.N30.Lower.B15.Endpoint
