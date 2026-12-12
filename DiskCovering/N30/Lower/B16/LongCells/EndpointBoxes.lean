module

public import DiskCovering.N30.Lower.B15.Endpoint.Angles

@[expose] public section

namespace DiskCovering.N30.Lower.B16.LongCells
open Root (upperRadius)
open B15.Endpoint

def ceilingAngle (s a w : ℚ) : ℚ := 2*(w/(a-1))+s*((1009/1000)/a)

def closes (m s target a b v w : ℚ) : Bool :=
  let T:=ceilingAngle s a w
  let l:=(Exact.Interval.RationalTrig.sinRadianBounds v).1
  let c:=(Exact.Interval.RationalTrig.cosRadianBounds w).1
  let h:=(Exact.Interval.RationalTrig.cosRadianBounds T).1
  let j:=(Exact.Interval.RationalTrig.sinRadianBounds T).2
  decide (T<target) || decide (0≤v ∧ v≤w ∧ w≤1 ∧ 0≤T ∧ T≤1 ∧ 0≤l ∧ 0≤h ∧
    0≤b-m*c ∧ m*l*h>(b-m*c)*j)

def check (m s t : ℚ) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0,a,b,v,w => closes m s t a b v w
  | depth+1,a,b,v,w =>
    if closes m s t a b v w then true else
    if b-a>4*(w-v) then
      check m s t depth a ((a+b)/2) v w && check m s t depth ((a+b)/2) b v w
    else check m s t depth a b v ((v+w)/2) && check m s t depth a b ((v+w)/2) w

private theorem alpha_bound {r : ℝ} (hr : 0≤r) (h : r≤2/9) :
    Real.arcsin r≤(1009/1000)*r := by
  let x:=(1009/1000)*r
  have hx : 0≤x := by dsimp [x];positivity
  have xm : x≤1009/4500 := by dsimp [x];linarith only [h]
  have sq:=pow_le_pow_left₀ hx xm 2
  have prod:=mul_le_mul_of_nonneg_right sq hx
  have sin:=Real.sin_ge_sub_cube hx
  apply (Real.arcsin_le_iff_le_sin (by constructor <;> linarith : r∈Set.Icc (-1:ℝ) 1)
    (by constructor <;> dsimp [x] at * <;> linarith [Real.pi_gt_three])).mpr
  change r≤Real.sin x
  dsimp only [x] at prod sin ⊢
  nlinarith only [prod,sin,hr]

private theorem beta_bound {q v : ℝ} (hq : 4≤q) (hv : 0≤v) (hw : v≤1) :
    beta q v≤v/(q-1) := by
  have d : 0<q-Real.cos v := by linarith [Real.cos_le_one v]
  have hp : 0≤Real.sin v := Real.sin_nonneg_of_mem_Icc ⟨hv,by linarith [Real.pi_gt_three]⟩
  have ha : 0≤beta q v := Real.arctan_nonneg.mpr (div_nonneg hp d.le)
  have le:=Real.le_tan ha (Real.arctan_lt_pi_div_two _)
  rw [beta,Real.tan_arctan] at le
  exact le.trans (((div_le_div_iff_of_pos_right d).mpr (Real.sin_le hv)).trans
    (div_le_div_of_nonneg_left hv (by linarith : 0<q-1) (by linarith [Real.cos_le_one v])))

private theorem leaf_sound {m s t a b v w : ℚ} {q x θ : ℝ}
    (hm : 0≤m) (hs : 0≤s) (ha : 4≤a) (qlo : (a:ℝ)≤q) (qhi : q≤b)
    (vlo : (v:ℝ)≤x) (vhi : x≤w) (x0 : 0≤x) (θ0 : 0≤θ)
    (pay : θ≤2*(x/(q-1))+(s:ℝ)*((1009/1000)/q))
    (proj : (m:ℝ)*Real.sin (θ+x)≤q*Real.sin θ)
    (ok : closes m s t a b v w=true) : θ<(t:ℝ) := by
  let T:=ceilingAngle s a w
  have aq : (4:ℝ)≤a := by exact_mod_cast ha
  have mr : (0:ℝ)≤m := by exact_mod_cast hm
  have sr : (0:ℝ)≤s := by exact_mod_cast hs
  have cap : θ≤(T:ℝ) := by
    have X:=(div_le_div_of_nonneg_left x0 (by linarith : 0<(a:ℝ)-1)
      (by linarith : (a:ℝ)-1≤q-1)).trans ((div_le_div_iff_of_pos_right (by linarith : 0<(a:ℝ)-1)).mpr vhi)
    have Y:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1009/1000)
      (by linarith : 0<(a:ℝ)) qlo) sr
    dsimp only [T,ceilingAngle]
    push_cast
    linarith only [pay,X,Y]
  obtain h|h:=Bool.or_eq_true_iff.mp ok
  · exact cap.trans_lt (by exact_mod_cast (of_decide_eq_true h : T<t))
  obtain ⟨v0,vw,w1,t0,t1,l0,h0,c0,margin⟩:=of_decide_eq_true h
  have vt : |v|≤7 := by rw [abs_of_nonneg v0];linarith
  have wt : |w|≤7 := by rw [abs_of_nonneg (v0.trans vw)];linarith
  have Tt : |T|≤7 := by rw [abs_of_nonneg t0];linarith
  have upper : (T:ℝ)≤1 := by exact_mod_cast t1
  have vr : (0:ℝ)≤v := by exact_mod_cast v0
  have wr : (w:ℝ)≤1 := by exact_mod_cast w1
  have low:=(Exact.Interval.RationalTrig.sinRadian_enclosed v vt).1.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) vlo)
  have high:=(Exact.Interval.RationalTrig.cosRadian_enclosed T Tt).1.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi θ0 (by linarith [Real.pi_gt_three]) cap)
  have cv:=(Exact.Interval.RationalTrig.cosRadian_enclosed w wt).1.trans
    (Real.cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [Real.pi_gt_three]) vhi)
  have sn:=(Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_gt_three] : (T:ℝ)≤Real.pi/2) cap).trans (Exact.Interval.RationalTrig.sinRadian_enclosed T Tt).2
  have lr : (0:ℝ)≤(Exact.Interval.RationalTrig.sinRadianBounds v).1 := by exact_mod_cast l0
  have hr : (0:ℝ)≤(Exact.Interval.RationalTrig.cosRadianBounds T).1 := by exact_mod_cast h0
  have neg : (0:ℝ)≤(b:ℝ)-(m:ℝ)*((Exact.Interval.RationalTrig.cosRadianBounds w).1:ℝ) := by exact_mod_cast c0
  have L:=mul_le_mul_of_nonneg_left (mul_le_mul low high hr (lr.trans low)) mr
  have coeff : q-(m:ℝ)*Real.cos x≤(b:ℝ)-(m:ℝ)*((Exact.Interval.RationalTrig.cosRadianBounds w).1:ℝ) :=
    sub_le_sub qhi (mul_le_mul_of_nonneg_left cv mr)
  have st : 0≤Real.sin θ:=Real.sin_nonneg_of_mem_Icc ⟨θ0,by linarith [Real.pi_gt_three]⟩
  have R:=mul_le_mul coeff sn st neg
  have gap : ((b:ℝ)-(m:ℝ)*((Exact.Interval.RationalTrig.cosRadianBounds w).1:ℝ))*((Exact.Interval.RationalTrig.sinRadianBounds T).2:ℝ)<
      (m:ℝ)*((Exact.Interval.RationalTrig.sinRadianBounds v).1:ℝ)*((Exact.Interval.RationalTrig.cosRadianBounds T).1:ℝ) := by
    exact_mod_cast margin
  rw [Real.sin_add] at proj
  exfalso
  nlinarith only [L,R,gap,proj]

theorem check_sound {m s t : ℚ} {q x θ : ℝ} (hm : 0≤m) (hs : 0≤s) (x0 : 0≤x) (θ0 : 0≤θ)
    (pay : θ≤2*(x/(q-1))+(s:ℝ)*((1009/1000)/q))
    (proj : (m:ℝ)*Real.sin (θ+x)≤q*Real.sin θ)
    (depth : ℕ) (a b v w : ℚ) (ha : 4≤a) (qlo : (a:ℝ)≤q) (qhi : q≤b)
    (vlo : (v:ℝ)≤x) (vhi : x≤w) (ok : check m s t depth a b v w=true) : θ<(t:ℝ) := by
  induction depth generalizing a b v w with
  | zero => exact leaf_sound hm hs ha qlo qhi vlo vhi x0 θ0 pay proj ok
  | succ d ih =>
    simp only [check] at ok
    split at ok
    · exact leaf_sound hm hs ha qlo qhi vlo vhi x0 θ0 pay proj (by assumption)
    · split at ok
      · obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
        by_cases cut : q≤(((a+b)/2:ℚ):ℝ)
        · exact ih a _ v w ha qlo cut vlo vhi left
        · have mid : 4≤(a+b)/2 := by
            have h : a≤b := by exact_mod_cast qlo.trans qhi
            linarith
          exact ih _ b v w mid (le_of_not_ge cut) qhi vlo vhi right
      · obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
        by_cases cut : x≤(((v+w)/2:ℚ):ℝ)
        · exact ih a b v _ ha qlo qhi vlo cut left
        · exact ih a b _ w ha qlo qhi (le_of_not_ge cut) vhi right

theorem common_endpoint {q r θ x : ℝ} (hq : 9/2≤q) (hQ : q≤5)
    (hr : 0<r) (inv : q*r=1) (hU : r<upperRadius) (ht : 0<θ)
    (hx : 0≤x) (top : θ+x≤Real.pi/2) (m s : ℕ) (hm : m=3 ∨ m=4)
    (hs : (s:ℝ)≤(if m=3 then 1 else 3)) (target : ℚ)
    (pay : θ≤2*beta q x+s*Real.arcsin r) (proj : m*Real.sin (θ+x)≤q*Real.sin θ)
    (ok : check m s target 17 (9/2) 5 0 (1/3)=true) : θ<(target:ℝ) := by
  have small:=mean_angle_small hq hQ hr inv hU ht hx top m s hm hs pay proj
  have qr : 0<q:=by linarith
  have rhi : r≤2/9 := by nlinarith only [mul_le_mul_of_nonneg_right hq hr.le,inv]
  have ab:=alpha_bound hr.le rhi
  have id : r=1/q := (eq_div_iff qr.ne').mpr (by rwa [mul_comm])
  rw [id] at ab
  have A : Real.arcsin r≤(1009/1000)/q := by rw [id];simpa only [mul_one_div] using ab
  have B:=beta_bound (by linarith : 4≤q) hx (by linarith : x≤1)
  refine check_sound (m:=(m:ℚ)) (s:=(s:ℚ)) (by positivity) (by positivity) hx ht.le ?_ ?_ 17
    (9/2) 5 0 (1/3) (by norm_num) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hq) (by simpa using hQ)
    (by simpa using hx) (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using small.le) ok
  · push_cast
    linarith only [pay,B,mul_le_mul_of_nonneg_left A (Nat.cast_nonneg s)]
  · simpa only [Rat.cast_natCast] using proj

end DiskCovering.N30.Lower.B16.LongCells
