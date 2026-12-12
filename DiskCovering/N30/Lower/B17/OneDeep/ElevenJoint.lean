module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenScalar

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar
open DiskCovering.N30.Lower.Classification Energy.Analytic.TriangleCapacity
open scoped BigOperators Classical

/-- For the endpoint of a shell edge the feasible witness radius begins at o−1.
The two comparisons select precisely which branches can occur on the rectangle. -/
def feeCut (ol oh tl th a : ℚ) : Bool :=
  let c:=cosBound a
  let d:=max 0 (ol-1-th*c)
  decide (1<ol ∧ 1<tl ∧ 0≤a ∧ a≤1 ∧ 0≤c ∧ c≤1 ∧
    ((ol-1)^2>th^2-1 ∨ 1≤(a-a^3/6)*tl) ∧
    ((oh-1)^2≤tl^2-1 ∨ 1≤d^2+tl^2*(1-c^2)))

theorem feeCut_sound {ol oh tl th a : ℚ} {o t : ℝ} (oo : o∈Set.Icc (ol:ℝ) (oh:ℝ))
    (tt : t∈Set.Icc (tl:ℝ) (th:ℝ)) (ok : feeCut ol oh tl th a=true) : endpointFee o t≤a := by
  let c:=cosBound a
  let d:=max 0 (ol-1-th*c)
  obtain ⟨ol1,tl1,a0,a1,c0,c1,sat,body⟩:=(of_decide_eq_true ok :
    1<ol ∧ 1<tl ∧ 0≤a ∧ a≤1 ∧ 0≤c ∧ c≤1 ∧
      ((ol-1)^2>th^2-1 ∨ 1≤(a-a^3/6)*tl) ∧ ((oh-1)^2≤tl^2-1 ∨ 1≤d^2+tl^2*(1-c^2)))
  have lpos : 1<(ol:ℝ):=by exact_mod_cast ol1
  have rpos : 1<(tl:ℝ):=by exact_mod_cast tl1
  have av0 : 0≤(a:ℝ):=by exact_mod_cast a0
  have av1 : (a:ℝ)≤1:=by exact_mod_cast a1
  have cv0 : 0≤(c:ℝ):=by exact_mod_cast c0
  have cv1 : (c:ℝ)≤1:=by exact_mod_cast c1
  have vpos : 0<o-1:=by linarith only [oo.1,lpos]
  have tpos : 0<t:=by linarith only [tt.1,rpos]
  have sqlo:=pow_le_pow_left₀ (show 0≤(ol:ℝ)-1 by linarith only [lpos])
    (sub_le_sub_right oo.1 1) 2
  have sqhi:=pow_le_pow_left₀ vpos.le (sub_le_sub_right oo.2 1) 2
  have tslo:=pow_le_pow_left₀ (show (0:ℝ)≤tl by linarith only [rpos]) tt.1 2
  have tshi:=pow_le_pow_left₀ tpos.le tt.2 2
  unfold endpointFee
  split_ifs with side
  · rcases sat with impossible | bound
    · have gap : ((th:ℝ)^2-1)<((ol:ℝ)-1)^2:=by exact_mod_cast impossible
      linarith only [gap,sqlo,tshi,side]
    · have check : (1:ℝ)≤((a:ℝ)-(a:ℝ)^3/6)*tl:=by exact_mod_cast bound
      have nn : 0≤(a:ℝ)-(a:ℝ)^3/6:=by
        have aa:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ av0 av1 2) av0
        nlinarith only [aa,av0]
      apply (Real.arcsin_le_iff_le_sin' (y:=(a:ℝ))
        (by constructor <;> linarith only [av0,av1,Real.pi_gt_three])).mpr
      exact (div_le_iff₀ tpos).mpr (check.trans
        ((mul_le_mul_of_nonneg_left tt.1 nn).trans
        (mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube av0) tpos.le)))
  · rcases body with impossible | bound
    · have gap : ((oh:ℝ)-1)^2≤(tl:ℝ)^2-1:=by exact_mod_cast impossible
      exact False.elim (side (by linarith only [gap,sqhi,tslo]))
    · have est : (1:ℝ)≤(d:ℝ)^2+(tl:ℝ)^2*(1-(c:ℝ)^2):=by exact_mod_cast bound
      have dc : (d:ℝ)≤|(o-1)-t*c| := by
        simp only [d,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_one,Rat.cast_mul]
        apply max_le (abs_nonneg _)
        exact (sub_le_sub (sub_le_sub_right oo.1 1) (mul_le_mul_of_nonneg_right tt.2 cv0)).trans (le_abs_self _)
      have d0 : 0≤d:=le_max_left _ _
      have ds:=pow_le_pow_left₀ (show (0:ℝ)≤d by exact_mod_cast d0) dc 2
      rw [sq_abs] at ds
      have complement : 0≤1-(c:ℝ)^2:=by nlinarith only [pow_le_pow_left₀ cv0 cv1 2]
      have cos : Real.cos (a:ℝ)≤(c:ℝ):=by simpa [c,cosBound] using cos_upper av0 av1
      have den : 0<2*t*(o-1):=by positivity
      have co : Real.cos (a:ℝ)≤cosine (o-1) t:=by
        unfold cosine
        apply (le_div_iff₀ den).mpr
        nlinarith only [est,ds,mul_le_mul_of_nonneg_right tslo complement,mul_le_mul_of_nonneg_right cos den.le]
      have h:=Real.arccos_le_arccos co
      rwa [Real.arccos_cos av0 (by linarith only [av1,Real.pi_gt_three])] at h

def feeBisect (ol oh tl th : ℚ) : ℕ→ℚ→ℚ→ℚ
  | 0,_,hi=>hi
  | n+1,lo,hi=>let m:=(lo+hi)/2
                 if feeCut ol oh tl th m then feeBisect ol oh tl th n lo m
                 else feeBisect ol oh tl th n m hi

def jointBudget (h ol oh tl th : ℚ) : Option ℚ := do
  let a:=feeBisect ol oh tl th 15 0 1
  if feeCut ol oh tl th a && decide (0<h) then
    let x←charges tl th rings
    let y←charges ol oh outerRings
    return a+x+y/h
  else none

theorem jointBudget_sound {h v ol oh tl th : ℚ} {o t : ℝ} (op : 0<o) (tp : 0<t)
    (oo : o∈Set.Icc (ol:ℝ) (oh:ℝ)) (tt : t∈Set.Icc (tl:ℝ) (th:ℝ))
    (ok : jointBudget h ol oh tl th=some v) :
    endpointFee o t+amount rings t+amount outerRings o/h≤(v:ℝ) := by
  let a:=feeBisect ol oh tl th 15 0 1
  by_cases valid : feeCut ol oh tl th a=true ∧ 0<h
  · cases xc : charges tl th rings with
    | none => simp [jointBudget,show feeCut ol oh tl th (feeBisect ol oh tl th 15 0 1)=true from valid.1,valid.2,xc] at ok
    | some x =>
      cases yc : charges ol oh outerRings with
      | none => simp [jointBudget,show feeCut ol oh tl th (feeBisect ol oh tl th 15 0 1)=true from valid.1,valid.2,xc,yc] at ok
      | some y =>
        have vv : a+x+y/h=v:=by
          simpa [jointBudget,a,show feeCut ol oh tl th (feeBisect ol oh tl th 15 0 1)=true from valid.1,valid.2,xc,yc] using ok
        rw [←vv,Rat.cast_add,Rat.cast_add,Rat.cast_div]
        exact add_le_add (add_le_add (feeCut_sound oo tt valid.1) (charges_sound tp tt rings xc))
          (div_le_div_of_nonneg_right (charges_sound op oo outerRings yc) (by exact_mod_cast valid.2.le))
  · have bad : (feeCut ol oh tl th (feeBisect ol oh tl th 15 0 1) && decide (0<h))=false:=by
      apply Bool.eq_false_iff.mpr
      dsimp only [a] at valid
      rw [ne_eq,Bool.and_eq_true,decide_eq_true_eq]
      exact valid
    simp [jointBudget,bad] at ok

def jointCheck (h cap : ℚ) : ℕ→ℚ→ℚ→ℚ→ℚ→Bool
  | fuel,ol,oh,tl,th=>
    if decide (th+2<ol) || (jointBudget h ol oh tl th).any (fun x=>decide (x≤cap)) then true
    else match fuel with
      | 0=>false
      | n+1=>
        if th-tl≤oh-ol then
          let m:=(ol+oh)/2
          jointCheck h cap n ol m tl th && jointCheck h cap n m oh tl th
        else
          let m:=(tl+th)/2
          jointCheck h cap n ol oh tl m && jointCheck h cap n ol oh m th

theorem jointCheck_sound {h cap ol oh tl th : ℚ} {o t : ℝ} (op : 0<o) (tp : 0<t)
    (rod : o≤t+2) (fuel : ℕ) (oo : o∈Set.Icc (ol:ℝ) (oh:ℝ))
    (tt : t∈Set.Icc (tl:ℝ) (th:ℝ)) (ok : jointCheck h cap fuel ol oh tl th=true) :
    endpointFee o t+amount rings t+amount outerRings o/h≤(cap:ℝ) := by
  have stop {a b c d : ℚ} (ob : o∈Set.Icc (a:ℝ) (b:ℝ)) (tb : t∈Set.Icc (c:ℝ) (d:ℝ))
      (good : (decide (d+2<a) || (jointBudget h a b c d).any (fun x=>decide (x≤cap)))=true) :
      endpointFee o t+amount rings t+amount outerRings o/h≤(cap:ℝ) := by
    rcases Bool.or_eq_true_iff.mp good with gap | paid
    · have ne : (d:ℝ)+2<a:=by exact_mod_cast (of_decide_eq_true gap : d+2<a)
      linarith only [rod,ob.1,tb.2,ne]
    · cases eq : jointBudget h a b c d with
      | none => simp [eq] at paid
      | some v =>
        have hd : v≤cap:=by simpa [eq] using paid
        exact (jointBudget_sound op tp ob tb eq).trans (by exact_mod_cast hd)
  induction fuel generalizing ol oh tl th with
  | zero => exact stop oo tt (by simpa [jointCheck] using ok)
  | succ n ih =>
    simp only [jointCheck] at ok
    split at ok
    next yes => exact stop oo tt yes
    next =>
      split at ok
      next =>
        rcases le_total o ((((ol+oh)/2:ℚ):ℝ)) with l|r
        · exact ih ⟨oo.1,l⟩ tt (Bool.and_eq_true_iff.mp ok).1
        · exact ih ⟨r,oo.2⟩ tt (Bool.and_eq_true_iff.mp ok).2
      next =>
        rcases le_total t ((((tl+th)/2:ℚ):ℝ)) with l|r
        · exact ih oo ⟨tt.1,l⟩ (Bool.and_eq_true_iff.mp ok).1
        · exact ih oo ⟨r,tt.2⟩ (Bool.and_eq_true_iff.mp ok).2

end DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar
