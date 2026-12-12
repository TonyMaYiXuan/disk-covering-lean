module

public import DiskCovering.N30.Lower.B18.K10.Bare.Circles
public import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Data
meta import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Data

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Circles.B18Actual.TenBareCircleBounds
open scoped BigOperators Classical
open DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles

abbrev Radians:=Fin 12868
def unit (n : Nat):ℚ:=n/1000
def angle (k : Radians):ℚ:=k.val/4096
def trig:=Vector.ofFn (fun k : Radians=>⌈((Exact.Interval.RationalTrig.cosRadianBounds (angle k)).2)*10000000000⌉)
def cosine (k : Radians):ℚ:=(trig.get k:ℚ)/10000000000
def paid (q l h : Nat) (k : Radians):Bool:=
  let c:=cosine k
  let u:=max (unit l) (min (unit h) (unit q*c))
  decide (q>0 ∧ l≤h ∧ (0<l ∨ 1000<q) ∧ 2*u*unit q*c≤u^2+(unit q)^2-1)

def locate (q l h : Nat) : Nat→Nat→Nat→Nat
  | 0,_,b=>b
  | n+1,a,b=>
    let m:=(a+b)/2
    if b≤a+1 then b else
    if z:m<12868 then
      if paid q l h ⟨m,z⟩ then locate q l h n a m else locate q l h n m b
    else locate q l h n a m

def quote (q l h : Nat):ℚ:=
  let i:=if paid q l h 0 then 0 else locate q l h 15 0 12868
  if z:i<12868 then
    if paid q l h ⟨i,z⟩ then ((⌈1000000*angle ⟨i,z⟩⌉:ℤ):ℚ)/1000000 else 3.141593
  else 3.141593

noncomputable section
private theorem quadratic (a b x v : ℝ) (lo:a≤x) (hi:x≤b) :
    (max a (min b v)-v)^2≤(x-v)^2:=by
  rcases le_total v a with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_right lo _) 2
  · rcases le_total b v with t|t
    · rw [min_eq_left t,max_eq_right (lo.trans hi)]
      nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr t) (sub_le_sub_left hi v) 2]
    · rw [min_eq_right t,max_eq_right h,sub_self,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _

private theorem test_sound {q l h : Nat} {k : Radians} (ok : paid q l h k=true)
    {d : ℝ} (nonneg : 0≤d) (lo:(unit l:ℝ)≤d) (hi:d≤(unit h:ℝ)) :
    arc (unit q) d≤(angle k:ℝ):=by
  obtain ⟨qp,_,originGuard,num⟩:=of_decide_eq_true ok
  have qpos:0<(unit q:ℝ):=by unfold unit;push_cast;positivity
  have pos:(0:ℝ)≤angle k:=by unfold angle;push_cast;positivity
  have cap:(angle k:ℝ)≤Real.pi:=by
    have bound:k.val≤12867:=by omega
    dsimp [angle];push_cast;have v:(k.val:ℝ)≤12867:=by exact_mod_cast bound
    linarith only [v,Real.pi_gt_d6]
  by_cases origin:d=0
  · have u:(1:ℝ)<unit q:=by
      rcases originGuard with v|v
      · have nz:0<(unit l:ℝ):=by unfold unit;push_cast;positivity
        linarith only [nz,lo,origin]
      · unfold unit;push_cast;exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast v)
    simpa only [arc,ite_eq_left origin,ite_eq_right (not_le.mpr u)] using pos
  have dp:0<d:=lt_of_le_of_ne nonneg (Ne.symm origin)
  have phase:Real.cos (angle k:ℝ)≤(cosine k:ℝ):=by
    have dom:|angle k|≤7:=by
      have hR : |(angle k : ℝ)| ≤ 7 := abs_le.mpr ⟨by linarith only [pos],by linarith only [cap,Real.pi_lt_d6]⟩
      exact_mod_cast hR
    have trigUp:=(Exact.Interval.RationalTrig.cosRadian_enclosed (angle k) dom).2
    have round:=Int.le_ceil ((Exact.Interval.RationalTrig.cosRadianBounds (angle k)).2*10000000000)
    have htrig : trig.get k = ⌈(Exact.Interval.RationalTrig.cosRadianBounds (angle k)).2 * 10000000000⌉ := by
      change (Vector.ofFn (fun k : Radians => ⌈((Exact.Interval.RationalTrig.cosRadianBounds (angle k)).2)*10000000000⌉))[k.val] = _
      rw [Vector.getElem_ofFn]
    apply trigUp.trans
    exact_mod_cast (show (Exact.Interval.RationalTrig.cosRadianBounds (angle k)).2≤cosine k by
      rw [cosine, htrig, le_div_iff₀ (by norm_num)]; exact round)
  set c:ℝ:=(cosine k:ℝ)
  set q':ℝ:=(unit q:ℝ)
  have cond:2*max (unit l:ℝ) (min (unit h:ℝ) (q'*c))*q'*c≤
      (max (unit l:ℝ) (min (unit h:ℝ) (q'*c)))^2+q'^2-1:=by
    have h := Rat.cast_le (K := ℝ).mpr num
    push_cast at h
    exact h
  have proj:=quadratic (unit l) (unit h) d (q'*c) lo hi
  have atAngle:2*d*q'*Real.cos (angle k:ℝ)≤d^2+q'^2-1:=by
    nlinarith only [proj,cond,mul_le_mul_of_nonneg_left phase (by positivity : 0≤2*d*q')]
  rw [arc,ite_eq_right origin,Proof.Obstruction.TwoCircleObstruction.halfAngle,Proof.Obstruction.TwoCircleObstruction.cosine,←Real.arccos_cos pos cap]
  apply Real.arccos_le_arccos
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [atAngle]

theorem quoted (q l h : Nat) {d : ℝ} (nonneg : 0≤d) (lo:(unit l:ℝ)≤d) (hi:d≤(unit h:ℝ)) :
    arc (unit q) d≤(quote q l h:ℝ):=by
  have full:arc (unit q) d≤(3.141593:ℝ):=by
    have pi:=Real.pi_lt_d6
    unfold arc;split
    · split <;> linarith only [pi]
    · exact (Real.arccos_le_pi _).trans (by linarith only [pi])
  unfold quote
  set i := if paid q l h 0 = true then 0 else locate q l h 15 0 12868
  by_cases tag : i < 12868
  · rw [dite_eq_left tag]
    by_cases p : paid q l h ⟨i, tag⟩ = true
    · rw [ite_eq_left p]
      have actual:=test_sound p nonneg lo hi
      apply actual.trans
      exact_mod_cast (show angle ⟨i,tag⟩≤((⌈1000000*angle ⟨i,tag⟩⌉:ℤ):ℚ)/1000000 by
        rw [le_div_iff₀ (by norm_num),mul_comm];exact Int.le_ceil _)
    · rw [ite_eq_right p]
      norm_num at full ⊢
      exact full
  · rw [dite_eq_right tag]
    norm_num at full ⊢
    exact full

end
end DiskCovering.N30.Lower.B18.K10.Bare.Circles.B18Actual.TenBareCircleBounds
