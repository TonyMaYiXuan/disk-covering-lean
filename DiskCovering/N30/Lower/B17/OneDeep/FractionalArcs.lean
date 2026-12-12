module

public import DiskCovering.Geometry.Circle.WeightedCircularCaps
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs
open MeasureTheory Set Geometry.FiniteComplex.FiniteIntervalCover
open scoped BigOperators Classical
noncomputable section

private theorem interval_budget {ι : Type*} [Fintype ι] (F : ℝ→ℝ) (mono : Monotone F)
    (cont : Continuous F) (lo hi w : ι→ℝ) {L H bill : ℝ} (ordered : L≤H)
    (order : ∀ i,lo i≤hi i) (nonneg : ∀i,0≤w i)
    (cover : ∀x∈Icc L H,bill≤∑ i,if x∈Icc (lo i) (hi i) then w i else 0) :
    bill*(F H-F L)≤∑ i,w i*(F (hi i)-F (lo i)):=by
  let T:StieltjesFunction ℝ:=⟨F,mono,fun _=>cont.continuousAt.continuousWithinAt⟩
  let charge (l h v : ℝ):ℝ→ℝ:=(Icc l h).indicator (fun _=>v)
  have int (l h v : ℝ) : Integrable (charge l h v) T.measure:=by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [T.measure_Icc];exact ENNReal.ofReal_ne_top)
  have value (l h v : ℝ) (ok : l≤h) : (∫ x,charge l h v x ∂T.measure)=v*(F h-F l):=by
    change (∫ x,(Icc l h).indicator (fun _ : ℝ=>v) x ∂T.measure)=_
    rw [integral_indicator_const _ measurableSet_Icc,measureReal_def,T.measure_Icc]
    have left : Function.leftLim T l=T l:=
      (show ContinuousWithinAt F (Iic l) l from cont.continuousAt.continuousWithinAt).leftLim_eq
    rw [left,ENNReal.toReal_ofReal (sub_nonneg.mpr (mono ok))]
    change (F h-F l)*v=v*(F h-F l)
    ring
  have pt (x : ℝ) : charge L H bill x≤∑ i,charge (lo i) (hi i) (w i) x:=by
    by_cases inside : x∈Icc L H
    · simpa only [charge,indicator_apply,ite_eq_left inside] using cover x inside
    · change (Icc L H).indicator (fun _ : ℝ => bill) x ≤ _
      rw [indicator_of_notMem inside]
      apply Finset.sum_nonneg
      intro i _
      change 0≤(Icc (lo i) (hi i)).indicator (fun _=>w i) x
      rw [indicator_apply]
      split <;> first | exact nonneg i | exact le_rfl
  have bound:=integral_mono (int L H bill)
    (integrable_finsetSum Finset.univ fun i _=>int (lo i) (hi i) (w i)) pt
  rw [value L H bill ordered,integral_finsetSum Finset.univ (fun i _=>int (lo i) (hi i) (w i))] at bound
  exact bound.trans_eq (Finset.sum_congr rfl fun i _=>value _ _ _ (order i))

def hit (period center radius x : ℝ) : Prop:=∃ k : ℤ,|x-(center+(k:ℝ)*period)|≤radius

private theorem clipped_hit {p c r x : ℝ} (hp : 0<p) (hc : c∈Icc 0 p)
    (hr : r∈Icc 0 (p/2)) (hx : x∈Icc 0 p) (a : hit p c r x) :
    ∃ j : Fin 3,x∈Icc (clip p (copyCenter p c j-r)) (clip p (copyCenter p c j+r)):=by
  obtain ⟨k,hk⟩:=a
  obtain ⟨hlo,hhi⟩:=abs_le.mp hk
  have lo : (-2:ℝ)<k:=by
    by_contra! bad
    have b:=mul_le_mul_of_nonneg_right bad hp.le
    linarith only [hc.2,hr.2,hx.1,hhi,b,hp]
  have hi : (k:ℝ)<2:=by
    by_contra! bad
    have b:=mul_le_mul_of_nonneg_right bad hp.le
    linarith only [hc.1,hr.2,hx.2,hlo,b,hp]
  have iz : -2<k:=by exact_mod_cast lo
  have jz : k<2:=by exact_mod_cast hi
  have ans (j : Fin 3) (eq : (k:ℝ)*p=((j.val:ℝ)-1)*p) :
      x∈Icc (clip p (copyCenter p c j-r)) (clip p (copyCenter p c j+r)):=by
    exact clipped_contains hx.1 hx.2 (by simpa only [copyCenter,←eq] using hk)
  rcases (show k= -1 ∨ k=0 ∨ k=1 by omega) with e|e|e
  · exact ⟨0,ans 0 (by simp [e])⟩
  · exact ⟨1,ans 1 (by simp [e])⟩
  · exact ⟨2,ans 2 (by norm_num [e])⟩

/-- A fractional cover by overlapping periodic caps for a common continuous
monotone primitive.  Each cap receives exactly its own primitive difference. -/
theorem budget {ι : Type*} [Fintype ι] (F : ℝ→ℝ) (mono : Monotone F) (cont : Continuous F)
    {p d bill : ℝ} (hp : 0<p) (period : ∀x,F (x+p)=F x+d) (c r w : ι→ℝ)
    (hc : ∀i,c i∈Icc 0 p) (hr : ∀i,r i∈Icc 0 (p/2)) (hw : ∀i,0≤w i)
    (cover : ∀x∈Icc 0 p,bill≤∑ i,if hit p (c i) (r i) x then w i else 0) :
    bill*d≤∑ i,w i*(F (c i+r i)-F (c i-r i)):=by
  let lo (i : ι×Fin 3):=clip p (copyCenter p (c i.1) i.2-r i.1)
  let hi (i : ι×Fin 3):=clip p (copyCenter p (c i.1) i.2+r i.1)
  have order (i : ι×Fin 3) : lo i≤hi i:=clip_mono p (by linarith [(hr i.1).1])
  have clipped (x : ℝ) (hx : x∈Icc 0 p) :
      bill≤∑ i : ι×Fin 3,if x∈Icc (lo i) (hi i) then w i.1 else 0:=by
    rw [Fintype.sum_prod_type]
    refine (cover x hx).trans (Finset.sum_le_sum fun i _=>?_)
    let pay (k : Fin 3):=if x∈Icc (lo (i,k)) (hi (i,k)) then w i else 0
    have nn (k) : 0≤pay k:=by dsimp [pay];split <;> first | exact hw i | exact le_rfl
    by_cases h : hit p (c i) (r i) x
    · obtain ⟨j,hj⟩:=clipped_hit hp (hc i) (hr i) hx h
      rw [ite_eq_left h]
      change w i≤∑ k,pay k
      calc w i=pay j:=by simp only [pay,ite_eq_left (show x∈Icc (lo (i,j)) (hi (i,j)) from hj)]
           _≤_:=Finset.single_le_sum (fun k _=>nn k) (Finset.mem_univ j)
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun k _=>nn k
  have all:=interval_budget F mono cont lo hi (fun i=>w i.1) hp.le order (fun i=>hw i.1) clipped
  rw [Fintype.sum_prod_type] at all
  have total : F p - F 0 = d := by
    simpa only [zero_add, add_sub_cancel_left] using
      (congrArg (fun y => y - F 0) (period 0))
  rw [total] at all
  apply all.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  change (∑ y, w i * (F (hi (i, y)) - F (lo (i, y)))) = _
  rw [←Finset.mul_sum]
  exact congrArg (fun y=>w i*y) (Geometry.Circle.WeightedCircularCaps.clipped_three_mass F period hp (hc i).1 (hc i).2
    (hr i).1 (hr i).2)

end
end DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs
