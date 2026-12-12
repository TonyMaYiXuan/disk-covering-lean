module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Shape
meta import DiskCovering.N29.Lower.B16.Ear.Ten334Shape

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore (coreRow coreSet dd lift rimRowId supp)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (side)
open scoped BigOperators

def edgeId (i j : V) : V×V:=if i≤j then (i,j) else (j,i)
def priceOn (f : Face) (e : V×V) :=
  let t:=cards.get f;let h:=coupons.get f
  (if e=edgeId t.2.1 t.2.2 then h.a.side else 0)+(if e=edgeId t.2.2 t.1 then h.b.side else 0)+
    (if e=edgeId t.1 t.2.1 then h.c.side else 0)
def sideCost (f : Face) (g : V×V→ℝ) :=
  let t:=cards.get f;let h:=coupons.get f
  (h.a.side:ℝ)*g (edgeId t.2.1 t.2.2)+(h.b.side:ℝ)*g (edgeId t.2.2 t.1)+(h.c.side:ℝ)*g (edgeId t.1 t.2.1)
def angular (f : Face) (u : V→ℝ) :=
  let t:=cards.get f;let h:=coupons.get f
  (h.a.angle:ℝ)*u t.1+(h.b.angle:ℝ)*u t.2.1+(h.c.angle:ℝ)*u t.2.2

theorem net_zero : ∀ e : V×V,(∑ f:Face,priceOn f e)=0 := by native_decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem face_checks : ∀ f : Face,DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.checks (coupons.get f)=true:=by native_decide

theorem cancellation (g : V×V→ℝ) : (∑ f : Face,sideCost f g)=0:=by
  have each (f) : sideCost f g=∑ e : V×V,(priceOn f e:ℝ)*g e:=by
    unfold priceOn sideCost
    simp [apply_ite (fun x : ℚ=>(x:ℝ)),Rat.cast_add,ite_mul,add_mul,Finset.sum_add_distrib,Finset.sum_ite_eq']
  simp_rw [each];rw [Finset.sum_comm]
  apply Finset.sum_eq_zero;intro e _
  rw [←Finset.sum_mul,←Rat.cast_sum,net_zero,Rat.cast_zero,zero_mul]

private def angleCoeff (f : Face) (v : V) : ℚ :=
  let t:=cards.get f
  let h:=coupons.get f
  (if t.1=v then h.a.angle else 0)+(if t.2.1=v then h.b.angle else 0)+
    (if t.2.2=v then h.c.angle else 0)

private theorem angular_sum (f : Face) (u : V→ℝ) :
    angular f u=∑ v : V,(angleCoeff f v:ℝ)*u v := by
  unfold angular angleCoeff
  simp [apply_ite (fun x : ℚ=>(x:ℝ)),Rat.cast_add,ite_mul,add_mul,Finset.sum_add_distrib]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem inner_coefficients : ∀ (f : Fin 14) (v : V),
    angleCoeff (coreRow f) v =
      -∑ k : Fin 3, if dd k∈coreSet f ∧ lift (dd k)=v then deepCoins.get k else 0 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1200000 in
private theorem outer_coefficients : ∀ (j : Fin 10) (v : V),
    angleCoeff (rimRowId j) v = if supp j=v then -(16/25) else 0 := by
  decide +kernel

theorem inner_angles (f : Fin 14) (u : V→ℝ) : angular (coreRow f) u=
    -∑ j : Fin 3,(deepCoins.get j:ℝ)*(if dd j∈coreSet f then u (lift (dd j)) else 0) := by
  rw [angular_sum]
  simp only [inner_coefficients,Rat.cast_neg,Rat.cast_sum,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : dd k∈coreSet f
  · simp [h,apply_ite (fun x : ℚ=>(x:ℝ)),ite_mul]
  · simp [h]

theorem outer_angles (j : Fin 10) (u : V→ℝ) : angular (rimRowId j) u= -(16/25)*u (supp j) := by
  simp only [angular_sum,outer_coefficients,apply_ite (fun x : ℚ=>(x:ℝ)),Rat.cast_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ _),Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]

theorem split_faces (u : Face→ℝ) : (∑ f,u f)=(∑ f : Fin 14,u (coreRow f))+(∑ j : Fin 10,u (rimRowId j)) := by
  let e : Fin 14 ⊕ Fin 10 ≃ Face:=finSumFinEquiv
  have l (f : Fin 14) : e (Sum.inl f)=coreRow f:=rfl
  have r (j : Fin 10) : e (Sum.inr j)=rimRowId j:=by apply Fin.ext;dsimp [e,rimRowId,finSumFinEquiv]
  rw [←e.sum_comp u,Fintype.sum_sum_type]
  simp only [l,r]

theorem roof_sum : (∑ f : Face,(coupons.get f).roof)=23667501/1000000:=by native_decide
theorem budget : ((∑ f : Face,((coupons.get f).roof:ℝ))+
    ∑ j : Fin 3,(deepCoins.get j:ℝ)*(2*Real.pi))<2465999357/100000000:=by
  rw [←Rat.cast_sum,roof_sum]
  have coins : (∑ j : Fin 3,deepCoins.get j)=7649/50000 := by decide +kernel
  rw [←Finset.sum_mul,←Rat.cast_sum,coins]
  norm_num only [Rat.cast_div,Rat.cast_ofNat]
  linarith only [Real.pi_lt_d6]
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
