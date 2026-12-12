module

public import DiskCovering.N28.Lower.B18.OwnerCaps.Ledger

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.OwnerEdgeTax Classification.ActualCentral B16.Classification.ActualCentral
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28→Point} {C : BoundaryCycle d}
variable (h : C.count=18) (a : Fin C.count) (hn : NormalizedCover d upperRadius)
def revenue (p : ℚ) (i : I):=cost h a hn i-(p:ℝ)*angle h a i
def payment (p : ℚ) (i : I):=cutCost h a hn i-(p:ℝ)*double h a i
def refund (i : I):=(Price.gift (cell h a hn i):ℝ)
theorem ordinary_pay (i : I) :
    refund h a hn i+refund h a hn (i+1)-201/1000≤revenue h a hn Price.slope i :=by
  have g:=(Price.lookup (cell h a hn i) (cell h a hn (i+1))).2.2.2.2.2.2.2.2.2
  apply le_trans _ (regular h a hn Price.slope i)
  simpa only [refund, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).2 g

private theorem refund_nonneg (i : I) : 0 ≤ refund h a hn i := by
  change (0 : ℝ) ≤ (Price.gift (cell h a hn i) : ℝ)
  exact_mod_cast (Price.base (cell h a hn i)).2

theorem budget (p : ℚ) :
    (∑ i∈ordinary (marks h a),revenue h a hn p i)+(∑ i∈marks h a,payment h a hn p i)+
      2*Real.pi*(p:ℝ)≤(36-((marks h a).card:ℝ))*(B16.OwnerCaps.Radial.Grid.upperA:ℝ) :=by
  have cap:=capacity h a hn
  have turns:=angles h a hn
  have size:(marks h a).card≤18:=(Finset.card_le_univ _).trans_eq (Fintype.card_fin 18)
  have pos : 0 ≤ 36 - ((marks h a).card : ℝ) := by
    have e : ((marks h a).card : ℝ) ≤ 18 := by exact_mod_cast size
    linarith only [e]
  have pay:=mul_le_mul_of_nonneg_left B16.OwnerCaps.Radial.A_hi pos
  simp only [revenue,payment,Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [pay,cap,congrArg (fun x:ℝ=>(p:ℝ)*x) turns]

include hn in
theorem at_most_two : (marks h a).card≤2 :=by
  let M:=marks h a
  let O:=ordinary M
  have lo (i : I): -(201/1000:ℝ)≤revenue h a hn Price.slope i:=by
    have p:=ordinary_pay h a hn i
    have q := refund_nonneg h a hn i
    have r := refund_nonneg h a hn (i+1)
    linarith only [p,q,r]
  have first:=Finset.sum_le_sum (s:=O) (fun i _=>lo i)
  have second:=Finset.sum_le_sum (s:=M) (fun i hi=>(priced_cut h a hn i hi).1)
  have N:=ordinary_card h a hn
  have cap:=budget h a hn Price.slope
  change ((O.card:ℝ)+2*(M.card:ℝ))=18 at N
  change _≤(36-(M.card:ℝ))*_ at cap
  simp only [Finset.sum_const,nsmul_eq_mul] at first second
  by_contra! many
  have three:(3:ℝ)≤M.card:=by exact_mod_cast (show 3≤M.card from many)
  change _≤∑ i∈M,payment h a hn Price.slope i at second
  have slopeEq : (Price.slope : ℝ) = 389/50 := by norm_num [Price.slope]
  have areaEq : (B16.OwnerCaps.Radial.Grid.upperA : ℝ) = 8119/6250 := by
    norm_num [B16.OwnerCaps.Radial.Grid.upperA]
  rw [slopeEq, areaEq] at cap
  dsimp only [M,O] at *
  linarith only [first,second,N,cap,three,Real.pi_gt_d6]

theorem isolated {M : Finset I} (space : ∀ i∈M,i+1∉M) (away : ∀ i∈M,i+2∉M)
    (v : I→ℝ) (positive : ∀ i,0≤v i):
    (∑ i∈M,(v i+v (i+2)))≤∑ i∈ordinary M,(v i+v (i+1)) :=by
  have before : M.image (·-1)⊆ordinary M:=by
    intro x mem
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    refine is_ordinary.mpr ⟨fun hm=>space _ hm (by simpa using hi),fun hm=>away _ hm ?_⟩
    simpa only [show i-1-1+2=i by rw [show (2:I)=1+1 from rfl, ← add_assoc, sub_add_cancel, sub_add_cancel]] using hi
  have after : M.image (·+2)⊆ordinary M:=by
    intro x mem
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp mem
    exact is_ordinary.mpr ⟨away i hi,by simpa [show i+2-1=i+1 by rw [show (2:I)=1+1 from rfl, ← add_assoc, add_sub_cancel_right]] using space i hi⟩
  have l:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>v (i+1)) before (fun i _ _=>positive _)
  have r:=Finset.sum_le_sum_of_subset_of_nonneg (f:=v) after (fun i _ _=>positive _)
  rw [Finset.sum_image (fun _ _ _ _ e=>sub_left_inj.mp e)] at l
  rw [Finset.sum_image (fun _ _ _ _ e=>add_right_cancel e)] at r
  simp only [sub_add_cancel] at l
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith only [l,r]

include hn in
theorem neighboring (two : (marks h a).card=2) :
    ∃ i∈marks h a,i+2∈marks h a :=by
  by_contra! no
  let M:=marks h a;let O:=ordinary M;let v:=refund h a hn
  let q:=Price.slope
  have resources:=isolated (M:=M) (fun _ m=>space h a hn m) no v (refund_nonneg h a hn)
  have reg:=Finset.sum_le_sum (s:=O) (fun i _=>ordinary_pay h a hn i)
  have cut (i : I) (m:i∈M): -(93/100:ℝ)≤payment h a hn q i+(v i+v (i+2)):=by
    have t:=(priced_cut h a hn i m).2.1
    dsimp only [payment,q,v,refund]
    linarith only [t]
  have seam:=Finset.sum_le_sum (s:=M) cut
  have count:=ordinary_card h a hn
  have c : (O.card:ℝ)=14:=by rw [two] at count;change (_+_ : ℝ)=18 at count;dsimp only [O,M];norm_num at count;linarith only [count]
  have bound:=budget h a hn q
  rw [two] at bound
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,c] at reg
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,show M.card=2 from two] at seam
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at resources
  rw [Finset.sum_add_distrib] at reg
  dsimp only [M,O,v] at *
  have slopeEq : (q : ℝ) = 389/50 := by norm_num [q, Price.slope]
  have areaEq : (B16.OwnerCaps.Radial.Grid.upperA : ℝ) = 8119/6250 := by
    norm_num [B16.OwnerCaps.Radial.Grid.upperA]
  rw [slopeEq, areaEq] at bound
  norm_num only [Nat.cast_ofNat] at bound seam
  dsimp only [q] at seam bound
  linarith only [seam,reg,resources,bound,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B18.OwnerCaps
