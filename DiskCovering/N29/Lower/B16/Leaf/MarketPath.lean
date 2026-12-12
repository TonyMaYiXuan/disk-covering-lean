module

public import DiskCovering.N29.Lower.B16.Leaf.MarketGrid
public import DiskCovering.N29.Lower.B16.Leaf.Run
meta import DiskCovering.N29.Lower.B16.Leaf.MarketGrid
meta import DiskCovering.N29.Lower.B16.Leaf.Run

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open scoped BigOperators Fin.NatCast
def width (g : Bool) : ℕ := if g then 3 else 2
def stopAt (g : Bool) (a:Slot) : Slot := a+(width g:Slot)
def shift (a j:Slot) : ℕ := (j-a).val
def depthAt (a j:Slot) := if j=a then 7 else if 9≤shift a j then shift a j-9 else 9-shift a j
def down (a j:Slot) := decide (shift a j<9)
def walk (g:Bool) (a:Slot) := Finset.univ\innerPairs (window a (width g))
def mark (i j:Slot) : ℤ := if j=i then 1 else 0
def stepCoeff (a j s:Slot) : ℤ := if down a j then mark j s-mark (j+1) s else mark (j+1) s-mark j s

private theorem counts : ∀ (g:Bool) (a s:Slot),(∑ j∈walk g a,stepCoeff a j s)=mark a s+mark (stopAt g a) s-2*mark (a+9) s := by native_decide
theorem levels : ∀ (g:Bool) (a:Slot),depthAt a a=7 ∧ depthAt a (stopAt g a)=last g ∧ depthAt a (a+9)=0 ∧
    ∀ j∈walk g a,∃ k:Fin 7,if down a j then depthAt a j=k.val+1 ∧ depthAt a (j+1)=k.val
    else depthAt a (j+1)=k.val+1 ∧ depthAt a j=k.val := by native_decide

noncomputable section
def charge (a j:Slot) (v:Slot→ℝ) := if down a j then v j-v (j+1) else v (j+1)-v j

theorem cancellation (g:Bool) (a:Slot) (v:Slot→ℝ) :
    (∑ j∈walk g a,charge a j v)=v a+v (stopAt g a)-2*v (a+9) := by
  have point (j:Slot) : (∑ s:Slot,(stepCoeff a j s:ℝ)*v s)=charge a j v := by
    cases h:down a j <;> simp [stepCoeff,charge,h,mark,sub_mul,Finset.sum_sub_distrib,ite_mul]
  calc
    _ = ∑ j∈walk g a,∑ s:Slot,(stepCoeff a j s:ℝ)*v s := by simp only [point]
    _ = ∑ s:Slot,(∑ j∈walk g a,(stepCoeff a j s:ℝ))*v s := by rw [Finset.sum_comm];simp only [Finset.sum_mul]
    _ = ∑ s:Slot,((mark a s:ℝ)+(mark (stopAt g a) s:ℝ)-2*(mark (a+9) s:ℝ))*v s := by
      apply Finset.sum_congr rfl;intro s _
      rw [show (∑ j∈walk g a,(stepCoeff a j s:ℝ))=(mark a s:ℝ)+(mark (stopAt g a) s:ℝ)-2*(mark (a+9) s:ℝ) by exact_mod_cast counts g a s]
    _ = _ := by simp [mark,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,ite_mul]

theorem path (g:Bool) (a:Slot) (b:Slot→Bin) :
    (minimum g:ℝ)≤(∑ j∈walk g a,(threshold g false (b j) (b (j+1)):ℝ))+(threshold g true (b a) (b (stopAt g a)):ℝ) := by
  let v:=fun j:Slot=>(stage g (depthAt a j) (b j):ℝ)
  have h:=levels g a
  have one (j:Slot) (m:j∈walk g a) : charge a j v≤(threshold g false (b j) (b (j+1)):ℝ) := by
    obtain ⟨k,hit⟩:=h.2.2.2 j m
    have pay:=delta g k (b j) (b (j+1))
    cases z:down a j
    · simp only [z,Bool.false_eq_true,ite_false] at hit
      simp only [charge,z,Bool.false_eq_true,ite_false,v,hit.1,hit.2];exact_mod_cast pay.2
    · simp only [z,ite_true] at hit
      simp only [charge,z,ite_true,v,hit.1,hit.2];exact_mod_cast pay.1
  have all:=Finset.sum_le_sum one
  rw [cancellation] at all;simp only [v,h.1,h.2.1,h.2.2.1,bottom,Rat.cast_zero,mul_zero,sub_zero] at all
  have endPrice : (threshold g true (b a) (b (stopAt g a)):ℝ)=
    (minimum g:ℝ)-stage g 7 (b a)-stage g (last g) (b (stopAt g a)) := by
    simp [threshold]
  rw [endPrice]
  linarith only [all]
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Market
