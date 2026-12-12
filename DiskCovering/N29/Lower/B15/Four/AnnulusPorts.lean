module

public import DiskCovering.N29.Lower.B15.Four.Chains

public import DiskCovering.N29.Lower.B15.HermitianForms

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt)
open Geometry.Basic (dot vsub)
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical
noncomputable section
abbrev Key:=Fin 19
abbrev Tag:=Fin 143
def coin (k : Key) (e : Tag) : ℚ:=((weights.get k).get e:ℕ)
def portCoin (k : Key) (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) :=coin k ⟨139+i.val,by omega⟩
def portForm (k : Key) : Terms 30 := (all fun i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex=>
    weight (portCoin k i/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℚ)) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.bonds i)++
    weight (-(portCoin k i/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℚ))) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellTerms i))++atom (.scalar (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0))
def portCheck (k : Key) := DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.check (portForm k)

theorem liftedBudget {r : ℝ} (k : Key) (ok : portCheck k=true) (z : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.V→Point) (u : S→Point)
    (shell : ∀ i,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (fun j=>z (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite j))=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i u)
    (legs : ∀ e : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Rod,sqDist (z (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.co (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.labelAt e))) (z (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.witnessId ⟨e.val/3,by omega⟩))≤r^2) :
    (∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i u)≤(∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ))*r^2 := by
  let w:=fun j=>vsub (z j) (z (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0))
  have pin : w (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0)=(0,0):=(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.grounded 0 z legs).1
  have non:=DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.nonnegative (L:=portForm k) ok w
  have pos (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : 0<(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℝ) := by exact_mod_cast (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.sums i).1
  have value' (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : value w (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellTerms i)=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i u :=
    (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.grounded i z legs).2.2.trans (shell i)
  have pay (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex) : (portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℝ)*value w (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.bonds i)≤(portCoin k i:ℝ)*r^2 := by
    have nn : 0≤(portCoin k i:ℝ) := by unfold portCoin coin;positivity
    have bound : value w (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.bonds i)≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℝ)*r^2 :=
      (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.grounded i z legs).2.1
    calc
      _ ≤ (portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℝ)*((DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.mass i:ℝ)*r^2) :=
        mul_le_mul_of_nonneg_left bound (div_nonneg nn (pos i).le)
      _ = _ := by
        rw [←mul_assoc,div_mul_cancel₀ _ (pos i).ne']
  unfold portForm at non
  rw [value_append,value_all,value_one] at non
  have pin_zero : (Atom.scalar (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.shellSite 0)).value w=0 := by
    simp only [Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,pin]
    norm_num [dot]
  rw [pin_zero,add_zero] at non
  simp only [value_append,value_weight,value',Rat.cast_neg,Rat.cast_div,Rat.cast_natCast,
    neg_mul,←sub_eq_add_neg,Finset.sum_sub_distrib] at non
  have budget:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>pay i)
  rw [←Finset.sum_mul] at budget
  linarith only [non,budget]

theorem portBudget {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {idx : Id} {U : Placement (gAt idx) r}
    (C : Drawing D Q U) (M : CappedMinimum 29 n r d) (src : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Fits C) (k : Key) (ok : portCheck k=true) :
    (∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ)/(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get i:ℝ)*DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw i (U.center∘inside))≤(∑ i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.PortIndex,(portCoin k i:ℝ))*r^2 := by
  obtain ⟨z,shell,legs⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.placed C M src
  exact liftedBudget k ok z _ (fun i=>by simp only [Function.comp_def,shell]) legs

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus
