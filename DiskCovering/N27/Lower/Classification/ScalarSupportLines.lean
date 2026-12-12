module

public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

/-! Arbitrary nonnegative outer prices on the already certified 512
physical radial cells.  A scalar line is a pure rational certificate. -/
namespace DiskCovering.N27.Lower.Classification.ScalarSupportLines
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.N27.Lower.Classification.SupportPriceData

structure Line where
  outer : ℚ
  single : ℚ
  multiple : ℚ
  cap : ℚ
  deriving Repr, DecidableEq

def Line.check (l : Line) : Bool := decide (0 ≤ l.outer ∧
  0 < l.single - l.outer * l.cap ∧
  ∀ i : Fin 512, (angles i).beta ≤ l.cap ∧
    (angles i).single + l.outer * (angles i).beta < l.single ∧
    (angles i).multiple + l.outer * (angles i).beta < l.multiple)

theorem Line.sound {l : Line} (h : l.check = true)
    {d : ℝ} (hd : d ∈ Set.Icc (1 - upperRadius) 1) :
    (0 : ℝ) ≤ l.outer ∧ 0 < (l.single : ℝ) - l.outer * l.cap ∧
      DiskCovering.N27.Lower.Classification.SupportPrices.footprint d ≤ l.cap ∧
      DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity d + (l.outer : ℝ) * DiskCovering.N27.Lower.Classification.SupportPrices.footprint d < l.single ∧
      DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity d + (l.outer : ℝ) * DiskCovering.N27.Lower.Classification.SupportPrices.footprint d < l.multiple := by
  obtain ⟨hp, hsave, hcells⟩ := of_decide_eq_true h
  have hpR : (0 : ℝ) ≤ l.outer := by exact_mod_cast hp
  obtain ⟨i, hi⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.exists_cell hd
  obtain ⟨hs, hm, hb⟩ := DiskCovering.N27.Lower.Classification.SupportPrices.cell_enclosures hi
  have hc := hcells i
  have hcap : DiskCovering.N27.Lower.Classification.SupportPrices.footprint d ≤ (l.cap : ℝ) :=
    hb.trans (by exact_mod_cast hc.1)
  have hscaled := mul_le_mul_of_nonneg_left hb hpR
  refine ⟨hpR, by exact_mod_cast hsave, hcap, ?_, ?_⟩
  · have hh : ((angles i).single : ℝ) + l.outer * (angles i).beta < l.single := by
      exact_mod_cast hc.2.1
    linarith
  · have hh : ((angles i).multiple : ℝ) + l.outer * (angles i).beta < l.multiple := by
      exact_mod_cast hc.2.2
    linarith

end DiskCovering.N27.Lower.Classification.ScalarSupportLines

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ScalarSupportLines
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem physical_support_line (l : Line) (hl : l.check = true) :
    (1 + (l.outer : ℝ)) * Real.pi <
      (((used C.cycleSupportOwner).card : ℝ) - (repeated C.cycleSupportOwner).card) * l.single +
      (repeated C.cycleSupportOwner).card * l.multiple +
      (l.outer : ℝ) * ((C.owners.card : ℝ) - (used C.cycleSupportOwner).card) * l.cap := by
  have hp : (0 : ℝ) ≤ l.outer := by
    exact_mod_cast (of_decide_eq_true hl :
      0 ≤ l.outer ∧ 0 < l.single - l.outer * l.cap ∧
      ∀ i : Fin 512, (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta ≤ l.cap ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).single + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta < l.single ∧
        (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).multiple + l.outer * (DiskCovering.N27.Lower.Classification.SupportPriceData.angles i).beta < l.multiple).1
  apply paid_bound_general C.cycleSupportOwner C.physicalSupportCharge C.ownerHalfAngle
    l.outer l.single l.multiple l.cap hp C.physical_direction_budget C.ownerHalfAngle_sum.ge
  · intro o
    exact (C.ownerHalfAngle_le_footprint o).trans (l.sound hl (C.ownerRadial_mem o)).2.2.1
  · intro o ho hm
    have hs := (l.sound hl (C.ownerRadial_mem o)).2.2.2.1
    have hb := mul_le_mul_of_nonneg_left (C.ownerHalfAngle_le_footprint o) hp
    simp only [physicalSupportCharge, hm, ite_true]
    unfold singleSupportCapacity
    linarith
  · intro o ho hm
    have hs := (l.sound hl (C.ownerRadial_mem o)).2.2.2.2
    have hb := mul_le_mul_of_nonneg_left (C.ownerHalfAngle_le_footprint o) hp
    have hn : multiplicity C.cycleSupportOwner o ≠ 1 := by omega
    simp only [physicalSupportCharge, hn, ite_false]
    unfold multipleSupportCapacity
    linarith

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
