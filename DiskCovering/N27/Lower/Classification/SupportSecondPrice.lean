module

public import DiskCovering.N27.Lower.Classification.FifteenSupportPrice
meta import DiskCovering.N27.Lower.Classification.FifteenSupportPrice
public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00

@[expose] public section

open DiskCovering.N27.Root (upperRadius)


/-! The second support line uses the same 512 certified angle cells as
the first line. Its smaller outer coefficient is needed at eighteen
owners to eliminate multiple-repeat patterns before the one-deep prices. -/
namespace DiskCovering.N27.Lower.Classification.SupportPriceData

def SecondLineBounds : Prop := ∀ i : Fin 512,
  (angles i).single + (1 / 2) * (angles i).beta < 121 / 250 ∧
  (angles i).multiple + (1 / 2) * (angles i).beta < 17 / 25

opaque SecondLineBounds.decision : Decidable SecondLineBounds := by
  unfold SecondLineBounds
  infer_instance

def secondLine : Bool := @decide SecondLineBounds SecondLineBounds.decision

theorem secondLine_check : secondLine = true := by native_decide

private theorem secondLine_decided : SecondLineBounds :=
  @of_decide_eq_true SecondLineBounds SecondLineBounds.decision secondLine_check

theorem secondLine_valid (i : Fin 512) :
    (angles i).single + (1 / 2) * (angles i).beta < 121 / 250 ∧
    (angles i).multiple + (1 / 2) * (angles i).beta < 17 / 25 :=
  secondLine_decided i

end DiskCovering.N27.Lower.Classification.SupportPriceData

namespace DiskCovering.N27.Lower.Classification.SupportPrices
open DiskCovering.N27.Lower.Classification.SupportPriceData
noncomputable section

theorem single_second_price {d : ℝ} (hd : d ∈ Set.Icc (1 - upperRadius) 1) :
    singleCapacity d + (1 / 2) * footprint d < 121 / 250 := by
  obtain ⟨i, hi⟩ := exists_cell hd
  obtain ⟨hq, _, hb⟩ := cell_enclosures hi
  have hpR : (((angles i).single + (1 / 2 : ℚ) * (angles i).beta : ℚ) : ℝ) < (121 / 250 : ℚ) :=
    Rat.cast_lt.mpr (secondLine_valid i).1
  push_cast at hpR
  linarith

theorem multiple_second_price {d : ℝ} (hd : d ∈ Set.Icc (1 - upperRadius) 1) :
    multipleCapacity d + (1 / 2) * footprint d < 17 / 25 := by
  obtain ⟨i, hi⟩ := exists_cell hd
  obtain ⟨_, hg, hb⟩ := cell_enclosures hi
  have hpR : (((angles i).multiple + (1 / 2 : ℚ) * (angles i).beta : ℚ) : ℝ) < (17 / 25 : ℚ) :=
    Rat.cast_lt.mpr (secondLine_valid i).2
  push_cast at hpR
  linarith

end
end DiskCovering.N27.Lower.Classification.SupportPrices

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open DiskCovering.N27.Lower.Classification.SupportAccounting
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

theorem actual_second_paid_bound (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) :
    (3 / 2) * Real.pi <
      (((used (C.edgeOwner D)).card : ℝ) - (repeated (C.edgeOwner D)).card) * (121 / 250) +
        (repeated (C.edgeOwner D)).card * (17 / 25) +
        (1 / 2) * ((C.owners.card : ℝ) - (used (C.edgeOwner D)).card) * (233 / 1000) := by
  suffices h : (1 + (1 / 2 : ℝ)) * Real.pi <
      (((used (C.edgeOwner D)).card : ℝ) - (repeated (C.edgeOwner D)).card) * (121 / 250) +
        (repeated (C.edgeOwner D)).card * (17 / 25) +
        (1 / 2) * ((C.owners.card : ℝ) - (used (C.edgeOwner D)).card) * (233 / 1000) by
    norm_num at h ⊢
    exact h
  apply paid_bound_general (C.edgeOwner D) (C.centralCharge D) C.ownerHalfAngle
    (1 / 2) (121 / 250) (17 / 25) (233 / 1000) (by norm_num)
    (C.centralCharge_sum D)
  · rw [C.ownerHalfAngle_sum]
  · intro o
    exact (C.ownerHalfAngle_le_footprint o).trans
      (footprint_upper _ (C.ownerRadial_mem o))
  · intro o ho hm
    have hn : ¬ 2 ≤ multiplicity (C.edgeOwner D) o := by omega
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.single_second_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge, ite_eq_left ho, ite_eq_right hn]
    change DiskCovering.N27.Lower.Classification.SupportPrices.singleCapacity (C.ownerRadial o) + (1 / 2) * C.ownerHalfAngle o < 121 / 250
    linarith
  · intro o ho hm
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.multiple_second_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    simp only [centralCharge, ite_eq_left ho, ite_eq_left hm]
    change DiskCovering.N27.Lower.Classification.SupportPrices.multipleCapacity (C.ownerRadial o) + (1 / 2) * C.ownerHalfAngle o < 17 / 25
    linarith

/-- The second line also applies directly to the full F₂ boundary cycle.
Its face witnesses are the witnesses used by the endpoint prices. -/
theorem actual_cycle_second_paid_bound :
    (3 / 2) * Real.pi <
      (((used C.cycleSupportOwner).card : ℝ) - (repeated C.cycleSupportOwner).card) * (121 / 250) +
        (repeated C.cycleSupportOwner).card * (17 / 25) +
        (1 / 2) * ((C.owners.card : ℝ) - (used C.cycleSupportOwner).card) * (233 / 1000) := by
  have hs (o : Fin C.owners.card) :
      C.singleSupportCapacity o + (1 / 2) * C.ownerHalfAngle o < 121 / 250 := by
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.single_second_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    dsimp [singleSupportCapacity]
    linarith
  have hm (o : Fin C.owners.card) :
      C.multipleSupportCapacity o + (1 / 2) * C.ownerHalfAngle o < 17 / 25 := by
    have hp := DiskCovering.N27.Lower.Classification.SupportPrices.multiple_second_price (C.ownerRadial_mem o)
    have hb := C.ownerHalfAngle_le_footprint o
    dsimp [multipleSupportCapacity]
    linarith
  have h := paid_bound_general C.cycleSupportOwner C.physicalSupportCharge C.ownerHalfAngle
    (1 / 2) (121 / 250) (17 / 25) (233 / 1000) (by norm_num)
    C.physical_direction_budget C.ownerHalfAngle_sum.ge C.ownerHalfAngle_scalar_cap
    (by
      intro o ho hmul
      simpa only [physicalSupportCharge, hmul, ite_true] using hs o)
    (by
      intro o ho hmul
      have hn : multiplicity C.cycleSupportOwner o ≠ 1 := by omega
      simpa only [physicalSupportCharge, hn, ite_false] using hm o)
  norm_num at h ⊢
  exact h

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor

namespace DiskCovering.N27.Lower.Classification.BoundaryLabels
open DiskCovering.N27.Lower.Classification.SupportAccounting
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) {b k : ℕ}

theorem second_paid_bound (hB : C.owners.card = b) (hk : C.interfaceShell.card = k) :
    (3 / 2) * Real.pi <
      (((used (support C hB hk)).card : ℝ) - (repeated (support C hB hk)).card) * (121 / 250) +
        (repeated (support C hB hk)).card * (17 / 25) +
        (1 / 2) * ((b : ℝ) - (used (support C hB hk)).card) * (233 / 1000) := by
  have h := C.actual_second_paid_bound C.actualBoundary
  simpa only [support, reindex_used_card, reindex_repeated_card, hB] using h

end
end DiskCovering.N27.Lower.Classification.BoundaryLabels

namespace DiskCovering.N27.Lower.Classification.SupportAccounting

theorem eight_eighteen_used_ge_seven (owner : Fin 8 → Fin 18)
    (hpaid : (3 / 2) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (121 / 250) +
        (repeated owner).card * (17 / 25) +
        (1 / 2) * (18 - (used owner).card) * (233 / 1000)) :
    7 ≤ (used owner).card := by
  by_contra hnot
  have hK : (used owner).card ≤ 6 := by omega
  have hbudget := used_add_repeated_le owner
  have hKR : ((used owner).card : ℝ) ≤ 6 := by exact_mod_cast hK
  have hbudgetR : ((used owner).card : ℝ) + (repeated owner).card ≤ 8 := by
    exact_mod_cast hbudget
  have hrep0 : (0 : ℝ) ≤ (repeated owner).card := Nat.cast_nonneg _
  have hpi := Real.pi_gt_d4
  linarith

/-- The two genuinely exhaustive eighteen-owner eight-shell types. -/
theorem eight_eighteen_multiplicity_patterns (owner : Fin 8 → Fin 18)
    (hpaid : (3 / 2) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (121 / 250) +
        (repeated owner).card * (17 / 25) +
        (1 / 2) * (18 - (used owner).card) * (233 / 1000)) :
    (∀ o, multiplicity owner o ≤ 2) ∧
      (((singles owner).card = 8 ∧ (repeated owner).card = 0) ∨
        ((singles owner).card = 6 ∧ (repeated owner).card = 1)) := by
  have hK := eight_eighteen_used_ge_seven owner hpaid
  have hbudget := used_add_repeated_le owner
  have hpartition := singles_add_repeated owner
  constructor
  · intro o
    by_cases ho : o ∈ used owner
    · have h := used_card_le_of_multiplicity_sum owner o ho
      omega
    · rw [multiplicity_zero_of_not_used owner ho]
      omega
  · by_cases hfull : (used owner).card = 8
    · left
      constructor <;> omega
    · have hused : (used owner).card = 7 := by omega
      have hrep := repeated_pos_of_used_lt owner (by omega)
      right
      constructor <;> omega

theorem eight_eighteen_multiplicity_patterns_of_counts {k b : ℕ} (owner : Fin k → Fin b)
    (hk : k = 8) (hb : b = 18)
    (hpaid : (3 / 2) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (121 / 250) +
        (repeated owner).card * (17 / 25) +
        (1 / 2) * ((b : ℝ) - (used owner).card) * (233 / 1000)) :
    (∀ o, multiplicity owner o ≤ 2) ∧
      (((singles owner).card = 8 ∧ (repeated owner).card = 0) ∨
        ((singles owner).card = 6 ∧ (repeated owner).card = 1)) := by
  subst k
  subst b
  exact eight_eighteen_multiplicity_patterns owner hpaid

/-- The same complete multiplicity classification remains valid when
there are fewer physical owners; only the unused-owner term decreases. -/
theorem eight_at_most_eighteen_patterns {k b : ℕ} (owner : Fin k → Fin b)
    (hk : k = 8) (hb : b ≤ 18)
    (hpaid : (3 / 2) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (121 / 250) +
        (repeated owner).card * (17 / 25) +
        (1 / 2) * ((b : ℝ) - (used owner).card) * (233 / 1000)) :
    (∀ o, multiplicity owner o ≤ 2) ∧
      (((singles owner).card = 8 ∧ (repeated owner).card = 0) ∨
        ((singles owner).card = 6 ∧ (repeated owner).card = 1)) := by
  have hK : 7 ≤ (used owner).card := by
    by_contra hnot
    have hK : (used owner).card ≤ 6 := by omega
    have hbudget := used_add_repeated_le owner
    have hKR : ((used owner).card : ℝ) ≤ 6 := by exact_mod_cast hK
    have hbudgetR : ((used owner).card : ℝ) + (repeated owner).card ≤ 8 := by
      exact_mod_cast (show (used owner).card + (repeated owner).card ≤ 8 by omega)
    have hbR : (b : ℝ) ≤ 18 := by exact_mod_cast hb
    have hrep0 : (0 : ℝ) ≤ (repeated owner).card := Nat.cast_nonneg _
    have hpi := Real.pi_gt_d4
    linarith
  have hbudget := used_add_repeated_le owner
  have hpartition := singles_add_repeated owner
  constructor
  · intro o
    by_cases ho : o ∈ used owner
    · have h := used_card_le_of_multiplicity_sum owner o ho
      omega
    · rw [multiplicity_zero_of_not_used owner ho]
      omega
  · by_cases hfull : (used owner).card = 8
    · left
      constructor <;> omega
    · have hused : (used owner).card = 7 := by omega
      have hrep := repeated_pos_of_used_lt owner (by omega)
      right
      constructor <;> omega

end DiskCovering.N27.Lower.Classification.SupportAccounting
