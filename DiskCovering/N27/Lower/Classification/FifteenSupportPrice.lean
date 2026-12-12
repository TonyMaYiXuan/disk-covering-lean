module

public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

/-! Complete multiplicity constraints for nine shell edges and fifteen
physical owners. Repeated occurrences need not be consecutive. The proof
uses the actual scalar price budget and the exact fiber cardinalities. -/
namespace DiskCovering.N27.Lower.Classification.SupportAccounting

open scoped BigOperators

def singles {k b : ℕ} (owner : Fin k → Fin b) : Finset (Fin b) :=
  (used owner).filter fun o => multiplicity owner o = 1

theorem nine_fifteen_used_ge_eight (owner : Fin 9 → Fin 15)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * (15 - (used owner).card) * (233 / 1000)) :
    8 ≤ (used owner).card := by
  by_contra hnot
  have hK : (used owner).card ≤ 7 := by omega
  have hbudget := used_add_repeated_le owner
  have hKR : ((used owner).card : ℝ) ≤ 7 := by exact_mod_cast hK
  have hbudgetR : ((used owner).card : ℝ) + (repeated owner).card ≤ 9 := by
    exact_mod_cast hbudget
  have hpi := Real.pi_gt_d2
  norm_num at hpi
  linarith

theorem used_card_le_of_multiplicity_sum {k b : ℕ} (owner : Fin k → Fin b)
    (o : Fin b) (ho : o ∈ used owner) :
    (used owner).card - 1 + multiplicity owner o ≤ k := by
  classical
  have hlocal : ((used owner).erase o).card ≤
      ∑ p ∈ (used owner).erase o, multiplicity owner p := by
    calc
      _ = ∑ _p ∈ (used owner).erase o, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hp =>
        multiplicity_pos owner (Finset.mem_erase.mp hp).2)
  have hsum := Finset.sum_erase_add (used owner) (multiplicity owner) ho
  rw [multiplicity_sum owner] at hsum
  have hcard := Finset.card_erase_add_one ho
  omega

theorem multiplicity_le_two_of_nine_used_ge_eight
    (owner : Fin 9 → Fin 15) (hK : 8 ≤ (used owner).card) (o : Fin 15) :
    multiplicity owner o ≤ 2 := by
  by_cases ho : o ∈ used owner
  · have h := used_card_le_of_multiplicity_sum owner o ho
    omega
  · rw [multiplicity_zero_of_not_used owner ho]
    omega

theorem repeated_pos_of_used_lt {k b : ℕ} (owner : Fin k → Fin b)
    (hK : (used owner).card < k) : 1 ≤ (repeated owner).card := by
  classical
  by_contra hnot
  have hzero : (repeated owner).card = 0 := by omega
  have hlocal : ∀ o ∈ used owner, multiplicity owner o = 1 := by
    intro o ho
    have hp := multiplicity_pos owner ho
    by_contra hm
    have hrep : o ∈ repeated owner := Finset.mem_filter.mpr ⟨ho, by omega⟩
    have hpos := Finset.card_pos.mpr ⟨o, hrep⟩
    omega
  have hsum := multiplicity_sum owner
  have he : (∑ o ∈ used owner, multiplicity owner o) = (used owner).card := by
    calc
      _ = ∑ _o ∈ used owner, (1 : ℕ) := Finset.sum_congr rfl hlocal
      _ = _ := by simp
  omega

theorem singles_add_repeated {k b : ℕ} (owner : Fin k → Fin b) :
    (singles owner).card + (repeated owner).card = (used owner).card := by
  classical
  have hsplit : singles owner ∪ repeated owner = used owner := by
    ext o
    constructor
    · intro ho
      rcases Finset.mem_union.mp ho with ho | ho
      · exact (Finset.mem_filter.mp ho).1
      · exact (Finset.mem_filter.mp ho).1
    · intro ho
      have hp := multiplicity_pos owner ho
      by_cases hm : multiplicity owner o = 1
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ho, hm⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ho, by omega⟩))
  have hdisj : Disjoint (singles owner) (repeated owner) := by
    apply Finset.disjoint_left.mpr
    intro o hs hr
    have hsingle := (Finset.mem_filter.mp hs).2
    have hrepeat := (Finset.mem_filter.mp hr).2
    omega
  rw [← hsplit, Finset.card_union_of_disjoint hdisj]

/-- All nine support slots have exactly one of the two physical-owner
fiber patterns. The double owner may occur at any two shell positions. -/
theorem nine_fifteen_multiplicity_patterns (owner : Fin 9 → Fin 15)
    (hpaid : (9 / 5) * Real.pi <
      (((used owner).card : ℝ) - (repeated owner).card) * (107 / 200) +
        (repeated owner).card * (73 / 100) +
        (4 / 5) * (15 - (used owner).card) * (233 / 1000)) :
    (∀ o, multiplicity owner o ≤ 2) ∧
      (((singles owner).card = 9 ∧ (repeated owner).card = 0) ∨
       ((singles owner).card = 7 ∧ (repeated owner).card = 1)) := by
  have hK := nine_fifteen_used_ge_eight owner hpaid
  have hbudget := used_add_repeated_le owner
  have hpartition := singles_add_repeated owner
  refine ⟨multiplicity_le_two_of_nine_used_ge_eight owner hK, ?_⟩
  by_cases hfull : (used owner).card = 9
  · left
    constructor <;> omega
  · have hused : (used owner).card = 8 := by omega
    have hrep := repeated_pos_of_used_lt owner (by omega)
    right
    constructor <;> omega

end DiskCovering.N27.Lower.Classification.SupportAccounting

namespace DiskCovering.N27.Lower.Classification.BoundaryLabels

open DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ShortPaths
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

/-- The raw finite generator can start here. Its two distance conditions
are unoriented, so it includes every folded support sequence. -/
theorem fifteen_nine_raw_conditions (hB : C.owners.card = 15)
    (hk : C.interfaceShell.card = 9) :
    (∀ o, DiskCovering.N27.Lower.Classification.SupportAccounting.multiplicity (support C hB hk) o ≤ 2) ∧
    (((singles (support C hB hk)).card = 9 ∧
        (repeated (support C hB hk)).card = 0) ∨
      ((singles (support C hB hk)).card = 7 ∧
        (repeated (support C hB hk)).card = 1)) ∧
    (∀ j, cyclicSpan (support C hB hk j)
      (support C hB hk (finRotate 9 j)) ≤ 3) ∧
    (∀ j, cyclicSpan (support C hB hk j)
      (support C hB hk (finRotate 9 (finRotate 9 j))) ≤ 5) := by
  have hp := nine_fifteen_multiplicity_patterns (support C hB hk) (paid_bound C hB hk)
  refine ⟨hp.1, hp.2, ?_, ?_⟩
  · intro j
    exact support_neighbor_span C hB hk j
  · intro j
    exact support_two_step_span C hB (by decide) hk j

end
end DiskCovering.N27.Lower.Classification.BoundaryLabels
