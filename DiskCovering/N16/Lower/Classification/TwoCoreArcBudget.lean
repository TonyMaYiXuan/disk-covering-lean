module

public import DiskCovering.N16.Lower.Classification.TwoCoreArc

@[expose] public section

/-! One arc budget for every actual selected owner set. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Lower.Classification.Model

noncomputable section

/-- The unselected actual owners cost at most one common gap cap each. -/
theorem twoCore_selected_arc_lower (ρ : ℝ) (s : TwoCoreInput ρ)
    (selected : Finset (Fin s.B)) :
    1 - ((s.B-selected.card : ℕ) : ℝ)*(9974/100000) ≤
      ∑ j ∈ selected, twoCoreArc ρ s j := by
  classical
  let other : Finset (Fin s.B) := Finset.univ \ selected
  have hcard : other.card = s.B-selected.card := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected)]
    simp
  have hsum : (∑ j ∈ other, twoCoreArc ρ s j) ≤
      ((s.B-selected.card : ℕ) : ℝ)*(9974/100000) := by
    calc
      _ ≤ ∑ _j ∈ other, (9974/100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (twoCoreArc_bounds ρ s j).2
      _ = _ := by simp [hcard]
  have hpartition : (∑ j ∈ other, twoCoreArc ρ s j) +
      (∑ j ∈ selected, twoCoreArc ρ s j) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ selected)]
    exact twoCoreArc_sum ρ s
  linarith

end
end DiskCovering.N16.Lower.Classification
