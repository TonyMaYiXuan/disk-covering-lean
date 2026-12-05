module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.SmallCyclePrice

@[expose] public section

/-! Responsibility-arc budget for an actual two-core input. -/

namespace DiskCovering.N16.Classification

open DiskCovering.N16.Root

open scoped BigOperators
open DiskCovering.N16.Classification.Model

noncomputable section

def twoCoreArc (ρ : ℝ) (s : TwoCoreInput ρ) (j : Fin s.B) : ℝ :=
  (s.boundary.angle ⟨j.val+1, by omega⟩ - s.boundary.angle ⟨j.val, by omega⟩) /
    (2*Real.pi)

theorem twoCoreArc_bounds (ρ : ℝ) (s : TwoCoreInput ρ) (j : Fin s.B) :
    0 ≤ twoCoreArc ρ s j ∧ twoCoreArc ρ s j ≤ 9974/100000 := by
  constructor
  · exact div_nonneg (le_of_lt (s.boundary.gap_pos j)) (by positivity)
  · have h := s.boundary.gap_cap j
    norm_num [DiskCovering.N16.Classification.Input.gapCapTurns] at h
    change (s.boundary.angle ⟨j.val+1, by omega⟩ -
      s.boundary.angle ⟨j.val, by omega⟩) / (2*Real.pi) ≤ _
    rw [div_le_iff₀ (show 0 < 2*Real.pi by positivity)]
    nlinarith

theorem twoCoreArc_sum (ρ : ℝ) (s : TwoCoreInput ρ) :
    ∑ j : Fin s.B, twoCoreArc ρ s j = 1 := by
  let θ : ℕ → ℝ := fun j => if hj : j ≤ s.B then s.boundary.angle ⟨j, by omega⟩ else 0
  have hconvert :
      (∑ j : Fin s.B,
        (s.boundary.angle ⟨j.val+1, by omega⟩ - s.boundary.angle ⟨j.val, by omega⟩)) =
      ∑ j ∈ Finset.range s.B, (θ (j+1) - θ j) := by
    calc
      _ = ∑ j : Fin s.B, (θ (j.val+1) - θ j.val) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [θ, show j.val ≤ s.B by omega, show j.val+1 ≤ s.B by omega]
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => θ (j+1) - θ j) s.B
  have hz : θ 0 = 0 := by simp [θ, s.boundary.first]
  have he : θ s.B = 2*Real.pi := by simp [θ, s.boundary.last]
  simp only [twoCoreArc, ← Finset.sum_div, hconvert, Finset.sum_range_sub, hz, he, sub_zero]
  exact div_self (by positivity)

/-- Any nine actual owners of a 12-owner boundary carry more than 0.7 turn. -/
theorem twoCore_nine_arc_budget (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (selected : Finset (Fin s.B)) (hcard : selected.card = 9) :
    (7/10 : ℝ) < ∑ j ∈ selected, twoCoreArc ρ s j := by
  classical
  let other : Finset (Fin s.B) := Finset.univ \ selected
  have hother : other.card = 3 := by
    dsimp [other]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ selected), hcard]
    simp [hB]
  have hotherSum : (∑ j ∈ other, twoCoreArc ρ s j) ≤ 3*(9974/100000 : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ other, (9974/100000 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (twoCoreArc_bounds ρ s j).2
      _ = 3*(9974/100000 : ℝ) := by simp [hother]
  have hpartition : (∑ j ∈ other, twoCoreArc ρ s j) +
      (∑ j ∈ selected, twoCoreArc ρ s j) = 1 := by
    dsimp [other]
    rw [Finset.sum_sdiff (Finset.subset_univ selected)]
    exact twoCoreArc_sum ρ s
  linarith

end
end DiskCovering.N16.Classification
