module

public import DiskCovering.N19.Lower.Classification.GeometryCensus
public import DiskCovering.N19.Lower.Energy.Scalar.Foundation
public import DiskCovering.N19.Lower.Energy.Scalar.B14Actual

@[expose] public section

/-! The numerical classification with the actual N19 scalar provider.
Only the geometric RawCircle remains an input; ScalarBase is discharged. -/

namespace DiskCovering.N19.Lower.Classification.NumericalActual

open DiskCovering.N19.Lower.Classification.Model
noncomputable section

theorem census {ρ : ℝ} (raw : RawCircle ρ) :
    raw.k = raw.I ∧ raw.B + raw.I = 19 ∧
      (FirstFourFamilies raw ∨ HexagonFamily raw) :=
  DiskCovering.N19.Lower.Classification.GeometryCensus.numerical_census DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual raw

theorem boundary_le_thirteen {ρ : ℝ} (raw : RawCircle ρ) : raw.B ≤ 13 := by
  have h := (census raw).2.2
  rcases h with (h | h | h | h) | h
  · exact (DiskCovering.N19.Lower.Energy.Scalar.B14Actual.exclude raw h.1 h.2.1 h.2.2.1 h.2.2.2).elim
  all_goals
    rcases h with ⟨hB, hI, hk, hK⟩
    omega

theorem remaining_counts {ρ : ℝ} (raw : RawCircle ρ) :
    (raw.B = 12 ∧ raw.I = 7 ∧ raw.k = 7 ∧ raw.supportCount = 7) ∨
    (raw.B = 13 ∧ raw.I = 6 ∧ raw.k = 6 ∧ raw.supportCount = 5) ∨
    (raw.B = 12 ∧ raw.I = 7 ∧ raw.k = 7 ∧ raw.supportCount = 6) ∨
    HexagonFamily raw := by
  have h := (census raw).2.2
  rcases h with (h | h | h | h) | h
  · exact (DiskCovering.N19.Lower.Energy.Scalar.B14Actual.exclude raw h.1 h.2.1 h.2.2.1 h.2.2.2).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end
end DiskCovering.N19.Lower.Classification.NumericalActual
