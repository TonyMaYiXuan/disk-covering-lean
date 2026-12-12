module

public import DiskCovering.N14.Lower.Classification.B10Identification
public import DiskCovering.N14.Lower.Classification.B11Identification

@[expose] public section

/-! Unconditional classification of the same prepared strict covering.
The two boundary counts are obtained from its actual boundary owners and
its actual central carrier; each branch constructs all original sites,
faces, anchors and rods of one of the ten retained models. -/
namespace DiskCovering.N14.Lower.Classification

/-- Every actual competitor below the fixed rational majorant realizes
one of the ten complete models, with its full closed angular domain. -/
theorem classified {ρ : ℝ} (D : ActualBoundaryData ρ)
    (hρ : ρ < radiusMajorant) : TenModels D := by
  rcases D.boundary_inner_cases hρ with ⟨hB, _⟩ | ⟨hB, _⟩
  · exact classified_ten D hρ hB
  · exact classified_eleven D hρ hB

end DiskCovering.N14.Lower.Classification
