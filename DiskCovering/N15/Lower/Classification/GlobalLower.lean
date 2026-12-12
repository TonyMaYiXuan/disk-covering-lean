module

public import DiskCovering.Proof.Optimality
public import DiskCovering.N15.Lower.Classification.ActualReduction

@[expose] public section

namespace DiskCovering.N15.Lower.Classification
open DiskCovering.Proof (NoStrictCover)

/-- The remaining exclusion concerns the actual winding core produced by
the strict-cover reduction, with the same centers and radius. -/
abbrev WindingCoreExclusion : Prop :=
  ∀ ρ (D : ActualBoundaryData ρ), ρ < radius → WindingCore ρ () D → False

theorem no_strict_cover_of_winding_core_exclusion (exclude : WindingCoreExclusion) :
    NoStrictCover 15 radius :=
  actual_case_cover.no_strict_cover fun ρ _ D below actual => exclude ρ D below actual

end DiskCovering.N15.Lower.Classification
