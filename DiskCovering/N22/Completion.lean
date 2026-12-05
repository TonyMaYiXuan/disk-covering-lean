module

public import DiskCovering.N22.Configuration
import DiskCovering.N22.Lower.Bound
import DiskCovering.N22.Upper.Cover

@[expose] public section

namespace DiskCovering.N22.Completion

open Classification

/-- The remaining four parent domains already include the refinements
proved by the actual scalar exclusions. -/
private abbrev ParentExclusion : Prop :=
  ∀ ρ k model, ρ < radius → ParentRealization ρ k model → False

private theorem optimality_of_parent_exclusion (exclude : ParentExclusion) :
    optimalRadius 22 = radius :=
  ProofInterface.optimality_of_components Upper.covers22
    (no_strict_cover_of_parent_exclusion exclude)

/-- Exhaustion and each exclusion use the same prepared cover and support cycle. -/
private theorem parent_exclusion : ParentExclusion := by
  rintro _ k ⟨D, C⟩ _ ⟨_, h⟩
  cases k with
  | d1 => exact Residual.D1Lower.excluded D C h
  | d2 => exact Residual.D2Lower.excluded D C h
  | d3 => exact Residual.D3Lower.excluded D C h
  | d4 => exact Residual.D4Lower.excluded D C h

end DiskCovering.N22.Completion

namespace DiskCovering.N22

theorem covers_optimal : covers 22 centers radius := Upper.covers22

theorem optimalRadius_22 : optimalRadius 22 = radius :=
  Completion.optimality_of_parent_exclusion Completion.parent_exclusion

end DiskCovering.N22
