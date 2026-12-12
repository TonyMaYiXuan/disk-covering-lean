module

public import DiskCovering.N22.Lower.Classification.ProofInterface
public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Residual.D1Lower
public import DiskCovering.N22.Lower.Residual.D2Lower
public import DiskCovering.N22.Lower.Residual.D3Lower
public import DiskCovering.N22.Lower.Residual.D4Lower

@[expose] public section

namespace DiskCovering.N22.Lower

open Residual.Classification Classification

/-- The remaining four parent domains already include the refinements
proved by the actual scalar exclusions. -/
private abbrev ParentExclusion : Prop :=
  ∀ ρ k model, ρ < radius → ParentRealization ρ k model → False

/-- Exhaustion and each exclusion use the same prepared cover and support cycle. -/
private theorem parent_exclusion : ParentExclusion := by
  rintro _ k ⟨D, C⟩ _ ⟨_, h⟩
  cases k with
  | d1 => exact Residual.D1Lower.excluded D C h
  | d2 => exact Residual.D2Lower.excluded D C h
  | d3 => exact Residual.D3Lower.excluded D C h
  | d4 => exact Residual.D4Lower.excluded D C h

/-- No strict competitor exists below the canonical radius for 22 disks. -/
public theorem no_strict_cover : DiskCovering.Proof.NoStrictCover 22 radius :=
  no_strict_cover_of_parent_exclusion parent_exclusion

end DiskCovering.N22.Lower
