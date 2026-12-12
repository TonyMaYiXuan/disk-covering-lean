module

public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Classification.D1DistinctLower
public import DiskCovering.N22.Lower.Classification.D1RepeatedLower

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.D1Lower

open DiskCovering.N22.Lower.Residual.Classification DiskCovering.N22.Lower.Classification

/-- Complete actual D1 exclusion.  Both owner multiplicity possibilities
are derived from the parent census and consumed by their full actual
annulus, ear/full-wheel and finite-network proofs. -/
theorem excluded (D : StrictVoronoiCover) (C : D.ActualAngularCycle)
    (hD : (DiskCovering.N22.Lower.Residual.Classification.StrictVoronoiCover.ActualAngularCycle.parentCase C) .d1) : False := by
  obtain ⟨hB,_,hk,hKlo,hKhi,_⟩ := hD
  have hK : C.K=7 ∨ C.K=8 := by omega
  rcases hK with hK | hK
  · exact C.d1_repeated_impossible hB hk hK
  · exact C.d1_distinct_impossible hB hk hK

end DiskCovering.N22.Lower.Residual.D1Lower
