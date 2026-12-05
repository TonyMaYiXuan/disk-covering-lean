module

public import DiskCovering.N22.Lower.Residual.ActualScalarExclusion
public import DiskCovering.N22.Lower.Residual.ActualSameOwner

@[expose] public section

namespace DiskCovering.N22.Residual.D2Lower

open Classification

/-- Complete D2 exclusion for the actual cover and actual supported cycle.
K6/K7 use the complete marked multiplicity census.  K8 uses the common
owner's genuine two-edge net angle and the actual paired-circle resource.
-/
theorem excluded (D : StrictVoronoiCover) (C : D.ActualAngularCycle)
    (hD : C.parentCase .d2) : False := by
  obtain ⟨hB,hI,hk,hK,o,ho,hsame⟩ := hD
  exact C.same_radial_impossible .d2 (Or.inl rfl)
    (by simpa using hB) (by simpa using hK) (by omega) (by omega) o ho hsame

end DiskCovering.N22.Residual.D2Lower
