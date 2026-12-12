module

public import DiskCovering.N17.Lower.Classification.ExpandedDomain
public import DiskCovering.N17.Lower.Classification.ActualCollarLifted
public import DiskCovering.N17.Lower.Classification.DirectExclusion

@[expose] public section

/-! Every actual realization of the full 14,415 B12 collar domain is
excluded below the candidate radius. Of the additional 13,270 parameters,
11,765 are removed by the direct whole-boundary two-ear budget (no prices
or winding), and 1,505 by the remaining scalar factories. The original
1,145 consume the rod, scalar, shared-network and candidate-local
certificate sources. Ear count and unit-fan restrictions are conclusions of this
finite semantic elimination, not premises of the geometric input.
-/

namespace DiskCovering.N17.Lower.Classification.ExpandedDomain
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.N17.Lower.Classification.DirectCertificate

theorem realized_parameter_excluded (p : Parameter) (hp : p ∈ physicalDomain)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < radius)
    (S : LiftedRealization (fullFaces p) ρ)
    (hnorm : ∀ i < 49, sqNorm (S.node i) ≤ 1) : False := by
  have hU : ρ < structuralUpper := hρ.trans Root.radius_lt_upper
  rcases checked_outcome hp with horiginal | ⟨m, n, he⟩ | ⟨c, hc⟩
  · let C := ActualScalar.CollarGeometry.from_lifted p horiginal S hρ0 hU
    exact DiskCovering.N17.Lower.Classification.realized_parameter_excluded p horiginal hρ0 hρ S hnorm C
  · let X := DiskCovering.N17.Lower.Classification.CollarChains.ofDirectChecked p (checked_binding hp) S hρ0 hU
    exact DiskCovering.N17.Lower.Classification.DisjointEar.excludes X m n he
  · let X := DiskCovering.N17.Lower.Classification.CollarChains.ofDirectChecked p (checked_binding hp) S hρ0 hU
    exact WeakScalar.Certificate.excludes X c hc

end DiskCovering.N17.Lower.Classification.ExpandedDomain
