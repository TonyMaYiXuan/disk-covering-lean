module

public import DiskCovering.N17.Lower.Classification.ActualWeakScalarGeometry
public import DiskCovering.N17.Lower.Classification.ActualCollarInput
public import DiskCovering.N17.Lower.Classification.WeakBareReducedInput
public import DiskCovering.N17.Lower.Classification.BareNetworkTransport

@[expose] public section

/-! Exclusion on the complete GEOMETRICALLY NECESSARY bare domain.

`BareFanBounds.actual_bare_reduced_table` constructs membership from an
arbitrary prepared cover and the same physical collar. No caller may
merely assume the fan bounds or symmetry. B11 zero fans remain admitted.
All 420 original shared-role routes and all 436 scalar routes survive;
only 16,128 negative rod routes made redundant by the uniform geometric
bound are omitted from this live gate. The archival full table remains.
-/

namespace DiskCovering.N17.Lower.Classification.WeakScalar
open DiskCovering.Geometry.Basic (sqNorm)

theorem lifted_excludes (p : DiskCovering.N17.Lower.Classification.BareRoles.Parameter) (hp : p ∈ DiskCovering.N17.Lower.Classification.BareRoles.reducedDomain)
    {ρ : ℝ} (S : DiskCovering.N17.Lower.Classification.BareRoles.LiftedRealization p ρ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper)
    (hnorm : ∀ i < 49, sqNorm (S.node i) ≤ 1) : False := by
  obtain ⟨P⟩ := S.physical hρ.le hnorm
  obtain ⟨row, hr, hparam, hcheck⟩ := DiskCovering.N17.Lower.Classification.WeakBareReduced.actual_dispatch p hp
  rcases row with ⟨q, route⟩
  change q = p at hparam
  subst q
  cases route with
  | negative c => exact c.excludes p hcheck P
  | role =>
      change decide (p ∈ DiskCovering.N17.Lower.Classification.BareRoles.domain) = true at hcheck
      have hm : p ∈ DiskCovering.N17.Lower.Classification.BareRoles.domain := of_decide_eq_true hcheck
      exact DiskCovering.N17.Lower.Classification.BareRoles.physical_role_excludes p hm P
  | scalar seed shift reflected =>
      obtain ⟨c, hcMem, hc⟩ := actual_scalar_case hr rfl
      have hb := DiskCovering.N17.Lower.Classification.CollarChains.scalar_bare_binding hr rfl
      let X := DiskCovering.N17.Lower.Classification.CollarChains.ofBare p hb S hρ0 hρ
      exact Certificate.excludes X c hc

end DiskCovering.N17.Lower.Classification.WeakScalar
