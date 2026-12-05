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

namespace DiskCovering.N17.Classification.WeakScalar

theorem lifted_excludes (p : BareRoles.Parameter) (hp : p ∈ BareRoles.reducedDomain)
    {ρ : ℝ} (S : BareRoles.LiftedRealization p ρ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < structuralUpper)
    (hnorm : ∀ i < 49, sqNorm (S.node i) ≤ 1) : False := by
  obtain ⟨P⟩ := S.physical hρ.le hnorm
  obtain ⟨row, hr, hparam, hcheck⟩ := WeakBareReduced.actual_dispatch p hp
  rcases row with ⟨q, route⟩
  change q = p at hparam
  subst q
  cases route with
  | negative c => exact c.excludes p hcheck P
  | role =>
      change decide (p ∈ BareRoles.domain) = true at hcheck
      have hm : p ∈ BareRoles.domain := of_decide_eq_true hcheck
      exact BareRoles.physical_role_excludes p hm P
  | scalar seed shift reflected =>
      obtain ⟨c, hcMem, hc⟩ := actual_scalar_case hr rfl
      have hb := CollarChains.scalar_bare_binding hr rfl
      let X := CollarChains.ofBare p hb S hρ0 hρ
      exact Certificate.excludes X c hc

end DiskCovering.N17.Classification.WeakScalar
