module

public import DiskCovering.N17.Lower.Classification.DispatchTransportInput
public import DiskCovering.N17.Lower.Classification.ActualScalarDispatch

@[expose] public section

/-! Complete continuous consumers of all 1,145 checked B12 parameters.

The four branches are now actual geometric contradictions: rod paths,
F/G/Q prices, an injected original shared Gram certificate, or the actual
candidate graph followed by all 26 original localization certificates and
the original 82-coordinate local isolation.  Parameter extraction from an
arbitrary cover is kept separate from this finite-domain theorem.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.DispatchTransport

theorem realized_parameter_excluded (p : Parameter) (hp : p ∈ domain)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < radius)
    (X : LiftedRealization (fullFaces p) ρ)
    (hnorm : ∀ i < 49,sqNorm (X.node i) ≤ 1)
    (C : ActualScalar.CollarGeometry p ρ) : False := by
  have hU : ρ ≤ structuralUpper := by
    exact (hρ.trans Root.radius_lt_upper).le
  obtain ⟨row,hrow,hparam,hcheck⟩ := actual_dispatch p hp
  have hextra := List.all_eq_true.mp actual_transports_checked row hrow
  rcases row with ⟨q,route⟩
  change q = p at hparam
  subst q
  cases route with
  | negative es =>
      have hn : negativeCheck (fullFaces p) es = true := by
        exact (Bool.and_eq_true_iff.mp hcheck).2
      exact negativeCheck_excludes X hρ0 hU es hn
  | scalar name es os reversed =>
      exact ActualScalar.checked_scalar_row_excludes ⟨p,.scalar name es os reversed⟩ C
        hcheck rfl
  | gram name embedding =>
      exact checked_gram_excludes actualTransports p name embedding hextra hU X hnorm
  | candidate embedding =>
      exact checked_candidate_excludes actualTransports p embedding hextra hρ0 hρ X hnorm

end DiskCovering.N17.Lower.Classification
