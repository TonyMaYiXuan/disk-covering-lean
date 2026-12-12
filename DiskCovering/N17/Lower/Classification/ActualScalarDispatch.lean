module

public import DiskCovering.N17.Lower.Classification.ActualScalarGeometry
meta import DiskCovering.N17.Lower.Classification.ActualScalarGeometry
public import DiskCovering.N17.Lower.Classification.DirectChecks
meta import DiskCovering.N17.Lower.Classification.DirectChecks

@[expose] public section

/-! The actual 415 scalar dispatch rows use the original 23 shared roles
and all their checked rotations/reflections. The unknown geometry itself
is arbitrary and is never restricted to a symmetric configuration. -/

namespace DiskCovering.N17.Lower.Classification.ActualScalar
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate

def isScalarRow (r : Row) : Bool :=
  match r.route with
  | .scalar _ _ _ _ => true
  | _ => false

theorem actual_scalar_count : (actual.rows.filter isScalarRow).length = 415 := by
  native_decide

theorem checked_scalar_row_excludes {ρ : ℝ} (row : Row)
    (G : CollarGeometry row.parameter ρ) (hc : rowCheck actual row = true)
    (hs : isScalarRow row = true) : False := by
  have hbranch := (Bool.and_eq_true_iff.mp hc).2
  cases hr : row.route with
  | negative es => simp [isScalarRow, hr] at hs
  | gram name embedding => simp [isScalarRow, hr] at hs
  | candidate embedding => simp [isScalarRow, hr] at hs
  | scalar name es os reflected =>
      cases hf : actual.scalarCertificates.find? (fun r => r.sourceKey == name) with
      | none =>
          simp [rowCheck, hr, hf] at hc
      | some role =>
          have hscalar : scalarCheck actualPrices row.parameter role es os reflected = true := by
            change scalarCheck actual.prices row.parameter role es os reflected = true
            simpa only [hr, hf] using hbranch
          exact G.scalarCheck_excludes role es os reflected hscalar

theorem actual_scalar_row_excludes {ρ : ℝ} (row : Row)
    (hrow : row ∈ actual.rows) (G : CollarGeometry row.parameter ρ)
    (hs : isScalarRow row = true) : False := by
  have h := actual_checked
  unfold check at h
  have hall : actual.rows.all (rowCheck actual) = true := (Bool.and_eq_true_iff.mp h).2
  exact checked_scalar_row_excludes row G (List.all_eq_true.mp hall row hrow) hs

end DiskCovering.N17.Lower.Classification.ActualScalar
