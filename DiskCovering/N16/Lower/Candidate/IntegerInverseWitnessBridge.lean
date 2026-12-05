module

public import DiskCovering.N16.Lower.Candidate.IntegerBridge
public import DiskCovering.N16.Lower.Candidate.IntegerSummaryBinding
public import DiskCovering.N16.Lower.Candidate.IntegerRationalLemmas

@[expose] public section

namespace DiskCovering.N16

open DiskCovering.N16.Classification
namespace Candidate.IntegerWitnessBridge

open Candidate.IntegerBridge
open Candidate.IntegerSummaryBinding
open Candidate.IntegerRationalLemmas

/-! The inverse-residual conversion is isolated so its expensive proof can be
   cached independently of the final conjunction theorem. -/

set_option maxHeartbeats 0 in
theorem inverseFacts_of_scaled_actual
    (h : Candidate.IntegerCertificate.inverseFacts) :
    Candidate.Certificate.inverseFacts
      (toRational Candidate.IntegerCertificate.actual) := by
  have hq : (0 : ℚ) <
      (Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [Candidate.IntegerCertificate.scaleNat]
  have hq2 : (0 : ℚ) <
      (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
    positivity
  have h10 : (0 : ℚ) < (10^30 : ℚ) := by norm_num
  intro i
  calc
    ∑ j, |Candidate.Certificate.inverseResidual
        (toRational Candidate.IntegerCertificate.actual) i j| =
        ∑ j, |(Candidate.IntegerCertificate.inverseResidual i j : ℚ) /
          (Candidate.IntegerCertificate.scaleNat : ℚ)^2| := by
          simp_rw [inverseResidual_scale_actual]
    _ = ((∑ j, Int.natAbs
        (Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) /
          (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
          exact sum_abs_int_div
            (fun j => Candidate.IntegerCertificate.inverseResidual i j) hq2
    _ ≤ Candidate.Input.matrixResidualBound := by
          apply (div_le_iff₀ hq2).2
          have hb :
              ((∑ j, Int.natAbs
                (Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) *
                (10^30 : ℚ) ≤
              (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
            have hb_nat :
                (∑ j, Int.natAbs
                  (Candidate.IntegerCertificate.inverseResidual i j) : Nat) *
                    10^30 ≤
                (Candidate.IntegerCertificate.scaleNat : Nat)^2 := by
              rw [← inverse_row_l1_binding i]
              exact h i
            exact_mod_cast hb_nat
          calc
            ((∑ j, Int.natAbs
              (Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) ≤
                (Candidate.IntegerCertificate.scaleNat : ℚ)^2 /
                  (10^30 : ℚ) := (le_div_iff₀ h10).2 hb
            _ = Candidate.Input.matrixResidualBound *
                (Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
              norm_num [Candidate.Input.matrixResidualBound]
              ring


end Candidate.IntegerWitnessBridge
end DiskCovering.N16
