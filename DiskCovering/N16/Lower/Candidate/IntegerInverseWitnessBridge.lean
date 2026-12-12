module

public import DiskCovering.N16.Lower.Candidate.IntegerBridge
public import DiskCovering.N16.Lower.Candidate.IntegerCertificate
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate.IntegerRationalLemmas

open scoped BigOperators

lemma sum_abs_int_div {α : Type*} [Fintype α]
    (f : α → Int) {q : ℚ} (hq : 0 < q) :
    ∑ j, |(f j : ℚ) / q| =
      ((∑ j, Int.natAbs (f j) : Nat) : ℚ) / q := by
  calc
    ∑ j, |(f j : ℚ) / q| =
        ∑ j, (Int.natAbs (f j) : ℚ) / q := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_div, abs_of_pos hq]
      rw [← Int.cast_abs]
      rw [← Nat.cast_natAbs]
    _ = ((∑ j, Int.natAbs (f j) : Nat) : ℚ) / q := by
      rw [← Finset.sum_div]
      simp

end DiskCovering.N16.Lower.Candidate.IntegerRationalLemmas

namespace DiskCovering.N16.Lower.Candidate



namespace IntegerSummaryBinding

open DiskCovering.N16.Lower.Candidate.IntegerCertificate
open DiskCovering.N16.Lower.Candidate.IntegerSummaryInput

/-! Exact binding for the compact inverse-residual summary.

The runtime checker uses the row `L1` values, while the theorem below keeps
the expanded residual table as the mathematical meaning of those values.
-/

set_option maxHeartbeats 0 in
theorem inverse_row_l1_binding :
    ∀ i : Fin 26,
      inverseRowL1 i =
        ∑ j, Int.natAbs (inverseResidual i j) := by
  intro i
  fin_cases i <;> decide +kernel

end IntegerSummaryBinding

namespace IntegerWitnessBridge

open DiskCovering.N16.Lower.Candidate.IntegerBridge
open DiskCovering.N16.Lower.Candidate.IntegerSummaryBinding
open DiskCovering.N16.Lower.Candidate.IntegerRationalLemmas

/-! The inverse-residual conversion is isolated so its expensive proof can be
   cached independently of the final conjunction theorem. -/

set_option maxHeartbeats 0 in
theorem inverseFacts_of_scaled_actual
    (h : DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseFacts) :
    DiskCovering.N16.Lower.Candidate.Certificate.inverseFacts
      (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) := by
  have hq : (0 : ℚ) <
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ) := by
    norm_num [DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat]
  have hq2 : (0 : ℚ) <
      (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
    positivity
  have h10 : (0 : ℚ) < (10^30 : ℚ) := by norm_num
  intro i
  calc
    ∑ j, |DiskCovering.N16.Lower.Candidate.Certificate.inverseResidual
        (toRational DiskCovering.N16.Lower.Candidate.IntegerCertificate.actual) i j| =
        ∑ j, |(DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2| := by
          simp_rw [inverseResidual_scale_actual]
    _ = ((∑ j, Int.natAbs
        (DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) /
          (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
          exact sum_abs_int_div
            (fun j => DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j) hq2
    _ ≤ DiskCovering.N16.Lower.Candidate.Input.matrixResidualBound := by
          apply (div_le_iff₀ hq2).2
          have hb :
              ((∑ j, Int.natAbs
                (DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) *
                (10^30 : ℚ) ≤
              (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
            have hb_nat :
                (∑ j, Int.natAbs
                  (DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j) : Nat) *
                    10^30 ≤
                (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : Nat)^2 := by
              rw [← inverse_row_l1_binding i]
              exact h i
            exact_mod_cast hb_nat
          calc
            ((∑ j, Int.natAbs
              (DiskCovering.N16.Lower.Candidate.IntegerCertificate.inverseResidual i j) : Nat) : ℚ) ≤
                (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 /
                  (10^30 : ℚ) := (le_div_iff₀ h10).2 hb
            _ = DiskCovering.N16.Lower.Candidate.Input.matrixResidualBound *
                (DiskCovering.N16.Lower.Candidate.IntegerCertificate.scaleNat : ℚ)^2 := by
              norm_num [DiskCovering.N16.Lower.Candidate.Input.matrixResidualBound]
              ring


end IntegerWitnessBridge
end DiskCovering.N16.Lower.Candidate
