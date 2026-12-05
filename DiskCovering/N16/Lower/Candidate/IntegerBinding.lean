module

public import DiskCovering.N16.Lower.Candidate.Input
meta import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.IntegerInput
meta import DiskCovering.N16.Lower.Candidate.IntegerInput
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate
meta import DiskCovering.Exact.Matrix.FiniteMatrixCertificate

@[expose] public section

namespace DiskCovering.N16
namespace Candidate.IntegerBinding

open Candidate.Input
open Candidate.IntegerInput
open DiskCovering.FiniteMatrixCertificate

def scaleNat : Nat := 2^120

/-! Exact binding lemmas for the accelerated integer input.

The integer tables are not accepted merely because they were generated from a
Rat source.  These theorems identify each scaled table entry with the
corresponding source rational value.  They are kept out of the runtime checker
so that the finite check does not evaluate the large rational literals.
-/

private def rtWeights := compiledBody% Candidate.IntegerInput.weights
private def rtProposedWeights := compiledBody% Candidate.Input.proposedWeights
private def rtInverse := compiledBody% Candidate.IntegerInput.inverse
private def rtInverseProposal := compiledBody% Candidate.Input.inverseProposal
private def rtResponse := compiledBody% Candidate.IntegerInput.response
private def rtResponseProposal := compiledBody% Candidate.Input.responseProposal

theorem scale_eq : scaleNat = 1329227995784915872903807060280344576 := by
  decide +kernel

private def weightsValueCheck : Bool :=
  allFin (fun e : Fin 54 =>
    decide (((rtWeights e : ℚ) / (scaleNat : ℚ)) = rtProposedWeights e))

private theorem weightsValueCheck_true : weightsValueCheck = true := by
  native_decide

theorem weights_value_binding :
    ∀ e : Fin 54,
      ((Candidate.IntegerInput.weights e : ℚ) / (scaleNat : ℚ)) =
        Candidate.Input.proposedWeights e := by
  have h := (allFin_eq_true_iff
    (P := fun e : Fin 54 =>
      ((rtWeights e : ℚ) / (scaleNat : ℚ)) = rtProposedWeights e)).mp
    (by simpa [weightsValueCheck] using weightsValueCheck_true)
  intro e
  exact h e

theorem target_value_binding :
    ((Candidate.IntegerInput.target : ℚ) / (scaleNat : ℚ)) =
      Candidate.Input.proposedRadiusSquared := by
  norm_num [Candidate.IntegerInput.target, Candidate.Input.proposedRadiusSquared,
    scaleNat]

private def inverseValueCheck : Bool :=
  allFin (fun p : Fin 26 × Fin 26 =>
    decide (((rtInverse p.1 p.2 : ℚ) / (scaleNat : ℚ)) = rtInverseProposal p.1 p.2))

private theorem inverseValueCheck_true : inverseValueCheck = true := by
  native_decide

theorem inverse_value_binding :
    ∀ i j : Fin 26,
      ((Candidate.IntegerInput.inverse i j : ℚ) / (scaleNat : ℚ)) =
        Candidate.Input.inverseProposal i j := by
  have h := (allFin_eq_true_iff
    (P := fun p : Fin 26 × Fin 26 =>
      ((rtInverse p.1 p.2 : ℚ) / (scaleNat : ℚ)) = rtInverseProposal p.1 p.2)).mp
    (by simpa [inverseValueCheck] using inverseValueCheck_true)
  intro i j
  exact h (i, j)

private def responseValueCheck : Bool :=
  allFin (fun p : Fin 26 × Fin 12 =>
    decide (((rtResponse p.1 p.2 : ℚ) / (scaleNat : ℚ)) = rtResponseProposal p.1 p.2))

private theorem responseValueCheck_true : responseValueCheck = true := by
  native_decide

theorem response_value_binding :
    ∀ i j,
      ((Candidate.IntegerInput.response i j : ℚ) / (scaleNat : ℚ)) =
        Candidate.Input.responseProposal i j := by
  have h := (allFin_eq_true_iff
    (P := fun p : Fin 26 × Fin 12 =>
      ((rtResponse p.1 p.2 : ℚ) / (scaleNat : ℚ)) = rtResponseProposal p.1 p.2)).mp
    (by simpa [responseValueCheck] using responseValueCheck_true)
  intro i j
  exact h (i, j)

end Candidate.IntegerBinding
end DiskCovering.N16
