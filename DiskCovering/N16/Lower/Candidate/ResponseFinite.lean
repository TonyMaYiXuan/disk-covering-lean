module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N16.Lower.Candidate.IntegerCertificate
meta import DiskCovering.N16.Lower.Candidate.IntegerCertificate

@[expose] public section

/-! The two missing finite response bounds, at the original dyadic scale.
No real inverse, root, or continuous geometry is evaluated by this checker.
Fast input functions are obtained from the original declarations, not copied. -/

namespace DiskCovering.N16.Lower.Candidate.ResponseFinite

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.IntegerCertificate

def runtimeWeights := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerInput.weights
def runtimeInverse := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerInput.inverse
def runtimeResponse := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerInput.response
def runtimeEdges := compiledBody% DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges

def runtimeActual : ScaledCertificate where
  order := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.centerOrder
  faces := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.activeFaces
  edges := runtimeEdges
  weights := runtimeWeights
  target := DiskCovering.N16.Lower.Candidate.IntegerInput.target
  inverse := runtimeInverse
  response := runtimeResponse

theorem runtimeActual_eq : runtimeActual = actual := rfl

def boundaryBlock (cert : ScaledCertificate) : Matrix (Fin 26) (Fin 12) Int :=
  fun i j => laplacianEntry cert.edges cert.weights (freeNode i) ⟨j.val, by omega⟩

def responseResidual (cert : ScaledCertificate) (i : Fin 26) (j : Fin 12) : Int :=
  (∑ k, freeLaplacian cert i k * cert.response k j) +
    scaleInt * boundaryBlock cert i j

def Facts (cert : ScaledCertificate) : Prop :=
  (∀ i, (∑ j, Int.natAbs (cert.inverse i j)) ≤ 200 * scaleNat) ∧
  (∀ i, (∑ j, Int.natAbs (responseResidual cert i j)) * 10^30 ≤ scaleNat^2)

instance (cert : ScaledCertificate) : Decidable (Facts cert) := by
  unfold Facts
  infer_instance

def check (cert : ScaledCertificate) : Bool := decide (Facts cert)

theorem facts_of_check {cert : ScaledCertificate} (h : check cert = true) : Facts cert :=
  of_decide_eq_true h

theorem actual_check : check runtimeActual = true := by
  native_decide

theorem facts_actual : Facts actual := by
  have h := facts_of_check actual_check
  rw [runtimeActual_eq] at h
  exact h

end DiskCovering.N16.Lower.Candidate.ResponseFinite
