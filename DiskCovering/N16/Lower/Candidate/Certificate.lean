module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.Graph

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate
open DiskCovering.N16.Lower.Classification (Face)


section

/-! The finite part of the fourth route.

The witness is exact rational data at the dyadic scale used by the external
candidate verifier.  The checker below verifies the data identity, the
candidate graph binding, the positive proposed weights, the inverse residual,
the response rows, and the per-rod response bounds.  It does not contain a
continuous lower-bound premise: the Bernstein/Taylor and strict-convexity
semantic bridge is proved separately in `DiskCovering.N16.Lower.Candidate.Semantics`
and `DiskCovering.N16.Lower.Candidate.Completion`.
-/

structure Certificate where
  bits : Nat
  order : Fin 16 → Fin 16
  faces : Fin 10 → Face
  edges : Candidate.Edge → Fin 38 × Fin 38
  weights : Candidate.Edge → ℚ
  target : ℚ
  inverse : Matrix (Fin 26) (Fin 26) ℚ
  response : Matrix (Fin 26) (Fin 12) ℚ

namespace Certificate

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.Input

def actual : Certificate where
  bits := 120
  order := DiskCovering.N16.Lower.Candidate.Input.centerOrder
  faces := DiskCovering.N16.Lower.Candidate.Input.activeFaces
  edges := DiskCovering.N16.Lower.Candidate.Input.edges
  weights := DiskCovering.N16.Lower.Candidate.Input.proposedWeights
  target := DiskCovering.N16.Lower.Candidate.Input.proposedRadiusSquared
  inverse := DiskCovering.N16.Lower.Candidate.Input.inverseProposal
  response := DiskCovering.N16.Lower.Candidate.Input.responseProposal

def rowSum {m n : Type*} [Fintype n] (M : Matrix m n ℚ) (i : m) : ℚ :=
  ∑ j, M i j

def incident (es : DiskCovering.N16.Lower.Candidate.Edge → Fin 38 × Fin 38)
    (e : DiskCovering.N16.Lower.Candidate.Edge) (v : Fin 38) : Bool :=
  ((es e).1 == v) || ((es e).2 == v)

def joins (es : DiskCovering.N16.Lower.Candidate.Edge → Fin 38 × Fin 38)
    (e : DiskCovering.N16.Lower.Candidate.Edge) (u v : Fin 38) : Bool :=
  (((es e).1 == u) && ((es e).2 == v)) ||
    (((es e).1 == v) && ((es e).2 == u))

def laplacianEntry (es : DiskCovering.N16.Lower.Candidate.Edge → Fin 38 × Fin 38)
    (w : DiskCovering.N16.Lower.Candidate.Edge → ℚ) (u v : Fin 38) : ℚ :=
  if u == v then
    ∑ e, if incident es e u then w e else 0
  else
    -∑ e, if joins es e u v then w e else 0

def freeLaplacian (cert : Certificate) :
    Matrix (Fin 26) (Fin 26) ℚ := fun i j =>
  laplacianEntry cert.edges cert.weights (DiskCovering.N16.Lower.Candidate.freeNode i) (DiskCovering.N16.Lower.Candidate.freeNode j)

def inverseResidual (cert : Certificate)
    (i j : Fin 26) : ℚ :=
  ∑ k, cert.inverse i k * freeLaplacian cert k j -
    if i == j then 1 else 0

def responseAt (cert : Certificate)
    (v : DiskCovering.N16.Lower.Candidate.Node) (j : Fin 12) : ℚ :=
  if h : v.val < 12 then
    if v.val == j.val then 1 else 0
  else
    cert.response ⟨v.val - 12, by omega⟩ j

def responseDifference (cert : Certificate)
    (e : DiskCovering.N16.Lower.Candidate.Edge) (j : Fin 12) : ℚ :=
  responseAt cert ((cert.edges e).1) j -
    responseAt cert ((cert.edges e).2) j

def weightFacts (cert : Certificate) : Prop :=
  (∀ e, 0 < cert.weights e) ∧
  |(∑ e, cert.weights e) - 1| ≤ DiskCovering.N16.Lower.Candidate.Input.epsilon

def targetFacts (cert : Certificate) : Prop :=
  (9/100 : ℚ) < cert.target ∧ cert.target < (1/10 : ℚ)

def inverseFacts (cert : Certificate) : Prop :=
  ∀ i, ∑ j, |inverseResidual cert i j| ≤ DiskCovering.N16.Lower.Candidate.Input.matrixResidualBound

def responseFacts (cert : Certificate) : Prop :=
  ∀ i, rowSum cert.response i = 1 ∧
    ∀ j, (DiskCovering.N16.Lower.Candidate.Input.epsilon : ℚ) < cert.response i j ∧
      cert.response i j < 1 - DiskCovering.N16.Lower.Candidate.Input.epsilon

def rodFacts (cert : Certificate) : Prop :=
  ∀ e, (∑ j, responseDifference cert e j = 0) ∧
    (∑ j, |responseDifference cert e j| ≤ 2)

instance (cert : Certificate) : Decidable (weightFacts cert) := by
  unfold weightFacts
  infer_instance

instance (cert : Certificate) : Decidable (targetFacts cert) := by
  unfold targetFacts
  infer_instance

instance (cert : Certificate) : Decidable (inverseFacts cert) := by
  unfold inverseFacts
  infer_instance

instance (cert : Certificate) : Decidable (responseFacts cert) := by
  unfold responseFacts
  letI : DecidablePred (fun i : Fin 26 =>
      rowSum cert.response i = 1 ∧
        ∀ j : Fin 12, (DiskCovering.N16.Lower.Candidate.Input.epsilon : ℚ) < cert.response i j ∧
          cert.response i j < 1 - DiskCovering.N16.Lower.Candidate.Input.epsilon) := fun i => by
    letI : DecidablePred (fun j : Fin 12 =>
        (DiskCovering.N16.Lower.Candidate.Input.epsilon : ℚ) < cert.response i j ∧
          cert.response i j < 1 - DiskCovering.N16.Lower.Candidate.Input.epsilon) := fun j => by
      infer_instance
    infer_instance
  exact Fintype.decidableForallFintype

instance (cert : Certificate) : Decidable (rodFacts cert) := by
  unfold rodFacts
  infer_instance

def topologyFacts (cert : Certificate) : Prop :=
  (∀ i, cert.order i = DiskCovering.N16.Lower.Candidate.Input.centerOrder i) ∧
  (∀ i, cert.faces i = DiskCovering.N16.Lower.Candidate.Input.activeFaces i) ∧
  (∀ e, cert.edges e = DiskCovering.N16.Lower.Candidate.Input.edges e) ∧
  Classification.Input.caseBoundary Classification.Input.candidateCase = 12 ∧
  Classification.Input.caseFaces Classification.Input.candidateCase = DiskCovering.N16.Lower.Candidate.Input.fullFaces

def witnessFacts (cert : Certificate) : Prop :=
  cert.bits = 120 ∧ topologyFacts cert ∧ weightFacts cert ∧
  targetFacts cert ∧ inverseFacts cert ∧ responseFacts cert ∧ rodFacts cert

instance (cert : Certificate) : Decidable (topologyFacts cert) := by
  unfold topologyFacts
  infer_instance

instance (cert : Certificate) : Decidable (witnessFacts cert) := by
  unfold witnessFacts
  infer_instance

def checkCandidate (cert : Certificate) : Bool :=
  decide (witnessFacts cert)

theorem witnessFacts_of_check {cert : Certificate}
    (h : checkCandidate cert = true) : witnessFacts cert := by
  exact of_decide_eq_true h

def actualCheck : Bool := checkCandidate actual


end Certificate
end
end DiskCovering.N16.Lower.Candidate
