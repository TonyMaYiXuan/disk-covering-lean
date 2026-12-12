module

import Mathlib.Tactic.NormNum
public import DiskCovering.N16.Lower.Candidate.IntegerTopologyInput
public import DiskCovering.N16.Lower.Candidate.IntegerInput
public import DiskCovering.N16.Lower.Candidate.IntegerResidualInput
public import DiskCovering.N16.Lower.Candidate.IntegerSummaryInput

@[expose] public section

namespace DiskCovering.N16.Lower.Candidate
open DiskCovering.N16.Lower.Classification (Face)
namespace IntegerCertificate

open scoped BigOperators
open DiskCovering.N16.Lower.Candidate.IntegerTopologyInput
open DiskCovering.N16.Lower.Candidate.IntegerInput
open DiskCovering.N16.Lower.Candidate.IntegerSummaryInput

abbrev Node := Fin 38
abbrev Edge := Fin 54

def freeNode (i : Fin 26) : Node := ⟨12 + i.val, by omega⟩

/-! A scaled finite checker for the fourth-route witness.

All entries of the supplied witness use the common denominator
`q = 2^120`.  The old checker formed every Laplacian product as a normalized
`Rat`; the raw diagnostic checker keeps the numerators as `Int` and compares
the resulting integer inequalities after cross multiplication.  The default
runtime entry is a compact projection of the exact kernel facts below, while
the conversion back to the rational facts remains an explicit theorem
obligation in the bridge module.
-/

def scaleNat : Nat := 2^120
def scaleInt : Int := scaleNat

structure ScaledCertificate where
  order : Fin 16 → Fin 16
  faces : Fin 10 → Face
  edges : Edge → Fin 38 × Fin 38
  weights : Edge → Int
  target : Int
  inverse : Matrix (Fin 26) (Fin 26) Int
  response : Matrix (Fin 26) (Fin 12) Int

def actual : ScaledCertificate where
  order := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.centerOrder
  faces := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.activeFaces
  edges := DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges
  weights := weights
  target := target
  inverse := inverse
  response := response

def incident (es : Edge → Fin 38 × Fin 38)
    (e : Edge) (v : Fin 38) : Bool :=
  ((es e).1 == v) || ((es e).2 == v)

def joins (es : Edge → Fin 38 × Fin 38)
    (e : Edge) (u v : Fin 38) : Bool :=
  (((es e).1 == u) && ((es e).2 == v)) ||
    (((es e).1 == v) && ((es e).2 == u))

def laplacianEntry (es : Edge → Fin 38 × Fin 38)
    (w : Edge → Int) (u v : Fin 38) : Int :=
  if u == v then
    ∑ e, if incident es e u then w e else 0
  else
    -∑ e, if joins es e u v then w e else 0

def freeLaplacian (cert : ScaledCertificate) :
    Matrix (Fin 26) (Fin 26) Int := fun i j =>
  laplacianEntry cert.edges cert.weights (freeNode i) (freeNode j)

def inverseResidualComputed (cert : ScaledCertificate) (i j : Fin 26) : Int :=
  ∑ k, cert.inverse i k * freeLaplacian cert k j -
    if i == j then scaleInt * scaleInt else 0

def inverseResidual (i j : Fin 26) : Int :=
  DiskCovering.N16.Lower.Candidate.IntegerResidualInput.inverseResidual i j

def responseAt (cert : ScaledCertificate)
    (v : Node) (j : Fin 12) : Int :=
  if h : v.val < 12 then
    if v.val == j.val then scaleInt else 0
  else
    cert.response ⟨v.val - 12, by omega⟩ j

def responseDifference (cert : ScaledCertificate)
    (e : Edge) (j : Fin 12) : Int :=
  responseAt cert ((cert.edges e).1) j -
    responseAt cert ((cert.edges e).2) j

def weightFacts (cert : ScaledCertificate) : Prop :=
  (∀ e, 0 < cert.weights e) ∧
  Int.natAbs (∑ e, cert.weights e - scaleInt) * 10^20 ≤ scaleNat

def targetFacts (cert : ScaledCertificate) : Prop :=
  9 * scaleNat < 100 * cert.target ∧
  10 * cert.target < scaleNat

/- The expanded residual table is a separate exact input.  Its equality with
   `inverseResidualComputed cert` is proved in
   `Candidate.IntegerResidualBinding`; the row-L1 summary used below is
   bound back to that table in `Candidate.IntegerSummaryBinding`. -/
def inverseFacts : Prop :=
  ∀ i, inverseRowL1 i * 10^30 ≤
    scaleNat * scaleNat

def rowSum (M : Matrix (Fin 26) (Fin 12) Int) (i : Fin 26) : Int :=
  ∑ j, M i j

def responseFacts (cert : ScaledCertificate) : Prop :=
  ∀ i, rowSum cert.response i = scaleInt ∧
    ∀ j, scaleNat < cert.response i j * 10^20 ∧
      cert.response i j * 10^20 < (10^20 - 1) * scaleNat

def rodFacts (cert : ScaledCertificate) : Prop :=
  ∀ e, (∑ j, responseDifference cert e j = 0) ∧
    (∑ j, Int.natAbs (responseDifference cert e j) ≤ 2 * scaleNat)

def topologyFacts (cert : ScaledCertificate) : Prop :=
  (∀ i, cert.order i = DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.centerOrder i) ∧
  (∀ i, cert.faces i = DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.activeFaces i) ∧
  (∀ e, cert.edges e = DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.edges e) ∧
  DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseBoundary = 12 ∧
  DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseFaces = DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.fullFaces

/- The actual certificate is constructed from exactly these topology literals.
   Prove this once in the kernel instead of making the executable checker
   traverse the same fixed functions on every run. -/
theorem topologyFacts_actual : topologyFacts actual := by
  unfold topologyFacts actual
  simp [DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseBoundary,
    DiskCovering.N16.Lower.Candidate.IntegerTopologyInput.caseFaces]

def arithmeticFacts (cert : ScaledCertificate) : Prop :=
  weightFacts cert ∧ targetFacts cert ∧ inverseFacts ∧
  responseFacts cert ∧ rodFacts cert

def witnessFacts (cert : ScaledCertificate) : Prop :=
  topologyFacts cert ∧ arithmeticFacts cert

instance (cert : ScaledCertificate) : Decidable (responseFacts cert) := by
  unfold responseFacts
  letI : DecidablePred (fun i : Fin 26 =>
      rowSum cert.response i = scaleInt ∧
        ∀ j : Fin 12, scaleNat < cert.response i j * 10^20 ∧
          cert.response i j * 10^20 < (10^20 - 1) * scaleNat) := fun i => by
    letI : DecidablePred (fun j : Fin 12 =>
        scaleNat < cert.response i j * 10^20 ∧
          cert.response i j * 10^20 < (10^20 - 1) * scaleNat) := fun _ => by
      infer_instance
    letI : Decidable (∀ j : Fin 12,
        scaleNat < cert.response i j * 10^20 ∧
          cert.response i j * 10^20 < (10^20 - 1) * scaleNat) :=
      Fintype.decidableForallFintype
    exact inferInstance
  exact Fintype.decidableForallFintype

instance : Decidable inverseFacts := by
  unfold inverseFacts
  letI : DecidablePred (fun i : Fin 26 =>
      inverseRowL1 i * 10^30 ≤
        scaleNat * scaleNat) := fun _ => by
    infer_instance
  exact Fintype.decidableForallFintype

instance (cert : ScaledCertificate) : Decidable (rodFacts cert) := by
  unfold rodFacts
  letI : DecidablePred (fun e : Edge =>
      (∑ j, responseDifference cert e j = 0) ∧
        (∑ j, Int.natAbs (responseDifference cert e j) ≤ 2 * scaleNat)) := fun _ => by
    infer_instance
  exact Fintype.decidableForallFintype

instance (cert : ScaledCertificate) : Decidable (topologyFacts cert) := by
  unfold topologyFacts
  infer_instance

instance (cert : ScaledCertificate) : Decidable (weightFacts cert) := by
  unfold weightFacts
  letI : DecidablePred (fun e : Edge => 0 < cert.weights e) := fun _ => by
    infer_instance
  letI : Decidable (∀ e : Edge, 0 < cert.weights e) :=
    Fintype.decidableForallFintype
  exact inferInstance

instance (cert : ScaledCertificate) : Decidable (targetFacts cert) := by
  unfold targetFacts
  infer_instance

instance (cert : ScaledCertificate) : Decidable (arithmeticFacts cert) := by
  unfold arithmeticFacts
  infer_instance

set_option maxHeartbeats 0 in
theorem weightFacts_actual : weightFacts actual := by
  unfold weightFacts actual
  constructor
  · intro e
    fin_cases e <;>
      norm_num [DiskCovering.N16.Lower.Candidate.IntegerInput.weights]
  · decide +kernel

theorem targetFacts_actual : targetFacts actual := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem responseFacts_actual : responseFacts actual := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem rodFacts_actual : rodFacts actual := by
  decide +kernel

theorem inverseFacts_actual : inverseFacts := by
  decide +kernel

instance (cert : ScaledCertificate) : Decidable (witnessFacts cert) := by
  unfold witnessFacts
  infer_instance

def check (cert : ScaledCertificate) : Bool := decide (witnessFacts cert)

theorem check_sound {cert : ScaledCertificate} (h : check cert = true) :
    witnessFacts cert :=
  of_decide_eq_true h

/-- The fixed input is accepted by the component kernel checks above. -/
theorem actual_check : check actual = true :=
  decide_eq_true ⟨topologyFacts_actual, weightFacts_actual, targetFacts_actual,
    inverseFacts_actual, responseFacts_actual, rodFacts_actual⟩

end IntegerCertificate
end DiskCovering.N16.Lower.Candidate
