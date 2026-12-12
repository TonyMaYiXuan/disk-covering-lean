module

public import DiskCovering.N11.Lower.Classification.CensusTerminal

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry
open Residual.ResidualSemantics11

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decodedBuckets92 : Array (List (ℕ × ℕ)) :=
  (Frontier.Frontier11.BucketCodec.decodeTable Frontier.Frontier11.buckets92).getD #[]

def decodedBuckets101 : Array (List (ℕ × ℕ)) :=
  (Frontier.Frontier11.BucketCodec.decodeTable Frontier.Frontier11.buckets101).getD #[]

theorem orderedFace_sorted11 {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    orderedFace a b c = (a, b, c) := by
  have hac : a ≤ c := le_trans hab.le hbc.le
  have hsorted : List.Pairwise (· ≤ ·) [a, b, c] := by
    simp [hab.le, hbc.le, hac]
  simp only [orderedFace, List.mergeSort_eq_self (r := (· ≤ ·)) hsorted]
  rfl

theorem actualFaces_sorted11 (k : Fin 54) :
    ∀ f ∈ (Residual.ResidualGeometry.actualCases k).faces,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
  fin_cases k <;> decide +kernel

theorem candidateFaces_sorted11 :
    ∀ f ∈ Residual.ResidualGeometry.candidateCase.faces,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
  decide +kernel

theorem orderedFaces_self11 (fs : List Face)
    (hvalid : ∀ f ∈ fs, f.1 < f.2.1 ∧ f.2.1 < f.2.2) :
    fs.map (fun f => orderedFace f.1 f.2.1 f.2.2) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf := hvalid f (by simp)
    simp only [List.map_cons]
    rw [orderedFace_sorted11 hf.1 hf.2]
    congr 1
    apply ih
    intro g hg
    exact hvalid g (by simp [hg])

theorem actualFaces_canonical11 (k : Fin 54) :
    (Residual.ResidualGeometry.actualCases k).faces.map
      (fun f => orderedFace f.1 f.2.1 f.2.2) =
      (Residual.ResidualGeometry.actualCases k).faces := by
  apply orderedFaces_self11
  exact actualFaces_sorted11 k

theorem candidateFaces_canonical11 :
    Residual.ResidualGeometry.candidateCase.faces.map
      (fun f => orderedFace f.1 f.2.1 f.2.2) =
      Residual.ResidualGeometry.candidateCase.faces := by
  apply orderedFaces_self11
  exact candidateFaces_sorted11


theorem realization_rewrite11 {c d : Residual.ResidualGeometry.CaseData}
    {θ : Residual.ResidualGeometry.Angle} {z : ℕ → Point} {ρ : ℝ}
    (hB : c.boundaryCount = d.boundaryCount)
    (hI : c.interiorCount = d.interiorCount)
    (hfaces : c.faces = d.faces)
    (hreal : Residual.ResidualGeometry.Realization c θ z ρ) :
    Residual.ResidualGeometry.Realization d θ z ρ := by
  simpa [Residual.ResidualGeometry.Realization, Residual.ResidualGeometry.OrderedDomain,
    Residual.ResidualGeometry.gap, Residual.ResidualGeometry.completeEdges, hB, hI, hfaces] using hreal

theorem rowRealizationFromCode11 {ρ : ℝ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (row : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (hB : input.data.boundaryCount = row.boundaryCount)
    (hI : input.data.interiorCount = row.interiorCount)
    (hfaces : input.data.faces = transformedFaces11 row shift reflect swap)
    (hshape : row.boundaryCount = 9 ∨ row.boundaryCount = 10)
    (hshift : shift < row.boundaryCount)
    (htransport : edgeTransportCheck11 row shift reflect swap = true) :
    ∃ (θ : Residual.ResidualGeometry.Angle) (z : ℕ → Point),
      Residual.ResidualGeometry.Realization (rowCaseData11 row) θ z ρ := by
  exact realization_transport11 input row shift reflect swap hB hI hfaces
    hshape hshift htransport

end
end DiskCovering.N11.Lower.Classification.ProofTasks
