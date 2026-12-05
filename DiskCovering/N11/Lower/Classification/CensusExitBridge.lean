module

public import DiskCovering.N11.Lower.Classification.CensusTerminal

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering
open DiskCovering.N11
open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11
open DiskCovering.N11.ResidualGeometry
open DiskCovering.N11.ResidualSemantics11

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decodedBuckets92 : Array (List (ℕ × ℕ)) :=
  (BucketCodec.decodeTable Frontier11.buckets92).getD #[]

def decodedBuckets101 : Array (List (ℕ × ℕ)) :=
  (BucketCodec.decodeTable Frontier11.buckets101).getD #[]

theorem orderedFace_sorted11 {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    orderedFace a b c = (a, b, c) := by
  have hac : a ≤ c := le_trans hab.le hbc.le
  have hsorted : List.Pairwise (· ≤ ·) [a, b, c] := by
    simp [hab.le, hbc.le, hac]
  simp only [orderedFace, List.mergeSort_eq_self (r := (· ≤ ·)) hsorted]
  rfl

theorem actualFaces_sorted11 (k : Fin 54) :
    ∀ f ∈ (ResidualGeometry.actualCases k).faces,
      f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
  fin_cases k <;> decide +kernel

theorem candidateFaces_sorted11 :
    ∀ f ∈ ResidualGeometry.candidateCase.faces,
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
    (ResidualGeometry.actualCases k).faces.map
      (fun f => orderedFace f.1 f.2.1 f.2.2) =
      (ResidualGeometry.actualCases k).faces := by
  apply orderedFaces_self11
  exact actualFaces_sorted11 k

theorem candidateFaces_canonical11 :
    ResidualGeometry.candidateCase.faces.map
      (fun f => orderedFace f.1 f.2.1 f.2.2) =
      ResidualGeometry.candidateCase.faces := by
  apply orderedFaces_self11
  exact candidateFaces_sorted11


theorem realization_rewrite11 {c d : ResidualGeometry.CaseData}
    {θ : ResidualGeometry.Angle} {z : ℕ → Point} {ρ : ℝ}
    (hB : c.boundaryCount = d.boundaryCount)
    (hI : c.interiorCount = d.interiorCount)
    (hfaces : c.faces = d.faces)
    (hreal : ResidualGeometry.Realization c θ z ρ) :
    ResidualGeometry.Realization d θ z ρ := by
  simpa [ResidualGeometry.Realization, ResidualGeometry.OrderedDomain,
    ResidualGeometry.gap, ResidualGeometry.completeEdges, hB, hI, hfaces] using hreal

theorem rowRealizationFromCode11 {ρ : ℝ}
    (input : WeakCensus11.WeakCensusRodInput11 ρ)
    (row : CensusState11) (shift : ℕ) (reflect swap : Bool)
    (hB : input.data.boundaryCount = row.boundaryCount)
    (hI : input.data.interiorCount = row.interiorCount)
    (hfaces : input.data.faces = transformedFaces11 row shift reflect swap)
    (hshape : row.boundaryCount = 9 ∨ row.boundaryCount = 10)
    (hshift : shift < row.boundaryCount)
    (htransport : edgeTransportCheck11 row shift reflect swap = true) :
    ∃ (θ : ResidualGeometry.Angle) (z : ℕ → Point),
      ResidualGeometry.Realization (rowCaseData11 row) θ z ρ := by
  exact realization_transport11 input row shift reflect swap hB hI hfaces
    hshape hshift htransport

end
end DiskCovering.N11.ProofTasks
