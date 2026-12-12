module

public import DiskCovering.N11.Lower.Classification.CensusExitBridge

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open DiskCovering.N11.Lower.Classification.Frontier11 Frontier.Frontier11
open Residual.ResidualGeometry

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminalDecode11 {ρ : ℝ} {B I : ℕ}
    (input : DiskCovering.N11.Lower.Classification.WeakCensus11.WeakCensusRodInput11 ρ)
    (fuel : ℕ) (s : MaskState)
    (hc : Compatible11 input fuel s)
    (hfamily : input.data.boundaryCount = B ∧ input.data.interiorCount = I)
    (hBfamily : B = 9 ∨ B = 10)
    (hsupport : selectedSupport11 input s)
    (hfrontier : s.frontier = 0)
    (_hvertices : s.vertices = 2 ^ 11 - 1)
    (rows : Array CensusState11) (buckets : Array (List (ℕ × ℕ)))
    (haccept : acceptMask B I rows buckets s.selected = true)
    (hrowTransport : ∀ (i : ℕ) (row : CensusState11),
      rows[i]? = some row → rowTransportCheck11 row = true) :
    ∃ (i : ℕ) (row : CensusState11) (shift : ℕ) (reflect swap : Bool),
      rows[i]? = some row ∧
      input.data.faces = transformedFaces11 row shift reflect swap ∧
      input.data.boundaryCount = row.boundaryCount ∧
      input.data.interiorCount = row.interiorCount ∧
      (row.boundaryCount = 9 ∨ row.boundaryCount = 10) ∧
      shift < row.boundaryCount ∧
      edgeTransportCheck11 row shift reflect swap = true := by
  have hfull := selected_eq_of_frontier_zero11 input s hc.frontier hfrontier
    hc.selected_subset
  have hdecode := selected_decode_eq_input11 input s hsupport hfull
  obtain ⟨code, _, _, hbound⟩ := acceptMask_true_unpack B I rows buckets s.selected haccept
  obtain ⟨row, hrow, hrowB, hrowI, hshift, htransform⟩ :=
    boundCodeCheck_true_unpack B I rows s.selected code.2 hbound
  let shift : ℕ := (code.2 % 64) / 4
  let reflect : Bool := (code.2 / 2) % 2 == 1
  let swap : Bool := code.2 % 2 == 1
  have hshift' : shift < row.boundaryCount := by simpa [shift, hrowB] using hshift
  have hfaces : input.data.faces = transformedFaces11 row shift reflect swap := by
    have ht : (transformState row shift reflect swap).faces = input.data.faces := by
      simpa [hdecode] using htransform
    symm
    change canonicalFaces (row.faces.map (mapFace11 row shift reflect swap)) =
      input.data.faces at ht
    exact ht
  have hB : input.data.boundaryCount = row.boundaryCount := by
    exact hfamily.1.trans hrowB.symm
  have hI : input.data.interiorCount = row.interiorCount := by
    exact hfamily.2.trans hrowI.symm
  have hshape : row.boundaryCount = 9 ∨ row.boundaryCount = 10 := by
    rcases hBfamily with rfl | rfl <;> omega
  have hrowTrans := hrowTransport (code.2 / 64) row hrow
  have hshiftAll :
      (edgeTransportCheck11 row shift false false = true ∧
        edgeTransportCheck11 row shift false true = true) ∧
      edgeTransportCheck11 row shift true false = true ∧
        edgeTransportCheck11 row shift true true = true := by
    have hall : ∀ x < row.boundaryCount,
        (edgeTransportCheck11 row x false false = true ∧
          edgeTransportCheck11 row x false true = true) ∧
        edgeTransportCheck11 row x true false = true ∧
          edgeTransportCheck11 row x true true = true := by
      simpa [rowTransportCheck11] using hrowTrans
    exact hall shift hshift'
  have htransport : edgeTransportCheck11 row shift reflect swap = true := by
    cases reflect <;> cases swap
    · exact hshiftAll.1.1
    · exact hshiftAll.1.2
    · exact hshiftAll.2.1
    · exact hshiftAll.2.2
  exact ⟨code.2 / 64, row, shift, reflect, swap, hrow, hfaces, hB, hI,
    hshape, hshift', htransport⟩

end
end DiskCovering.N11.Lower.Classification.ProofTasks
