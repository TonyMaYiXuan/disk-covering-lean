module

public import DiskCovering.N11.Lower.Classification.CensusExitDecode

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering
open DiskCovering.N11
open DiskCovering.N11.Classification
open DiskCovering.N11.Frontier11
open DiskCovering.N11.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terminal92_prepare11 {ρ : ℝ}
    (input : WeakCensus11.WeakCensusRodInput11 ρ)
    (fuel : ℕ) (s : MaskState)
    (hc : Compatible11 input fuel s)
    (hfamily : input.data.boundaryCount = 9 ∧ input.data.interiorCount = 2)
    (hsupport : selectedSupport11 input s)
    (hfrontier : s.frontier = 0)
    (hvertices : s.vertices = 2 ^ 11 - 1)
    (haccept : acceptMask 9 2 actualCensus11.rows92 decodedBuckets92 s.selected = true)
    :
    ∃ (i : ℕ) (row : CensusState11) (θ : ResidualGeometry.Angle) (z : ℕ → Point),
      actualCensus11.rows92[i]? = some row ∧
      ResidualGeometry.Realization (rowCaseData11 row) θ z ρ := by
  obtain ⟨i, row, shift, reflect, swap, hrow, hfaces, hB, hI,
      hshape, hshift, htransport⟩ := terminalDecode11 input fuel s hc hfamily
      (Or.inl rfl) hsupport hfrontier hvertices actualCensus11.rows92
      decodedBuckets92 haccept
      (fun i row hrow => row92TransportCheck11_of_get i row hrow)
  obtain ⟨θr, zr, hrealr⟩ := rowRealizationFromCode11 input row shift reflect swap
    hB hI hfaces hshape hshift htransport
  exact ⟨i, row, θr, zr, hrow, hrealr⟩

end
end DiskCovering.N11.ProofTasks
