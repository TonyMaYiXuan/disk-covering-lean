module

public import DiskCovering.N11.Lower.Classification.CensusFarkasBridge

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.ProofTasks
open Root (upper)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Classification.CensusData CensusData.Rows92 CensusData.Rows101 CensusData.FarkasRows92 CensusData.FarkasRows101
open Residual.ResidualGeometry

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checkFarkasForState_unpack11
    (r : FarkasRow11) (row : CensusState11)
    (hcheck : checkFarkasForState r row = true) :
    r.boundaryCount = row.boundaryCount ∧
      checkFarkasDimensions r = true ∧
      checkFarkasArithmetic r = true ∧
      distanceMatrixCheck row r = true := by
  unfold checkFarkasForState at hcheck
  have h := of_decide_eq_true hcheck
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

theorem eliminateFarkas92 {ρ : ℝ} {θ : Residual.ResidualGeometry.Angle}
    {z : ℕ → Point}
    (row : CensusState11) (r : FarkasRow11)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas92
      (graphAnchorDistanceMatrix row) = some r)
    (hcheck : checkFarkasForState r row = true)
    (hshape : checkShape (rowCaseData11 row) = true)
    (hreal : Residual.ResidualGeometry.Realization (rowCaseData11 row) θ z ρ)
    (hupper : ρ ≤ upper) : False := by
  obtain ⟨hB, hdim, harith, hdistance⟩ :=
    checkFarkasForState_unpack11 r row hcheck
  have hactive := lookupFarkas92_activeSpec11
    (graphAnchorDistanceMatrix row) r hdim hlookup
  have hBr : r.boundaryCount = 9 ∨ r.boundaryCount = 10 := by
    simp only [checkFarkasDimensions, Bool.and_eq_true, decide_eq_true_eq] at hdim
    exact hdim.1.1.1.1
  have hgap := farkasGapAssumptions_of_realization11
    (r := r) (s := row) (θ := θ) (z := z) (ρ := ρ)
    hB hshape hreal hupper hdim hdistance hactive
  exact farkas_gap_excludes r ⟨hdim, harith⟩ (by rcases hBr with h9 | h10 <;> omega) _ hgap

theorem eliminateFarkas101 {ρ : ℝ} {θ : Residual.ResidualGeometry.Angle}
    {z : ℕ → Point}
    (row : CensusState11) (r : FarkasRow11)
    (hlookup : lookupFarkasByDistance actualCensus11.farkas101
      (graphAnchorDistanceMatrix row) = some r)
    (hcheck : checkFarkasForState r row = true)
    (hshape : checkShape (rowCaseData11 row) = true)
    (hreal : Residual.ResidualGeometry.Realization (rowCaseData11 row) θ z ρ)
    (hupper : ρ ≤ upper) : False := by
  obtain ⟨hB, hdim, harith, hdistance⟩ :=
    checkFarkasForState_unpack11 r row hcheck
  have hactive := lookupFarkas101_activeSpec11
    (graphAnchorDistanceMatrix row) r hdim hlookup
  have hBr : r.boundaryCount = 9 ∨ r.boundaryCount = 10 := by
    simp only [checkFarkasDimensions, Bool.and_eq_true, decide_eq_true_eq] at hdim
    exact hdim.1.1.1.1
  have hgap := farkasGapAssumptions_of_realization11
    (r := r) (s := row) (θ := θ) (z := z) (ρ := ρ)
    hB hshape hreal hupper hdim hdistance hactive
  exact farkas_gap_excludes r ⟨hdim, harith⟩ (by rcases hBr with h9 | h10 <;> omega) _ hgap

end
end DiskCovering.N11.Lower.Classification.ProofTasks
