module

public import DiskCovering.N16.Lower.Candidate.QuinticMatrixTransport
public import DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries
public import DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixBindingTransport

open DiskCovering.N16.Root

open scoped BigOperators Matrix
open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.QuinticMatrixFastBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
open DiskCovering.N16.Lower.Candidate.QuinticSemantics
open DiskCovering.N16.Lower.Candidate.QuinticCoefficientBinding
open DiskCovering.N16.Lower.Candidate.QuinticMatrixTransport
open DiskCovering.N16.Lower.Candidate.QuinticAnalysisInterface

abbrev BlockIndex := Fin 4368
abbrev ModeIndex := Fin 2278

theorem fastFrequency_binding (m : ModeIndex) (d : Fin 11) :
    fastFrequency m.val (d.val+1) =
      (modes m).frequency ⟨d.val+1, by omega⟩ := by
  rfl

theorem fastBlock_matrixEntry (b : BlockIndex) (i j : Fin 11) :
    (fastBlock b.val)[i.val*11+j.val]! = matrixEntryAt b i j := by
  have hfast := fastBlock_entry_spec b i j
  have hsum :
      (∑ m : ModeIndex,
        fastCoefficient b.val m.val * fastFrequency m.val (i.val+1) *
          fastFrequency m.val (j.val+1)) =
      ∑ m : ModeIndex,
        tableCoefficientAt (indexAt b) (modes m) *
          (modes m).frequency ⟨i.val+1, by omega⟩ *
          (modes m).frequency ⟨j.val+1, by omega⟩ := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [coefficient_binding b m, fastFrequency_binding m i,
      fastFrequency_binding m j]
  rw [hfast]
  unfold matrixEntryAt
  rw [← hsum]

theorem matrixBindingGoal_proved : MatrixBindingGoal := by
  intro b
  ext i j
  rw [coefficientMatrixAt_entry]
  have hnum :
      (∑ m : ModeIndex,
        tableCoefficientAt (indexAt b) (modes m) *
          (modes m).frequency ⟨i.val+1, by omega⟩ *
          (modes m).frequency ⟨j.val+1, by omega⟩) -
        (if i = j then (10000000000000 : Int) else 0) =
      (fastBlock b.val)[i.val*11+j.val]! := by
    simpa [matrixEntryAt] using (fastBlock_matrixEntry b i j).symm
  have hmatrix := DiskCovering.N16.Lower.Candidate.QuinticMatrixEntries.matrixAt_fastBlock b i j
  have hnumR :
      ((∑ m : ModeIndex,
        tableCoefficientAt (indexAt b) (modes m) *
          (modes m).frequency ⟨i.val+1, by omega⟩ *
          (modes m).frequency ⟨j.val+1, by omega⟩ : Int) : ℚ) -
        (if i = j then (10000000000000 : ℚ) else 0) =
      ((fastBlock b.val)[i.val*11+j.val]! : ℚ) := by
    have hc := congrArg (fun z : Int => (z : ℚ)) hnum
    simpa using hc
  rw [hnumR]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hmatrix]
  ring

end DiskCovering.N16.Lower.Candidate.QuinticMatrixBindingTransport
