module

public import DiskCovering.N20.Lower.Candidate.CongruenceData
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N20.Lower.Candidate.CongruenceData
meta import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N20.Lower.Candidate.IsolationData

open DiskCovering.N20.Lower.Candidate.CongruenceData

def congruenceEntries : Array Int := congruence.decode.getD #[]
def leftEntries : Array Int := left.decode.getD #[]

theorem entries_check :
    congruence.decode = some congruenceEntries ∧ congruenceEntries.size = 10404 ∧
    left.decode = some leftEntries ∧ leftEntries.size = 20808 := by
  native_decide

def congruence (i j : Fin 102) : ℚ :=
  let index := 102*i.val + j.val
  (congruenceEntries[index]'(by rw [entries_check.2.1]; dsimp [index]; omega) : ℚ) / 10^12

def leftBounds (i j : Fin 102) : Exact.Interval.Bounds :=
  let k := 2*(102*i.val+j.val)
  ⟨(leftEntries[k]'(by rw [entries_check.2.2.2]; dsimp [k]; omega) : ℚ) / 10^28,
   (leftEntries[k+1]'(by rw [entries_check.2.2.2]; dsimp [k]; omega) : ℚ) / 10^28⟩

attribute [irreducible] congruenceEntries leftEntries

end DiskCovering.N20.Lower.Candidate.IsolationData
