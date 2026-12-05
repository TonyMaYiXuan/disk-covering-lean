module

public import DiskCovering.N20.Lower.Candidate.Block000
public import DiskCovering.Exact.Interval.IntervalArithmetic

meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.N20.Lower.Candidate.Block000

@[expose] public section

namespace DiskCovering.N20.IsolationData

open Candidate.Block000

def congruenceEntries : Array Int := Candidate.Block000.congruence.decode.getD #[]
def leftEntries : Array Int := Candidate.Block000.left.decode.getD #[]

theorem entries_check :
    Candidate.Block000.congruence.decode = some congruenceEntries ∧ congruenceEntries.size = 10404 ∧
    Candidate.Block000.left.decode = some leftEntries ∧ leftEntries.size = 20808 := by
  native_decide

def congruence (i j : Fin 102) : ℚ :=
  let index := 102*i.val + j.val
  (congruenceEntries[index]'(by rw [entries_check.2.1]; dsimp [index]; omega) : ℚ) / 10^12

def leftBounds (i j : Fin 102) : Interval.Bounds :=
  let k := 2*(102*i.val+j.val)
  ⟨(leftEntries[k]'(by rw [entries_check.2.2.2]; dsimp [k]; omega) : ℚ) / 10^28,
   (leftEntries[k+1]'(by rw [entries_check.2.2.2]; dsimp [k]; omega) : ℚ) / 10^28⟩

attribute [irreducible] congruenceEntries leftEntries

end DiskCovering.N20.IsolationData
