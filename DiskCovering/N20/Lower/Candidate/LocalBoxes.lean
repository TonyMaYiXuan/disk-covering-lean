module

public import DiskCovering.N20.Lower.Candidate.Block000
public import DiskCovering.Exact.Interval.IntervalArithmetic

meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.N20.Lower.Candidate.Block000

@[expose] public section

namespace DiskCovering.N20.LocalBoxes

def nodeEntries : Array Int := Candidate.Block000.nodes.decode.getD #[]
def endpointEntries : Array Int := Candidate.Block000.endpoints.decode.getD #[]
def nodeIds : Array Nat := nodeEntries.map Int.toNat

theorem entries_check :
    Candidate.Block000.nodes.decode = some nodeEntries ∧ nodeEntries.size = 102 ∧
    Candidate.Block000.endpoints.decode = some endpointEntries ∧ endpointEntries.size = 4896 := by
  native_decide

theorem nodeIds_size : nodeIds.size = 102 := by simp [nodeIds, entries_check.2.1]

def endpoint (k : Fin 102) (a : Fin 12) (side : Fin 2) : ℚ :=
  let i := 4*(12*k.val + a.val) + 2*side.val
  let numerator := endpointEntries[i]'(by rw [entries_check.2.2.2]; dsimp [i]; omega)
  let denominator := endpointEntries[i+1]'(by rw [entries_check.2.2.2]; dsimp [i]; omega)
  (numerator : ℚ) / (denominator : ℚ)

def angle (k : Fin 102) (a : Fin 12) : Interval.Bounds := ⟨endpoint k a 0, endpoint k a 1⟩

attribute [irreducible] nodeEntries endpointEntries

end DiskCovering.N20.LocalBoxes
