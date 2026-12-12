module

public import DiskCovering.N21.Lower.Residual.B13SeparatorData
public import DiskCovering.N21.Lower.Residual.B13EarData
public import DiskCovering.N21.Lower.Residual.B14K7Data

@[expose] public section
namespace DiskCovering.N21.Lower.Classification.GuardWords.Data

/-- Rebuild the cheap inverse from the unique original code array.
The result is an untrusted proposal; GuardWords.check verifies every
admissible original code, range and recovered row inside Lean. -/
def inverse (size : Nat) (codes : Array Nat) : Array Nat :=
  (codes.foldl (fun (state : Nat × Array Nat) code =>
    (state.1 + 1, state.2.setIfInBounds code state.1))
    (0, Array.replicate size 0)).2

def separatorIndex : Array ℕ := inverse 65536 Residual.B13SeparatorData.wordCodes

def earIndex : Array ℕ := inverse 16384 Residual.B13EarData.codes

def b14sevenIndex : Array ℕ := inverse 78125 Residual.B14K7Data.wordCodes

end DiskCovering.N21.Lower.Classification.GuardWords.Data
