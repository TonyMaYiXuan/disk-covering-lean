module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N16.Lower.Candidate.QuinticStateData
meta import DiskCovering.N16.Lower.Candidate.QuinticStateData
public import DiskCovering.N16.Lower.Candidate.QuinticStateDecode
meta import DiskCovering.N16.Lower.Candidate.QuinticStateDecode

@[expose] public section

set_option maxHeartbeats 0

namespace DiskCovering.N16.Candidate.QuinticState

open FiniteMatrixCertificate

def blockCount : Nat := 4368

def actualDecode : Option (Vector Block blockCount) := decode blockCount payload

theorem actualDecode_isSome : actualDecode.isSome = true := by
  native_decide

def actualBlocks : Vector Block blockCount := actualDecode.get actualDecode_isSome

def matrixWord (b : Fin blockCount) (i j : Fin 11) : Int :=
  (actualBlocks.get b).matrixWord i j

def matrixAt (b : Fin blockCount) : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j => (matrixWord b i j : ℚ)

def lowerAt (b : Fin blockCount) : Matrix (Fin 11) (Fin 11) ℚ :=
  (actualBlocks.get b).state.lower

def pivotsAt (b : Fin blockCount) : Fin 11 → ℚ :=
  (actualBlocks.get b).state.pivots

def stateAt (b : Fin blockCount) : RationalLDL.State 11 where
  lower := lowerAt b
  pivots := pivotsAt b

def blockCheck (b : Fin blockCount) : Bool :=
  RationalLDL.checkState (matrixAt b) (stateAt b)

theorem firstBlockCheck_true : blockCheck ⟨0, by decide⟩ = true := by
  native_decide

def allBlockChecks : Bool := allFin (fun b : Fin blockCount => blockCheck b)

theorem allBlockChecks_true : allBlockChecks = true := by
  native_decide

end DiskCovering.N16.Candidate.QuinticState
