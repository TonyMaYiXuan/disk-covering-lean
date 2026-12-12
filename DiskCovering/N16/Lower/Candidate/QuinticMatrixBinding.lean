module

public import DiskCovering.N16.Lower.Candidate.QuinticData
meta import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.N16.Lower.Candidate.MaterializedBlock
meta import DiskCovering.N16.Lower.Candidate.MaterializedBlock

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding

open DiskCovering.N16.Lower.Candidate.QuinticData
open DiskCovering.N16.Lower.Candidate.Materialized
open Exact.Matrix.FiniteMatrixCertificate
open scoped BigOperators Matrix

def maskCount (mask : Nat) (row : Fin 5 → Nat) : Nat :=
  (List.finRange 5).foldl (fun total k =>
    total + if (mask / 2^(row k)) % 2 = 1 then 1 else 0) 0

def zeroIndex (_ : Fin 5) : Nat := 0

def tableCoefficient (m : Mode) : Int :=
  let p := Fin.ofNat 6 (maskCount m.positive zeroIndex)
  let q := Fin.ofNat 6 (maskCount m.negative zeroIndex)
  m.u * cosTable m.radius p q +
    m.v * sinTable m.radius p q - m.remainder * tableScale

def tableCoefficientAt (row : Fin 5 → Nat) (m : Mode) : Int :=
  let p := Fin.ofNat 6 (maskCount m.positive row)
  let q := Fin.ofNat 6 (maskCount m.negative row)
  m.u * cosTable m.radius p q +
    m.v * sinTable m.radius p q - m.remainder * tableScale

def entry (m : Mode) (i j : Fin 11) : Int :=
  tableCoefficient m * m.frequency ⟨i.val + 1, by omega⟩ *
    m.frequency ⟨j.val + 1, by omega⟩

def matrixEntry (i j : Fin 11) : Int :=
  (∑ m : Fin 2278, entry (modes m) i j) -
    if i = j then 10000000000000 else 0

def matrixEntryAt (b : Fin 4368) (i j : Fin 11) : Int :=
  (∑ m : Fin 2278,
      tableCoefficientAt (indexAt b) (modes m) *
        (modes m).frequency ⟨i.val + 1, by omega⟩ *
        (modes m).frequency ⟨j.val + 1, by omega⟩) -
    if i = j then 10000000000000 else 0

def reconstructedMatrix0 : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j => (matrixEntry i j : ℚ)

def reconstructedMatrix0_check : Bool :=
  allFin (fun p : Fin 11 × Fin 11 =>
    reconstructedMatrix0 p.1 p.2 = actualMatrix0 p.1 p.2)

theorem reconstructedMatrix0_eq_actual :
    reconstructedMatrix0 = actualMatrix0 := by
  native_decide

theorem matrixEntryAt_zero_eq_matrixEntry (i j : Fin 11) :
    matrixEntryAt 0 i j = matrixEntry i j := by
  revert i j
  native_decide

def reconstructedEntry0_check (i j : Fin 11) : Bool :=
  decide (reconstructedMatrix0 i j = actualMatrix0 i j)

end DiskCovering.N16.Lower.Candidate.QuinticMatrixBinding
