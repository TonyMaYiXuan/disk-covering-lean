module

public import DiskCovering.N16.Lower.Candidate.QuinticData
public import DiskCovering.Exact.Matrix.FiniteMatrixCertificate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Candidate.QuinticScalarBinding

open DiskCovering.N16.Candidate.QuinticData
open DiskCovering.FiniteMatrixCertificate
open scoped BigOperators

def maskCount (mask : Nat) (row : Fin 5 → Nat) : Nat :=
  (List.finRange 5).foldl (fun total k =>
    total + if (mask / 2^(row k)) % 2 = 1 then 1 else 0) 0

def scalarCoefficientAt (row : Fin 5 → Nat) (m : ScalarMode) (e : Fin 54) : Int :=
  let p := Fin.ofNat 6 (maskCount m.positive row)
  let q := Fin.ofNat 6 (maskCount m.negative row)
  m.u e * cosTable m.radius p q +
    m.v e * sinTable m.radius p q + m.remainder e * tableScale

def scalarUpperAt (b : Fin 4368) (e : Fin 54) : Int :=
  ∑ m : Fin 67, scalarCoefficientAt (indexAt b) (scalarModes m) e

def scalarBoundCheckAt (b : Fin 4368) (e : Fin 54) : Bool :=
  decide (scalarUpperAt b e ≤ scalarBounds e)

def allScalarBoundsCheck : Bool :=
  allFin (fun p : Fin 4368 × Fin 54 => scalarBoundCheckAt p.1 p.2)

end DiskCovering.N16.Candidate.QuinticScalarBinding
