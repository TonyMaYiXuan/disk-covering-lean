module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Matrix.RationalLDL

@[expose] public section

namespace DiskCovering.N16.Candidate.QuinticState

open CompactData

structure Block where
  upper : Vector Int 66
  lowerColumns : Vector (Vector ℚ 11) 11
  pivots : Vector ℚ 11

/-- Upper triangle by column, including the diagonal. -/
def upperIndex (i j : Fin 11) : Fin 66 :=
  let col := max i.val j.val
  let row := min i.val j.val
  ⟨col * (col + 1) / 2 + row, by
    have hc : col ≤ 10 := max_le (by omega) (by omega)
    have hr : row ≤ 10 := le_trans (min_le_left _ _) (by omega)
    have hmul : col * (col + 1) ≤ 10 * 11 :=
      Nat.mul_le_mul hc (by omega)
    omega⟩

def Block.matrixWord (b : Block) (i j : Fin 11) : Int :=
  b.upper.get (upperIndex i j)

def Block.matrix (b : Block) : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j => (b.matrixWord i j : ℚ)

def Block.state (b : Block) : RationalLDL.State 11 where
  lower := fun i j => (b.lowerColumns.get j).get i
  pivots := b.pivots.get

def readVector {α : Type} (read : Reader α) (n : Nat) : Reader (Vector α n) := fun c => do
  let (values, c) ← readMany read n c
  if h : values.toArray.size = n then return (⟨values.toArray, h⟩, c) else none

def readDenominator : Reader Nat := fun c => do
  let (d, c) ← readNat c
  if d > 0 then return (d, c) else none

def readPivot : Reader ℚ := fun c => do
  let (n, c) ← readInt c
  let (d, c) ← readDenominator c
  return ((n : ℚ) / (d : ℚ), c)

/-- Each nonempty strict column has one positive denominator. Its position
determines exactly how many numerators to read. -/
def readColumn (j : Fin 11) : Reader (Vector ℚ 11) := fun c => do
  if j.val = 10 then
    return (Vector.ofFn fun i => if i = j then 1 else 0, c)
  let (d, c) ← readDenominator c
  let (ns, c) ← readVector readInt (10 - j.val) c
  return (Vector.ofFn fun i : Fin 11 =>
    if i = j then 1 else if h : j.val < i.val then
      (ns.get ⟨i.val - j.val - 1, by omega⟩ : ℚ) / (d : ℚ)
    else 0, c)

def readBlock : Reader Block := fun c => do
  let (upper, c) ← readVector readInt 66 c
  let (columns, c) ← (List.finRange 11).foldlM (fun (cols, cursor) j => do
    let (col, cursor) ← readColumn j cursor
    return (cols.push col, cursor)) (#[], c)
  let (pivots, c) ← readVector readPivot 11 c
  if h : columns.size = 11 then return (⟨upper, ⟨columns, h⟩, pivots⟩, c) else none

/-- Version one has 153 integer words per block, plus the version and count.
The shared parser also requires complete consumption of the decoded input. -/
def decode (count : Nat) (payload : Payload) : Option (Vector Block count) := do
  if payload.size ≠ 2 + 153 * count then none else
    parse payload fun c => do
      let (version, c) ← readNat c
      let (declared, c) ← readNat c
      if version = 1 ∧ declared = count then readVector readBlock count c else none

end DiskCovering.N16.Candidate.QuinticState
