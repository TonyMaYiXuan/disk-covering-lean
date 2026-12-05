module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N21.Lower.Residual.QuadraticWitness

@[expose] public section

/-! Strict readers for the B13 finite families. All payloads are counted,
all tagged rows retain their original ordinal, and rational denominators
are positive before division. The final `CompactData.parse` also requires
complete input consumption. Failure is an `Option.none`, never a successful
empty certificate. The actual modules separately require successful parsing. -/
namespace DiskCovering.N21.Residual.B13Compact

def readNatVector (size : ℕ) : CompactData.Reader (Array ℕ) := fun c => do
  let (a, c) ← CompactData.readArray CompactData.readNat c
  if a.size = size then some (a, c) else none

def readNatRows (rows columns : ℕ) : CompactData.Reader (Array (Array ℕ)) := fun c => do
  let (a, c) ← CompactData.readArray (readNatVector columns) c
  if a.size = rows then some (a, c) else none

def ordered (a : Array ℕ) : Bool :=
  (List.range (a.size - 1)).all fun i => decide (a.getD i 0 < a.getD (i+1) 0)

def readWords (count radix width : ℕ) : CompactData.Reader (Array ℕ) := fun c => do
  let (a, c) ← readNatVector count c
  if ordered a && a.all (fun n => decide (n < radix ^ width)) then
    some (a, c)
  else none

/-- Every row has an explicit ordinal. Swapping two serialized source rows
therefore fails before any matrix or network is accepted. -/
def readTaggedRows (first rows columns : ℕ) : CompactData.Reader (Array (Array ℕ)) :=
  fun c => do
    let (a, c) ← readNatRows rows columns c
    if (List.range rows).all
        (fun i => decide ((a.getD i #[]).getD 0 0 = first + i)) then
      some (a, c)
    else none

def readRat : CompactData.Reader ℚ := fun c => do
  let (numerator, c) ← CompactData.readInt c
  let (denominator, c) ← CompactData.readInt c
  if 0 < denominator then
    some ((numerator : ℚ) / (denominator : ℚ), c)
  else none

structure Square where
  weight : ℚ
  vector : Array ℚ

def emptySquare : Square := ⟨0, #[]⟩

def readCoefficient : CompactData.Reader (ℕ × ℚ) := fun c => do
  let (index, c) ← CompactData.readNat c
  let (value, c) ← readRat c
  if index < 13 then some ((index, value), c) else none

def readSquare : CompactData.Reader Square := fun c => do
  let (weight, c) ← readRat c
  let (terms, c) ← CompactData.readArray readCoefficient c
  if 0 < weight ∧ terms.size ≤ 13 then
    if ordered (terms.map Prod.fst) then
      let vector := Array.ofFn (fun i : Fin 13 =>
        terms.foldl (fun total entry =>
          if entry.1 = i.val then total + entry.2 else total) 0)
      some (⟨weight, vector⟩, c)
    else none
  else none

def readWitness : CompactData.Reader (ℕ × Array Square) := fun c => do
  let (ordinal, c) ← CompactData.readNat c
  let (squares, c) ← CompactData.readArray readSquare c
  if squares.size ≤ 13 then some ((ordinal, squares), c) else none

def readWitnesses (count : ℕ) : CompactData.Reader (Array (Array Square)) := fun c => do
  let (rows, c) ← CompactData.readArray readWitness c
  if rows.size = count ∧
      (List.range count).all (fun i => decide ((rows.getD i (0, #[])).1 = i)) then
    some (rows.map Prod.snd, c)
  else none

def witness (squares : Array Square) : QuadraticWitness.Data 13 0 13 where
  left := fun k => Fin.elim0 k
  right := fun k => Fin.elim0 k
  facetWeight := fun k => Fin.elim0 k
  vector := fun k i => ((squares.getD k.val emptySquare).vector).getD i.val 0
  squareWeight := fun k => (squares.getD k.val emptySquare).weight

end DiskCovering.N21.Residual.B13Compact
