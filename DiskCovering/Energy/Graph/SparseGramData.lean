module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Energy.Graph.SparseGramCertificate

@[expose] public section

/-! Pure compact input decoding for sparse Gram/affine certificates.
Every list length, kind index, positive denominator and complete consumption
is checked. Decoding supplies data only; `checkInput` supplies the mathematics.
-/
namespace DiskCovering.Energy.Graph.Exact.SparseGram

open DiskCovering.Exact.Certificate.CompactData

def readRational : Reader ℚ := fun c => do
  let (numerator, c) ← readInt c
  let (denominator, c) ← readNat c
  if denominator = 0 then none else
    some ((numerator : ℚ) / denominator, c)

def readGramEntry : Reader (Nat × Nat × ℚ) := fun c => do
  let (i, c) ← readNat c
  let (j, c) ← readNat c
  let (v, c) ← readRational c
  return ((i, j, v), c)

def readPhaseEntry : Reader (Nat × ℚ) := fun c => do
  let (i, c) ← readNat c
  let (v, c) ← readRational c
  return ((i, v), c)

def readRow (kinds : Array String) : Reader PackedRow := fun c => do
  let (tag, c) ← readNat c
  let kind ← kinds[tag]?
  let (gram, c) ← readArray readGramEntry c
  let (phase, c) ← readArray readPhaseEntry c
  let (rhs, c) ← readRational c
  return (⟨kind, gram, phase, rhs⟩, c)

def readInput (kinds : Array String) : Reader Input := fun c => do
  let (n, c) ← readNat c
  let (b, c) ← readNat c
  let (leRows, c) ← readArray (readRow kinds) c
  let (eqRows, c) ← readArray (readRow kinds) c
  let (leMultipliers, c) ← readArray readRational c
  let (eqMultipliers, c) ← readArray readRational c
  let (objective, c) ← readRow kinds c
  let (constant, c) ← readRational c
  let (ridge, c) ← readRational c
  let (bound, c) ← readRational c
  return (⟨n, b, leRows, eqRows, leMultipliers, eqMultipliers,
    objective, constant, ridge, bound⟩, c)

def decodeInput (kinds : Array String) (p : Payload) : Option Input :=
  DiskCovering.Exact.Certificate.CompactData.parse p (readInput kinds)

def Input.empty : Input :=
  ⟨0, 0, #[], #[], #[], #[], PackedRow.zero, 0, 0, 0⟩

/-- Expose dimensions without unfolding a large decoded table in dependent
types. Consumers must prove `withDimensions_eq` for their actual decoded data.+-/
def Input.withDimensions (d : Input) (n b : Nat) : Input :=
  { d with n := n, b := b }

theorem Input.withDimensions_eq (d : Input) (n b : Nat)
    (hn : d.n = n) (hb : d.b = b) : d.withDimensions n b = d := by
  subst n b
  rfl

end DiskCovering.Energy.Graph.Exact.SparseGram
