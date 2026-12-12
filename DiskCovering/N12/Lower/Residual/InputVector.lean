module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Exact.Interval.Interval

@[expose] public section

/-! Checked compact input for the original residual certificates.

The encoded integers are retained as data.  Index decoding rejects a negative
integer, an out-of-range integer, malformed compression, a wrong length, or
unconsumed input.  It never reduces an input index modulo the table size.
Rational vectors likewise require successful complete decoding and a positive
denominator.  The mathematical row/leaf checks are separate from these format
checks and are still executed on the decoded values.
-/

namespace DiskCovering.N12.Lower.Residual

def vectorOfList? {α : Type} (n : ℕ) (xs : List α) :
    Option (Fin n → α) :=
  if h : xs.length = n then
    let values := xs.toArray
    some (fun i => values[i.val]'(by
      simpa only [values, List.size_toArray, h] using i.isLt))
  else none

def readIndex (bound : ℕ) : Exact.Certificate.CompactData.Reader (Fin bound) := fun c => do
  let (value, next) ← Exact.Certificate.CompactData.readNat c
  if h : value < bound then some (⟨value, h⟩, next) else none

/-- The bound is part of the type and is checked before constructing `Fin`. -/
structure IndexInput (n bound : ℕ) where
  encoded : String

def IndexInput.decode {n bound : ℕ} (input : IndexInput n bound) :
    Option (Fin n → Fin bound) := do
  let values ← Exact.Certificate.CompactData.parse ⟨n, input.encoded⟩
    (Exact.Certificate.CompactData.readMany (readIndex bound) n)
  vectorOfList? n values

/-- Either original scaled integers or indices in one shared rational table.
Both constructors are pure finite input; neither contains a proof field. -/
inductive VectorInput (n : ℕ) where
  | scaled : ℕ → String → VectorInput n
  | lookup (count : ℕ) : (Fin count → ℚ) → IndexInput n count → VectorInput n

def VectorInput.decode {n : ℕ} : VectorInput n → Option (Fin n → ℚ)
  | .scaled denominator encoded => do
      if denominator = 0 then none else
        let raw ← Exact.Certificate.CompactData.parse ⟨n, encoded⟩
          (Exact.Certificate.CompactData.readMany Exact.Certificate.CompactData.readInt n)
        let values ← vectorOfList? n raw
        some (fun i => (values i : ℚ) / denominator)
  | .lookup _ table indices => do
      let values ← indices.decode
      some (fun i => table (values i))

def VectorInput.check {n : ℕ} (input : VectorInput n) : Bool :=
  input.decode.isSome

/-- A total interpretation is convenient for the row's type.  Acceptance
separately requires successful parsing, so this default is unreachable for
an accepted row. -/
def VectorInput.values {n : ℕ} (input : VectorInput n) : Fin n → ℚ :=
  input.decode.getD (fun _ => 0)

theorem VectorInput.values_of_decode {n : ℕ} (input : VectorInput n)
    (values : Fin n → ℚ) (h : input.decode = some values) :
    input.values = values := by
  simp only [VectorInput.values, h, Option.getD_some]

theorem VectorInput.accepted {n : ℕ} (input : VectorInput n)
    (hcheck : input.check = true) :
    ∃ values, input.decode = some values ∧ input.values = values := by
  cases h : input.decode with
  | none => simp only [VectorInput.check, h, Option.isSome_none, Bool.false_eq_true] at hcheck
  | some values => exact ⟨values, rfl, input.values_of_decode values h⟩

/-- Source syntax retained by the generated stress rows. -/
def rationalVector (n : ℕ) (denominator : ℕ) (encoded : String) : VectorInput n :=
  .scaled denominator encoded

end DiskCovering.N12.Lower.Residual
