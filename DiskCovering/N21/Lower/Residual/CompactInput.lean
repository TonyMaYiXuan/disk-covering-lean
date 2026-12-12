module

public import DiskCovering.Exact.Certificate.CompactStream
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-! Strict readers shared by the B12 and B13 wheel inputs.  Dimensions and
row ordinals are part of the format, indices are checked before conversion
to Fin, and rational denominators must be positive.  `Exact.Certificate.CompactStream.parse`
additionally requires consumption of the complete payload. -/

namespace DiskCovering.N21.Lower.Residual.CompactInput

open Exact.Certificate.CompactStream

def expect (value : Nat) : Reader Unit := fun c => do
  let (actual, c) ← readNat c
  if actual = value then some ((), c) else none

def bounded (bound : Nat) : Reader Nat := fun c => do
  let (value, c) ← readNat c
  if value < bound then some (value, c) else none

def fin (bound : Nat) : Reader (Fin bound) := fun c => do
  let (value, c) ← readNat c
  if h : value < bound then some (⟨value, h⟩, c) else none

def positive : Reader Nat := fun c => do
  let (value, c) ← readNat c
  if 0 < value then some (value, c) else none

def rational : Reader Rat := fun c => do
  let (num, c) ← readInt c
  let (den, c) ← positive c
  return ((num : Rat) / (den : Rat), c)

variable {α : Type}

def fixed (count : Nat) (read : Reader α) : Reader (Array α) := fun c => do
  let (_, c) ← expect count c
  let (values, c) ← readMany read count c
  return (values.toArray, c)

def indexedAux (read : Reader α) :
    Nat → Nat → Cursor → Array α → Option (Array α × Cursor)
  | 0, _, c, out => some (out, c)
  | count + 1, index, c, out => do
      let (_, c) ← expect index c
      let (value, c) ← read c
      indexedAux read count (index + 1) c (out.push value)

/-- Row numbers are serialized explicitly.  Reordering whole records is
rejected even if their dimensions happen to agree. -/
def indexed (count : Nat) (read : Reader α) : Reader (Array α) := fun c => do
  let (_, c) ← expect count c
  indexedAux read count 0 c #[]

end DiskCovering.N21.Lower.Residual.CompactInput
