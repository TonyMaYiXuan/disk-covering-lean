module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N22.Lower.Residual.Compact.CompactTables

open Exact.Certificate.CompactStream

/-- Rationals have a signed numerator followed by a strictly positive denominator. -/
def rational : Reader ℚ := fun c => do
  let (n, c) ← readInt c
  let (d, c) ← readNat c
  if d = 0 then none else return ((n : ℚ) / (d : ℚ), c)

/-- Each numeric block resets its column predictor at its first row. -/
def naturals (width : Nat) (payload : Payload) : Option (Array Nat) := do
  if width = 0 then none else
    let data ← payload.decode
    let mut out : Array Nat := Array.mkEmpty data.size
    for change in data do
      let prior := if out.size < width then 0 else out.getD (out.size - width) 0
      let value := (prior : Int) + change
      if value < 0 then return ← none
      out := out.push value.toNat
    return out

def collect {α : Type} (read : Payload → Option (Array α))
    (pieces : List Payload) : Option (Array α) := do
  let blocks ← pieces.mapM read
  return blocks.foldl (· ++ ·) #[]

end DiskCovering.N22.Lower.Residual.Compact.CompactTables
