module

public import DiskCovering.N21.Lower.Residual.CompactInput

@[expose] public section

/-! The unique compact B12 payload. Original map ordinals, bounded weight
references and both positive arithmetic scales are checked before use. -/
namespace DiskCovering.N21.Lower.Residual.B12Input

open Exact.Certificate.CompactStream DiskCovering.N21.Lower.Residual.CompactInput

structure Input where
  weights : Array (Array Nat)
  maps : Array (Nat × Nat)
  responses : Array (Array Nat)
  taylor : Array (Array Rat)

def mapReader : Reader (Nat × Nat) := fun c => do
  let (mask,c) ← bounded 256 c
  let (weight,c) ← bounded 5 c
  return ((mask,weight),c)

def scaled : Reader Rat := fun c => do
  let (value,c) ← readInt c
  return ((value : Rat)/1000000000000000000,c)

def reader : Reader Input := fun c => do
  let (_,c) ← expect 21 c
  let (_,c) ← expect 12 c
  let (_,c) ← expect 2 c
  let (responseScale,c) ← positive c
  let (taylorScale,c) ← positive c
  if responseScale ≠ 10000000000000000 ∨ taylorScale ≠ 1000000000000000000 then none else do
    let (weights,c) ← indexed 5 (fixed 43 positive) c
    let (maps,c) ← indexed 38 mapReader c
    let (responses,c) ← indexed 5 (fixed 120 readNat) c
    let (taylor,c) ← indexed 11 (fixed 12 scaled) c
    return (⟨weights,maps,responses,taylor⟩,c)

def decode (payload : Payload) : Option Input := parse payload reader

end DiskCovering.N21.Lower.Residual.B12Input
