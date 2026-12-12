module

public import DiskCovering.Exact.Certificate.CompactStream
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-! Strict finite readers for the B14 payloads. Counts are checked before
allocation, indices before conversion, and Exact.Certificate.CompactStream.parse rejects any
unconsumed suffix. Rationals always have a strictly positive denominator. -/
namespace DiskCovering.N21.Lower.Residual.B14Codec
open Exact.Certificate.CompactStream

def readBelow (bound : ℕ) : Reader ℕ := fun c => do
  let (n,c) ← readNat c
  if n < bound then return (n,c) else none

def readPositive : Reader ℕ := fun c => do
  let (n,c) ← readNat c
  if 0 < n then return (n,c) else none

def readRat : Reader ℚ := fun c => do
  let (n,c) ← readInt c
  let (d,c) ← readPositive c
  return ((n : ℚ) / d,c)

def readFixed {α : Type} (count : ℕ) (read : Reader α) : Reader (Array α) := fun c => do
  let (n,c) ← readNat c
  if n ≠ count then none else
    let (xs,c) ← readMany read n c
    return (xs.toArray,c)

def increasing (xs : Array ℕ) : Bool :=
  (xs.toList.zip xs.toList.tail).all (fun ab => decide (ab.1 < ab.2))

def readCodes : Reader (Array ℕ) := fun c => do
  let (xs,c) ← readFixed 4950 (readBelow 78125) c
  if increasing xs then return (xs,c) else none

def weightCount (g : ℕ) : ℕ := if g = 0 then 64 else if g = 1 then 74 else if g = 2 then 64 else 67

def readWeights : Reader (Array (Array (Array ℕ))) := fun c => do
  let (n,c) ← readNat c
  if n ≠ 4 then none else
    let (a,c) ← readFixed 64 (readFixed 50 readPositive) c
    let (b,c) ← readFixed 74 (readFixed 50 readPositive) c
    let (d,c) ← readFixed 64 (readFixed 50 readPositive) c
    let (e,c) ← readFixed 67 (readFixed 50 readPositive) c
    return (#[a,b,d,e],c)

def readAssignments : Reader (Array (Array ℕ)) := fun c => do
  let (n,c) ← readNat c
  if n ≠ 4 then none else
    let (a,c) ← readFixed 4950 (readBelow 64) c
    let (b,c) ← readFixed 4950 (readBelow 74) c
    let (d,c) ← readFixed 4950 (readBelow 64) c
    let (e,c) ← readFixed 4950 (readBelow 67) c
    return (#[a,b,d,e],c)

def readRole : Reader (Array ℕ) := fun c => do
  let (n,c) ← readNat c
  if n ≠ 3 then none else
    let (g,c) ← readBelow 4 c
    let (s,c) ← readBelow (weightCount g) c
    let (z,c) ← readBelow 8 c
    return (#[g,s,z],c)

def readMembers : Reader (Array ℕ) := fun c => do
  let (n,c) ← readNat c
  if n = 0 || 4 < n then none else
    let (members,c) ← readMany (readBelow 19800) n c
    let xs := members.toArray
    if increasing xs && xs.all (fun j => decide (j % 4950 = (xs.getD 0 0) % 4950))
      then return (xs,c) else none

end DiskCovering.N21.Lower.Residual.B14Codec
