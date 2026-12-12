module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Integer-only serialization of the original force witnesses. The shared
decoder checks lengths and consumes the entire payload; `RawForce.check`
still checks every mathematical obligation of each decoded witness. -/
namespace DiskCovering.N18.Lower.Residual.Forest
open DiskCovering.Exact.Certificate.CompactStream

/-- Integer witnesses with the exact denominators of the offline certificate generator.
The real model and the force checker are defined at the consuming layer. -/
structure RawForce where
  lambda : List Int
  normal : List (Int × Int)
  offset : List Int
  support : List (Int × Int)
  supportNorm : List Nat
  force : List (Int × Int)
  forceNorm : List Nat
  deriving Repr

private def readPair : Reader (Int × Int) := fun c => do
  let (x, c) ← readInt c
  let (y, c) ← readInt c
  return ((x, y), c)

private def readForce : Reader RawForce := fun c => do
  let (lambda, c) ← readList readInt c
  let (normal, c) ← readList readPair c
  let (offset, c) ← readList readInt c
  let (support, c) ← readList readPair c
  let (supportNorm, c) ← readList readNat c
  let (force, c) ← readList readPair c
  let (forceNorm, c) ← readList readNat c
  return (⟨lambda, normal, offset, support, supportNorm, force, forceNorm⟩, c)

@[no_expose] def decodeForces (p : Payload) : Option (Array RawForce) :=
  parse p (readArray readForce)

def emptyForce : RawForce := ⟨[], [], [], [], [], [], []⟩

example : decodeForces ⟨2, r"00C1&0RaF40RaI4000pI00000093"⟩ = none := by native_decide

example : decodeForces ⟨2, r"00C1&0RaF40RaI4000pI000000I6"⟩ = none := by native_decide

example : decodeForces ⟨9, r"0RdA(0s#OC0s-a800J/rFaQ7mE/1[7"⟩ = none := by native_decide

end DiskCovering.N18.Lower.Residual.Forest
