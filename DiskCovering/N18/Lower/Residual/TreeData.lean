module

public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-! Discrete storage for closed trees. Domains are shared by index; decoding
rejects invalid tags, zero denominators, truncation and trailing input. -/
namespace DiskCovering.N18.Lower.Residual.Forest
open DiskCovering.Exact.Certificate.CompactStream

abbrev RatData := Int × Nat

structure BoxData where
  lo : Array RatData
  hi : Array RatData

structure SourceData where
  lower : Array Nat
  upper : Array Nat

structure DomainData where
  matrices : Array (Array (Array RatData))
  boxes : Array BoxData
  sources : Array SourceData

inductive TreeData where
  | leaf (box sources force : Nat)
  | split (box sources axis : Nat) (cut : RatData) (left right : TreeData)
  | empty (box sources axis : Nat)

structure DirectData where
  index : Nat
  anchors : Nat
  faces : List (List Nat)
  matrix : Nat
  root : Nat
  tree : TreeData

private def readRat : Reader RatData := fun c => do
  let (num, c) ← readInt c
  let (den, c) ← readNat c
  if den = 0 then none else return ((num, den), c)

private def readBox : Reader BoxData := fun c => do
  let (lo, c) ← readArray readRat c
  let (hi, c) ← readArray readRat c
  return (⟨lo, hi⟩, c)

private def readSources : Reader SourceData := fun c => do
  let (lo, c) ← readArray readNat c
  let (hi, c) ← readArray readNat c
  return (⟨lo, hi⟩, c)

private def readDomains : Reader DomainData := fun c => do
  let (matrices, c) ← readArray (readArray (readArray readRat)) c
  let (boxes, c) ← readArray readBox c
  let (sources, c) ← readArray readSources c
  return (⟨matrices, boxes, sources⟩, c)

private def readTree : Nat → Reader TreeData
  | 0 => fun _ => none
  | fuel + 1 => fun c => do
      let (tag, c) ← readNat c
      let (box, c) ← readNat c
      let (sources, c) ← readNat c
      match tag with
      | 0 =>
          let (force, c) ← readNat c
          return (.leaf box sources force, c)
      | 1 =>
          let (axis, c) ← readNat c
          let (cut, c) ← readRat c
          let (left, c) ← readTree fuel c
          let (right, c) ← readTree fuel c
          return (.split box sources axis cut left right, c)
      | 2 =>
          let (axis, c) ← readNat c
          return (.empty box sources axis, c)
      | _ => none

private def readDirect : Reader DirectData := fun c => do
  let (index, c) ← readNat c
  let (anchors, c) ← readNat c
  let (faces, c) ← readList (readList readNat) c
  let (matrix, c) ← readNat c
  let (root, c) ← readNat c
  let (fuel, c) ← readNat c
  let (tree, c) ← readTree fuel c
  return (⟨index, anchors, faces, matrix, root, tree⟩, c)

@[no_expose] def decodeDomains (p : Payload) : Option DomainData := parse p readDomains

@[no_expose] def decodeDirects (p : Payload) : Option (Array DirectData) := parse p (readArray readDirect)

example : decodeDirects ⟨1, r"00C1&0RaF30RaI4000mH00000062"⟩ = none := by native_decide
example : (decodeDomains ⟨3, r"00C1&0000300000000315C8xG0UA"⟩).isSome = true := by native_decide

end DiskCovering.N18.Lower.Residual.Forest
