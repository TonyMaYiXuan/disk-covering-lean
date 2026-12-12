module

public import DiskCovering.N11.Lower.Residual.CertificateTypes

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.ResidualCert
open DiskCovering.Exact.Certificate.CompactStream

def readFace : Reader (Nat × Nat × Nat) := fun c => do
  let (a, c) ← readNat c
  let (b, c) ← readNat c
  let (d, c) ← readNat c
  return ((a, b, d), c)

def readPair : Reader (Nat × Nat) := fun c => do
  let (a, c) ← readNat c
  let (b, c) ← readNat c
  return ((a, b), c)

def readStress : Reader Stress11 := fun c => do
  let (weights, c) ← readArray readNat c
  let (downward, c) ← readArray readNat c
  return (⟨weights, downward⟩, c)

def readDomainNode : Reader DomainNode11 := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 =>
      let (axis, c) ← readNat c
      let (left, c) ← readNat c
      let (right, c) ← readNat c
      return (.split axis left right, c)
  | 1 => return (.empty, c)
  | 2 => return (.leaf, c)
  | _ => none

def readBoundNode : Reader BoundNode11 := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 =>
      let (axis, c) ← readNat c
      let (left, c) ← readNat c
      let (right, c) ← readNat c
      return (.split axis left right, c)
  | 1 => return (.empty, c)
  | 2 =>
      let (row, c) ← readNat c
      return (.row row, c)
  | 3 =>
      let (nums, c) ← readArray readNat c
      let (den, c) ← readNat c
      return (.mix nums den, c)
  | _ => none

def readRoot : Reader RefinedRoot11 := fun c => do
  let (leaf, c) ← readNat c
  let (nodes, c) ← readArray readBoundNode c
  return (⟨leaf, nodes⟩, c)

def readOrdinaryCertificate11 : Reader OrdinaryCertificate11 := fun c => do
  let (entry, c) ← readNat c
  let (boundary, c) ← readNat c
  let (interior, c) ← readNat c
  let (orbit, c) ← readNat c
  let (faces, c) ← readArray readFace c
  let (pairs, c) ← readArray readPair c
  let (weightBits, c) ← readNat c
  let (conductanceBits, c) ← readNat c
  let (mixBits, c) ← readNat c
  let (stresses, c) ← readArray readStress c
  let (oldForest, c) ← readArray readDomainNode c
  let (roots, c) ← readArray readRoot c
  return (⟨entry, boundary, interior, orbit, faces, pairs, weightBits,
    conductanceBits, mixBits, stresses, oldForest, roots⟩, c)

def ordinaryCertificateFromCompact11 (p : Payload) : OrdinaryCertificate11 :=
  (parse p readOrdinaryCertificate11).getD
    ⟨0, 0, 0, 0, #[], #[], 0, 0, 0, #[], #[], #[]⟩

end DiskCovering.N11.Lower.Residual.ResidualCert
