module

public import DiskCovering.N17.Lower.Residual.RoleBounds

@[expose] public section

/-! Decoding of exact rod paths and affine proof records. The input is a pure
integer stream; geometric validity is supplied by `Bundle.check` and its
logical soundness, not by the decoder or by an external receipt. -/
namespace DiskCovering.N17.Lower.Residual.Roles

open Energy.Graph.Exact.SparseGram Exact.Certificate.CompactData

def readNodePair : Reader (Nat × Nat) := fun c => do
  let (i, c) ← readNat c
  let (j, c) ← readNat c
  return ((i, j), c)

def readGraph (sourceId : String) : Reader Graph := fun c => do
  let (n, c) ← readNat c
  let (b, c) ← readNat c
  let (faces, c) ← readArray (readArray readNat) c
  let (edges, c) ← readArray readNodePair c
  let (origins, c) ← readArray readNat c
  return (⟨sourceId, n, b, faces, edges.toList, origins.toList⟩, c)

def readAtom : Reader Atom := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 =>
    let (i, c) ← readNat c
    return (.gapLower i, c)
  | 1 =>
    let (i, c) ← readNat c
    return (.gapUpper i, c)
  | 2 =>
    let (source, c) ← readNat c
    let (target, c) ← readNat c
    let (four, c) ← readNat c
    let (path, c) ← readArray readNat c
    if four = 0 ∨ four = 1 then
      return (.rodArc ⟨source, target, four == 1, path.toList⟩, c)
    else none
  | _ => none

def readBoundRecord : Reader BoundRecord := fun c => do
  let (target, c) ← readArray readRational c
  let (rhs, c) ← readRational c
  let (weights, c) ← readArray readRational c
  let (whole, c) ← readRational c
  return (⟨target, rhs, weights, whole⟩, c)

def readBundle (sourceId : String) : Reader Bundle := fun c => do
  let (graph, c) ← readGraph sourceId c
  let (atoms, c) ← readArray readAtom c
  let (records, c) ← readArray readBoundRecord c
  return (⟨graph, atoms, records⟩, c)

def decodeBundle (sourceId : String) (payload : Payload) : Option Bundle :=
  Exact.Certificate.CompactData.parse payload (readBundle sourceId)

def Bundle.empty : Bundle := ⟨⟨"", 0, 0, #[], [], []⟩, #[], #[]⟩

end DiskCovering.N17.Lower.Residual.Roles
