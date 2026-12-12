module

public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.Census

abbrev Face := List Nat
abbrev Faces := List Face

structure Branch where
  B : Nat
  k : Nat
  deep : Nat
  deriving DecidableEq, Repr

structure Kernel where
  branch : Branch
  faces : Faces
  deriving DecidableEq, Repr

/-- The original, fully labeled face table of one forest/candidate case. -/
structure RawGraph where
  B : Nat
  faces : Faces
  deriving DecidableEq, Repr

/-- All maps point from the constructed normal form to the original graph.
No canonical key, file hash, or externally computed success bit occurs here. -/
structure CensusRoute where
  target : Nat
  centerMap : List Nat
  faceMap : List Nat
  reflected : Bool
  deriving DecidableEq, Repr

open DiskCovering.Exact.Certificate.CompactStream

def readGraph : Reader RawGraph := fun c => do
  let (B, c) ← readNat c
  let (faces, c) ← readList (readList readNat) c
  return (⟨B, faces⟩, c)

def readRoute : Reader CensusRoute := fun c => do
  let (target, c) ← readNat c
  let (centers, c) ← readList readNat c
  let (faces, c) ← readList readNat c
  let (reflection, c) ← readNat c
  if reflection > 1 then none else return (⟨target, centers, faces, reflection == 1⟩, c)

def decodeGraphs (p : Payload) : Option (Array RawGraph) := parse p (readArray readGraph)

def decodeRoutes (p : Payload) : Option (Array CensusRoute) := parse p (readArray readRoute)

end DiskCovering.N18.Lower.Classification.Census
