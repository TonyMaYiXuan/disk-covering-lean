module

public import DiskCovering.N27.Lower.PhaseClosure.CompactSourceRecipes

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B17Paid

open Residual PhaseClosure Residual.SourceGraphTransport Residual.SourcePathDomain CompactSourcesCodec

structure Map where
  ordinal : Nat
  key : Nat
  shift : Fin 17
  reverse : Bool
  centers : Array (Fin 27)
  originalMask : Nat
  deriving DecidableEq, Repr

def Map.center (r : Map) (i : Nat) : Fin 27 := r.centers[i]?.getD 0

abbrev Request := Nat × Map

def readRequest : Parser Request := do
  let address ← nat
  let originalId ← nat
  let key ← nat
  let shift ← fin 17
  let reverse ← bool
  let centers ← CompactSourceRecipes.parseCenters
  let originalMask ← nat
  return (address,⟨originalId,key,shift,reverse,centers,originalMask⟩)

def readMaps (text : String) : Option (List Request) := parseCompressed (list readRequest) text

end DiskCovering.N27.Posterior.Product.B17Paid
