module

public import DiskCovering.N11.Root.QuadraticTraceCore
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N11.Root.RootQuadraticTrace11
open Exact.Certificate.CompactData

def readTerm : Reader Term := fun c => do
  let (x, c) ← readNat c
  let (b, c) ← readNat c
  let (r, c) ← readNat c
  let (coefficient, c) ← readInt c
  return (⟨x, b, r, coefficient⟩, c)

def polynomialFromCompact11 (p : Payload) : Poly :=
  (parse p (readList readTerm)).getD []

end DiskCovering.N11.Root.RootQuadraticTrace11
