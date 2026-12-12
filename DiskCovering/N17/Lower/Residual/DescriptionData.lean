module

public import DiskCovering.N17.Lower.Residual.RowDescriptions

@[expose] public section

/-! Pure lossless decoding of the four row meanings. Unknown tags, envelope
indices, Boolean tags, zero denominators and trailing words are rejected.
The mathematical relation to the original rows is checked separately by
`RowDescriptions.check`; decoding alone proves no geometric statement. -/
namespace DiskCovering.N17.Lower.Residual

open Energy.Graph.Exact.SparseGram Exact.Certificate.CompactData

def readRowDescriptor : Reader RowDescriptor := fun c => do
  let (tag, c) ← readNat c
  match tag with
  | 0 =>
    let (i, c) ← readNat c
    let (rhs, c) ← readRational c
    return (.norm i rhs, c)
  | 1 =>
    let (i, c) ← readNat c
    let (j, c) ← readNat c
    let (rhs, c) ← readRational c
    return (.rod i j rhs, c)
  | 2 =>
    let (coefficients, c) ← readArray readPhaseEntry c
    let (rhs, c) ← readRational c
    return (.linear coefficients rhs, c)
  | 3 =>
    let (envelope, c) ← readNat c
    let (i, c) ← readNat c
    let (j, c) ← readNat c
    let (gaps, c) ← readArray readNat c
    let (lower, c) ← readNat c
    if h : envelope < 903 then
      if lower = 0 ∨ lower = 1 then
        return (.cosine ⟨⟨envelope, h⟩, i, j, gaps.toList⟩ (lower == 1), c)
      else none
    else none
  | _ => none

def readDescriptions (sourceId : String) : Reader RowDescriptions := fun c => do
  let (leRows, c) ← readArray readRowDescriptor c
  let (eqRows, c) ← readArray readRowDescriptor c
  return (⟨sourceId, leRows, eqRows⟩, c)

def decodeDescriptions (sourceId : String) (payload : Payload) : Option RowDescriptions :=
  Exact.Certificate.CompactData.parse payload (readDescriptions sourceId)

end DiskCovering.N17.Lower.Residual
