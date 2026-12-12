module

public import DiskCovering.N11.Lower.Residual.Compressed.Schema
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

/-!
CompactStream integer decoder for N11 residual graph certificates.
-/
namespace DiskCovering.N11.Lower.Residual.Compressed.GraphData.ResidualCompressedData11

open DiskCovering.N11.Lower.Residual.Compressed.ResidualCompressed11
open DiskCovering.Exact.Certificate

def buildAnchorGrid (B : ℕ) (arr : Array ℤ) (startPos : ℕ) : Array ℤ :=
  Id.run do
    let mut grid : Array ℤ := Array.replicate (B * B) 0
    let mut pos := startPos
    for a in [:B] do
      for b in [a + 1:B] do
        grid := grid.set! (a * B + b) (arr.getD pos 0)
        pos := pos + 1
    return grid

def buildFactorGrid (rank : ℕ) (arr : Array ℤ) (idxOff valOff nnz : ℕ) : Array ℤ :=
  Id.run do
    let mut grid : Array ℤ := Array.replicate (rank * 31) 0
    for k in [:nnz] do
      let idx := (arr.getD (idxOff + k) 0).toNat
      if idx < rank * 31 then
        grid := grid.set! idx (arr.getD (valOff + k) 0)
    return grid

@[no_expose]
def decodeGraphIntData (edgeCount B rank : ℕ) (p : CompactStream.Payload) :
    GraphIntegerData edgeCount B rank :=
  let arr := p.decode.getD #[]
  let sc : ℕ := (arr.getD 0 0).toNat
  let wOff := 1
  let aOff := wOff + edgeCount
  let ancCount := B * (B - 1) / 2
  let fdOff := aOff + ancCount
  let pnOff := fdOff + rank
  let pdOff := pnOff + rank
  let nnzOff := pdOff + rank
  let nnz := (arr.getD nnzOff 0).toNat
  let nzIdxOff := nnzOff + 1
  let nzValOff := nzIdxOff + nnz
  let wArr : Array ℤ := Array.ofFn fun e : Fin edgeCount => arr.getD (wOff + e.val) 0
  let aGrid := buildAnchorGrid B arr aOff
  let fGrid := buildFactorGrid rank arr nzIdxOff nzValOff nnz
  let fdArr : Array ℕ := Array.ofFn fun k : Fin rank => (arr.getD (fdOff + k.val) 0).toNat
  let pnArr : Array ℤ := Array.ofFn fun k : Fin rank => arr.getD (pnOff + k.val) 0
  let pdArr : Array ℕ := Array.ofFn fun k : Fin rank => (arr.getD (pdOff + k.val) 0).toNat
  let gsArr : Array ℕ := Array.ofFn fun k : Fin rank =>
    let d := pdArr[k.val]! * fdArr[k.val]! * fdArr[k.val]!
    if d == 0 then 0 else sc / d
  let bitsArr : Array (Array Bool) := Array.ofFn fun i : Node =>
    Array.ofFn fun k : Fin rank => fGrid.getD (k.val * 31 + i.val) 0 != 0
  {
    scale := sc
    weightNumerator := fun e => wArr.getD e.val 0
    anchorNumerator := fun a b => aGrid.getD (a.val * B + b.val) 0
    factorNumerator := fun k i => fGrid.getD (k.val * 31 + i.val) 0
    factorDenominator := fun k => fdArr.getD k.val 0
    pivotNumerator := fun k => pnArr.getD k.val 0
    pivotDenominator := fun k => pdArr.getD k.val 0
    gramScale := fun k => gsArr.getD k.val 0
    factorSupportBits := fun i => bitsArr.getD i.val #[]
  }

end DiskCovering.N11.Lower.Residual.Compressed.GraphData.ResidualCompressedData11
