module

public import DiskCovering.N29.Lower.B16.K11.WordFaces
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B16.K11.AnchorInput.Group00
public import DiskCovering.N29.Lower.B16.K11.AnchorInput.Group01
public import DiskCovering.N29.Lower.B16.K11.AnchorInput.Group02
public import DiskCovering.N29.Lower.B16.K11.AnchorInput.Group03

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open AnchorInput.Classification.SixteenRingCore.Eleven.Annular (anchorIdsPayload anchorRowsPayload polyDegsPayload polyIdsPayload polyPrices0Payload polyPrices1Payload polyPrices2Payload)

structure Directory where
  polys : Array (Option (Nat × Array Nat))
  anchors : Array (Option (Array Int))
  deriving Inhabited

def directory : Option Directory := do
  let pids ← polyIdsPayload.decode
  let pdegs ← polyDegsPayload.decode
  let pp0 ← polyPrices0Payload.decode
  let pp1 ← polyPrices1Payload.decode
  let pp2 ← polyPrices2Payload.decode
  let pp := pp0 ++ pp1 ++ pp2
  guard (pids.size == 2357 && pdegs.size == 2357 && pp.size == 2357 * 169)
  let aids ← anchorIdsPayload.decode
  let arows ← anchorRowsPayload.decode
  guard (aids.size == 308 && arows.size == 308 * 286)
  let mut polyTable : Array (Option (Nat × Array Nat)) := Array.replicate 9312 none
  for idx in [:2357] do
    let key := pids.getD idx (-1)
    guard (0 ≤ key && key < 9312)
    let degI := pdegs.getD idx 0
    guard (degI == 2 || degI == 3)
    let prices := (pp.extract (idx * 169) ((idx + 1) * 169)).map fun x =>
      if 0 < x then x.toNat else 0
    guard (prices.size == 169 && prices.all (fun p => decide (0 < p)))
    polyTable := polyTable.set! key.toNat (some (degI.toNat, prices))
  let mut anchorTable : Array (Option (Array Int)) := Array.replicate 9312 none
  for idx in [:308] do
    let key := aids.getD idx (-1)
    guard (0 ≤ key && key < 9312)
    let row := arows.extract (idx * 286) ((idx + 1) * 286)
    guard (row.size == 286 && (row.extract 0 200).all (fun v => decide (0 ≤ v)))
    anchorTable := anchorTable.set! key.toNat (some row)
  return ⟨polyTable, anchorTable⟩

def anchored (i : Id) : Option (Array Int) :=
  (directory.getD default).anchors.getD i.val none

def polynomialData (i : Id) : Option (Nat × Array Nat) :=
  (directory.getD default).polys.getD i.val none

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
