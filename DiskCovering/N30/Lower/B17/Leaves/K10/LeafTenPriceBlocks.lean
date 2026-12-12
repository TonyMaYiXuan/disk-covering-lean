module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPriceBlocks
open K9.LeafNineTariff Exact.Certificate.IndexedBlocks

def rows {α : Type} {read : Exact.Certificate.CompactStream.Payload → Option (List α)}
    (blocks : List (DecodedBlock read)) : List α :=
  (blocks.map DecodedBlock.rows).flatten

section StreamBridge
open Exact.Certificate.CompactStream

def readPriceCS : StateT Exact.Certificate.CompactStream.Cursor Option Price := do
  let w ← readList readNat
  let d ← readList readInt
  let a ← readNat
  return ⟨w, d, a⟩

def readScaledPriceCS : StateT Exact.Certificate.CompactStream.Cursor Option Price := do
  let sc ← readNat
  if sc == 0 then fun _ => none else
  let w ← readList readNat
  let d ← readList readInt
  let a ← readNat
  let z : ℤ := (sc : ℤ)
  return ⟨w, d.map (· * z), a * sc⟩

def priceRowsCS (p : Exact.Certificate.CompactStream.Payload) :=
  parse p (readList readPriceCS)

def priceRowsScaledCS (p : Exact.Certificate.CompactStream.Payload) :=
  parse p (readList readScaledPriceCS)

def addressesCS (p : Exact.Certificate.CompactStream.Payload) :=
  parse p (readList readNat)

def blockCS {α : Type} (read : Exact.Certificate.CompactStream.Payload → Option (List α))
    (p : Exact.Certificate.CompactStream.Payload) (h : (read p).isSome = true) :
    Exact.Certificate.IndexedBlocks.DecodedBlock read :=
  ⟨p, (read p).getD [], rfl, h⟩

end StreamBridge

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPriceBlocks
