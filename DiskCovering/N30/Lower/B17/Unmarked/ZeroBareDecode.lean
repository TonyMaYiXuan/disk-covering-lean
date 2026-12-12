module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBareDecode
open Exact.Certificate.CompactStream Model.ZeroBareRows Exact.Certificate.IndexedBlocks

def readRole : Reader Role:=fun c=>do
  let (w,c)←readMany readNat 157 c
  let (b,c)←readMany readNat 19 c
  return (⟨w,b⟩,c)
def readEntry : Reader (Nat×Anchor):=fun c=>do
  let (i,c)←readNat c
  let (d,c)←readMany readInt 17 c
  return ((i,d),c)
def roleList (p : Payload):=parse p (readList readRole)
def entryList (p : Payload):=parse p (readList readEntry)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

end DiskCovering.N30.Lower.B17.Unmarked.ZeroBareDecode
