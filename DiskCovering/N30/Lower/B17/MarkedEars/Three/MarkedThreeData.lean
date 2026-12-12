module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeData
open Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

def readAt (rm psh fm : Nat) : Reader DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price:=fun c=>do
  let (word,c)←readList readNat c
  let (tip,c)←readNat c
  let (q,c)←readNat c
  let (h,c)←readNat c
  let (mode,c)←readNat c
  let (rods,c)←readList readNat c
  let (pins,c)←readMany readInt 17 c
  let (charges,c)←readList readInt c
  let ps := Int.ofNat (1 <<< psh)
  let fmi := Int.ofNat fm
  return (⟨word,tip,q,h,mode,rods.map (rm * ·),pins.map (fun x => x * ps),charges.map (fun x => x * fmi),10000000000⟩,c)
def read : Reader DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price := readAt 1 0 1
def decode (p : Payload):=parse p (Unmarked.ZeroCapRows.readScaledList readAt)
def decodeBlock (p : Payload) (h : (decode p).isSome=true) : DecodedBlock decode:=⟨p,(decode p).getD [],rfl,h⟩
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeData
