module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

def corner : Reader Leaves.K9.LeafNineTariff.Triangle := fun c=>do
  let (a,c)←readNat c
  let (b,c)←readNat c
  let (d,c)←readNat c
  return ((a,b,d),c)

def readAtScaled (scale rm psh fm : Nat) : Reader Rate := fun c=>do
  let (widths,c)←readList readNat c
  let (caps,c)←readList corner c
  let (tq,c)←readNat c
  let (tp,c)←readNat c
  let (w,c)←readList readNat c
  let (d,c)←readMany readInt 17 c
  let (b,c)←readList readNat c
  let ps := Int.ofNat (1 <<< psh)
  return (⟨widths,caps,scale*tq,scale*tp,w.map (rm * ·),d.map (fun x => x * ps),b.map (fm * ·)⟩,c)

def readAt (scale : Nat) : Reader Rate := readAtScaled scale 1 0 1

def read := readAt 100
def decode (p : Payload):=parse p (readScaledList (readAtScaled 100))
def fine (p : Payload):=parse p (readScaledList (readAtScaled 1))
def fineBlock (p : Payload) (h : (fine p).isSome=true) : DecodedBlock fine:=⟨p,(fine p).getD [],rfl,h⟩
def decoded (p : Payload) (h : (decode p).isSome=true) : DecodedBlock decode:=⟨p,(decode p).getD [],rfl,h⟩

end DiskCovering.N30.Lower.B17.Unmarked.ZeroCapBlocks
