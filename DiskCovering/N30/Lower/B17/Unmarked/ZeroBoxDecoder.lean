module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxDecoder
open Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks Model.ZeroBoxRows

def read : Reader Box:=fun c=>do
  let (i,c)←readNat c
  let (l,c)←readList readNat c
  let (h,c)←readList readNat c
  let (w,c)←readList readNat c
  let (d,c)←readMany readInt 17 c
  return (⟨i,l,h,w,d⟩,c)

def decode (p : Payload):=parse p (readList read)
def decoded (p : Payload) (h : (decode p).isSome=true) : DecodedBlock decode:=⟨p,(decode p).getD [],rfl,h⟩

end DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxDecoder
