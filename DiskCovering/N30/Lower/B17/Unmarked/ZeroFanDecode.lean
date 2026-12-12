module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.DecodedBlocks

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroFanDecode
open Model.ZeroFanWindow Exact.Certificate.CompactStream Exact.Certificate.IndexedBlocks

def rat : Reader ℚ:=fun c=>do
  let (i,c)←readInt c
  let (d,c)←readNat c
  if d=0 then Option.none else return ((i:ℚ)/d,c)
def readObs : Reader (Observation×ℚ):=fun c=>do
  let (kind,c)←readNat c
  let (price,c)←rat c
  let (i,c)←readNat c
  if kind=2 then return ((.pin i,price),c)
  let (j,c)←readNat c
  if kind=0 then return ((.leg i j,price),c)
  if kind=1 then
    let (k,c)←readNat c
    return ((.equal i j k,price),c)
  if kind != 3 then Option.none else
    let (mid,c)←rat c
    let (half,c)←rat c
    let (a,c)←rat c
    let (b,c)←rat c
    let (z,c)←rat c
    let (e,c)←rat c
    return ((.arc i j ⟨mid,half,a,b,z,e⟩,price),c)
def readWindow : Reader Window:=fun c=>do
  let (ws,c)←readList readNat c
  let (lo,c)←rat c
  let (hi,c)←rat c
  let (cos,c)←rat c
  let (observations,c)←readList readObs c
  return (⟨ws,lo,hi,cos,observations⟩,c)
def decode (p : Payload):=parse p (readList readWindow)
def streamBlock {α : Type} (read : Payload → Option (List α)) (p : Payload)
    (h : (read p).isSome=true) : DecodedBlock read :=
  ⟨p,(read p).getD [],rfl,h⟩

end DiskCovering.N30.Lower.B17.Unmarked.ZeroFanDecode
