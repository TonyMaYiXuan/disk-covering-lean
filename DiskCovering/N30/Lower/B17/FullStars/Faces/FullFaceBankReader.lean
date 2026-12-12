module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader

def three (a b c:ℤ) : Fin 3→ℤ:=fun i=>if i=0 then a else if i=1 then b else c
def read : StateT Exact.Certificate.CompactStream.Cursor Option DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid.Price:=do
  let w←Exact.Certificate.CompactStream.readInt
  let a←Exact.Certificate.CompactStream.readInt
  let b←Exact.Certificate.CompactStream.readInt
  let c←Exact.Certificate.CompactStream.readInt
  let d←Exact.Certificate.CompactStream.readInt
  let e←Exact.Certificate.CompactStream.readInt
  let f←Exact.Certificate.CompactStream.readInt
  return ⟨w,three a b c,three d e f,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt⟩
def decoded (q:Exact.Certificate.CompactStream.Payload):=Exact.Certificate.CompactStream.parse q (Exact.Certificate.CompactStream.readList read)
def accepts (q:Exact.Certificate.CompactStream.Payload):= (decoded q).any (fun rows=>rows.all DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid.check)
def certified (q:Exact.Certificate.CompactStream.Payload) (h:accepts q=true) : {rs : List DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid.Price // rs.all DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceGrid.check=true}:=by
  cases src:decoded q with
  | none=>simp [accepts,src] at h
  | some rs=>exact ⟨rs,by simpa only [accepts,src,Option.any_some] using h⟩

end DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
