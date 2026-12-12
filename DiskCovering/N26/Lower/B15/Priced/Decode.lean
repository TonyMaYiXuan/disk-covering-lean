module

public import DiskCovering.N26.Lower.B15.Priced.PriceModel

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Basic (Rotation)
open Macro.Residual.B15Macro Exact.Certificate.CompactStream

def readAtom (c : Chart) : Reader (Nat × PriceAtom) := fun src => do
  let (tag,src) ← readNat src
  let (w,src) ← readNat src
  match tag with
  | 0 | 1 => do
    let (i,src) ← DiskCovering.N26.Lower.Residual.index 15 src
    return ((w,.edge i (tag==1)),src)
  | 2 => do
    let (j,src) ← DiskCovering.N26.Lower.Residual.index 16 src
    let (v,src) ← DiskCovering.N26.Lower.Residual.index 26 src
    return ((w,.corner j v),src)
  | 3 | 4 => do
    let (i,src) ← DiskCovering.N26.Lower.Residual.index 16 src
    return ((w,.norm i (tag==4)),src)
  | 5 | 6 => do
    let (i,src) ← DiskCovering.N26.Lower.Residual.index 15 src
    let (j,src) ← DiskCovering.N26.Lower.Residual.index 15 src
    let (x,src) ← readInt src
    let (y,src) ← readInt src
    let (f,src) ← readInt src
    let (t,src) ← DiskCovering.N26.Lower.Residual.index 5 src
    let a := if tag=5 then AnchorAngle.common j else .comparison i j
    let r : Rotation := ⟨a.low c,a.high c,(x:ℚ)/10^6,(y:ℚ)/10^6,(f:ℚ)/10^13,t⟩
    return ((w,.turn a r),src)
  | 7 => do
    let (v,src) ← DiskCovering.N26.Lower.Residual.index 26 src
    return ((w,.radial v),src)
  | 8 => do
    let (i,src) ← DiskCovering.N26.Lower.Residual.index 6 src
    return ((w,.area i),src)
  | _ => none

def readPacket : Reader Packet := fun src => do
  let (w,src) ← readList readNat src
  let chart ← charts.find? (fun c => c.word==w)
  let (mode,src) ← readNat src
  let (ws,src) ← readList (readAtom chart) src
  return (⟨⟨chart,mode⟩,ws⟩,src)

def dataRows (blob : Payload) := (parse blob (readList readPacket)).getD []
def dataCheck (blob : Payload) : Bool :=
  match parse blob (readList readPacket) with
  | none => false
  | some ps => ps.all Packet.checked

theorem each_checked {blob : Payload} {p : Packet} (h : dataCheck blob=true) (mem : p∈dataRows blob) :
    p.checked=true := by
  cases e : parse blob (readList readPacket) with
  | none => simp [dataRows,e] at mem
  | some rows =>
    exact List.all_eq_true.mp (by simpa only [dataCheck,e] using h) p (by simpa only [dataRows,e,Option.getD_some] using mem)

end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
