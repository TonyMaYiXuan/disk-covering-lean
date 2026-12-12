module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.BoundarySound
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges
open DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary

structure Row where
  flags : ℕ
  m : ℤ
  a : ℤ
  b : ℤ
  k : ℤ
  bound : ℤ
  deriving DecidableEq

def Row.cut (r : Row):Bool:=r.flags.testBit 0
def Row.l (r : Row):Bool:=r.flags.testBit 1
def Row.r (r : Row):Bool:=r.flags.testBit 2
def Row.p (r : Row) : Price:=⟨(r.m:ℚ)/10000,(r.a:ℚ)/10000,(r.b:ℚ)/10000,(r.k:ℚ)/10000,(r.bound:ℚ)/1000000⟩

def check (r : Row):Bool:=decide (r.p.last≤r.p.first) && tree r.cut r.p 42 (box r.cut r.l r.r)

def readRow : StateT Exact.Certificate.CompactStream.Cursor Option Row:=do
  return ⟨←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,
    ←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row):=Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)
def accepts (p : Exact.Certificate.CompactStream.Payload):Bool:=((decode p).map (fun rows=>rows.all check)).getD false

def certified (p : Exact.Certificate.CompactStream.Payload) (ok : accepts p=true) : {rows : List Row // rows.all check=true}:=by
  refine ⟨(decode p).getD [],?_⟩
  cases e:decode p with
  | none=>simp [accepts,e] at ok
  | some rows=>simpa only [accepts,e,Option.map_some,Option.getD_some] using ok

theorem sound (r : Row) (ok : check r=true) {g a b V d x y : ℝ} (e : Edge r.cut g a b V d x y)
    (X : r.l=true → x≤3.805) (Y : r.r=true → y≤3.805) :
    (r.p.slope:ℝ)*g-V-(r.p.first:ℝ)*a-(r.p.last:ℝ)*b-(r.p.side:ℝ)*d≤(r.p.cap:ℝ):=by
  obtain ⟨o,h⟩:=Bool.and_eq_true_iff.mp ok
  exact DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Boundary.paid e r.p (of_decide_eq_true o) r.l r.r X Y 42 h


def readRowStream : StateT Exact.Certificate.CompactStream.Cursor Option Row := do
  return ⟨←Exact.Certificate.CompactStream.readNat,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt,←Exact.Certificate.CompactStream.readInt⟩

def decodeStream (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRowStream)

def acceptsStream (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  ((decodeStream p).map (fun rows => rows.all check)).getD false

def certifiedStream (p : Exact.Certificate.CompactStream.Payload) (ok : acceptsStream p = true) :
    {rows : List Row // rows.all check = true} := by
  refine ⟨(decodeStream p).getD [], ?_⟩
  cases e : decodeStream p with
  | none => simp [acceptsStream, e] at ok
  | some rows => simpa only [acceptsStream, e, Option.map_some, Option.getD_some] using ok

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges
