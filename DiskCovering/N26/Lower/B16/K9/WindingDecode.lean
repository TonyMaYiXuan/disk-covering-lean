module

public import DiskCovering.N26.Lower.B16.K9.WindingSound

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
open DiskCovering.N26.Lower.Residual (endpoints)
open Exact.Certificate.CompactStream

def roleOf (m t : Nat) : Role :=
  ⟨⟨m%512,by omega⟩,Vector.ofFn fun i => ⟨(t/9^i.val)%9,by omega⟩⟩

def descOf (v : Nat) : RowDesc :=
  ⟨(match v%6 with | 0 => .half | 1 => .run | 2 => .middle | 3 => .chord | 4 => .endpoints | _ => .totalShare),
    ⟨v/6%9,by omega⟩,⟨v/54%9,by omega⟩,(v/486).testBit 0,(v/486).testBit 1,
    (v/486).testBit 2,⟨v/3888%8,by omega⟩⟩

def readWeighted : Reader (RowDesc × Nat) := fun c => do
  let (v,c) ← readNat c
  let (w,c) ← readNat c
  return ((descOf v,w),c)

def readPacket : Reader Packet := fun c => do
  let (m,c) ← readNat c
  let (t,c) ← readNat c
  let (rs,c) ← readList readWeighted c
  return (⟨roleOf m t,rs⟩,c)

def fromData (p : Payload) := (parse p (readList readPacket)).getD []
def dataOK (p : Payload) : Bool :=
  match parse p (readList readPacket) with
  | none => false
  | some rows => !rows.isEmpty && rows.all Packet.check

structure Part where
  data : Payload
  pass : dataOK data=true

theorem Part.sound (b : Part) {p : Packet} (mem : p∈fromData b.data) : p.check=true := by
  have h := b.pass
  cases eq : parse b.data (readList readPacket) with
  | none => simp [dataOK,eq] at h
  | some rows =>
    have ok : rows.all Packet.check=true := (Bool.and_eq_true_iff.mp (by simpa only [dataOK,eq] using h)).2
    exact List.all_eq_true.mp ok _ (by simpa only [fromData,eq,Option.getD_some] using mem)

end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
