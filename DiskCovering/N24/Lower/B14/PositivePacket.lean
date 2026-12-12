module

public import DiskCovering.N24.Lower.B14.PositiveStress
public import DiskCovering.N24.Lower.B14.StressPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.PositivePacket
open DiskCovering.Geometry.Basic (length)
open Exact.Certificate.CompactStream
open B16.StressPacket (V site)

structure Row where
  source : ℕ
  word : List ℕ
  faces : List ℕ
  rods : List (PositiveRod 80)

def readRod : Reader (PositiveRod 80) := fun c => do
  let (w,c) ← readNat c
  let (i,c) ← readNat c
  let (p,c) ← readNat c
  let a ← site w
  let b ← site i
  return (⟨a,b,(p:ℚ)/10000⟩,c)

def readRow : Reader Row := fun c => do
  let (i,c) ← readNat c
  let (w,c) ← readList readNat c
  let (f,c) ← readList readNat c
  let (r,c) ← readList readRod c
  return (⟨i,w,f,r⟩,c)

def decode (p : Payload) := parse p (readList readRow)

def Row.stress (r : Row) : PositiveStress 80 := ⟨24,r.rods,(DiskCovering.N24.Lower.B14.StressPacket.cycle 24 14).getD []⟩

def names (x v : ℕ) : Prop := v=x/576 ∨ v=(x/24)%24 ∨ v=x%24
instance (x v : ℕ) : Decidable (names x v) := by unfold names; infer_instance

def wire (r : Row) (e : PositiveRod 80) : Bool :=
  decide (e.i.val<24 ∧ 24≤e.w.val) &&
  (if e.w.val<38 then decide (e.i.val=e.w.val-24 ∨ e.i.val=(e.w.val-24+1)%14)
   else decide (e.w.val-38<r.faces.length ∧ names (r.faces.getD (e.w.val-38) 0) e.i.val))

def check (r : Row) : Bool := r.stress.check && r.rods.all (wire r)

end DiskCovering.N24.Lower.B14.PositivePacket
