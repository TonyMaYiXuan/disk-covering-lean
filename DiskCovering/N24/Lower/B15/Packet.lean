module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N24.Lower.B15.SectorBudget
public import DiskCovering.N24.Lower.B14.StressPacket

@[expose] public section

namespace DiskCovering.N24.B15.Packet
open CompactData Kernels.SignedBudget
open B16.StressPacket (V Axis readPair readGroup readRat scaled site)
open B14.StressPacket (cycle)

structure Row where
  word : List ℕ
  index : ℕ
  base : Stress 80
  axes : List Axis
  caps : List (Cap 80)

def readAxis : Reader Axis := fun c => do
  let (i,c) ← readNat c
  let (k,c) ← readNat c
  if 15 ≤ i ∨ k = 0 ∨ 7 < k then none else
    let v ← site (24+i)
    let w ← site (24+(i+k)%15)
    let (x,c) ← readInt c
    let (y,c) ← readInt c
    let (b,c) ← readInt c
    let (p,c) ← readInt c
    let (lo,c) ← readRat c
    let (hi,c) ← readRat c
    let a : ℚ := (x:ℚ)/1000000000000000
    let d : ℚ := (y:ℚ)/1000000000000000
    let l : ℚ := (b:ℚ)/1000000000000000000
    return (⟨⟨v,w,a,d,l,scaled p⟩,⟨lo,hi,a,d,l,1/1000000000000000⟩⟩,c)

def readEdge : Reader (V × V) := fun c => do
  let (i,c) ← readNat c
  let (j,c) ← readNat c
  let v ← site i
  let w ← site j
  return ((v,w),c)

def readCap : Reader (Cap 80) := fun c => do
  let (v,c) ← readList readEdge c
  let (n,c) ← readNat c
  let (p,c) ← readInt c
  return (⟨v,n,scaled p⟩,c)

def readRow : Reader Row := fun c => do
  let (w,c) ← readMany readNat 8 c
  if w.sum ≠ 15 then none else
    let (i,c) ← readNat c
    let (gs,c) ← readList readGroup c
    let (us,c) ← readMany readPair 15 c
    let (o,c) ← readInt c
    let (ax,c) ← readList readAxis c
    let (caps,c) ← readList readCap c
    let polygon ← cycle 24 15
    return (⟨w,i,⟨gs,us,[(23,scaled o)],ax.map Axis.span,polygon⟩,ax,caps⟩,c)

def decode (p : Payload) := parse p (readList readRow)
def Row.stress (r : Row) : SectorStress 80 := ⟨r.base,r.caps⟩
def check (r : Row) := r.axes.all B16.StressPacket.Axis.check && r.stress.check

theorem checked {r} (h : check r = true) : r.stress.check=true := (Bool.and_eq_true_iff.mp h).2

end DiskCovering.N24.B15.Packet
