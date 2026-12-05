module

public import DiskCovering.N24.Lower.B14.ShellStress
public import DiskCovering.N24.Lower.B16.StressPacket

@[expose] public section

namespace DiskCovering.N24.B14.StressPacket
open CompactData Kernels.SignedBudget
open B16.StressPacket (V Axis readPair readGroup readRat scaled site)

structure Row where
  word : List ℕ
  sourceIndex : ℕ
  groups : List (Group 80)
  units : List (V × ℚ)
  inner : List (V × ℚ)
  axes : List Axis
  rim : List (V × V)
  price : ℚ

def readAxis : Reader Axis := fun c => do
  let (i,c) ← readNat c
  let (k,c) ← readNat c
  if 14 ≤ i ∨ k = 0 ∨ 7 < k then none else
    let v ← site (24+i)
    let w ← site (24+(i+k)%14)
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

def cycle (first size : ℕ) : Option (List (V × V)) :=
  (List.range size).mapM fun i => do
    let v ← site (first+i)
    let w ← site (first+(i+1)%size)
    return (v,w)

def readRow : Reader Row := fun c => do
  let (word,c) ← readList readNat c
  if (word.length ≠ 8 ∧ word.length ≠ 9) ∨ word.sum ≠ 14 then none else
    let (i,c) ← readNat c
    let (g,c) ← readList readGroup c
    let (u,c) ← readMany readPair 14 c
    let (o,c) ← readList readPair c
    let (a,c) ← readList readAxis c
    let (p,c) ← readInt c
    let rim ← cycle 14 word.length
    return (⟨word,i,g,u,o,a,rim,scaled p⟩,c)

def Row.stress (r : Row) : ShellStress 80 :=
  ⟨⟨r.groups,r.units,r.inner,r.axes.map Axis.span,(cycle 24 14).getD []⟩,
    r.rim,18-r.word.length,r.price⟩

def check (r : Row) : Bool :=
  r.axes.all B16.StressPacket.Axis.check && r.stress.check

def decode (p : Payload) := parse p (readList readRow)

theorem checked {r : Row} (h : check r = true) :
    (∀ a ∈ r.axes, B16.StressPacket.Axis.check a = true) ∧ r.stress.check = true := by
  simpa only [check,Bool.and_eq_true,List.all_eq_true] using h

end DiskCovering.N24.B14.StressPacket
