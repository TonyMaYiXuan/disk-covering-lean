module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N24.Lower.B16.OriginalStress
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B16.StressPacket
open DiskCovering.N24.Lower.Minimality (comparisonQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Certificate.CompactStream DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget

/-- Sixty to seventy labels are used in each actual certificate. An ambient
80 labels allows all exact diagrams to share an evaluator; unused labels are
zero rows in the quadratic form. No original index is reduced modulo 80. -/
abbrev V := Fin 80

structure Axis where
  span : Span 80
  bounds : DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.Certificate

structure Row where
  word : List ℕ
  sourceIndex : ℕ
  groups : List (Group 80)
  units : List (V × ℚ)
  originPrice : ℚ
  axes : List Axis

def site (i : ℕ) : Option V := if h : i < 80 then some ⟨i,h⟩ else none

def scaled (n : ℤ) : ℚ := (n : ℚ)/1000000000

def readPair : Reader (V × ℚ) := fun c => do
  let (j,c) ← readNat c
  let i ← site j
  let (p,c) ← readInt c
  return ((i,scaled p),c)

def readGroup : Reader (Group 80) := fun c => do
  let (i,c) ← readNat c
  let w ← site i
  let (ps,c) ← readList readPair c
  if ps.length = 2 ∨ ps.length = 3 then return (⟨w,ps⟩,c)
  else none

def readRat : Reader ℚ := fun c => do
  let (n,c) ← readInt c
  let (d,c) ← readNat c
  if d=0 then none else return ((n:ℚ)/d,c)

def readAxis : Reader Axis := fun c => do
  let (i,c) ← readNat c
  let (k,c) ← readNat c
  if 16 ≤ i ∨ k = 0 ∨ 8 < k then none else
    let v ← site (24+i)
    let w ← site (24+(i+k)%16)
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

def readRow : Reader Row := fun c => do
  let (word,c) ← readMany readNat 7 c
  let (i,c) ← readNat c
  let (groups,c) ← readList readGroup c
  let (units,c) ← readMany readPair 16 c
  let (p,c) ← readInt c
  let (axes,c) ← readList readAxis c
  return (⟨word,i,groups,units,scaled p,axes⟩,c)

def edges : List (V × V) :=
  (List.finRange 16).map fun i =>
    (⟨24+i.val,by omega⟩, ⟨24+(i.val+1)%16, by have := Nat.mod_lt (i.val+1) (by decide : 0<16); omega⟩)

def Row.stress (r : Row) : Stress 80 :=
  ⟨r.groups,r.units,[(23,r.originPrice)],r.axes.map Axis.span,edges⟩

def Axis.check (a : Axis) : Bool :=
  decide (a.span.cosCoeff=a.bounds.x ∧ a.span.sinCoeff=a.bounds.y ∧ a.span.lower=a.bounds.b) &&
    DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.check a.bounds

def check (r : Row) : Bool :=
  r.axes.all Axis.check &&
    r.stress.check comparisonQ energyFloor

def decode (p : Payload) := parse p (readList readRow)

def scaled6 (n : ℤ) : ℚ := (n : ℚ)/1000000

def readPair6 : Reader (V × ℚ) := fun c => do
  let (j,c) ← readNat c
  let i ← site j
  let (p,c) ← readInt c
  return ((i,scaled6 p),c)

def readGroup6 : Reader (Group 80) := fun c => do
  let (i,c) ← readNat c
  let w ← site i
  let (ps,c) ← readList readPair6 c
  if ps.length = 2 ∨ ps.length = 3 then return (⟨w,ps⟩,c)
  else none

def readAxisSpec : Reader Axis := fun c => do
  let (i,c) ← readNat c
  let (k,c) ← readNat c
  if 16 ≤ i ∨ k = 0 ∨ 8 < k then none else
    let v ← site (24+i)
    let w ← site (24+(i+k)%16)
    let (x,c) ← readInt c
    let (y,c) ← readInt c
    let (b,c) ← readInt c
    let (lo,c) ← readRat c
    let (hi,c) ← readRat c
    let a : ℚ := (x:ℚ)/1000000000000000
    let d : ℚ := (y:ℚ)/1000000000000000
    let l : ℚ := (b:ℚ)/1000000000000000000
    return (⟨⟨v,w,a,d,l,0⟩,⟨lo,hi,a,d,l,1/1000000000000000⟩⟩,c)

def readUnits6 : ℕ → ℕ → Cursor → List (V × ℚ) → Option (List (V × ℚ) × Cursor)
  | _, 0, c, acc => some (acc.reverse, c)
  | idx, n + 1, c, acc => do
      let v ← site idx
      let (p, c) ← readInt c
      readUnits6 (idx + 1) n c ((v, scaled6 p) :: acc)

def readCompactAxis6 (spans : Array Axis) : Reader Axis := fun c => do
  let (sid, c) ← readNat c
  let (p, c) ← readInt c
  let sp ← spans[sid]?
  return ({ sp with span := { sp.span with price := scaled6 p } }, c)

def readCompactRow (spans : Array Axis) : Reader Row := fun c => do
  let (word,c) ← readMany readNat 7 c
  let (i,c) ← readNat c
  let (groups,c) ← readList readGroup6 c
  let (units,c) ← readUnits6 24 16 c []
  let (p,c) ← readInt c
  let (axes,c) ← readList (readCompactAxis6 spans) c
  return (⟨word,i,groups,units,scaled6 p,axes⟩,c)

def decodeCompact (spans : Array Axis) (p : Payload) := parse p (readList (readCompactRow spans))


theorem checked {r : Row} (h : check r = true) :
    (∀ a ∈ r.axes, a.check = true) ∧
    r.stress.check comparisonQ energyFloor = true := by
  simpa only [check,Bool.and_eq_true,List.all_eq_true] using h

end DiskCovering.N24.Lower.B16.StressPacket
