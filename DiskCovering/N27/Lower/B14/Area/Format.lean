module

public import DiskCovering.N27.Lower.B14.Area.Geometry
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N27.Area.B14

abbrev Signature := Nat × Bool × List Nat

structure Row where
  key : Nat
  strip : Bool
  word : List Nat
  system : Physical.System 80
  scaleSq : Int
  columns : List (IntegerGram.Vector (80+80))
  deriving DecidableEq, Repr

abbrev Parser (α : Type) := StateT CompactData.Cursor Option α

def get? {α : Type} (o : Option α) : Parser α := fun c => do
  return (← o,c)

def require (p : Bool) : Parser Unit := get? (if p then some () else none)

def site (v : Nat) : Option (Fin 80) := if h : v < 80 then some ⟨v,h⟩ else none
def edge (e : Nat × Nat) : Option (Physical.Edge 80) := do
  return (← site e.1, ← site e.2)

def pairs : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | i::w::rest => do return (i,w)::(← pairs rest)
  | [_] => none

def signed (v : Nat) : Int := if v%2=0 then (v/2 : Nat) else -((v/2+1 : Nat) : Int)

def column (order : Array Nat) (k : Nat) :
    Parser (IntegerGram.Vector (80+80) × IntegerGram.Vector (80+80)) := do
  let count ← CompactData.readNat
  require (decide (1 ≤ count ∧ k+count ≤ order.size))
  let mut next := k
  let mut u := []
  let mut v := []
  for t in List.range count do
    let delta ← CompactData.readNat
    let j := next+delta
    let slot ← get? order[j]?
    let i ← get? (site slot)
    let x := signed (← CompactData.readNat)
    let y := signed (← CompactData.readNat)
    require (decide ((x ≠ 0 ∨ y ≠ 0) ∧ (t ≠ 0 ∨ (delta=0 ∧ 0<x ∧ y=0))))
    if x ≠ 0 then
      u := (Fin.castAdd 80 i,x)::u
      v := (Fin.natAdd 80 i,x)::v
    if y ≠ 0 then
      u := (Fin.natAdd 80 i,y)::u
      v := (Fin.castAdd 80 i,-y)::v
    next := j+1
  return (u,v)

def readColumns (order : Array Nat) : Parser (List (IntegerGram.Vector (80+80))) := do
  let cols ← (List.range order.size).mapM (column order)
  return cols.flatMap (fun c => [c.1,c.2])

def inside {α : Type} (values : Array Int) (read : Parser α) : Option α := do
  let (val,c) ← read ⟨values,0⟩
  if c.offset = values.size then return val else none

def row : Parser Row := do
  let key ← CompactData.readNat
  let tag ← CompactData.readNat
  require (decide (tag ≤ 1))
  let strip := tag == 1
  let word ← CompactData.readList CompactData.readNat
  let order ← CompactData.readArray CompactData.readNat
  let indexed ← get? (pairs (← CompactData.readList CompactData.readNat))
  let diag ← CompactData.readList CompactData.readInt
  require (decide (diag.length = 14))
  let price ← CompactData.readNat
  let bits ← CompactData.readNat
  require (decide (bits ≤ 128))
  let columnWords ← CompactData.readArray CompactData.readInt
  let cols ← get? (inside columnWords (readColumns order))
  let actual := (rods strip word).toArray
  let paid ← indexed.mapM (fun (r : Nat × Nat) => do
    let e ← get? actual[r.1]?
    return (← get? (edge e), r.2))
  let prices ← diag.zipIdx.mapM (fun (p : Int × Nat) => do return (← get? (site p.2), p.1))
  let anchors ← get? ((cycleEdges 14 0).mapM edge)
  let shell ← get? ((if price=0 then [] else cycleEdges word.length 28).mapM edge)
  return ⟨key,strip,word,⟨paid, prices, anchors, shell, 10000000, price⟩,2^(2*bits),cols⟩

def boundedRow : Parser Row := do
  let len ← CompactData.readNat
  let c ← get
  require (decide (0 < len ∧ c.offset+len ≤ c.data.size))
  let r ← get? (inside (c.data.extract c.offset (c.offset+len)) row)
  set { c with offset := c.offset+len }
  return r

def decode (p : CompactData.Payload) : Option (List Row) :=
  CompactData.parse p (do
    let count ← CompactData.readNat
    require (decide (5 ≤ count ∧ count ≤ 30))
    CompactData.readMany boundedRow count : Parser (List Row))

end DiskCovering.N27.Area.B14
