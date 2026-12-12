module

public import DiskCovering.N27.Lower.B14.Area.Geometry
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N27.Lower.B14.Area.B14Part
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate

abbrev Signature := Nat × Bool × List Nat

structure Row where
  key : Nat
  strip : Bool
  word : List Nat
  system : Energy.Graph.Physical.System 80
  deriving DecidableEq, Repr

abbrev Parser (α : Type) := StateT CompactStream.Cursor Option α

def get? {α : Type} (o : Option α) : Parser α := fun c => do
  return (← o, c)

def require (p : Bool) : Parser Unit := get? (if p then some () else none)

def site (v : Nat) : Option (Fin 80) := if h : v < 80 then some ⟨v, h⟩ else none
def edge (e : Nat × Nat) : Option (Energy.Graph.Physical.Edge 80) := do
  return (← site e.1, ← site e.2)

def readNat : Parser Nat := CompactStream.readNat
def readInt : Parser Int := CompactStream.readInt
def readList {α : Type} (r : Parser α) : Parser (List α) := CompactStream.readList r
def readMany {α : Type} (r : Parser α) (n : Nat) : Parser (List α) := CompactStream.readMany r n

def readPairs : Nat → Parser (List (Nat × Nat))
  | 0 => pure []
  | k + 1 => do
    let i ← readNat
    let w ← readNat
    let rest ← readPairs k
    return (i, w) :: rest

def row : Parser Row := do
  let key ← readNat
  let tag ← readNat
  require (decide (tag ≤ 1))
  let strip := tag == 1
  let word ← readList readNat
  let anchorPrice ← readNat
  let shellPrice ← readNat
  let plen ← readNat
  let indexed ← readPairs plen
  let diag ← readMany readInt 14
  let actual := (rods strip word).toArray
  let paid ← indexed.mapM (fun (r : Nat × Nat) => do
    let e ← get? actual[r.1]?
    return (← get? (edge e), r.2))
  let prices ← diag.zipIdx.mapM (fun (p : Int × Nat) => do return (← get? (site p.2), p.1))
  let anchors ← get? ((cycleEdges 14 0).mapM edge)
  let shell ← get? ((if shellPrice = 0 then [] else cycleEdges word.length 28).mapM edge)
  return ⟨key, strip, word, ⟨paid, prices, anchors, shell, anchorPrice, shellPrice⟩⟩

def decode (p : CompactStream.Payload) : Option (List Row) :=
  CompactStream.parse p ((do
    let count ← readNat
    require (decide (1 ≤ count ∧ count ≤ 600))
    readMany row count : Parser (List Row)))

end DiskCovering.N27.Lower.B14.Area.B14Part
