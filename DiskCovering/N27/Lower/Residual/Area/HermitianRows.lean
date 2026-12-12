module

public import DiskCovering.N27.Lower.Residual.Area.Hermitian
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Area.HermitianRows
open Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.Area.Hermitian

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactData.Cursor Option α

structure Row where
  key : Nat
  system : System 80
  scaleSq : Int
  cols : List (Energy.Graph.IntegerGram.Vector (80+80))
  deriving DecidableEq, Repr

def liftOption {α : Type} (a : Option α) : Parser α := fun c => do return (← a,c)
def require (p : Bool) : Parser Unit := liftOption (if p then some () else none)
def site (i : Nat) : Option (Fin 80) := if h : i<80 then some ⟨i,h⟩ else none

def incidence : Parser (Incidence 80) := do
  let id ← Exact.Certificate.CompactData.readNat
  let w ← Exact.Certificate.CompactData.readNat
  let nodes ← Exact.Certificate.CompactData.readList ((do
    let i ← liftOption (site (← Exact.Certificate.CompactData.readNat))
    let v ← Exact.Certificate.CompactData.readInt
    return (i,v)) : Parser _)
  require (decide (0<w ∧ 2≤nodes.length))
  return ⟨id,nodes,w⟩

def atom : Parser (Atom 80) := do
  let i ← liftOption (site (← Exact.Certificate.CompactData.readNat))
  let j ← liftOption (site (← Exact.Certificate.CompactData.readNat))
  let a ← Exact.Certificate.CompactData.readInt
  let b ← Exact.Certificate.CompactData.readInt
  require (decide (i≤j ∧ (i≠j ∨ b=0)))
  return ⟨i,j,a,b⟩

def signed (v : Nat) : Int := if v%2=0 then (v/2 : Nat) else -((v/2+1 : Nat) : Int)

def column (g : Int) (order : Array Nat) (k : Nat) :
    Parser (Energy.Graph.IntegerGram.Vector (80+80) × Energy.Graph.IntegerGram.Vector (80+80)) := do
  let count ← Exact.Certificate.CompactData.readNat
  require (decide (1≤count ∧ k+count≤order.size))
  let mut next := k
  let mut s := []
  let mut t := []
  for h in List.range count do
    let delta ← Exact.Certificate.CompactData.readNat
    let slot := next+delta
    let label ← liftOption order[slot]?
    let i ← liftOption (site label)
    let x := g*signed (← Exact.Certificate.CompactData.readNat)
    let y := g*signed (← Exact.Certificate.CompactData.readNat)
    require (decide ((x≠0 ∨ y≠0) ∧ (h≠0 ∨ (delta=0 ∧ 0<x ∧ y=0))))
    if x≠0 then
      s := (Fin.castAdd 80 i,x)::s
      t := (Fin.natAdd 80 i,x)::t
    if y≠0 then
      s := (Fin.natAdd 80 i,y)::s
      t := (Fin.castAdd 80 i,-y)::t
    next := slot+1
  return (s,t)

def row : Parser Row := do
  let key ← Exact.Certificate.CompactData.readNat
  let bits ← Exact.Certificate.CompactData.readNat
  let g ← Exact.Certificate.CompactData.readInt
  require (decide (bits≤128 ∧ 0<g))
  let order ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat
  let lengths ← Exact.Certificate.CompactData.readList incidence
  let atoms ← Exact.Certificate.CompactData.readList atom
  let cols ← (List.range order.size).mapM (column g order)
  return ⟨key,⟨lengths,atoms⟩,2^(2*bits)*g,cols.flatMap fun c => [c.1,c.2]⟩

def boundedRow : Parser Row := do
  let n ← Exact.Certificate.CompactData.readNat
  let c ← get
  require (decide (0<n ∧ c.offset+n≤c.data.size))
  let blob := c.data.extract c.offset (c.offset+n)
  let (r,tail) ← liftOption (row ⟨blob,0⟩)
  require (decide (tail.offset=blob.size))
  set { c with offset := c.offset+n }
  return r

def decode (p : Exact.Certificate.CompactData.Payload) : Option (List Row) :=
  Exact.Certificate.CompactData.parse p (do
    let n ← Exact.Certificate.CompactData.readNat
    require (decide (5≤n ∧ n≤30))
    Exact.Certificate.CompactData.readMany boundedRow n : Parser (List Row))

def accepts (p : Exact.Certificate.CompactData.Payload) (keys : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rows => decide (rows.map Row.key = keys) &&
      rows.all fun r => Energy.Graph.IntegerGram.check r.scaleSq r.system.form r.cols

end DiskCovering.N27.Lower.Residual.Area.HermitianRows
