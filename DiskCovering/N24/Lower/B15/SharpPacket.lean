module

public import DiskCovering.N24.Lower.B15.SharpMap
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpPacket
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.N24.Lower.B15.SharpMap

structure Row where
  offset : Fin 15
  sign : ℤ
  sites : Array (Fin 24)
  faces : Array (List (Fin 24))

def pointTag (r : Row) (i : Vertex) : Pin :=
  if h : i.val<15 then .anchor ⟨i.val,h⟩ else
  if i.val<38 then .site (r.sites.getD (i.val-15) 0)
  else .face ⟨i.val-38,by have := i.isLt; omega⟩

def Row.toMap (r : Row) : MapRow := ⟨pointTag r,fun f => r.faces.getD f.val []⟩
def readFin (n : ℕ) : Reader (Fin n) := fun c => do
  let (i,c) ← readNat c
  if h : i<n then return (⟨i,h⟩,c) else none
def readRow : Reader Row := fun c => do
  let (o,c) ← readFin 15 c
  let (s,c) ← readInt c
  if s≠1 ∧ s≠ -1 then none else
    let (xs,c) ← readMany (readFin 24) 23 c
    let (fs,c) ← readMany (readMany (readFin 24) 3) 20 c
    return (⟨o,s,xs.toArray,fs.toArray⟩,c)
def decode (p : Payload) := parse p (readList readRow)
end DiskCovering.N24.Lower.B15.SharpPacket
