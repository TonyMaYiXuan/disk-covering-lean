module

public import DiskCovering.N29.Lower.B17.K10.Zero.PriorDegrees
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (FaceSet)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (central)
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate

open Central.Classification.SeventeenCentral
open scoped Classical Fin.NatCast

structure Ticket where
  key : Fin 471
  swap : Bool
  ordinal : Nat
  left : Nat
  right : Nat
  shift : Fin 10
  reflected : Bool
  deriving Inhabited

def readTicket : CompactStream.Reader Ticket := fun p=>do
  let (k,p)←CompactStream.readNat p
  let (s,p)←CompactStream.readNat p
  let (i,p)←CompactStream.readNat p
  let (l,p)←CompactStream.readNat p
  let (r,p)←CompactStream.readNat p
  let (z,p)←CompactStream.readNat p
  let (b,p)←CompactStream.readNat p
  if k<471 ∧ s<2 ∧ i<153 ∧ z<10 ∧ b<2 then
    return (⟨(k:Nat),decide (s=1),i,l,r,(z:Nat),decide (b=1)⟩,p)
  else none

def path (v : Nat) : List (Fin 12) :=
  ((List.range 6).map (fun i=>(v >>> (4*i))%16)).filterMap (fun j=>if j=0 then none else some ((j-1:Nat):Fin 12))

def hinges (x : Fin 12) (w : List (Fin 12)) : List (Finset (Fin 12)) :=
  (w.zip w.tail).map fun (a,b)=>{x,a,b}

def Ticket.pose (t : Ticket) : Central.Classification.SeventeenCentral.Catalog.Pose:=(t.shift,t.reflected,t.swap)
def Ticket.central (t : Ticket) : FaceSet 12:=
  let a:=path t.left
  let b:=path t.right
  ((hinges 10 a++hinges 11 b)++[{10,11,a.headD 0},{10,11,b.headD 0}]).toFinset

def Ticket.moved (t : Ticket) := t.central.image (fun f=>f.map (Central.Classification.SeventeenCentral.Catalog.embedding t.pose))
def stars (k : Fin 471) := (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model k).filter (fun f=>10∈f ∨ 11∈f)
def Ticket.ok (t : Ticket) :=
  let a:=path t.left
  let b:=path t.right
  decide (a.length≥4 ∧ b.length≥4 ∧ a.headD 0=b.getLastD 0 ∧ b.headD 0=a.getLastD 0 ∧
    t.moved=stars t.key)

end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
