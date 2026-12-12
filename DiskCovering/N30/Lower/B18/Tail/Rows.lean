module

public import DiskCovering.N30.Lower.B18.Caps.Decode
public import DiskCovering.N30.Lower.B18.Terminal.Catalog
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Tail.B18Actual.TailRows
open DiskCovering.Geometry.Basic (length)

open Caps.B18Actual.CapRodPrice

/-- Read the predecessor's canonical source word. Only the shared mathematical
prices are rebuilt; the original ten-shell fan grammar supplies the 156 legs. -/
def key (k : Nat) := DiskCovering.N30.Lower.B18.Terminal.keys.getD k 0
def faces (k : Nat) := (DiskCovering.N30.Lower.B18.Terminal.sourceFaces (key k)).getD []
def leg (ab : (Nat × Nat) × Nat) : Leg :=
  ⟨Fin.ofNat 88 ab.1.1,Fin.ofNat 88 ab.1.2,1,ab.2⟩

def decode (k : Nat) (s : String) : Packet :=
  match s.splitOn "|" with
  | [d,u,anchors,prices] =>
    let w:=(Caps.B18Actual.CapDecode.cells prices).map Caps.B18Actual.CapDecode.nat
    let es:=K9.Shell.B18Actual.NineSource.wireRows (faces k)
    if es.length=156 ∧ w.length=156 then
      ⟨((es.zip w).filter (fun x=>0<x.2)).map leg,Caps.B18Actual.CapDecode.nat d,
       ((Caps.B18Actual.CapDecode.cells anchors).map (fun v=>v.toInt?.getD 0)).toArray,Caps.B18Actual.CapDecode.nat u,[]⟩
    else default
  | _=>default

structure Source where
  original : Nat
  weights : Packet
  deriving Inhabited

def checked (r : Source) := decide (r.original<1122 ∧ (faces r.original).length=40) &&
  accepts r.weights && supports r.weights (faces r.original)

def read (start : Nat) (source : List String) : List Source := source.zipIdx.map fun row=>
  let k:=start+row.2
  ⟨k,decode k row.1⟩

abbrev Block := {rows : List Source // rows.all checked=true}


def readTailSourceCS : Exact.Certificate.CompactStream.Reader Source := fun c => do
  let (k, c) ← Exact.Certificate.CompactStream.readNat c
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  let (u, c) ← Exact.Certificate.CompactStream.readNat c
  let (anc, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
  let (w, c) ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat c
  let es := K9.Shell.B18Actual.NineSource.wireRows (faces k)
  if es.length = 156 ∧ w.length = 156 then
    return (⟨k, ⟨((es.zip w).filter (fun x => 0 < x.2)).map leg, d, anc, u, []⟩⟩, c)
  else
    none

def readCS (p : Exact.Certificate.CompactStream.Payload) : List Source :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readTailSourceCS)).getD []

end DiskCovering.N30.Lower.B18.Tail.B18Actual.TailRows
