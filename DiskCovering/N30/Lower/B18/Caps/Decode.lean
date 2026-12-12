module

public import DiskCovering.N30.Lower.B18.Caps.Models
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapDecode

open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapRodPrice

def nat (s : String) := s.toNat?.getD 0
def cells (s : String) := s.splitOn " "
def leg (v : Nat) : Leg :=
  ⟨Fin.ofNat 88 v,Fin.ofNat 88 (v/88),1+v/(88*88)%2,v/(2*88*88)⟩
def tri (v : Nat) : Finset Nat := {36+v%12,36+v/12%12,36+v/144%12}

/-- Fields store two denominators, eighteen signed prices, the participating
triangular witnesses, and the sparse positive one- or two-rod prices. -/
def packet (line : String) : Packet :=
  match line.splitOn "|" with
  | [den,unit,anchors,common,weights] =>
    ⟨(cells weights).map (fun s=>leg (nat s)),nat den,
      ((cells anchors).map (fun s=>s.toInt?.getD 0)).toArray,nat unit,
      (if common.isEmpty then [] else (cells common).map (fun s=>tri (nat s)))⟩
  | _=>default

abbrev Block := {xs : List Packet // xs.all accepts=true}
def rows (s : String) := (s.splitOn "\n").map packet


def readPacketCS : Exact.Certificate.CompactStream.Reader Packet := fun c => do
  let (d, c) ← Exact.Certificate.CompactStream.readNat c
  let (u, c) ← Exact.Certificate.CompactStream.readNat c
  let (anc, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readInt c
  let (cm, c) ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat c
  let (wt, c) ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat c
  return (⟨wt.map leg, d, anc, u, cm.map tri⟩, c)

def rowsCS (p : Exact.Certificate.CompactStream.Payload) : List Packet :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readPacketCS)).getD []

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapDecode
