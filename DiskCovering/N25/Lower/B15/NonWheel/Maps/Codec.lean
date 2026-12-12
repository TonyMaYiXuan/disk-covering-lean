module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B15.NonWheel.PriceModel

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.OldMaps` tickets. -/

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec

open _root_.DiskCovering K8.Annulus.EightAnnulus DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def readFin (n : Nat) : Exact.Certificate.CompactStream.Reader (Fin n) := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readBool : Exact.Certificate.CompactStream.Reader Bool := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readNat c
  if v = 0 then return (false, c) else if v = 1 then return (true, c) else none

private def readMap : Exact.Certificate.CompactStream.Reader K8.Annulus.EightAnnulus.Layout.Map := fun c => do
  let (sh, c) ← readFin 15 c
  let (rev, c) ← readBool c
  let (cs, c) ← Exact.Certificate.CompactStream.readMany (readFin 25) 10 c
  return (⟨⟨sh, rev⟩, cs.toArray⟩, c)

private def readEdge : Exact.Certificate.CompactStream.Reader Edge := fun c => do
  let (a, c) ← readFin 10 c
  let (b, c) ← readFin 10 c
  return ((a, b), c)

private def readTip : Exact.Certificate.CompactStream.Reader Tip := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readInt c
  if v < 0 then return (none, c)
  else if h : v.toNat < 15 then return (some ⟨v.toNat, h⟩, c)
  else none

private def readTicket (n : Nat) : Exact.Certificate.CompactStream.Reader (Ticket n) := fun c => do
  let (key, c) ← readFin 674 c
  let (head, c) ← readFin n c
  let (mp, c) ← readMap c
  let (es, c) ← Exact.Certificate.CompactStream.readList readEdge c
  let (ms, c) ← Exact.Certificate.CompactStream.readList readTip c
  return (⟨key, head, mp, es, ms⟩, c)

@[no_expose] def decodeTickets (n : Nat) (p : Exact.Certificate.CompactStream.Payload) : List (Ticket n) :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList (readTicket n))).getD []

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec
