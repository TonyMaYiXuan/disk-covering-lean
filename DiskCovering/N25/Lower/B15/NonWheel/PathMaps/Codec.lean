module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.PathMaps` tickets. -/

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

open _root_.DiskCovering K8.Annulus.EightAnnulus DiskCovering.N25.Lower.B15.NonWheel.PriceModel DiskCovering.N25.Lower.B15.NonWheel.PathTicket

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

private def readEdge : Exact.Certificate.CompactStream.Reader DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Edge := fun c => do
  let (a, c) ← readFin 10 c
  let (b, c) ← readFin 10 c
  return ((a, b), c)

private def readTip : Exact.Certificate.CompactStream.Reader Tip := fun c => do
  let (v, c) ← Exact.Certificate.CompactStream.readInt c
  if v < 0 then return (none, c)
  else if h : v.toNat < 15 then return (some ⟨v.toNat, h⟩, c)
  else none

private def readTicket : Exact.Certificate.CompactStream.Reader DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := fun c => do
  let (key, c) ← readFin 674 c
  let (row, c) ← readFin 58 c
  let (mp, c) ← readMap c
  let (es, c) ← Exact.Certificate.CompactStream.readList readEdge c
  let (ms, c) ← Exact.Certificate.CompactStream.readList readTip c
  return (⟨key, row, mp, es, ms⟩, c)

@[no_expose] def decodeTickets (p : Exact.Certificate.CompactStream.Payload) : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readTicket)).getD []

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
