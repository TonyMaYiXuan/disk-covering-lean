module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N25.Lower.B15.NonWheel.PathTicket

@[expose] public section

/-! CompactData decoder for `B15.NonWheel.PathMaps` tickets. -/

namespace DiskCovering.N25.B15.NonWheel.PathMaps.Codec

open _root_.DiskCovering EightAnnulus PriceModel PathTicket

private def readFin (n : Nat) : CompactData.Reader (Fin n) := fun c => do
  let (v, c) ← CompactData.readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

private def readBool : CompactData.Reader Bool := fun c => do
  let (v, c) ← CompactData.readNat c
  if v = 0 then return (false, c) else if v = 1 then return (true, c) else none

private def readMap : CompactData.Reader Layout.Map := fun c => do
  let (sh, c) ← readFin 15 c
  let (rev, c) ← readBool c
  let (cs, c) ← CompactData.readMany (readFin 25) 10 c
  return (⟨⟨sh, rev⟩, cs.toArray⟩, c)

private def readEdge : CompactData.Reader PriceModel.Edge := fun c => do
  let (a, c) ← readFin 10 c
  let (b, c) ← readFin 10 c
  return ((a, b), c)

private def readTip : CompactData.Reader Tip := fun c => do
  let (v, c) ← CompactData.readInt c
  if v < 0 then return (none, c)
  else if h : v.toNat < 15 then return (some ⟨v.toNat, h⟩, c)
  else none

private def readTicket : CompactData.Reader PathTicket.Ticket := fun c => do
  let (key, c) ← readFin 674 c
  let (row, c) ← readFin 58 c
  let (mp, c) ← readMap c
  let (es, c) ← CompactData.readList readEdge c
  let (ms, c) ← CompactData.readList readTip c
  return (⟨key, row, mp, es, ms⟩, c)

@[no_expose] def decodeTickets (p : CompactData.Payload) : List PathTicket.Ticket :=
  (CompactData.parse p (CompactData.readList readTicket)).getD []

end DiskCovering.N25.B15.NonWheel.PathMaps.Codec
