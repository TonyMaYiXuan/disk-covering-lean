module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.B15.NonWheel.OldMaps.Block015

open _root_.DiskCovering
open PriceModel

private def payload : CompactData.Payload := ⟨305,
    "9 89 1j 9 1 0 0 j i 3 2 1 n m 0 2 3 4 7 8 7 -1 1 6 a b c e @r,6 6 5 @r,6 1 7 8 1 4 a7 1w 3 @j,3 0 @f,3 0 j i o 6 3 4 3 9 4 9 7 8 7 9 8 9 8 -1 1 4 \
      5 7 b c e a7 2k @10,7 l 0 j i 0 4 3 4 4 6 6 7 7 8 @w,a 30 @1w,8 k @w,7 5 5 @w,c 3i 25 @1s,8 @w,4 6 @w,4 4 6 5 @1w,7 2 4 5 8 @10,4 7i d 0 m 0 0 h \
      i j k l m o b 2 3 2 9 @3w,5 5 4 9 5 6 5 9 6 7 6 9 7 @42,3 @1a,7 5n 29 1 @2a,4 0 l k 0 i h 0 3 2 3 3 5 5 6 @u,3 3 5 8 a b e 5n 73 1 1 h 0 0 @33,5 \
      h @24,r @1a,6"⟩

@[no_expose] def rows : List (Ticket 335) := Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (Ticket.checked OldHeaders.bank))) (rows) = true := by
  change rows.all (Ticket.checked OldHeaders.bank) = true
  rw [← OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.B15.NonWheel.OldMaps.Block015
