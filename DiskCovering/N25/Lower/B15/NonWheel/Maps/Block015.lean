module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block015

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨305, r"0RdA(0ssQB1@cBIBSZ/aQvgImCzb#OwpqI6DGp-*!;?8:xPvH[u(jSHd9kgjG+/,.ZY=9:;dO8nfRV_~L@j#GSYToX&[V@omJl&AU51v1Y.Qvz#oNvxsMH9_P$+:J#uz~c0DQx7z/n1%6bH/)bOYv!KQmYP$pHCaf[^kdC;T3KGYv!$S]!l$Mj,_Q127,@@@B)IlPp0G!iix5!-B=UNQ9Y^wprK.K%#A-:p^3NqR2qQoG7C#H5mvFKQ*-9w!hBHA0SBm0$Jt:0RXhJ"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block015
