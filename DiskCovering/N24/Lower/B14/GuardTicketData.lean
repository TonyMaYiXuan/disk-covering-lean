module

public import DiskCovering.N24.Lower.B14.AnnularPacket
meta import DiskCovering.N24.Lower.B14.AnnularPacket

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardTickets
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.AnnularPacket

def payload : Exact.Certificate.CompactStream.Payload := ⟨173, "00C1&0ssN62nGZLBSaDq0svJsg0_zwPJ2=;cVGZ=0Cpk(0swRZc7gzP6+Z$1bJ_Tqy8r]L1E~,L5CfnPv/9TRt=scFdrc;gzyRq/:O/tU0O$k&1OVy-UIYN[c9Zf,0Cd$lA?:+@bOHc%0Ca);0swXb:G:wFJ1U(t06VY%kpMaoIza$C06PHy]FzsQ;=p,L9asPzfE[GH0Dv8c9YBB[fE^E.1tb:"⟩
def rows : List Ticket := (decode payload).getD []
theorem count : rows.length = 43 := by native_decide
theorem all_checked : rows.all AnnularPacket.Ticket.check = true := by native_decide
attribute [irreducible] payload rows

def ticket (i : Fin 43) : Ticket := rows.get (i.cast count.symm)
theorem checked (i : Fin 43) : (ticket i).check = true :=
  List.all_eq_true.mp all_checked _ (List.get_mem rows _)

end DiskCovering.N24.Lower.B14.GuardTickets
