module

public import DiskCovering.N24.Lower.B14.AnnularPacket
meta import DiskCovering.N24.Lower.B14.AnnularPacket

@[expose] public section

namespace DiskCovering.N24.B14.GuardTickets
open AnnularPacket

def payload : CompactData.Payload := ⟨173, "17 8 176h 0 16 8 176h 3 16 8 176h 6 16 8 176h 8 16 8 176h a 16 8 176h d 16 8 176h e 16 8 1755 0 17 8 1755 3 17 8 1755 5 17 8 1755 8 17 8 1755 a 17 8 1755 d 17 8 1755 e 17 9 4skk 0 44 9 4skk 3 44 9 4skk 5 44 9 4skk 8 44 9 4skk a 44 9 4skk d 44 9 4skk e 44 9 3o9w 0 4a 9 3o9w 3 4a 9 3o9w 5 4a 9 3o9w 8 4a 9 3o9w 9 4a 9 3o9w c 4a 9 3o9w e 4a 9 3nn8 0 5m 9 3nn8 3 5m 9 3nn8 4 5m 9 3nn8 7 5m 9 3nn8 9 5m 9 3nn8 c 5m 9 3nn8 e 5m 9 3qhk 0 6v 9 3qhk 2 6v 9 3qhk 5 6v 9 3qhk 6 6v 9 3qhk 8 6v 9 3qhk a 6v 9 3qhk c 6v 9 3qhk e 6v"⟩
def rows : List Ticket := (decode payload).getD []
theorem count : rows.length = 43 := by native_decide
theorem all_checked : rows.all Ticket.check = true := by native_decide
attribute [irreducible] payload rows

def ticket (i : Fin 43) : Ticket := rows.get (i.cast count.symm)
theorem checked (i : Fin 43) : (ticket i).check = true :=
  List.all_eq_true.mp all_checked _ (List.get_mem rows _)

end DiskCovering.N24.B14.GuardTickets
