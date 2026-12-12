module

public import DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream
meta import DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream

@[expose] public section

namespace DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Rescue.Residual.B16Rescue.Sources
open DiskCovering.N27.Lower.Residual (Data)
open Geometry.Basic (length)

def payload : DiskCovering.Exact.Certificate.CompactStream.Payload :=
  ⟨190, r"00C1&0ssNNBO(R[V:2iuWdLL&I5tpZ$@6LMpE=Q,XnpA!4Nr.=sj:0RHa9*/rsfCA5DR!ciyUNFo-R!ojMv+fc~v*XUPHaPrznw-#1eZ+C~iw7OP7?37Nk8nC6xR*vS6n,!~sU+Bj_&V+;OvbgK_9-#i.@y$gl0b?0nEBm+_E_zoh517jeB@oMcynjMud#tP7[^(Xk#kvPL(n!=_fkv6_jQd7v3kz*#7]pU@LHgs@6SOO@d-T%+FYl#NEefwfEPJshypN)T6:RtlmGG#?,.*4$4oN9x9Fxf/)/d4MVKsY)M.3y0m&7Y;Ghg5lUiTJU:@3_IM9l0f.%b?icaTmS~.3807pK7oUxBS:VB7RhZlDff0HIv^.@0(]T4W*f.#5+BA2NhABa8-Sd5J%w,pHpsXD:IYl?]@7_l!5KY3V^bSlJ7A]Cmq??hL*F0(d*r$zCMJ]&djQDd%)qAE0$Boiq5oIdS/_0x0v"⟩

def parsed := DiskCovering.N27.Lower.Residual.GeneralOrdinaryStream.decodeSources 16 payload
def rows := parsed.getD []
theorem format_checked : parsed.isSome = true := by native_decide
theorem length_checked : rows.length = 2 := by native_decide
def lookup (i : Nat) : Option Data := rows[i]?
def data (i : Fin 2) : Data :=
  rows.get ⟨i.val, by simpa only [length_checked] using i.isLt⟩

end DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Rescue.Residual.B16Rescue.Sources
