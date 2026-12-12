module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block002

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2969, r"00C1&0RR[71q1?EMMVe(LI5R1(trR^ocOlaEeq$qLim6kvajSUdYA-#x#D0Wn?6HPDQW_ODFBo_8(OdBThuRzL.FS+2LpgLI2,@gSP5hRqJT;70ZXtYDM$pO@p2R%EeqrT2N40yNC]Y?0W2U*,S7q_RP?zcY2l&/h!NG:(.jV((x6E(b3O#%cAB6Gn.N4CJ@O~C)0hcWeYTwQh#Oo@RgZxy-7L3JE&=$M?;$IX)ippCQ.fwEmAuCI)IfR/(sKo;!9x(SSb]u(V2/nRJ*+XxzQO_:tw/MV4(lKiL7fHmQyejBR0N~_ETAPraK=-Ch7banMiUq9L0J$ILy09~97uo/1f&3hB+!D0QUE~;P(exp03e4F07?Kq!g)oA0u3Bt[k(_)]SGj3QUX!]hZr#ZIMG0U#)tv%G(aAaq5xlx9B=[qKm=tpG1!ki/PYFR5CL#-fGVSpDzN~R6-a2U[9MlQsN:2K#U3C8*m5Thj*$/ms#zm^kP?6AB2^T&NCM0[!p%qtp:TYV*KHsWyv8U2FC!2*@I!^@:Of.CF6bqf3thy*5EiS51S~,QwqO:RwfEIPhzd*vuq~l.1)%^_wqRSBVgxCG5L:tlnI%A4!~v!pAPq3&0ELGp0]_TO!nsL?0bCrR0?sEYkR3807;35~m@SOCKoGSXlT;68kOf%TV*tyJlgvaHleNP66dP#jk,C+d.N=@]XvL16yaH4.8&_O7db)K1r=e6tphR,:LbK=kD8v:_vuBY3PB1#TQv.kwb&IDC!WDv/&cx&;RRJkNYXj#B2JwJ_Sdw_^J#*&@5$bA!bTv+hZyrtdCK(ohnr!J@i(~-8PMTuD9Pz/o/Y#--JRk.xh.NDV&^g83/ZfSQ5rWk@5G@IigwjAIA?-@h5CJT7fC*!vKuaA6z$ISv8;@M&!Mjl$1ibAL1aRL#,iR4O0tm%wkP!H@5u@DbCm=f66)HoPfl]P6I29?GQ,M-Xr8pHTXiFD8mExcsfl[*z6(RxHhLxuj1T]4P=v^l,K;JGF2-poCB6M?_6*KA0e5vY:#SkTo30A(GRZep7vIi0gg5A?*3*,WDdVxX$g8C8cprt;%+6/]_4p?uL-1J$wO8Zb?j5HxfN~BP-RH]w^1xlpg-8dzk0m%,mz^ys1P1sL_+PH/CM?.+fYOw(6CaXB.NczKz8rn)pMBw5.Pa/R6xZ[T8!U44o5Dlnx5-TvlfhOssBw+zKjrOh#2KqYV41w2(B+9%%mmBNO?)%/JMQbL3gCeg51]ym9!xvbH92+%:k,*bg*&J5Y$Uq07K_m7Gx=dsxZt)^ZgR/yot(brq0PBq]npgy+fkkTB2_lAK1!zK$KvstYAO~o006RedyIKeV3l*[(z@D8#&I/W:Ll+o=oCvkBxyJ)r1OPN0AP3m)"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block002
