module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block010

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3009, r"00C1&0RR[l1q1?EMMen*LI5U1qJRKZzge.+hW(63Zjb@AKB-!UN010nB?U@Y)72@K#y_xK.N&k^H4qNFS%LLQiY8zg*6efxIRDi!%+LgFAQGx;0#@Q%KoY2Ky2l#bF%KXRLJ8sm3WJ.L5.=(~[@;m%5X/Dg!S#xuHvwDWE]F(Mdx3=5XCM%Q0q:u#-Xomv1SkM^N$e0vUS=z9;An,gqu4mt5Wkn,)PZU+V9#BzW$Px,rUFxdIi&Urq-L5?muD~%6.=L,un9-9b^4b0QvoRi3()^T/:h8EHonsZiUE2MNCct*0M@gm!C47-CKr~T?njCp0V@!YC.#zCVA3GHVJ_Vpqyb9i:.~x.m#vzA5P8Z7WX:R$L-&MoKn?wb3aEgVs,OvN@RnN+QV?Z%i3~-+kC)jq+dYv0-!+a4HG:;$1*G-!/tOEV*KTtKnHSkGpnZ[5vT=)gc!b5LfLUC?lF0&GfL)LM)D9?b#11RD?#Lm]rUF$:SK2FGeW3t*+7JXKp#VZx5C?q/o9(mO&.SM)0$oPACE6wN(BfY_c78n[V+ctH;H5GN(11OwNCVowL)$0[c[,iGY6gH0L/xi.Knv].fG*I01OZgYTlohaXrsVOpe0=ZJoz0/]i2B,$l.TI5V(o$gcSo2=^z#%];VjBKt*lm6u64C#lTt+S:yiE3NAqlS[qe$5gZ7:3kv&Zu&/ft3j1OJueKly1hN3IKqa7T0$77[$%s)Xc!9.+pd4)&Uu.!Q@QV3WY(Oh=!~&6DOKFMrkSXq9C1D@!kc2HDcMK#DT.(EW3#1dwXaOsUB7Te.0UTd&5ykfeL,%k%s.0)@U[wC[DSz%2GepP)5df4!EA9lX]=]Q/JU_w9v4]!6If2D.2jzXkDwo^5#eLBLr[,;%N_*XgUqNhyrhU?rFLOaa-@XmNqdD:22%NlPDX0M_cq8@VWdR$HBfXFfPJY*T61cD&#em]~2gbhf7c1^Ga/!S0/I=9BT-216Bd==4I]X3vd%z$9k9ZCQj/u=OQSgWWgp.XwWClB5Aa.Y$SV:0pz![G@NCcps5?M05biW9IC.#ai9_!4(kG!%KUb._fC;~K6]6vxg#2?h~LIA=rAS]CX0L,t%0LA/b5N3#aJ$TIZ)PEVzLNVf1,x:6PF6Rt1.RsOAK:$,%GOe3FlfgWIL+yT[5Cl.v0xH+!tFV4SsR3:%kk3&J=^@A7,cy3c8@IB41?JE(Uzk7&[Gf/Gm@R,;qyhn7(e8)=3mAbe.4vjeAQ+$$eqhsT.[4t=KqGC@WCkjx?B+hYlz:F*R7CQCfa=;EbLj%~5CcJe05lipDxv~es(:Z58GdoX*XIxlesKVt/MV^aDF8GV/qjcG&L9,Z-sg~hAQfW#0OPOF2eSPFdoR!+s]H~0Kye?72NsA,&?Uz90t5=MAQsa70PQc(2ul3^0W"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block010
