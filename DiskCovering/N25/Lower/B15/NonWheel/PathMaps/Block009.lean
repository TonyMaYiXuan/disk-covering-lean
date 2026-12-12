module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block009

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2981, r"00C1&0RR[J1q1?EMn(w+LI5RGVt=ct@4@UM=H~$Dp8byd4S(xUCdT@R$l*LdKqpY^R/0oZ30YreB~.UIKuX$RExk8fk?(y*[]DvuASGe132/gaQ^$~Se1Jmx=d0_0;GO5h07ZujZ73O8KuXd-Hk1slCu(UR.?=,OCCu-C:$YhC]j-;]Pas*k+olx^nIZyL,DUz72!%wT1a3Q1l[s-d?9H,xaso^+[%.I]vH)$w5NARJwJIQ&JPC9Ul=skwNCz;iwK$L*DF8hO7(FQg1g,D2K@02Z^B(SGA$vdmQV4:4D%s,uR++:S.N-]F7SKc#TDknl(E@+YY6990AQprLFc!AW0=?[tEr/FjXh2rL5DQ[f#^!ngAPeyJ3,q8R[jPhKq60]U5H?Tk&Mh^JBmWqoCKlkrIIsy$1ZXd~G9WaJlKX)P(SR+%AWdQ&gXsfo!D?QK;NkTsxj*X%@a@5wqaE9!AX.b3[-%:793e$qC.HNvhCA*[1F(S&L%B%eD=g*xAj!A?JD^fF-sI5e2D&E+QLNkahg^;AtD*u:WL!i9EPzQE[/g10!=zMs1Bw7jmG;##*7^^Pm.d8Li*:s/K)H%^fVSP0Axz:tmh9r7vfZ2/c3ZQ911orN7_4)ejUMzs8*fAb8a;U5quz)EZSa6GeZDvw-P:YQkA5H/@u:GwVLZu:o3wyO3rP3jv5$Tr-P:JITYw,7NpKDnDJ_uQ@s@sM$@eBE,+)zs84!Na.VH3i-D#Twd;SGt5^9x.xWgKNq40th07?hYM,~EF2-qLXgaLjZKo]Zg91;d7Q,DI?/r7a!b$~(%9cTeJMa3$:5QKRHhl+7vhI$hnj5QDxU.]/3[!vFCXz[9Ul%aWhJYq]40A.ztAQFOmEdWbdW(2bvpq][P306o1YC#1+-Q/abka3U$7ir=a(gJ*m1g#@sJdXy]B=iXTat37J=r=)266.E0h(+x^82/DU$Hwx%Kj8r/NgySO8/FUtNKYjsKGqHWy6LmWP)_eC=yR3t96%lM!~x772,I_(0)2Ck%OnR9Kye_Q;ktxe]DKw.4_biF/:UZQT,W=90SL#4(^HHd09_~XkCI8Nc@IMJ0A*V;L34t6[6t=@k]_9bIf6~6OCSu?KO~Ysw,Kb+sD=O4*gquy@(!Ud(elFxH!MH~AQ;g(6r5lsDK:dwAQ+S&S#*F(18-7gN.b,$K4J8L.@G^m2G~I2yHJ$m)Sh8:l.z16!]!iN0F-1C99l^okG%u197H=Zlz:YZe8S5B%n$=%RXPP#K;xu+c?=$Plmw&#fJ&lyUXT*)UzlkibC?O;1hN4/oAU=HtZ=;xP&zRg?aB$3h.X8CK:s0T/o~/zeG[Y-(GUdi5dh/^kOZWCgXVxG31SHtMA1BqL-)5bKoBwX5II0fHlg%Nu)jn/DkoEFMQ7syGh?uzT%M4DAR!ns0#T@X(e#U/A4otqbc6$au%3p-fZ]MW$Pc7cfcioK52PR*[eFgdL@Gjvi:4UF5p:QN5I&*9gX#zaKA;an:IeqdT^.qskE(IDdZGZ5nA@L%-]hlq:X$;j0D%,E"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block009
