module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block007

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2997, r"00C1&0RR[Z1q1?EMMen*LI5U1Vt=cuA=9KM7O_rGzh/_x!/~m^N92G-)$#yZO4D5L0#pq?=&PKUT),_~bFq*cGHHRuYV:;_G6G0^B!Cw816(@y0SG6ErA!xM0qwGGe&!RzIRJeVx^eGPFbuQVMh0+Cbv_p*DF7fBC;F*P#]+G3(S5XThz=R[KuRDs4WbTe=w*a86Ce+;Jy0#LyBupa0Qb[qa^jhi2;4^)4ru[?VIVk!8q5ytkPc%3:^r1]FcGf)exbi3Jg(G(=%[8lGa$~R60m=c9&CK#bU.2zSKIrsIUC]u.=%fRujhUTcFoUSIRR:IgaxlRpzRP8K(=dZ1):7DR+D!KreZum;s0Le+j@rdE_)*lYrB;6ySRWXyNCkDxPU(Ehyv[pfIN%4I9-o@v5I^pt]LPN,b&O$s!$WW5dkR#dqnRiQUIKS,i#yy/s*L7ga9~QKm&!^0SayG*-.tK:-~1@,p(~4dV+26H4qepA)wyMe)wU)lz.gc@([e&Yy:q9h9Cy03%.,iSwKE8[QHHs-l_[mg]F[D*D(Ods[=yzHD68%CadYe1l4?w-F@.-914~A.AGAY]%^4J:]XLy8b~LQf)iKMWG[vIgn1OS0DT_581g1,7iu6aoUF&d?ngNex(wU@nvnGXskCrJvw_F1z![e!NCcpsA4$Oy0V._!FxPH!0V)TAT5v_mVtW]LNDd&Lf/0oXa7frQ4hb6ubyjTQ[iI9TwBZl69b+&fBmz.wcfsKakUc~qLj]N=y7B1Y-Q%:+!k0)0D1Zqo%zl)d;0S&,7lkO+SWy5Mz)Ly_WBwGv0E_VXN+5K(yfMT-!w3T/K!7r9ri2M:wG$RVNyHaxS@X&lHJem1C+_hi0#XD7mtqSnK.cJ^A4m/)8C2H9L.wa!3(LfsSiDGpi?PZnyhwmG#RverP/E.*2mw?Q753T1Dgsjl1hwLdfE7zbd9yrNO6Fh:F4gl0N2[a6L5K*W3m8c-ALEVzTu7K!i7/^5l:.,[z)GrsGjjuIaS&8PW62?j3;wBJ#704~*N,!Z[0)T]84=M8/3upZZgN[c)sX:ffQI4%Ehq@GK(?ArbBf^#O85n_mH_x%0_b*9AeD%EFPk7^#q(qi1PHu^D9gx*ll+K)e#jgbsvs)_B4,wMVK/h:62uU.*ODZVc@9Gxk[NDFApnY(5D2Mx0QJ^B,6#1WiYplfsDVYumGnc_LKrgu8EcRUFY,sx1n~hIO)elEl=LpeGlW]nCUA:c.jxUm:U~sy2DsZI&-nMHASEF^2iUxzdn;Ka*gT+sfVUCs8ORT/fD4Pt3zPtqOUcTP%+)jxs6yu-hydQafQyUD(8R2$2NHp$qIpuJ08T+*rxF1vAO%A50zoe,BogwXb1yC+GV.a9^1KaGBSS=_9C89(lmx3Hz)Bf?.&h3J0$Ts@$?urNnKZ__kpTo35DM9O0R$JB3nh7xCD)k].pC)G^CuNyv50b10XV~&nG87LDF7-$C=Q4?0Jj&K3vqd&DwmoN5BZ=0!g+vQDuS(003er^1RZ&;Mi,k9ae1)-*P9Rl096&"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block007
