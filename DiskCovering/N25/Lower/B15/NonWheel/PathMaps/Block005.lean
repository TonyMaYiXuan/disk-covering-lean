module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block005

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3003, r"00C1&0RR[f1q1?EMMVh)LI5R10)PNi&x;EHJhmDqh/4Us39BCQy,s?stEV6or11~~m5[ESG]8cY0F?yFNLa~.47A$F3Rqt,N.bwL@MKS;JgcMu.bdKpda:CF2KImtVvrKXdpbTs1o8uH61$!xDFH5?-Yfi2kbtCsj+,VBG+c.~BOoOp031gmcbW1bp87!JSi;fD.YbWoMj!%MvjSRH0G3b/VgN4.AOi5=VG8.40G7,HPb4J82::efNeop1u^8mDLNP!Oa0qWQ0v#ne-6tRRoCtK3V_TBm#==m5p%Z)53N%D3s0mu4sX$7G2g!mQ(gvEBhg=];#!YyTnxG^0jg^o@y)3Mijqw267P*P7J1aEC1=i)0EefDZ081Ew3uns2sycB2=3zt#;+ahKMm_uWxLdwf@8/h$7OA8Jp/,$yw&f5O$PH]j0=*-O2g;ptf8qp7#6Zr:T1GZ^[GA#PNg!*8b!*-Q5QO:!CR%AA[hZ-v.)o_g#3q*-R+fl+0V[FBHCUBsfwikH(0Z$BO2k5.UDkG7Z73u]Y[Bs@N,@GnOarVyXmaCBfD([avhl%c!~&_@EIQg3UP+IYfMs6RfKtNw/8?#=AZ;](ap:q=r6GNc0FxZNmWIp3?79vfbb;luO2QQMcw.KpWG7.z7Z8gia)[)A=&O89%7J$g#0n]a0!e=@vE~Glh70H$nSrGMFQ5e9i4*^]4qynmA/43o1Uh1Hz/upuIB+Scrw#/*Uoxwv5TpVTfR3Y?GZ6rkoroFEQ0Bm+)=&dZ0A.G(AQFQ6nC#evUZ=SXAeR@e?_tHfCB@0(hc+~b?I.=#(I@k3u82iYbIWI?p5h0WEo#S1fo.ww3Q7Xdv:/HH1*mEOS^BT&G-;r(2R9G]?Kk$rXn-zUjEEv7N[(+U-ULLCAQF&@1~jh?79k?KxJW@@7CLZZ!pBYyI9Tby03_B[3XF4+SjRaKjB_9yhdB=hvylKZHBK7iCBzAoR&qj+wzF5e2N0hk&zzK[Tu1?]#2@UZ!]-EeMje,HA[2MAiKN%?pd92OQO..]9Oys]&V&Pe:@7;e!~i%PL-@LHqyhA/mJpkx!Zm2XKno$x081S31hLNqOC0b(m(K(M5=9/90W25Do[fs0(1C4Tk=i9yJtV^W0(36rQ4ty.1C#[.7]E#r(a(ZMKuSO(&x#_2vv;ZkfR.24X#pz~ASHwf5LEod5JR7wQh/0zgP-=-fRum:po^NYbQ6Jc5^9CKB7t&Hhf.OBMng3-BdHJxBS88fR3Sbf5J2FBB^M~kX#;$TNrVIGK8Se[2nkfUV+#XWtF1-Ye,Ip7v-dT2Sc)VPpK]THYau=BtVKo)SgZ#Vz-QqcWco3R%Fdv1QvoPpKp^1i$bKR^L&5;PlK=;aQOP6(+BwRJt%!ivs1NalfXbv4a2ZsC4p(_RdZNWr(gp[/A~[BI*:/Pfic%CfQNo8(2m*#WfGA@70)]$ZCIhAjU?,xc=1@U:ePWW.qzN[BEO=c)!Bta=7k_DuivWaxm!o^+Y(O#~LRQGQ(_4+iKtK%Ps2my9fPfjp2mzcrfEQz@0d@i&7h^ai1FEQ;DtZ?q$IO%mp4O?zC&V0RRjUPLWuIgMT2cU%#YhQ42~uKUT!0=4tyGMHZD;cGsRCSpv1$TV65&2a1:e"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block005
