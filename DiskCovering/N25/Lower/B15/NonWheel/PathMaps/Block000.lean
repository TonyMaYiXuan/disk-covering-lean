module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block000

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2959, r"00C1&0RR@^1q1?EMMVe(LI6[Uv/0DO=YOx90h7agRhwFfw~JTXfFWi9@fY@l16NBU2?Y_HF+XJ:2aZq=5,X4ivaM1O=c_Zr5Cc60S8KHOF9)ryKqOlr2nio*7zdwq0FZzz;:(v!qPV~;dWG=;06-u7FbDyCfj+..=YhHiXT%mt8^eUmKrDqe9V(/KIRG^CasX@O.N(.m$N]oAU~os1Bf:tR-EyMan_R%?Z4N=321YDuh9H-%wnJQC1@l9FARb2uAS6PrfRU:LMVLd@LJ;sB#92#j1aSp2K$QDZ0l_)+0kF0;H@[ziWC4pF0RmL4oJ0s;1dMplKua,=1OscXc-844agYSqOktQz4k81Y6C7&f.KGxBstgjyLFYmc!@Ghm$DDu*4@N:b9.l%&tz,bb7%gvY:rzk:).6Z_tbiAzga-CH,Kor4qY!a6)2x6O?)3M,#vC$Md)3$@@mBdp;-r(G,arbWynq!$27*zyp=F=a;(9Sa.N;InQwVz#&7SVB4x)f1&E0mU8KV]n43B9=-2_M=1~D1@xPk%Ui:83U4oc(?2=ntv!ugZQc~t-DLPCtdSb*ptwYr(yq:RcFM:J/FSPSYV%4t,92!es@l!zjTM5lnrGA29*(LFKXM5)e%V]?z8TeE6pkqtS-RR=-.5VQkgT!2VG02~g30B^_AK,TFf8?ZxGU8B,ipdcUxY_,ks83TR9zAB6eIFJZJQQ$)/%8vpWhE#YEln%4NN(#yXaKP4iC6DOK,1Q+XC.z*;Dxf4ohj9/RMa2O5APE9Oahk)L#Q=3&.UV9^fS868kJ18A86A;Fk/P)#5ilZYP!$Y!KvXf=2v:t~jxlUOLZCdb9v?Gm*xYpp5*UOW1&d/&#M/KvHy%O)5GWUUfY2Z$olXM4Py*O=KngM5SF%HS2-=s*9~BU4-J@phgaSZ-xxA1*M%aq?0R(lJcbrTT78C+NvIV-kfLKrxA^C?ZWI(/yChOo,eFA+zGGJzqVUq*Q2qQQi5eSx62?y:2a6#HY.^k1FGqF6!0T;1MGe[.-paMAYfXCy/WlS;dg,i~M[1B,yInban.gyaM2qlPO3s4d*3.QA*Ku8di#t0YOa3Bd5?P!p[My:-bNE[^RQX%YhsRyw=A^Ay6TzeD+P!bRV9:#)PdlUvz:[)hgyFd%k1OkB]KuEB;dzuT-;oa^-xj+XI1ppU?6aY9MP#P;J0N^ML5)cG!.KWF8fRKO?[7]#Z.e)V02GB?1NFWrnkCQZjK1u++[6vxM.e&vm!34P_AUK4,hmt1vfi&]&Kye5I0!AwLaWP#GfqQHC1@3?R2Zp?wxCa6S@,52E5EVm1eemK;:E(bR&rbpwhI)7q1T)jX6,0j;%A$Nw0-rGU5Xu5VLeeM+2EovtK,dfD$Lt^J[yJ4q!V~u4jSc*M0IJK"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block000
