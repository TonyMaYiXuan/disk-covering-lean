module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block016

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2304, r"2mw./oe2@vp#[4:oCTT%paq=.n+2H#0s#O81@cBILqtUfWI[_xhuvQQ=4mhC05ZBan8M2u.0]bm0U?LKO(FGDU;f9d5&.IGXh2Boz!:qhkO/]P7Nrlmua1_qX&=3O$bCvNA?/3y(f1.(Fb926Bh%%tDDv;E11@QVL:1Bj:OkTk1hN[F@%Ze@WuyipJQdf?hya^3D~z#vL__o_pd]iDEJv8~lpf;jB6:&f5E66;?3o4,1YtqR(u?KK1PHQ&pd;pJpzwltMFH215E2YTAIlF@e/IzJ7NGI~zoG#1AiOAR3OXLty66D!p#oT71PDR^fSy_OdQkzu2ssp(fOsK%LLwj@%mjiB0U,k6Vgg4~AWJD;K!brT2y/u254ne:tRbQU.iqR[51=kdYJwuOK$+/q3qcei+]4.O3Y.bfv:+D=D2/Ir+Bfg3G*/D+$N^8zVVX_!)HsBQGB-S5I3c$pltTSL0f$(c1j#~Vft3D[nh/6GT;oF/T3[^o2pq~2$]4PgrdB4U1PNUL!FW,vOd~WrVUlSmAY6h3=x)+C0FZzj%vhQeT^#64Eu-Zwfh.5zc+5/*DX&3i6;rh1xjBeJ7TM]9A)p]a0%H;W1RMhmMF/n=Ow3IP5m5vJAebqy-1D;_3s=LKEns8-Edh[O15)Cq41ghPG603F$N_)MAP2(0fFBD31?K89N+1!s76zn102u&2C@)M!fRH3ez^tXO10V/mrkEjX:RbfnkOVDaKoGTy07BL,0Sj2UhO0v44j1Mu-zi-Z$[;[~K)Hnb0zhAwB8U/%z~EA-xI_oQ(=PUjVuMETg~FC3QWyyyNrAv1EI:%B(Q*P_hN$k54gww59)-A1U;L)71fhVCm::xPK:_ESpe2L;K!OyGfOR4Wk^,1s076y]0SQ.+1SMePAytEr[Lqr^0#QOm,9!X~AP_m,fU:Ix0Te781W:SY5kkSpK)=s*BQSK4Bd.g$n6xn*0uxv[1KDF@4[q#zJ(e~/qLA4DvA13w#:fMX8z2rkY/9oiLIBz.ARGb$%xwc[Lqr3OzM3HBf/PY0##N:e4UB9/md8j6!lgi1)Q_4tAT(maL~7CtkY$JhVH0zh[,/I2h5^wWg[$et(E_8Y1O&kYByu1nq6A.d%EHhXa^.9do-%^!ax63:FF+syn-2Rtg!7OTeJTRL:L8^d1JFQNSYQxw%q/N?Q$.M4fUqE:As,@vlr_K7z;o.uWwVk2+/K-!C?Z7YCc^;J2n!d]fmong!o)bBatz1VK(r7R1%U#w2M_8nSOtawm)ye9AhmHsIi)~YLzEyE!p,Bz4oo6kEzU)8goxP84p/6f2q[g"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block016
