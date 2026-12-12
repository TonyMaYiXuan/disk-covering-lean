module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block012

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2937, r"2mw./v/J8hwgj?Tp9H4@m-]vsodlZ%p#+[-s05=0u:[OLwFI&R0s#O71@cBILq$ajR6-OCOG*s=&l+A:05VD!Knr(K@MttL5D7g*m.iZl0Sk^FrUC^$1c.5bvlvy#Oj=BmM_CL^Q2]7[k!6JUup!uhQ(-6er~qs=05%*c17Z_?fFMx+Bt^Z!S]S(idqU&=3+4fb0U&@v+A(*MtSzVjrU8d_#Q/[#oLF0H41$-uNCfOa5:VSzBbHPGUNF3%gK4O3Kv/seZRCJRs2dYJ+[!b5.7,jVtAI$g62rqggJ:7f+OG[i1o]E:,!TvpEQKZ+DkObCB3Hv(Arn#ql3=G=4Q+VoR2B/LkU:OE0Q*q=SO;q,0:D1t$O3[)KJ38[85:kgWMly7k&pwR2EhPj5CbTrBU*=G0szGi6SYVP7zC1~5WYb?oeDBzl~e;9(s,cSBZTiU!5k,Wm[9U8=d5avXkudsZ3&P8FPH[z1cC#wXvEZra1$T]CwQBIVO2m_6/KQ.1N:!STZ)yCjfL^7BmzNz2cTtb9)XpRk0LEVo#HLwi*(;_k9cFqr~_YA0q7h=a4ZGndx0D-Wn/+C=]YJ*VY@rv0sw&!5+&Uz7A4*SKWGYtB3,V))Nk,IDsuqhuM!jj6KyEj6K=1b6K=9*3i*ZU4;,XiJyk[78GwdpkOD./hM15dbOXXJLjp=,2?vTVC_AKt-Co2]m[IK/J!&;4L-G:O2,t!+0U$4ks4(;%tpmscses?d0JDre0aP.GR6q#[RSeAG4gx]^.1-]249tKM6zTv%5!wY&l#:&nT#9r+fdOIySGtG.b[U.;Iv0:5mMhy)0fq*^iGziRiSb@7m:::vR7m*&fP],Tv2_^#h5/xLZ77%#Zvl_O0K$hCWm/21Bp;S^BK=+!BK@h4K%Za@2oQn,#rwrLbOw;)5(KhpcBuK2ac=l]/O7Xp25yxe0#N~YF(5p+47CDM0zhA2fM)ANP!bRqqJWVF/IufRf(Ltz@*p~@nEA3^2q/TK9osNWkapD*SW~wcI:ZeOV,2wYkPJv;]lXw02ksF70I!%vGxQ.:!N:w22OtyB2cSjp):s6DdQ_Pm4us,HAplK/G)Te$f]/h,7lSNdSzr.%fGHyfDI$Q73P]1!a?nXee~cV_Oz;66(&_M)h!VsE7;8oxAtM7Igp3S-5,:6V6adHqQ39A2Qjc?3hp@-bdk@g=9:W7T!hn!~u)x$F90MQ+f&~%BVS$Yhs0Kg_f&?kSNgNnB0ECPTf)X$;fRwf9xE&2kCIYs?0Pzi8AS4O)0_$3;n+AsHVi-Kfh+$*@k%f:2fJi@k5)3G8XhK9l8:9kRmJqQ9%K(u82b~yN1/L^/)KC%,wgZBNfh.5tHViG~:M*hac*4j65ze3rDZnUIC!9w+BZ30ZWQYj]cvy(*1l=S+0U%GP,~.Rk5aX=nao(T];=$wf2m+os"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block012
