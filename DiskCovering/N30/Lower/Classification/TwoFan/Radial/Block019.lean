module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block019
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0^8S*0s#iP6A/&&B@13W0AoWVp8x/N@k8rZPhya.=7rY;&kL$[a8/tNu..nB@^$$FsCOeE@9bk+Z8*N_vC?%]n=i*E%^msdR&_ek?PK]852yu/[l1g%+qt&@DKHHU!]fkbMxRxVt05+b6~UsJ1NS2wM8senv2MAkcncX=be4QR17hYJq/j;F9X!0pCg.ArW_ck,-V8zw3E&eZPFD!]qW7/SMU^Qm1fuS(&8t;XERmDiAedd6N)5E:jn?b,E8~2$myM&D]0SdTmG74_fin(YU76=~B):)hnz*Lvx7cL,r_i,DK~.X1m&bl:kfqQ%jY9kAPa&&:IoqlZBlBwqzMk[7X[bxraLe=:vCVk@nrAc$;&?L99QW2=%B;~otVSsoA/3q5m=$Mtfm-2.FcE%$g5WSqQZ*P&#fq.J.X30p=&_Uy[Lh,B1ji=xO&5Itjv3Pt@Uq4SD_A15]xYLyDfO,_L(d_5Ql6my1x&w,JezUlY~vNkO0JX7oH~b_kKa[FmQMD2&jb-4pDvywM=Lx4]n6+*NK9@bEQg*79S1zSwq*n$1Y)E55gl@]t)nkIlbarT$@QG1klW.rp8t;5KAX+/tUkz(#~,eNUR0dWxNFa=L8YH4A2cd@3F:^2KYv+[eu7-.;Eu~Ve?AmLvw1),3E$yTAyZw=Q~~$*]EE0&cTb/$Kt1[(tki.(rp5)$-9XkP5f)ENP7gwI=*A=[wx[.xel?EpL_-?kXb2WyHx3X&9%2CBD7ZHIZ9e32,qL]9ifZr]XFHA)8UVs1b4Ix#gQAP]BCDAN#?p(MNhj&v8]ag.wu_20D:w92MKHVWjmiV@oJ[Z~7ZRH~TE:d_L=ZV[v39.KYeW(NK2S~gmsb=pv_MMNM87QeHACx+@aIxD*?T2(Y~Z-Nr/zU2B3:D66#Wk~9fLA.M0o*Ibdwaiatov.@rjlf@&]RL+D6ypmkc*ZwKSBWvlJrDX^HTsyzi(?WyJ_vp,S2:O]rQ;)nZzvtxTLE7iV+A[8#0BMq-/#VfDS@a90yKxa0]SiU.8a-2Lk&$&kW^f*7B-XTX-kl/(mYW*T/**7*M*$8;0~L(u~50VKA(fAyCcOoi,f6@i[=zIP_R!5f4[WA~499n66$W$*BgknlR-El0WD7zw+gFj9y+4Z@?S.-Q4Lx],,0Vm4p8Iv9$/lyw4[J5fRvJ6yOeuviJnj:-NaX^E(/%;G$,;U4#f#lqs0;!xXZWM$2E=Ch6QR6R;$GbD%@Y[hl~BQ=rMK$pim$~sd%)[-yKY_q6D3tsBD.#(/w;.C%H?nxy1HT-?]B$i7w0=%#1[nzj[/*3U8X?-**dMxq]iENP6#kpu)@ny^_SBm1v-89*X4leA%/*a4v7%oy[&&J,l(ePS!uxKD=Uy5/p!s!d@GAfQPdz8hOFr-e]+BNYdtG,YyHSG(IQ@RPr#42=1Wxna&Z94ZnXH1^NQLQ:$oIB/Bo4!J@4e3-*=NOCQT!^c^W?u67XPsvzaj-Y,knhYB7o+FnLgw/2G,r*_K_@]Q1f@n#kCq0At(.^.%uii/U#74Taw),^:]#rm1$8cea~t%VX~xdI(9IxfHbV)v=~qY4sRjYAnQyFi:SV=qcxcRHi9=*+vLDYc3xjr#n&FS,)v%2s!-zhQ6Dir!%$XKJCdD7L:enT+rnjVPltqmehSN[8zbGddI^1XihOWAe2DS;0q:m(OPa:L)&pTDl6dEdmBU$FTD7UqRxul,30.siQEMhG0mh&TDvV3NMCWQXJU~yejXzuOID#,l(u(+,H@3YzPlhi4i+QE.V[VH[;t!khSjrD5itcTeCHkvB%vdAb#acak[T%S!W?wF:sG!+RNF=(HHQx49qJ@JsO%Hi2+*k@G8FxaQFSqu:xI]]d1M/U814%bId*3NuzP,umBI@zN98vVi.3u.AHjr@XluQl17Cb^]a??B(k(f4zoU1RJKQ*p;W]gyX7P/ZH6GjgF[kwQ6ak;X^K*J]E$sKGMQfNl?Mwl&EP"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 4 9 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block019
