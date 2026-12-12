module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block001
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0^8S*0s#iP5)cjtR2~,-05n1)r3ip$yZ+#X5B.RYrk)gGf8CHovs5of0zau*Pj2-PS1Bs[rVFXGQ7IK=G[TMj0YOD63W]Gf,4)7@8c$:qGzl:Z9L6?7f[6F)w*e_tQ%5uIqVtiByh!ufrQS7lQzu/hdGQrc1M#/0(&67mv0j3QW[,:%k*P]gbZB%ws+MTsOs:%QK%d~IvkOE;X)o8CsJsdl[U,~=FHHK6l~2U~pzNS_N%@H;y78qfz:ig7O;5GH8in@99YR)P=~6@qug1I::M[O3HBYgY:JrHOu)gwx.XuH[#K1;WD(wrc3f]F8Q%SleN^8Zrq2+ynLe7v1gAWCLcTt*dvXb@f9XPe*T5kX(R1YjI:MEQtR6dGksF+HF(.,zp#&%K:jIfwXQ=b5DsNgkEKU^Wzj/owh=wo18YV0_8/PB*3S6t@hJLZoXIBqktUV-;tJZ-[ec+^zbuPuX6.Mtd03]$S?GDRLb6qr0?)=EAZ9ng$Gt-a3R6!GIa:#KcK/_N.$u6m8zF/s2rp0CG?93F65%^TO?9lU:R4!G2hYkIC!+,9o7#z+kTap;B#qiM;Dt_t#g#hz8QC@m8gZQ^6UyAFb-j8_unx/$Ii:K,*J?,pGS;[PO--ESZZrPIWCXzLj9yA1~DCO281Sr-874ui*b)w3/TcoB*X=x*n@.0]%RR@Qshm4[tKkSoJ)&G(G^$d4MEx(2j9b3,gP/kL%-knd-)0eSL.3YDA6;to5xpE(Me!rGt=KwbP*^Ca8r?W:l&EQtS2k/j[u#LP(9JLPo[gc)4$0Yq.~.aF]RK=.XCWCt:-v:LpG2Qf0vCIA;fGW-PAa5Xpb)mzH/XAy#~8pX^)5H&knbkU/2(u0R,)o@E]wLh0hIuNv&Lr6W70!qkiw/aO=ytP_&/[GQvy%^8A1sOeq4yfb2(pPs_N;an90#;%OAoB^mX;f0p+f*QlRwCmf1L9q*Hv-N2u@zQ8:Q)$b&E-k2krmc;?uwT+hF@T95CEYKto_,UKmbp@L2qCaHhaVPGwiahCrHm!ZmD!M%M9%p$])B(s:EL1ZB*#xa2fwmOBGu(IVW+X+Gc^c!BtfablHBJvfpTeY@Uk8$m%%MP&SxA/Fag^HU?eNr?*D$-YP^_!#4P,TngKJT$;0;5al*mj[jrI%Y5a]A.5PR%HXMxw?ugC;qTwTMI)UU:P]4Y%/0C_nzgy1c3w7]d:p^Lfd;)H8FnN/fa7YX)Z%?:!!6l4qTD5y9MCog8mM:/psCn90Wzl8C,Mp_(_?FN6,3Dm/ElYtv%D&Pw/!CJvzyYPqLaYG1_gBmuIaPoQf&fi*ocgzM:T-]eiC#Ys&L.0sar@5m-X()r3DfVDL~+N+qWbV7G?gxn_X[wXBRan9UT6Y$znT]ax,~HDz,MpG6b/kwT1d&#HWolA-pIjVB8RklT]vHAd?-8FF;^3h#h14(FMdQyDU&-qG+lm?=QpY=7/r+,#2Z*A./^Kv.2=BkV;DS?nL(Vqnjz9A]Z*3AsXSYn%N)bSpiDmmq2B#bR)g#emO[J@E_M&S$$QN[zi+^y,w7Eg,+3f5#OL*ITvS&CQ-]/h+NX7vFZ~LTE*x7xOwXntnM4v+cKZV!$r[QaCL%]jkO!nAJujW9c/7#EbQe~8!nYaOfXUf2,pN5+vrAdY~?Dv)UDl:-_p.1HMB~1i~L[$k&qi^DcLI6nOS5x@yyCT0w;g1*T9IQ=GmqaR#in,fyWZuB7/)81d+Gb7naYtmM6a=-^f;01R:3mdn-/jD=$BiItG$tB$r1AlJQ1X8btz6B-6]gmj.8Yo[R31wB0YV/H:*]$TPJCcyuuh07X"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 3 1 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block001
