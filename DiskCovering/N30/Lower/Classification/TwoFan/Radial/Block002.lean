module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block002
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0^8S*0s#iP5)cjrR2~,-05n1)r3ip$+y3BRzx_];sA0vJ,_hkwtkn8aK#%4EliPPS70O./DS:d!6iSf#$f:hLj!-oc(xR8!!$oqXUX$5IodQebhcS)%V4vncuAWMYRMFCdsJzS]ZxN@oDR-E36w45b9&wD6fclnd?ty7.;9Sq$+4HkWq=tpeV2k^?DQx-UlX?5hP$&2)//0eUT1)UosxJqjeuBC$?T&YbcnAaty+I,[.AXUo%xYMl9-at=:R1(l3,0Z=gsip^Po.=rYj@Fes(Bt7RQn#pp)8=:3,1;3HPmdIyaalYu/cv,s5enUOzWaxsWX..9]Jc5Ea=~VF!HL=brS06DKC7t(~DlYrtkn.K/Q?rqN%?JL+Gp4iG-?RGOJpeX2*[59*/I?Hk@?Z-^Aj=hiF;[Uo96O+-/xeb]yt,l/jy(u5,up?GA&.HyPO,K;,&pHt![bYGU3Vmcghz[wj%xDc5yzB99#gOdc^sGc9lm/tdxG.Cf,*c/4T9)xN3.rD4wXJx1-Hvz6mlSL4Q*4:&DPpsC9a,aocxTxv&,y-mv+GgV//DDxEVSWG43,Hw^?a2ltnu1Q;ftpNQ0;*HuX7I]]np#MY1w~JDY:?cgWF.uWQ/]#o6sCd+:)jgTRy[N#Xf,aKtmroJnqpV_b:=*vpnB8W6WL$KRIu9M$R;N6S-6?An#_U?xjH@tNTcqa4RviQ@knat;0eSL.3YDA6;to5xpE(Me!rGt=KwbP*^Ca8r?W:l&o]0ZVF/TdgkHpP2bj--+!hRTKa0!1A9LlK,7P^Bhx(+V1076s==q]~/)ZfU.A1mR&h[[bo6*nez)a@@%hK--H4jrY@AjtDdt_CSG5ouAMkb5R]m5^tmUg63F,dUXf&Sw0odNO=GB8-BJ2UL-X5H5SJUDd)TIF+o-NIb&CT3&OYw$%tCW26lzX15CMM&MmW)_-cY9ZJKF5xlIuyohV9]F$qIxXbYy!T/N=?[J:lXaEWK2rc]qGMRXP*;pFB6Qm]XH%z)3.-HfL.PY2:t:pl2q##[!I1K,(CW=@=B$LR_4KqQ8cq@AnHf&PM$#1MdHdy3PWOW:D&x1=LI=#W9n*z$!Q:6lA@=ia80h=GGs~(NM9cyHhh-o=LM^&b_WxjIf5ajCy+eP9CR,%?JcQE,vqmj/HcP9)#@IZ,wYjanqh&d~6T+R+yNP@^n)l4$%KN(I4Ck1%1mR_6F*dL2.-5:6kjvQ*CRcue)D7@YVepsKtBsWeZ7+@TsHRlH#he281N[~Cc3l7R_!siN4&y*OefjtTF6JGsR1y5ok&~+TveR/pfIsU1[O4YQdAdqa/C;w4&cI1LZ@]Qd2To*K4#LaBYML(k%V2.SnjNWnbF_!h]Jynd;pubE]l.@9EII!ZG8)6Y-Ovbhx5^;#O?a&/if!04@=LWQe?2G*Rs);;1A83?ElRevk5%.m8!w7U?,t-5qjHzi/G#!t;Q[B/~HY7tu$iyRDR^K@UwhX92y)x&F0&awNG!Mrq+0V,/T!O00+E8C6c8pi4]Q~qV/R8o3QRi[~a!h(nxJ*GI7oa,F/d4X:jh^lOl~3Z/i/i;Q:jfu.YB!^ds@YXRuQbL#GHR,kT[GoT-G~K+un0hy&.x=+H!*&9$~+ZY6v#Ntw90q[]9mm#P#bECJ0o=etj8,A0@o696ZlB]-6zb=;HUs6s-H*T.B5*]LB*CpP__Q~%V*;*Q(+Q^y]iHC=aDObm9[CmrLZi$11T~WmhxL2jvy+-B5?0VZ.SOHhfnkpK_XWdZn83COr(8UXK9Pg/w/&~0ijp"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 3 2 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block002
