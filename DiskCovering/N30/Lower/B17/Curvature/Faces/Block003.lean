module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank3
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/AaARiJARdgaD0swPWKtD289mTd/F8.p:vx.#ver3d]=c.Buy_h-0,w/1;03gJ!idih^mlB%Hp8=4$;zxAD$ic~/0D)!7fP@fYR=gu@tNaQY2rrFD5-V*LUj;8c1yaWHH9v6sY5+mAMZkh2yZou6xpnIy0R])G!FX3,0SJf)G%Dv42lTpr3~eG;5hG9n]Js7H48,HN57GUv(/Z4wX=G/Cce7Y6pX,k]0t$vR1Q8/palsjIt^hwwKE1pqmOTIn2%j[b:j4OW%n)~uF&F&m1QsK6fI$(U;;~%clJ^^LgYi_*0Il,;%:W:XMDPBL,C[W)03d.cnga,p[()MSeF3?BWLjh%6b6=nrxK#Tv-qi-O9Z-uD%Z;x1RpdmKmck0z+n)8H/dX&P$U]?K[^9OfCE4Pff0a0VZa37C0%/ye*PBhKzlTcXb,BBTfl,MJ,y@[;S-)H0S5#4AdC8DPzZA1eFa^Sl6fP?Bx(RbVuXOggXMEC#,VUx004qE5E/jr+w/$[:n:_ciUS3_FbE/c0R&A[lm94Zu*QG*1PeL@2$84(Da=;]R)Q:PnwaIGJ?%s/gdCp$Pp..A1DK%6?+s[03.3(C3;cw)HlhC*2dZXND~B)#0wX]OPlKWXZyazrL+ie*0Pp~V5JW*jOkd7$kJFr2K*GoTi7J2)F_lDorV@)pTZ$qaP/M5@fPx@mV@WF%W$ZBy2i;3#2$84(+)0[PuufRlVqMQsG^U1DtpH&XkNfm4mohrk06]ue0RkjyOv3k&q-sypgAkvZ1S)@43;cx.GaYsWhEgGkC~6*F0wX]OV4qL]X*mi;5LwdT7DE7oS@BAy3tOOu=u6y$0t_3EAW(;VnB9QEgb;J4Md]YTM_R)M4h9hr6JC~C-e!~,1Qb;@!YL[3xfYdxQXv*dXQQ]UNYns/wU~kgLOGwW]9QogfB?-yBSMHiY79XF8^&e)sxi/aLjZ#X1PFi)A_p-+q2NOE3^@@oP:9e1pKqX09*$Qk/c+H?2C#sPKS07E**vHC;G$E~0D^CIf&=uaTJJ$./*eg7M)9*/2sMNQ&MpWMO8JKR@!=&Cpad6]8UTS2M=Z4;UxYV;fI++d1V9F%1?)GdmPK[P7u+!DL_&pA7_V$_?h*Yb8z+.b1B6%;v3v)Bs1PC$4tE#FjszP_2spCT6e2S)cetKx]^H$H3MO1x+vEWRz=ZR:OEjqf!YofdLC.h@3K1Frfla;~]%!jp56E76BQpSkiC95[z9Hwb8Ft@J32n)Z;tot7ddSNOMa0s-b?rJfD0YOwCZ3o]dSDPm0R%ui:M^N4JHo:r4G=Zp00#&H03i;$k7P0OHu_2!Zb3Y+068h[p~-KbK]T)d3]nOW*%4vqfN*ohm-=3!BHX[19RO;$l]$Gw&_,zUjX($?D=YJTh3#eiBcr]!fFRz6%kTmqR)B&n]*Z2?%?l.D0S3s%0SJ+(aY)&)x3R_?bABs$0ttsxVOJ8sh+bF$3J&!L]1c$834Urvqf7z^P.fwK3c#T6kb2HKAh4J@ArdtJXX^MI.c/EZ**zK11YrO]0SJ+xGe^T9N3geW3%D:$"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank3
