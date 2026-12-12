module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block013
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨4895, r"00C1&0RSeS1q1?ELsSR]LI5*Wo[wKal&8;2^8/xFe4iJ/pI6cI[]DO_wI#l~(Ew6xm)UKVzty[JVb,;TV2_N;8(ixa)uGau8(,cJ&LDUw8C;O579a[[XA9&AYr2&8Xa3QdK.tb#0PJ#^@bcCPA-?K;K.p4b+7bis!V5c@5IqbJRm#HLVgR6pgXlqN@h#zoStiTk#?12(C66#iJ]X6oP@=25Zx6IG5jGGG2GBtG2uUUJdk@T#w(ZpijZ1C&F=rqzAi5+:Ows^H[/N0yYz6uPxSMo.eY.9-T@Yvc!(!I-fj+mLWEX?i+i(E=0pV]Y=MJyV4#uzms94.Ox*G!21+c&=xWm^Ky!g0.Y_(#SfcW#d0FoW($h9H_Fbr-m4/W*Z[&ev2!M4TXe]Z^4Ovxh,r2yi=ebBfTL.;pCRv[9jh#,asr%~Hxh(9*%MlJ+#+Yuh~OIQyfOk4p2TmlRMBC@s;9Dsa01L2ss2g07f!aT&2K)A6Bfps0R1Qr*iHsXkPw[U9Fj7:+^7csy+sJWV0YNF-UH5;#!vLOH4*d75reJl%*g-W.JUrE$l[R,SQI^%0w.Usro)C0(N.7~o;unU01%-*E*z#k0*7Nf;MGC(r1pe-kURE8ARn_XB[?v,&gxj-J%@7,#PV6ZwQu:i5li*PV^(6bFR#Fj^;0O)ECr7,6*14KJ:0R?&31V)5AL/ZZHTPyIR+nFFZdjZj:a#$UfXo1im4nq#Y4^D8.;MDUi&m3Y7(hty2p.pfyTd+Zla0C@!-6NlW#FauFv6)9jab!yY2XJJ75?/$P7sLWW8ql$zV182k?/;ao6Cz4B%ot1r&.Dfw21*vU+v=xmHb;@ohwvA~xPk#7(FYn3f)AjD4&-c&*wX.@xB+_Xz#;uSKtLa@-NgA=z=1@NvRjf69mznmNu~oA#/[iI[~iH&N[UNY3Y2#zm-zpyCSifqxLdMB=N!UfGNvm4G-Ba*cSdZ8rxF9e=d3Obkg0;K4L8k]bbZ=1/yT41C*AA,NX=k0*7aRS7!$i_WPpN2;SLSSJt*nF02k*lfPWZ);hj^%G(iLl+~0I%(RZjD4D*DZ&[+3_h,..dZTZP[GeY@WhX&iag0kox*+n]$#xmUq/eX;_/*;sq%)2=hYR6te0=M=onnf+Kr7+PY.d=5]P(cCpK-S=_7v@+^0CG7@j0-eek?#@2S5ocSfjxbA0_:Q:]3Rq1NQFDKyCQvxM@y3~1XJRO!UMsQF(WY@,H[*?yeqNC3~n#3oFE=4(qdtRe;rVR1R+n^Xg~xxf-+:h+Y9OkL/Hhije*+LJ]kmL%y,TJuHFIg4-y_[0M?PeVh,=hH6p8ocuTB~cZW(qZCoN4K]Nzz2ZGy,6=Yd$Kzcl3J4bqS2q.kpLBJ3N),eE30QhNw!!c;)i&/OFy(k)?D8RL&f:S@%qSgokohk#NU]/B20enCdV%8[/j!F&_EoERG@^2YDBfxf!1*~QlZUOMr4~Bx)widGB9q~_J5XXUQ3s=J,bfON1-7iARTEiNF$bs7YtgHjEB$LU,c8:grY-cnRwZj0g!@PMq3t7+y%m6+aAiX5D0c#!kV35HkscVJ,:~U*0h.D[xFbf.l1CY[HuNvn-JM*P5TWkW.28i^[X?An3yddoqOanB7z[p1?S!-rR0qIsw&OkmHd4OD^o(IJVA.$7x0pr?+0GJ:GsCeGr2c-iZ=&dC$ID&8[f(W31A?2=okcd6bhp53i@U_Av!k[8$+r]GZtm:Mc;OPtX2d3M#Oi6;/!3Z&9;!FKZAczBti2mHDgDUf8Y+C*qUZ~,:fH(+1S5eh~3J3*#"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 80 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 80 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block013
