module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block013

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3055, r"2mw./-_RF^.pkjb(*(x?y#(F@(FD*0yaeV1(geN))&$f9.OJXZ00id*1OoyAMG6K5FhxT_4FFU?O(?e58^RXrh/3Udy@FvEWyJQQ5(4[GQQq1hL-:b4JWvWx0!FC!P!b=jt*AhhFbq4K0Sl-KxmvtPC)5INNr,=ue89]rp%4fKQOY,!q79&cAP!k()gLlq0Th%r2J1alUOG.@0T*a(0ZSX;(nth;47pN.5W.j91f(GegaT3[2?N;H=u8FuBou=K0eFR[UJxT~BtS;o0C)?,cnShSWUm[gH6)_7+[%jmCV2%:Idw3XL.FJ%-JM:yK;pGbASDC_grqNO+$AA.6_wf,0s!AIq,F0UNdHg,NdI?dc:j12,8cxR99,5wRv-J]8)haQflCL,DtajZ&2s@*Ne?X4m;zj3koL&]koSTtPzxbRCd!E)!4$:v0u$uajF?xRt5P.~e1fEn7;8jLM&B]:DS=%75)fodvNp-fh#VNOS&NIcy6e&p!2mIU![4U$4.G@aJ^kpG)KIjs3@VCfQ1SpSv2YTQQKm.SW.OwnRpKBkgTxnzus_%F&l6Dv.RNw#1dLuDNFX-1Ap;MbNZ%yy5Jw0&0SBoSN!vsRi1iu1b[I-Z7(y~d^0J!2LlDbxm9T?p-1Vr,II::Sz+X[:P1!~XAvc&l6L@RXW/AIJpp&%#!x6#Cow7t5at#AigaKm8oxVr_v.CB3K-SUGpR_V0pS(i?pS(Im2i!VD4Kxsa=?c2UqNC^CJs/tofJh(]]0x2M=bU5h*+_7tU@gpxL-z0WguID96*Fg#rYy&zF(4Ey+/K-*7@,aAfdL;da25mx52GV$K8%cjNb)iO0k%PCNQgBC$lgRv=n[e9gb#Lrk+Cp7SWpMi$Pz3,0bxK&-xjfT=XW]rl[^j[CLt2:q:$POEW$ULI5ai2C]3t:d@X9(a7iqo3xg9$XADe$,Z3%(aKy*_V,p_2j7)%6?Kt/Qz]!^SLK5MD3Ycc/;suDzN;B1aaT4Hwz-IskDCJ$%a-~5OS5ORS$p$nzAOo1rncUAi!8EF:X))7ekO9nRKr]iJ!7Jr[6m!u5R_cw7qvd=O-7Am+m^sEw2IR50w;zx)5HAKZB&lP0pdDroEa[)Y0ziRL0(%SOLI;x]0sx-e/2@fGyOscf.N_=-I:jqOe4sxH,jKUYj0!bZii=.c0esB7RADLVsC;kM2w)N:LKwJB,Qwi~0zidSMGz?myqf*b7.sb@Y[vZ#l*U9LtB5yT0:z&2qa44aj$hOOFX]kM[9RCZ.N^&fKXG:l1_C:g3T221]~7yA]9xn)Ed!7X2WjQu9DrZrasWUK$OZl^1Q9F2=B~ib974hvI.@zHAb:~@&EVlNgc_3WbC;PqLdJPL$^Ou$&Q;rYWe[kThy((=5PtyB0s+JPfrP%n20#[-830)ZWC92n%Z=8RBn9:WDh7l/sssV%UJNcvY6EEyu)ZTYV4ou9U_![Mfs@br22dffgtpDzTnGyuNP%czP/dLp0Ja(%0=!F^2hpLBi,v^k(,:Jm%wc2!F=/x/Di%NwXbSf#0l-KEz8G2&x#4664Z%.V00-zut]xT;AfyH*9@KLb9pH^c2r$CLP]SuESqz+jrlN8Hh%tz%j)/rh2#S,04.r:)sR#)MLWVsP0U*Fcf&[[[I7e@^5Q%I:nCU=IP*a3.@QIT1RZ+qrg/ioS6XaR^1BmG]A^NJ2PU-ZYP#chQpkVo=L%@Zzn[$teUxDpSqEy+v%n5?m$pI)A02"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block013
