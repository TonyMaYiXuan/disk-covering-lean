module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block008

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3145, r"00C1&0RR_u1q1?ERYeH~Q2-eml:q/%t;ehx:9N-iW4?,pI@1?WHuL7s]TP62ser0mNxNQS0!VE=2!N8Ro,x+vh#rgx2LaSCJ3E]rIBdW]QUN6PIAd!UfMYKA0HebB8qxtFchjBDLI%PB93spK&p/2JNCb)jyB+5Z36KMy;I02u487dpELUU#).EJw1H3;$fqgxo4rv1L4zEM!Ku$oWfRKXp0z;Qz0-QcI2M~avJ)$1N5GY=r&YH*xr2rgPKoa%yLa03P+MpagU~11CfFAKab;1$0=$JAN5j^3Ts2]%D:l=cmGV7l@m[^W(Gv_EAW@.7~tk0eW6.PzpFOVsORtPP-.Gleu!ufzJ0U;81$Iu+I+aOAQq9SVUA2Hv53o[lh5EfpD1fD/lZm.g!Y8#L(fLf=53ls#OHi+)99^iXeo[~_y4ETwAh~.z70JLmgnc9)]AoPdP5W26jWF8U@t,$&+9QHtHpbEY@(iz&tJ/N:I)tGG%/;?-fFc5Xl3*,b(A]$C^tGj!oU/koKiQOTc1S!ZQa[_)6$LS7jO=-IUf:?]&p_irfkoNEr=f6nX0I@^A4e0@^fLkN!&k!VeL.vSA-P7cpJR9vPtbI47zJbCp[cs!sUP7Xbu~3K*LVyx(x;]S.w#*URC;16::5T0_Kq,5TD^!ORrkL]_m(v~v0FeL^)0YLL.pAJUKo#Zm?*h_-5(V/zmLUKzAQQTC1a/q5tEW:ZZKpN0%?lGUfGf,C9%_k:zP@BGH:W58oZbcG1BNHlC:$fRB.&Ij0VOuzgWFoPN5_*k5DbD4-YRZi0zls^A;gn=LJR06+JlyWKqt@SzNpmzswf6@iUFOkn;nt1Gq8]vgkh;+kP[$20:uF*)C*gz;EqS;l!0i:QVVJ_&=GhO0:uF*%cvI2E^4uzKU%X#LzFkvyH.JBH)@uu0Rf*N7uFck0FeQBBtRQ?NgI_6:j=Y=1fl?q+yt3qlwc&j?=l7#VL(1LS7sOO2:mea%s=yY3omO^2Ziy7tOCXXJ.qH/W&%&Imglk8K=fl_.boq~0u9C(0E5&K2!-V-Ab;Tm!2_^LBqBxvAaDpGf+Zk[2$F!YA.hVew2%u3hyq%?0rSWN7zqOTwDS,pC.e?F0%EVN#op?m2gNWKV=L#q1jS!k*@YOoRrRF+eQ7]U2=nQ,z)5^$PFRGvfSqgWN^gH2P:~!!(GHP;:[DSiN^*=*62#-JBtX6()eIp57uK4H?[$?^2@F~9+z6!zn&2!Eo#6V=hrmG!9e^L;5(tdeKq4r1-4Bf[4_pOYGGhcm:;jck5^BhtAwXC[.p[64NCkutpoYI(sElxrGnTmX#&Xvl5L)]4Zy*vN3.QV+UU[Ttlm%a30BaZ5m)n4m2pkLq%5M,7F:?y^?BN#.ah^yPGg5]2/CqWUAA7-^2ndX6y7LloA^zcts=I--v(0:E&odGL7z-[Q!0xD(hylR9/x@)G49vd3f3L78:+A]v+X8=JfuqnC*b[+k1pvDjKxH,d1pR%1KR5]xC4GT[KnoNKAS^+5h!B9aOYBZ+[x1a4#GnJ_kO!qcC[0[nl563C0BV/mGZpqFpdc(zkBv_3M8RF[7SM@yvOMZErcewI2Z#yZ,4LS)!04bPB&dLp5L+=JDv,b(pag?,BvcqqPKYg-2^HK[;O,K95N&-#0G"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block008
