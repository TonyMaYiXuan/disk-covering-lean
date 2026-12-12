module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank9
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/AaA0849R%0O[0surspdUg^S;+IR9(;Xh@b,6/2#O?;KIstz#cA(tb]7=X6Nm&C5C^JWgRBf9wKAr)*78j+AP[z#AS]+nkPwJK;![hp57J(wAf&OSUKRX62t*(d&qbIpt~(cNFH#goNxu*X4+sPVy=mY3FGSXQ2,Fsl!Xiuyu8S8y?HF0$*$zM4D.%bm]=?f)(+HkyA,6Jl06_WJHv.TYlg8o55wpcn8j@5!LL@XMpyPgkM=EPY+5KrR5flJ^#JWrZvRG[0L6TYPJ@G?]gh.%]y)mPJ)6/F)uaf%-4,?1]QIL$(;jkX636dXa07nD=7$b.-f#M(#MFXa0rQn$?LA^G70shzkFo-29*k=dTJU4K:T.Wlo4uF6[)BuD-@+;J(7hb[h0R+f*4,h&6zqrHBE4FPT3TtakU~~imA^ybJa$HCZ)G@Km*(iQbvS3C/)&U5TK9Hu-lRcB10t%V?7zjjAsme[&hN$^]EH1^(gh.&inNAV@)5%XAOH~8.4,?1]pPdGfZ&J0nMu(yRKw/CHgT#O!YX1gZvXft=f*Ubn1M9E/fbfDi-k~+qGT~R^AT/Bq-suaEiKTWyVJ+9VIhkf*3m^^&Y5-?px9B,278ZvK14TvRy#Vnh&zK,~bF8wHz,Xtkln*6jL5+01kxJ;J0tp:wxClg09lQ3#ercf+MoD:e2$8a25Y;~&T/O^tzd8nOL]I@/bOcZk5-lTAFcb1:HUJQH5H$dMUFZZNl!U_%;/Q7D5C^e4Ac%nYW%]/8*DOr2-I%&TA^$]:Kg9;L?1;!+CI8j7Suhbat$@qdG@ql_JJx@J0S3!WzziZN0G]+rIgATZ5J[dO0C=HQ3;dLCmi,YRjJlYpORv925fWe!2Y4z7D6SQz7[SJ~/l_:Wpql&y0w5lZTf)Er-rZG5!?LA%A_9d[GDRp14[;1x.HNj7P9P9VKtyc@9l$V%[YdI/J:=,]06_CxB;AbGB5QgTJF^@01QH.L3ni0;1R=X,%/j-ycBe&RE8X!%ArU^b;#p68plnmE#jXEJ75qRTL;9wwn?~9$soCHEU[2wh=jwVS+_!G*;fO$Yd&ROgCj3AkJRl+w@80RAyOV+PBT$c&-PF5Rrf/-Py7Js&ApFuSkzhPP&H)5Oylr(dufFi)0SAV6tbike$?gP7rCHZs@B80*0R)XA-0Piphr84]:U5TK2srJ]w7cgJiBs_L?ymmg?4~#*O7,fTAP[E8YRCeBc;.+1x3.Nt-Skn*padNsJ$F!e,V~Ix.?7^1fFKZ59!AIl0F(^[,9?h*8wD9z0C/DT:a&Psp:xb95H5md$O3:M[Gg)uob[JPIl)^upac/9)6fuznqP)+&8$=m01$FK4PXn%+._Bb%uht+w)v_/0t&qk7#KuQv!/m,&z&FeAd2heA@=:drtyG6;)Uy1AO?Ql6aa#cZS~^22gI2d=f=hC0A"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank9
