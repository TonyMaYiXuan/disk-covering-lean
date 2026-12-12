module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank0
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/Aa9vl%4RdpdC0svD*KtD2PS=TlIdjbA]).)b?+w*J(q$4x~?q_*~EP^OCn%RIsJgk/ZGcTqnO6V?95!5oNJdHpIPv_WtzNToh58q4x506L!&H;0TagBOduMEOv03cC5Hh_Uq[PYDRxduHIyGKD1n6r-_Uw]o9%pM_]6c#P.LCvMe0t#lEs^41_UrbPWAHC:isAN)?8h]WZ2(ch_r9z3?U,iX&ijV]iJdNDHGcTqn&JS+%5!5ksJdHpIr.xg1zeBVv4;DX!03!;n!7U?n7jiAInXax+BTxbcZ&?wYa0EfPc0[y*G0W6HYU0/e3)=2358y!&0t:1p1^%:5z#!&Knf2NfAc@JAm3.++/@_!or~wC2TmuM?5+jokEYEbw2qwG:Gy$j_WZ*#(ruM59?1dPf03gQ0z(Eo.3QI^zDd&qu1Vq:]01.[(015?XTUmgXls/!ZfDlEXurP=lpF~2O6#qnc9/pz&F/z0P[7]UlCV:9sA]H1Pjd$;y9eMxFSquUU(,a-6k9rxG7.wnypacl&WF#I&l^/z^W:]TlqyYiD=,zp:33W?WWhRJQMWngrc?ZHa=qDQ8ID(FM?UuZ1[rjcT69*oAMTt*ffh3STI7S!bQsbhSRhR=C[eK94h3~?MLoZB;)Bu4UR_X]8l9OB,iJBYvoB$xUfN0tfRVR:mHuo]ww25~/XfOyX(g1+~p#g))oQNCPwI2JuoB$vafM]7P?FQ!,&*n]B[Q&?QR$ve.fpQNu!)DtW]JP@*Pyz%iNCFWfp6W#97$Rs$0tt7?g7B%p0SJf&HSQ-lF.=0*1be4x6IEsb0ZV[(lJFm1W^N#OH2=%e$Us37=2szI?S~]b03gtC5hmF51WN$dlF*=nfD@,?Lt4Ag7xMsvKtT[zmgJnv0zZ$YAlW%11[#a)Tz8~I9@iBmNKht01E2s9p;I3u(,a.V.8~RB5@RS8pacl&oKzl4F9AlY0BBudW&s29PC)WC41(nuBWiMTfDlr&SMYfnpjZk.(ttKd00/GT0x$veBS,/T!3J6nz)HUH4D_tyHD&..]wl!oZBU3cqlj*I8h]W!*GZsxh2t#xr-OA#/Ku&d00/a=A_mUqOHF[64brRag&F[&,~d412o;Yl8ZA%]3GM+@k]4P:k*EO&:yrTpY%;HpMJ~Y%W&s3=AR!VpPFlLjo,LoIAa:WZK=v3p5sXE?B?*wK$uDro34j0~2!sg0v$Zq.G,x#GdDp]Hk*EO!:l*;H6a@gpLdfBWW&s8ipdk[92#r[/FewLXAg/@?K=v3pJVcnFBm?YV^A2%d3J;GwH$YjyrThXBj];1L/um?[&-kp6@+UX2)3gmF*=ixzz##s_f*/dPj~O;B!yQ)2M9Nqr63@w&JQF_+3ESJ)2l8R.;,)HY-=ApV+X2!lAVCoe1_q10HZm9hAnEE^AQ,T~gCu~0Jb:b7FOx)lY5+mnS?&Z%6l5$o9aG0I0twUfjR9]62;!8GSa-vaL*^U(1!:"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank0
