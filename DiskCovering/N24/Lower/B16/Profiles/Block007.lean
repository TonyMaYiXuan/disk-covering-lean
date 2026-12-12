module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block283
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn]dBLGuGaED+t]h:y2Ab/6Y7XTZhwMrjOn0x;kH%37D1Ij)C4Xw=dBm$3sU.Lx.KmZa?y21nk3V:cMZ3TcxGY]&($UXo!?AWBCf]%a/1@j[FqbWBKWIWK9+!NS_n@8tIW/qkKEQ/x=1ojc)7v]*9xXRHM4&D+&k^9PxV25yGS#oV_5eb,?.U4^dI_:YGkx=x]#5-m_05PjnsYFZvumb:APE,MKKn1_9VFC#[z$68LzyKtoxDp=*Kwt&%Kwm5c666Bd@5i*T05K33u%Imf0WGDNKw_tu1i//U=c/dupb3xx0Js$50f51ft?t5phrj[pKn59*00*g&"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block283

namespace DiskCovering.N24.Lower.B16.Profiles.Block284
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R!1BfBmhH1-U91@^2mN3z[/DF=CMabRH5[;.KP3USO5bs-:Z:PyaN#a1:?w8U=8t@fR+]jjDi4I5U:LRf%9AgJ?(t5*NcM6!]7t0M3=O6h@Jsl(Gaat5.^Gk7?I5cTi7Ao5msEA.U4^dI_:YGN6^;76WoYMTBae~N70m.ie!FhA:0$#kegbier89_#90.Z*97(wfD5_HfGEfz0~b&M,~bH4kPLtbr~nMHzzYxrh%Nz$0Abhz6GR2vfPH~8BJd2lsTdan9zX*~00)E!1ONe.wSh(f0it9827zKw!Z9fTLPbCk0^9UbA?^R#QNRF/08O"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block284

namespace DiskCovering.N24.Lower.B16.Profiles.Block285
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Mn)VOBLG80-XeR1y_%:KD18WDkOFGe-sD5;Ke)03%oYG(02&N]LChe1g5V5/KnpMv0Ax]+Yyf5#7txSEK-^C+1=SMT62XVShyx*jgfb8v[I$D15oB2tToc$wSYMkWh*qgYCER6bQblhG:/Nz@:n/mBf*~?y+;Q_rM[9gnLTwbA-GX0]I=K]Qp*D/9VkwjPl$UT%&-~@njK~H,83eEa3-:t~8VkT0028A;37[g0XbG?$WH1EKfMhKI1ppY#f,)$?n4(_0fEg44%:V=U0PLIq.i!=0F=Q!e0qYb201,q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block285

namespace DiskCovering.N24.Lower.B16.Profiles.Block286
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Ra6[rBLGuG=RtBIjVv3@L+WA$fF-(c01X5Wqac722Oj@%A2t9pzy^2ZzF@%:=By]CU.9yXVlDv4fJ*/ZMYmW$31MIiTn-d_2IgV;VEISD0lR?]1[tv3QIJDW+!&-Yn@Ji+W+v8L-GqOU+SR!ZQa+BvA[%hwh.60]WhU0Cmzojuf@o86YgD8/$oeu9A::QUp2B:K]Mi!VwMrtw.10i$3wTKm210,h00x.W84Lh32oo~kWefo]08B,^CBP3LxDTO##$*cc5Cy/17^0A+KTHR_u_4Y(U/fTRL&X402o1mh5RgOYCIf(8q6Zt0h0=[01Y,g%SwIsQFNPuj0GJ_6w1.%FFAz)wkOKn%00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block286

namespace DiskCovering.N24.Lower.B16.Profiles.Block287
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe:cBLG80=RtBJ,rn%#RH5]93/0YCiy&R#PzA&LkiZN.!VAa&0Kilnu:mYB1sMbY1^eVu83X3HQSbr%68aPt7.:SKUH_8[$g(BCC$N;xzcxg-tx^_vxXRHGirx_KA:0@GT$=^if[k!PYgXhtNcuYyh)74#A:0$(l$%.nUT8.r3G78Otx_NgBk0IYXaRvUUoZiHMnMb!Lf^BU213vV00g+m0#E?jnF3TWn3?Cj6arKUG8TX[AU^e67#2WhE(pk:1:*:S*8pH(H&1]U=GMFI7;gkmkx&G^z+3?4Kqn:uh5!+y065Bm00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block287

namespace DiskCovering.N24.Lower.B16.Profiles.Block288
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MP;itBLG80=Q(mA#+2-kls.;rPyw_Sm-h)=y%@[mm?k.VK:4r%J?(L9/J^rmhrk8aA%GIW35d7=0s$,lF&5on-3b8C?:8=C02i5uiUDOG,~#bNxC^hpVk!ZQl!tInMnY^BM10JPEKlVAiEvM05n+C8q9IzPB!@X8jDj7!-Kd^D+TOtqF*dT~1qdP&)~(2QNVIk)L;j~75bg/;%1y0PkD3u?AwX+P15CgJh5#9W37K#VWk47N0h9.PfB[WV0G9wf!r(rJ0~wGjWIz[J0AL@7a3&Ai00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block288

namespace DiskCovering.N24.Lower.B16.Profiles.Block289
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn?cBLGuG=P_YD.X;Bkls/R%&-Z;PIfM?T9];Mu6=V_XCBPX0H%37KVhlb2kUndGkAMx)b9_(?VekRFC-$mqG6G,$C)NU7H*MAs#0)+F59]_VQ~@_@xEYiW33vb,f@sq(YgEKL33=V.h?9l$QXRoP840zjA;9SgL;Xzth@Jsl(Gaat5.^Gk7?I5cTi7Ao5msEA.U4^dI_:YGUr^YVp29xBFPQ$^qacO/IY0&gz!;Gt!r%,92^-iYWCW1FVrYQAPzg]bU;u:@!7G-l$WQ^y0AMNr3xO~eF=?w@pcsQ7z=!5C#GnB=qyQHJfF/mU-0%O]IWPtS0F5F6vQ!i:y]1qD6aZXd5Mp:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block289

namespace DiskCovering.N24.Lower.B16.Profiles.Block290
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW/+NBLHJX=P[028U5#.Q2tWCKm&EEumb?W/*S/pL6?V/2hDI2=Bz9qy21/qm%s+;e((_OTuj67sDYIL@yFC&ECUECz7@$1kbdg[.X,;A?B7^X0.VA#1@j[=!a[k84&a]TNcz.//7hZ&p2X83)hQ0(y%[AlQX%GKu%C#eHcYrDQi,s;%F!?b,V#H&+!&-qA6wWV2qvt#t-lx-/.G+.0fR*)3cw4C04@ib0HYv/0^8(RQ~@^H1.3+Q0%jw[3.ZFC5E4ot7YTqcC=~bkz!m^7z+Vdhil8qEU=T,EfVmM4Fd!YvK%!j$$^Vwk6D(L1A??ZJ98dsU1_&,_0AN)@0:Ca,T@jZn1^u:cLZAYZnN^S6Qvt$,:cGcg+i(Km;U4Wl005"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block290

namespace DiskCovering.N24.Lower.B16.Profiles.Block291
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@]uQ#BkKGXO+H=SgxQ%8w!CsYB,XFxD5/z[.((,~#nna1vO.zyJn$#gHrn=C-e~FCYe58BlWw64@t^Ab._LSOJEk]agbU0A7rN7X@4jfD7BN1d:Gm-GV)+h551;iq$BGw-5U;A/^/93AY9*mm/2o!9oaiwX1S%QY]?b6WoRrTBau4BGHtK[IF%?PhuE_YLuIBi$+2%Kw$*T319[,02e;87*UW,1_Q)WfB,YXfMmcUfB;(P0b--P%Yb6o7)$_gD1f:E0fZ)E0ckQwFhUQ2I+95QL-%o$A%H7]4,O9r46F$WKxIfM5.&xj1]x/X1Rw,fN&x?hKoq2uNhFX$EGV25K%iu,0_2U2azH%fm0$n]lv4nJOT[2j!5E,[jxvC53~m6u"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block291

namespace DiskCovering.N24.Lower.B16.Profiles.Block292
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$b~79rG5_On-U91[(kVxehs/rv02r,O01V8PKzIpYG8gw2G$C97FoF4i0Ay7M?8q+l8Zrm~GZnxYkUw;+FMtivFQGv5%isfXMSv2,u;:(0l$W;CjD$UEkIcyak0O&uhPWrNA:n:(h+;%$B)!H~6p,!V@6d7~:n/mq2x4X,.h]W]b^LFl4vI(gm$)anq&-ew%;SRCh:y&Vkn#Y;05CEE5k?5S8WsRdfHWJxKmbmbKur)C7J!/-85RJVjK_*x07)]^Knev!2G~^isQ?u^BM1cs10z*HZwSiBI4M]Fg(W0FBpQu]q=/.Cz*.41l=NirLI6e-7ztq5fYC%CYAQ7lOdtnvBMQpOqy^9%fGvq/G:Qjcg+SssVJQF!1~j150Kg;643J~1s(/bWK~e*NX%GXNN]s+!y&(d@I28~AgaaXfP!gaNu:$_/kQFci5=4zTA.@tR9U/vwQ3wnefPr8#5Cga]5oJUb$]hv:0a"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block292

namespace DiskCovering.N24.Lower.B16.Profiles.Block293
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RYV*bBLGxI=P[01yoa0R!VlCyfHqVdN*_Y2J?(tkYydP6br_Q!%p80GAbi*W4_cD%b9_+[VekRV$Y2Dp0%9%zg1_1v7:jPOa1z46,nblLfDW05dcpFK=B!BY#cGsGJB+OolI[In1UrKimm_+Yu[;0%4&b2#i2BvJ/%l;JJA!+XBkNSeniBM7#6!%7JA!):BkNS8nUeHmizdj2-GV*Kh552t1TX/GfHDOc&/5090Awft3-:)MCI&!FfF?=Lh[0/)0ptJ)?e@atfnFB=x)2ylgoL:OESi8Y-c%iG*)&524WiLxf+7HFEgB#TAmM1,(un_ZfJ+2uf,C?^NTUEW-2BT=0P9Mzo.K=Ucm]O/fFcO#4u_Dep#sE!C=[P[0Aw%&EdekWCC~t6AOX5WC0%H"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block293

namespace DiskCovering.N24.Lower.B16.Profiles.Block294
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RyG@OG5_OX-XeQ~(j:!/q5C4gKn5#R00TWGkRAe944M7K4KP-#%piVXz!@yhyueOnT8x4K4B2o7G6&6oGWY.R68aPm$6o*wiFpAwQXRoPG7^NwpUlX59wL!QEpSg?OTzrw62)qiBs+^)6q4/Xdjva!b(baU9l/5g67]Qc(MWnbxhzOSOhdRQMp9n2llh;!8DSIoKr(JX5Wofo1jZC(yaA;Q;q~x:0h9m)wqyj:KwxMIY$jq]15BtB2zG?NfSDoy1TrZQ=jws^1q4z6KzwqDPQC!-1X]pkKv01IgaXWpfD8)202vervcQlK42Dzy8h_(NU@.__gaAS$+/)y9C/:^53Wxy@0g%8D$3RSCAVd%l0Rcb^XbTZjFe*UQ1S~,SLqKrP2T/gfKvp.)1PE3]C]P+802M"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block294

namespace DiskCovering.N24.Lower.B16.Profiles.Block295
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i5)KLmR7M*XG5^DHaED+t[50yKtx^]6VFI^mz#]4n02(p_KpS9,MnM23AbbFA[LY4405;WJe87%A=BzDX$O+7G+[t1&0&oBmExN)4b1ng!2V*b,/3)1+X$Qat/E#V$RH7yqWoU:i,V#GxTo^N?KDV$#F&^lS1qdP&ty@=SOVQYmLPB1O8sMJfk=c!#%;WxkLLufu8sMJ95%sE4%*lE(MU!Mh+!NSDU-[sx(+V-OAZjcCOsE5F3M^M2&.YI54A/;m4J?nM02AE66RZR9zz^Hx8lVPDCdssH0^bm4jbIQAh5,P?02PP-0w=AvmhmtP05,=3AUO&u0zklg-h--o20]R!8W41%DS$v/X+#VSfQTRh=GZ89J%9vB0%F;%gBl6pU;K.tbN~hNE*A.Q7!#OXM+#sN1O=/0KwuD%O^WQ103YL"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block295

namespace DiskCovering.N24.Lower.B16.Profiles.Block296
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RyG@OG5_OX-XeQ~=bpQ[LW%(QAG.5=0Oqwy0A,H84q*fFEC9nQ(/q~M5CyUT=BuVrzy=q_O&J5[2bp]T30s=yo8zy5U/u(9oo0Yf2rc!%fC-wij1z-eu#XW)Y;inuS^#Cr!bo/+1_P/m*7gW=66,EY.U4^db^vdphoX=5PjXn0YM6&[9*m?D?C$B]J&9r[s!^/ndNLCANT1BeD3(Al0Lu#1G69obAcg/i046Y@vVaXUCo/#HASSZ@13)G,GZNwhWk8!=8D#((m;p*mX@Wxc0A,c]7y=~hgu*a[k_RzW0)YqxApjDE0uTu:QULM/AQEImLjbVq5FZ2w0f0c1$fyG!n32@hfWk,sC:07M5C-OWD*(VH6bJ,CaX=4+6NOX-n4kz4f&=bWRAPt#3IgPSfJQJ66vhD3P;-=EUIAeMrcfFqfXPGwC6gqtvI2V[)IiXZ7M2Ep0L+-f0je)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block296

namespace DiskCovering.N24.Lower.B16.Profiles.Block297
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW/(MG5_-n=P[01[O.ae$R9Z;:),_x6EhFI2j*V=0&WInhwRJXfC-Tqz!@t&jDi5Qj/lgU$(R8#u!7eD@yC)3#017V3t$iS0&WFF8Cc8Ua2XkJ,EbJ$=BuOpZ(xQsKC.L_AeJU#w-^jVqp/=aguN7(f@sw0:r_)$67*#wL(GSof@oCg:r^vWlJsOFkw_M[er%Q?8CoUb+rmh9mMF*_%Ul;w0K+T*C$OKW831IsQ7s;@0hSf2Tmgnu2k;O[WdJf@7,c]ilqLm$e,Z-N01y5?59R=MWDKTYTxbWzBCHF56qo[NtN~:JmH/gnKrAxMP$8[eL4i/B07;*mU;K%XNChNHP!Iwl1c4Ml!w4AyKpr9h27rJtiBO@Kh/3Rspo&,o6R3coKvXaZ1EK&ZxL?;~!2mFTJdH:c0iczD3--6706e&JF.Ag(D1~rsd-!Xc,~o$e0Q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block297

namespace DiskCovering.N24.Lower.B16.Profiles.Block298
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$b^)MfG5_On-U54r=asXt3BQ5weCn@62D-TK0_?HM9s)oB1?va4h*sbXAbubW7!?UxKuZ-XjDi3:MPLR758ZGK,~)7I/ukYX@yF8XxCv1*u#XUsY/*ceS^Q.ngp&6e3]pe4Ti7M-L#(+ECGH9ku=73ebW(q#y_:/mA;sAcXixNIM1Ev[xF=j-J!+Jf$?MLlFG!Ef)hLEQ006]@0f2yvE&wkuNfAatKp7RlmOwHa7(f6?763]R1;E7NB4#1PGAaQo6B87GfB-Lh5)uOR1cb5@0JKFgPz0ze6-S^S3kslbgb$+vfL0(tHAn(&05(7/5E@!c0f6O&1O)?@0tj;PFcwh_C;H5kL;^dkASXaT3@.[FC]QQ_sew(PfC0FLRDcGE%A?2rkX8Uj5CTR4/@)[/OaNmE%OEKY859B-0LBi"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block298

namespace DiskCovering.N24.Lower.B16.Profiles.Block299
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Rx/zLBmh)J-U8c$$inN7hx8%=05h#pFoE.Dz!ud9a14RRfChj;qac7a2Oj@%A65V_zy^2ZzF:KW=By]CU.9yXVlDv4KuZ7ui*B%k62ib3xEx@]8.~gh0p%Y62I7Sj?D,WQNTkvu+%L@OG*+oZMYzh*NjBaRutm5rS#n-tO%pLMk!_hQ*q5zaHi^:hMYt!qQeL%8[JoR+(GmHP7T_)533_BjkPICeToc$w02nrZAW=J,24.)Og#a1;6N3N=$O)l.&_am_0hBNVfB[WV0G9wf!r(rJ1[Uua9DrQJOvmCvK?iv3q=.^QgHf/sO(v3(!~qY/7]owG39ASbLd;Jm77#]/R8VL(Kmz2]02p$Jg=glOvd0RofM648Ho!19d.1MG08"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block299

namespace DiskCovering.N24.Lower.B16.Profiles.Block300
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW%$MBmh%H=RtBIy9jsBls_Ru$N/4H-sD5KR2-$&Ff0JTfHWBajDi5n9DD$7e?:y@02[wq[Ge*kzy]Xl04Cwb3E%^KTnW(7+pHkR9DD$76H)-.%0-bHFEk@Q69^[;q_zgfG7)Q3OU%gnpAkr-Ot:eoiLk#m(J,x25:2;u7?IrsTi7Pt6INV].lBOTI_vMEN6^;76Wo^cBmiVwFl:Niqad09L4Xqg0g#]rFamI3m:B?yATVtJYzdf(05lZ:HUJq40ia,-7651_o(q67KtYB806v.MRVfsRGMOx7Da,@6kw_0F*~SG=GJyzk02I(83Iqdq=wh:p6(R@O"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block300

namespace DiskCovering.N24.Lower.B16.Profiles.Block301
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW/+NBmiSYaEAah]OK_tWDl6tYG4a/Lo*M)2j*V=1g,]Uhw+!dfC-Tq-0%MWqac7X1FwJyEQ0@hb%Ysk*T4kZrw^hXfsno*08PNC0hAeh3xLQMKXt%kSHJ^wL#Dy[L!bdMLO!)hd6@Rp!YLGpn+x+~A:3tXAct/WF,b6?x3ELFA6arf2qqITt-lx-/.G+.AumNGa8Gh!eQKD8LSBrdh.T9nxF=kN3.m+5dkOl0fHP_;CP)E*83MIR-0y&o]g5TvKn#HcfT#l=35!;(+CXK61C$?;fC2v$0R8^Y0:D?;2@b+iaxZqMmZShLSXC$&V5OM_0!:T-Qjti2n2/Tl0I*0PkO50sk%0(3D*:#75Sf$U,vG#P1cX3@fW^z$2*61T"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block301

namespace DiskCovering.N24.Lower.B16.Profiles.Block302
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW%$MBmh%H=RtBIy9ia!ls_LszyRH9,T/U8R2-$&Bq]*705TW:jDi5n7.:S3e?&s+02[wq[Ge&jzy]Xl03~6E34jEkSP5]*+pHkR7.:S3kz)gh%;SE3!X=TQHsGGbgj&=p?D-h+#8N2^E(z/:Y%k4^Oe.8PlWsD!DJHjs@6fHJ)t4gHHsGNI#9Gz4)KWf.HsGG*3._jTfD8mc6F:#c0!S2O698l[OACN703[*$&5#m9GZ91uLV!wv0^77w3/*ce421wPU.Lx9aJUlz1fyUH0CzPhs!_NsBQi+Hvw#Rd1Cam^5ZW~k0160U2jc-(06]h(00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block302

namespace DiskCovering.N24.Lower.B16.Profiles.Block303
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP4sA?:DW=RtBI@:2.aW*/1xsAvFgxEYimW*,0:,D-FR$~gD]5CN@L,~)7IzzK,s,5CS/12Fgi2JO1S6A]P2xF5;90,?!F!]7sVM7Rv70~%ZgZbA31AC!Cm8=MLiJp~?C1ot7h)~SiN5%gsuOU##/f@o6eYgDA$$oeu7A::QU?JFm(%Fz!C,V#l;xG@l%7PqiX%tfrZf[kynYgXjjNcuYwe@$;Ag5aLQ$OXg!fWRapD?#K$!c+m2K$b25kfR[)11WF_SOJ8n3lTzKQeZ!$1i:H%5[YY(AL&2@U/QTD3~2$7SOz6X0dhg;VbmVYqksf+f&?nmAPgV?fQbMQAPxipKmioN2!Y5!84v[9h5$/25EncS0sx4y@!R~NG(Z6qATulg$1o-V0SF!:#sF/QAP9m1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block303

namespace DiskCovering.N24.Lower.B16.Profiles.Block304
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MO7ObBLHJW=Q+^L!&8%wls/j#/m6bnWDo*4!]7sS&aegm8:1k6AVnVl0B+l;0VEiFGY]$S0#pHU19t+V3]b/1P69vx0f3Nwf=y&&QSbq~$XExU18gh.hv4s)Vr?:N6%:m]L%1ioDK=oCK4;XwA[u=lNOuJGWG2;BN6g5yAulE5MTPmYh/ppDk]!lY#Uxhn,oXywin8R^UtAO*J%oRNUori[MnMb!GC&Lg05Av).v.q,Kwl6fNE0zM0AMBpfPj-f0Juy6[9X?&2;(SDFcJZXKw[*%izWcTkOKjM,ar9xU:.~nfUplC1GrcR38u=qat&7iSbz&zKoT4T05Ag,00B*w"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block304

namespace DiskCovering.N24.Lower.B16.Profiles.Block305
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R7M-cBLG80xJ:]y]vB61Hiz@r0C$Q22mWIjhtUVX0DrAg0A3V)fxuk/iYl:zz+MUfAOH+Siy$_&&.n%+4_b##aHu(i0zgy&f@o7=:r^w:$oeu6$g(EPzcxf7##V?1R[8NtF5tx?.T~EL6d-PSTDK+KN72_a6Wof5TBar3N70mrO@;=mj,V_se7GmDI16n7!CIve3t#]X*:DknG6[S-76Et)A?,p_#sDw;5#RtYu~-5((M;Oi000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block305

namespace DiskCovering.N24.Lower.B16.Profiles.Block306
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn]dBLGuGaED+t]j/TiAb/A?9RM4nwMrjHlzaegH%37D1IRuA4co65BLa@r00tt!AUp(+3.LX%20%vO.[6#+U.Lx9F?CCa0f.,?iiOuOA:0%o*qd6nii%6oA:0$(l$%.n9%xI?3G78Otx_NgCFsaaMUf9PdkFCs?JGhcWoU~FZwVpX5ThW6L%1.Xxi+[3]]X(MTBQ*!f_jh52,!ddO%N8u04=Z~#1Kcw0EhqpC71xfPy~:H$XWo%0GAm6N&ql[$P4BGfEe:qQVX48[o*bi0oNt~00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block306

namespace DiskCovering.N24.Lower.B16.Profiles.Block307
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Rz=5eA?/oH-XeR0=sJV2LV=WQKnCJpr4O3MJ?(jb@kb]rl;O0?NlJh&01T!8MnM1=j6MK2KdXRZfDO=*e8BRL,~(%OcpJ#0AOHz1y21kiN[PLi.TOA;F*e^y8A*E8Pv(R=f@o6/:r^xMko06FMUg+5dkFCs/E!S-m7*ROyd-_(aAJ_jy:DQfVqUW36d-BsTDK.LhoiACcmm_V5Uo-(1[5yyXaKmtNkWW*U.];eX:bM,1f-kLG6G6q!j_S30Fui9JfIx@mo+LN9+oHoElXmM5EuiNg8&FX7Xl~%00Y=D!ALMega8+$5E?ZP!x$h1DgeMm1puzx9_EKofD]Oj0RaIJ0G)(LTnC4W001v"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block307

namespace DiskCovering.N24.Lower.B16.Profiles.Block308
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Rz=5eBLG80-XeR0[P8/J$R9BaLO/.qH.?d@!DJr*0[~)YL+GR6fD6]C01QJ9AXo@i3.LX%20%vOa^kaGumb?50:lKc7!+g:-24E~Ens6pUM2J:CXjppnUVBl7DbUih551_;lQDRL$[#Gq/,;F*dg2));Axg1VUyexenl/j:Ov4.Wy2VF%ICKjHKGtC,Xu+-GV/&:eVR=09Y?!1ojfrY/AG92;+85D2o7J0AdQ&U-st]K&s3DWGDhifMhKIKmbdO03[qz[H&;-F?.9lHY^X~fDWlhN&pnd0072K"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block308

namespace DiskCovering.N24.Lower.B16.Profiles.Block309
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe:cBLGuG=RtBIy9(LQwMrjH0LZwW9KsLcEC9e%G#LSyf&ff@d-o5Y*Z^BN8:1k6gXSLq2G,]JIl+g(0231s!UO@X0Aek/.,kh^iz3i*!99fdh5522g/&-V9mZCOBv$Z_!4BZXvgF#]A[:w,$ae(=b^%)XkD[(EC%F)iwM-]_kE1Czie$XdA:0$#kegbiUS:zpXaSKTV/=7dMnMb!g8(K010g?LU.Ba6FfsyY0W/x[MZjeY4.G.cxqv0W+^-rUw?*P7q5yb6U5irKLt:BsvuFqa12@N;LO:mn5,I[MBG3U+.pZlAfSsrwa2:UeV_Jrl03%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block309

namespace DiskCovering.N24.Lower.B16.Profiles.Block310
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe:cBLGuGaF+lyd[7BqnTPd4:KXtW-)N6g(MP_r8;91=7zQ5zm@hr%Ko.&wLjWX&KnZ]bfDO=*-247sbYu?je52q4+T7nTtT6Zh0F(d(E*SwZgb3:afDPMq$b?J?VjaOf8A,LOCFX:E-GV/&+SMrzGCquiWLXmPUz-Kk.10j1D^kr[hj3z&a&2#537DH%JA#A_6KhuFQAqkb!hXPC1~TBDNPsR709L6)0^96Q7y!OtNdk.5U.[%8VQ:Zl1faMHG6G0oA?.:NgbaL-1@A&K3/+9-421wPU.Lx9*t8QF)Sv+zSfB#DTNHsOfIhKmi~wE9AO?e)Wr+Z00W6pd]xB/Ra0o#Gpbyyv04E"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block310

namespace DiskCovering.N24.Lower.B16.Profiles.Block311
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R#qDtG5_OW-XeQ*z4I53D16kPpaHtojDh[HOuPVY0lAocln*NK02]a&z+n/vHGmiuZj6EetW3NBuz:FZKo/WsKmhfXR6sBiPz%Q31z-FORYhPJau3~LE+yatp5!qh)iE~UUW_w#b0@mcZNWW/2(@wG/48DY4.Y1F3,e;#6]/AWZZfn(L$[#J6K)JrE/8?EF*6ZsHsGNI#9Gz46jEM_04[t*2%]jH3yQ!DJ%oB,C.6t,F$jPzpaMXkkSYMU2;NkT3.@WvpbLtChAI+50qZD%/pZkE0fZ_o41n$^9:eGh2nYa[fG]+G2C6&KFbW@g0s:G#Ffxn*00FKrAixMRT_TH5AW-AU0OLW3lmmex98f@LLINOw=FD~Ur2;yJHVgy9KolA.1.nJ^a4!-!-Ol?#2!Nsi0n:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block311

namespace DiskCovering.N24.Lower.B16.Profiles.Block312
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R7D&bBmhH1xJdvsejR7]xF,Gsls:A=cmq9Z006[=vH?gQ0Kh,E0AvNO2QYx~3ji.[04zXD0f9zAt?tTxFGfKAfXdzg1:#:qB^)3O#2E(Qmjw0=78mBoO_NU=q:A1W*e2W.R$Pl)+k%7.5o/cDQAzqc+k$(Mk!w[M%;bK45Q#G+O_HnqAr[etOw6C7L.09B5LT%~0x$prdtd@q83fP)3xJXZ84Exe021RM2^xxAWC:8f#8Clzpc0=/!K49=uc]jcsB91cVPOCp2dIDxo&m4[gx.gm1!_Z"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block312

namespace DiskCovering.N24.Lower.B16.Profiles.Block313
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn]dBLGuG=P_YDWMOm1D18K9hym)/IfM@OJ?-3-D_ZDUOaL;jZj6Ee%p80GAbi*W9];Mp/J^o.hrkBbA%GIW35d7=0s$,lF&5on-3b8C?:8=C02[Ty6anQQfCl1)5c4u#A[xU+L^9*&Xoyy+2@f8N3]pjJt;Ur)6KgI@P/X-dYTSo#FGpf+PjV@LYM6&[FGf-rJji*W6WEAETBRY_V?NTsp29qUV:9~TMnMb!=_LZX05k*)1??if6GH$e&.TN%C_0Vo0%9%$E&zD^z.mq:Gay%mKre&@WAPy@wJ3(g09R7jBA?Rq06UtMN6ZJf]sM47Bm*e0=PvR1Kn-WeJ?~qHf*?B:63hV=F=VlMKn.h.A@Dm$BH#~(DF?@#03nnBw]QkP17G%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block313

namespace DiskCovering.N24.Lower.B16.Profiles.Block314
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Rz=5eA?/oH-XeR0b[a~2q4P+-KnCkn5C&65pym)iiC@j20i;(Y$RGn[$G[?Y?;(e~0lG2/m:yy90Bvq:0&g6Ao[6jNz=1G1:j(^;9];M+)PPP$CF=kgnh?A55kHwfZVBu^m#tEhW.$_CSr$b83G5=pUz-JWtx^_1ah0MN9lRu)n]Z-1.h?fTC@xUgwQfzg4=Y8Ni3oZrR^NMV87Tl6paTOSF$yvX05q5ZCIA?q6H=:u&.Tl.#JGUKs1s-R%1]BM!8R_e(o@RP0A(xyOaVNXYE*!OY)_Bw0)oY.1@S];fG80l0tNwKke~@:03k;#0Eq%%fPjb-,~dlLFf#_X05G8J0)!bMKo_61pcmW)M1cHYAq)dRKr]%D0Yd~J-UEzZ1Ofn%002!c"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block314

namespace DiskCovering.N24.Lower.B16.Profiles.Block315
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP7tBLHJWaF+lx]OK^AWDnTYH82I#5X]5pLHU/!0V]!,q4Z@&,~ww=xC0:TXviQ0fa~A@3n0J/,C+V-b;?Z-:BI!UAS5q[026R3z,0zs!r(Fm54~@0Rqz2aQ0cIKlIQ;T$V07CFEb.Pggl3l78mBoOSsC:K[!1BVv,;7Z(x?jhgotRgb=jtR?+:a[a2NoNJr5~+!Nf0hgzm3Xh+eM5ic=c*97(/0Kjk/C$OKW1Oc45Q4&B50LT=pmjGZY2mC-nLVy@p0^8J5g$azXAM!wDiUG.H5x=ZdLjZpO76D)?R0NQ~1=w#F9IIi#,4FrQ[%%CGK@37FO~M0sNP]LI-Ma=,.zxfV8H57Nj0iK_V/Lgz1~Z5T+b9]6&Ig$Q()CaVAOREt0J#9KNC0D~3A#b"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block315

namespace DiskCovering.N24.Lower.B16.Profiles.Block316
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$WkwttA?/oH=P[02y9iUqQ2C%/00VWZcmoNeP-&;$l&Avf0LowlWDo(c!]7sS[nU!t0Noh@%nvB^05,Qb0V^9;Oh6;7z)Pk-b%X_[4_cBZykK!7g#L[A5c47C-GV/Wdetd5$?97#kz@-6p29pu[LY@^)hLIB8CoHV+rmk/w+1O8OV-)Ygb;d4R?-1)?mZld+/oRcrY77IhyjIKE,(Rtqad09DR2=]0fd+XE&?Iyl9&N0hzpE:Dum2Sz!?#bqTmc905VJx5_*vF6A54jU.q[%8kRvQU:I1sXaL2EC5nI,1p*[hfG]CIKr6QjD*ysXVSva$1Qi1S02ClrBb5PxqynG,3d5inAO!*:03v~iFaRu)AOaBtK?O:,1cU%lATCT)wE?%V02DwY00lA"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block316

namespace DiskCovering.N24.Lower.B16.Profiles.Block317
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP4sA?:DW=RtBI@:2+ZW*/1xsAvFgxEYimW*,0:,D-FR$~gD]5CN@L,~)7IzzK,s,5CS/12Fgi2JO1S6A]P2xF5;90,?!F!]7sVM7Rv70~%ZgZbA31AC!Cm8=MLiJp~?C1ot7h)~SiN5%gsuOU##/f@o6eYgDA$$oeu7A::QU?JFm(%Fz!C,V#l;xG@l%7PqiX%tfrZf[kynYgXjjNcuYwe@$;Ag5aLQ$OXg!fWRapD?#K$!c+m2K$b25kfR[)11WF_SOJ8n3lTzKQeZ!$1i:H%5[YY(AL&2@U/QTD3~2$7SOz6X0dhg;VbmVYqksf+f&?nmAPgV?fQbMQAPxipKmioN2!Y5!84v[9h5$/25EncS0sx4y@!R~NG(Z6qATulg$1o-V0SF!:#sF/QAP9m1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block317

namespace DiskCovering.N24.Lower.B16.Profiles.Block318
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MO7ObBLHJW=Q+^L!&8rsls/j#/m6bnWDo*4!]7sS&aegm8:1k6AVnVl0B+l;0VEiFGY]$S0#pHU19t+V3]b/1P69vx0f3Nwf=y&&QSbq~$XExU18gh.hv4s)Vr?:N6%:m]L%1ioDK=oCK4;XwA[u=lNOuJGWG2;BN6g5yAulE5MTPmYh/ppDk]!lY#Uxhn,oXywin8R^UtAO*J%oRNUori[MnMb!GC&Lg05Av).v.q,Kwl6fNE0zM0AMBpfPj-f0Juy6[9X?&2;(SDFcJZXKw[*%izWcTkOKjM,ar9xU:.~nfUplC1GrcR38u=qat&7iSbz&zKoT4T05Ag,00B*w"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block318

namespace DiskCovering.N24.Lower.B16.Profiles.Block319
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$WJVksBLG80xJ:]x]vB5MHiz@rV0VfD0]en[L+FFx02kJ&02hTHKyVR27Kis1a1nxl4_b#!aHu(i0zgy&G6(=)!k[O?2kl=B,~#$G?e7yI@yE2oL.D#!yMlWW5bIQ/nUnf5MUiApVSa3gyNs.7NUh,]f;dIiWyp2CxF^st4z+GeDL.pJa8Gh79cq_DLVre5B5cXCgmnRI3+2H*iNITEUJBJH07C!(7R!KKQIJajfUpR@0f4Ll00AN_fQ^rNW&n:1W+8^R1i+61HY/bE26;G;I-F8dKm=[700vkQ4H*Gk03ug@"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block319

namespace DiskCovering.N24.Lower.B16.Profiles.Block320
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R#zMvA?/oG-U91[$im_~L*_u5fDP8Em@YQ6,~(!dum%XjxC1C6(U3p_qYr/$59-6-,~)7I,!MF*@yF46E&=U*C6)kTU;czm)wftc2;.aOSPi7G2IgV)0C=+%0l1+:*oqPG4vI@BO_HnyDHgR%]Lq)9PhuR%YLuIBFGfNwc=g/U*$hL,ltaS&tq]d(-UwFPgA^bMYkLIS#9GUdC@xNNwQfzg2:bzZkL!Ya1keF,05F9aWe6CGfH0E)CBREd5:o&rxDttwmRJT90O$Y&=RtHb0H]j.76b*x-E.OfF]tbUAOO1#RB-W5fH)u!&;ErD4P;NEL4fQ4pe3UOATX+r1S9_LfEW,5JOSc@K=c^z0wVxG5Eu*w2::x53[7Nl0(9UGfC33v(RKh_0Dxa"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block320

namespace DiskCovering.N24.Lower.B16.Profiles.Block321
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Rz=5eA?/oH-XeR0b[a,_q4Nm85Cbbzya9zls5yiW5:x;n0A(,(G6(;JVekRE]agbS0B($d.@DB~02?DI0F_lcCLj[kU;tNay21l_hrkBy9,ugpvM2L0VICsL*$r;]ltaS&tq]d(-UwFPgA^bM:w5&,2z8ewa&5svI_,J)L(xcjC%FtrwM.R84=Od6Ig^OJHsGGb33_Bjum%+wxWEPpjDlzYrNBu,1[/QlxCv/+N;,(_ATBZjsuM9T0A(lyi,0hb0Ld?)N[NwyOeKIAfF-u4N[MJTiU1YO*rWrc0OgBPSU;SCE&zdm*)SIZFhc+X7v#Z6t$~ODP]R,!z]J21w%#fL10+QN2#@EQ1OPxZgiHYf$O,@Z0IpmI0st8x"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block321

namespace DiskCovering.N24.Lower.B16.Profiles.Block322
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn]dA?:DX=P[02@:3Xp%s%mp-wAv3Tnx$&Wgh=5,D-FR!Z7#%5CN.J,~)7IxCto3,5CS/11R@a2JO1S5:bc1xE[wT+zN-WqK^+L7!trRunXy60l5e6uzo=C0NhaN3t_kvTBRnsm!lyc7DPPE&5*/dD;~gmcu6+n-Kd^6[rg4d#C:JRC@xNNwQfzgFGpfNi3xfsw*:bgN7ku]G$rWD:@eFkKo:3va8F=B3#0*oRH7OnPyvK1kSqYYqad0.31AEm0d$_PX+lU-gV2B#kq[zFU.=P#sW1i74=9sY/:dRT1;4ykVnNtc-D~bpKs$~Cu~7hF6HQCOmMw^?Ky(NU0s#d^KpG$ezz0bpqXMDA1LMFL!0.5!]oVnJC:Ys,fyiKJ+$sRW0IdM75HKnb01PC+Ba-Lxg$DotI5&["⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block322

namespace DiskCovering.N24.Lower.B16.Profiles.Block323
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP4sA?/oH=S9*X.X-WPD1Trt=Bup2a^j+$J?&^BD*#_OtAH^sof!lHiZJ*9K:Dr$J?&^1&GQ4whrk5wpa3Ot$O(u9UswrrJ8rOpBw@FY]olL_Ko;Umftf(]5l8@GT$iov1qdeA)~(35A;WN&6Wp6cTBai0hodPkZe,lh6WE#_TBRb~hod1cE/1hSHcb(7r4w+!D=4&+cu5xH-Kd_]9*6;!e]fG:B7h5w0fZ:XC@uze0fd+XE&?Iyl9&N0hzpE:Dum2Sz!?#bqTmc905VJx5_*vF6A54jU.q[%i82Ekmtxof1hHZo0H8#GPzD4jNdZXV0aySN0_KX2upp/y2mql10UW3d#UK:[AXXg!K:#QbkO347A%Fp7fdCMQiU[0&pd/sy5dm?y8K=6^C-*_X4[2Yt06"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block323
