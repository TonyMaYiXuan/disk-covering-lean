module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block445
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@]uV:TQbG5_On-XeR0Dm-gels.322Fm;vFg-)f0NqwF1d%fM00Eg;$PWQ91^t6AkOL!lP-&;$#b5:nfDaH70fD0+TmunU,5CS,4/VToH*UOK(kK1?:;6pen.1@VQiyn8m7*A_cu6mD-Kd^6?_T]#1Uk!*a$ew_I_r7&7*R,iFK^zCNP5*VCWJj1ME+#@xF=j-J!+JfG9HYCh/9No1@HnfOMnZ21@V)%kpmGx5x=W$mOwHPB^rdW900Kp-uXL#00ssCn1:J,O#m.n)M@x6g)jjm0)T*E62+]hp#UK?D3q!I1foy[0pL]tsHlXbARrh;AI7QxthA@vFn^Tg5kvq.noJ,fMi3&DslgF;(P?-&AgBdq#wq^P2u*^/==+&wDlIMtkO2?DI2E!QO(Cg(SwVyz1JMSPL.d2tN+7xo0a6A)AQ&Jbro-d;EI:9z!~-Yci+M$$[Q@yXuxPRXAO/l=kbo&.zCr,!q(B7%$g&hbRgF*)kRsav&@P5B=EEZI.N.&+0VKu=2Iw?q0FM"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block445

namespace DiskCovering.N24.Lower.B16.Profiles.Block446
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Wh5LLGXPXY=P_YD/=g?Khs/Tn05Yvo02%2DfbbH)WY6v@X=WQaVFU930Lv-4.?ppr)MO9/X3KywkUy*d4_cBPFQGv5!]7sPS%4DQu;:(0N/:*YMnYb,5c4uW5#(73kk.tEL@9Ce(F^6p5:2;uF,Z:Ix3EpPFIjS45JM9&Ta#[I(b$)*avc.pn454.jHJD4A;AdB8DS9fKr(JXCV&hk35+Pncmqtp+^UM%11JCqY]&@$6HL$(Xag+33NZ^SqQnGb6,AJc5kwRK2:?l+QiupA5FP+a0a6qc5dcddTR-s*sHPSM6oQ_z2!tRN76-TIs2~tSiy.H(goFi@g+zn^029rGs]sRKc8HK2QDJZcD1rcmItZ8n1e5[QqAVf/1/3(JPlO$S1vCH/0SJDg1@0:9DiC:604i"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block446

namespace DiskCovering.N24.Lower.B16.Profiles.Block447
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW%$MBmh%HaF+lyenZXk.[90O@yby;s!-wo1K.O748Q^H2I$Bj48h01G6(g5VekREZf_=A7.:S2G8h3Y0GNw@5MUC(0_*Z3E&?CseOCjF=Bz7)Z&*H2yZ~.CFs)LFO_NU=q;+Cm*e2W.);ABQ1j1$@xi-XTj:KBk.kV6/F*e^yjHFuClJi17u[r2wN/:*YqahZxM7+$83Goz)WXpnk1[iAK6l4/XnW@NDKn8$--J?bR0%%^a8UZjeWefo]08B,^CBP3LxDTO#gJcTuAQv$K3:c7)rD3rkRw))nBC%MYDHIAtL;8=xP$&^~um!4a0aEdX"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block447

namespace DiskCovering.N24.Lower.B16.Profiles.Block448
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RU-f4GXPXo=QVO7/=MbbL*@*S02=_R01V8PKzIpYG8gw2G$C97FoF4i0Ay7M?8q+l8Zrm~GZnxYkUw;+UjQG[UqXTAuYeEYJb-=MUf[a=5cR53%*nbk$fP7it@kcTcwd@#7@Cx:FL9NkBs+LXf;nXo%aHZG-GqOM?]aATNxC_@3[kAUm$)anq&-ewb3$&6h/]q784n,~zy:oQf+)x(146(F&.2BeC-$o4$O)nYjL-KenTT,#3ZPAhZAG9BAs@$]At9wjE2U7SOG!$g0sz=bRT2tPwh^QzN;,^u1OQrqkPr:j8!3P-LsdXx7v//C1j3O3D,9.uEDH+;04v-$Qt%pl0y6//38.zB4cnj~UkD$7QW0#)HQ12A9kC%H8beV461*Bx"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block448

namespace DiskCovering.N24.Lower.B16.Profiles.Block449
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5)KLnWH%cYBmgu--U91[=,WNhwMrk)2sOp_0S]1f0B8@CfHndwjDi5nK//T.[LY41053*Be8G,B=Bw:sWCY,GdN2UcfKC7cg^_Ei6N2Cwz#V~r3(Uj%QX&t47v],;D?#LpTxDpOn%)vaLtGf7xi+[3gv;E:HNip&6KhuF(Mb9[+;Ys5Oha4~qbWAE$o$ZcJ&B;$RHQY*[Z5!1NRQ0O*i0gkw!hpHkV60&umeC*8v+KlAPogT0gx0!1n^%bG6eu?Js1I[06zc$K;XpbKn#NbTP+U:$Up^vlv5s,#G:JFV-[4[xC$T*+$AssiXxx@7]F7H#8M0-6awogbO0Ix0MKwP&-VpGK*WJ613[cW0B?*Q0AvV60B9Uhpg@]m0g$)[0hm!:D*,G30gH"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block449

namespace DiskCovering.N24.Lower.B16.Profiles.Block450
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MMWGMBmhH1aGwA)]5/wJ6eyquD1BL.=CSO-!~u^YR2-$sFf0JTfHWBajDi469lQWue?:y@02iYme86UJ,~#J&026TS1n:fAt@0^4ZPpMc&fWkoDFnef6WButUz-La.10j1D^ksZn]Z-1axHIQ3J?tEty[0Bl4$Hjh)7AICfpO-l#5!XKQtuKu=pg:N/:*YqahZxB7SB[L@[A=10YtZWCJ011keGC0GI@Cg#a216N3N=$O)l.i)aMEOvF(Epr]jI0LV_Q0^ec$13?#;Tmg[.9k2xO5Ml^0geqtQ.!FLN0g*r&E&#yD0~rA=fF/L^AV2@]004Es00C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block450

namespace DiskCovering.N24.Lower.B16.Profiles.Block451
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MMfJMBmiSXaE^~p]OLOJAb#W@kANPdI%Xd-56nIQ2V4xwhtY;;fDWxv-0%M0qac711CM^XEQ0@hb%Y6U$G[@$-_8/8L.GPe,~+A&xD24f7+eNGApWicV-/w/A/dT=nTU0lxF^so4z+GeicO/jav:o$n3r%*Mp7MWWPH$=p2SfW)hRCEHjIQiEQtA-&5/jam7**!yd-,#LX3i4BH+a&0f4XrPhme$2m:#0q9lMA0gx+Ht?mMPKe+-16adH&7z%(gP;&Xq[/ka~06*dbAHW6BWDKCdyR,w~m^!meVkrg?1%Njc0dNLE11W$5WC1Jy0LlOYF)-y]-4pvy0AJ9"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block451

namespace DiskCovering.N24.Lower.B16.Profiles.Block452
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYe:cB:+P,aF+lyd?*r[a83LMD1TH:=CLfo00D;$WCH-p0f2vT0LTd34q*Y_764!:0N8+*0^JbKTmulWH%37EfXY4q2I5~rB^(S42&op_Toc$s*k79@isLIpNj1DA*dn+wR$QA~D_sa*iM6Y8sHA,z6~R5pq_tUn?Flt16GT~(QY(Uc840zjCFW#(n1EmMVhYtL07d[+U+e&2qacU;A#f5v10iSw00LZO0Vn]%;13s6F*HD5C.Lez5orKqc*0nV2eOPs006_B0Kfo_0AvJjm-f*@5[X^p!oV1S5_]xP2nK(U"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block452

namespace DiskCovering.N24.Lower.B16.Profiles.Block453
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MMfMNBmhH1=Q+^LvM]:gq4X9HKo09v.[5kicmlehE&,4[FaXdCdNK$BFm~@(f&E^uyZ~N^&GP_7H,HPRLjWa%6A?F*1Oiw9VlBGDz)K4Ns?D:j053BS6adQJfCb[(i20c&kw;,DqAV_Xv@vaZgp+PE1_P%9*7gavh@#m=C@xaJwQfzgNu#kA6Wof5TBau4B+,.ML75*kxF=j[7PU%E0gIy]!99dB0gGq#1sMd-XKH]lPywJII4_UnfSMQq27pWq8AAX~022]#32+0*E(7RbV%Y+[NCoUb7C#aaG$9j2CLk5K0?R[b8Vmq301U/J41ft:xB~%jz+eH80WvNCV*pD403,ka0e+A"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block453

namespace DiskCovering.N24.Lower.B16.Profiles.Block454
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MMWGMBmhH1=SgxQ,Gn:gN*@sQqyS#E=c;8s6$dbYObY,oAPojUqac722X6ouAJzafzy-]Y,!K[QcmTTG00i7S0XzVj:w!8N+jWEq1Gj(+VroDq8A!FNlk,ANdl5t#RHWO2nlce.GAHI@!WcnF*%IKMN+QDiD;~!Icu6+naAJ_xEpK3(5Jg#XTa#[IXzWF-NJ*lSToc=gWF!D&05NQU0HYw913[cjU-&VzG%x~i0GJs8iXbs.0&EGG3IH;_o3-QMDgmHiG8O/60G.ng3P3=IS^E*~YZwLDU_6BsfS4Bm004oE08PLXI?Yl:00xi%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block454

namespace DiskCovering.N24.Lower.B16.Profiles.Block455
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcBLGuGaE^~qeCaZAkUnD&#K0F(mopFS2h2VI4Xy=d52Fu&05=8tfHDp~jDi459DD$7WEcT3tRPE)d-o6S=c_R#5(mTf8=Lq?Wd.Jr-4%fk)o:WX=Bz68bl5&o/m2ggO^4RpnUQG7I!nlp!u-73cNtnDA/^/8QbZ[o:/5n=Yc5T#f*~?#+/p-bM[CSiLM-=F-GX0]+SM=*p%#p!M7+rP:w.d[0AM%@3G64,0RU$%lthpNfHDPY.,iyUf&UOCke~)Y0KilMVM1dp2mFv3-(&651aJU95WpY61%Ox!l:sC$0evF(u0e=#fH9&lz(fI%0LowhnE*/w05X683[]?~Knx%N0AHp"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block455

namespace DiskCovering.N24.Lower.B16.Profiles.Block456
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYe:cBmh%1=RtBIy9ia!ls_LszyRH9,T/U8R2-$&Bq]*705TW:jDi5n7.:S3K9:N*fDO=*e8KXM,~(%O01~jn1i%7NtOU4ZZPpND3@buiNwI-%/7fD2CWx~oq*ny;G81c5OU%gn=QRUS%Yu6en+x+~6AINRk_Hg=#U$47Z(xexO.8hn$gT.yb^%)XCZdt@#8(9O05B@5HUKaY$RYq2Tm+CPU;u:@fR+~kh5$+n3!5M$0%j(N421xda0UWkWEdq)Kp6=E0:BIf65((rvI$1O7:Xf-qCga7ad,m(0!UZ?00Hta0V=DW-($H;03E-p"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block456

namespace DiskCovering.N24.Lower.B16.Profiles.Block457
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$Mn)SNBLGuG-XeR0@:2.bW*-:RsAvFQ+ziSGqYr/!FIuG!G7dfff&fc?d-ngI*a0vc7o#A4AVwbm0AAay0WchV:w)^+xD?l+1^I+yG6le8a2Uei0eJ[YxE=jP055P&-Pr^/;g]QhL#.O1niFWs6h)aoOSmVoAr7=l]$=;12&ooCSYMkWF5=dik_G&gV3%,WS#lk35eb,w.hz1^I_qzuFQ_y2PhlTm.N/LvBqopxqAdZ80gx+HE&#w(K[enU-28l%0Z-_)35:7.]1]l_05TH+$UscV0AMHp3xWO/GG+k&DFKWid&:aC@JF:Sg9%g~8HzC!0?ve]U-%)zmH+]i00A,pfXo18KmZt+z$Abe5_Em"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block457

namespace DiskCovering.N24.Lower.B16.Profiles.Block458
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLHJW=Q+^L!&8%wls/j#/m6bnWDo*4!]7sS&aegm8:1k6AVnVl0B+l;0VEiFGY]$S0#pHU19t+V3]b/1P69vx0f3Nwf=y&&QSbq~$XExU18gh.hv4s)Vr?:N6%:m]L%1ioDK=oCK4;Xw#8EFYDGuPCjD*@Ni20co5KE,IBEtOHL@)PnNe.&HVv-L(Z(xUTMOkufFRls=p29!CFPQ$^qacO/86XA#02l,Ya,a)?ATNj#Bng.B05B5)z(7gL09+-je4xdX1cXun7zqHxATeY:#ghPFNCAMr;-rrUun$5(z*q-60o*JDxyBXT0DCCJfENcB#sCZj3]hYO-00g+0KB]n06uI"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block458

namespace DiskCovering.N24.Lower.B16.Profiles.Block459
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$R7M-cBLG80xJ:]y]vB61v@GT_1H4cHKl2#KK8QX51N~~00[Q~Y4g%,?QB]l#0[O1,003exSpmRFfL.Tmd-l00g+a@95(1zL6WEFHTBRl2N70anMUggU[LZbbGPFg7w_g[JcLpgUA/dT=p#)Wz)wwR.K90mXp5#.g)iEyMK8&O~EXlJ%j,V_~e7GmDI16n7!CIve3t#]X*:DknG6[S-76Et)A?,p_#sDw;5#RtY5m+8=oG@H5G-*LV00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block459

namespace DiskCovering.N24.Lower.B16.Profiles.Block460
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$RaP7tBLG80aF.],]j/Ti1OS:L/m6ars!-kkqu:K^x,tj!20[!vH*UOKj0!#g02qq?Krj+O7zg(j41kTm.[5nrU.Lx9F?CCa0f.,?iiOuOCfpPt*o#[Xii$@kCfpO-l#5!XUT8.r3G78Otx_V2Bk0IQhmkKcdkAs#?JGhcWoU~FZwV&c5ThWQO_H?hxfZvu]]X(MTBQ*!f_jh52,!ddMGzLm04=Z~#1Kcw0EhqpC71xfPy~:H$XWo%0GAm6N&ql[$P4BG0N@kR00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block460

namespace DiskCovering.N24.Lower.B16.Profiles.Block461
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcB:+P,aE^~qd_IW3p+IR6AOmqPsYCf/4_cBU9pDTD!l3352@aAgU-&W8bYu@)Aj9ATf%Lcrd-o5Y&GP_2kAMxWrQmM=1b@e_TXlpOkQD&Dp5(_YYM6=Pi$+pynq+*;kz5nl$W5(MkC~BZ96C$LGT=%VCc?yLBv%.)ib.]E,oX]YHnQZ_2qqITR?(R&T00YK0Ke#=6]/A,z*+#n0KeD(fkr@P214K=xB~$&P+SDC0VFU23xOyZNkxERKn]QaVqFj(00L9"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block461

namespace DiskCovering.N24.Lower.B16.Profiles.Block462
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MP;itBLG80aE^~q]OVhAAbi9j2::Re,ew/!1(19I3)~Is52BBN054jl05J;cfnX#6Fc0o5837xB%pkl#zzhXJ3lI]*U]R1jfMON?wSkQbc$d(innCaZGa_KD/^7Pl7v]*LxXRHM4&D+&k^9PxV25yGS#oV_5eb,?.U4^dI_:YG$f%=RVjaOf8A,LOk=G;/a8F@:?/g!d04x].f@n*Rwm/ul!a?wkN+Q4)02qR[7yuD~5Gu0(843WBAQ/ll5C9V6zzIMGzGMkdjAO8XVt*hp00L9"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block462

namespace DiskCovering.N24.Lower.B16.Profiles.Block463
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$L]%IbBmhG+ctHR_;!vZntx^]c0AyV62QY(i3ji.[4F*7FAb:L.e*hb!OaNvM2I$BiVACJK0kyfl9N=;B011hRVFm##fH4,[n&2gc[cKet3G60:FU?xKD?#Lvt_;VtlUu;@f,8d*WyrO;OeSJ2$gT.yb^TiTB+*GU3GPfJ)~SfD2]dIQ#M2.nl#1Y.MnWxWA[HxvkZ1vs0Ku]W0Y*U(27:=5zyl#bXkY~30WdNG3-]G6Ohv$Dzz,k*A5DNI-9e):000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block463

namespace DiskCovering.N24.Lower.B16.Profiles.Block464
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaG1sBmhH1aE^~pd[7BqnTORvH4Oj[/%Gab[Y8AS0oAHd0f1rf9Kr*.Dgd_tG8h3Qf&feaJ?(t5tAJt*2T@neFd0X]0CL:l0#+D&m-g!ufR@w@y21o;KOh6GPjVq4YM7gFKSok56v+9ZO_HnqAr[ete9WJtCDL9*VSa3g+l-LdNUh,]f?ETyWyrO;L;&V@lWqzS:@x3x@eCe=dkA&]fH7,/B18dj7y[9Q02m8ECV&gu1du4mCIHA:mKOkE07;sh+aM%]1V9K2Ap-)L0f2x51@=hS210,tumb?567&,m01_:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block464

namespace DiskCovering.N24.Lower.B16.Profiles.Block465
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7ObBLGuG=Q(mA,ua8qQ2J1VKm&EEG6&6LVekRE4a~#(LGq7)0lR?j1[tv3EC9e.x,tj:uwn24VFJ7gKo/I:AOL#B6%Y?!Dgk)7z!m^7fmI6t2IL/ALMVs8-GX0]+SM=*p%#p!u=uPpN.+9Oqail6B0gqCWKiiZD2og8tq_?.-UqhZ!HP(&wY[EJVr?x~3J?plty@=pk!b8q@5jABWDvjwEC9e1C(]62F^G-hL-,Ms5&]Djr~/?tJz=lm69B*v7YYC]C[n~N:k$JC055.6VFkeSkR8JS68Zw!01_:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block465

namespace DiskCovering.N24.Lower.B16.Profiles.Block466
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYe:cB:+P,aF+lyd?*qba83LMD1TH:=CLfo00D;$WCH-p0f2vT0LTd34q*Y_764!:0N8+*0^JbKTmulWH%37EfXY4q2I5~rB^(S42&op_Toc$s*k79@isLIpNj1DA*dn+wR$QA~D_sa*iM6Y8sHA,z6~R5pq_tUn?Flt16GT~(QY(Uc840zjCFW#(n1EmMVhYtL07d[+U+e&2qacU;A#f5v10iSw00LZO0Vn]%;13s6F*HD5C.Lez5orKq01_:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block466

namespace DiskCovering.N24.Lower.B16.Profiles.Block467
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcBmhH1=Q+Y5vM]-kQ2Gl4AO:_+a^kw!ya8/cmjK8em-h)6,5CS[m?*j;K:Dx&,T*g7/J^t6o4?LvA%GIW35d7=0s$,lF&5on-3b8C.#0H]02[TyiUFl:Km&0;M10JH$f43+Q5F~GS^Syy!brCngA^clYkLG+#G1:J6d-I9TDKzHAko-93GPKjty2+h5NOItOU#d&xF=j[CbddM0fVC.!99f10Kv2M0*rzvGc[aNC-,q9oEQLPKurt)gFq$*455G~011e/1h=g=7XkDzFl:QdBm(9jU5^+f00#r2"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block467

namespace DiskCovering.N24.Lower.B16.Profiles.Block468
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MMWGMBmhH1=SgxQ,Gn-fN*@sQqyS#E=c;8s6$dbYObY,oAPojUqac722X6ouAJzafzy-]Y,!K[QcmTTG00i7S0XzVj:w!8N+jWEq1Gj(+VroDq8A!FNlk,ANdl5t#RHWO2nlce.GAHI@!WcnF*%IKMN+QDiD;~!Icu6+naAJ_xEpK3(5Jg#XTa#[IXzWF-NJ*lSToc=gWF!D&05NQU0HYw913[cjU-&VzG%x~i0GJs8iXbs.0&EGG3IH;_o3-QMDgmHiG8O/60G.ng3P3=I00#r2"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block468

namespace DiskCovering.N24.Lower.B16.Profiles.Block469
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcBmh%HaE^~peCaXqkUnD&iGVH9nr0u@2h2VI2QCI:htY;;fDWxv-0%M0qac711CM^XEQ0@hb%Y6U$G[@$yATrrfRH]P0Cm8q0hAbg3xLQMA639(qu:LiQ0cIIkmvw($W5(MkC~BZ6go=DBEtOHNOu[p$RXRp3]pfWt;Ur)6KgI@P/X-dYTSo#i$[K=LP9MR4&a]Tq_tUn[Jon!5k$Pm8M_ger~trlToc$&3.Lq2s!.X?Dgek8F4q8H2p]Z$843VozzhXIEGSG[0shhh@=Er20UQ7i#4rc&0bmvawLnP:0eg]q90[eV00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block469

namespace DiskCovering.N24.Lower.B16.Profiles.Block470
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaG1sBmhG+=Q(mA,GnLTN*~A*U-u8lZvbF46$dbbNeX~201Sozqac7Y1^I+$52e5],~)7IZ.sWrd-o2300LGRfS3SEb%2));YhDYfrr2bDHbp^e9)hxiK1R)DHXvzjD%X%5%V&B(3eShWx+j!O=-ZgiG?yENfpLcVv/ikx3EQUCak#=.W~g.I_vMElTk@fVk;4sfEX33n*bOHWDx)hE&=mtFcSb^z)K5&LjWZO1.jBWfin;A210-JxB~$&G7J);pbUio0bm9K32;X*c;6;i02~R4"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block470

namespace DiskCovering.N24.Lower.B16.Profiles.Block471
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLGuGaE^~qd[1ZInTPd4:KXtWcLOqm/):Rx4c4hc41.q/Ab/9!9];MpHULZq2I$Bi2oZ.C02]XJKuiZ8I?cf]cLJgUpu?w-20*wBt?*ic05:4^w+G5Tzy^IKoF1[99l.=wNwunC?Fl2dB8hpCNOuJGWG2;BN6g5yf;Xx#78mBoL%7P(q:A1W*dg2));Axg1VUyexenl/j:Ov43+gEr6WCAK[2b?F2;(SDD2qU20Avc)%YZNykV7C#xCTH[z*GT]LSrlde+CvgKn#SyG7u9o02m4Yg5ZCJ44HsG3P58B9[e93y[V3o35j(F00S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block471

namespace DiskCovering.N24.Lower.B16.Profiles.Block472
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLHJW=Q+^L!&8rsls/j#/m6bnWDo*4!]7sS&aegm8:1k6AVnVl0B+l;0VEiFGY]$S0#pHU19t+V3]b/1P69vx0f3Nwf=y&&QSbq~$XExU18gh.hv4s)Vr?:N6%:m]L%1ioDK=oCK4;Xw#8EFYDGuPCjD*@Ni20co5KE,IBEtOHL@)PnNe.&HVv-L(Z(xUTMOkufFRls=p29!CFPQ$^qacO/86XA#02l,Ya,a)?ATNj#Bng.B05B5)z(7gL09+-je4xdX1cXun7zqHxATeY:#ghPFNCAMr;-rrUun$5(z*q-60o*JD00#zK"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block472

namespace DiskCovering.N24.Lower.B16.Profiles.Block473
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$RaG1sBmhG+aE^~qd?)Z3IDO.08u35^H*il(KZrg60NrYo0K6#p27rnHv@H7AfQ%FX+yEF0g+a@95(1zLkU$#n6#!gOA4:pUzy^2Z/ul^~@yF8XL.D#!D_s9y2(@wG/4AaD4wCXCu)j7.6~.PHl52QLutjiUthpAqR^N.r5o/cDQAzqcD_sBINVTeB/7jwj#_e_+dkLxnpe_2IM9u/o0[OL-,~t![0b?VO0*rzn3.ZEjfD8p,/l_?3Tm*0ev9JVqCSoXnz)T46OiQ[^002s"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block473

namespace DiskCovering.N24.Lower.B16.Profiles.Block474
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcBmhH1=Q+Y5vM]*jQ2JW~U-_lka^kspyZ~)bmH=yRmjGl1,5CS[h%.NqK:Dr$,T*g7/J^t4Tfhd?0dNul2[I1w0s$ZZFBaWlz$67g.zO~~02[TyiUFi/,~(^&qp:6]+/@_prXt)E(Ug,~nIAMDw*:YgB,W[&%*Zrk9VO&PVSa3iAzGyoi*c2rNfo:#utm5rthpw)2!zZ=axK9?fG%~bxF=ii02eks08x,d1_2~b1i%:r62jmNzzIQcpkxG)0fa6D00AWyz:xqt0:C?41.ime1b^q;U:7kV0l;?&00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block474

namespace DiskCovering.N24.Lower.B16.Profiles.Block475
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaG1sBmhG+=Q(mA,Gn*jN*_/!L-%jUZvbFW6$dbbVhVsR01Sozqac7Y1^I+$52e5],~)7IZ.sWrd-o2300LGRfS3SEb%2));YhDYfrr2bGJc:qNqG@TJ%rGg[LbofYLrcd##V[iYj]Z&MQ~!0xfZvu1qddrYgXh_N%_hxm[G325nL18%0-bHA2cWE1okGGYgD9H3.=$4fD8j*2!I960VE1C34k&eC56BkfD(e:/Ew-lnTVnSAwVTS0f3kT1@=JK210,tumb?5xLgT.0Vps8a3&;t00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block475

namespace DiskCovering.N24.Lower.B16.Profiles.Block476
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LlSn77[8$MO7RcBLGuGaE^~qd[1xQ%s,.L#7qHnTnx$&MIQhwZna7uU:JM/1OS!*@yFA*t?!CfH%37DK#D#90NuA(0!T3Umjl#Z,N2_T2q?df0e~z6s]p.hfDOn#ror+L,~(^(/q,SwZEBQ-%!=[s(q2S,7v]*JxXRHMirx_KA:0@GT$=^iLS[n[4&b2##M-%lS_7KeJ--QFs$w0%Eg4C*DUtI+eQ,_/dkORbKp4w]5h4J%3-^lDU.JZ_2xJKv0Kf@^3IH$[No7D6kOHhI0f3.O0s:A%0?u+QSPxK[gDwZ4I1Awcwp0b,%muWA&I0,+0KkBE-7m)R000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block476

namespace DiskCovering.N24.Lower.B16.Profiles.Block477
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RYe-bBmhH1=Rv^D=,K$wr4Ohv,T*gR2QY(5&ENxdEU*Ru1h=kr2I$Bj3@+W~G6&UgR[3D3w:QihhHn5H5[X_e!yqOAfgNBa0lRLn4j?Xm%s(f*HBbe@hj23_@6Vc?RhJ~z7T_/,#G2K)R8l?U7T_)bq;*++?Flt15kwi1q+5b_G7=W4OU%gnAcBx&MTPmYh/ppDk_bwo#Uxhnhyvo?xF=ihfD4,+fGEf!0~1gI0$:b*31M&sU.9DJxv~OCCSpi]$WRGT0AMBnL4s7*0g#]uEC9e%E*An^Kw_I63ji;&00#r2"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block477

namespace DiskCovering.N24.Lower.B16.Profiles.Block478
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7RcBLGuG=Q(mAjQ)wwls/*,@yJvNE&#^lx,tj:z-W-af%9Mld-o5YZm=wEaqt1Vr?E!n1@aDM3Wy0]4_cBa0?l,(3_J8;+/J=4A1L;$Hn/9,?a;%zfEWvaA%MJPT$=^if[k!PYgXhtq*?,=A[%g3h.60]WhU0CN6iSd*or0Qr6JrC(U6-3ksmW6p9yrAM7Srgh@Jsl(Gaat5.^Gk7?I5c5&&deGRuH47y!lqG6IZ(pbUk-nP3J25E#S:]shcTfEf#bWFRJF05B8)C]Sj~0gx?O6oAGTJ:[I6dq7[EfRhjpOXwJ7007[j"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block478

namespace DiskCovering.N24.Lower.B16.Profiles.Block479
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7RcBLGuG=Q(mAUmZiwls:2=@yXN(jDhno6np;~yKb.7kYVrvKc~C^PzA)y+zN-ZLl1xr2:.]w0zvgSrUa,4zy^IKU:./,u&=sy1GrcX2I2Rt!1)Kj0l1-t8CoKc+rmh9L=3B15bg^8E/]fM!9obDwX1R+QY]?c-GX1E+SM=*p%#p!M7+rPJA!)/6KhnY/44tjE^T&i3,e;@3e@l!E*1b@@7m!WATgH&#L)qKm.b;EPEY_WFa[nwESLh_kPGDo1^TFNA??Zh0^5bx1@msc1-RiK5)XL*JcWRIU:*X%VHghK1a;#h4g^!#00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block479

namespace DiskCovering.N24.Lower.B16.Profiles.Block480
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaG1sBmhG+=Q(mA,GnFRN*~A*U-u8lZ2(*@6$dbb0x5th7z+T5K:%gIJ?(jHO8]O92I$BiFlh(C0NUK&1bis;Bmj-8fg%@Ib%Yq^kAMx?J)mrYMCM[jYM6+CKSok5G^2g(BDg29kc(QSK4wqR66r4=xF=ihu)j7-Fs)LFBDl)YQcZ6O@6V*F)t4gHir_FHVl8UiYAHWQad1y?0dRx;5CE~RBLPN1AO,=!fUpAL0ytO%*Z~+WF%&:pCIomBE)oD:!5(V:z)S,G09+?l3jrh*FNMI7fD0P]0N@kZ00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block480

namespace DiskCovering.N24.Lower.B16.Profiles.Block481
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MOGUcBLGuGaF.],]5)=Q%%FS4@yFC&s!-kU!]7sT1h4_D2I$Bj5.!Q+G6&6YQSbq_;YhDQL5IKw]eJKgfG#Fs-8Z^L6np;~z!m^7fL]v$2IL/A-CTnY0Nueh3t%YtwU-K+K=gdVZbP?zqp:!%+/@_trXk!D(UhB7nJ+XVcLeq#Cf2D)%*eE49U.gP3G5=n7v]*WxXRHMirx_KA:0@G%l_*0NJStPL^6j&0]~X3SOIXLf*ArvfG[4#!hj3~5;N3M&=igX0AM5ofPj-c0Juy676a5KV9SB%P6GHq;Uey^a]+B2?MJmHU==Q@hd/:w00F;5"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block481

namespace DiskCovering.N24.Lower.B16.Profiles.Block482
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLHJWaF1X#eU(UYkU$7xguoY3tx^]7W*,1M4bhN35F(F&05=&cfRYS8nTPcE0V)8v0lR=w1_I@hrvV=U0KiB,!8E];DEI)~.SYZw0k#$a?;,K?@yF8KPe:miF#tVq6KhnY/44tjE^T&i3G5=[7v]*WxXRHM4&D+&k^9PxV25yGS#oV_;g^h?O^4syqLFCqcLet$Cf2El%;Pw*iY4YpV@Xy1h;o5U1?_&6r~/@&3*rQv0%j(N3.SVQ5E62L7YTqcC?2NfArydL0zfeV3^SBcWWX2*0AMgN$N(,91JICr76IfecMAaUpgRb@CCDSP03^%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block482

namespace DiskCovering.N24.Lower.B16.Profiles.Block483
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7RcBLGuG=Q(mAjQ(TKls/#*@yFB%Dgd_Bx,tj:U]UY?f%8_dd-o5YZm=w6QSbq~r;doM1%%8$3Wy0nkAMx@pa3sILG;HY1fT[N2JQ)@9id0Shy-)TA:0@GT$=^if[k!PYgXhtq*?,=!9B:RwW;wrLM.6dVkwdHl!tInMnY^BM10JPd;nIe65yV~BEtOHL@)PnNe.&HAPb9l*,!.702aUnz)@Gx0dS_VC-+fb0=#5YK$(f60?v]]gamAW1%f~e$@v:bNJStPaEJ=Q0[=/w*&qeNKo.,P+jt9P.?tM5KnGzG9ku^zZNM*_=C)V#0N@kZ00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block483

namespace DiskCovering.N24.Lower.B16.Profiles.Block484
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨613, "0RdA(2LlA.77[8$L[54KLjY4W8I1rlejQdhdLP*c0SG.,0CmAVD1H!p@yFqFMnL!/WFG(:0CdbhAo,Ad.R1VXeN@S?gC77Kg5bp=a$Rp/3J?(I)~(1cNOX23NF*WAh%O24WhK@BCd~+R@9Te2RHPRKIx,ULSrcYt&5_o;m7+]9,V#A?7D=u=C$OKeR)D&/Qi&J~02Vl]5C96L0::0&u:n+^3mi.u-3ATMgSZ4qOhr%#001G"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=204 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family11.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block484
