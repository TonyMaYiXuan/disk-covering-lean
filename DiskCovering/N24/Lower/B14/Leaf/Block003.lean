module

public import DiskCovering.N24.Lower.B14.Leaf.Terms
meta import DiskCovering.N24.Lower.B14.Leaf.Terms

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Leaf.P252
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vT)8L@]MZVgO/95CunP3P*q@S?z%Z[im8c6lcT?m-&GO09yb03m5,WV87~MKpl($SP%UzkOyM[fCW$n3B~_l3V:xWi~(*yK@0*p0?bM~00x(s3Q&[!jFO~DylD?x2[zvM04zWa2_l8wWk3xm@5js=8b^:(5)J)8j$l;/0000D[~Ywu5CKdB-]X5wFaRM5074@+!3n=%NItLr2mp^X^Ns0LGs_1n!hirE5B~5a00AHY^NrJN000I5^Nqt;5&o#V001Te0stTqfB*d8004lGhzJaU^3!EIhzJkwfJgukSAhTk^Kg%B00aL&06+o)^LkBO5pjS2zyKy32#3g_h/70q2dDr503aa%2mM9@Enq+j001Hc1Rn+.LIMB)5MTfRB0:NHDgYn/AOHd)03-tE0zv[-^NkH$^IPwGfB.j=^Hu#kGJ$]x05P0E2y8$A0JsPML*:8#LLdSn002k+5dHt0f4l$Z3@t(;=I*vpgX.K,L-K&*]ty5I0ABn600TO1/Kul#0l)wMyl;-jM2Elso5Vl@;0.jy]%,&OkiUEX5AzWb002an07QS_z(=c.^Noo+2%:N91V_#tOhf.x-DZD)K);V04MHG)000Gm00cK501-dO^N1Zh^Nr0r00D5]002Y)1SAAJL@[1p1V8[)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P252

namespace DiskCovering.N24.Lower.B14.Leaf.P253
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw9u?M=L?LBJV*p^@%I!vAz9c]Z6D$B!(4ST,-s9mepZNw8^C*Qr/70/upaT-B0K@l(r9dGlk(dITCIF_Z0Wm,)NKgq%Bmy#kC;@T*AOeyh=Bx:Z3nl/ifC8?TS[rQW2~JpE03iSX^NsAx0003I007V+1R):,LLwjlrD6a8+9SXK03sp(AMzpq03aX&76Jew1OOlZKmq?)0s.4=KuAJhf8--@06+i)EC2vV2mpWo5CH%NUH^]/0000W03,h*0zd)+^NkH$^M~(yiaa-_^M3t20000izx)68001mM^NsBt0002d2j@ak0095R01yCx^NK_04R]a#001Tc00KYK03-wDLInl=&oCz-0ssg9um,:T^NsBW-2-1W1V8#G@W)/:^L6bz06/&DTnqp_^E_,/-r]:I^Ns9-crHf^AR_-oW&i*N]&;a91ONa,zyJh502M~"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P253

namespace DiskCovering.N24.Lower.B14.Leaf.P254
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fm*%9vcx4Ra7G)0]_uqAO_NKA$)[cG(Z4oKmsxVP/I/2RM*S]8Ws[(u!s*PRe)izplCz^82&(LQbK^N/K;+z=BiNa^KEfK9smZr0131pAOhgn4.L9qzyQ%VF#zNTm:&/kNDq(&02n^32n(1WWIRAYkbx;jJNdu]K/uFk,~j1f?d,Uo;m+PX]Okh:OYDc8=8.v&5.ie1kX$.eo*)*#fQiq];I-/.TnPyP*$-p;1VPB,*Z@X~xCMbA2E=hrpd$bR5H.h+^M(aX=BnZB^Mml5Z2@2v-xGUp17H9N^A2r22pfO=dk2sN-2@un^Nr~][vC?u0N^bdKtR^#KokWa1Of)Y0RSQ:E?FWo5D?ak1P!1w0f1Hn01+5S0S3[Q]r_.r2KRW^fB(o6fBb.M00-Sq[GGKK]vZGUEC9p.vd]nkd5MGp0001600a%500DpsU;3oDKo9?Rfd~kHoB#j;f*/3#2KWPF^NoFH0e1rbMEC#zPyhe?Oh5nRLqGsK^NqPdfB+=[nZz3JAN]uoO~7U#5Fj9J,~a#cB*EeWF%ban/YS::-1F#WE(6kE]]Vwv5uz/mz(fD~zyJVC3:)A9[~nT20l-/k77XwJ0s-om^NZ^3C-$*Pum^.%$9]l84^h*)xF[UT002lu,~a$v0$X.HU=9Bn7zl?^-1K]21P_QFW&jWV^MTntfCxxGgJ@8det[Y_1RDT9lk^u9z#!O#AIqe@ynp]7]eA$F^G+[Bf7pM2m-eBUTi?mE5AS#-z!PHdAO8=IKmYRp^KcTt00I)50LJ2im/gzpv:*Tf3jqLuk4XUl(4dHr1OfsECI9~)/9%CE0e_DhzeWuJ5C8-2004l900Je5h/@K65fKUy;,4EmJKj/FfW!a*zyJU(L-wOn^NrC/00cmT^KwAE06=e4C((m?!2kci^Nrn3U*HgIU/9n;l7ImN](tZP1GNM]ycje9U-qF7j[#op2=;PS0001A^Ns9Q000631vcPb0$Jby9x5CF1?=s5+&Ho:m6[&@XMg~R0Du7l8vp/bd/LN#0aO0"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P254

namespace DiskCovering.N24.Lower.B14.Leaf.P255
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fd#$As!nML[Ehea]xm#5Cub5]Cq4*2ao]d(*RKZgMb3,@XLcfA4CN+0vi?G^ECBIegD+I3&H@F72f0-Bmig+0[LGv2A%yxhymmI2Iu,lcz]y;K)$8]U-KW]pa58a1UaDrZtyD1&=Zfj08D;#^3S:s0fsOSZHNJ^&-+a;0R0ajs]jFFwg;!30D3).2kXP&RuT+A2wK@.AP?v89n1V4=cw].813):@y6.+AjE=$3:#nIU-hK(001Lkclt+wh*t:-B7uMaaPR-DufPBR0_ufa.]$t0Lxe;tVk;LV&@Cc1gAfht-D7&sfB_E6^EK?82Lb:90(ZawFcJO$,~$2%F#v1/06,8BfQR=9,#7pO002M#^A_XS1~IP;-3onC5HSJ*7Z3-#SpY!]^NS=r0Dxux00I99Z,G$$U-wcKfB*m20007j^Nl=w^IP*.,~j,C^LS=F1-oSuFjfx[002Ms^NoeQyZ[^I^Nor#KmYRoKmfmxf7Ato1A%_5d0YShuYn480ssI10006Zga8C0@y7olf4wSp1VhC[lRJO@^G.C$04v;-00JT&zyJW8nTO-Dr__;*^DSjXC!PQQ0[LF-LI3~tJOo4@hj)5MA@:2O0OP&j,hlpiZ]Px*@y7oygYw6S]XhTwpS%E1=BslM0w4JjH~@!;&.pc+@w)o9!~g./-9x*N20#D*peqCd5HTVG5CA^R1~$0_zvcr15HSG2^NjUGz(J4y04P8I5HT6R1p!D9fPsk+KmZAV1OyC71pRstfFK_Za1a6j2mk)x01$uqzt/4Q.hPiY@.#TZ6bJ^y!~g:T-J[pY]a?p%3IqTFMKk~a7ytkLpfM1L^NSQJ^F]8%,[ZjS3kHA!A^LyRfG!^HNPzf/=F7nC,~He75CISQPk-abpnw1U&-S4kzrFxc06U%n^J%L*F#qvCx+MYzF(B+D]_1:GL686cC@n!^000"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P255

namespace DiskCovering.N24.Lower.B14.Leaf.P256
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vc/AR8%G+a]xkAAO^yNB@&SBB4s5,Ni6vQ0x1+gfCKyZ%8DSIRR)DhxGpMIH4iH*fB#Ydf;Oaq0Fi(GCwzlI03[tU4u$]pznmff2A]^[Q^THY2n@%dLLYz8xL,K]pTQrp00Kk-4/o4]*SQ9-]UdA%eD(pWME]YY^I*R[bU+h7d)aU.[=jB=IAlOOm-dj7s1WiC5FJ1P8-_Cp57)t5v;Ln.n7.;lAOJwvz(5oQCISKmHUR(t[4Auwfv?;=^G+:10u8@a0DuepufN6s5D+$3=BjEH0YHJbfG:c$6bJ+jN/5@#a3COTVjv6x6aoPQ2atde+FAer-6Ok;2EY?7]]-d95H^n+1n;*Tz(KG8*XTe03jhND^NIaD05_)@0KLEf1P#BO+yVFoARuf6^NrnX]]Vw-0Dm8X[G0=@08l?U1$VqV17i!kU-/:w!~OsOL9@pW^NsBM)8jwz^IA1K=ev3ALvc;3h)h5LAOHXPDWCu%@y7V%0788iB76[4DqsKr3@t(/v-aUvg#.!G06*kD;(M+D*6zX&cnp@&zyJT@^Nr?CasUvIEBW9800*F6^L!~BxPSPc-w0bz00)L-01i9/Kk$#_^Be6y5d-7KF#rGn05qmer-7go^Na03f5ZQT:AV0_c-Em3O)mfUzyR.Abl;C2$T$E0i2nEh5C7v3002P&076qQ+)sc20_ufJKmY(=ukZi^^NrxV2mD~)cZdH9Pj~:Y8,M=/UElx!03Xl*UjYCx$bbI[fdBvhj]pdW0oW-+1@DGcfPd_S17QJ_P!WIu2pa$Z^NI09c!00_0kMfN#3W)O(SCRUCH;?hcp;HmZu1gv=c)2/8,M=*]Dc4qK,dfV.RrjA0tVmz0Kh2#5D+#1^M:VYVBi2:K=frfAZ[8u04@i.0RvzR^Nnx307L$NfPu6G2(Ssj2m_p)]z3#$[[[nE^NP)7003^Q0NT"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P256

namespace DiskCovering.N24.Lower.B14.Leaf.P257
open Exact.Certificate.CompactStream
def code : Payload := ⟨293, "0RdA(4Fv+F9vc,9R74]p0]~N02[NHF2;TZ0pj0Xo2!.hWKnL-=hypPL3x+=mUl0J^-sCfncnrXwA#qdGUH]hm[~02$,^O,T:i$5dZ~rU*[a+%lz(4QFHVFNZ0HD^aKu9)@1pvgjfCOg.VPCldVF0gyJN$;Qq$vRA3-+*LPNLVazadxvE&n1w8Q/O#3I+MFAOz3(Bg@MFSV%AcGZ^rd0;s0MfPhu@5E6)xgAo!Bet[Y_0t?5;$=)Y5=CYzM0r%,YzhEH1Tc[iO2mk-f[~U.:fe3]@CIKi12r&ErzxW?UAV9^V.e(pb04hFT003ROfP)VJ0N,!?00azg^NcG*yZ^Ca03ZwG00ZGc72pOB8y)_.4Ku(1g,Q4Tc%T3XOMn1HfC2-zF_*g0^1bCm^L@0*AYlLh3.6L9fPsJj^NqHA=Bjt:2oNzW1=#XQpg/&t^NsBsmv](=3,7zfyZ~4L=Bjb)9]:OaL,+t2.NO2^WBD8c]r~U~L66[6FhBpm0R]j7]bAVu[~(/;[tFBokMIy.kJZpEx4*za1~(/?]]-X71Q[AQ@xu.5=DO8q]y+c!fIxwd0E+,V+W!Ft?8W.=P5/Nf2mk-7KmY&gfB*qN^Np3-02:1j01vak;^=W1fdBwM+ui?Tk?KM$yahMB^Nr+:0007b0.&,*]2]sk^NmkC0wPcU03Ida=&B*zJ@P?&3ZMW"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G24.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P257

namespace DiskCovering.N24.Lower.B14.Leaf.P258
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTn^R6[:oa]y99kPSyx0DZhl0zDO2U-N[e/SBdeKn5%S6X?g4&-gAA0ZxPg(^^xs0aNw:]0v[E@$$5:QYe&1qOnk:7b$/#F=m52Py,2or2sIwz#u392#Ww^V!&)vpb-7X1O,5ZF./ZR!~seG.?dqzM8+lj000mC0096906+JDKo?9@]DjB/r~v:6.N:e#KnOqo]D1%efPerq7:ED,]s-yb1OR]kKnMT-yZ[@J^JVy+0s-UZL[VPxM1TN55I@V1]]#aJ0s-U3pdbJMAOHXO0001SNB_Uzn+JdZ^L@s7N5CfkZ~ycF000Ju0099301ycg0Ra#YT6YitAK(9jfPk+P00#+:0Gt2,AS=685%2y0KfV9J@rL%6AOHXX2!McYNB(sJ8qa?u&Hn%X$?ZZW[Tzg@t-7TW8xR0-fIt8M006X80FV5D9slS6+5i0k0000#19Pqfs8B:e9],:I5CH%H6ff[sGr$)Bf+2wz^NsB+03Z=8Kl,3x-D7i367T:2kN%+o0w4bWA?,pZ0009_03afKCI27,fBFC,0j,DoP$2*i2tYtL1V7=1@y0fu2mk:80GWS~,~a#?0099K0WbLhxBhSt1ONy:2B-B"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P258

namespace DiskCovering.N24.Lower.B14.Leaf.P259
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L@-GYa]xj?kPTONx8hJABP#$8G9REv0K]Ma@:cf,RDQq)LIBhN&43N@-4E^q7/r)i93Tw.1xf%h2B0WZz!aY3M5qE_iiI+f0~#xp05O7;xl]v60L4H!p,:Gd0T_xLg_?wbPz?Q(5DkDa]y.Pr/[INdEd(hqgJAxmAOHW*1ONaUNB]r:frtQzkbnq;]s03Q1WbSbM92UD2mpv_004-wB4QVaF%!T5]~!Pn[T#,!0DHgxya+%91Q7udggS@_004jd=CgWrfCz+t5hVDJB4Pj]A?,p+00Kf1^ImwI002MVmY=Uxc]l(20FZ?o0uc_h^Mvj?09eEO00IyIZvg,Rg#,Wu0006=AR.B%0t6x/@y6u9006ju;%.*TNq$BR4!]5e0zLmBBqAaJ^No!:003YA0TF=#04)RnXa8UT^MYwQ^NaN:a?ddpPk-ab004w0^Lo@)B5=Dz6eL0d8bSgiA?-*n00bc,2fz9Nz/T8u^NrCv002OHjnoK0u%Lhlz/!.AfC!I&^A~MA=Bjbjq5uF4v-Y7W$cOyYfCvwN5B:lC0TB/YV1NO&0Em&@5)hD(ArS!pLhuj)cnknU1??,/0Ems$00nTMkN(5_*gyOKaqs]CNB]r.cfbG]^M,9P01y%XUjHBgiGTbq1V5*MKq))[0EhSh^AJTO0RR9H=BaZ10,_("⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P259

namespace DiskCovering.N24.Lower.B14.Leaf.P260
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L@-GYg8)K9kPTR8Z-4O@M?*qIzy4r~01Ri)QGh8D^1?LYW&orY0Z8Eh)qo~U%mGh,0+f3oa0;%pRQ^vkLIBhN&43H=6477;D,]Ywa+m?[0_TK%Q(z2i4JK3oN&qnsz&LON29y9^XF$ZLAm8)?.:4ja004l*Kc=izAOG.L001CF]^W:[/:qT&PVf-A!T.mMFW:+Fp$Gr~K.=Aj01*%A=I(G?]tx$m0M7sa016,g[4Z3(=Bjf1]@p,70002bL&!ktiHFDq^NMXe00-m8](t_w0e_DhZ3qAWxqo*6-r,kK[~UnifB*i$0001whyy5);*MNA0sr@9zyHty^Nr@wKmY(YU-h*cnMwcPXAn4m^BBrK0RR92PyhfR=Bjb)00=MM0Eq]P5Cn(,0EmD97l-4:#AE-.G5[/00008v000^+001F?02*Kb6A%CRo&W#PKmY&%fC!D;&@%Ey=c;Q6AOs)(]y+c#KtKQ)h/2%P00d775B!9L00-.x@kf52z$O3x6951M000)CbpdSjQGi.j0ui[=LP8S^0U[hZA^L.--s5^(hyVx%AOIjMVDA4401y%M69148Kn(!?LI5BB^MCC-03cug,Ua]w0ssLB34lXizw;LyJAeP7!~j4*^Ns5N2+W=E;_&f@@x$pBhj0K$03aubf2~3y0=3&X02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P260

namespace DiskCovering.N24.Lower.B14.Leaf.P261
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn3IqTLA^4tKLqtO(V1rOX15gck1MTu$5iv5r^K:C3PnZIm3[@r*9uNkAKvbXuAj$%T0K=;IIbbR%WB;j~1pa?wz$]e(7:9o~KgbOLfayR6E,Wi3f^:^#034!]4JZJ]&Hyn[U]pj1mH^@XKsew7208%eDu8J~ct^(/H(z0K^Be2c0C0bQ2ng?18:kS7Awdx#A?-*J00KY~^KtK7[~UI(00!VA00=Tw[zVkA0d9Z)ANc;P01yBH]Qv**0]]E_vJe0OEhpc9fCdBL004kM00-.y1V$(jM1)KL]zL!(?Z).]8wdXXA^3!Bq96bu(f^+$5CH)Xf50CA](u-N03GlDwE@;UKiy?]A?,pcpbZE%FaQw.009vY0En*x2#AG1^JaBC00H0eKfnK/1ONa80009(^Ns9e&HvI==BfE;0099H:rfE=]9XV500aUm0E9#U5evWo03Z@(A?t)Dph5s51OP-C000PufPct]APb0q^L!0D^LBkR007@r]81nfhw+F1fPer12mlBK^M3xMF#iDvKmbJW5gn)uKvw$l0DJ%d00KS#03-v+^NsA:0RR$DA^;O/A?,p&000C307t+2uzvslA:IG~A?,vaApif0[GEBO@y76t^M&k#0]]n:],FK%^KtI$06:5L)Cd3ofAx=tAOb:14F37T01$[(0TBZLH&8GDLVyB9KmbTY00cke0$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P261

namespace DiskCovering.N24.Lower.B14.Leaf.P262
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x][:RYW5qasWa!AO__qzAb.UJd6N+aGz8%Kn?eeyZOX;?n*YKa]yQmz!ty%0d)XqIKUQ/&.myk09%9wLa+qmZ]!zH29L_Eg89[j[y(&~V*pqYcC$zbXttXT&-v,)SU;&!kOL$DfErK^0jmJYAOz3s0c!whKpPWK8~Fe.JfyrN^L@/[00JHVR3ZQXi=*Q;fPer1A^fCg]@pv~-t&7.5C9Pm00095z/T2^5B-nI0?k4:kN?RQ0sjC0AOHXX0#5L,]_K)W01puV0097t01y!a1V;Z%x@A%(00968^Nq5+004l0gjfgwcnAOh0f2^PARCAP6~ZC@VG#fj[~Sbi-g3J3zz9G8&iDWP5FLOF0wF-FAR+(!,~a$%i3kV/AOHXm5D*am5D2j#0x#nbzybgK]y+c#1PA~Fz.:ZiD0hE~00AKQ^MC$K0ssL3^NoEx0G$E.009Bm]oq0rZ~Vdk2:.]H^Noc:000I5^Nj+$]%O7M^NMk?^NkidfB=0G0P#Tp001EQ01QQNL.Xn;v,,;J001NZ01?OP5E@-Mm-e9,00]p[00-nh,TycM]2*PQ@yCBH]@pvW0018!00JTqLLnd?^DFNh03+Y.g6(@Y^NMX8x&QmW074)D1VBgtf[otow*Uo$hyVZx0RRF35C9PoAO0aQFaHr5A?,pYK!5+lL-wH-gaCjf0)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P262

namespace DiskCovering.N24.Lower.B14.Leaf.P263
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x]_;L@-GYa]xj@kO=atw_=y2MP[5x0)+I7!~pU=%m3-l0bf7]0Nf+!U(kS6phv6#^5pKRDgZVY02;;!6v@g*Z*m1tK;fiMFcu02VIYWTXA1/aKszV]4afl5[v9g-J0._c)&,fs05(t!q5/v2%fdmw2=6ZXBtQNkL-vC-^M3W,0098dANc@Q5D)+W[2YX[j_s675#Ik0F#quoKm0:*U-L-L0RNBz5CH)(0B]2U[J=B=&Y/(g004jifCK(O06+u),~m7g0s;#go&o:=1R=_jL@mZ9)CfQT^NYYmeNg.L]sItp006:201*fPJJt~ZA,xzpF7N5C0Wbgo^Nr:@000ml1UCWzs(_Ci=BWbgv-X/LPyhgH000C+0wM84@kUmj]]VythyVzX0EmDH2uP5CD_IoOz#.^b5fLB#?!I&W^3B~l00F/M=j!$[pn=U)001EP;svYh2mk-8002Tj00cll073)+5;lEM=(~dcAOHeC00KS#2k(E*ghT)r5JX~t07OIV2RsA,0006IAOHaQ000mW0wJ]mKtu)rYrp?iL-HW[0Du4h5D2.:5)a_4?AP^62lxCx000OH00V!JyP,fJklW,b^0n.e]L%oE0B[?Q2*:~c(_92hL;8ek.U]_fzyJfkkpBPq^K/boKjJ@C[oI7H[~V:D00zW^003724x9"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P263

namespace DiskCovering.N24.Lower.B14.Leaf.P264
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vT)8L@]MZf&g+f5Cd3X3qt=HmH.BAPpT#v2e1E[(SP$$-Q(j/0cijl(0B7*]y/B^0oec/8.Ynn5A/&r4rBmm15gK-$N.!UnilvoW^5.4DX3_MfOS9*16ly~],7HmDw6-h/^CDFm.443fEvIDup_G&fS?CL^Np:8000C,L@7XK=BiEYd-k9bL-wH,^Nr8?;(=LI^GMx0L-vId=BP345C8%G00A%p00dwH00KY+51aVJ001HZ0srzMyZ&GR002lojI2mN5&d_ppAY_/0FVF02:.^q^NqDU004mh]8$hG*cbo*xbKT$0T18*=Bt72tN-K2j[#oo0003A0006b00aN:]]Q~q4gdf75C8xH=Bj^600cru07OJY^Kh^zXT*R100005Kd1y[^8NM101$^Wpa3[kKmY&xL-wH)zyJT[0FZ@F[x):6^K0un004LY0ayqCe-)t.AR-6o004wU]]Q]N8]hx)A?,pa=BkfR2#^z@=(~z,ZprWe[/T&F0wM$,Kk=.q03ZMWmH+;*2!sGS,FO%PViEuSA^K!Y;fw7-0Js1DAr)W%LI3~)-s5^5fCdlz5C8x[000Py5gAyKA^lZM0BQgLVgLVd;^/W;ApigY5CIU101+V)01nXb0E7en2tYst0006&002Zl00Kk+fqV4C2mAmBfC!L)m5B%dAFmM+"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P264

namespace DiskCovering.N24.Lower.B14.Leaf.P265
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,/L@]MZQUFp!kOfv;Z-E&VlS2R:?oPX~paWO[2aEsc4R[fWujCql0p,vE&^gtl^B.Kw0$BhWBa]gxjX-V_0boD$8c,pOQUEmoX(W&WmrErQ:xyYG3od]FS?)B(pc?0q6CeXFAOgk)fRun4ViFDd1Rh/.5CI;f0UrO5n1Bxe5BUIq01zMm-]pHym-eZb009yZ0U!Agd-V^$#J~Uq^Nq.n06,S+L@i;GAS1ts?THw[z#.^)^IP3I^NqbLKnDnK0Dy!.aDV?+L&XRJfB/Aq01y0#0RRX9^NMXe00=u&&w&5]Kdgjc000CC0RPxT0E8C+07M^b1Vlu=08~r:000sI]6FguH~-]503YA~E&d.;v48*o?WXpeU-qFiIEVkt]]P;q0Jiu4AO-[+z5*Y=,1GjU@7VUA0Du4ghzI_xf7I]:0Mq~a=E]E!4)6g@5dZ%H^NI*s+V~IuzyLrX^NIC.&HyMsAGiPa0!iQicmMx=01xzm0RRVx^9pUe2gnJB;g(dq0w53okN-u*^L!3W0WkmoAc7SDL-w85KmYs$0R-dkA^wC--6MN%05I;~04L4:^M(z90;.GI^Nr=bi~s,zKmY&W0blySKmY%5000P,Efeqn^NqzkzyJ0y1Y"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P265

namespace DiskCovering.N24.Lower.B14.Leaf.P266
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x][:L@-GYQvgylkPTK~@:=2auCM^2^K?b_^CtY~24D(Hm-#-.^EmB=0hj[w.?ZSp?(Fw)GXPQ,z!d+-rhp+@S%4^J1t5@2DS.gKnMkx)#mdD(Km]fM0g8ZONC7qMG[)Z?um&uEktzTwz!aDUF9[.x0xu5=!~g%]17H5YAprl75D).o007Ve0006200RU71OL[^0RS/p01x.p0RRvo0CfTo$OS]dfB*ph2nl!m1jGP%0Ds5;2mpZq?QaI2z.:ZBf9((XpZ~CrfB*vBfB*mdfCDD*Gyk?t^NXuH^Ns5]0009!]Qw3~03,hq0zd)+1OK2P0RU(KP45Z,5BTo?01yBG#Q*:SfdBvh5C8xG00a6c%=AwIzyD^d07.96C/Y,D07O6jpYQ+N5#In1Apijo]s0D15&!s*AOH]$^M:v[6fhs_^B!qDKwkI%?Z):ia]vGT]^G./pZy4b^NM]!00STY-V(!4KmY)L000O81ONZzKmY(h5fGFB^B)]M0RaF3kPrYM0Wkmn9q.tefCz~301Hr.0zdKo@x^7j35Wm)2q:5U^NqQB2sHoe[iLSG2oTFpCI$by^1.xpf4__6000C8002M-0Z2dq]]Q*J1E^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P266

namespace DiskCovering.N24.Lower.B14.Leaf.P267
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn5Df$eA^4tRLse8JW=Au7EFcRu;ebKBs-J,tsQ;:A^MoNBUSJEC05[A#zd]3YfcB69[q%]Z*;/y-fG%)/Baj5Ky~s9zI38dNKp;lkVOdd0fD5?C0?^V9IRGyh0paQbvjAp5fET0*!1=4OAm79R.sjwZ00E=M1OyL&f8+oF06+i$.NyE&KnMT,PXGV;fd~MA^5z6VAMgL00003200FP?^NRI6CJ.l$]]Q*L0ssI3KmY,,Km,I+0Dt5J!~j4.zvKiz06=e0oCrVw6A%Fa[VbPr08jq?01f~EfdVh?fPer1Bfs:C0zd#D^Nrs/00N+200C;O2SqRd[hW/d08#DlAw)m[KtKQhKmY&)004j@M0=?3Z,3MT001M0^Fl9xa#8R91b6,cNB]%;S-W8iK:z://Kw3w^2Rj#^Ngzb000Aj00zK703^H^.?^#aKtzXs0w4e!000mE,]k[k1.6U*r~d!WBk%wJU-qFSCI!i0L[Xk;5dZ)j009sG04EX.8~-o^01*)Z022R?0Wbjo03Of&0SaeufB/aH0%8,0LLfjO],7WL#Ed@[fPer9000Px009Tc:wD]f-K%#@01*ix01?,oAqfxwMX:+=]y+c,97un?5+DEoAOI1900AKl5)hFPArSxo^BwIxlK:y=KmY&%fB/l(0A:)NMZN!6]/a~P0S*8Eu=C;Ni$DYY#L?$t^L/ED01C"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P267

namespace DiskCovering.N24.Lower.B14.Leaf.P268
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vT)8L@]Vca]y99&.!@WzDg(n(yRb^A=Ed60k!_0Y+wA)2Y)mG$PB.2&M*bvkOndU/=x)5i~(:T0BoRR7f1j!cnG+@fG*(xG6Ko=6qLYgmlhS3fHnj,7mNXS01AG9E+8bxkOMLR0BoQo8(0Qv@yT&s?6,#vB5tyR2:.?9kPrbO00AEV]_T_r=DUK70TB=ah:h;t2oRtE$cO*]fB*o0,Xq[pDF.)/03ZMWksts7]viMV[M:%K@y6hdfB*eQAOHY&](u6+]=;utKkt9]d@aIi1R?2-77+vDAow5v]%[-R]r~$v[~UyxAOHXZzx%*0^L*_j,~R.L00JaG0pJ7x0+0Xz](b/v^M)3G^4.SB00F/M0?mRZ]008@xBv+MqFulL0l0t?0057G5Bz^D00-m81%Lnn7ytkKfB/Zd00=wP0RTvV,_8t70Spw02:_2B=DKnHzyJgU001Bh004kbhyXw&fCL0Y]]K8k0RaQwAPE2f[fvaM]ongL@y7Ov0EBO3gn)$v0z;1+JU]:p=Bi[vz..C300-._0Dwq][l)[9cl:Do00.a/=@~o^CM5mu0ssU5kdFWE,~a(uU-qFk01+GDrg9,bkN?RV^N4LU002(?^Nou.^I$%!03*Ni!ax8Z06ZoC0D/GjB:&+,],6K/^J(ov3QRBkyaji,KmY)P5fa$M-2_=]^NrVA00cyP0(OiH^6l+B0x0"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P268

namespace DiskCovering.N24.Lower.B14.Leaf.P269
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vT)8R6[:of&g+vPz6X_,y$pnw4MMy?avC(A=C*t0MK]+0I.HO7XOi?*Z/gufIk/l1F[[01OG^r0ocG615?Q^aeyr#pcza809%9xN3aCrxAF~8hz&*nh#.Uh4MAdraeysA0Z,=w-]vH*P!gyO0Lp+G46FgG2;qb5Dd[3+000990008S0001pKp@^xL@h!lBme)zz(=Q94gdf70ssI2]sRyB=&8aSAOIuZ^KdOZ@y7ORKmY&:AO,*cApnG65CH)I^BwFy5drW25HJ7%]]RE-KmWi+000O8^Nrm^ze(Uf6aWDMfB%6l0sjSff6f9R5Lb8qU&H@)]];sT&Hz9GSMUFSkMDns000m41b6/U00e*l5P$+S[2YXoun++sIoCV;[Qxwx00KY%Kk=(oe@#Lr@y68?]vif-:IMV.^K4N&0suev#8w1AJOls#89)F4]]aX90RRyp0096HVlhtu?D)2y02__R5&]4K-6eZb$N&FyfB*o80000QAs@;*E+7B?2.QL+h/:4*[)S^xEJ6MMu;PSFA7DZw0ssIa@k4%e][d$8^M^Or]$_p~3/9AN@k4%c^2O~$G~PYGjsO4vknjKZc!&T95#RgaKX3ouU%&tV6d=b)?%:y~^L?.X9]:ONh:8mE0a%0j5fK0X4*&oFL-L?a06-ZB"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P269

namespace DiskCovering.N24.Lower.B14.Leaf.P270
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTk^L@]MZQUG%?kON3)@@SaJW*[CfBkBlc0RsQ@,?;e,FPZ/[$g//YYG4X~02sgjRDdBpS%4]hFa.yP0$~80BoGNii2#g13IQX&S?*ef0AJ()rqP]b4R*6p0Kqg]qyU,tD3Ach/mBAXU?oCNVSp%rhzt^~mV^;Uf)kX4^K#ue0KiB4C-.Qf4FCWDIy;XXv-Y7?cmMzhf4_~Q=Bjbs0001JKb[.m000C!KmQ].^LOt)^NjHG00D/805Bi[CLjP]L-wVYfB+DSkpBPr/#Kyb5f+F4KlKm*2mqh_^Nqng^Nr[j0002a00crr0ErAtANhy;H1Gfb82?9$03ZPX^NoRP000*6&-T(20T1@o&hh]Nq5uE=yMTlP[9J0_kPs2;,_Q(P002Yfpa0sxWIuoY2ml_hfLZ@m2n+xJ[G5cc&/CLs-otxt^NjXwm/llxAOHXS2qXVEKmq@j^NsB?Z~y/cTmY1b=BjayLI5BGe^!L,004i;5%2nd;u*Fq.z4@.KmY?(NPmC*cmTiwqyRVm0wf]:snyyB0CK.s0BC:!dhh=M0e%1&]6-@mnE(h0,~ay5000O@0RT(]AQ6Co0Wc5%:H.Ij1o!]]SP*~+PywIw0E7SjkN?M,5C8&y^Ns9[01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P270

namespace DiskCovering.N24.Lower.B14.Leaf.P271
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vT%8R8%7(V*oNVAO_Wf=/(wXs?A0dkAmaE5TpQT^MV1q8ej=nfDQT(KR@XT]ZJDjm-#Z10ZW7i5[ZL3@aM](-CX-4-3j1Niweq$Qc4650,jL,6!PN8C-?2405MP!7EA$6[T$aZOv(Yk2;qXvFYN:[fDim80RRXH^Nel80iY89C.MR&6VLzv0RRC3001BP00ICI^Nr:@002,g0s#a7KuRVcz$5;w1VjJ-R6qa:D1ZQf5dZ,J?kDA)5C9M%00IDz2fzCO001EYFaQ7v0097y01y!Y[/fCH^L!B,06+(C^NTG205Ny_L%0ATfCvjj]r*sh06a(E,v5_kzyIeS0001YfPi!i2ulJ85C8!n^Nrs.5&i%8zyJYI0006Z^No98z&Z/(0Du4lH~-?TBmckuAV2?h^6qgzC1eIgAOHvl0099I^G2jR0s&w90s.l6AQB.~0w1IR&H?9-]D1)exB,XnAOHX!);zXS0we;,#5y7X7JxtmU/RT=^Ns7h00c%0IwCv,ydXRu](t_f02]ymL;,^M2$4Vln1p_-h/@my]D/Sv2#A0Oh/:4y(Et$^AOH~]0wy8RiHNiU5BUIq]%]fyKnJ[3k3hr#5U79%5dZ)ZAR.B;00/_v=Bf=c^Nr$LAOHdz]sAID-352BL!cl3hy(ygfPeuAFaH1f-Qt.0gdnz15x@tI01xgVlK/rA0TJK:B0:_ZAtC;(,TnXs,7y~j00JMqp5Nji/;DOX07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P271

namespace DiskCovering.N24.Lower.B14.Leaf.P272
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTn^L@]MZQvgCkPz6R]e55!7Qjh=q8Sw=z0?oQ3bNL3CfB#GY^E2)B-]aSQ[bMA&FN?@q)c^aOfG$V;S(pUz&JY=a0G//fqwE%TX,P,]1;kC&no:$Z0K8xekN@0)09,&xOCSbh)BxE)fHtrU$p9vOLBDVYLkr8o1R)AKzv/)0ghT[f^KtC@06/?HBnUtNKl~6x1OP,tKm:#&07yhY5fI!2h?@+w=d1DcZ_1fV002lo^No&F000O71V6xlL-5:Fn2WpsasU7SNB]r-2f#!C07O6J^Nqdy^Nr@AKmY)KL%-wC^AM:#0RR9W&-SAe-tK!~30;pu^5yM3=Ie4KpkM$08~?^UkN?My5C8%I001Bn^Nrzc^Ns2oFaS1p2nN6d1#pOfI7C1M2jBnx00002002Mo00aOaAOG;I^Nfu[000L&5Dmb90w6H_+5i9o^NnphKqmnpKtwnI0z[m7gZRV*KtKRM000OA004kQ0006&002Y;ckw[g0Dyvrm-8W$04N9m5CH%3^BwIzZvp=R0098n^52U.AS2)N0zv:FKn9uupWprdd-Xen;^-w)=BjLbAPt)BHJ_d?);zeZ000D?zzPs7zyL%b00cxp07PUA:)XWu^4-(I^I8o%062I50O9_u2p50/SO=;B]D2f7s0oM%5#In1kRbpO^L[FYzvup.d%yrk01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P272

namespace DiskCovering.N24.Lower.B14.Leaf.P273
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vT,9L@]MZVgOP?PzgtHenLC_sb~QEen3oA3N!E#OaX8CfGvOh1&jZwuy?$?pbo^WSO=,/kOyM[fCW$n3B~_l3V:xWi~(*CK@0*p0?i6L00xhkAp^Fd7Qul*3Vnn;14u1?WPl40N&,:.U:Q&YO#Og0PzI6!mxP0VgLIb@AOHXb5CQN2Kfa@e1R;+hL@oj*oD2W_5dZuTun+(6?8p9^E&u/j002a9^M,xF2mxq?1:gVv002MI00aUc000sI^NP)2004&nhzx,M]g;lM0S?Dy2:.]g5Fh]$0ssL4^NlW50FV9ekcsdJ-4laP0000w]PElf^0F-E@yZ76a3BBwU-q3.kpKVz5dZ/J5C9PoKm0:+^M3-X000L7^Nr?G0h7TmAO8=5^M3wL1HEw_00axbf8+!JKtKQh.NyE!z)U~;4e$T;0uTTI2mk,y01p8I1dQ+iga7_r+#moAZ~y,gOFRGpKmY(pz!Lw/[,IN:ki1koOS_4G0GI#(5C9s0-6MN3$N&HIfB*:p03+S~zx+%9;*IS!gg[/0A^!kG^I8vH01=x@zkmO*[QQKZP(*Jvz,oj1AJ#,r005H2r~np,^NpTC]y-@l00)1?]r~,d!~g&R02b4~L;nCwL@[1p.Ujxbzyw3T;f(D%2ycJ;h/:3HA?YG1AOHX%04/"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P273

namespace DiskCovering.N24.Lower.B14.Leaf.P274
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw8x-//L@]JUVgMvXise?VxTJsvOgI3kP@8(s-s9[8xBQI;^N15X^4-#^ssJ/!WB@Zwwd7C-^K+9t0(ig]C6EcEIRKJCStyhOk^~6[/9B.f7JL9:?Z:ZPzqkM;3(G/500Ak:=&E!rB0vBC1ONa401yB!00]@401$^Xpa9r@AOHXTfB*moAOE5^AOIpF00aLb06+o&^L^Y]W8gpkFaQw.00c:K0blyS^Ns2(&j0[U2mk-80[LF,00012^9_Cs@W:~fd?5lQ]]QjKfAjzv03iSmAOQ?kzyJJz^Nrn6pannbfB,_w00cxt0K3Ep-1$3CfC~TrdO!*x^M*__^Bx?L0RaF3a1a0:G(Z3Tcpv_(,~a$7=Bmr[=BjJAAOHXz=BkhL,_9pX6A%C-00@@k^NqDS]$d1k05^]xZTtWN0s+@n"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G25.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P274

namespace DiskCovering.N24.Lower.B14.Leaf.P275
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fd#$As!hKRCXpJbO1CXfImZ3W7FaA0/$1d2pP]]22BU_dx4G6IhX)(A1Z?0:wov*$N=^L0)PP,1HrOD]Z~K/fC3u,2]:c^Z6F0O0Iom;+(1CY0IQG(3LsH.z/Y-xFcdN=5-*[rUIFtE0S5Gd3Sal?24CZ3pCA/*WGH^c@6IYbAOrQ[L;]Uc4JOT!B7OoOS?xk56aWAafB?#;^9]Vc03c!&^MBxc0002r^Nrt@0tP%?03K/qfPZuV0D+CDKnM-10009:Aphw207GNH00o[k09oJw&QJgVaR:kZ/l_o#Ko_4),~k2[bi=DuYybodWBxvb1CRh9gAf1;^Iz.^^NVde00Q8DAY..U3.f^D004jj1Q;_w?!![+z#zx_+q.KG]]aR+^NlS!6Tkoc^N27g00FWP(6ZkE0006[^Nr?m000Es[X!eD#:@+i000gpKmY)6000Yx002M0wqhNi018aE71*/=.;sLi,~b?O03i7ifdd]e5.pM=fRKj_Ar??QV,w&23_6r,2m$awfpT~OG4KEH2jB/0fKd;;0WKJa20s7)VgLjJ01hD]EfxvlC7uF8$N+:ofI*A~FgH$rz5)zD[T@xof&Jhe^G,)SfOG;UXP!=gF8~n^5D?fO@z,~P6A$kuAPw:mAVNR@UJ3#tUElx![Uwz+&kq3aBqGsIe[H(&,.XJ):EI;H011cp000g7CLkg_F!]hh:%I?Y-s5]vVcd=Z,U1=eNJF4mMZ^2tFaR+5cmaqG08Bn^@kcTyh@lmc$d[Zsafk?A-eYRa,~Z17J?%m(3F2Y?^J&ePfC2wK./[Fu00Jrb0:![p9vR:M:A)ZWArb%iz(4;hDj)y=0005LKmX):00V!@^JVV53P2z~,=pI:@kaNIH?4!Nhq]S]OFRS#07L:rz(B[LAOr=303ss9^NkOfAY-Y.1O_iG0000W2pFY!0D#y4004"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P275

namespace DiskCovering.N24.Lower.B14.Leaf.P276
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9vKl2RAeS1V*oQWz#l@Z$#G(j06dBlhymtR0vQzNWgrj2Vtat=aY-#OnNdk[1Pow1r~y0kH!KfF9Pj:w^NVwQ[Q!j;00VXZ4:W)drT@FmkOvF=un!L2$OA+HKyd(@2w.)=c#sB&AQ]F2paA%rfL]3l]QV#_kOt/g8zXP-ey]+^/ytjT7yo.z4Q^jHIKcxD+xz4JfD;Zpm!Fv&04:4+GQtYi$N.+M0A:(r+k@D[KVAwz=Q[8vZucVM,T(qJ=6ZrqKndzIEdT%iVjv)5A[k]6O78FxAOHUlzyJU?3.wze0E3B-NB]q=2!H%70002l=DO9)5CRYH0RaOLfdC%;e254bNQ;q.3xEIwcmMzd000AS@z(a93H.-6Bj5l4]KP-1FaQ7:/J*IPj[hkhw*Wwa1i#1NK[a0O*nj]9000trAY%dGC/b985f8#5A@*KY3_fH[LHq&)AYwuUA:aTY0Rs]svQJNvfCz~p5ekA/B:_Pj1HIlNcmMzn0^.zT5fKa!A^j9Uh,v@Ul!yon4_bs&zyJU?hr9p:KX!-hfB*tP0udo?AyFOxqBvkAcmPC1fB*nQ01*lgLL~wF=+05?Kg.L@0eA/k4:Ay@000sofB=bA@/uK(5U7Y3F%S@U6(j,%F(l5y0k8lN000O908an@V*&sGACJ%w5Wp$uV-nI6EHCg710C[7Aprpa2pEA70^5L81ON~P35CbRU.LpH!MXwrCA~6830;pI,=qWoJHMzR8~y.XG2Y$Z^L6D!fsg.A2mk.p#6o_o7]q=,]^9sgKr455l!MFw2p^A_Au#_]o8XcV#@ixj^1bal7ysebo(zBp00v+C^0SRRBa8q)diVeU0005o2neSD00denAp*^-MK(YHfVaQ?Mt_eJ?zZ,;Kmr07JU~Sr0D+4Mi2#;00t5?^[~Cxrh5]e)5fY?:^B;@eE_:pQAOHV=A^L-o^NrsE00BJ101zku2-Tqz7-GW]yg&p/5CDke5dZl402r3C5ftzM1YZ:aqCNluJj6&!Z~y*G03WgbMf1P@00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P276

namespace DiskCovering.N24.Lower.B14.Leaf.P277
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vT,BQ&c7*V*o/mAO_Nbza:mZxB@HV2l6gofD7;N6=4lxR8zn3fCBndWCL8wfDafhtFQ-W^G?D9!N:pw&J~ycak2q@*&qN104xXK@,OzD00HIy^KI:WdFcQSFc,uD0psKVbM$_+3-FB/VD3GTcl,zv000B9U-x:.[N9BEKo9@U1OS,+08IZ#4S)?c0KMPNU2wj00FM%X06:A=Kx:yk3Gm1OzyR1lzvnPz@$q=YgAf7xxCaG.00IFe^NIaD00]j505!k:02k+YL;Ju;h~T5SfoFIKW&$D-0EmtS0Z11B0i6H-1r]Iv8MpuZ?V.IL[~Sp,2Y@S@14FhL10R3=&~N~O2pInmh6]iMm.Z4GA~:h#AY1;.bHBU/SpRqi,tO/eJOBV1iin5#^L*_uVgLV5000U8@ys=/0Z4#/0j~f50K0%dkcB@s073rsB3.wRDm(xrLkt9jZ~zF39]:-nU.4tM07yk2]]RNOULXKWp$JX=5g[Z%?$!36pXL4k0KdQh2#?2N2naEN/Q.+iKfpnbf5+Ir/lB8)VgbFr^4pzEAwAvE-sgL9kN_8;7!WatAr%J!fB*m;BLM:+qQVeg*Z:F?!~g&ZKHuOV^6l*;3IakOz)(B=zyJUKzkC1z0YCr%7J(9Yo]#^p7/eF(iy#CD^MUEO03yr(04D$dV*&604iE4U06+o;1_?]rfd2mh5HbHB1ONaK0D*[B*gyyYzrX/M0RRTOe_Dq*NRR*T-6k1N^No*b00jR(],6i^oB%+,KklmlA@4^41ONbD@xK1g&.O(.cn^-o2KWdukM!*iKmdS&1?=rxd.p&l7]CZq^M&a?K*R(4=L#^n7?#2bfB*-xfRFwBIEV,rRp2aU00azQ]r?4&pa1][00az0^NcH[zyJUR^Ns7@K!J-kfRGx1zyJV.0D*_sK!?:100039=BkM0]Q(9p]+**f06=f:^Li8fA^L,:^Nrr7001Wgfde0S5OFdA^Nr#:5C6re005gI0t^cL073o!ARuA@AOqkafdK-$0Dw+UcmMza5C8wEKmcsyLI3~&z.:Y%01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P277

namespace DiskCovering.N24.Lower.B14.Leaf.P278
open Exact.Certificate.CompactStream
def code : Payload := ⟨317, "0RdA(3j@ka9vKl2R6[~r0]_uriREKfIpm#EJwOjKNRlR5N6^vWhy,B(L-#p4u]ap!7a$hg^3ewI2fylHfB$1,2l)USKmf2004zuY1AqnKAPLV%asbi4AT&TH2M[0@U:l#L*#^G].?TEM=BV,WCU,y@d-jPF;E$y@191T68UPD~hzsJ,1Dp8.?&XL/$P=;n1=,UiKm?-tU^tdo@)MFi=ADA.iGTnCk2k.UiubNjfoFgau=De3i3uYS7YKlX3[l@h0gM6!ApkxIz,~@f82A781Mmb0^ICPr05%W*3^,&gLHq&)AYwuUA:aTY0Rs]su_=Eu0TCsU5eX9T5Dq~BM&#fUCx8FIKgdKx#e@se0000VK=kv,0TB=Y9][X9F!:,K0[3qI0KWhLz&1VLThsR/F8~1%5fTrP0U,e66Az9)00!a?!~lE%0k]+d[S1VV5Ay*J051Um1I$170001p01L-!fCBmgNB[k_2pGTwGl@f*0001s1Pn/D06/U2000I806.581Q=[8ZiR#N03aj!0s#qrAjUXi/vZIi0tP;hB0:TJ01z.(2?9hO0000O00FoE1~3BvBw*bEB1@(x=+p7,BZwj)J?%tB1PpNgM1TMYARuBy@4)u1pa6(Z5D+nc2Lkv20Dysr^IkQ)][HWCB0;*GAMzvM03YTe=&I5WAOZ*.^A34DAHX2TAQQvj^Nj97G5-T+2mkm8L5~8:-6MMs7:57PEmD8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G26.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P278

namespace DiskCovering.N24.Lower.B14.Leaf.P279
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L[EVXasVYY5DiCW[+Q1x?-8%D]*3wP?8i=C16Tj@zCZ;[02,hIU?IXYz#xnPRQ,T90~?!-74HfEDHKQiu~ev2l)x6Epr[/T05UKJ$N[g-fI%Pv1XBQQ4KN!=G65ApAP[Cf05rfEZ]h&5CSt&l^H5wn?MC*VAOZv5]~!Vc0sue%U.3dF3qSw:002k+01p4[J?%nh5C8xC00008000+(1Ocl+03ZMV[~*Md00ck:fB*c*T0i~J[Gf(Z10VnY0zd!&rN96H^NIaP^Co:e01p5E[5?!RPA~ue^NDpr0K6an073u&TFpQ_^MCC?cmNvz-DA5/M0=_LNI*aUclZDd@y29a^2Eoo06)L~/0E=dmdF49^NdeI^Nry90005qfB*vU^LE6m06+j8kONu(egFUe0001-%m7yC062Gl^NcTC=,@dzJ7NF,cmKcwfB/Aq^Cj)X0]-L10]]R3Yrp?i,~TWG;*IAW^Ns9!00016JU];Ixno+%0sa5?=B#q.0002Ff95UT2mk~J^NcMx00alW3%G--?Z)@;?O-_.+T-8G2mk-8AOHWE=BE8w^MP%/^DA3703PrE[7i(guOR:b@xwlyfCvDH/YRN+L3jKA0RQ*?2mi0~4kO;5^Co;~3vd7b"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P279

namespace DiskCovering.N24.Lower.B14.Leaf.P280
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz8W$1^R74?kV*n#X=C[O*eZEQq.&.0i%!k29KnB.U1AKr302Lo#d87b!0zF?=[M3*hXaLy105-;RDU/0rJs/LC1o40@VOdd7Q+aV^Lrej%8-_980PV[4Hy]IL:-joUc1!]:tP3,M0BoQeqaYw@2;qRtjq-8x^DXLP0T2KVkpKYz5g,5mH~-@lNB]r-!~g%_^3Ch;;EnFt[j7wr0sa5~0uTTI.lq1R000m82:1N(fB/vH2;&4ucmMy$0RexA00-.)q#@?x^6&2T^Kvaa]X~2J0Pp^*DTn^7y#N3J1HbG42mllS^NqDU^N4lB00960^56bE^9Bt&L-OGoKfnG!^IjQ101yBF0uTTI[^kh%KjHvC]r~a+^NkHZ00Jfd0H9z106+i$&dJ0-gnR#Z0SN#A5C8wj^Nr_dAOHXz00064/l=0CKm.p:07QTQNB]ri^Ns3!^Nr[q0002r^NoK=fBNJP.NyQYCIA2Z^No~Chy42/fB..I2:?fm5QqQ:5dZps5dZ/3,~d7ZAa%RlhyVZX0q@6+AOHXX00QMN7ys9Q]lok~Ah7/bL-wtWf9J)3]XhT!@kf7?0e83m0nvZ_lK_t@=elz2V,NyN&wu~@zyW5OZXSy_ynny].e&fmZ~y!S2mjiB^9Fr.09$^m009613?MQl00062^NrOa002aL0YQC"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P280

namespace DiskCovering.N24.Lower.B14.Leaf.P281
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2S?L]ugsg8(u#Pz?^Dx5W4ZT_6NoxBtwFkN]&oFsXnkU-Nbo05bqmWWW?izvj3C1(*Vm0Hg=noC3$=6+f?B(g3vpYye+;eIEcu9-cb)Fa.DsGyuiVfHANPL(l.D0f:NU!+-u4paT]G1^:i/^DYo_=Gc1k]3dPk*C2oY[+zn7^Kb1t07v[()PMj0,H;a:A:Z,-AOIi&^MCC/],7WKGyA])z5oCO001BJ2zUPA^Nr35^NTIJ003^Q04RU_^Dpf=NJGElgg?j5000yK002-c40i$m000621ONZ:KmY(B^Nrs-001Nb017_L0gt/=AOHUV^NrU$00hW-]$d~h?q:Ug/pX.86TkoexBvhE]=;%rKl_f0ssI2B@SuMXhyVz%^NMXm00-nx](uOOAQKS(=&Et-5fA@m5dZlCA^lN(]NexrxBv$Chd/,Si2neP00AKu0zw=U]MI98]wU7:1V]h:M1TMQxBvhE004,vo&Pw10L1@S00bex2t_ekK1jp::x/*humMv4]U87T0RMmg-Q#-t8xQ~h00JV.01RLNBF4TBqCfxy@y7069],R200961^BwIz0RjL2;-rpGe_D&Wff.5r-1B/U3jlxuF8__l4_a2+AOIkU^NlV]^NjC%ggPVNv@pUd5Qqr~=BZ*901?M3Km~6A]y+c,)C7P,5AXMXkbnRH!vPQu0GYt"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P281

namespace DiskCovering.N24.Lower.B14.Leaf.P282
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9vT)8G(#pLV*oQmumwg;w~z(@(-=&5?k-xXFa.aNOaJIkKpKDyRG.SMiUNf^3@$dNmI9)HKnAD,6X*cO0I?gAA%FA,$PGXSI#2.RFi;OX1r#8:fCnrP14-lfGk?;KSQQZha/.EZ/m#7C0LMTa&[/F1MS&pSMAdR$001BW^Nry;2t%MBi$r@;kpKV;AOIlxfA]]bfPew7fB*maxBvhD00005[~Uz4^I7d!00fA4000LOL-!$55G#Q?@y6![5C8xd^Nr[c002;]crHKy^F3[l[2YYB^MCIf;*E(n^Nr-z000wv5Bi7z^4-M*UH^^ALErx~NJIb%0l)x2WS?d3^M($b^Nqbb013x$iwl4NhyVbH0BPU,^N9xxggQI@v@pUdkN?n;5E2il]]QOZ3xEIr:Hq*BL.9goe_DJ~000(%038wlS@5PLKmY(lK#zaqA-BO3qyj/D0E9;I01$?rAr?=E?%4L8TtXs22mjao5CVt*obdnwUjYC41OOrc0000k,~a$P00IBiyZ&(hc3cEMyZ]4+h:JXW[iKC4Py!L_075@j002o^03-#MNJXST1-~Iv@3r/QAOHd%0YpFlr~ruw0U!@m=BiM9002$=^LPzB[oGLW5g,4r^KRTc^Nl4t^NrgZ0GD=v)BwN$fB*o0[4Rv8014aQ06+)-AV2_Y1l8m~BJL3o5a=?i(I5d5KmsHp1WZ1n4gafz00W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P282

namespace DiskCovering.N24.Lower.B14.Leaf.P283
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L@-PbasV;#5Diygi9!Hqg8(0I6X?[R0K)(JfAmMh0iXi[fG7v)1uy?UH9#0J7y?.20dT,31vvm_BLGY/e1O#iG/5+T7yU@qkY)g&U.v]~Rw)4pBGF*30AWgH2m/UO0APR$0_28]F./,@0Ga)ODPRmF14AkRe-=[37Zrqq]eu$N]@g+(1GoSG7XSbN%]Tx605FID^Ng/t^NnRY1~c9N^L;p2.@H5o0AK(A^L!0FMtlGNKX!-h^Cob8Kma%Y2!H-.LLdOKA^=Zm]Rl-*#e9H6xd-FL,M#.+ZvX%PAOHXWVj=BO8i)T_0RQAbzwZGc05^vl36OvQ5yJr;^NbH)48#Th^L_kW4_b?.fB?@h5)l_WAJQNY[NSY5KmZ5,00964^Ns9e16/qIxPSlvW8eS)1(=&v2~Yq40s8.E^Nev]kN[Fx^NDRzcpv_&z5n~*004vk01$vQ0T2Fw[~PqP2mm*~@K$f8f0zh/4g:%5^2Pl-007@r1ObwOfAj#n?MD8tKpFf0DL=DSKptcv00cy20ii$u^Nj7x]sJ%[0iZwslzadHBme*W^Ns8r0:BG~^K=-z4FCZjU-rclM1(*72!I0!^NnS@7Bk)d[HTDj00$8NKmvqB2#?2rfCS/zu!8@G5S;)oF%SR_AN_Ma2:=gw5gz~%LLwp~cmN(E0sroIzxx0H07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P283

namespace DiskCovering.N24.Lower.B14.Leaf.P284
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L[5bda]xj$5Dhn0i9&#Afq)OU6V8iO0qFo5^MW+QUqA,e+#~1#(f~C8:i[$Pz*_e$2F3sNw-&Bbpev98fHeV3fDM53s$B#eMWVr2RVoz9pbea;17!g0nLsxn1ZV65X8[P&KsQ(xC,;x@2L6Z$?2ja-^NJKJA,Dkl-6K0u000Pz^Nr[l1jIM7fCPX96~F)d5CH,a+yDRP5&![ZKm.i]002lxf8e*k]/fhP1RwzK^KZ:O4a9%]5%2&JKmbHn000z:35U*rz5Rdy^Np@s^N4Lj00I90^55+^oOU1oyZ]YU:Hq)#2fzRS2mk-8=Bjb,005AD^M:@A^L!q/^N8&[00iIv00IC2npR2z007@q]~!Pa0sufC,~.8yzyJUN=IX=wAS40*]y+c#fBXOG=Bk%G0soxu0OJ4vAOHdY0zd!%@y7OuKmY&,^Ns3+f95gZ2mk~J0I0wO$N+!.kN?Mw^Nr;_2mh[hb&J3K009DAVSxAm9sl#AAOIjD00ICa(cmBe*VuRe=BJhH^MP$V1ON-B^Nqno08$@Sj9vf$[~UNF=BjbZLIMB.]s0S]AS53d00M:p3%~pbIm7;_etC!d004i/0pIh00s-U6004&I0xO6C0srCvAR+(&UElx!^A2q/0RaFGFc1L%fB*iu1.^O,?Pm6#,~a$Y5dhx(0T2)X6951Cpa1@*0bs"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P284

namespace DiskCovering.N24.Lower.B14.Leaf.P285
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,/L@-Pba]y99kPSy*Z-5aQnT7x#?C^R+)B(,?0AgSK81eu#Tmr/a02tr:20tJT3V[WApf*$o#1GO8U?yrN02+Wfa)1nEOr&21%EeNl1DY%q/Ri2nKn6MhG5UaMfT*Sb4k[e^%K)iRKn!pJEC~kw291*P;^(o25&#AW5)l9RArJr%^Nr:@0005+001BW4_sqA0RR93Z~y,x^NcM#^Nr:?000mk008m-0bu^D1G~Tg0T1#JL-L?t^NsB,fB+f6^JMr$Xa^4s^IiQs00RI2^Np=N0cQ]YL*4)YJKxZM#DD:!^Nr(o^Ns7X0cW?3gX2H^[M:_~1ONcuAO9c#00II)1fV1$fER!O^LdLS0017_J^zGk.bV7;Km.sC06.7UXLtYf^BwIx0U!VW5&!=I9]:OV0TLki5h4%_!U4kof0&2/Z+_7k5da2/005D$Kd/J-42&Sy%tG]l]:4AG1be=b[w0L80:mNz03ir~.h%d;zyJV45fShG0TCb&6A/IT,~a!R0DF%S#6lt.&hQWu0U!ARJN^G0009U9kN?M3^Ns1e0002~KrfJhJVy)!fP4OYr~m-7kN?Mu9]:OU00Mqb^6n[,00EBY^NsAL0:BK.1D_8Z02XtIAOS!C2~Se"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P285

namespace DiskCovering.N24.Lower.B14.Leaf.P286
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2S@MMNedV*oNkAP+_yel6e+G!Ov$$bO@t0Aqjr$$#=yZ~N2%kOqJZkDvn^[@*6v27nAppaUP^1cgA95l^y4KhhF[2[~j9&-g2p07D/Et5K%XHX7^@06Fq)Pz8?m208%c[haObU^9ed6aZ3SKuDkl91-!v$-c(.^NJ5;P/F2p0YD,DARPdRS^k7fNB]spzyJUQ00-g=9],#G002S&1ONZ:^Ns8r^Nr^A0005MA?#!(^GoZT0t4UhAV2?h^NrU$PyhfUULpV$0zdKqcl@W01O5N:zz76DdJu-y0cVi@U-qF:000G=^NMXu00]s87LWh]5%2*K009sA00-r@[2YYAa1sFjgMa[3,~Rvo^NrC8ANRk=00e*j07yUtgg?d3L-wT;^NX!S02c5600aO4]y,1@)Br$300=Ww?#CCu02BZJ^BA2x[2Zm:5C8xV000310RR8@5C8xW^Nr:@hb,]@fd2K60D%AeKuUCY-37gSBp:o4]Bhs@xB&/.1K.7s.RTydh/0c&^N4KJ2mlEI01zP*oB+T;2ms*!0s#-C]18Gg/m3HT5C8!X00JV:1Vf=Ai$p+xh/BkI:(LHXz4Y^]kbtlu0O)[K(EuS4074/H1jIRFh@p07D1ZNX[N1Fn[3Qgj^NsBD0000xB0/y#Z+zTh0TKWJF%SQc5dZ,JK2Glw)NsT^00.9v!vGK/003"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P286

namespace DiskCovering.N24.Lower.B14.Leaf.P287
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT,9GeagKQvgFm2n0r8-!yw)aDWHf^KK8J^H2-?2w)0JOaV@I^G^JJ2w)0A%mGix-7kFdFa-oA0H?r[Gyw@b0+0*v1b)dF6O#Z?%SD2itW@!$QeX?Rs0I[O6F$Hg*aH,RV#otWpaPo!Nq_i0kZ-TZ[zs:g003ZaLH!?AzZ?mUq7Vdopa1]/ZU6uOzyJUMp8n4U2m:46^L6b#4FLcDARqt$:-Qx2fB.5=^M^cG00#m9^C^T_0N;,r3@t(;cYpTy[hWoj^Mmd;01a:Vd:SAC@kT0]0B8V!?#Bkd01?NH01yZO8~:Mo1pj~i[~(63qyOk(0zfyu^LFk$001Zd004&I0xN+44g:%Ie^P=)XFvfO=Bjbw2k,%L[hS/K02mS8^3CmpXbA]?0U-0o^L/hT2mmsV^Nejo0MG&d0sue&1O!3*z/Rk-fBirMu:x]-Ki!BS@XrB$00MviL-vU!-Sc~Q00006001kAfDR,8^F3[l01QDM@xu0),^zqV5)j,jMR5,;KtI2T0D%Al0T3P,,_!)e01yB(0RR4gAOO$-8v+18Vgd+a00D=u2p*XT01QK500Kln-Nk#N@),4ZkALzX00w]v^Ih&w@5xxb25.lWlJEck@x_O?ns=*J1b@ek04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P287

namespace DiskCovering.N24.Lower.B14.Leaf.P288
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!8W$1^WJDq#V*n#W&.!@seo7.&RagM~AOOg.]KkF=?8j6c0eyfGG/L9~J)]6%HUT^gz!w+)1:ArPasZYvNCVIWUSJE45ZAysmKBv00K1nKE.g-(kOJ^59$ug$Fa~4*0eV22FQ5g-8~i]V$]-8t000ZO]~(+I&Hx_GAOHt]^Mvh8^Nq1P004-pf60IVDS!Y700IC2^Nnrn^Mda;00ZCu8&7_$0srtozy6:i0]/U^0B]6;07OC&PVSrl06-.t03yr-^1JOk0ssI3,~av~/=Nhd1AqVj/@m*QJ?vs5-bs5-KnMT,0Du4hfB*m#]164#c!:Z11K.Du9zp-BrXT-?,_8udhTst!]nY:fOiBCyfCvbPumc;NLLdMD6o3E#cK84Q2U$b=^8Q6Uln4L+X!rmK;lD9]6~sIL038tl004jhA/iR.^8I9r01JPA00:k703uKTkq+Jf01zJT]]jF3005-g00#&@06&=lbNm1H0pH*MAR+(&f4*WN00qy+]D1%mr~rTe5byv0fB*sjAOJt^L-wn6KjcIJ[=~29^6Tw80XzTyv*&-S00V$Fpa1]bKY#!JP5/M[f6ssPkN?*l.RSm_?$36h6W]--w)c1d.[m2Syg&c[g75$TJOBU,fF1wT^M!RZ]()ir6+i#"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P288

namespace DiskCovering.N24.Lower.B14.Leaf.P289
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Ws,-HB__ea]w^!pbtl2zE:0grC0!cq8~aXfDLc^0jYoVEermTzaSBS0L;H3FHi.557G:PF]S]t5&$(&Fa=#zfEEHRKQINn4OT!^F4s$#]d~P%d-zFI0J:lcKmb$p0cimxDu5YK&-wNg0M=[Vf4~#Ad4~jpLJ~%a?Z).?h/:RO](uMw00-m71VRV?00e+Q@lv*)5gz_a5&![K^NoE;0099X^Bvzj@znO6;(,1-M_OD,^M]Q*]u?/sh&%uP2p9-6fB%%R@V-%L0RR91=ev4kApem65CH%Y^Ih&e00Euf^Ns6#^BTpw0Ra&pa1jy?^Nr?15C8xk,~o#B0MQQr^NO!r^NqDT000Mff5;FV0Du4p$N&I]fCvZw0Dyo1^NsBU+Yt$epd#_9CEx$u1ONko07yUtghT#BL@h:UBE7?2,QC=w^NdeDyMRJpfQY_l0C#qGm+/6A9q$1U,QXlKfB=oo5C6yj004l1^Hudd0DzDOM_Yu.eV7OcJLn(!01yBN^Nn/8A[._rh6CULOMn0b0RQ^v00US62mk-6fB*ml0005N%Mb:;fB*mv[u@1500JWbk!~OW^Nr0+[v6(5zyHLC^N1,&^2O~%^I9!i008gz05A]$02zPa5C8N4&:#S44&VR(-s5]_05xC,1O5N_,~.97F%X~o^H2Rd1^T3I02%,Q1OMa%Kmb4th)e*07;1!6F8__%]U88Q01@B"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P289

namespace DiskCovering.N24.Lower.B14.Leaf.P290
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT,9GgKxbasV;[2m(i7#BpE.D*z9,?kzdX(GQt@AOit?fG7q10,wkcDS!PK2m^4OfI1)#pbzwnAP$BAfCQin35Ecq1b_2Ph5)A?ppIY(0H;;V!,x$AknlT:3OWvBU.yzJDf$3dU]ovs0!0D17*GQWg=7;&kZ.$:dm!Mj^Nn4C2mlLz02hG(^H,rf0e_FHFaQz&0zx1E7(=UX0RR91AOHX@p&$R@])B)502/[R^M=%w#&7_:10VnY,X;$m./]e@zyJgP004jhAOHWD00093^NdYEfQ*0t[j:zINB^hl-Sc_d]qFz$5C8xH?b#/n0Gr/WNC1Hd?TC7!00g@g]J-PR7y$r(03Z+mAch~O2tY&tE*t-/SR.wY],A%^5a0esaj*e?yZ[[20FZ]nAr*)Kw,5jCkca/syZ[ry004%!0TqDw8w1YoA?,qF5m&$Ju=C;uAV2?ifB-2e006[Q5ZEUGQUDMV2#THm[H%pCFaZDm03ZMW000Cw004YQNB(/=BU_Ig002S&^Ns6=000aJ0TqD&8v!2xA?,wH]nN3o]qO((1$Y1dAO!&s00Lqf]Df9OCR])N06,!C2n0X^0EmXb0(+4F^Nr3v^Ns5p^Ns5]000kf2;%U7Q=IETKtO~/,T-nB@y7O=K)e6^A_RnH8X?1yMYsR_^NO*5]0IF*05SpJHK%9=0ssH.0001F0DsJU4jh"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P290

namespace DiskCovering.N24.Lower.B14.Leaf.P291
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c0L@]VcQvfnV5CunP-*$Ur$iN5NBjQ6W0W$yUf7B.)[k([0(*Rrx0Jwi33-+5iAw2*a1=#nwk)]B+i~(=_0&IX!lOPi0XasoxE)qYSPzdpW3,KTW5-Kf^E^yBAHZ+o9049C@Bmgn#0eHX]H~/Z/0J#9e#,IzvARG9AtINZv0ssSn^NkHW^Ly[m003^Q]DA,fSNVVc@y0lv=.0ICAS5CG074)DfB*n4AOHXW03Y*!1V@K(gn$4*^Noo,0002rARqsO#6SB0]&5fn00TrnJOBzJ0F(fQcmMzY[+NeE^M^cFfB+5-^NsAR000I5^G*]ip[HQ%5B_c(^NV?c02UqZfRKOy$OvC^fB*phAOqj?=L&K0-2-10cmMzX[~L6:LpiSRAOF4qBp?ee0sr~H0s.fM00-qK$N+$VfEWk/0f2x2^NsBU]t*g;0wn+c79s!sfCgv)^NsB_^J^SzynspneY[*a1B5?R08_CX$PfSkaDWK?^L,6YumD]U!=b_CZ~y/P?b#NnlfUa92nY~:pa1@kT:t.9&-kIY.N]Ft03sj%=&EupAOr#b06,uBLI9?-]&4?R00TffL.+J3^Ji4QkbpKne~19;04ESZBmWtSKmq?&J)i&H^Nr-?000plANel-]-&W506+jY^NrCw^NX!R00I5~ittVV0Ri9n,~t2y^Nr_u0000T?%ce5]23p/xDWsTJOBUxdH;@b02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P291

namespace DiskCovering.N24.Lower.B14.Leaf.P292
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Ws,-MMWYXV*n#WU:7!KzDhI$stf:qqCR#!049(Db?rZ2NC3.M.N$923HkvG^LTCA8ej]H7y^A.0yzLn0qFo_a6G?la1+vi#ifO13z0$:0A0!-0[6Q]SpYL2pa#kU0[Y(=A3zI[3F$yMp&-MT,Eu@*0DJ$W$N&KdfCvBo]]R2@o&W#/03,h(]y+i%00UqDKmY&t@y7O:zyJUQ]/=,y^F8f501f~D,GrbZ0Qda/5C8_OfBb*^00-p90)P+*,tYhb;6SH4[w$2J]/5JG0(bwv?UnVOU-qF/003^Q^BwIy?#LFM1N-B~#W(,_0pI!*1ONd6^NP.t^Nr[b^Nrp*005)?KmGT:rd^K&000nUj7Pu#=BfLJ0099I01yEY?#K3;:GmD_[HE5h02luM^NRIA01*HG%QEl)?MLRK^Lyz#fC%?h07wvk]C_7Tm-iu_=E[yM000*Mn192F2mGh!^2O~uAOIj8^MCDJ]=;=u00)2n@m_@x8h8JH^9F%D^I:f_01tov!#)52hzEb]2!Mb9m-e9B^Nr[c000U6&-M~W05Fe#AO8YC00II+7+;e.;]^O!pOFDQ0q@6+AOHXX,~a$m0e_0U^J*-s]*Mpue;R~Kuz,O9]bWE80DypZkpTh@5Fil$02e0H]]MIYaUTDl[NV(#^M&m=^NVFW00eLU0J5S"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P292

namespace DiskCovering.N24.Lower.B14.Leaf.P293
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vT)8G(#pLV*pY@Pz6VDza%&Vr5FHxjQkT80HiPeDft1WZ~y6l^N3AGT$loqAEX%oE/&PP)c^6Ez!b--EGz.KPaq9IfF;[.(fb9HP;-nE1Q(Vn1u&T+[T$ulNKgP26aZ2]KuDkl3?V_6]eUsB3]n702;qY)YmhQ60pI-5KmZ5-1b]#ONJIbx0003%AMyZR^DXT:^NjJg0002;^KKPA[p5snf*t;Q13SO_^NMXe00]s8?[C$M^L6f.^Nejf^Nq~A5C4t,KkDx:28eh65pEFx1?=s61^Sw,!3Y2V]=XDN^NaFOBmfK%5QqQF1R;+fUH^^9009v[E5[5u$Upz)ZSVj2cmMzY?Sk=N00e*F5CMz8^BwIz@W:XOfA^0Y@Fy6b0TC15=A(h[01yEI]QwXk^MCC,3*aCD5%2&Z0001/@5WC(fB~.6^Nr=d00r3p0An8j^Ns9nfB*mu0)U7B0bC$gfB+Bx0RR8^5C8xO,UIi5^0m!7o&W#;0U6+N;*Lc/Oa8FW0D;pa0[VaL022;8^MkxR2;!7O7lMEgL-:hR4*%.(U;2d]^Mmcod.Xyk]tvtVEC2vQ0RRC25C4z/^K^Z9^NXcB02bf/^Ex3s01?NA0U,bo5dZlA5C9Mo^MvhP00Y1O]zMP_?Z,CZfCz]GM_QEJ01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P293

namespace DiskCovering.N24.Lower.B14.Leaf.P294
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9v2S@L@]VcV*p^?kOM^we6)B4QV-.9FXpBz=(UUD]:%YSvj9@nz!aDN08=X/As[Nu08#@_7=!W5G5];/0GTia0;,VLlK=l5K?)),1wSAy01YoNGzcGRr#7].Rq:(#F:P!BPytB*0V04HFwg=P@5jAfF,QS55)Jx*4kTt;F#n1T5BUHg01yBG[2YX[5CH%G01yBG^NsB@:mdp7As+Dk5dZ)55CI;n0uTTBApigo^Nr;A]qPe15BNU+01yBY[2YbS&-k(-1K.7s.RTyd.]_?QK!5(7/:h,(03,kZAOTPS]=;_z$UqkdfDj0O0RV?qf(QIq^D]*_005u/s^W:vAM=A.00evf07w7;gg?d3L-wT-002M-f8e^T06+i)6aV^j^A3GH0RbTo&+,ufJOBUxdEMXu002Mm0B[/@kN?Py0U!VW6A/IbVjus],_)8U1ONd60B&Fc^NsB?=Bjc2[+w#/U-tacfB*ma^NsB+@y7O~0FZo$8]fD9004jhKmY&a0000$@y6.+BmcM8fB.j*00IC81Ofm32m_Bc^NsB/2N~yo5C5dzfB*lW0DuDr]]RLM]D0-QcmRO!1R#!K15M%pf4_~K76AYPKmLLL,_HaZ2mlfRrvOMO,T(jr&hUK4ah(7K00z0*Ao&dd,%tPmfB*tJ^KtD!06.7XEChr/0RR918]b1b0W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P294

namespace DiskCovering.N24.Lower.B14.Leaf.P295
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw8W$1^LqsMbV*o,?1#(tU-;e*JFu($)g1VTkfEfb*]y:7b]V9McqyS=ofDB9j0f/ApN[OL8z!ZRA0,yN?#Q:a[KqV*y2+9E/;PjY[lW8?=A4Z=80ZZTmK7bZX8_^SONX*0_^L~eL03ZYZ763p103aX#0s/wu9t0pDyZ[zCPyhg9]n$bA01$=5A_fFZ4gde#5B[vVL@iu500IHH2nymr]E@$oH~-@,AOb!A]~!P)o&Z7r[QHEk0N;,r5YGSrzv4gi06+u:?Z,D@0LTb[00N*Q*T4(@fCs.m](t_w02%,Phx_Lof5,p.0DuSxXaE2R3]VgN%fJR8h4K&i0SJfu5Qu-X33vs7z4Leg/:P!Z0ih57^NMkN00960?A~?r019KjZ+HLBzyJUT8Qs1E03bcz0t6reKmY%r05Ad38~.1T^NQ?~2mmwz1Tgrp8]g0XKtKQ:1QQGZ^NW:RAOIgd^M:s[01yHY3jiSy"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G27.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P295

namespace DiskCovering.N24.Lower.B14.Leaf.P296
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#As!hKL_Vi(0^0Y0Kp#R?3Q9=_ln6eHClr*GMKR(4[zU_J0z?Pp5DP4#cz]vG]$N5_0vXT+QFsgr0iysOl=Y,57yr.Y155w.U-pU]^E_l@fbkq(^3CqMhCpa]k?nR(07L*B,J_7atAGKM$Tt7JG]8u_KrFo/Dqe9M0BSBkXn:(P0SS$ea274S11HE0Gt4az0f9h6fDa)*&:Mf:8XyKvU_#?Yu(ZFw57&anSQZQbo#Q0T$Jhuk7w[D_7JvW%Q~m,BG5!Dl]7;7=Ajj^juqWSOfP)];]/nLP000Sp003EVfP)PHZ*KGc[T[69^NsBPyTAYkLU-fIJOBU*2!H-^000u%^No,!00Q(60KZTG1];qYe_w%35ElO30~4.RpNjwifBk:&03VQu00!UyAy5+lFn_9o0?k4-K);V1^NNjJfde1?004CW0rXRV10Uo.PCkGE0t?6/!Mf_G=CYyk^M:XF0001AAOHZ*2mm;+1Po8[0l-.u@y]ln=BjWEAMgL)00D~Zz(J1yFc)^~]Q(95^G(Yg?br60KmY)5lpqxV0D_rW0B^h,00ayG]yv0kz5oC%^Ns7@000Zi7%lxgf(!fvKdbnD0I:uF:(77$JcIy0]QUt282^krcmMzhAYcFhDd+GY001Bs04py50BxWE0/5@U]N4Zn0NDtC0;w_h:K*@9zsx[X0KfnN01yCl001k906X2=2rxb1VL7Mxpdi4&qwrdv0t]gL[~Qpn2oN#*@y7M$0004BBp;4y5D+o[8YSfDzrY~D09+fgoPPj/]eS.Dw+Mg#fQSHy:hKW;0001F07O;Wh/@MU5f+9RVDRt&f%*ar7rnaw$GiXlKi_XW0DHge5MaOnlw-5EK!J.P$KbaB000HQ^Nq=A00C.c2!l8P3,_NKB:V#rTL1zE7y$nNe-fP+01Nl=20b@g,5dS?1Q[CkbbtH&000~J2nRq&0cie#2OjVN0Qdv^2/Mm!7N@pfa@^5EbHD?e-Q$DS=BtBM5Zg~4BHyq9:OKG=zsv+b0K7y2dJu*D0wU1:01iF;00HO,AOGV2pQQj129Pc"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P296

namespace DiskCovering.N24.Lower.B14.Leaf.P297
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#AsrbILu4Z&g8+0iKp#R@Je1i!5CbTrKn4G0[YbNbTvAX:=^YGFl=!1rJwWIE5E;kEQKdy;ObUqr5]uwOYNpr$q.]nwL.g@[(f~jJ0L_mUzAyfOK9CCk2xlM)5D6^o0L$b8)A~S!Mg98#03m,M0EeP!/nx8b2zUJqFf2XL0t@hvzVH5w;$8SVNdO9u5E;PqfIvNmi2%WHKtxOmp(F$H,2kBfg1[ut3-++-.&ans^NIHtg9Bs#=16eu0t]^$yZ;*&000fQ^Nq]eKo]fx3~,bLzU%k[^Lg(1]ob4ZG2^cr^L6D!K*#@1L&N_p0Rsd-u^H3O000$]^NqkO^L5iZ^N9I71AK%,0AGLrG4Wv#0PpY!Aiw^z:-K:20RtcZ051:%2m_lfLWDek!~]SF/Xd_&-]X5#Kkc&+=Bjb;5fA@3^Nry!000MN00?&u0uzAv5Ha/s008g+-2?*N.M1Ef0RaOa01!X[KnMg32mb-.H?2Y=73c?6a0CDl0EEN;5T_4N^NJBP0e^QJ+yMXp01z+#@$UxDz+@^u=ju[ogCD/Y;(@YC00I9!06*?lVgex%2k,zO0B[a37(4I)cc1hG^M&xX20VlR^NH#[1Q[GSfP4e?-1FN~7D3Vv001H~fdK-?=PGe+-28kl03a.VAOOi-5Hab%[WFxg06=p+,]-?!fB?#?^Dezh1VCDY@V=dE;$HQv1OyBxL-wW*FbEJZpa1C(d:]Y+e_Dr.03ble,~,eg0t5?~^N6iD01yx]zz6d91OPxlhX3p2,T(jw[al2x?1w&[e^[%$00IUY,v9pr@2wWO1ONZ2=DO7[(ex_Y!T.oj^Nr~q0ET/+2j~beUgWtWOYi]!3[9To0009/pdi5TzoY,3e*l9UZ+;$_egFgvG5)@m0q@72Aiw^s:-K:20RtcVa4&!W00ayG](b_i]nkJI0002P000@3^NS_itQ?7x!7pGUSim4a]=.hI,RHmmenJ2L2fzRT,~j:#OaA^#Bl,XUKLi2:BLiZfkKO.vKmY()2tW4#F&V%JAS3.jz#HHIhywGw[_hHXAOQpq"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P297

namespace DiskCovering.N24.Lower.B14.Leaf.P298
open Exact.Certificate.CompactStream
def code : Payload := ⟨261, "0RdA(1Oftu7Z3]vMnxhW0]_Ebh%Hi9(P3Jq7Zy5aP@G:p]w#i0fI+1s.?iTSjwygAd1+V#kgi_JjH^#6Xk-q8^N0Ui]*WLQA:Z[B2uJro[Vr]:3jgT800/Oo!T_fkAVL7-5rAp?AO:Bab[mf8]+I,e7w[MuAYaH3pY$X?z&yYW]lnjU2;hWI!V(iL3.wyau(?VKpYRZ3zu*7(b?u=hJOBUz0RRF94glW$1N!g)#D9Q-41WHPJJ0$802Tqg5Mz7*^Np/6002M#]sIgjyz^AsfB*m&fB*m+2m_m3KEy,:C;FyXfB*%ah/@DN2pIpM0Q3L/+rQWY01Ge,^FPeI0eE5[20Oq2AO8OV2pIqW0RR99Kp.cM7Ayhq0004C1OOKg@y7zv0zd!PFd$+8tmrN90008B0004e1Of&K^A8U[77zdi^Nb%m0_t~MuYdpn7:93eL4tp6XqZ31gg:[O02_^n%tNlw2(W*-3y*+@1]vM_^Lg.+%:WQUHUcWYb?HMa@5j_B&rR;D.RAb2&+rgokN=%i2mt@r1@*$Vpg#fv2pAz?00;*h5FlUx^M(x?0RVxI2!J36AOr#i8zCSdG5y$L0Pp_1Aiw^s:^fvD0RtPO53m3M1OyCk[n~[F0Y0_"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G28.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P298

namespace DiskCovering.N24.Lower.B14.Leaf.P299
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,.L@]JVa]wbmPz6R-0Q,2PDD@bo7yr;o^3ttS)BtUN0Kdop27nEy0dN]X,GD)i0aNw:@!$3C-II5AO(KyWlF3w_ohAUf+7f?bKn%tJ.N(a+0D~X[BFq81vjMhHfJLYQ5M/=!*;//35CzBpOaeil69h$K03sv(00#f^[2Z0h5EBsp0WlB&(,8m_KnON(fB%qy0RaF2KmY!4NB]r+ga7~pKmY.nLJsSU008fI2r&Qx6A%CZF#rGoVgLX&004ibA:aPM,~a:wxBvhKiU0rtTYvxm0I??D^LOoh^DeDB0G.E-41=pxXP?K8fB*mkfQ$eDu=nRUd-hQM03,k]]Xj;n5QhK%Q6K-SIsgCsfB$e190Pym^BxU6?#L#s1N-5^NJIbtu)shDK9Bya5D)*5^Nr*=06+jc@x_@G0sWVMAOQdX0k8l6^MOQs],9s~0C&It$p[:^dI$&rcRByH0008S000UY]eM)!=Bi7~KmZpI^Ns3&000Dk^NjyIJNBo45a0im5C8!I002+%^A2%5:abJ8?LzWRAOZXTd_0CsKK/m)5d8fC$N&HMfB+AF=B9Dr0Pp^*ClCM#,~a#sU/Sc=P!J$44_Z/50sstn0R]p.ni?mt,~WIJ0096WAkYE-fcN^$]:*p)01tov!GQ.:fEWM(0058d^9JoiBme@]00)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P299

namespace DiskCovering.N24.Lower.B14.Leaf.P300
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u=AG(-mJa]yvA5CcbMzAXXpWJmygnGdQt02r@T8[1y[0aN.[]U8HS1ZKbn?KceApaT(q0gI3ULZB*8?nf)11j&FYjW&x/*K0Le4KM~Y29y9_fN?%H8c+d:@5nhmaZCa-Yzqs30AipTpr9Zd5)J%,UL@)21cP:!0N(k-L@[QcM8HG,,~a#IF#!+(,~ay608BbL2KUqih!B8;0Dt@50RZTUA@5/aATnYAI-DgH;^ncBi3k7)^NqDU^NDRk001BVAQA!~cG=BU@s9SckAMh]0Em!)^NsAs^Ns30000BO1O[YzgQL&=:A(a-^3?69005u/0D$tq5)OrkArS!)01y!W%K!l(AOHXVfB*mk5C9Mu$V3e9Km,6k]y-!T1PA~Bz.:Y%SNH((E/)Rq00/+?fB*hK000C4^FXac4wrxb)c?n!00IG:],6Q[^NZ~_^Nq^q7?^D#Z!rJ:0nSJ?KmZ5-0DwRK2m_BG1VCcI2s%Ru@f!A;?VN8cz$5_6OhiBjFaaTehj-&f009yX^AW3y0RbQX&+,rega7~lghU2.][m+1;Pq^8=rU:S2tR-?0F;Y#]saI30008t[v3_&/y(7B=BslJ^9^_&[G9_[0002DfFc7HB0-hK[x)Q:03,eXRsupI=5DfP5D5oQ=F4.#1:OJj^Ng)TB%9seAOYY)2H*Z7]@lVY1f~C"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P300

namespace DiskCovering.N24.Lower.B14.Leaf.P301
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:odN[b00?A~7Y@:sLn9&]KvFbC2WMt-B^rxti~xP!^D-mr290]ZMgXQj^55-9(*ROmz!dTT/U4(]8GtFj3P6pJ-1(WWRQ,T7NC4CT*Z[gbEfxTbu~eo_DS#/0Fwg=RHUP%J(uF@-paT&A1BU/KX+Q/nbPP&:2LC[t=(;iz2n.kh9XFT&Ohh0g^C^6o007@rh/9caOdEz60BDBy00RU,001HY00amC^1f^60k;nu0wNpT03rYa^Ns9W00065^IDCb4V)eSBq6/:LLdMj03J#LI5zwMfCfw/KmY&#fB*mk][myo;^gs%8TbGH9]:OTLI3~?K=kCngg@Sm[M;AK0BHaJ]u)F-kZ*4P2mgEKfDi_(*/8jY@rPwWSAYnPghWh0i3o=U@y7OML@k,7hzx^p2S*=;h/2eI2mk+&h/[bgiHL]%,~a#U5fK0%5fB+M5)PBYArSBY01y8E[2Y^hkO2Sx5daYYhzNkM0TCGpcoP00;~sUq0Ra#mkP!k90T2,XAOHXP0000H0T2N45de_A/r]BbLIMr%AQAuo0w4kc$?alD)*vDSY2Ez,1LBYX^NsAB;(TtZ00bZa^NsA:0009A06;M-x&=D]7/Q/6fBb*^9GC$B07M1/:Ki*m=Ymk&pacK?2Y:(n=Bjb*00000fB/9/cT5X-F#re-0OJ4.7zlvD00Yy"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P301

namespace DiskCovering.N24.Lower.B14.Leaf.P302
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,.L@-GYa]yvPPz??/;c!VmG]V3G^1qACJirv+F)#jMc:o#!0aAbr11Jg/05Jp74p.6[82^:LAfKQExCM%!0_#LF$K(N?5FIE0D,_wGiD.A@i~u.=pc+sC5u5-G7Qm:84p-;CodDy202t?4)T#lcMd2Xd1/Th_001EX8UO$N^KtDw00aO3z(4:1gTMd3,O&)~03ZSZ,T)v%^NsB7LI3~*0T38~L@4qYKmYth1Vg^AL@^PD^NaR-An5Q-zHk5l]qO#J0ssI3@y83!aCiUz0QYppZ~g)hTYvxm#Q*:Rf0zh:JG,IXe_D%,0RV?yWG8(nz/ofm27~+i5D)+m^Nr:@^NoEy000p00Fe-=AmI/Yu:b$;5da(k06,!C!~!4!00IFY03aef0s^xfe$D0p00969L@^jbfRF$H2:.]HzywMt^G.PWd-UNFKm,5-]y+do1O$XbKuAPDfB*yn0Re^R-O@ANKtxBs1Vn?DNJK-A^Ns5K5fKm[h/^1l,=SkkxPOQOCLiDb5B:rhKYH.DfQa_1$N,55fDix&0RRAiMgSogGsHjy2#5cH27mYY^NQ]~^Nrm*000Yj5fLb&]yhKmL-ys4Km.rc7Jvwc)ujLt[=]h5JO7]^@jh*$0f2x2VkLbj]p/th^NrNX002M,03,l@1V]h;WPktwyhH#15daU~096H"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P302

namespace DiskCovering.N24.Lower.B14.Leaf.P303
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TyT0L@-GYasYBf5Diywi9!HqRscTVpOP7P2N(a)^3rQu8UQpGfGmEH1+V^.H9#6L7y]A&0d&A81,SrfD*#R~e1O#iG[;U97yT)Kgk_J+#sIQC.zkQ!Q7sk.pazttuz)m$AO/VP05qT@16Bc*Knbtd0=eW1fHpFqH_U]zfq[g9^G05I00Hm+VSxaMzsNuUf9wz5KmcfmPyhg2y_$gjAOH]E]~!V+0sufCU.3jH@Sk@!+u%nh$Uq1GE)W0x@%MI~F;av_fQ~[?03ffB[,FT12-T1haR2_SdHw(V3qXJO^KbDy06.Iw3.SVH7+=j-2oL]m01zPo?Z).%0006&0_Ob8@2M7[Apj5lai0JX.NyEvNI(DpH~-?RfB~aC0Ng@E0EgH32EYIK]r~X*,~b:401?N]0we$aGC%*^o*([I^Mw6E000~R3=]J:@xXST0Du4]^NrCw002M(mP[OZ[[f;&]]Q[,FaQ88d58=8bVRU#^Nr0t000O7^2TjE0S?EF-eY=Dzz6?T9smFP5C8xGzrY3.AN[yB01?NJArJqM5dZ,J0AVl?2tV[$8~?*j0HqKB5&#%T]:ZQZfeioudt$*L^GY:T4ey*k5E2jpArSwN^Nr:[AOrCphC*T=hmb=@!~g%p07;p"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P303

namespace DiskCovering.N24.Lower.B14.Leaf.P304
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,/L@]JVa]wbmkOf9pw~A-2RUv:64GH3l!~pbwYybKq0e@$a0Nf+!z^sIUBh~-v:wvb.fDMcP18zVXnLt+]/:Td1IRG00vQ-@/q*F.RSt?uC*+3gQKnBVI1u_qcFbL1sEY1PhvVd,^5Kr&]2;l),5f$q&h/:GA^Np27A@5/Z1%5&zBw^.u^M,wa4*$ph2!MbH^2P1F^Nh@q006gt^GUZn:,_4MLLwdi^L!6n2n2[!^EQ1v0v,SV5=H^%9)bV:000Ib^NKHCLkI(3AOHXVfB*miVgMpE^Nj7!0C&5mxBvkN5&!=HBj5l4KmY&&zyJTryW^~HGr#_[fB*mX5C8xHukjIr0Uzj2=(:UJx]m+.zyJVofB$!o^J(vs^I9/m,~em;[v3p=5gq?k-lKa=^Nrt-0zuHvZ+zeYfdBx22mi.bfB/9HBX=xS7+=kJ0zCg#2mk,TfB*o1002k-5a*BpULXJfd%kdWK!gB5O5;l$2tWV-fB*sv@71E3,v5tx0099ILNE~!A7SDn^Ns05]N3-CDz^;BC-$Kepa1];n9cxo^9]]A09$^m]bK+CgQGvc.G/s@1NXn;zz6?U-J~klsH~II8]Ieh^ND*L^Ng[QAON;2[=hN]:HS,~LI4i[^MDOpRpKTA=Bjb$A@4#bAOHa,sQ,25001^-^HuFV[hbuJ0PX(&A?,pY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P304

namespace DiskCovering.N24.Lower.B14.Leaf.P305
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2S@L@-GYg8*VPkPBFF,,z%9GE4wIxlhp(pbu~V15*F)*N@9C-1-L/0M[H7HTeMOR0nDR0lJ@$Kz=*A1Db#h1E:Smr~uYL#v^_&Y&9ATJ)ywdbOWsb0BfKRKd1)O6-!^m)j%4MU/?wX0j:Z&0ztpXqh!2[^Na6ABj55LLI5BDAMyYK03swJ.?Vz:1Hb;OhyVZpcmMbJce);j00aa;]y-/X1O$XXzsN)YcmM!^5C8!Y0ud1zh///d]D6n~*a&_rf4B%sf2YNSL@h!pJOBU4KmVWr0RHxX^NsBy000C:^Nn4?=-^qC00-*6[2Y^gFaiMo0pH*M0w4eYFc1,n5ijZg?AQjM00960[^tn)-1U4-CL#a@^J/zyd*9vN0sa5]KnMf;=(~-9BmE)(Vj.ul03ZS25&z-K,~Iq101*)D0TGe[AL#KA2CxAEfB*ad000ONL_Gye;f/X~L?r#i00=WxkN?N?=BZ#&:@u.(0iXZ:XA*z@;w]LeBj5aX07yUpghT#7L@h/p,]C+A@Ql[,0zLi5o(Tv85D0()=Bj&a000r+0Re&l-6n2ef8GE65g[x.5C8c9000mZ00QwbA~FB~1*3/_5D[E80092_^Ih&f^NbBU08B&w0FQV84441@7!ZH_=c-h-h/6.k59k1a^NjsXA@4:d7=$G^F!BKr,~avu0ucZ?5NEIe[u[Cb01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P305

namespace DiskCovering.N24.Lower.B14.Leaf.P306
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8Lqj7XV*pY@2nI)R-!xliCV&sOL,dJe0geCs$$$Ki3-&b:ATj@kA3z2@^B_EDG5^3GKn6d?2;~KJBA[Z8^3cLQ5;~5IAOjTw07D/HsZgd-77FEJ06Fn3Pz8?m208%c[haObU^9ed6aZ3SKuDklUJ;!c5y~VcKm*@W]/fhT00-m7^NaO700e*kH?/_0Kp+4hKmYs)ArJ$+nC_1p2H*exy+8l_4/=oC&i~/wfB*a)000O8BNBiJE+3),cmMx?z(OJqy(OLhAP+(!0.Z*H03ZMY=&F(pAOrvZ06+i$0000I0006e001&zcoN@u2mpWo0B8UJKp+1Q@y5iS0002*A~&cINI~WR:@7kj0ihoMKmG)O00abtX+TIszW=LS]]HYK^L+h0#DD::Z%6:xga_MTfPesy3@$:Bti*Oe&-NJ(02sgk^NsB&0000F^NrX]]vtu&2m=jNAOG@S@y7FFH,I6QLFOVtKfi/X1PDL[^Ns8LlmGx4]Qw~t2m:1MM)Co(2tYvyhyVbICkO*dK%d/uAOGG$00Ke)1R=]uLLvYl6A+33Ara94]O^woauEOd+k3zM]r~?_L@@]i;^.]m^Nr?kF%bX_5fAwB2t#iH,tMq~0ssL402wd/"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P306

namespace DiskCovering.N24.Lower.B14.Leaf.P307
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c1Q$!-oQvh,?2m)7N--]e,O=Ig6^Dz&h])l^.5r8c(Fa?AT]T/^FBLG;#U.,ag8ek1B09pn83xAL!KoG8AS?.3.KZtVxPfP)7T[m=2vejs@X=E6#pczmBO;v/pU/30Ls~[.8fD3E?rUA58gMTmu*-y9?0007ZKj44:]XB#KoB#y(5C8xCAOHXX,[oHu&o_-qfB*l-0000G^K9Ln8]JO;AN:dc2!J#K0000G^Nr:l+yE]A5S!iqkpKe[5Fil]JOBUlKmsBl0zwetJ?vx*00ICY^DXZ]00uw*z!/Q]j]mE@0Dr&#H~^0v?C1iK.RT#d02%+?^NrC!fB*rX000040001qfDinT0Z#XbwDF#RfCK/#^2Q,MAOIda5)l9SArJr%zzk-r2LJc_5D)+e^Nr:@5F4,o0Ra#Ej]*Q@Jv+buVhBiqd-WL#KmU@@5da2+^NsBy00007^M&/q$Ghiu^KtD~2uOGP5f/Y^5Rd/:]Qof$L@!1K?1uWL00IyI03sp+yc!=N9[CFJ002M$1Ofl=Kp+4h00I&K03sp)LjE8CC-&kSA@4&bAQAu^0w4wg5&&Q#A@4*+ARr.F9#enH00093^NsB.00005z)67w^M&:+N57^k00e]pNI(DN@y7FB^M&2Q^A7H@@xy+dfQSHy1b@&T2#JV*"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P307

namespace DiskCovering.N24.Lower.B14.Leaf.P308
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9v2V@L@]MZV*pY#Pz6P0]G/oURTu#KAOlFX^MYLgE;?6nfDPCI8^eUSSPy9c^Mh=R8ej]BFa?#)1abhDyV3(t1B2!ON.jsDa%y5)%zz8J7y]$~0yzLLKmp@G39^rZT!0s(0m1qJ0FY.I-Q;Bc&hGv$00I7l]vZ(mF#r$$^M:s@01yEH=c.AIg75$T000sGga?OpfCw0XA@4#NK);V1;^/XOn1Bcbe^7y.073u]0BA,6]-LE4p#W&N0000[^Ns9e[Va,)1RwwZpg-fsSSkVkJ?$bB^NqQeKmY(^pa4M6zu*7s00Q6o[2YYRPyzq]gTMd(@y7O;Z_1RjP!IqL4*&Q2002M$0005501SW,E4X2R^NrCyuFwEA=&W(=(-C1BKmr5bHNXT6J?%mofCK-t$OHgj/m3L15JWe:5Qu-P0AN7Rzk~Q32fyd~gaAMU02_^n^Nfu/^NMXd2k?hYe_Ddf^Ns32fB*mn1Pu5PK;DE=zyTZvfDi9~LInm(VbXt^A^L.)ZU6t~z#soP!T^sQMc=Db^ICl;AOHvk^M:tA^4-$^])6A&]CB@q*t5U;^MCD8$N*aZ04e^sAK1bH]%[-Q2mnNT]&)b1cm%]l1jIxD^NsA_5CH*;]y%ErJOo600wO]JLLvb;2:e@E=EC_Q0SJf[fCu)l]y-.gj08Ww00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P308

namespace DiskCovering.N24.Lower.B14.Leaf.P309
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9v2S?G*u%aa]y99kOMbhzE:0grC0!cL@TsQ02tr=0__t~QWyOoen2At0g@+_T%ZgTAEX%o#Fzq*NC3q?z!b--09Xj5]J.3QG+6--yIihd@44(2=CG1(0;B^W00B;X1tbK8iU46iKnzp@0~,Lt]]T$bCT0:1:DgQ)5C8!m^Nrs-03,k-06+);+yH.-Z~y/Q[~Uy@0N;%?0t5gdKp+1g0ssO400Q6QfD8zL]Wtl50wdq?073#F5dgjb0X@jB9sw~C0K7l/[2d4#^Nejf1OOTS=(;I?5)P36ArSx^^Ih&N0014[^KtFG?~3,F:F)pU5CH)X01p8G^Nrb-006LeA@D:d]:_bk0Eln/0Ehqx000JnzyJ6h2K_4:fB*hKD0FN9bpG2hKmYs*00]U0kO31A05K2$0_%iL5D=]8=BmWb00hWH5Qu,s,~t.f^NrbefB%mE59_6y^L6b!5d+X24PXHi0E9#U3[9g?=A^?S00bf+KmY%r009X7^NjyIAK5Pd^Ih#dfIuJ]!K;s4fdBvh5P$#xkO+v#],3jd0RVtEkN:Cu0y]tee[)prCr.#R06+i!1ONa8]mcHq5ZB,T5C8!P;=Isx0B[?QfPer1[G5e7K$D^aH~^TO*6-r2^Hk*wL-yd(uRH*N!~=jC1OOki02%,Q^NrC!fB*rX^NsB],T(jN2n1@I00aO46+u-"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P309

namespace DiskCovering.N24.Lower.B14.Leaf.P310
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9TpD;G*lxZf&gMfPz?^Meoqzvr5FJF^0.^u[62q3)BtEN698F%Fa?Jm09ya~9*@s)jR1B)0boDS8bBS4X#fR4U/xf1Km[EG6N~^F1wkIbi~(.upN^k4o/*ff0jhjGE,(eC04e.dykJ!.N&,~=U:Q&Y0hNF;-UM4i(Aq[;zyJSvAOHXZ001%q1N^T9^4sk?kN?OVfBb+500-;)wSbt2U^-^I1VBgn3--j~^Nn:p0096WzOVuS01+@(kO+TvfJguU2!Id:SOAEKe*PGg^M,arBme@]1R;+MLLdMjA^et1^NbNZ09alB,~a!y5fA@a5fK:z-Svw;^M:s?]%[-N00F/M]@YC?,Ln8M00-m9fIt2~1ONm8M*6=A*Z=HU0000a5F;,hfC](Z@x$m72;ziP00*c5q5uE?^Np/t@Yex,1b]$)L.8gizrH]S^JX,+@l?Jm,4/iUi0_OW0Eq~Q5Qu,s,T)hb5fK?t]]j%h=A(h?01yBHEdT%?^Nr0tyNieaKzsgw2t,5x@A^f)EPwz1SqK0CaNqy#h.pBESO5VC*Z2uV^8NkG4gZ*b002NB^G)t]c#r=8k$3.9.RTINKn4H*^Nh2!00oDCh:Q:b]nz.[^G)t^*MJBAq2MDIFaX*A06*XV)&M]v^L8(j^KKI#^BwLx#2Y97^Nr/D4I5O"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P310

namespace DiskCovering.N24.Lower.B14.Leaf.P311
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c1Q$!-oQvgy!2m(iE-;aNzS%3%I5%nRK0EEB#U,T2;]*VEP5r8QIFa.xz3~&FXKoFjQQUQG[f8iql0&,vql%Nw7C.KK7],![9CIF-JKmtG[Yajytnyp5SqS$M,pMVTa40/EbFa-;93VHxpKrk).0;B^W]va=DFfR!P0LX0e$N+%^fDj0O9smFHA@5/)U;Kq?0DrmuG.W[V^A:$P0Rb=&uoDpg0]]Q-00I7x]~!SXApj5m0k-4Ezz76D00/,LfJgd3fdDiB9pC=Q0Du4h*kW6(]0Kw-^2#kcBmyEm^NkHW00IC(0U!h*5.ma^93TJ!AOHR&kN?R$0Be8%,]c;w2mk-8%tS.Y005AK5C_+sh/@m)^L6dLKmm]s03$U(@:kYA=A[lL0RQN1fCK=cK;p~6[~o-Y2mqh^kN?MWH9!CX,[_JGfBygo009695C8y3000PpfKylj=1OtOkN?)28W8]f^2RYd0zd!%oL&Fi5CIMU^BwI=0RSNoZ_Jfk#7q874*&Q35Fh]uVF7ah]-&Q3xdJga004#m2nT/k01y!X0ssH[gaAe[r~m&b04[4d0uc_Z0097y3o9/WAJuPwE.OD;kbnS5,~aP~^Nr6_@z:mazvqAd^M)G(01y)p7~nAwP@qyK*7c+P1Oxx(KtKRM^Nq1QNBRrDfCK-l0YCrz0ss8~zyJT=KtKRM1OQ]q21z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P311

namespace DiskCovering.N24.Lower.B14.Leaf.P312
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8LqsDYV*pY@2m(b[-*p:TM4$uigt)Qg049(CU4Q)v(g0Hc[2Zil!Crtvzxq%U07d^~Sil!=KoQ6SxDQAL1B2!OOMsq~vQ-RP09+_AkOj@:0J+l1mOu:1r~$Ho0K8xe56_YS0(wvm#3UK;L$*ku0MmczOhy18rU(E4JN^(F]KWtQ.A4AEyWju+^No)=001BV5B:rGAJoB601tmq[4A8x5dr[Y5Fh~ne_F,sKR.WR^Ns6300ZCg073vD^NqtizyJT/^NsBb0t5]H0t5j_f6yP)03iSm01x:A0RRvZ5D5Vw]ZP]Y00hOMun+&Ne;UM0qyX3eAHV.qf&dTz]~!.m^Ih+#05&1t4DpD7fxrd;z/!xh^EvH1fBvu=fCK.P^NrCw[_j,$0w_+~clxjY]r~:JfB*lngaiNsKp.zpG$.ed]s0o,JOF/x06,!D.]&eSm~_@@Kta9q0zd!/1OR]lKnMT-yZ[@E00hIJ0M6:b0RjL4/OyuQV^)MqIK%(^0hW+$KmZ5-0DwRK2m_BGfJ6pB0E473,s,:rn1Bxv^M:t20I&f7hsD4EU%UUm1b4cl00e]pGy!J_r+5E.fJ8)t2!D[:fPe#Nyc7ff*[3t^00zNq08GLFz40LGPoM$-0B/;R5E%df1xv4"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P312

namespace DiskCovering.N24.Lower.B14.Leaf.P313
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:odE/a3j@cJA]rJCLqtR)U]g;129O0t[+THuEl7^6^52Y7155#R(*Rxaz!zWt1-zjL5&*t10?mPL*#KV]kO8Uy1o40@8h__t7y^A.3p)T$qyW+O.kZBpN.f12U.-yJ6!ZYRKuM4Q24nzS*+5Gmung1yCVhZ5a0bZ$j6y,b3;poe03to#00bZcKq3Di5da.n@]IS,9npAyKsUZ52mk~C002MyGmHR$LI30+0Dwq32Z0EbfB1,i1ONa7AOHXV,T&XfAS4;Dz/R3@^Ndgz000_m5fB*wST;Wo^Nqn/FaQ823-+Ly^Nr-M^MCzkFQ5be+c78r:H@2b5C9SG^BwL@0RS,%kOL6@(GU:.;)pP&6A%y)5CD(:0096Y^BvDk2p#^bO)vovx[F~7@+[L*5CRbY03i;n!x0b_@k05Ix3~ZR#dZKchrj:71KrRILI5BFF^Gh01ONa3073u&]y,uF=eu%BKpOx52mb*WkaTz[,[D?E0K=/22mjOna1a0_^Ns0a5d&Cz8vp.DAOAQ2@y5d5000ATU;Kw[yP#eEh/C4!qVNCV8]ODC0RMme7y$r)^Imb^]U5c%h/7212gm;[fPfGHxB&nFAOa&A^G.gD[_~AM^MdO8^Nqbb000AbfC42Vf5EN(M_P:AfCNZHOhiN]L@^k[i9vu&5P#;ZxBvh6wtxd#01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P313

namespace DiskCovering.N24.Lower.B14.Leaf.P314
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8W#=:G(-mJQvgy?5CcYFzFIs1s8^4fm,AB.]DBPm^Dym;?k52a%mGP%Fa.aK(6RvOFa-n#0g3;WDUbk?SOm#]AOwJ9CQJcOB;NPTU.!UfY5)x$w6q8x0H,#!04edJfEc#63=8Akihz+oU:IltO#1+1pbSy~n1q9Vm@&&gB4Q/F^G.O*hyg$U0s#N[5fA@nu:p$!03Z+E08jt!f4__9[~U.1zyd%A^HOa$6pO$A^Nopo;*IVa00EE:^Fr)w00aO5KmYzf000C4^1!V;U5j[BG5[Pk;x+9&00.a:0000X5D=;n0T1~A5daVZ?NRo/rceI55$?s!0wf:+LI3^EAOHd&0wE#.-32]wA@4#Z8UOvn^KLaf^NkKW01zX+03pBt(pmrjpa1^t07Q4c$N,4^fDnKG0SEv97:J0,bwAUF0_uf35C4z/B)0$%NB]r-yZ[@IyZR287/Q!?oNIsx0ssI1kRbs8]~!.m;)rnK#aKWI2iN$B^Nr.90G-orAOV;xhyVZp[hTXK,~h$ncYpu.JOBUy(VzeR,~a+a^N0wF5CCKYzyH_#%3K]g1RuZutN/g&^K/iF07v:k]DedR]GGr5@p^~3^NoE&^L[CG[$F&kfNy?z0Rj*JAQ1nM@y5lT00-nY2#ClCAMXE]M^,&d2#?2(L-v=H02hEvWq;dXHt,Mb07;l"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P314

namespace DiskCovering.N24.Lower.B14.Leaf.P315
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw9TyS_L@-GYV*pZ93hhQvc$NSfNiYDZ/ubu~hyjqlAIJ.R]Lz3ZpaT(q05QM*0__u0sQ[qaU.yFL6p#2uC.Nrd0VzNxMo.X~D,_wBnMANx[V]~a3SR&i?Z:G8,;#uNMrL6k^A^&20RSKnPyzuE009t-5D5QB=G%yE]vrSXfB*rX^FH.7^KLN%N5AL)00e]p(0~8*]z3o%WPktvI6weEKmYs)kc#760FVF)&j2A2KyQElz(52*.^IN_zxp,d00bffAOHU#000625g4EXsc[)O5drV]]Qv+V05SjnM7Kx)hlBtO1N,~Hpa1^M]y-zh1V#V.^KkyW]_CY%gaB~/D1Zn^VgLW(!rV8y141GH009Vy^Be6v*3kd~07yhcghWC@L@^bD00YCwAqXG.^B&+$0RRvlFaZJp=CFbbh:Gt2gopqTh/Blzh!6-f0EQvD2LJRR5D)+e^Nr:@000mH2gLv&?MC(pKma4%^MCC/03ZY*5&%LVA?,pa"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G29.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P315

namespace DiskCovering.N24.Lower.B14.Leaf.P316
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#As,zPG,M;ra]zQRKp#U;QyxkRU-;yO[~)%2N/r(E%m9~)1G?w4fg1$(ESHxQ]uBHNiV6Un^DX_@m-dxH0b[H[azF,vKpF$VGXMWqG6O&X155&R$N=7*0vJFFRzM$OAW;7uL#AOGdjGy)JO7]nCCmdj8,L#*z(1al!Z!cD+(17,jCO$5aDdPN?3edifSmt41pqhCF#sR0lQB;803l]f1Zj8xjI-m%AV0uC0Y8V_6iYwA#?3+^/HI]^0H6Qk]agS5kC*=dqJThw](t_n#_q&R-]X6a0Du4E]5$]v9r/I,=Bjgu^Nl[e00qV$0,T=#0$bn!V(.U_CSVXC0Z,xl3~cZ4gscDr04M;g00+JR02Y7%]d#_?kC1//Apk&uh[.Oi8Q*]i3-@WH8.3GP8]Pl@D_(;hfB*@q]s0+g00A9gyH7pv00005M1TT(00A90^Mflq0A6AL0qNiX0loqN1RekY9w,0+UH^^9]$d~hPw)@9Pwn[FlFsk^AYwpQ0ssIY0Rs:K^Bs6R000sH00MCEL5u)I/vTi$00BRz5HYjB[T4K@00cko]~6uj02m+t20h:a-$#5/^LXo904q[eSM/Wif1n[7AOHXVU:*Pf^9C(C0000SA?,I+,~S$h000&r000_],~dDb(XZft^B#3O0s#O4]Q(9r,k,!=umA88e*l9N^NoDRf58uHWIyl?0E9#Sx4/P+cduvo#r??e0lWS[02~4UegoV9G$iI2pWpx-^Na7nfCu;m^A412005T%fB[xHL5,S#I1Yb+1Pnj[Jiu%K03c!lFYooR^A2!K^NsBu^Nr&tAOK!JAY)]n04abVAOA1@L]d0]0~f#mAOHaY^NRhw^I&qc]&9#02,yFBJ,yxlAOHV^fB*tGA?,&U005RwfC63M^M1?[0@^iUP!Iqh^LRxp]Qt~DN[CnNE&u/k"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P316

namespace DiskCovering.N24.Lower.B14.Leaf.P317
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~~JHL]%mt0]~JqAQwYsen%+RAP11[&-=-t]T+?nN&lb*I?#3^Qa_QP^LR_/vB&]JZ~edk4E$?%0r)lmfD[_/.?TG$,_]IM1!trJ6u;?$Ko1[voxeg90Y(4n!~wCwd&x[vIg^*r;E+lDm-2ZT0%Q0:[TSy#Fnqv0DgnMw0A@^jfy4[SF#sRGfk9YE00BWw]y97Z1BgHWK!5,M!2kdNL[VPQ000KOKp+6#-x+&P]s9Im007[QumBJ,kN?4!*1!OP3@v(H^BL.t00IC1^Bp[qV)6g~20#!X0006C[X%=P3Bv&Y7k~f&](pdj82^r^cmMzhK*Rt5=6+Hw003X,00CX#^K]ib01pfQ0B,kqfB?6S05?*W^DE6fp8qiq03Zkee1HP+00D;V01fZ_000_]5Mux?vPKQi1O)r(7]xEZ3*dwZAjkZM=Ax0!003Xp1Q=-meSiD:06=q0+w0%_00IU,]XYT#gqVYmfB+Nc5C4]T00A2;^B~PUR[UP.004,TP!8[8000EC0Em?~5fF_e5fL0P0CC?_LWjS/h.;Mw$oK#Vf1n5det8Il0000g0002)^M=NOOK%^%#e@frL-wHh;*In8U;2e80RsQ]0T2KY5C8cOMoVw.5kI!TSAT#2x!;dK!vO#ZzyJUvd-kCk3IYG%000Qyz(4+Y!~g?Qzyd%Eq1,;[H$VUZ],6K/@kt4tOL!44.]$s;gfB^pe1HTHb?wHGe_Dkt000RV0004KmC0?TH30wd,~a+k0Dt]i000Ep0014n^NlJz009-s02L1afsfW60GEIO0t[R?]zJ^F1OO,d0055&001X/!~#GFMqNU=RzKhY;]^O+0006v=twT.Tqh9!,QWNML-vQD^Nrw00015z00IHvcb*CY000"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P317

namespace DiskCovering.N24.Lower.B14.Leaf.P318
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j+j!9~~JHG*%[eWB?h@AO^#N]*OyXemnpxzyTWgQUD8o^4=xx0HA(f^EMI8XCMU&f6f2^XX9ZD00J=qAZ-K8,jE8wAQix5D1aHC0MmYifLs1?-s9oLJ:-eQaDY.2U(Uc95YOQXzuc67oe%[qC-5mw=&O0Izz6T(NGK#4G@aRK@W%F=/YR+bfPesi003vF003;9AOGS2003]%001ul0008u5x9SX,~cUG^Nrfs000]w^MFe]^DJ*Y0xUoOb]+r#e?:YbyZ]6Z)&Kwi]J,EJ0pGv:0=z:x0A2t9K,a(E@#6Nr00Q5[1Py/SKEwb7=(:yR00p!B00z6j^NhVb@@4zO5CRbY=nH_E5dZ)Ao!^gZ1OWg65HJ6b00/V:5dHWB=c-f2Yyvj@x&Q.X*TMh(T-Jdz^J$SF0N6kO0A1h!00H0t^BwOz6A$1ov-+VN/)b=K)xbyp[r#%ZF%SRvfB*lj]s0ZE003:h0012T^MBVI03JX8HDsV5H,G:Dz(4.l002nvUJ2p/z(4*X%s/D&]2.f!2Oxj]dT.B-kcfZ$7HK3G]KP-041g4y+yDhhBX92m01*(d^NoQl^NQd*01bv80Mp(6UJ3#LfB*q37k~g3Km5b~^Np~G004iN^HuLWH,HG22m7pu0004OL-w(9KqLUb:%asM@5vtD,~a#tA?,m+05wJC05.:t#K[yncz?%=4F3QEfES1WfO,G;01yCZ002iH694#sU+)kC0xa+%00rOx5C9q8^M:tg2Jip?fB*jxG4LR3)_n4DrJdja,~a#;zkormfB(nLZ~y/U01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P318

namespace DiskCovering.N24.Lower.B14.Leaf.P319
open Exact.Certificate.CompactStream
def code : Payload := ⟨433, "0RdA(3j@nP9~~JHLsTXra]zKg8wXQXMP+OUCB,ErL-~=b09V-bz-6Y1#sZoY.-5TbQJe;g6XGwRT^gH&G4&O&]+B/qi2w.Izv#dIei-CRxGw+#1ONqq5DU#9]&2tgR(e1y0ET%0LIF7B0lfnVrguOh9iS0@p$I;?1?fBI5Ap9L$ONDTLJ$MTxD)5,=Pn80]mFOp[RoR:nEnupq1=yEAOlw5C=l#FF)qn+1W*VN5m*2M40[YpKr8;R01!e%0FdwiV*n8VHSf;60:A6_7_=]-gxCNG05AXj0CxZY]PVlO0pNfCG4B8X6d(u;L@h%tLQebu.S=iUyo3M$=AL#1H~-@t]s(]n1pjzHOTYjC%m4rWApifH0000yzyJZh2mSy9^M+X(01xsIV*nr!NB]5-0I&/W81:)ad]@VoZNLBgL-wH)!TJIW:G?*[3sMmO?xzNxAMg,j&-S4afDniO5D*YChyVfrhrj=Vi~q-(cfbG^:3=I&4L,3C@v8E?^NJIDNr*K41Q=/!1AyoF06=e5^L7*b00IU,0N~$SFZc*C2mk-6Jv-ya$N&HS06:9=00._.m-e9(hynldAR-0oAV9[GBuF2;0s-mkA@5)&@#hB5Sqc-M;(hHr,+zDt$NT?0@jmvfAOI+Sls)3Y^1l5$1OWg5A0Pja00G;)fEV_x2lxmv00sghlKcPw#1Q_e0000j]]aRs]r;~Q000m%kN5fb2fzS.2:-LM@V=q*0~[PUKmY&%2pE6:]Qv*_pdiQm&v+mE]]aR!]a:K_5kd^:00D5YA_hQA5Zj&LirgRp2Je6fY.v6w57+pJ9]:RnbN~PwA$R_,NB@)3#6SQ300TpNAOGqA3V,+=]wnu=1N@7PKnwr;006)K089J;0$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G30.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P319

namespace DiskCovering.N24.Lower.B14.Leaf.P320
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u=9L?LBJa]y8[5DiCG54VXZk5o~BfBhNi?,KXtKn6Ge1pI&vGyr2j3P92ToB]%13ZJkB-9~lK!Cmm5L@$J8G)ziJF:)]k0gMs/.bW7V0+ay4rvQMUP$Db/0gC~#5[aW#pb!,T0L6eXe,H&IGZh4b2o!Yr:@h+n00UqD5&,_CAP=i%0RR~h]tIy91Oxzoz(5E9AOHXJBme*ZU-qFD0003Z-sJ%oNPqwQkN5xp2mk-G5C8$[000Cl1OM@MKmZ?B01?NI0wO:FG9&-1TtEN,=:U/U2LJ#6AOHXWFaQ7v023ll^NsB~0000Os0aT90NtBeUJ(!/5fC5&Bme*s,~az200CYD05TI01RR0==**GrA^eC,A^OBjCIA2OfB*lYfB*o0KnHn.+PLt*1Au=0^IPvc002k,00=YH0LX_dmvIOHghT[Y2!Q^mTA%:f0000H0RRB.5CD/901=-M^BwIx/Kuf;03192^Np=N001A~0Q5irq(z7TfBZlH00-.&](uO88Snr9XaE2J4gdfD0ssI6zyfn@^NlHg001N10J&gbvM-PW]]Q?.hyVZwfB*lo00kmfcmMzA=Bjb*^NpXf00;Gx0sr~H0sjB@Fc1I[AOp()]s^ahoB%*S01xl~vj89f002M)01$YHAh,Yk^KK11J?%m@0006Y03Fr=*5CpF00]s50FVF(32h"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P320

namespace DiskCovering.N24.Lower.B14.Leaf.P321
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)9L@]MZasXmP5CunOz9^9l!n6Q/QXdp=02*Ka8[1z30aN.[]U8NU0y=A3]agjDQ~+pS02*/t1tkGlThakkPz2)uQi&vrRF@L78ibewl:pfQ4JZdrl7MW01ZV65lYn%XC.fLA0tH^VZ]!6MDB]47q:@lA017^-AP=h9^NrLzKtKR]1OOxm00/b1/!?gW0FVFw5g+gXk?lezD.ALz0000n0U!X85&#hp5CD+;^K^_QKm.Gg0Axr+2sng9lt2Ig]u.x]+(*Cv9]:OVF#rGoFaQ7.KmIE300aO4]y+c(+yFoS5AXl~5C8xG!2kdm00Erwzy5Il^NV;V00IC10fGPkuJI56zwiKQ](ry!1PA~Bz.:Y%oJ0SB001Sd1ONK~un+)j0)PMiL@=#-L@[1pyTAYVKmXE5i2ws)^NqQq^Nr~%].UAf3R(aE07QTO1V]h[fB*hK000C80ARpK.HHO=xi^nc]y+c$1b@ekNB]r-$Up!FL-wJTM1TH3NB]%[/5xSA0DJ%cj0[]kF8__WBmeWo00+P%dVoks0sr7b]t8^SyZ_IdFc1J4^Nr*=003M60058xBd+lfzyt?Y5dQ!EZ_I?E3-+NC]KP-8]$K&K1ynzOAOfBs0Af$y03rY)J?&s7AV44i=Bjat5D=;n^Ns6G,~*H]z(hm-9]:OS,~a##0H"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P321

namespace DiskCovering.N24.Lower.B14.Leaf.P322
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L?C5Ig8*VQ5Cdpu#eo1ARe%q:^K?HZ02tS+RA38a^IHu.126=pOaX5o^22RoEWj3p0;.ana0;%pRQ^vlNCMOV*Z]u+TABck8JSp?uEqeifMuWt3v2.c0NRXzHlPDhtOJ(,fNekqM^2Eo5)J/AlcXSC5daum5CR[T^8)To^K:se01NlO0hoXQWXvG^1-ju9^Lze0^NOuI008%Y]t*BG2.[9x^GYo^.3AA(5C8xEp=-wg&j0[OArJq85dZ,J^AJ5w6Fd+51^k3PVjut=^NrIy0w(^eL&QJ-KmY&$fBnsU000K_03v^?3qQz2xA*@-grDF5fDi_&0Dt=z2mlBH0_@A[K%//p-vfJ3A^wD4NB~E^00e^Y^Hz35kAV0835b9IK=b2L5dZ/X5&!uSAOH~&^M;LS^1lE_06)L~GGZbCXNDjEzyJUU7XknM^J(/w5CD(/01*)Y0g(]@9?w!X5fBgpA@M:OAV2?h0sry:^NkH&00JZb03JX95.(y#](/Gk0sr#]AOIi$^MCC-]$K(B06)L~%s:DDWrzR(0iXXe^Nkif003YA^M.WF01$8g07wV[2!MbPNC*J]fq(!27ytkWzrYG8^CuoQ@W%Ij06+i#]]$caH5Y&X^NprF^Nryf000BO^NKM%%9Atyf&tV33=]J?0096Y0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P322

namespace DiskCovering.N24.Lower.B14.Leaf.P323
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(0]]ep8Ws,)L@]JUasVV$5DiCQ:Op]LNWcf%8SzBY0JZ/9^N0Z/15g2;vH&&6s0vB~GzX*s%mq:aKnAD,6Z8OTfLc=pG#CFzzCdaKKz2X^tW@!$siMJL8h]6+r2yFg5F=YwvlhUrU.1qofIXlc2FL)[gMU(_*$EeffB+X%^C^5,003^Q^Ns5K000*M1OOxeKnOfU^KtEb06+u:yZ_Ie01yC!0RRyK02nYK0uS-5[v3p]cmPBH00=AHu?0%5A7S7F0000200aN:]]Q?o0RR91^NsBU0001o002mUXxDgv0000001tnV0ARoX.iE=W6M%pG0X@ZzC;X&Lbo_xFzyJUV1ONszpa1[y5byv15dZ)YzyJAhY)&)#;,^el]rCU:0pI[sVgLXDv-Y77[~U_(2nhfGfRF$HU-qQLAODhA00962^BwI=0RbToa1s#!^NsC0^Nqu/^M5$^03aeG,U1:(zyJR6#6$oGL-xVb1Ju9:]qX+)HfVo-!XNwu^IVG@0DuSw$N+$VfDixw0RR910RR:#LE.0)AOZjY075@k1S9^/U-qIi0E/D#!GQ.:f1ro_M1TG%NB]%;0MS4M0RQkJ07).e(^[yN00aI1#9#&j!~lT5yx?z=[0xM$5CQ/I01*%X0]x5"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P323

namespace DiskCovering.N24.Lower.B14.Leaf.P324
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c1R8uA*asWa?5CvCY5yAi]S?z%ZPm&pO1B;Ht^4^.hE[SXMz!pD30=wf43ZM,bi~(r;0J:lk0?EQV6=VugzCbF18b2=v3-LA6.#Pa7#sIQCj:C[-Bhc@W14/m#fHZ?921o#~G=vCQRsod&37?-l)&SB#Y(t-^.N(nC0;;3e0?*wke+Y-GKmY&(Apih[000pG5C4z/051R$fB*o9^FoC==QC-KAO.1,0Ae5jZ3z=6z$7w%KmZ?8^MCC/03ZY(1?@^-F8__k7mxn#^Nh7T^NqVp^Nk)W002Av05CuR;@OXa004mh^BwL!0Rb/%FcSd)VSs/PzyJ#P^KtEb06+u,Bmh7@NB]%;fB,,QL.9h2Y5&?1^Nk%mAOHjZ0fq!1p8p?acR&D90RP_2fCA42HUIzq]%[-Q0l)wMhX4Qo)4%[!^NdeC00D!4]4x*#[vIT,z5pO!KmY%-N&)~4TfhI:^Ng)I0ssO2BeGxw.]%z^000P*^K*Q_06+),+yH.8AP?A%Ktu&]5go]YpC1tc],6L+^IPsa7hv!AfC!Gj[*(,/5)cK)^M;IA01y%olK~+R=Bjbi00=wNB0:PT02HDCiHMHL0FaOX0cZdKlNe&i@y~1y^HuFT0DuUO$N,4^fDnKGJ?$bnLLcBFA?rg(^A39gKmS+%"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P324

namespace DiskCovering.N24.Lower.B14.Leaf.P325
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Ws/.L@]JVasV;#umwj_,ckwyQHB6MG$)EJ5CakbFaPL^0/^F=0MJL!U(x]8&;77W^MkFF4L_A35CMlEKu_N:20b7(r$GcjqJ$SFn3R%[0gjxS7*Gxr1pv@i2+!CB2LRzPPz=]#1pfdSAm7meK3xTYAOFQ202&_b0Xzr.6#xJLtz,Y,0]]O0U-xko^IPp)]]ZL*-4KmV]Gvhu,M7F4KmXDn[xF2T]/fhK/Xd_AKm.R;fB%Pf05kvq?MC*l^M~y@14sM+sQ:=~n,Bj0KmYs%^G)sm:LLICbHD%p^NH_nRQ]]S^D@xN0FD3u@CNpt3nc*$^M[dm000-N0Dq8(kOLQho&W#+2l)UI^ElN!1Azbh^M~-~13*jvCy4+6kPrX:aKHQl^Nih2AOJnw8b@(%yhH#10w3ga5dN9q8bANA^NJBXvEV/d5C8xMzytkp;:GLd28eI_FcA-]o+19iU-ts=^KK11^Nr%F%cqb3gTMek^Ng[Q006fC2l~bU5dP+Xoo=gD9FO1skO/UAf.:q2fByg#0B8Y#7XKg+aYO(Bi+6wj[v58gRpbBv=Bjb$KmY&.0093efQR.o^Nr3@^MdV55xf2W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P325

namespace DiskCovering.N24.Lower.B14.Leaf.P326
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8G(#gIa]y9A5DiCQi9,NrW&j?/DfEe$0nPvYVqgDM=&MET0:uCrh+q9&=&ix,4wL^6Wk7JK]Rqkfl7I^Ar~]S*0LDNDCGck[RVoyUqQP9O1C0PVW1tRns0Ne(ieLjDpbSU~3Y7rj#]e9#kZ.GwnJ*&103=(TfB&EW2:/5Gi3orE5QqQ:^Nr_d000BufC9z.^Ke^V06+i(.NyFbzytsPe*gdZH~-@tKmY&$=BjcDAK(Bqhxh,?^NsBu]=?piEbbN%27rJ6^NQ]~000mF^Nr^C000C32l~VSAKiC/1V]hiM1TN5]$soV0AGLq]6YW#C-5nf28jRv^NRmG000?P2!EcG59t6P^Ih#czyF]/0RRF2$OK^T0Q1NPkO1%i03Z+l[~Uy.^NsBv1V8]s003OT^ME[&0[qu:8W0G8Qr[do5CC8R01z7;*a3h5^M4IH03Ze,N&sRYe]BGaKi$Gogn$8pVh]iM5QG2#UH^]w0006&0zdyEBme:+^NkNY^IQ#m^NHNM00Y1O8^DB2ATbaDAR+)HkN_Qe055.D0Dw$Dhlz*)hyVZp-fMf~2I28^^NR000sry-AOIpD00H74BLn~dLIfZn-vfJ55&#XA1ONa3fB*mPfB*mofB/k$]~maFA?,qCU-qRF650_l3WaL"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P326

namespace DiskCovering.N24.Lower.B14.Leaf.P327
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L@-PbQvfnW5Divfi9:*BLjWIdL+KL90~[PPCI9sxU-R)A15g2obO2,W[j!BBpaT#u0LS/7Ay6eKR0zs_;na.QOaVwA0Aip*5Xb/3R4EjIg1K0#2V6=.09kYZW1tRIs0Ne(0:_W%paPQv0!08Yh)6f-M=W#F00-l!0Du5M^Noo,00030^NsBN0001w00@wd0FZ!y]n&s2z5oWl^Ns2s0001Xz(7lsfRhM3]1AWuhyZ~9fCvx(4gdf1Q78ZaA?IQ!AOHX+]%[-GNoW6m^M[HF001PofPehp#sUBX^NmeE004jg1Ym#wNI*mYd@X@^fPe@ci~s-9[~Uy*5P$#*&-SIY^MF+U03ZM(=&E!rAS5CG0zx1F004^i@m22_0s-UaKmY+C001HY66Bx+0uUiE5CISZ.G/(5KnMf:07O6ltO$0LkpFl00cd~#k[MtQ03iSW0uTTJ00IHf1O/pE4=kfOkO%+:fA-@o0U,crA?*@-[QiXV0N(%qq68u$.]_@G=BuDC5C8_F0ug[+?ZWo^^9_WX5P&p49T.QBf&.9@667EtN[L;W2swxY-KIN~Km.epcmMzZ]s01z1O$WsKgd7-cmMzX00004L-wCrAOGvjAOJ!lBme*M^Ns8r0002~0wK8wU-j8j00ICY]~!Veo&X:p0RR90"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P327

namespace DiskCovering.N24.Lower.B14.Leaf.P328
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT,9Lqj7XQvgy$2nI%A-!yw;J3t59^Kvo.^HMA87]C-lm-#.a^H_YO7]C-Tm-#=W.d@3TU.yFL0Z-IZXaW./1t1-r5&+FGPD_wvEfxx3u~ev1Nq]kOpcqgAO#1+0U.?@Kiy#djfC@8=CIO?MLBB8sWUPw.AOHa_^MEZ_^DHkt0SJgc^Nba^00amB0la@!2:.]9(BT0Q&NaXP2Y:(nO+Wwuzt]MP]eS@50BisM^NP(p0096005Jdn]~iDUUH^^-5C9.&^Ne2V^NozV8:emm!R7)YT:$@75D*~^0ssH.AOHX$2!u)i&A5Ju]sIvdAremD=.0A!AOZpZ03aX$1@A%@U;2b:^Nrs-001NZ^MEZpy51rG14RG?0001B0012b5&!tmAOH]m^M:s[01y%or2!!j$N&HX0ssw$)PM[hEy7:@0s#N[5fA@nKfEOX[]TfcoxlJ[0uTTAApignFai;*UH^^BIMx6(1HJ$Mpg-fs?AG:]K);U53I+fT00e*s%YYaF00aO7KmY$A00062^HPmKL4W[kC,?b_022=)0FD3v;nnRtB@RL*0TKWB5g,5%KmYpx@y7OM^Nr/aY$REC0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P328

namespace DiskCovering.N24.Lower.B14.Leaf.P329
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p=;u9~u=AL]lRoV*p^@5CukM(g?=iR)7z-01As$[i%HV%mGUO0lNSteINyp0plP8[mhO[OaVy00Hw$Qi9ix2[amiGaJ-_2NkH#@!:H&yPytJh08)S$M4$ze06e[wF./ZRPy).:IA1?tBpdjEr?/wX004Nq00Lsj^Nl;[1ON;yNC*G+h/2e9=BjbyARq)j2mj.EfB,-5^KtQf]y-.n1V]h:Jb(ZIOaK4?0000(06+df1ONm8^NcM#^MUPq]^EQ~r3CN)04e^a^Nr=*^NsBb^Nr^v001FxAOMgM01*KI0FV#=5d#1K&=cc1eP7=O]QwIw01yBFCF:9X[HNx#^K0!p[#b-t#b?Kj0fYdoU-qQaAODFM00961^F8f800zJR0RQ-@^NhbdKnPvm^KtEb06+u:TmV3T01yC!0RRyK5CM/O03iP$]-&W54*&:1009sY4+Q_c7JY^+fB&i9fB*o0^NrCw^NBG#Np^/D0000101f?;fDC]D@9yv(0oVus00[gU2RtDFgrA-5L-wH)06-(f1OxyCfB*hK^Nry/^NjVg;ZrR-^AYVv]Qw]j0$u.AJj4V5P(VNiL.9hX=BkRVAS40*0ze/Dh5!IE^NMI400-mG]D1(E2nh&(fRKm)^NsB^;(hC+A^M1UBmeROKmZ?jF^Gn41K.DuAYvi@074)G]s04te_DYp0Om"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P329

namespace DiskCovering.N24.Lower.B14.Leaf.P330
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~u=9L@]VcasWa?5CvCY%0&PuR)7z-L*j]P0jvM&G++Htg8!,j$OSM348]PrynrzveuQcOV-BO!DgZQ~Fa=LlfENK4pO?yN15+R=F)1Y[AiX&;TfiCs&-sKCNdN&)kO5):KuSOi11bP%POt]75)J.V4kRXC001CWAODa50096I^BwL?0RSKWkOBYzAOHXVyZ[=_2mk:K2:.+mkN?k)fBb+D^2P4F00Y0=10X?G+x~(e^NqedfB*wuAP4@_^NJR]^JVS4AOJt#4aNXqkbr=R001CI5E+IbA?-#a0D&F)FBkv,=BjarfB*m&z#sfDhyV2=f*/6cAU6OPx&Qnm^Nqbc000308-9=@^J0rV00TllAOG@S2mk/Y^Ns24/0FQw]rA8Bt:6FuHh+Krz.:X#2;78H5EB3Z0Wbgo3-+Ok5C6iG004jh4d;&;^Ns8L^Nqv107RF+2!IF:@yB.b06+o?1OP+[Kn6gB0E7I1[oI7HC-$_yzrY7#000O+fCT6O^NH.yrucvV0RU*ne~.tGAOHXZ]$KzD^G=xh0DuSo7yy6(Mc=C![v3h:2siit]KN^25Zj194*&oF^NHzz1OxyBZb0ck000C,009s=G-pv"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P330

namespace DiskCovering.N24.Lower.B14.Leaf.P331
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~&1BL@]VcasWa?5CvCYiba4ZEdU:HsEG[,NPJ8G05li.1%SV*xA289zy78G0r.cc9gqj45BDuV4#ohm3ZM,ji~(r;0Low!0?EQVJ%A;^zCbF1Kx!_rFqcatsYH=R0JQ)#pP&WC1yaBQB~Tm2l:juLSOZo82LC[AvM;@R^MM.q00F!G^M1[d1UBY:1Hb;P=Bi)*01?NIArJqM5dZ,J^L[ypI[9MkzyJUQ]@YV25&![2^NoEy0096WZZHA:fCNm0002OQ01*SgfGq$3;y=1c=e&XZ^M:s?01yA^[2XJUZ~gB7fB*mk,[(Bo^AGLu2LbQ=jD$o02l.GIfA]c,0D%Ai2mk,bfB*o1fQ%Rb2;zdv1%LnW-sW#l06@#s00c+~1ONm8KmI=j00aPlIKT)5umLdp2mBT7fCvBy]eS;F0Bj%s@j2I;5g~W~^B(Oy0T2NokpL195Fr2mcfbGVzyJUH000162mk+l0Rj*B5Fr2%^Nr:@000mY5g73x5)i=x[49jR5CH/Z01z.%!~g&Lh/2$Gh/70q,]1hZ2tVN6gaAMQ]tN&B+z0:v4*&oEBj5l4I_!kDd,eVz06+gA1ONg6^NmeB000]Q^NsBU0001wKpGi%Z~y.yKmY&+ng9R-5HSC?!~o&^j^c!jzyKN[fC8eMYy1EGTwnkJ5C52n000RAfPegm2mlBG0Xl#P000d.0S/Y"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P331

namespace DiskCovering.N24.Lower.B14.Leaf.P332
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8y61/MN/jsQvfnk-2T$Ge3mc(%P-[=F&])SfD)Jg7yQC_^Fi&V5M_@j(SR,f0Be8zk?qHtz!shM1-6_?ssTMPfJ-yb5!3/oB!5#N5z@!#]y+hsjP)P@FBeONES3/8HShtd0hdStrU11d0ari?s0J0l09[Nz,?2zjMg[#=0A&pR0Dt?Izy5du000Mn^NMaf^0nr:01OEKL-v6-Kmb5U02Bm,$?d[:10p~F^NMyn001,piGTc10JSIp5;_5D001E19[BI/00962^Ih&wfCFM50RQ/jCPOj,NMXVP$Up:0CIA3uKmVWrzyIfi1ONv&5-7S-LPH;)=*)5NU-+jG06=e5KmYy+000C4$YnqT41=Fp2mlEQ0lnWjA@H~+ARvZAKuAbte_70o0sstv#zX.CL@hzCKmWi-^NlIE00IC%!k[2I[~V@B03,kL0zd#DA?,9KAOIi)^MCDr[eXn9y959OfA.IY5&#BwfBf=2008dyA?k7@]9WE+JHNk!]DA,i05Sjn59vq%-@m$a,T(X@00aO5Kp+1g0ssO4KhmHC#vTF)[~U!d.H!i:vLXT7fd~Kl#6SQ5h/~9M5&#hp00.!w^B(@9=d5Au67T:25fK0a5fT6S5g,5&5C8cQ^NoH@02m+N0syiA]15-D2[U5s03ZPX^Nr75KnO+O]s/=s1Oz~TKtu/t1VBIjfB*mF0000)001M%1./"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P332

namespace DiskCovering.N24.Lower.B14.Leaf.P333
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(0]]ep8Ws/*MMWYWVgMvW5D7+Rp$!0#r2rpqkDZSw2@yhWfBsHD0FwY&.N$Bd3HkvG^K&hV2[~kPi~(mL07gI(1,&38pd1e]crF5TU6)nS-sCN3FCYs#AOg.2fRun40=MJ~EPxjn0N]N9zn~MPiVMO)0Sr21A?,qDAOHja03aX%0s-UcfPf6(^NNm;GmrpC,~a#r=Bjb!2mk-O00-lb0Du61^NqDU004mh0Z0%4!5:%n07;J+^Nr[+2mk-ZyZ[@E(EwQp&%giwj]pDv7JvW$0ss2Jln4L^00v+I]_8ai0ssI%U-qRF1%LnjNA3UsaEJ&10DyoH2oL^rfdBx2^3.g~06+i#0^X!dLH.A:,~a#shkyjKfB/XH24]eX1U^#S+yDRoe_Dd^0Du4h^NsBw^NrsB0I@%PAOHXW000]Qz(58,1OS8lD#gG607Lu$?S_rMdVCNU0Spy@^5yM3fB^4101~=?]vsX#27mwm2M@]P]s.@.1O$Koz(=c9^NMi+00-mG]D1(E2nh&(fRKm)^NsB.0iXoSfB*kPh/:3W2!I5E0BRTk^N9T]=N:iaKNb,G2nYYffPesi^NqDU&zpb[NB]r,aEJf?0Du4x5Rd:!2:/Ly^7W,X0M~#205Tu^3YZg"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P333

namespace DiskCovering.N24.Lower.B14.Leaf.P334
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9v2c1WHcipVgPbP5DiCQ.VOH#D8L8XGwNd00bsxSE%F0Qum9.QfBi583&sGkAE5[J0K8xe0jdDfIKUQ/PzxpjfGx,aEZ72ZAO=G%aM6N/kpLmQ7y]5x1zvy[hzTSB05U)Y0i?*c8n6tg04Bb[zqkWQ42!_+]^lOA0staE,~uE727mwj@*4J=7y.x)5g,4W06pLT1@A&AfC~L!0SG]R1AqVk^KZ:O06+):+yF#CAOHXVF8__khyTSQfB/990Jrdn0R#X5A?t)D,~a#shyV[_0Du4h]r_=wAO94M00IDF!C(d/7y;WG03aX)0ww;QB47X=zyN9hXov??004jx0GI#B34j2AhyTa[^NDRt^Li-8^BnCv5Eg%bC-$k602#mo$N:m^h8Tzd0Dt_w2mk~C0B/A5^NsB;^NsA65C6nI004jp#&[gM5C8xELI3~=.N?RN^NY@L)ldLweSd%szyUiafCvBo^Nrwh$4%k;^G)rf0DuqwxA@170ssI2]$KzD17QGZfBy^YzyH)X4gLT5ey])lAO2tk5C4Wd0096HCh!3P0Du4h005Uf03hKI0FVIy5daVnkO2Vz05AXmcmMzQga80Q000I+^2&KRKma~JBq9IuLLdMj^Na&NCWZii0yG2w^M]RG061"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P334

namespace DiskCovering.N24.Lower.B14.Leaf.P335
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8W#=.MMNSVVgMvl-0IT5ep)-LM2G.U,@E8h=Pirp]$:ET%)l1Em-%NB09Y?i.WL7/z!m_i0i*%gEg%5YOagI$kO80:1mgf(15ih:.?Z;I;LYyeQ%gbz5CyYqU-:^w!~oK3fEgeH0MdYz4Oj+LfD/Dp,@!x5MrI)(7?V:,umS/Ao&W$P0^0-gxGEw5%fN*=03eV4^NMeLAOHgg^NsBo^Nr=K;jQ;$7jJ+6%fJ8t[x)Q/0ssI%U-qRF0YE;g]8a$_^I=$!^NjMh00IC%]a?$D000OJ^FQ.a1ONg7APYbQ^Lfm4[9u120q7C[fCztq]opH;BmeRLKmZ~D^MDOL]o(]4^9$WO]CEHVr1StozyL%)0)YSg^KbDy06.Is+r)qXY#-vsKmYs%^MCC_1OMUwKmbHQKf_a8?ozg%^K=-)-,COCz.:Y$=Bjb(9]~?W^NMdR+V_tfKtud0E&V&e^NqDUKmY(QfB*mfzyLqQ;m!Jo7jOUn:%ag2:DmAv2oL^yfdBx2^NqDU004jo=mK(W]hsg,^I7dr00J,X%fMp5U(:@;05t$9^NsB;1Nv=%JOH]t^Ns8u0002K[~Vt+2mlEGfB/vH2;&4ukca:X0Dpym2lRj,DEI&X"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P335
