module

public import DiskCovering.N24.Lower.B14.Leaf.Terms
meta import DiskCovering.N24.Lower.B14.Leaf.Terms

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Leaf.P084
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3k3v$9vKl2L]uXo0]_BMAO_NLu6#,bKob#6Bjf-h-s8wLKwlUJP#Sp=0GUe#1t1y1Q7Dy*AQ6zXxFKmiwgVaOkA+p(]+IvI+#ojpfDHfw0^VgPAOy@@kQe^Kn*aTWfKFfkfGy$J2FJ)Xe_DZTY/aOXOAr?+xPUOMpfdqXo&V.V?co,[?MC.v*ZM*C026.IFQ4z6^4+._/my$/2v^WC0_w0DU.l80;1S&-]m:ZE[^vOK1%nU)Y34H(cmMz,000CQ0Rs_yu?%pg00.b600Q@7JOBU;00az6^NeexkN@ZK5C9GX(f=#h[hNfa,J/J8A?,n@000D7^Mn%^07n:q0S*[d20j1)qB]Qp0091f0x3%X1_R.OK9~Lh2r(gI00GDFfI)_/^HsY0[~nPr00Dg~WB:o~fB*mkzyN[dzt~r%yZl4^]_BJg5C8b$0005O003X$7!WbP72qfEK:&e:NZ?.!yaWUcVgLXD]9o[8gCF1j;&JS_2pIo/]r:.2[~Va8KmxoI0dxcWK*ziQgo;l*000D;00k+2Kxr$$09Py!B?~epsemFNTmT3d5CsbY3%~#XbN~PV-D7)8=9+Qs/l_ot0Rjd-]u[oT[tT4GfdK-)5V0:G@y7QiAV9;n#?hK4^NY-W,~c7z2pFOr19*H0AV9.gO+XL-]]aRd]~rK/=Bjb+cmMz]^A7zw02X)[[93uO002y%=gx@35rWSDCR-H7+FSx4V1gw_0007)^No8v^Nom10wu&Bg(IK.NLhdY8~?^!*MJCO004-^^Nn[2014&)^DJvTFX8^HdS7;^jrx)IjsJi@3@t)sK5hI0B1QlH1u1^c2-qp3z5pZwI]?qr07Nad0E9FE0T5t,L3Z!_2iJ%QZvXHRlJ9y~005/]000+&^M+MCAY#D_=A1$8fddc;]/okLd4L3e^L@of0KJy)5Mm#^um#WX01,]h#fvQf4!?)40RTW802W]X7[OZYdF%iPK*WWS00+PT0R^ud]r^/P@y]rE/kEVMf51VG@WytQi^@yiPp/UX9snXF#3M)A03v@i2lx8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P084

namespace DiskCovering.N24.Lower.B14.Leaf.P085
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;GRy9~lu3MP()-0]~Jrz#lVKQ@_E]0Bx5Rcc22_rNw].3G51Af@j4H1wTM3R5?ey^Mn2cHXZ+EfB%2TNH73B*Z/1KKy82isvr%x@y51@).0xr2FL)^zyPoh0W(4XKu-k?BR$9r$OQR,m*21r0XO[O]Rc3_7/B.M4FKOL024#V2Cx6jfOr8e.OYCO27tMqfGMNdi/F=HKVBAKz@4Nf1ftIpyZ[[x^KK3U8:741=BlsU=9+:_Z~y/g$G[vpAK)NB0Uzu.A.zL.M9/?Lg;.14@y^B,03tv[1C3$e1^k3e0?k7x5Ha3c01yBm2Rr_?r+PpD02K%S02crN1mo_k./@ASJp/#$(^[Z~gg?h^d5]G:03app000%:^NlmS009?u5D0hx0TA:ND*#aNSO8Ph00AHO00l1r0x@T90005Nz%c).]Bng)*Z+Y3^Ns2+7/OU-umFGf044wm^33f#0tNyfV16P1#6SKGoB%ugZ~&Zt06)M0U-roJfBb5P00-kp0Du4w$N&i@fPer06d(9SF8~k!,N?s_1~gDFz9j$x00JTcK*i4hNCv.F0s/%J00CSA5D4dZ09DEZ09pV56O([d@ke%?Admm]000Vy002p]zx]W7?1]i3&-S4uApii~,~vz@^NcGyfs6dVXpaa$A^gMZA[*N8A^,;%5^!WrV[Km#z5oOa0sj8LlJEfl-]Xr-gWdo1zyJV4LI4_b0A3&FPvB7Bz5oCK.RAb0P48X*5)ZH-1xx;]V0Hii$LtJ5000Lfz(4?wAV9@+nSf7#0000)2mk##5daX[5CD^GAY&XcCI#:y0Rs:g001um[~(.)^Ns9N1Hb:PfB?#&fB.j~@/E=-Tm%7/-85=Y7=btG0fYPmARqzx3[zC;yg&Q[1wH/4@;Un^7!Wc41jrWv07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P085

namespace DiskCovering.N24.Lower.B14.Leaf.P086
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3k3v$As!hJLsTXrV*pb$AO_NMo+VU/5Ch6k0GSFUpaLc2MG_!rpdH^zPy+vg3MC=3MGyo26a5tn?3=(,fAA2:qz;XZ1Hb%#U-hpeUpN3R*/S!l09yc$2ZLz.fB*nk*#IWc01y(#*aA1X]y-nVrLh1!7tdfD0%!byfB#4jZm57Jz$EvxfBp-q$Gr#vfB/6A[T$=zH~/sHe_4oC5A(nH06q=DUq9bCd1y#D1pfe!OaKLl@25;q3kDzqrzkTq^Ns340Rjdg^6k(&00.B.-S?vK*eHMhfA^C#41EE3*MI-38Q/f@U-ZQ=00JHY^KK3TJI4Rt!vq2b6ywwVGT-CKxIzFSyZ[[1=BjiFKmY;.004;Mh;Pfx07[9vBQF2^DWCuXLkIu@cmM#2!~g$y01LzXt]w?/ga7^=,Rr-niTDI1OTa@Km.WId=BjcO^Ns7Z003[;1@Be%00=ot1.1F600IsG013Vc^Na;%0B[vJU,Tc(0ZafC.1YXJ:7W1qLkK@rc!&TAK:z?A2tpJ82#F2$007s3[~Vxk1h:5hpdiP.,~a!/1Q:?Ze+&QoM_PzU00K%R5Ah@fcyAE!K;nGt=Btm~^NhSW008Q-;K=_y5B%Y/01ADA!*CD)1Rwwl3--;X0Ea*T=ECwh0UhuM*Z:JA[Tzg@zvLhP0DkxZCICyoAjSX!0M6gw003.S018sPh^*Vp1FldYN-_]H(*Q(79Pj[EumB)pA[~U*KL7v$U-qF4KmY/M000Sa^NqGN2r:Ua;Gp$100=[x0Su,910Tf=un&L%hyH([0B;u*5Harn-UfSTporiV01=Z@AY/aU4dL)0fddc_H2?:W[~(/0]Colf^9_jeWB/eo001B$gB_Br^Ns7g1Q[DM1OW5wU;9ipJO8kMAOHWGARuB[00IaAe_ID$4_cJJX=~#),~a$P1Q9LU0wg5ccIDszKL7v(01yE$hyZUN06@.!mhe#k000"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P086

namespace DiskCovering.N24.Lower.B14.Leaf.P087
open Exact.Certificate.CompactStream
def code : Payload := ⟨165, "0RdA(2Lu779TgA=HA5mH1OPKdeI,Lc0IY-6Rfqwa5Eu_kzz3WHYBN5i0=wfM^KdOdZs7qP[?Ep=X8u7t^44!Wguj3Mt=VF=@bDN7(,0FsU/%O@,^]8(1/N5LhyYKpq^1Uq3@!EX0Kf.YAYw:F^NKx8fP)^Z0B~~u[~(.)^NV!9=DPN1009/q000f_1?=IOyWrpcK*!($,/p9F^Np/nAjSY6]2%^^tNvf:5MzJ:2j~CbLJ]B~5MvL(,~Ip4fP):sZ2#~60eAy$fP)wSn_BeC3J3XZ000&MfBhGL02i1D2Ko4i[tSe%,_4av^A1ltAM~Sy0N;%u,]1nE5dZ(6?S~ef^M3WS0Fr./^Ns7g]SfdEH~)$cfB/@(00A%t0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G08.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P087

namespace DiskCovering.N24.Lower.B14.Leaf.P088
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L@-GYa]yvA5DiyV54(v@k3~?]zy6JM]YC(!Pyvnq0FNL827nA[0Z1AU(^^xs0aNw:]st#d]tD*[l!@%1XslEz#mZm[3_C1LQ~.(YDL=P?a0m(j0wTZ~7@b[?C.I1-0Rd1U3^IpS=c:eQNpMIvQAe3[^M&.8[fvad002LG05kwZ010/1B7lH?z(7bq[Tg(d=gD#GF%SR)A?,m&001qhAOG5b@y6Yr=BjbzfB*mw^Ns0D5DuYW0we$N0%8In001rifB*o9AQ2&N0w4e-[TPQ62Y:(n2mk-8/l_o%kN[v@004jp0cU[T0+0Xz5lgT?Pyhe[004jd^KI.(KmY&n000N#00Kf@07H,f7]ovT[~Ua/^Nrzu000m700fwT0Eu9T]D1&_*Z:Fr^M]Q)^Nr-;L-wIgKma5J00cCI]L_.QfBXo4^F]W%^M^WD00+Q714u+bE$4s$KmQT]^Ly.+fB/v80B4B?0gwOyOB?u_?lw$=^9_7g000AE000Q?KmI5P^MUa?^KSJs01fZ^84&-gr0Vbhhx^YLfCvBp5[X]*UH^^9^6&^O^M&m=0FM9v1egE,SC]^*^Nrws[~Uy:00W;VAMtQN]NMm00094Y^L6e,f&c&i=9+Qy^Nbvu^J(qB00Hm+1W+LmANmLY084,/"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P088

namespace DiskCovering.N24.Lower.B14.Leaf.P089
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn3k3iNA^4kIG(.!rW=Au750C][1MTrhBaxI~^NSBH2A~6FU-_zU)c@SA0B@KMZJ.Z27ys7*KxzOsxd0nDP!!4n0[GDSr2tPDQ6[c^ZAo-p2GElLN[P)a8z/]7$?p3m5szRLoCC680Nr3&16TuP.OLZ4iEv0aK@+Q*zyJh*zu@PL]XhUi]0IMcxR3w-CITP-z(jx~00-y)]]TEdA?,qA,[)lwe_I4n1V9CGi2%sNkO,Ct^HuFc]eS;7z5g=cgg?j4NCFH10$W4[5)c6r-s7E*0_v2x^Nl;?AOQp40IoaW2?au~4:1t]01*%Z0TCbxrZ=kv0H?o/0T18+cMuT(hYUmjfB/99[y:I@LINY,[~.[VyaWIz06+vs1OOz!042PH0U!^p=&EuNAOa!3[~pA%fB*l.1ONa)1RyQIs0n238]ODKff4[:7k~eM+ykH[^N0v3^MVaK00Y1O0R#X5A;5%Aq5uFO^K.P:^No//002+#1OlJ]Ks#@iaCiUA[h),gumAu5fB/9)03a)P=B@jC,~c1P?#1;+/sn-61AG7f!~g&Q?brsZ03re)^9~DK0RR9UFaQDouQ33E=emOo1px5:#6RG[L-y;wKqSBX2^z!=3V-9rB:(?+:Hq*j&@DnGcYpu;hyVpikN[G#H_C,n2*3aUz)5$!LJ.)zA^L/HMgRgtAOIo^00=fOA[g%NAprmZ^BwI=?#K3:1K.Du"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P089

namespace DiskCovering.N24.Lower.B14.Leaf.P090
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2S@MMEPZa]xj#AO__g;j/A69Yz2;U-ol6kO8Az7*T*Jm-cm&AT+/fnJ=)Bd,:J;*#/+/m-#U?4LAjl02M!AfY5+7BQ?jp6iY:bV60Rr#mZm[unaT+0Zo80Ks1;94JZJ@ivZ!kpc+sC5uF1Pf.eE~vdg;o00JQi00_SV5eW!=5fBg([2hhT5fA@W5dZ)HL@h;000=YO#2;sz4gKEv^Ih#c06+i#5I@I[-2-1ZfCvDR0U-2O@q(S6kbnRO000JmAS1L85;&sJJ[fQQ0U-3s1V$wQC[?9/@y8tI4,fzU5C8xH0096A01yEY^Ns3E^Nr.O001+-002k-AkT,0L-yqpKY&04p#T6J@z(a=5dfiwegf.O^A,PF0RRCXkN?;=6951IFaQ7n^Nq;4002q3000/kpWXxjf4l$xga7~l1ONnJ06-X0U-G3B0000s-#2SdL-y$se*pjk9smFSAP=in^NO!40Ed[^B7g]hzywGD[ThUt1NZ-[L.B$pFvI[;5&!s.AOH]n1LFV==Bjc]5C8!UKmoM=07L*H13!RB01yBGxB!3voq&QR^4.QZ0MIUf=Bj%w001uk]7;V?2mk:8fB+Bx2mk-4^NsB!0000U0RQ.Q&U#KT]C^J?8U6qN?Z)./4hR4LhyVxx"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P090

namespace DiskCovering.N24.Lower.B14.Leaf.P091
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c1R6[:oa]xj#5DiCQi9vv9BLE+7XVDWA1vmfn^InW:H2=fwKn6S=1qy(vC%FUE0Z~8(15?Ra?Z-WZu~Y-T9sgGVAk+Y2r2rWJp,iF!77FEJ2P9D~N&qo]fDBXv6%hh60I6cw9B/]49RPEnKs2BOBpdn@#52seXaDq:1B1W*^MVaL01yBF2ABW]B/7$K00ck&pYQ*i2fP3OZ,4*)fB*mhpnw0!AO8_600IC2.e&fo,:(n.U-qFB0.IxA2mk-8cmMzc15p3!^Ns1m^Nr.O0L8n%,hto%,_8unVo^&O6Z[N)00cxx]_KP_0ssOXpa3KwfCz^00wPOjkOx8lAZLI8q5vcyL-wH(d-kCf0000)0006?002YG2y;&yZ~zhT06#nWcYufhh/[8dL[iVq07yUt]eS;82tYyK2.yN20ssI2AOHXX5C8xOKlhyP06qaC1^T8-^NkHS00INw2%thB5AzWK000mH00AHg5gz_LOh8uvj;#bx5dH!X0003I00A)x01f^-2t,!?^KflE07w7,B!B.@JU];MKmY@p9l[(X004jhLI=$4%sfB=fBeJ&5C8!O5ZX[zS[Y9sbN~PZXaE5SFaQD(;^2Yf0dD]b]qO()gaG*m0000K^Nrs800W!.00-yCKqNo@6+jp"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P091

namespace DiskCovering.N24.Lower.B14.Leaf.P092
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu4R6[:oasX095Diygi9!HqBLE+7K0yqR4ln.q^3rL1Ish~s09gM:3t#[!YJfCgFa=Ll0@lKG3vhtcRsft_]z0k-X#Bty3-I(4k.0-L7y[)sm5M+?M6@5dfEq%P!T[~hfEgeH0MdYz4Oj+L049H63s;h50N9Fv,?c,;#wH-k]$SZ91VjJ,Fu*@nA:tqcAOZjc03-w1][dUg5P%4P5go~Z0wDhs,XH)V5C9+m03ZQg!3jzbC-wdsfB*o90FVF32:.^y@pF$JBENtC[QQKm008m,^NsBF^Ns8s0001Y006N700[OupaIwb0Bryk0/R$xBO(9*A]rn7,~a#u@y6W&5C8#(^NsAD04&G.0Ed781b@elH~.L%%s-:V0B;W)7zh9W]KNnP5CB0d00=8p+;W6XAHYEZAODuV00961PA~uh0ss&I00JN&^MDOJ03ZMXP5/NPPJj3R5CPl(0BR2qLErx]1Rwwa2miugAN@y$00clnb^8a5U-nT[=BjV*fQWDWA%Fmo2mk-8fB*mlKmY(B^M&zvN5CWh%xAy/1AqVj2w(sJPw=Z%gaiNse0%;Z#Rvy,][iPL;^g?.fCvBpZh!y~Ebtsa2atcyAPY!90DXAwf&bGn05tFZ^Ns7I0001A00002hyboG4*3881yBX"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P092

namespace DiskCovering.N24.Lower.B14.Leaf.P093
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p)+t9~u%1G(-mJV*p^@kONj$@IYRlXsoaS5JwadfEf_1zy5;cSI@~7G:Cctnh*&.BQ?jp(_1zi05JvsF&rQgR0T/?as-3#5[YX(S*YCvlVzsEwVI7K98:]^lmKF&fKaFgDS$=3fnjhC3](S6KtW%CxFj3&lFYL#A?rdGzyL#@hzO5/0SOR*n6beT1Hb710Dr&!2mk-C006;kzH-6G^NV@~^Nn9R00;ux03y$L0760l0b9?O5gz~mst?DFfBpl%00abo13X9oD1ZO_vBCiX,^+9803ZS([ThbRXS=IZAOHXW.RSneL@h#ZR6qax^NDo3002MR/H27~+XN9Q8UHb4-uXaJ000P%0DwpU2#A0H2uJ@[](t_g[5*uPgMa[3kN?M(m-eBT2KUZa^Nr_dzyJS%2y(YS4kicy2mpi,006iF^Nr.vfCz]G0ECbL2N#F]5C8p$fB*k-000PcA?-,C=9y/W=1z84!axKONB]r+hkyVGfB*o9uOSfV073!_1RxRsLLwjl4i*3aS?xk6NB]r;cz@Uy413@$$N)e9^KtDw06-(gECc[m=e&aT0U,eo6CU]hH~(+^KmY)LaH7BnU,#&U^IPpa0HfdZL/a4bfK&fD=&OW$^M3ov^HN7E0Pko200fNx,SPjN03ZM([TyWRWBdRA5CH%H"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P093

namespace DiskCovering.N24.Lower.B14.Leaf.P094
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn2;PKKA][bFHAO=taDre[0N=8m[+iy&FwD3B[IP,pH2[_5fDIS@0j:_RHQ*MIfDH$K0k7l+a!;(Rbpg3R4FUd.?8w6&kN^1[26+G)*3]D9Ab#A~fF24Q0qp;lHb4fn05SbQG(c4*$?p[VfDbSVH~9cHXPIzF[Dhk+,S7#306*XE5P(1c5Fh]lA?,pJz5oH.yXFJs^9_5;kAMICkbnRHXaIMLz5w_X1OP-PzywGD0f2.61V7?b=A.$000aO4^Nrq^000C300ck)5g)(+005ADJ)7S+5C8x8001E]000pl^NY^,xBxsIdcqsu0SEv9000O[0uXzM?xysjKwv(9=DP-.=DU&XChrgb^EG8W5CDI44$uG+1VBaz^A34HAOP3=A?,pXq5uE==eu(S[+x&b00aBq)nEhw]]#?m03ZS&1O3t.AOIi$0TuuNA^L.$A?,p2pZ!!LL@+y2h/:3L0Du4ZSO5tCfB*.Z0059??Zs_M,~c1vL-x/ufB/Mm0EdtWZ-$]0fWSlq?Z%Ud,~YMazyJPU0000#yaXg5f5Wc:Yk&ZV06+u;:yQ8dAOHd^001N)A^MhV@a5K;^IhpX06@QudccH49%3LP^9_G2?8gVJ03Y4^ZxH^h0LVfu0C("⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P094

namespace DiskCovering.N24.Lower.B14.Leaf.P095
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2S@L@-GYVgO/AkPTK~Z-5yYCWinYnGcdBKnAb:2aEri4R[%eujB=R1Iy3:&^lK9^Bz;?0$BhWBa]gx9YBgu1%Q9)X+VZBNB_edl![zJT&z;nUL~Tzvh)B4pbshl0kQx!WB@IA09e4n5^9HV0ztn_8-d-4Gympz^LmXu01yBF[w##CKp+4AVgLXl6alCI1ONa2KmY&)03tBJ5C=?+0SEv55P$#(A^nZaB0;YF]~[ba0ssI(pa29QLOT$hA^e0U^6l+B0Ur:L5)lyq^NJlj00]s8gpdFLhzI_(hyVbH#3#S~kAwh62mp^X^NqGE004)7h)93]D~E[HZU6ux$N&k5fB**ne*p,HfB*n?^NsB]0000j@!x*tQU95Te%kN=1Hb=4AU&V_l7Il89ld_600evf07w7;00I!e03sv+0y01VBp=IFY9Igp1.7y#!Vmxehll@OfA=Hh00)1@0RRAi004LYLNm#P2tocRY(M_20vja^2(ADCBe(zn^6l#22:1Nw01?,o=Bqd!2mk%O00JTZ5l4T]0001hA?!#7^DFH.o,M%+5&-kYKq3GF0000UA?,9~/l=.][~T,M,~a!!005QW2~R%_]r~fT2t)t@0$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P095

namespace DiskCovering.N24.Lower.B14.Leaf.P096
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TyJ?L@]MZQUG#9kOfCz@=qDvt_p=i^LBo0^44jqX=D$WFa=^k]YL-!2ABff?8j1.)KdUxX=D#jFa?KlMW6?zhF_X[0bnFO2]0#&lSw9%4LVsUk?n4V*aJ!dG:[&kfHZx83s;h80N7H1,?:AH)=8vU003TL7a#xt?S_TAU-rW;^K=l9^Npo9zyD+3001^-^MDOJ]a=xG5f1,]yZ[q90000#0015$f9xOt^F7T_00aN.073vD^NjO6002M#O~e2I^L]N:]=@3VoA3YsJOBU^^M,8=0FVF;e,Iz/AVMMn^NsBw5BM]~Q@ueb^Ns4n00F1_]eA!]0UrO45)c6Z^M)Nf7g7KJ@8.)a=IU^m-otxNhyVOd35ZAdLMsRWzvut]001_l1?@8Q2t)J01&9C%06+vnVgqzQfB%R:02+V)00ao+=&E!#U-qLi5C8_PfeiovKmY&W6%YQvaJjC4L-wH*A?$%d]Llh^00#g6^G?kU-eYs[UH_XRf7Sp3Fh]=U4FW&@hJXqnw*q[XL_CU11jGXTzyG)Z5di[n0093G1w!xt5D+VX1xjH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P096

namespace DiskCovering.N24.Lower.B14.Leaf.P097
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~u=9L@-PbV*oNm5Divl$wYu;QGgG(02+%[^LD)DUSJAu05[A#fuR6$9x;zo:j0UsU.ynB0,g]WB:+g6;m%b)JiruzA+LaNWkn;bDdok5Py,480J2~Tho_gY0fhhuS&$^y/mAOqe,H,)M3w_D1QTeK920y51W*6~H~=hN[TxKF0S*8Er7!:i^MCC+03aj#=%_&nBj5l3dEfv5A@4#+1??tO^C~So^MxH700Z~[l7esm00e*k2:/5[^NDP.00H0s1IvH@]Gb2-AR-6GfJguu^Nq.nhz[x~)JyGw00y7[^Ns4I000QPKmI5H^C^5,^NQUo^Np-#002Axi7fO0^Ng[Q0Cs.WB2x$e00=8o^9^]^003wJ^8W2z0Du4gS=,^^2!H.~^MQ3dKmZ&400aMs2S9)Thxv#A^FMAqC~zou002Y&00ck-^NrqoAS7e^JOBUYUElxz^Nr:/fBzy=28aO&5CRbZ=96,/0FVf$CI8p_001_s00/+;@W!Lw]1*3r*Z/?RgajM?03,jvi=.yUfB*n50w4t5Bmo2hzw!bC03ZMZUH]=hArb+c0U#j?69AC[fA-@Y0.-7J03X0YBmjT@%m4rY^MUQq^MN27000B~2]qs3uk!!?]s-f05C9S103,kn0Ug"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P097

namespace DiskCovering.N24.Lower.B14.Leaf.P098
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~KV]L]lara]xj#5CunI=jXBalwbqxNPQw!0Aqju1~:myQg[)0]~*%.10/u]xj+~wf20_!i7*8qPyvd808/0X2H+x,.?ZRJqR0y-BgFFo*z[Ql0LBk.Suh1Y04e$aq/1m1Kny4V0g8Z-V@+C)-0c/m%K^~a2=?=Y001Ha00LqX0B3bz6aWB#KmY&#zx%)100=AKsz3dRzyCe^zyJTA^Ns62h/6SG0/R#W-vfPdA:aEMf6gEPAOOGj2%,Q&(EbAuAOHXYfB+DO002TP1m5tHL[1Ftgj*1Y^Ns9e^K05W00f2KghE6BL@[1p^3Cl-3.v,J*dPD?4.G-$KmbW%L@!Ea;wkMs001BEBeeh?1RvmHAOHXY00aOM06+pF&-&]#2;Brh1b@etH~-]M00KSz3IGCNKL7v#694@B02Uzt-Di87#6SQ4000e(002dx0Bt_(0RVuQfB2XH]]R2_@q+fYpa1^c0RjK[Zu^W3cmM!31OMVz^M^cG00060]#ftwll-H[07w7!AOKuI4p9IBN&5p302__HoPaEp^1q3E0J2_,8~?^e]/=,@hye$G1RwwlzyN9:sDJf-Ly^,Rh/2b;$N&I]fB*=95COmS8ZZC;]@gew0wO~1m.M7202a"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P098

namespace DiskCovering.N24.Lower.B14.Leaf.P099
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~ut^G(#pLa]xj@kPTO0,z63ST1Egq^H%Rw^A:7T:HskgV*pYwU.!Za0Zsq:-($I(pbnG)AP4=D0O:FV0h9rX$$%,4fMi$%0Z#_FbATpHe~=Ja0is^E5Z+u,6@pf_1vCK0[T$ulsH?_fGzR3r05MP!3~U1p[T)aViHJxynMQ~)2Jip:8?8bnAo2kb00cyi1i&DKZ~s65]sIsXfB*n*0uYVRh/:q:59ojZ1~b2tVjD?T073u!]zL!(1ONboKmZ6p[:a1]0Dy/-m-cBBfB/91]wM$m1b@ekOTYjC03,kL0zd*F^NqVa03+]z[9H)&,~TiJ,~+=zKfuHW!o7Eh18E/t2tWUX@.#TKFhGpdssG//01*%P00aTBEkFQ7w_1cu0TBR%L@iw/oB#wsH~-@tw_1cyS?xk5^NsB[^Njv;9]z$400962^8M?iS3keML4+a#0000W21~!7]r~VV001BZc)kEYyZ[?azoCyM[M:_N]$c(900)2nE5LvNAoBnL^M3t;d-0MI1H/FX5C9SY*dYl-0Eh?W2!Kcch/@my5hwrv.NyEycmH;,@wpbu[J=2I]$T(A5Z_N5]muXYhj^Ex03skKi1*$g0C)fZ,~a+70SEv6AOHt^0ulfO]o()se_9Pw0wN$MXnXn~cZ8w.,FN?Of5;Yjh/2eGC-$L_fB*bKzyJUQ1ocU"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P099

namespace DiskCovering.N24.Lower.B14.Leaf.P100
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s8Ws,/L@-DTQvf4WkPTO7=RVQynP3C$#C-)?0775.@x%a,7xe%b$TI*?XuuTz05QM*NdQ8+W&ovifGPjvOi&5Q6arF!0F0m#l1F@l0F0Od7xDlNlxL][.uOQ65kgcHCcXeM05a(SWWW=p04nGKr2xRVpbI7d8~A^1m@)oJ,S85u]=;%s^L1:y002Ax#3Td&;!U+XzG#0/]r~$rAOHX#f1lp8[N92(NB^7p0003FfQNg:bcg=]2mk.ofB+DH[:aQjKsO=4tpI350w9P0uz&ynZ,4*yFaQ7&01E&H^NfjJ000jE2mp+L00=YAhx~]D0N4Nk001F+^MCDpdg1?75hnfbKl/ayLe!uQ^M,M:8jt+b0F=7b&-SuIU-W$y5D?dq0wn+e+&_-TAR!R]^Nrs-000mFfGHP%^Ns9uzyJUFZ,4+Z0~ivRa)ABtXaE2JPyhe]^NsB~00RI3022@A03i@&L-!IB;?pmS5&wY?zvln_0FZzKAV;B[1WBF,hyV!)fB/wy^NsBz^NKff00-mGFMt4$2mk,^000065EuH01qcX$[~)B%LI40CWC3O%^9?k~0FM9v$B+mBX?4OS"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P100

namespace DiskCovering.N24.Lower.B14.Leaf.P101
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~l,8Lqj7Xa]y9B2nI)1-!&U&RiFdy!aXtJfDp(46yN]IG$1s.en18A$WNdUFaMMTATfX[kuU]3Py^W.DFfVt0m1oz6~Ii&Sg2DefGHBe$O4xr08,?*NT3E3Gyugw09h~v59k3(0%lMSFpzKbuQ1_XM1TS!,~Q^XF#rG[5C91P009ug07U/*27mw%^NqVa003^Q00@6h8:k3;KmsHH@ym9iga7~o2q0U)fD1^3z.K_t=BkVvAOJ4?1Zn?PTR-DRfB*l;0001p[~U^Z2!M_2KjMG=06+i-oB#lX5C8xF7$71600IC403ZJ%]&cP&033tA0sA2Ur]DkpfAT~H^9k(id-kCQ1ONa4[Ur:wpdbR*YzP1P6Hp)k8~5Y=&-S4c0w4n;9Do1,ZvX%Q]&WBaL~sB9e~178^KI:A06+*o6aa((pWTE5^KxyJ0v,PmBp;C+005u:1aj~I6F:j_+5iGT0U,eb^DP8S0S?EFL8brzpdbJM,~I:#8Mpvh7$5)xi2z0_=BV,Q[~)B%2mo+j;GOL_0000I00IDzM_PYO^KI,T2KWE[KtKQh]KP-800aPs07wEr2LJQ[001BX0SF6q0Dy:pAO45]00F/7@yD+IasU7Sd-k0Va9IE[Km,C$0C0"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P101

namespace DiskCovering.N24.Lower.B14.Leaf.P102
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~u%5R8u1&VgOP?5CunYk-eciS?z%Z]DT%LSUdWRe-[u-^LR~1]Y(LC=qjE_]UYcB7mNX86+jw57y]A&0c5_=1,L*en*dHQ0MYve4#z]J5MDkWj)x.F0?.N#fB:h?0I:liB@IY!l:juL*aKDpX&;m8NH@NYcww1]0spBp000~R5O=Ff0SEv91^S!h01;6d2u%P0L_&m32^xe]zyiD8004,Oc=Tc+01Svh=xTB88Xy1v^Ns6103-$20zx7n^Nr&;000etAN~O#fB-$kfA^oHLLdMQ@=Id10RRyP00r:;3GjdcFn^F7^E@/[002l6KmQCs00JNa24Vmto4?17FCYKh^MQRl^C%5F0M7saTWA0PRKNfLKm=1&002$.hz3Roq5c2.n1lcU,~a#r000P1fC3l*]@Fq*^N0,@001^;03,weBfrc*00-mf0DuHQf&&Zy01iKZ]3rkj2mk:8fB+BxzyN94fC#()07w7-]D1%m2mk.ofB*-p,~IpHfPe%_VXT+.AO8dvNNxY%fB*/9004*xV2I3?5fTsoAPEov]@p;+kbsDH0GWUQ]~!PWEusJa0t5e3TmS=o0st+-)BHdHAprsa&zAq,]_dq[00JT)um[#z0e"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P102

namespace DiskCovering.N24.Lower.B14.Leaf.P103
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8WIl*L@-GYVgO/B&.#g$eo8z5saOE_U(yUz=(gF:[IrLVGXPruU.()j0buXuk3b!az!pFB0i*%gEg%5YOagI$gaM!#1mgf(15ih:.?Z;y.v-.WQAt4!5CySeU-:^I!~oJOfEgeH0MdYz4Oj+LfD/Dp,@!x5hGrok4.yay00=;NfJguUh/2f)m-ea~^NUeT001H(KmR=ehCl#5AOHXV=Bjb+Kmr!x07L))]lEYO0dN2R03,kaE5F1501?NQKY#mh1V8[)CLl1t^E7Qb01yBNpaBVhz#-$r0U!VWA?,wDU-rc@^NntPhy*34^2O~$1b]:x^K1D$?psuy2:1MVkN?k(^NMXe00.BNgmC_:hL]L^fB/X9fB*oH0FVF3^L^vkB;15cmKY!a03sdm^NBYc000B~:^OvuhcUne^NpU]fB,GOhzW0i07nOy005HoAODbm0096IZ!iH858xn)7Qi_700bd1000O8/@tGa5P%2o1ONa2KmY&)^NiyB]s-q3ya0p$fe3?!5P*mOk9:dt00-m934j0=,~wIVeE--7cmN3Z^M3WP000sH05vZF5P%FZ5dRSWumAu62fOG00jt0OFaiJo^ABynhx8)X"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P103

namespace DiskCovering.N24.Lower.B14.Leaf.P104
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw9v2S?L@-GYVgPbQ%I#NB+)6+IrW?oN(5@5WaR4_9TmC@X^M[-u^1.z./70;skO83YYpFmX^H#Y%1o40?OCS;SasecOu~4W46iWqi%%_jdEcgJ&/mBwne]cX(373R_0g=([07GQ_,toWy03qNZ0zcg%Bp;C+BeGxslVAVV,^@#=03ZM(h5!OUAOHXWzyJH!000Ds@8.*JSU:-&fdBvi4,fzmL-i7_0C)TZ5C8_O00)2Y2-Z1MAqV)Ou:b%O.p68](h/B$0TB/WfBO&sKm:e307yhc^Nrd7quw^F^NrqN-E#XKk@i9+0000Df5boMo[3*]^Nrm+001NZ09sxE^NYGI02c56Kjb@B[M:_~=Bf@dLLdMi^BJo/[tR]T0Dt~J2tWh;06Rbc021&3xPSk#0FD4g00JNI00-wM34j0y"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G09.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P104

namespace DiskCovering.N24.Lower.B14.Leaf.P105
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9~~MIQ&b[$0]_xbU.X50%IC:J-Q&mE6pxSr0ht#S$gHfWLI,dZjvxuC9RM2yfF?^s-8~:jC/6%5mlVJo=:N[v0pIWl$N*pe0008V2f;xs1kK0*000&s=BBu]ColiN7Vzvq3$g&f0IWcO4;h2ZJjenBhadvi2LVhS,_rsd?N0xN(gpnGoPZlYWDDo,)Cbyr2#,J=9&jweKS%(9zny;13~2U1;157@9zVZ=]rD&Vg29LYJnNZ;,+%*B0006P03c&%6fH&YfB?#%0C0SQXMg^#FaRK9AOHSSEr0.77/Qq9]_/oO^Bv@o[q[5I&M?P~+VT(ocYpu=0003/AOHm200Btg0t]aOJ]T;jUH_RG00=,72!$nh03zpE09Jqa?~xLoHl!c@H2;wzG5[PN[QPveL5K$i;PmXg00BS$00g@hKk:i,07k%w1:XPw1~1S647LLT5HSMW7Xqjd005C31Q=0Gd~YNCAVA0azvTD-)*u0&000KRd-k~l[~(/gldu@6]dfQj$UrxWz5omQz(fSU2!Ks500fQ#AjRJR@H%#0004jg^J1wy]@+R?4X+?o@1*vgKj44/U-zRK[T#yG8v$YeAAkV?5s-B.QSbo~]v.*F03aY?9s[mf4_k##7/Vy_3IGHM#7l]+3](1hs6YGy09pb804u,%06)Nl-2@8N9]:OU1Of&-.53-#f4%;%06.M5F##-J00dF600K*Zgi4(701.O+e!DyXcl,hjVgdcS++WZTAwA#UwiXBg9]2zV!X?Lj,~a##2mkj~Z~y?%^Nqyh01Nns[=EliAjY?=90vcu0R^ud^KSt.0wP2I5CrLd^ES.0?6:xv:/8_/0S.r#0xho~:37_$,^G+%egFU:n(uje005/]00Fmv^Nn2m2pHFgdvtUFAV9.e^DeCXDZT(,000_]ga7NmzyLqMfLVXbzyJj+5C9Cbz#zr1KpW1#]s9Ic]~rbx,^z=AkN5xhp1/Ts3[kiu0C)fd5MlrT(fn[lfP):qZjJSS[~(:8Z_gvo?=xb~0TB[(001u!,60x(,~dGb0t^ou!T.aE04FY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P105

namespace DiskCovering.N24.Lower.B14.Leaf.P106
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;GRyAs!kLLsljt0]~Mq-0Hri8R[5%0LMQc;;4466h8nE0fQsZp=/&hAOM9P1?=7WU(Ox:^HJ(t0Pp,SKp3AOKfi*kKV%E%Apilc0w6pa7UTc[GKG)/evknH2MYi_(m+l;0KR(wKnPFyfAoC7pkeudkOTvAzyKkQfGn?7$QB4;9RY(LuMdbjNHqW,XNQqsp8z)k2sMBJ00-N==BkP95Fl#(?dHag07e0C0suwO,~fq$#0Q7f2&8^k#.zd~P!IqBZ~%b/8t*ND000OGJOBj%^EGF~^NrR+006YZ^Lc=I0XT$1]&WBU1XvgU6yN]/$Gv7iUH~Ej1ONZ($Upx*fB*t3K=bjifC_*N1P_nQ?zZ,xU*co[U;!jb,~s;GKtKMcKmYU4fB+)A5C5lk=B-q:$iD$i/kNdk5C0GV04Kf-^Ns2p]r~@s^I9z:0T/+k000XB^NoD[05lLkYl4S:#RLE7Q+xrx2!Hed0Na3o[~kcG155w_1AqVkQ~[&8^MUO/OMrj:67#;SV*bs([~U!y0004]A@2U(1%y?8ytqUJ#zFu8UGMeb00jyn^An9c4Ri(]z-pZp5NZGc^N1_B008gb04*B:]G,4C3dmRgi+_(Cj08XWz.:ZV@y7Q/[TzhvU*I6uf79iM=BjfB0Ess*gm.NYpoYZ+UjP7zP5%Ic8jzuC0dN2aAk+W/^M.V)AOGL~Kw35i1xLU]/lG!rPxXKQegFUf7x#Ps*a5GAa0mz*)ChP17~kL?2EXIr]OSJz00aO4AZqXc=]iyU,tRB*^N8J106!o906Y2M8pHpD31^ce#w;RC+5!LnmH+;(6c7O38lhqvQg8SKK,2]bKns8X8nIwN/O?;8KwJBF8ppr]oA;9:02l-@Jp2WKAVAar6adTs0006&!T.D=z5ZWf0F/&"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P106

namespace DiskCovering.N24.Lower.B14.Leaf.P107
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Izm#9vTu5Q&b_%WB=ZXpa(,[Ux]hM3T9F%1HB4B01$tu$f60)Q7ZzQN[Sg:hyos#7K(+UG,6RJ8ERVKoOk:Jhw/cw02#0U]y)+H1HbWqfHA&6FPvXETSx4!gJ;hi009?u0S^Hj0V6)hLH:]dpc5MaUp-@n2ygiS^NS69x_pG;z:^K:AOHe$%qt%E@dpmCAO-JkKlk^k!~su8aeVIi9[d,5(TEE=@wXwK3kDzqkCHAiF#q_]fP)^4kN$uE3.wzi3TTUfyZ[@Yfd~K7[~(:Pg?Tn5AK)OwL]WeYmH+;%V!]9PE5G1h000T##6Ri40t^nE^MUO)03c)k-m[m87=P19]_d1i1WS)kLkmCvi)aWyiEsb@x&R-qY*0W40006+)Iud*000P?00dLOhyUk5002dS^Nl+!01f-F]XPP~Z-$[~.?2EvSO90-!~h=vpa0=1KY#!W01X!XfI~fg0E$1TT#Il3z6Ia@0G.FT16_^C0eA2K,2hiS^NS5T05/c+@:O/8QD8y-Q=]iOe~JhIe?HQz,~kaNe:;yh02lxR^AGOC000S_5CEh+5gz]n0g(UW1ONcI+m)3PEB^_=yS/-O=8kdg%^HMB4Ti)70KI;!ufSJ)[~j1&^HJ;b0FVE@16%*#A-0hdKmSNW^MaK-^N8&[0e^2i7l1c7U-uyset;4#Gyotvuh)PB,~a+hWFj.[zyYb72#A-Wh/(P3BFNYviar1$CqMv!1&Bzs.oo~t?AQjK1Hb;Y01e*#0t]V%dRW2!03t2;2!^.v1~1?T)j$3L00jU4ANBA620!9NCV&M35HSMW5ETF=fPsk~619iG[~nO~0s*K$,~a$9[~iJ!0Dysucm/;K^Na6D9sBG5DnIw$Z~%Y]0w4cL000D7^Nn[8zyTNq2$wtiBuaN#6kY%T,hu!C3LXFgAOX!:0bT;"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P107

namespace DiskCovering.N24.Lower.B14.Leaf.P108
open Exact.Certificate.CompactStream
def code : Payload := ⟨181, "0RdA(2Ll1M9T?f2LqsAW0]_xr1*t.oNOU0yM;eNpaG_El5Q#z_%~9Y4]]fOZ3U~Zp4i_%K]_6xxb=Bjx0Kb3$fExZl:VKpt=BA14Ki^P#WKH;M3M2i/r~o+#K))-kBmj&40/t1PToMg]NaN+;zyJUSe*geC01=yCfPjIvfB?s(iUI=-ZU6uO:~Ihu17H9TlwbgXAPxVIkMaJp&))zB^NkHV04cr-00a%b0sa0u-6eZR]]aTy^3Ccy00dw3]]Vw*fdFtiPp.#*]bV2W5AYCeZ@)4$=BV--1=3+S&-SD9!2JOR9QhRhMF0K&F8__lK:z:z4*&p9^M4&NEC0m.04M-e2mlHH28aFt^IhCL6aW7(7ytS~zyJk65C8xD[~U&40B3*~34kr&4jh"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G10.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P108

namespace DiskCovering.N24.Lower.B14.Leaf.P109
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~uz~MMEPZa]yvAAO_ZP0DZib1bC]9cmGCu[iuccfDB9j705suPyvkq0ZVcN(^^xs0aNw:]suQt]tEXAWkn;sf[@Gr$CSVn5J2bv05F&XC-?9+0Rcb,L^6k(76W3S0Eo~7ASwhUivVFjAPP@cEC~kwDD%:0^MCGk0w4eb3IG5;6aN4J0RR92kbqxM^K^V*L.9hP00X!T]zQZTlT1JV01?,g]~,Yp=BjG?000vZ^NSu$KqX*,?*]gs^M[#q003^O06-@l3+YS1AQ2J_[~pG(d-kCWfB*mofB*cD^Me#z^9_4n000bs$UtHM00b8]7Suoh0Ed74]]R2z00e?3qE]GzyZ[z%gZuyg5C8xMyo3Nc00-nv](4$~^CmR/008~(0FV&;5YiA3P!ItCJ?%81fBfJe5C8A)AOIc!02)F70yh8v^Ed52UH^ZdA?-#F02$yWfW$xm-f;^b5CCX?^NsB^00008000J%001H1^M-LH^Ih#c]]$c30C)fYkr4m=PU,*w5fAuE2mtT?e_ISppa1]?yZ[@F00008h//^72mtT?et;Jo,v9spAOHX%AOHa,A?*^n0OX(G1)%=]@/EreXCQa~5C8xGAR-0E0C#[(?Z,Zz&-S4bU-qFDcYpu-1ONa/2:.[hzrX+U2tWV.#Q*:z58~Co0X"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P109

namespace DiskCovering.N24.Lower.B14.Leaf.P110
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?V~LqsDYV*pY$2m(fCx5c17ETe!A%!kz+05KQ-,XQ/Q1xMHbHy]l@Mr-6YrvYQ2Kn5/V3[fWV6#,I!/:ez-nJ=(:q^s?s;N*~rrU1s8(tr$M4ldOIN&qoXz$jD$6u/[Mz@7Rn1_Xuj3IYMJkZ-He,zMVV2:?mjANq&=00H0l03ZPn000R9009vpAQ/)60uC@&2=n7hQ2+oSKmt4e01@Yo0ww;eGGG7zC0,&x001NczvO=F?S_T=03to#F./5:+Cm~g5fLCI03,n+A:Z-KLINNH^N0-P00e)306c?MAb.b:Jp/#%1ONaC004j@ao@pC0CRu(0Ehnow_/1$hXDwH0$:r#H~yjkKmddU]eTAy7Q6rd^L@4(0095*#eo0,r*)YCLKP4a03p5706+jBzyJCG001yQ@kVzZhzJ*d^EK=_i0_U4]^#?e]ulTE0p9/rk[Mp=?bipM009sYH~wXD![uJ@^NZ~_ArKC#f8f[z9mD@xc/!L$^40A-0RR90d4K;b1VBUs004l9@8.C)]qO&n@&:k=Gk?d8NB]r-hk?)z0zdHkYaZYLWFQe$gqGv^hyVbXfB*=I^NsBR0001w2!Kfd0U:yR^H%Ll0D%Ypw~&AUBtiic003GZ0SI&e0ug8c008g);^4,Z5iNk405TAf10fLrpZ[z*L@$CSBD+KY.NyEyKmZ7X004+UfB*mF^Ns9$2*"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P110

namespace DiskCovering.N24.Lower.B14.Leaf.P111
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9~u%5L@-GYa]xj@5D7.C2tfcytpFcy]y[Kj1dR26MgY1H]!##DlK=.Iz!!Xg[B(yYOaX8g0@1xk*aeT66+d7N+.-X89.Tv;genXHB;$r[guoXdGf)F#)&SbTxM4sAKnB7A2Q~n1+.*.3Xc*,H4gP;S./^uz5eQ9_Nq.2A$V5OufCvx&0D%Ai2nYYjfPesqAS1YdL@^0O[osVLcfPV90ssJO^NsBy0000t01*zr000sY5)layArTM&^N8&[00zH*0y^IuCE;.NApijZ002TE00bf-n25xn00=uu0l0twTp$7.5C9MX1b@e*iGTnAm-e9(2mk-CAO8k-00IC4]NMlr1[v1upo9Pb=F4&V02;jf1VREN1V8*hKm:#U]D1:#^N5vu00_1VAie/+Pyhh^089V*ARqrA0ssOefB=n[]H14qhyW!2AOHXV00001!~jNejOszFp&tMK5J&(4egFUf^AGO!/KvA!1b/[3c;bXi000031ONZz000C%Kmim4^5gA3zyI=Z00061KmtSnOuR4.0095^0CD(uIRF5F9sl3_^MWl[0095=1b7etoz[L@2o,3C0000901y![hy+mpfQWzq8-Af1!eRg*,v9skfB/B401ycn0RbODfJFcR)qns92n5~V5D=;P0&)NVBWuV60ssIY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P111

namespace DiskCovering.N24.Lower.B14.Leaf.P112
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?L@-GYa]yvAkPSyrw~1H/DV2Z?[Hb^5.?ZPuiQn=H=&M2Q3X_k2EkIDH0_ww*.$$Q5gaB#)3HksrfLN*m0__tM$N2%E5FIE0DwPUliD.A@i~u.zpc+sC5u5-GmcXcp4p-;BodDy202t?4(5eBYMj-?Igwj32001BV0zLoz0zv/+^Ns9W03aei[~9W:j@EtU]2u=P@&:e:1AqVjL-wH)]189:0RQ,t5C9MW03[qb6TnyiAOau%0000Q07L)-^Ns9$00030003bC0R*oA3IGBi]qYb0LI40P0uTU*h/0WYhyZ]H0Js16cLbyWm].WPNPqwchyVcq07Jj;0z;1?L@h!lL-wH)ga8Ca002aT]NMh:.NyY5=&Et,00[sMM6W:rclvM#^MUO=rg#7U:%-?]0U!u,=&OP4^Mvg;003Bb1OO[]hll@GfB*mhd-&lHKtupU^3Cl81[qH5?dSHMc%X/lOadP84;F+:001EYtcXS:07OK8-Qqt@RIYD)5eNV*j@;owJO3a400IC4^DXT@Scp6SLLv^V01jc[007@kN5B7Y07w7-ArQWlA^em_eBuBCq]If8C!OFY00o/;5Bb0V08oGq#]d8TZ~y/Q5C8xU0096X05JfO031"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P112

namespace DiskCovering.N24.Lower.B14.Leaf.P113
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9up4.L@-GYa]y8@a1BRb,z5kDFDw8)6X*d90h7Pxzvz#Mq*;$mW&osrfGNNJ0Mr4AlK=i)0JyLT1wSASjsTf3]D9ODqw=e$FX~JI*-#,oCIF.5.)t7YlqsPN0LB#*5C$x;0_22sVxS~Y*ajK?O#Z+aU.?@KlvDsyfEbVlW)cnjQPbpLAOQgg01y!nhzP^301$@OfJlG.[+xwD07M(#,jo0c2mhFe0000H0T2I;0RRC200D3S3cdj(07aGnfBrxK00ck)^3m,;27mwm;EnA(Ti?ZtoB#v@007@rKmY&zfB*mb00003fB*vsfB*.*fCBgc1o!^zC-&i!0T2.r00JTmfBfJ83w!@e^NlS$7]~wrL%-w4KmY?)006)O0pI=IpWs3O1ONa5-)DPZA^L/iBmeRMKms5F3[zhZ*ni/GKtgZ,5kLS0Bme*aKmY&&AOHXo],6I^03rYn^Nrs-001CC4eA6S5O=%X5C9MX00IB[Bj5kfBp;6)01HY01V8:h002Y)00qDR!2#rv+ydYKZ~Wi;00IyYI011[^Na3D02t2y^NsAx0009AKmZ~T._.&*zyG&;fMQ,di$nj+e1HFM2mlCYfB/vH&jEz[OfY_V^5uD5&-F^qfB+AF00961]s0:oyG%d,01*I^031"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P113

namespace DiskCovering.N24.Lower.B14.Leaf.P114
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9uf[.L@]MZV*pY#kOf9n+sbGH#aMs[!gzop0pSP$^I9~,x&Ss8aF3t[asbo/JzxWKxC;Cp0BrC6*nEIAP!,4kkQ#ud.N$1b)Wql=AW/YqF)b,2PzK#K0kVL0OrRT(0U7oInZP;HPz__v1pWXvkZ-ieJuHI25D0)P0EB/52#E*)3Xp&RqpuJF=A.;35%2$yF#rJo002+%AO8XX03pO8eBuBi,T&B!^F3[i5Rv=v5e=+mk?m6@?8pYL01*HX000sY5&!uRAOH]m^MdU/015xUB^HECL?cQ=zyJUM4LZ*H00I&K03sv+0un#~1fD.uBZL3^LI3~a002As2lxNf2mk-9kcmNoW3i[o^Nn:q00961M]n:EyZ[@I]]#WB:LMZk0DrsxJcIxMga7~l1ONZv9]!ZQ^MP$g[=lk.004.UApr[2KqPjrL@h!lBme*eKm:pU07w8tApi+9rQ#p_fC~52]/fh80SEX0K=b1]e_V]z004*xkONk=000O.004,H^96OhASHMT00e]r00/_xkN?R^AOHXm0003H^NY)V;_!Oq0RRCZkN?T80uKNGh(H6a2!Dx;$N,55fC!lP02#mYMgSxL07u:60zdFrZ~tHb00961AP4st-0_#t00Hq3fOv%P4,pWU00Hw55P^:zTJ#VPk?k%f000i_00962^Ns9[0001/0$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P114

namespace DiskCovering.N24.Lower.B14.Leaf.P115
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M=L@]MZf&gMP&-wX,]8^@S%y0qrl:Jd80DAxZ4ITfruaFji-1,Yp0BL@U4SyiCl7Q=hs13:kGza/a%m*;65Cy0M8RP(JZ6/F+*J[yIpa,e20DC^:4Uhq;fDC@74G.McvVe4-U.1qo4gNq4-pAKr01ySA^BwIyF8__$;zl(5008md^M,N/^M3z3-2q/tA?-)XkN)5S0TJ%@hkyR;5AXl]5QqQ(pm:B:&D_rvS:5_G,W5-)t:7uYL@/r=^NY[4A?,-m00IIK03ad+[_=Q^e#d*icf.yWLEr!IAOGGU1O!Fo@xFqd%px#-0C#+c,~V@3Bme*,00I&K03sp)0umqq@TT?F[~T*D01gk]00:Ax01+4fP2Lay=DT6-;vMZf0RR9WumA!O^NsB-00003001Kd^KK7500yD^AOHXPKmY&&0stcv;t;xa;*IWG001^;s/xq%^I9:h000PshxbT-fB/91w)g,5]?&+3]N#B*01to10RRAi^NqDU004l02uKJ3kZ6Dar~m)_02jmo077B@L&!h;$Up!91ONnY.bXPX3-+NBm-e9(O7Q:;01Jo*F#r)S0058y01+Sn$;?aIfB*oH]zL)j1PAy3tO!Iv#RLRz=Bmta,~a*N^Nr=G000pGA[/h*0I4E"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P115

namespace DiskCovering.N24.Lower.B14.Leaf.P116
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M=L@-GYQUGE@&.$5[]7M[EXmA1cko/,X0BZmFc./d;X=AuKe-@mf4/#WWp;?xi]~*u,1hN1%M.?0XI)N0R1%Ut3X+VZBLI5,Xl![zJT&h$lt^g+uEV/*#XamZCfNX#bOn;l!fD0HH0#X2E-E,;XDIYH)0ulevA^L.)h5!H_AOH~%009vZ01*(90TCeq^MM]b!QcNm5O=FnLI3~=0ud2_01+V%YyYtTAOHCP000mHMiT%Mgg?X5L-yrY00cw+00ck-AOHiv[a(M,]%yVg0B[(95C8_O^KWfD07w7,e1HG^03sqD5QDxT5fA@$kpKe[0uT=XAprmZ0004R1VlnW07OJQ^Ng[P01=#E9]:5@6A/+V^Nrt3001HXA[&0~@+kI#Z~y=xfB*-pFK7S&GVlPz00F/MfB?t%y;@7-06qU51?yxce_:[!0EB/50SN#A6qo/A2#5fHhyVYH&3oVT5C8xEKmY&:0RRz%AOJNFKm=!508Btc?AQ+K]]j&I;)eY=5l]dC002S&00cxph(.&J^Li~i7/VLb^JjHD.;sLh^NrlN5k3FW001BW5C8x90000G00032hyud!!~g&9fB*o5000M&^NM_E0jHpU000t%XQ+4p^M^cHF#rKB0mH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P116

namespace DiskCovering.N24.Lower.B14.Leaf.P117
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WIl*L@]JUQUD_HPz6;Cd]Q6,R~P]M^Dp(z]UPzcrU0;uz!v!d?&9~:4KM^l.?Z;ysHOnYX=D#*Fa?KlMW6?*4qyvjz!pjSFp~m!i8PXF0Mn&X86X12y;[]J14#fT$OB8*0JVTLFb#z$2K:Ml=Ukum0008:0J#7F]aye701to1UH^id=BjS5,QWMe0000Rf&cO#$NgX8fB*,7004jh^NsBU^JbjG]-%sG15W;z^Nmlu004jgQ+R*;zzT/^VGsZL,__G*ZSVj8zyJUNuipRx1OMax00KY&3-aM#L[*-kH~?#s]^Ej60ssU*,~dDbfB*mf5C8#:AO5=m00F/806+jB^NjO60@s2i0@TkIAOHp+1Rx*(LIMB+00wK[pZdSN00AEV1b4sZ089V;^9_Hj2:.?u5dZ)o5C8%Z2Y:(105;DY^MY_517H8?0ES%vKmY^mfeavpKmY&W.]*ba1?=s5VjutjbNm1R^Nnpp0096J-xGX*5axIQ03rYY(E+*uull;IfQozn00KY&pAaFSm-dd+0DwW6Mh_PpL-uJ;NBjT&00004^Ne-30Pp]t"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P117

namespace DiskCovering.N24.Lower.B14.Leaf.P118
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~u%4L@-PbV*p^@5DiCm=/[!Fs/x/?05C.W%xCCAfGHRMzQ73i.N;S4jDQQ~z$R/50ZYI7k=5h]07#euKxhIb%mGRI8u$kbDk&%ePc1AffEZ8#1(N@$y+A~u3=89R%z,grKnhR,@.%THF.;kH0Y]vaL4SY%03iU0d-j+UNJIn#001,m^Jql8^K./M,~avh^NsBq0009!000r@00d9~]kQ,D^M(,n^6_[qM1.;@hyW0PpZnk2d-kOk,~bR7KmYwp1RuZu000Bv,=*PuiC99r^C^5%=BjGk^Njsl08/mj5#9YUqCemuH~-@t/l_o!@.]o25C9Sn001EX^KI/pz]Efyi.s#[JAeQ8@y7O=z5oCW00aO:1OM;rfBfJ8[[[b+=Bd[qAT&^=]uBTj0l+K&-s5]u03sjr-2.DEzyqQG87D*czkmP$Y5m]/)w_/x9smFTNB95y^Njvz00ICb7=z@[1pmt*00063f8c,n1V8[:Bme+@K!5,MfB$d$00AH&])hjt^J$zL^NZ~_^FggUsJ;&yS~G^P0049V00GDV01FlbfI5Hx00Y0^aEJ:-Apih:^Nqbd^NB4x03mPx1F#SfM0frO,~XHd[+xtppa1]$]_d1a00II?fB+Bx02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P118

namespace DiskCovering.N24.Lower.B14.Leaf.P119
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M=G(#gIa]y9AkPSy*,z5^QX+]7(@/nOZAOjo!0AhFl0HuG@6#pQ[C.7$G0J%UIAb+G9fr&5$0gwTTNq]MY[2nyI$=zdOz,Y1p6@pf_1UHtJ0Z)K2et-HCBq#t13IHh_pd;TO1]wfjX22NOkZ.;[*)JmC2!Mh]^NV#n01=B&0ssTy^NkKX^L!6EfKPw@PiX)Mga8CU0058t0EYj@@.#U@,~YG&^Ng[Khy,u]fQRrH]fGbn]5Su.2mp@NfC&Hq^A-?$Km4P?07Jjx1cU%U7:3jU2#Ejo59ojZ2Jd^0::vOGPyhe@aDV[a00ab&0RQ_i5C8_OfBb*^00.BOZ,D:?gTRCYfB*oHbm0)@00WNqF%gPD01*%V^B(Oy/Kui=002Ax5kLTdDgXCC001B)13&,D^Nr*=[~UzyfCCG?^FHm4]/=(u0Pp^*Vdww/03473^8M_b?_qlBq)*/ecmL*N09Nn3K)3(?KtMnM0we$t4*&GvJ,[3?KmY&$C;EkK0hvqwE4_?=0D!H)hzBSDxI4e50097:0003X6a_*2001HZ^KcDb]r~;T00065A?]#i]z/:h0t+Pn00RI35da8F^Nd^Q2tWV:L_4rdN5_v0!T.mwFPs6GfB*mfzyJTl000CF[Ty(y5D);1"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P119

namespace DiskCovering.N24.Lower.B14.Leaf.P120
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3IYUy9vTu4Lo*]Hg8*VgC.a(;+xZIsD=woz]zM/]@/n-.[2ZTP1i%)Hm-&GV09$^jdY_)_XaltX0croFYJfXTVE[2X0Xkp]0H7IG(*RrYK@1[.0?j5XSU@r+2w*z@0k8;Apa!5u0@lJ)zyhDpZ%hiRRRJqNz%tMS47LE)2;qb5=scnz^Ns0b000OV00e/60EhSx]D1%em-eBeclOT!2mk.&8]&WoAphebAOHd)cm99+^C^5:ApijHh+I$r0(bxM]$KzA+u!qp;kE5NL-w22zyJgU00RH~^Nr+C000C308EA8]lEe+0RR90?=sof1aIE^NB^=N^NX!K0099V0^fvR[Tzc4/703R0A9Pl^C@(W00sgQBmf2g^KL_^0O;8p^C[@Q=BjGU000pm01z+$,@Za7]=;($[?WqL=ZbOcg3tf]^NsB~000s[?Z([$;*IGlA?^A:paL+k,^~li1bhGCNI(EU^Np!E5D/dK01(mu5)c3Z9_oZl2/D*SkN?OHN+$R4m,tXXfB*Q101tmi0RRAi006i65Q$y=5D72!5fA@Y[2YX[Z~!0w1NXo~I6wdZNB]r+1s;g6^Nk(6][ddyKmY&,]&)ARfCt~wBme)f2:.]r0],s-,ykgj&Hw?K003@PE+@yHlmGBUyX7DG=eSzn4,pUV=d)7n0SzDk0RaFI"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P120

namespace DiskCovering.N24.Lower.B14.Leaf.P121
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x-/.G(#dDQvf7YkPSy;z9kp^W*h*0=Q.ivAOt6W#edMBNWZ86^B-LV^B,+xdH?xMbx8n1[C^Z6a$pL7pc51V1cd-Uhd;7J0Hq=S20$YwAOijnLYYRjEEUS7zy:5yJs.;n0+fITJpe427#9EqWWW=l5EwK87lea.f=R4FpaI;cAL0ND3-X~6fB*mlz#Z$rKm8KF002GT5#Rsb0zd!&/l71FAIJ!:^B(iw0RRF2kN@Y65C8xW00Q3e^NI1S&i]8m003[)F+c!7VgLPN[Tx+9pa5sT00008^Np#V00ANQHNZOn0lWY#0/xhK1Y[gJL@:gt:@7kj-otoKKm:dL]73)*^NsA+]xT4b0TCeo^Nc.[2mlCd5t=Jj5fA@3[49jRkN?Q65C9(#^MC$L0T2KX^Nr:@hrO[:L-wH8004Xb00-mC004.V0&==m^Ns9o0000#-sB&vZ~y/PxBvhCAKw5005bwp^DXfDlHd(P@z,]qUH_ERxb7eT4e$BU1W17y5.mffoM0eGt?fW:2nYYi0001q3Q4*60RQ+P000sI0wnbhL-wVYzyHWUc0d3F]]#d]&Hy972:$:7c;bXipnw1T06"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P121

namespace DiskCovering.N24.Lower.B14.Leaf.P122
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?V~L@-GYV*o,m5Divl=:4)GsNe(bi27ra1R=XtFaMe#fHMG6kO92hC+Gw(^EdCH48Rn,fGHm!B2Wa0pQHwWa6G?ia1%0srG-fhq;7:,1w5hvDdnY*Py,480AipdESLhC?Z/y*nUn*85)J(TC!$nlm-gjn^I:f~@y7N!,~anRKmQUR00IC2^DXT@0Du4gXuJQw00dA0^L6b#0RjK,DFOfxwC/MIHUIrY001ZeKt#L%0z;1+v@Jp?2mkm0fB*/9VgMi-fB*kNfB*pR0Dyt#^Js0nE&u=@000nx^KI/p]D43;004lp]Q;2lIsgDa1O$8lKm:#UfB*mfyZ[@M03ajJ03iR0@y5lT]qFzh5C8xHK=bT700eLGIDh/q]^X/g#PAgVhyaLxL-wP_00KY&004jh[U_7SlmG,jLI3~!ga7~,e_Dh5^MQ^y001685?wNQ0RaVoKmCXR00Y1f06+pF^Nr@R^Nq1P01FGhKmC9JeRlu!kN?Mw,~a#qK:z:.KtKs;2:;h0Z~TA&0/NKx)BqqrU.iN;0003H0D*4+?MC*O00H~^^Ns0T000yJ0210D0FVFx[v3p_,~OL_AHV.oAOHXWC;EqMA?/1FBmp1,4PF2u01+So@+$mO06-[PAO6Gu01=B#0U!Vo0w-A4TZ8_v5C8%K003YT0z3a81ONg6^No!:1Ox~:0o(]c0uKTb"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P122

namespace DiskCovering.N24.Lower.B14.Leaf.P123
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9up4/HA5pJQvgy#AO_WZzDhU)Qj7q7&!7e/0HuF86#pQ[oB#O0cmEgy3zGm+NBTyf0dimp11JL&lK=i)0I-wL0,ul:Cjd-C0MYgf!m??IK;CyA3RzJ_?Z:G8NKgP26aZ2]KuDkl3?V_6eSk5r1_Ok0LP5W9oBNE6^DXBE/Kuf/00evgKm:pQ]~,X~0w5v_NB?P#07)PQ/YR=uh(C_2016/n@_~B#4G-hS^Ns9105kvm^Ns7Q0004l5by]PLJM#3L-wJUzyF9t;w^k$2mhFe0000H0T2I;0RRC200FQ70a!#N^M,&t01*HI/MVrO1ONa355NEb?8gqr&OiVE2LJ#67I**v0Du4p1OOYT04u,(5kLY2p=1R)fB$T:^M^af00IC10Rr#.MF0R0fB+Z(06YKPTl=$:6d(YW5dabY00dA00EhsIVt=#cL-nmw000C803rbt0w5v)5D1@Er*Z%QAMgMe03ZMY=&EuLAVL5C1Rwwa-6NY_5C6oU^MP$V0006#8lVC~1SNa[hyVzHfB*mh%@0B^5C7nZhyVbIZ~uSiy3zm)hyVZtAPh:jfB*mH0000O0RRAk,~eL(^NmY8i~w9NIDh$&,~a+59si&C009621yBY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P123

namespace DiskCovering.N24.Lower.B14.Leaf.P124
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8xju+G&3V2a]zKhPy.JB,.BQ#YE_R~FPZ_s]DL#^]!9UH$$%_tFa=W7U.+6Cr1SyWOaW:C0BV3c3t.2iRslL,=&KS23DW:u1wkI*m-&GAvH%S)lNJOI2m-#CumM,w(g13i05YHg2C4#8t$.~q1lQ~V:HyUsBM?]pqG.mk01)SZ0FVFy5dZ)nPyhk_^N6)x002ZoFaOK]^M5To00aO3AYK3f,~a#s0RRXs^NpoE003G4A?-Hp03%/E0Qdi1C-$+E^NQ@4^I+[T00/+.-Q)z1-1K[+^1balB!B:$KmYs+]D4fgcmM$R^9D~K8DW3@0sr@AAOH]m^M:s@01+@%2/WjBZ7~1/?Z).@0099Z06+gB1ONg8^NkH$0#YIWWr1EI^7knE002wB7k~+f,~avN01?d,^ML(45%2%m]]R2%ga7~*6c7=h=eo/M]V=OkiA6h^mXGz25G_s:0001lfB*micz[t*^Lx!ZT5kt[SpDzs5CHq-0U!VP5&!=Y[=Ho49]B+u01yBY9]:O%yTX6~%RB%N4^mV_7q==@0Pg;][7AF06T9Uf^Nh@r00D3R-oi6a/m3fR1be-/zyEvy06+i%?8pB-5D?dm5cvQA1yBH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P124

namespace DiskCovering.N24.Lower.B14.Leaf.P125
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw77q-xR6[-jV*n#m:g[5QFA~52X@o*M[V,R:o*)KG6#vLDzy4?z^2hCM]Xhmi2^xxn6x~t*Km3fq0XZ,QN:B,klmbG4r9z+)Q7je8Wk3Zam%s),04$gS;f;pXk$6Zqxg&3o00IC1iU0y25C7sJ^Nrn21An=3Vmy/_1lj,nfOG%?f5,p[h/2eO/zsx$kN?,6AOHXW,~avX0006*^DXS2]Qv-o7(f62V1NJs!=xiU01!YJ0w4ljiU1_c5C1U]AO8?700IC2#Gn8IhyU:ifB/Yy?P~Sb^B]!#.G/s?^KdzN=nr4)Vo(4thyVlp04KlxiU0sWAOHXV=Bjb,YY+u8fB*mbe_Dip[+x$N00LeAUf/:?fBA:_f6xEdI#2)~0[LF-KqD~#4*#G10^Nj601"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G11.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P125

namespace DiskCovering.N24.Lower.B14.Leaf.P126
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;Yd!A08DEWMm:C0]_Bbz#mdoS1u(2AP7jNk#Ybs0J24bqnHYmRIpY7m5M+LAOv@R0;HPO1QQj/Kw!OhKPCXhXDYuC]R02&[2nYY0iXax0?q#l1TRPpXaEr)zx]!bCEx#[XAR-3@d%/y^DXXSh!33m3Yca@0)&?CMfd,#[az,s3!mTh7r)Xp[[[e;nQ49g4FU0of+5fdR9p~9@5gxFgJf-_6,$7=G5~_~@TW$e1%m(sdB,&t7/QgF003YA0tPS7LeyUX00.Z%1A%M+,+%xtfB?#+fB&Jbz5oOaFaQBO]Rj96^CjIj15hge:HdHKKf(^H]r~@C1ONJ[002*c00O@+0t[XEKUjDEyZ]INfC!LM@jxbR09?vE20y;6WPbtz2pIn#0ebuZhyUyV00DQ^2pGRWep:th2mmkq004jZ5BdK902lib1Nb_un1yHn0J8@y7@Z-_;t_CM5M%p&=LBKB5CHGr00$ua0sK4w0R_t3:^^U201~ex[7h6aT:[H6zt8~z]^H0@et,b9000A?03c)h5DRP&=Bjc]^Nr$sKmL3r00H^5g&+R@kH0[c1-2*E#e;hw2p~W_BE%;P:OtTlKm15PJ?/y,0?Yd.gb)1hxBx(b1~..=0$u;E1Q,HrgaP~X0058t5C5.DzwQ6:e_ID=Ukib7NCX57?=8I+pZY/nP(XqLfR@?x6KVaJ2S4Btck_!JuicP^*Z/;vSqK012nZOL00RMh5AYCRJ:T]m^6~9m][dfh]h$E~,~a%$009x,fCMM~01-pC01x2sr[@eA0D~3Y06-JQ[~nOB^Ng;i@yQtL[vC;k+[D(6d,Mbtdv9$1*fz^B2yDPC3GjXhF87zO02SAP01y8F^2OCW1^Na],ys452p9nVccc6S$N)S1@zOrr1NjGk^NnRZ^0n.e53ccL,~d3w1SAYgPk-df[H/uG2m3Go$M?sM)8GI/0^YFVa4&!X0t?5Ey1#+[@y]q#/Ih/E,]2s^dw,y_gYZO04,pY2AsRXI^D@M=7^-MOfP4T501N-F04&o"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P126

namespace DiskCovering.N24.Lower.B14.Leaf.P127
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#As,eILscdsbO2*BAQv,No._hkAOmP^3v6+o03qIBk;0Bb/z9T+LN8F=^AYAe@rLc$hx$M,kN^i806zbN5C?m5/lAek2eJWv=M%.Q000$$042R33Els:Tl9bk0Oha*ZIBdL0AIa-041OD^I70M1^Q4/0Dy05010q1XW$ApY/Dpm%b+oEfzA*B7/RDg!=RI0fE$4=7]CBega7-l01N-FfddzSu:XI60x$[G2mv+t5HYY^1O=-IK!Jz/$HFiGh(K5WM3@b&9:@cdgC76=fM9/s1Q@lu[~!phhdcxP1V5*G3-+M/[~U#7000v_5C5zD^NP)V01?8i0H?oB6i;eS68[_Z$MgUIAHom+f4~3%;/cV#3LpYd000f%fBvKX^I7Qx1*?c5)c;Rhco+x&]s-g5[~VP&AphV(01Y7f0OTG301j]f-L!i?&Hw?;P*;x^^NdeB-0VA400A4f00cik7_OK+^IF^J8X=:&L@7pQ^B#3MKLBd40k-4F0l)wNDgeX4^M~y[62Jrh-#_^mRQ_Do002KE0FnYP2Y-Rb8U2[uE[R^87;A,[ihu+NzsP(60Vq]:]JQ[E#@J&e3*Z1i1^R;!fuaEd^MLC+0ZkR(0.X?i8Gk4MOZ)%-iU=!GSbzWKzyJc*fB+6(3a^jK=CY$r00aW:e_F,VfB)E5dH=6r7(=VlrPN]qH^PKezXAdVT@Hl2ga7$D2pG$(0^9&p-2?]R^M.WE@#gk=000tSz5qM-33t4[KtRTTgd7jx0Rjdj]~v(D5C],4AOHmRukZi:=We,m006YV^N58s0Pp[FMGyZVHU2EZT:t@GF#rI73g[e3fsg.D53fJ~KmPy#00g::K*s$5QrF,:3]]]gzeWB65M%rL*_5-#5dm,Q5MwXkEN_nt^Np/e]XK8[*Z+[zum0En]0Imbco2z#OY9JU"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P127

namespace DiskCovering.N24.Lower.B14.Leaf.P128
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;Yd!9u?S~L]udrWB@6[U.X50JVFX[A)rVlkO7#0Fn^cRPUH#qcnF1o27+K45Ck;10ZxK_YFd,T!vD$?]~(+B0MEbttNkHB2nl!p?N0eU*(rSGfFxUkj0b~!(g8pK]Ez_0e-@0-qzV88O=JWZz%.Ya]E07~l8?!)0Gs#z]:[^eqW^QMAzk182;iaA,S.GOfdPO9&)45LKoI_GNe3?S5WE_776GFmzytN*C=~8L]3eg[Xa5j;fB%4k8,I[g3V-L%0waOs0Hyu]8w5N6@yh.DKhTB;4U7Nv!F~V)0T=I80TTNJ8!zAhLASsJzrX*$1PzEtJOBUyX8aNW,~s?yukq/R?pF4ho&Vl]01+Rg03k2n5[ygTF)p(ZlKubzU)v!P]]R31fB+&w$Us89004/4pa2d3]/ft)@y7o(8~?~]pZlUA]_CcA]vlq!]vthL^MEY,LZAGBLI3Q4,~cE9019t@2mk,i,~bJ9MrVK(ML+)NOZ)%;g#Z8kQ=]WNfB*;No&W9s^As-l-36a/LI3hU001BUKq:$P0EhqdZO8ls^3MPI7XShesE~jF04IO^5TEb:O8=ZyUEVXqz48D6hUx$R03ZP~0l(k;gZ?]C00e*VoyYtD03YxG^DXR*0uws@^I!ek^JDCbzyJWB;*InB^MMUC051R!WWW-uK:mP(0W.(G2ntt#0]r*=P%7@t](uOG-RuL9c!,Ff5f7?UA^PI_1P#ByMQwrr000m^5C4/8TesmsGynms[_@nOBlz;vEEoVH^B50ZAOJwwALIWBAn*VH]_K/Q]pKN00t5_8MAQVl=6Zrzzwz(~,]qG40s-o#-1:b@^M&.tr^+,,SVQl;^3E,Y=I(Zp5C^Jj7/Q^hKp-TbL*x]k9b?ChAK(B0*kUDq0tUvx0N[H$@y]%t=B01+Kfpn=x3_K#J=x@(zqh@S5A+ZK02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P128

namespace DiskCovering.N24.Lower.B14.Leaf.P129
open Exact.Certificate.CompactStream
def code : Payload := ⟨189, "0RdA(2Ll1U9TgA=HAN#L0]~)Fz2!qj.QhCALqG/50DB%B0KX8Ty3J7RcYpPe]*WvGfDi?11pEG+fCJ~q]DBwyNJ0R4*MIu^02PA&TkGHM:Hi?L^8h@71TcWM48SjdkOE).7R(&Fz:s19Clf5vcmN21,~bJf59^:M1Of&nBmw^_00.B.kN?ArFaSV,3@t)N4_by$5x=WbA~5@yWF7(n]&#/@1ONbk[~XvYd-ka,:-wCJfPn)Nf3N;4L-mOjzyN[Xz.;kp6Tbih2jP&6cnFAz@y]qO/:G=*^3E:HH$MOO003M707;daK!J.?U@dwk^DFLj0007?^Nkfc00H1%1Kua#]Qm#^$N!jrkbV$.2Y:(oyWjxX00-a5t:6HFVgDPk5WWBYfDixD]D1%oxB!3u26zKpU-yv^3ZMY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G12.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P129

namespace DiskCovering.N24.Lower.B14.Leaf.P130
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?V]MMEPZa]yvAAO_ZP0rv4Kk(#P7oBna0^MeIGY5*_E0IoRz8h]LFz!aX44LAe=02M!ApWtJ4AK.TWnMk5hri!IP3^OWB0LBV]#Xt,u0+ay4rvQMUP$Db/0gC~#5[aW#pb!,T0L6eXe,H&IH5LSeofLV/5C8Q516$wS00H-@1W.^ixPSl%xP%3Td-k7F008@%^Hwqd(r6%mJOBL_LHqyzAOHXYWB:mo0w54y^N5c-]r~yLL@h!rPxrt--6MMVKnMH(]]R2~00000&-S5wNB[nq^NlS)004h:fXILV2(R6cC-$Ke002M!00aO8fB*hK000C800KZr07FFp;L.TX2zUR)@y7EW0004pfCQL[LRtP0J?%1)001BW]^W#E5HH]VQ2@w_J?%9S^NP(r=BjYy0RRF05C4(=01)6o]7;W9H~.L$03+Z38Q:,$WB:pFOYFn^fB*mszy504fB*kK00030003bC00AH0^HT0T](u07]1N]D0sG(oA^L.&!L^Sckblf:2mpWp-V1wJ2mSy50ssI40wMo;LI6AhKlnrd]]R372mk-Gm-eAth/25O^Nf[^]r~?ZfAE6e0cQeu^A7DS[vCwD00eu#03,wmWynAP]r~?$^NPLG@y7ElfB*-x]~CapL+b4R^NsB?0Tw"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P130

namespace DiskCovering.N24.Lower.B14.Leaf.P131
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn4+Q[RA^4eIMpRWJcXMD,@z(q0@WWA[ODOOG:O/L$paUNN1AmYL04hIV?U;t72+e:E:fkJNpaT%U0LSD4p,:el]UADk6D9zpvTR#GZCggoU.@%tPyviKi#DJdfDBXv3Kam,U/fe7SX/]&6#&y.0RY$oZ]!69Ceq,LfI:]s7sLPr00Y19[v3uA07w7,q9gzS&=d7J0058:]]#V85&!==PyX=%kbi&xgg?iU@#!^wNB%VD^Exd&9]:5xhye%y2nhg71b~,lNCJRB]-U81z5n?mgm;e]]r~?^2mk-9P(T1FfGSP600V#IfB.p80=r]L0,yi=5g)T6C.qA.z(7dA35W/(1OO,qAOc800183;0FDw7FMxmm^Nmn!000R7cU%O3m?RFS002Y-00Kf35Z:wFfB/vH]@pW;2!MnBa4&#:1O#]g1b@i_^NrO!0F1x~69Eti0Ei0z2:-N4H~xSC^2zOhApim2000jGL-]EaAS8bX^DYfulK_w]!~g&TAOAo/00Ke+fKm@.SNI5sga80Q^8g)d&j?oy^L*@)o?Id&]$d~,03rfGX#dtA@y6af@y7O*0002j]2:6KVikuV5g,5pmjD10AOHXV00001!~]So6aX~4^NqGV004lGMw[Tdhxm^y0000j009Vg[~)J]KmY?Z^NsB[F86~Q1Vm4PLKHv%5h4Ht*AM@A0stZs01*_1A[hSt5P.*y(:MSD2^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P131

namespace DiskCovering.N24.Lower.B14.Leaf.P132
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu3L@-GYa]xj@5D7.C-t+r&)u03I^EMA*0*v%KFa?Vq=]j]EOaXAe0?#xjD*#Uzz!w7lE.v&sfLQr_Q_zJeNCi*.:i[$eA)vq!6$%7[!7v5T25JCoy1*M)8-mFb.N$0SfOB954afl5@JNL2Am8W+VqNAz0T6[Q1eftJ]DeRR2nYcGfPfGHU-qF8xBvhHL4qJ7009wP1VQov;^onZ0RR9F^Ns1e000RG2!xP-2;v0HgopqDhyVcyfBz7OL%-w1p#T5@^3LvA2!N8]ArO#&5fK0Z+E4%zAp9]AAOHX&2!ICQKm~9J0w=FoM1%kUNI(Dpz(4:30000(1V8:n1ONm8^Ng)L^Ne3B00Fyy00]s90TBNXHxK?+ga8NtfAD^?0SEvH,~aP~fB+5uKmoV?]Zt;R003A2i!cC62nhvuAQ?_N09Suz^Nrzr00M?(0!8[$zyHdB-6uOvNI$:,gg[(5=I(Y-Kr?e)00+OI]r~#F0004c00U+I^NN)[03QGNcmMye,~a!d0000V5C8cg2!t*a=Bjh-2mk~eASDz40zyAz@=E#H5D*dn0RbQY5C8x900002yZ]CvL-wf3^Ls6T[v3=!1-@jUpc4=QI_Aj2/mII203~a.Z2!OjbpQbY]D/y9I0*m$KfnS3LI45+Xa9eW2!aBiumAxNm@xh!5AOj05C8!I]2:t-0TB[r032"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P132

namespace DiskCovering.N24.Lower.B14.Leaf.P133
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u*G;L@-GYa]y8@Pz?@5;ebg$8f9Pu]$oC([G6@!#4q[T[2c7D1xf%h7N96p0K?_pIbbR%c:o%Kf@]Ju-1();0Aj!D82/zNq64J:xU]gWN(yKp7yxpLKs2BOBRBxXErC%G4p-;EodDy202t?4=Tvi&?8k/.GKn(^^NbHYKtu!!0zg2,M1%kYNI(EU^9AKM06+f]d-j@X=Bi3DkN?M-000JfF#q[g^C&$#e_DeZe_Dh~U-+;l03rk*^MCI/03aYCiUI-4ApigW5C8xH,~a&9AOQ(~015yC]Qlt(S/-~rBme*azx-#%zxNxG0069e0001Sf+YrcB0$0W^6%^F01p4p0RRAiA[vJ6BiaH0U/RQioBu!m^M36-^DYrP.NtsE6951R0003F,~i(Qz!2a6AKm_^AOHXW!4VO=5fVNh08Rk@[#1V&02UknfCXeg-1B/+^1bdJ9sm8i5#Rs*Bme*mn23$&h:[Gr0FZzH&j0_.08Btb5S8gb4EcxR002lr004wUh(#-Fh:!pXNdN$dcZdLpfB*/Hzw[gt03ZM([Tznz=JIjuXK(,ikN?Mx5AhKY009vZ1V]gI000~R0QdjyKmf!5fB*mgF%Z0WG2RdWF#)C=cmM@^cK[^J073sP1Rw$cAi!V%0RR8?01yEV0_u%S0mG"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P133

namespace DiskCovering.N24.Lower.B14.Leaf.P134
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9uf_-G(-mJasX0AFauX$Z.d4rFDn2aC)5E60N_smU(83u(hh(P.iHj[i~(,]kO5Ez1mgf(0YEO8-]aRaP(rW,09*M1OaY@wfGl4%SqHK;NC-y97(nxDjZG~IX^]kGkO5%-KuSOi11bP%Kd/U=0i/KvO+W:#0BC;Vm[FGBM=W%*1Ox-j^Ns5K0Ra&H5D_3803i;Y0FeLy&j0[+0Eq8=2uJ[Bh/:3Hcz?%?Km5c-0001p2!H&DhyVxx^FwVs0?k4te1HG^GKc,p0pHW#zyJsUzrVaH5D]3vzyBcs^Mvg=^JX.W03YA~79jutN3-L]KtKQh004jj00-m;^Ns6#000C7Kt=175gdO6^D6B%fB+8f2mk-4fB*mq000Y+0stfaPGjHzfB.*=07w6bkAL@G]KNnt04El^fo=tlUl4v6L.A/G8:^2T#2?3wAOHX:KmY.n:HnL60w4hY^Nh@r01E(r0TcoNY5(E;fB,,MKv#ePRe%7*^M,Xm0Ehp@2!IHH02?2U0ImQ41GoSH0zdzP.?TWOVF43/AOHXn0006c0S!Jvp8x--8jt[H^H#iE@W%6u$ObC,=mxRr;~niO0RRCE&-Swu/YWVVfD9k.#s~t;t%N@T4_Z[3004jh^HuFV0DzDG$O!,dXczzgfB*mp0G_P"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P134

namespace DiskCovering.N24.Lower.B14.Leaf.P135
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr77[8%L@]MWa]wbmkOfCpw~A-2)n$MW0_0_YAP0vacmFXSE9d~&8,#rTo]$EhBh~-ftAMu9XaL&(0kHW1OrR=_]U9]~LC65uB~ppdNg^p^lBq.R4$1)8asW0?z$ugi$$&.Ffo5.H4U@^QfP#O3-E,;VOFJ&YA-15!Vg3LAL-wH+5CIBIhyO;X004LV2fzMkKmddQ=BjcI000E9]+-zed-j.EP4EBQU%&t%fB*oA1Q7uVkbnzMkbnRH001BV0Pp^JM_QCjAOHXWzQ]mI0001p?E:K=fBxa$fB/Ml01*j)0ue9)6rKbifB*Q1]k!^9^MmX/00H~^ltcgkGXB]J%:XQJ00V#jYyd~1,~X_zfB*iy0007i000UAzoM7)]=;.~01J/*KthH:^51Mk^IGj;KmZH:^NsB!0054601^(^@tX#o^N4Lm^LhST001w4004k7,RlGZc!0H;[-Y=x04=Lj5egUpfEEw10mwh*0bDW/@y2$Z03alfNPFNQ5CA][^A+tq0RbNWpd.hQ]D;##2;z*3G4F=~^IGja7ytm~0qE!e(GZXT05nkk^6~8yL-wSC,~a#w^No+Y5NALCA?,uv002M$5C8wf0RRAi]6voe4)TBh0JQx7cYjBC0Ed745dZ)P0i9t"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P135

namespace DiskCovering.N24.Lower.B14.Leaf.P136
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~KV?Lqj7Xg8*VfXa,ntej?M4GYA0tvY(@wKpyx12BClLugD8Pz%5V#0BXPG8vh[)ssptEfZb3WP(RWNfaahB0crsC:Hsz5A&C4L8jS]H4[??U,2m%A02/56kLm%n1ywKsbx-PRSOsc-0Be8[-E,;fEb^P~f6xCQ[G5cq0015D]@p=G2Y:(nJOBUyAMgMG0stTa;_,2I?8f%2^J*(Q0057FMFAlIfBFZAz8_u+AK(8Y03ZMW[yddC4FBaI01H&0gTMd)e$WwI]$dP:^NaC200abk#Xv]^2#b6B[48ZL=Bk3*7ytlyfCxwc0EmbH2uOek+kgNF[Tz0%00Ix*00:+l07U2jZty;/fQNtz,+%xA2!IcF03ZQB004:+01+Vo5t0x95daVXkpKVi001BE00IyJU-qCwF+czSVg4Wj5C8xT05AXIjr4:75P$iI5C8xH01*D?0T2KX!3[;@D1Y4uL@/W~($(+/e_DgZ000D!z&8Kn]J-XY02lxN0X@Txjqm?f9sz&/zxMy==ZbNJKfC^@00007!2l4t001No]y-ha.NyGB#6WxhK!gBK000Dp004/IhEJG)L-wH-3y$~y.PjeL07Jk3F+fN_Vg6zQ,^@%0]r~VG001B%i#@5ZAp9~A01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P136

namespace DiskCovering.N24.Lower.B14.Leaf.P137
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9uf_/L@]MZQUFp#kOf9yZ-E&VvqJzMhr^I816_^0djF[P(SKC]]z0e!9z6gW1=#qx[5J%;C6EEHIY5$7)Ci:l0:_Q5G=wHmxd3Va(n%l$ER]+m&lJ*O7Cis~v-pNnKsG/ICO[%~Kn08p0Vx17up_Gxfw-:w^1t.m06+i#06+i$-vNDZfB*oH2A_[Y^NqSZ001zLA_~TgBq9Dn)*u2R!=v4_fB_F102qJ(JU]+-A~GNV9?wE500=Wt0EmDH%s?s*hyUpafB*/H005ALfDeDj3[AFmLve&ac*Foi!~jG?2ndKs0EmcyBmdZd001_s00-mCfB*hK000C800F#65eWbQ5fJ^o:kt3^0QiJ^LLxYT001BS^MCC;03rYX5+DEoVgKYJ00KYo01yFS]Qv+EUI1u,0k8k[06,dmU-qN39_tIa0TBQI2rvKw6A%CaF#rG&0RRCR^NjyYx4,)jj1WVOsDFq6^M^cH7ytn6^Coru^M(Dx2Y1MS0E&PB0006I001H)]6aDyXZ:OS0K?0v^M[qS/QjWUR6qZFflL4m[~Uy^]_1_l0ssI#AOHja06+i#[~Uy)00005^Nrt_01Tc50vrGH@kaJ)000uV0LkKhfcO8vga8+a4wQ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P137

namespace DiskCovering.N24.Lower.B14.Leaf.P138
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9Tg7/G(-vMQvgClPz6R],xP/dmD&J4=BW4%FZv.zfJOkgc)%BYuj)7g=&sTDqs#$!Ur^f_.RbuFo;r]Vyo*2(@Gy4F7y]svOeDacqD:?40Bp%rGav%v@5j&H8zcakKpH-47gz&k18_7PeqalXMwbMG00DWJ9K,+sU+=3[0q?.$zy5Fl^Nlfs;*IAs0002(hyTcczx99l]]%b#0s.f39wHzBAOHXWAA_$90z:^!6aWYi004*t00=AAfB*mx/l=v-oInG/KmY$RfB*hq01Y+!^3B,#@5c7M008%Y]y+eLJU]:chx[Gp^K/f210VnYcmN-(f9)Uou;T..A?:6l2mowE0.jo;#9]y,zwl;d03ZMX=&EupAS3@(-y;fZ,~iKItAqbtSa,ksF#m!BAqfBf5fK0Yy$_Ebq#,f?KmT9.0zCi$01AKs^DW_M0RR9FFaQAnKmY&s003Bw^AH^9:i[e[$2.PNkN?MAAOHXu,~bH~^Ih=jKmnuwcmqU8009pMpa23Ozyu&S=B06%00abC9RL6l+zIgldKiEH1^Se$LINNF^Ly.)xPce]Vc,A&]b^Hv015T"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P138

namespace DiskCovering.N24.Lower.B14.Leaf.P139
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M=G(#gIV*pY@kPTL5,z5;ORYm^lT!1nsd-j5^0$yMWasW55H,YH=upTl1fAavD1~3I7CIF_80Es]nAbyY.91k!BN(gJ.OA5,06aZ6-z!abc5hwv.01ppPOjrX7lmN3J4hPTz2;qWk?OA%N2tj[+fB+_CfBrx?Ktuol0l)u.001BW0CWBT^M5To]NMs3^NI9300=Zp0C.pqA=+Cx^HuFN[+x_VAN]_o0Zsq@Oh6^_2nd7#fJlFV2$%POihlSAfB/X907w8LzrX%KL-yqtAXEHI63P390Av680001x1,erI03qN1kAMH_pa1[[fB*nJB7nA;KmbTU004vp^G)p@ArKwMzyX5mfB/vG%sv0_^F,x406*X#wx7Ttkbm,k00Hm+h/2s^,^Kjg1O=_0KfnHBf4~3&0YCr5L-e!HKm,5-=jw7X.NyEv]]R315dZ1q005u;^BwLyHvupI2e.$L$Opgx^NqSr1ONaqKmY&%07t*#]YV9v26z9z;f(h=ARsUA^FHl8[sV,liGTn6pa225fB*nJ001DJ&-MWmfB+8v::K~]xBq^t]bD2o-y=f@L-wSSKlp$I009_i00LkD1S$LgIshO5:6vhV00^xc01y%I*6_d@v-#Z-qyNYN=BhuK,~a!&0V"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P139

namespace DiskCovering.N24.Lower.B14.Leaf.P140
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~KV?HB%!Za]y8@AQwkqe2ypsr5FJF-vYzrfDL:90jOX61*[qgxA@JzKpCb01;m9B1N^V,3~7KZ41f((OaX5o$PIvtPs]-t167a~W1,0Az8-SUz5vt?09[Nzpa3cQ0JMOTl^T%rXaTB#0Bc^wzu*bmvP*(N1&JF:=gM#~AOIo100KY&^Ns9gKtuvRA@98/.6IyB0Eln:03ZMmzyId^=BjbH=(_/!01y!G=BZ,sfBen/zyI;O[~Uyt^B!%30Eh?80gbqT^Nr7h?Snp=h:ySoAIJazTM&ap]@hX~0VD74]~,VYE&u:O5C8wh0001hhzQ4l1dsptgoHo.I0yj.00X@.=&W@?A^L.%^Ndel0000X0w4b(A?,va^MH*!fFb^;NK?mrBme+FKmY@lQdW2O^G&Th004jh=Bm@]U;czkdw:7@:-C[&0Dt?T,~TuO0w4eZL-vOA^M;=V008&1^Nr;A000I52mp[x03v[0:A(OC00^xc01y%I0[V~bLII!vKmY&$00002[fvaA00h5(5D0&O01?Mg[49jAaR2_R06+jI^Nj&~00LkC73ux_O%M)H^2TJl^NdS7=9]r:]7C=sxBv+MZ,4yZ]@p;!03HAVk?~y0AOFD+AOHd+-0gcU0T2KIMF0RGkN?Mx]]R3105-k0"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P140

namespace DiskCovering.N24.Lower.B14.Leaf.P141
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M=G(-mJf&fxPPy/XizbzI3w5$Mq^CLlM[H/lW[Je+!AeaKe$$%~Y7y]k=0Q7)ArDy_PU.(2N0MY:L3vvJ^QvjS[e1Iqh0Gwb8ASwv.)L-vL9&KoV+L~GjwE#65pasSNrGN!Lpf[*P0BJx.2CM=r](v&Dq^786=T0?;AOrvZ-6MNX]vZGm0006V]Qu4X2mk/=fB%pG+#mo8$N&HT^No%~fB/Yy]_KO~0ssOVU-rclbG$_.0000d02n]!@W%W.A?,hhAOHda002M#00aO6^Nrq^001NZB(]Ix,~ku@@y7O;o%]d)hzEE7fPe=92mt?D]vZN)0w4eZ0ss-KU-!c?f6d;iKt%uf[M;F@[G5g-0AL^6KmcF:0/xhg)/&Tc4_Zt_0D6D[]r~?~ch7gl^GWSe0s$_o93_t&f[9,a01[a4^MCz3]=;%sfB*,72_ghkGLKk=@y6ob0SEv9004x5000R9kS!nZxPSlv]/z?1^NI9300-:8lz5ncNB=^BfB*mg^Nq2K2zT?=,~YG(A^L/CF%rGt]#GCS*Wd#~^Ns5g=BtS8U-qL/^N964fB)@s5C8xNkbs1E,!j*K^FD1u^Ng[O^Nr,IKi%Q^$Oz&9fB/y900^HPg_=MKHGlqy0l)MAAOIi$0jdB1@y7O?0DuS^0O8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P141

namespace DiskCovering.N24.Lower.B14.Leaf.P142
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M=G(#gIQvh/[5DPeHz9Sd[vm5^=-E#kXAOs.Q#ecA$NWW+R^B(y.]]et0dH?x+a^r,K[9lCxa$pL7pc51V1cd-UM;fPe0Hlt81VAGuKn4GhL72v(91Vt_zy:5SJs.;n0+fITJpe427#9EqWWW=l5EwK8F9[.!1j[Z$02uE4^3Cl-r~v/_Pv8IlpdI1f002M*00]r^,R_H/0C4aB^Nevke^bOu!YhCV0wB140003F09)SC^G,KB&,Y]h002S&^NsBO[owA.00_ey5DtI.^Ih#c]r~@y004jl000LF^L.u40!%OO4PpQQ00]T~U-qES,=pI-5@f,b[2Ya]/YQfK1Bbu.IvODWKmX8#fB/Y,Al3i4$TbK62#B,29es!Z-s68U01QM/SOF1)^Kd&W?21?O08jua^F]4E^3Uzz0l)wM*#E!)p#oz6Pv8IlU:*Pf,~;bwShfHeVFE(]5CAU#fHF2a8Gry72n+~-J?_/cF#zBiAT0m=JzxL?e_Di3SO4$.KmMt*0l+?5N+1A2GyjM]fB?si4*&oL$N%6H00ZCuM_Pn7=BjbMzW=Ml00#"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P142

namespace DiskCovering.N24.Lower.B14.Leaf.P143
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8WRr+L@-GYV*o,#Pzgq6zCttsDvSVqi24R60Gp5kcYpOn(gREZe1Hw(!9PGDU,eKE0ZajKV*p+907oDRTt7%P0l=PB1-9?ACWZxtfG!~fWC3-vfD5o@31k4wx@_!fKnunI-C%otKqsXD8H9s:6$#jvh;oFv-s6l.00FQ6SpWb;KmQUB00IC4]~!P)073u%2m9Ut0wN#+M1TWo5CDh(004h*1,J/@48ho93V-1k001Na0UZCpz%u]/fE54gAOHV^01ycQ00060KvO=?2#^m62tXGA^NMXifWUwE5QpIiXb1;100IC8Ktu!#0zg2,1cU$tP&:c;00aaC2;zevzy5Fl;*EuaKmZpFhy-L05O4pW:-MKB002OPL-gTOKtu!t5kNphBp;6)f#3iD03rX.^Nk@g000g=,~Z!~^N4kQKmZMYAGSa,00aUI]Qu=42mk/=fB+Bx[~Uy~000ro^F8cr?M[fK1N-B~f1m&UfCvFB0U!wgH~O#u^NrpE5EkGc32?/iSOfq@[YWUX01Y;)^Ns6V^Nq2-040z+0U!VX)&KwmfBUZg9smC[0ssI2.]$$g0suq*]59YJhyVa=fB+Bx]6YfS0w5wF&-DQ@fPjww2nhfH=9:+b31bfbNI(DxfB*r200]5/0FVF(^MRDS0Rh^p0srD6"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P143

namespace DiskCovering.N24.Lower.B14.Leaf.P144
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~KV?MMEPZVgOP@pa(~A]FHD8m2d&_jQp[0Fa;+M0JriD7VrP2!GH9;fG,#VU@a6:Ko?VwfHgoGCl~@UY5[/xFa?Fq1)Bg)qyW+T(!#Q$NkIeRFa;/W3Vi=B5E4iL0Azp*14-r;HDDP~08IUWe]cqp7ny]E0u)D:.NyRnzyJe(JU##W00R&K0000I0_u/1A@5/)^MnmNnMeVs5C8xF,~xHx001H(07M=k1VRD-^M*_401?,X5J2z]umAt:01bct,~a!,2:.]EZ~qYR0E9vd$V5Z]01LnWh:heR0T6%r[49jA5C9PW009sHfFJ.9N7O&/LI45+002Y+01p1@W&i*]zrX+hAOHXZ?8gr#m;QuH,]1fL](t_g5C8xX0RQ^j]^vYQP67Y@FJOoO]m/jD+x8Cs=Bjc60RRy^fCf+i5dZ)+0$FeWEC0+u06+l/1OOrc5Ex(p0TK@xvjG4B03re:2nFT.CvgY:000C803rVj0w4ka06;Gs^A+@#0R#c3J?%&)00R*L]_BL&00:I^0T2KYGXMb)pa1];^NIdN001ID^G)X*$?Z:F2mk-4=c-k[0003CP/GZ6004jk05t#c]oViQ0?^+.^ICD701*+x[Tv~&5C9S100AHX01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P144

namespace DiskCovering.N24.Lower.B14.Leaf.P145
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%-G&3V2V*pZAPy.(R,.BQ#YE_R~(7tOCzw!vrzxgl)^0V#p%)l0fX=D(X^4PsYw7;dFPzI.20Jo3.m0%O5zaR.$0G%)eKvWU#[G76]d5]2TjF@+:*gzK6X21nL3rGQ~Q~/6/fEuU;2DSl~Knb6),@!xBMdl$O^Af)z01yBF0RREd000mH00ICB03Z.%2na.0r+^n62#0@G]D1%m2mk:8fB+Bx^NsBuzyJV4002P0Ah*B(,~a:w1ONa20RjL3HUHuu5CH%J02crM0ss(1U-!Wif6f2;AOQdA=_K^&?gtp1@yj,y^I7dX/?y^m2mkmM.?eL(pb-0p]]Q~)^Ns7z]DcPoJOBd!06+i#90ULWpkM$Y2njA(0/ozRKuT/z%(OcM0QdZNzy5dtga8Bw075[O00hJU3s5[&AOHX)zyEQ*,~ai;0002,%s=+d#6f63;Zf~7000p0Tc[jDW*:$k05m[40036L00#g7mLPZl05rb&$N&H5@xG(gkq[l12mn#.02lxK0f+zyA?,b-jDNe.2=iaLkpKt),V%TSS:OPDfFeKgL@^OX6hr[gLI3@C9smFW00JZ;0Adgzd%i*d3?o7(d&9k8$*(]J3)Sa$2t+?th/2c:$N&I.fB*/G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P145

namespace DiskCovering.N24.Lower.B14.Leaf.P146
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw8WIl)G(#dDasVY_s@R!?UlEW1rd^Ll3Gxg=hylg:,^]F/^MZvw^4-$0;Eo4J41f(?3tY+pxBn@&AQQ#@0W5$[5y%9RhND5C#4#KVKQW*J0cXGlKR?qNH_;Pqka:7W00ARugunm.5C7sJ^Nrn20:9m[Vl$Hni7o&A4_eeo00=8p0vG=R#KZsq3@Jh(KmY(p=BRPW][deD0]H*[2+05d8i)9RzyCZyh5!IP5C1U]KmHM~1T+8u^KbsX0TB=oqyMo0l[e1o^NsB.NN][AH9!CS027h[f9;PP004Xb00-mC^Nrp7001T*09t^IkN?L]0001h004K101H4o0q@5w=BkqI[G=:o[~SCp$N(wdyZ[@W1av;E,_C/yFrWYd0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G13.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P146

namespace DiskCovering.N24.Lower.B14.Leaf.P147
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz8yOW3R8%4!0]^pcU.Wg1mCwmR/%N5:Dl331X-/c)pc0[[fQbYS:-Vgu*aeVK=Ca$oTLFaUVEI*a^N0mI2?=gZB!DykAT$rb5+DRkVUTD50EF,VPp^*c^4l3bEnm(TARl_]70k;yq8I.7ozQB407L*32@2x&jlY_#$O04ew7!1%pg&X00TO^@G~kASJs]Bnzny:~1]7;Kzk,,@ST+D3n[JRj000@BzyJ:_01!5@3KpO!fB/E9z&IAbobUhx1?=&NZU6qp-7^Y]gJ1v)ukL;.zyN:$09&ln^8n2_080b?.WIl/zsx[XJRkr0ZN2~i%^GxE,m)qR]@FGK0H#p~$d::BiD3u,mEZsiKfoZ[fB)/Y?S_TA-+/v2pMU=YdH;@ehXjNE+5iB!)d2zq7XrNMK,.6oU*F&$000DR5N#B^2fy#^2Ez~z.?KT!^MUO.1-Rgp2sZBkV.w-Y=BmpS,~bi*f1dso^M-DE2G8-jvnl/o[3e93Z_R]DiwHmd0S3SVJ@?;VUH_UKKtS4[C^:]^HUJMqC,4Xm^KI_906)Y,v-aH+zra9&4Zp^#1*[%Dz!n79LA5=+]Xl.!]t$ovBmc,hKmWvl00eWulkRt.yZ[[2003MB5dV@T009!R*fBlurP%.Ev-Y7Pu!H~a[~UzC[Un5~rvLy4009wy01vWY[2+9(Zu0-C!w3KW4*&oKr=^s500JFe-xZ;o4Wf7.]8Rh@KlT6sL9]T$NB6(L2mb&609vP6dEfxK!^*=.zyKErfJwk3,~a#_000gp5C8e,5CD]%^K^@$AcTJhfB?sec(Q-8^KBNf01-q+0Fg[p[4GbpPVo/@^N9Ua1d13z1poj5KmhdbihpScrT~bD08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P147

namespace DiskCovering.N24.Lower.B14.Leaf.P148
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4g&-%9vc,ARYoQva]xj@5Ct/J:F]6@kAMq*0GxjxmtYu6AQlDM]a6226c@auhyka@]4=GOWRL/Zum+$2;2ZEZA??9Mqym5eAXWiY#b7+WpU7PT?A11/?8oj/19YHZ)P@KGum4eh1SG%^JdKchKw$@91NZoSEDHv_-H)Uq2mlZ?2l=Z8L@7ol^Hwc70pI]TZtxS_!=vLl[QQKx5C8KI:-OgqFaRKIU-qvP;tXxS8*cxv@j~jN05?O65Nv.^=NN(ALH^GT00Uw88c8RB[_@nO,~n(0A^L.%00IC1^KK3nALswy0012DQ2w3iKmY,-f&c&8=Bjd9.]^&]d-kC)AOG:*2mIaQ005@1^HvPJ?LLm3h8RKrdHw*qL,0TXL&QJ;]D/SK2^xfp0MkpX^LLG0-RL_Czx=OM53&#m4*&oW=&EsjcmIy:yae~a00avYHP[=*2Y3JgoHPIcaKR7%!=xiQ[JMm?5f8&35bzNI]~,@gegG?l0jb?s2LJ%zKmZ4TL-tJ(JOBU$gaAoIPwd-+0tVAY0A2tB/m.6,@yPsS!vFu+zyWb02EdDZ2HgMvfhE_pS?xkG2mkH=0Jw/?Bt@sL]DL3.SpWa?H?2ZIn@:U?001r^1elR]^33f#JOBV1^Cj&#dZ+,0AZ)R92jY+*0Rv(HfI.L(AR82qE.~M%iFg12pa1^kgdhJS0006b[IKTl2Oq%yynFxv0Uf:o7V83Dg!_]m%me=65C8tZ01KK,!x0&v1-]ZUfBfG72;zi9HvM;J]~zcGL9hn]*m(cI1P#Cc0Q;dJfB*Ub2!H%A0Rw0Gp.5)8hzJ[100V%OpWq.aKmY6d00a$:0l~Tg00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P148

namespace DiskCovering.N24.Lower.B14.Leaf.P149
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;Yd!9vT%6LqsMbV*oQ%5Di0CM~Om)0?/zZag/9_^Dj9*0tM?.B9Tm:/qmzdMPi?b0k)J%MMBX-k(dPk.N$;vzu^xI^Bpxj3yc33Kri^r06,5uOagJ~BQNQH0Ja2s1HrU@KmY(N@#gz=Vgf8Lz;U!t19#~F=&SKrNDu-NAPJxU&+I#=@yWi01Y7]0W!/yP=#z3C:%Zamd:TN%[[?(3c?M-1fKTuv0R4Cr%K^_&37kqKxD)?Z,~a%,;^/Z~+k6BV2m*i,NiYBa-s?ia=CY$~[VYVl,~a$WSAYNw000.:0D%J$08IgIkN?k;5C8lS0tPSuV*dXD2oNy/C1eNqci+A@AOJwbKj-4d0RRF9F(Bao2mk-O03ZMOj]pGg0024QL-APs000z-^ELLQP!hoZCEx%6=Bjti2!HP!00DU60F6hy1d%6MP%i)gL!bZv2tWRy00BgY1BnlS^Mj2%t?@^]TmS$tN&BJy00JW7?#UCM1UMo8d-kCn2mj-.5Bh)ljRGICAOFArKlK0q;c@h!zyB$)h*SUkNRofu0[LG4KtYPvx8H9!wgL/yyS@hp]$c.5=Pq!JHciBbq5uFNA?*_4-36VWfB=n][3Q!09sp1OU)2BrS@D7+VgG-vz!CrceLw&UkthG_^Ih(exDeofAPP:$B=!RQBt8Nl]DeR.4*&tbAM5_60stiPwC*H60dIKD5C2#F0(#qlm-f.gpYRAV6F:t12@?slQV-*ZyZ]OO;(yHk^NoP&K*jz+@QfCo00RHx00*Cd00J_s0C)NL02]ynfP).X9^dcF00=cz5fI3xAY%W-^9_tx]]@GCi~q!fHGsf=M*yz=JFo!6#rxm=,]2rX20!Ef[2PU]2r(i[^ELe_^AXKEG5@QrzyHL900--e!~p0B^No#McK?P/7pQ%AJhT7+$ATaK0H8oX1^$F+VEzFD18V"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P149

namespace DiskCovering.N24.Lower.B14.Leaf.P150
open Exact.Certificate.CompactStream
def code : Payload := ⟨229, "0RdA(2Ll1+9vc,7Lq#JZ0]~,02PHE[(sc0!059^7LZAgFCvXS+#uKYHIzR:gkN?R_0Kec800Ac-fB5u(0I0w5KmmUO06+~sPy(0f.O_P4kRSz5rUDiI08JPT,r;od1cP7zd6j6G0004$h9Xzb2pdA31ArU^AVAmv^Lgm_]]aTy0N]Jx9smFf^KK3npa1-7,U.K!003y?0X[8/000*JKtZ(dxLx/?00a%U]/=JB^G)rMDDVIuzu+mr02lxU]NexR2H*YHfCm5q2sQu!]67Ea7/UN*05XVvu.!tAAOIWQ004Lazd%8:z:0u3r~m)_4TJyx]r~-~AZ[A[umS)e0RwO2;EjO20005*fB*pR1ONVJzyW5H5B.P1=FNexJN$$H01x-A^9_6u00xF(8Q/_;00q71^EvEZ001OI@]oTPU-pMGGI$U"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G14.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P150

namespace DiskCovering.N24.Lower.B14.Leaf.P151
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vT%6MMEPZasX0PAPZMk2i;g;!Ro6(7yV-g]baxvEdUx]02Ao^0cZf#2*4K7*aK@/eLw^I@*d]TQ7@/GSXNY03jip(05ytWMgZ3-8DgLY5&$fKFb3EJ0koh+5mW%v1fWA8OaYPsAPXP?EC~kwDD#r0[v3aL05m)QzyJV%002NsE6hYd5gz~e9]:N5fB+8w^M:[*01xC3!vGNgfC!KO@&fjo=gLv+kca:P!vFt_0003J^K~9f]e(bA01y5D[3Q)J57H3,01*%X^KI:+06.6k1N;vhK!ij9]RBV$5&!s0fBtX)000B~ARWL!21b[-0ssbp0pI[qZ~@1TmVf]Q002NT]~!Pa0wf*(-z9rbED!(w^LA_.,~Z9;02]IU)/c_r[HcVn^B:GR0TJ*2aWMb=(;9;Kzy4wY^Nodr5dZ,FKmKqL^M*J[01yBG[2YYA5g,5m5&!=I=(/&]]s1CR.N!oJzz6&P1^R;f^Nrd35C4;viE]t_ej)$?A?,Ej]$#)a^J-B72I0T^0U!VXPz=0P^Nejm,~aOu0002rpMU=e^NlvUAOHrB^NsB.AOHXcJOBU&^K/bK00D/801YAl2:^@^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P151

namespace DiskCovering.N24.Lower.B14.Leaf.P152
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x^4]Lqj7XV*p_B2nI%0@i^7!.&.y%^HNG&41f$*umOD@GJp!Nzy.vv7CHoGVlV!1E.j[efT/(RL6ijwWWW?qsHCU=*tD:$U.?PMlmKJOIO3/VC-,Jk0HII~Qvi*70:a/N7?nuDC.q3;LBAj.M5-=I00IfTfBFCb00)2^0DuHQ^NrCw002M,^HJ=*5[;q/,~JE(^MCC~03t#E5+oo10yrQ5AOHXY00KY^0B[)@]~!SfKmZ#MUH^]#BmoIvf4Tqw&)=&+^33f!00Y1O0ziNOEBwF!/=J0x=Bjec0FQtCr~sINj4/QSkOx2o00]T^0GNP;^NrxV0005Me_DMkrw^4w00-NKJwOOVDcFPq00clp07ybW4esm!01?NJ^G&ae2n$5_^DGTIJ?%q700KY&AOHV6Bj5l3KmY&&U;Kq[1Cy/(0Du4hKmY?)AQ3.S0w5Sd[TznVLx1Fd^Ng)L0_ucn^Nr:@0%dR;+x$dC0TKU$;Z5p107[nX^3VN5OhPSxcXR*%fJBzIF=Sy$1jIl9^M5TolHx!A@.)E6]s-pX1OPw(Km,5)]v-p~h(n2A0RP@Z,VzW1LD&Slq5uE@fCE4OfB$gO01y%vH~-+r&,)Mn0Qdj="⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P152

namespace DiskCovering.N24.Lower.B14.Leaf.P153
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws[[R6,&ia]who5DjN$-!uDzsK5u?fBivAAPpMvFopo7MgP$NkQ!hLCQJcKAiwE/*#^HMJiru)0BOK1r~s+?0H34/766RcP?3]UfGKjR&-u4J0LH*DWk3Zs0_%kyhX6F7Kn5%W3[&4$^3F4[(J~1JjwtC8C-0$;fB*-y0D%Ag2oL_$hzQ@,0Fr/ch,d%+r+=$u00DQq^J(ow02crM07pOo0gL/V.NyGK000gD.]%=8A(MaqDgXjPAOIvHABG_02!H+]hyW,6^J-B80[dR.3y/T+3^-?L^NrJ70Kf#x^D1RL^NqYqfMNgx002M#JOBQ2B!U0]2i4-2AOJ!E^NQ?_08jz]F909@31^QS03ZMT0RQ^T5CBmj^MwCQKrnDa1w/pyOhf#H004jm^3U=e4_boD^Nl4u^Ns8[0000kfB*i0^NaO0^2O~$005)E^FQrk1BHeE^NsAF0002LFaUf+zyM4=1?w?o5CRbZQ;SHG000qOzyJUD5CB@[002P%0y7fu]NMo5^Nejfjrb3L8UO$b00IB@PXGDf00961FoXm#1VBYV0C4"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P153

namespace DiskCovering.N24.Lower.B14.Leaf.P154
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn3IqTLA]!MBMMXm+U~*7W1)vL854Xv11k)]mfBhNr3G)D10BB$R2AqJ=NkCRWy&%-AfT_.S0M!6@KR?bO1*Jei8ei6Ur?qz[5FL-K#ifO1l7frnH2=DHN&&I_AV**WwJm]EU.1qofIXlc2FL)[LBGPNOf*aafB#9O02lxK0f+zy^Ns1e000ONfP]en2#5HH-eY?$zyL=8.~]%Y00(:j7y$;X^Ik1_J:()/6D9x+L;2)R.NyEwKmbGk00ck)ga8$cr_%&X^Ng[Q000C3AOaAA]@fxY;jQXS0kQ7;00Kw/2zCJ^NPqwUhyVcq008g&0DuH^^BRSGE/za+6WjmL^Nk]#000_[000sI00JN8fL-I~01zGk00ICJMgR?@gabqbzyJV51HcdqKms5D0B!&N^Nk)n000?P03tB_Iy:Lu1ApXzfCNAQ^J(og00,Ou^I9:200cyX07wErN5A9%AS1v4gunnM0Q=o$-1[IOKmbR700e*l^Ns2V,Q$(,Ko1=NL;D73L@hpQ:-M2n4gZn.^Mvg?ga80]gyg?gFaQCF[~TP%,U+qg9o@.&5C8!Z00IB.03ZM$fEq:s-s7Eu^MX^U07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P154

namespace DiskCovering.N24.Lower.B14.Leaf.P155
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-_[L@-GYasX0A5Diyg=/*XZ$lwF*LVUo:Kn=rG1?+~R(lr1Y^4adIXuuX.k?t2JfKD(4fYbu%PA~.W)dVX5Fa=6/l)xH4fGh(3EF-+&qy#a5DZIF_LZXs=G^NB=NC2:apd_y%0hItWpV$Ld0MbASBA?1+05m[w$Rr#28zf6izyJT7$RGd!]_2%!01+kNLH]8Df6f2?5C8!05!]#nA[kyD!T.mQ062gA0SQVV]s1ch00-l!0Du5M02WLD^LME]cz?(ZfB*j40004RzyJWa*&+bZq^p!m^M^cF+yDS:EdT%i7JvW%c]~6Be_DYOF1P:wKmZ2,fWra]C4hby2tYxP01&@c0w6#FG6Vo1U*ZBFKpHd2AOa@R0fqn^O8=Z=05^~DKp[Xo:A(NP5C9PWf(,xx^G?O0^Nr7306qU7paH4;0wVwmqdop05E1+TMhGs#L-u7CKmYrL001_s^Hwc=w.pKHga6QkfB*0Z0vX*fpa3KQAdC.j0SJHp0EhqZXaE5SuN_kz31LwF001B)00tlu0Ad0l0ss-KAOau+0#X1#0w1OVHXr~10OH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P155

namespace DiskCovering.N24.Lower.B14.Leaf.P156
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:fB?)74g:%MA^4tRMMFa)RdY~c3.w5SecY5#7OOM:Ko~2eCBy*A0L6d&UVs$n22c$mYyeNB0b[&:1^t9GV&n!us0x$,q!~a?f/~gE%S#KO6qEr;7M2y24k[f0N&qoXz$jD$DS$;PfnjhC3](S6fP#O3-E,;VYa1,$02qLRfPe&m2mpwXfRu:]1h^$61cU$p0z;1+TtEPXA@L$5q98&b(EtG[0003H00AKoApnp7zq.ec^NrQBfB*u0000C:KuY]b3H$uS&-SU4LID6I^Mma?h/7Rq1fqZm5yUXW5dZ)HkN?Mi000mF00IyZ^Ns4P0000#A^NFMAOIu&@%q,DumBPN1b/[3)BuD-orWS-+&_q32^xjW1MmO.^G=v]2mk+F2/]-dkN?M(^KhKIIJ;XL]$spA0mJ*h/MVq=lrV$-?bLdm0MP&c07ygtJOBU&]KNsw1Aq@zE&M.L)F1!/DcSx2s6f~NPw)UC[~z.A2mlEOfB/wy0Kf%G?M[,.=&Etd9sndC,~vJb*Z/;Z@=Dp);*AeWfAjzlfB*pR]L**.2q*T3NC*IcfB*:qKm&j41OR+Q0PzTv5CIR,APEov^Iq*e06roc]%XD-0mr_p2@OIf5c2//5C8xH]-:da09*h60IC2"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P156

namespace DiskCovering.N24.Lower.B14.Leaf.P157
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8WRo)G(#dDasV@$&.$5$x5,8TW=Ug6-,5f*C.BZC02mkl0K.;O?:7Oa41f$=L-zv(P#hEo/=~$59EbqN44=7$!~kI+QAvCmacN-$0N@)34rm7yq5v@V0LSV9!2wX1C.h7v064%ZZ]z?R3liXv]~#:$/HLDg00Vpf^Ns5K00030000As^Nrj~VgTd+SU3Owln;*@=AMD.03rYa]Kx-E7k~(N=BtwJ!w:zW0N;#jzy*YY$AAC/^Nh7UKm~w*zsLXn0Du4sS?xcb0Kfn9Cx94$00aN!]eS-FGyDF3-*tOWUEnFbA9wfn5C9+n^NsAW0005w009_01N!gr01Q9;2*[lo7/QSHhyX+Y00G1QF%guY03,kZzFq(Td%y%cLg7BV7LWey00IB80AIiQ?Q8bFS_y.o#()1r^6u;C^J-B701n?(;:K+_Brwna@5c6;0Qdy^fC^Wf7$O2P^3F2e/I]Q800Vpf&H$i7d?[X900aU~0oHs#[+x9&1Vi8dQ~,oP^I9!_Km8GF00JHV07L)/WFaX)0JTS"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P157

namespace DiskCovering.N24.Lower.B14.Leaf.P158
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-,,G*coTQUEkX&-:;dZ-]6UW^sgT]6p#qBmiN5KpYqUfDB*N0AcbBmH:G4Kn4ry05JYW5()&O5THgVPxP]ZP$3KfKp6lS(BuGu4=ZNsM+z;/dH=5S1B!qwXn+i8fDC$o3K$p+LI7ZZNH?*NiIs@P]]N?HssIe]*Z/;j8~?^SaPR,[KmY%@^L!0T003^QA^WUcL[C1?^2zOh=(:1xUI1VJzzjeD1R=fX[5xW;F8~q[,~vJbA.+rZh@U~qA.@Tn0_&Pe01*)C00=Y,JNvuG^L*Rb^F?tv)A#:B-s5#F,QF.)@jKSLz2krXaqa*A]KtE](tq#&fCl$;00]re0w4x_AOHdY,~kXH[A[4:FaQDn002M$^B(P.s_TR]02fyO5d/U85byv0d@sF[2#i1gkca:f^L$Bs0091-^GBpiAR-5*8A:1oZ~yZVKmY?!AwD3oAOJi5@x%6X]Wt&s1^R:O^GoVX01y8E01Z-m0jVGa^69NS^L6fh^MegLZ5D6-V9):n^MejNAN*i]1;RXf1EX"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P158

namespace DiskCovering.N24.Lower.B14.Leaf.P159
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TpD;G(#pLQUG&AkPSy*z9kR/D~terU-iW%Fa9C)Kw^(.OfUrwqW[M?A0Wm64IW;$L4Q(UKaq;9Aw0ko6uPE:G5ZX@Ckz2V7K,ICRH#!aC_0dR3IT!u0%zC*eSk2K0_OyPN[MMj0Yd/L!64tvUS.[g0004CfB*u:^Ihx1-Q$4@,~aRf;^1+2Gr#~:?8e?SU-rWC00ck)gdg&hL-r#wKmni)^NsBm0:lKtGyngH+yDROukZi/e~?Ft^M~yd![/TgQV-+D00-a4[9u]2!4LcY@y-5Z];-HY1&]!Lryv0UjsM_D4X1zs0jK_~^N8F$^NamK:?tA]m-V3%NHf3&cmM$i001Eo^NsAR=emt7F#rPI002M#00-mE=*oO8Vjulq4*%!:00AI8^FI7M00)1^0RRDj^Nk%m00sab4L_3]^CfLO8vp.hAOHEl073u)F#nXGzxx0G004jd01*Hf2!PoDfB+8wd-VYj1VjJ-LL:mhw-;@tN=?e902%,O0RQ]/0Dln?-wS(B^2sOB0s.l5"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P159

namespace DiskCovering.N24.Lower.B14.Leaf.P160
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?V~R6[~rV*oNl5Divl=/[!FRA2+[kOrZ(fBhNsCFTI7AOm].1AdSjn*rk:FaEFzfYSg]B47$!pa@%!08]A(z5&4VvZ9jm6ynmtC-?2409h~v!@)*y0K$L+EXWfU?Z/y*zlZ~Yk?/%k017.h8UUUE1ONa4](t]e5da;l06+i=0006a00Q7%#kz.9^DON(@W:RM1b6=c#Ph%a@=Dp,Z~zhi07rlR.NQnjL=:YqL-wH)06+f_1ONg6^NkHW04?o_015YaS%3hD=Bf$pArJr[h9DgP1u8@H2:.]900Srh=rajzNB[gefB,-1^J(!w^G?LcqC;-Rk3awcTtG0y[~UxJ5C8pxZ~(&$^KxxE06+kH?Z*P%k$;aH;*IU3^LRdAfB+i*0Jr_T]]TP$N&n?@PylZ;a3_x(fQSFb=P/7-5r6-x=elxL5C4%P[K15:00#g6zyJgQ^A]~Y0RRF2PyiqRPul.f001olfI0#I.OBc!KmZ4SfB?st^Np]:00cn0^LjBn03HB/0ss*J^NoEx^M:t9]_C;#M,$Kg0Gt2,*D~+^^NsBk1ONkIoIo(c007@q^BwI:*Af5!M7#h0KmY&$002k/?zHxb^NlP!AOHXxVgM2VAOb)B.6Zy&fQa^_0)POR"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P160

namespace DiskCovering.N24.Lower.B14.Leaf.P161
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnqA^4eEQ&T1*asX8%2nAPQ[7EFcm9PQ!q&]JmKn9op05mWC0bpP13qC.i5&+C#pbN+Yz!v/;0i?:N3nT$hE&;oI%mHU0sgM:/(PXm$7fXe*,T:DxfEO47NB^0cfC~?30#X2E8BhaCb$~TskZ.;[(.buZu:n#:8]H%!00IC4;qC2Ui2wipzx(_o1O!Bngd@j_XTSgi0U!Vz^Nrs-001BXAQAu^0w4ZD5&!_sU-rXQ^NXbSF#rHPKqoK&kAMIS5m^@8PdmXgKuCMQ^Kvab06+i,3-+OtBmf[(cmMYe00-:Q:-M*k06+i#BLE,(LI2@),~a#u00I#i]6ZukKmY-%5g1;q]6GKm2mlCwfB/X9[/9-E2[:Uqn1_!f00tl%F#%pej4_[acj$nCL-yfY@#iPDaW4P/Pd~r706-)UAV2:MAOLOv^Ns9mf*:OS01@S]0EQ6&cK[q(003[)]y+dgd[JKP05vP;W4,-=0B[?QWB=.@^NO)RF#v_r5D=;Yj4%KbSdZa^^NS5lY32Y5UH^:#0006a0RQ,45C9MW0;hyb]DcG[1VBVTU-xwrvlsvW=c];[/QZ#DfB,_P07L):2!zRiA^sFffAk-#KnH)^0Du5M^NP7Z,Qy4cB0?pN17H9E0C)Zf0C4"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P161

namespace DiskCovering.N24.Lower.B14.Leaf.P162
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-,-G(#pLa]xkAkPSy*Z.3Y)Eh7LQ7yl&,EB/uBMg2eq]ET1.^Hc5N=;Z*Apbr!Q[dI*UI!pmiWdLG-Fa-;942uAn6uAMAI09tA[36u&4HE!T?5W8n!m??00H%N#KR?p66%~L5Mu6Oypav/e0gZrR^3DaQlQIbg]3h[dhyZ]8fCvBp^A+]T004-x0FVTLZU5*10t0]kiU0xt^Nk,(NJ2zfzvKV@6~F*PAOI2(*WU9a00bZq073#FSOiJ]0SJfx])hkw2mlBF01yy_0Ra&b04Y%~^NsA(FhBqRgk9hOhyVcqfB%pO#2?3zfB%;(4FCQmZ+J/^,PiyD00ZCg073vD-5$kH3S?)E^Ns9I00IB@j]pWRE4%-u0ssI2^Nr75@y7uD=B#n,4*&oC6VLzd0000G0gJn?^Nr~I2mp=H5;YA]=elw19]:4=01$[(fB*l-fB$fR,O?Z:z5hI&@y7K5n1GDQ,O?Y87;1zW9iboq5+A^/0kHq&@ox6g1-79Q5.dU]zxn?wF#rFXrv2al:fZnX]y,Z41ONyBKmdRMX#ao:5)b(RApj5n]iOf@0w4VkfBXN]^L-vZ01H3+3M5@t"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P162

namespace DiskCovering.N24.Lower.B14.Leaf.P163
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-,-G(#pLQUFs@kPSy;Z.3e+EW,dF]t=*H[2Zj.0_K9y0)qaa6n[Ta7yrn:2v0x-pf9N)AM(Zk0Gu!d2_A-6j6ft1=%-;^5rzPvzeochQLRV,Tv_LG0fbUsNC7kOQ6K=2&-r8%z-FOl!vIkL5Ev)^m-]4/fn^wF003^N03ZMu^NrLz5C8xlS9kyn]Kmik0057F]HOpBr~mnfWC5=Kx4dE!^NI0%4^mJ^01.!yx/-WDL-uzz5a5eq2($sQ^Nrx,^NZN~1V#jX]/fhL06qUNkpdC[^M372FxY=F00bZa]$e32,~eO)pa9PQB0cY9[TzhTHvja0N.csWfB*jor=#7(^9-]C]fQ6%dk@U5=Bjc@m/h5rl.)un%s/G7FaE#(001BX00clrUH~aT0x^#qkW35&j4QxEh/2e901yC5^K00/A[u@^CEx%6KmY(n2mmEOHkH6Yec%8+&Hwz602p[w000pHfGGm,0QdjMfB)xz^NrL)000Mf2A"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P163

namespace DiskCovering.N24.Lower.B14.Leaf.P164
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn4g:%PA]!PGMN:l~W=Au73.w5R[+StpJgV3L0Kz@).Uj~gFa.0B0N.nr?a2-i.pDAiFa-w208,/zM4$-1Pox.D2LsFjR]/99T3A+8hys#cmOvEZC-+DxfRR893TOd_lmN0^4hPTz?a5s3k$?_y5l5Yd00KY%^KtDyAOHs6Fu(u$1?=q&^Nle)00FQ604%G([~(012mk^L:=fg/fBq#C00aaC0YE=VB3/Lh001Ha1jGVrLIOMh^J(oq^NmeA[~9zfK:/$&03-w20uT^v00Q6u1Ox,H1VI5~hyV!)fB%qx[(M151~,5A[~T^=BfbCqAOs*F^L7tC4FCQ~000UA^M:p_y)Xa_^Ns0DAOJXz0Zb+0AOHUZ0006200!U!^MjHs00i~@2zCJ^cz?%?0pJOM00[j#;NERL2wngGBtQT@L-wVU3%76o^NB4/0OYp+2T%Yp.fe!K0Pp+&kN?k(=7I6,wEzGAO85W&egEJN^GxkI01dbQVgM2VAOau$Kk=(o0U!VZjsOBa005YPei-D84iFZA0FM8@2:.^qK[?KQp5g$+L@i]U2My"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P164

namespace DiskCovering.N24.Lower.B14.Leaf.P165
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-,-MMEPZVgO/Ppa([?zDjTgQj7q7oM+ApX=D%hm-%p[fGofM0:c048h^et#sIhJpba1k0J1.DSuhF4vyd8qU.t+m8ed;uR#a4gUR+vO0cKQEuRsfo1d-#(86X10(twnJSO!!86JKBr+ySJ3GXRip(rEJy8~,E!^IPpcga80]0X)C_L-wI]KmY@l002xv00hKDJnsa+0U,YY^F8f70ssO3^NsBFgaia(1Vo3w2mFKp#khb00Du4dd@X[1Kg2]v000RH0SJVEkcfx;00V#jn25q4^C#?)AOJBB6=,Bz^AhYl5dZ)mFaQDoyZ[?!fB*mp0DuA*^AO2/;*I;~uJ[_]lW+h30ss*$fCMoB?q7W,e)qTk003UQF#u[s]$t.&00sB^006,N03bnVFaQDo2jPeW00=AH0Eh&D0t~nSh5!IU0ss*JcmMz^0BC;UKmY!403ad)]vsd_10Wio2tq&rh/2cx$N&HUfB/X800=8p2mk.:[N;14owxtL].s3v0Mp.98FjT_5C0Gm0003J=C5(Q0Ehqpa)1Aj/0Y$5=e$wuj]nd6004jh0-mH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P165

namespace DiskCovering.N24.Lower.B14.Leaf.P166
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-,-G(#gIV*o,@kPSz0,-$mIYDNG)(7&q%m+~-rU-h]afAN4R]+I%h/[aN/pY*Z,0CboF0LlQxGGGc)AQ/@[fGKhVj&KCYrSc4*0i)&sCFR9HDW!!)6#FQE3]hJE6aZ2]KuDkl3?V_6]eUsB3]n702;qY4k22FR[3Pbr5hcU@^DgZ;5[Y6g]s2k:03ZK_0ssL3^NKw=00--F-)wVFL-wf:KmdRM^NsA,z(4:1hxmv8zy4?t2mk/X^K/bu2o/d+C-$Nn^NKHR^NbH$Prv#9@!h(g0T[eEApigXaR31UKmf!80Ad2TfR=xC0T5@@ArJrn&-S7e00960^K9U~1h)782!l)ncz_QaAYuUq1^T8-1h$^8$AmOQ0006&,XKa~wtxTsgM.JCKp+4y1V8[;oB#NPGJXI5^K/birQO&c#7klY],]In0iFNP^Np%_002GzBml.nfBXPO00)1N]&)b0]y,ZK1HcRaJOIQ103F_~^NZ^0Bp:h_LI55B;=8bScR%ny00KY~L?uDU6hHucBme*Zq5t9#qCgB?hloG]^LTYM=Bf(3L-wIW)EVFd061"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P166

namespace DiskCovering.N24.Lower.B14.Leaf.P167
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv6%P#wLqj4RVgNKn)pk_-rsS]yR+wM]FW^1Qp.F,/Fa.x60gM0Y3:W[U0~h:&.bXmTw7;V#h5)DhfJ[701cCu5!k[g^lJerx%76+YN5BR;Knn~3[+x$UW;T]t&--6L7WasP59x:ieDMGP1OOuU5tO0-EfD^ff6xEIwEzI[Bme*ZCEx$vC-x.+!~h4t^NqR@5C8yQ,T&M$03Z=1/4-]r07QHLWkdjkzyHic^Ns8&]r_(oc%*--n1BH95C87&^NXt/0DJyn&hFd*d&MvRZ$tn901t:y0s#;,07@8+oQQw[001n&0sx@S00Dp#yZ]vNh(G]x@%px-^A+$r]]Q]^=Bz~Q^55**0x/iw1ONP"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G15.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P167
