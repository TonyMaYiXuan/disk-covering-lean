module

public import DiskCovering.N24.Lower.B14.Leaf.Terms
meta import DiskCovering.N24.Lower.B14.Leaf.Terms

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Leaf.P168
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fd#$A^4tML_ex-0]_)OKp!(zae6p7Iy?W4GH;LA=C~?DP!E;+=JGs]^N7tkBys:!NB~d(0H8b)L-#7T$OQlb*Pskgz=q*DiA/~8Kmf=/kPjdYbqY)e,~mWL3JH(]z(_5uAX5LntpimX.O0A9LWlvQh#o2C=N)yZgJ1#r[QZix00w~.0RN2u5CHK201pH3[4R8]5Fh]l6yN@5K:zUx5diLy0PlYS^MCM~A^N0C]t4gy2toiM^NrisKmWX9^NidNRPXN_000Kw^NrcK009yI0T1y[ieW(j)4%)QAZ%fPP6CoZ0Rv(]f)E4_L@hujfPu73fG[rk1OyF$0ssI?MBo4b000o500c(@0D,gsfG:$a1OyF$0sufvv%mlbS$F%y^Ns8C=Bk4H]m?p+c-I3G,KKwcAV2=#^LC3^2m&G=06-[U5H:Kx00A%%KtLe~zyLptG0X)w.Gug=pG?:s000en004?K2sU@d]P-f*fPuF6^Np;i005Hz0y_=[4dIp[XaE2JfB%4k8vp/c]1/D:+edHz4zd6d002pE^NcNc02~0rM]:]ryvl4q5D+#X7Y6t#!~g%[2nZWM@ka8pXZL?)0f7T)]]YW(AOH~!=DObfzyJOn5C8wo0041,^BmF~=a[cGE&=&u005H4ALEF4AJAR?Bw%6yclZPw+yDK9zdxWL0AL&+2FHK?M[6$ayvyo.=Bk4N00031lFKkZci(?jW&i:?00_MMe~1SFf@bNaKtI8N1NuA=Gz.s-Ke$981?=s5002TFfA4tW^GnK8fB*phAVL$402oF10kQA?gd]WoL@^Lf%lH5Uc;bW%vw_N+Alc=j93TJS0S3ST]r_.L000f$^NsA5o&W&XAV5IczyKHk0^EjDA?,pX00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P168

namespace DiskCovering.N24.Lower.B14.Leaf.P169
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j+j!8W#_]MN_pt0]^mcAPYlPV&x,Ce/Jn7mnvAHdMIB=Kmo/8ObB,09uPCp)C#bGNB=9:;yxujYXAL?^NB,z6Tknm6v+T/NDaU101pajHbJ0#f;xq!V4Q#r0A0uf0T+Srmw*Uhhy[H)$PM51gG2!L1L2$We@ViWua9JD27+P)zyH:d]-&dU9%%u)2Eh1$#snDT0QMj:6MrDuPt3G]V0;iqJb)8OWCpMSGf)O,Js:neeiQ&BkYWHo?1e]O0RNyO00iw_3^*^AfC2ynAYuRk^L[yX^NpQ500jRp3_6Z1x]d$=01ipOF(Q@L1~4Jp]]a930EqwpF;fxD-SdlIfr%gzv4@BbLLmsq0G:tlxIh2?A:aT2,.^*h]6HYZJKyu*0^EjD0]]R2=D%U:7ytkMfB%4k7/Qp?e[^aM0uy)rA@6vG0z3c$JAwid0_)OFZ.3G!^NQ_PgBTcppZ$J,2pI3~b=TuL000w%AjSef.M*53]sCKm58NH)=Cf[e5fLB%0UrPGM)&]?,~?xmKmFhl]oo/1015xU0tEa3Ku7.)M;bs,,~a/@;*RcH0[L*.^9EHs^I@e80)c/3=Gk%W*mwW_unC^55duH=0Pp^+5Fj99FaQhy000H$1@A~x0s?24P%scNhzJl62ta?/3@yUef3?Ms01yBEA?_c,0D4EbA@4]/A?/@l514;2-gAf72r,Ed/:6vC002JT[v?uJ2z=^*;l/$tfB/Z,0EB:!h/7g/h;jr_6F.NQ;]0vD81G(#]0smH0we$T3IaX/KtsR)^M[f0f8YQ^^NnRh002k,v77]aTob$j&IF.R004l4001Zl9cKg3u:k-z0Ra#V01yuVf&/gX0uTWJ0099K002+=^LP~807Sq42o*E]3-+ZI00aa[00BSvfJmPJh/~9Ih+lvJ&4:U-05&&_1P9-(1ONg7,~a+5005o&1]hC31y2D00097l009vL08ah=5+~pQB0:NFIp6:yd-kgp00KZ01Vl&xKu3H4i6-O7fB*nT004,A0-j7"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P169

namespace DiskCovering.N24.Lower.B14.Leaf.P170
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3jzdz9vc,AR97Y.WB;-XAO^OAzduX^)m#95U-kK]0Yd,kfB]*?*#h75NB~gi1z.i5+CT~b1T26OThakY,_A5p1GD4-Z@))2U(aA0gX7r:.O=&*6oAIh1joP9TrZsvLiC?4[uO~SNH@2SXpm=l001Br07OK93.PulfFF1OcmN0r5BY$P5Rd-cZzB4kzyJUM7k~f&^NsA(^Nr]^000ex000GAg9r?gkN?MvKmYzm000~a^Ne2%^Ng$q007@r00EBx5pM!N/0p=A6YxX,=BjcA/l_xo^HBXY01*&0051@AY(ysju/E4_=Bjd503skNA[&7xDk1nFfB,a=!XXHT5FHT=0UrPGL%-wV0Ga:/a3lY#EHnUF00I;dL7,]i1ONa2L-x0CL[Q%GKMVvyLIpoSz&~(AKu~~11atrd=IVA41VB?+Yy?A&5e)DEA^Hk#0wN$f05&2%Aqa.fw*e390Ci#k2jBn#0wMyQAtEK.Vgcp;zz=Ix000Pc^M[gc0T2HWkO2VB5dW@L;*Ru-xX/-rKoh(G.,z~?z[y[MKtO:FBm]H,1MomV06-)g0K7!J5dfM10nrfr67T:4@y7X&^M~~~f7pOW0D&k7C.%A~e~?el9spQ;uK[jJfDYdMrvLbe5C0ID03L"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P170

namespace DiskCovering.N24.Lower.B14.Leaf.P171
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j+j!9vc/BQ&c7*0]_BbAO_NL^D^jPGopY5fDVcvAV0SH*-2*IfleR-6?smWHuAoJ*Z[g&0LRruU-hmtgJggJ2mw3~^KNZVni&8BasU(oKmY(NI],#]M#u&K0aySJ9_o$[4TOLI6v-:c.KzHf?neHf8/MHUfM3o)K$Y;A?N.ic=X[QZ00+bXFdxCl0.i&_KnwZE1Ozz#0Sy00&KLiHbbvSj@u*6n2;ihoEtB91=DB1M^M(y=3_7Gs1Xxf6AYzOJLLh/*^Np[-00^Ti^028qqzpg*[X:MYKo9X8^NKO700.br2m/6/z(7F6U;2blO8fu,:nDGD1Pn~JNB~$+U;5@QGC__;7:EX9fGD5]K*W%efI$Sn^No;90Rt2N0&o.Pm.Sk:j1YjRXMg^.P4EFp000:A007[%00fTsA&wGGQV0M5!~g&Ue*gd$m-e9/++Y9yPrv^C0DuNO001_[]][dTR6-b)01gIU0N4Nk2=&7[7ybAEgzx_?818=1^BrkG1Z!]q6a%b4hkyVHAOHWz000L7^Noq]0042afQ;6hTY(PXpa4L[Kim7=0]]XB1O4Cs#yS81ydU5o20z:H00aU800aF205(1Vz$S)(]@H-s(Cz:Lq8.PMZ,A(OAOH~x^7o[nv99m]2lxcd01PXB0eN=-5Qa1W,PniW03,kV+lcr8^I9z^]a_qh5fXu)V*u~~01zM[0_ucV^AB!400#g600T@[0tO-=0Kg#v@y]oq=A:_MIsgE@k8nf:K!AaaNPsX1wf+JOVmthQ-zB;m0HPozQW5hKL,/Avx&jPhx4J)hr+=%2AO6A,^NsB6^NsBT2$weisEFtQ5y1cu,~c3100iPg0Sb4RR_nA4gdv4k^MngJ-1qw~N&,Lq1bh3y,T)BX00h7#06/J70F-2hM_GhSBftRxLSP@c5.n-d5)uIe7;6Pj7;6+%Vibr70zzOQ5ui9ga3BA^fB*;I0V]x)1^="⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P171

namespace DiskCovering.N24.Lower.B14.Leaf.P172
open Exact.Certificate.CompactStream
def code : Payload := ⟨5, "00C1&3IPBG6ciK[03tIK00000=],R2ATse)6wEv=09F"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G16.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P172

namespace DiskCovering.N24.Lower.B14.Leaf.P173
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)6L@-GYf&g+.5Di#X1McEdqt#Ggum7W5^CulapaVcJJ@0_ifDKRquo?%HU/T(CRQ^vl0~gc)3h#w~%0&^XtW@!$.uC/Ps44(7Kn#olvH)b^U/T.EffT;S155@e41h&YNCXmrfDJGPH~4=oo)_.A^L75TLc]:kzyJUU0Dt612mn9-]^o:C;jk;[0B[?Q$dCX4fdBvh^I9!#006)L000C)fNcZN^NsBkKmY(13-+NA+a:@C0YCr$ZT.iRf[9*a1HAk^251dD2mk!Q4d4Is]ulrN)C2$j^NmkD003M&00Z+78lXP@2mky4^Nl4u00DFT^Bw&:H3JX,fB)bB^M^cG2mm$T1?=s35NQAQ2:.[VzyI=q1ONa501ohAhzC(k58wa&=c-k,0000E^Ns9-/0E*@&3He%FW:+9F%SR&Xa]&P1P[yG1ONa3KmY&&^Ns9W^DwJJe^P,*0Du4h00A7B]Tc88]]Q*i000p&0099Ic.~@sG8X?[cmM1F,]1R;0d$kw1VDe@^IEk0fB+Bo0m*.E2[lgb=elwJhyRF(fBXa^fB*zU02Q"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P173

namespace DiskCovering.N24.Lower.B14.Leaf.P174
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WIl*MMNSVVgMvXpa([~;eRztmQkPssSk)FKnAb:1AKr502Lo#d87e#fgNB2]-mSn6#yD9AOl:0fTW,+SoDCpPz2)uQi(K=RF@L78ibewl:pfQ4JZdrl7MW00x^3Y$,p]Hlmlx50RpfF8_b5)&zv^U^C^Uk00Hm#03ZMm-Dj]*z(4:0@x)e.0jK~9a6n(gzyK_)fB*ph1Rwxw^NkHW^Mmbs003^Qf5,:[]DFV~xBvhL^NK(M2Dkx#0w4eYAOGD3[4653Z~y[B004E5#xMc?l]5eQ^No)[^Noo+003@P]@em4SbYEg@%*%X5g,5m5&!=IPXO,&00ABJzyHWU]~!Ph0t5g7AV2?h2mk?9^8N32ga8M:AZ0)R000C/^9_Ft@W%L!ga7~FKmY(l^L+@~01;9P07t+6]Dc4mzyJO_000CB0A)agzjTA=zyG].1K.DgLLdMj01QR^A6aLB0DJ,:AQ2oy077u;KtxBlybMSH+rc,#*!TYO?c_zd0C)fY7zh9W5C8vk,=HC_&-V*Z#sB~Sj[#oo005AD^M:t2[~CfY,~b?500JT,]orCk^6C,S0N4PB^3&~J06+i#]]#R4)(8LpL-$FN02Px"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P174

namespace DiskCovering.N24.Lower.B14.Leaf.P175
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws[=MMEYcf&fBAAO~1:ekDK$sJH.8fB#WS0MVb3698C9^I&aN(*Rf(09bMW&Ts@dX=D(%fGmxWZGc$$0aN.[%?(d:2.reBWg?jFXe$*-4LM8!)qrI]paRwaXh1eXumfZO02*K%3_pb:^DYqZ/L[u3hytxL$bbL.fB*:x005AHKmYz1000C;^GY$mKi~@$06+i).NyFfzz6?T9smFN0ssI2^Nq=H@x=%,zyIVzKtMnT^GWUe001BV^MCJLAsxm4@97r8^MUNUA^fBZ;*/3w[0zgO=Bjc05C8xb^NqDU004l0x)/xm:.9n.fBOOt,~ajlhya4]U-qFE9[FDFfDnG+^Npqpzybj~03sqI@%32X0RP5!fA=d=06,)E1Ox--j;6:/ftS;~KnFkP004seioyT=fA^0Z,~a*_0sv^Mfp[D@0006j00;dXdl&!!^Nr.P2ntXi1i%0O2mk-C0005N^KKYz@f6lO2mpWo1E:H1BeFZdpY~t;^ML(I05@lizyJbE!2oIji2wipkN?Mx5CI*S0UYql8vp.31TVk.4G0mySb(em4*&oX;GOXe00edb5nKaA5D)+W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P175

namespace DiskCovering.N24.Lower.B14.Leaf.P176
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L@-PbasV;$5DiCQi9vv9g8(0IGwBmd0Zae,^MVx!2A~54L-z!uP!tpeU/K(G7z%?]fDKRwC+Gmg0I-YCFc.$.K0s-!Ky*L[tW@!$MWVr6hyZZPPz;^P0y6*=F:DHf064%Z1DXNGXn+i8H_xujk8f~5^Mvkv?MDBd^GmHe01fZ^LZCtb-hq2j^Db:MJ:T-[]]R2XkbnRHv-Y7W]J]V0^MLiU^NrbA006lD0y3lkMg#U:L-wH-00-.7,~Tv:01H*$Bq%=tU:pDdzxoIN^NF*s00Hj*00pQ305Ki@LEry);^/X7MnDA!ynk:&0001pOaJ^V^Nrm?^Ns9d003wY/q~~QfB%sGfHVLAdVl~JQUCw];,CFJ/THv+^KI:]4H6IkVnP4@G(Z4G004,.B.FyD!~ggM5C8x3^NrlR5)[ZVPYwU;,~YVlfH3b5?MDu#02%,P^3E^lr*VLXH~-24]@g+W1Z67mj7RW9hyVZxfI;Py0l+]9^K1.~0SN#9fB(dU?EuQ5LEJn400P7dW4e!k[Nx0$^MuVi09,f!4?aRB[9nYeKmbes011Et^NsBE01H]-h-9G;^LA=g4FCWDpa1_3KmZ~V07OP2@S8gx5)c3f"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P176

namespace DiskCovering.N24.Lower.B14.Leaf.P177
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?MMEYcVgN%mAO_ZR,X(ws=,6?A?e3b-hyjKFV*i]+[ayI6[d^tH3-^33fDKRv35Ecq8h~6d3-^9+K;uMT0,qo;Fb0p90)@nP5$ubY2txo+1#+/SQz-gULeK*W08l?_5)cCf!hjf1:-a1aFpvUgr~sva7$6M]5)J%,4rCG.^Ns06000-t00EFd]?:[+^Nj5~01XZQ0LmZ$=[4=!U;5=t1Pnj[0Ehp~5dZ-+007V+1VUf]2nd7w(trR75C8~,03suZ0]$RC0wOdZgyH=Ghxh-p^Ly[Bhz1Z21Vkh!017[u0T7%PL~#+^L[VPxfCR&(=&F7#pd.hPfPer21?=s1z(fE5ae$C~]y+hT3[jr!i3k7y-E0Gy3LpK4fB%t)m@Ps*5&![Z1BeNc@.#VyLI$[00U,Gh1RyTq02%,Q^L]M/^KN]*0MOt6;!*89^1lu:00xb3fB*mG0002QLPfX[:@hN~00UqD[,B9/])hkrV*p]!aqs,@0RRAv^Noc(3s(Rih/2e9c!7t;00e7)3%~z_0kA*,^1%Gf.p:V]k?ley!5M%P&jUaDxd0CT0TCGjLU0cNzx)6U=BlFp030"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P177

namespace DiskCovering.N24.Lower.B14.Leaf.P178
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WIl+L@]VcasVVnkOfy(yNYN6Re?vH(5=hhAO_bQU-oiA0/^F?0N6]/[J=1KfgNB1^E:boH2=kfAOl:0fTW,+X!L+ObP!^!lL/(1D3eJh8g#N%r2y$bPz]g)jQxO8a1N6I0NTK?Pw)Yy4gC,hXUZ57gd7B31OP,J6#uKg^Ndft^NoeO000,;^M[G[2mgQn09*h70]]R5];GvtfB*h&d-mlv1VjtJ[n&VM2T%cD0004i01*fxfHeQZ^NsA(zyJUSKmbHQ0K@Bz#6&-9)IY!g0T6=$5zhOu,~aP~1JD2gG$2O+07O6lL;i#e3-)0X@y7b%01QGq3[9Ttcfb4qhkyUfq5uE[n9m;N%pU*$^NV#o70=96KmYT99mE16^Ns8r0Ej;@h!@6/h:rjW0suez^Mv6XLO/k2Ku7olNI(Qcz(gR#2]Z%n^NsAD003ME02KlN^MmZ.KfnHF!~jG.07N810+d6*,~Bb.AnyN_9q.td01*)Z5Q7mQun*i3yZ@hz1eyQ@Gr$mG00-mU00cn51S9]z3-)0X@y7Pz00/=mh(tg9/fC??09TM"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P178

namespace DiskCovering.N24.Lower.B14.Leaf.P179
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%-L@-PbasV;$&.#gmd[cJqFn9p@GM[a1pblUE0fPVLF~^VWTmr%X0Ki_K82JEb1p(0jP#Y8nU:~Fp7!E[LfCEqmGl&4h3S_bru2w3QKn@u00Oo*k8XyB2fDC=13/kCwqJVIqU-~T,2L3.]6YcH=^NY.$00!?-KmY%==BjboAOHXc^Nr^y00-lS0K:chMgRan!;XYdZ~y/E009XI5fty/uo2Jz4_bIjBzJ%SM1%kY2mlC,0EDQC](yc6&-S7+^NrCw=$dh/O~?n1G2B2]3@F^uU-sh=JOBVh004x*2#SDs*a,Ll&wtJT03+Z3]Dc4+fB/NQ09/TVhIjxhd-g#P^9k[l^Nniz001+-h)RI~*ob_=Xn,~UfdS9_^Ng[Q006iD00JrigJ2[z01*IS^Ns2_L@%N#h[:jHh:!q;4(]+-ARrz62s]6vh/2;L^KR^E4FUlGpg.rXAJ#$/^G,89fJ?[XC-$Kd?KKw2fB*o0000mM^Nrt(00w_60T2)X^M&/i=CkqSK:zRm001!u=DYJ]69E7J0ssHt^NY47034nF5C8xF^AY*PGz7o=fDixxq5uF3Isf1y0wBr)Gl~EJ0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P179

namespace DiskCovering.N24.Lower.B14.Leaf.P180
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.L@-PbVgNHlkPTOG,,&nznic:)%!leFAOjcw1BL(11~2_o$H)Uf0psWZV87~Ee-@mffhd3s5sCzY7NA5Z08k(41]4TGgn$D-p,iLz70Sg=bL3hq3m,rL8UW&-pc)@p20#WrKm[m80U,b^ct^((5iy8p^Nnqb^NpoLga83y2mk-70000q^3Z3!0mK2P^Ns5K0001Y,~a+D2mRtD=*vm%fC&Hp6Tkoa0zLo&!~jG@;_F4s$9K(V0w3T1cmMz11S9_hj08UfhyV8g1ik+?cz?zQ0pI]?]~[Y^XaE5J001!n1Vjggz(:El413T1pa2FU0Du4g=Bj!*01+4n2T:9L^DoO9d-kCg@/G[+003M6KZFIs!~guqkPiR[5BvZ7cm#,K5rB]X0U!SG0Kfnd^K0*3yaHeyNI*OP^NEo:,T=*14Im=G,~a~zzxSKrfB,Bz^NsBEKmY&=JHQrz0B[=yA??gGA?*4m00-zL0VzZTVgvvJ2mk~G02l.sKn-i(0006h00LkB[9J&sz(4;h@y7.HC@tot@#grS6Nm#]^Nr_d0T"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P180

namespace DiskCovering.N24.Lower.B14.Leaf.P181
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WIl+L@-PbQUEhWkPT)~c$7c?Tv!16^1/1h]$xF048RmG7y@Jt^J8sd0A:KCT),6h],nSf126:(.?ZSi?)vwrIe-h?08t-Z!AuFml;r8^0_fUyV1No3@5i^w3;u,WAPp~I0+s-7z%(MD8S;-8Pq(,r^I2[^8Uz3XKmY)Mv-Y7@^NryD00]@h6z^?v5zqet1gHV9h:(B;Apj5&0sxf_0k99jJOBQ4^Ly.)01JQr5ECE(3BUjt=BaZ200R&b2:1X0,~j,b0s/4*]GuiRAO2uJ^Na0W0MH,*Dg*!kA?0W%2JighKr^/,Kmfyj3vvJe=BRT23?(u*pdbVQ1b@ek=Bjcz009?X]!tSEZ~qY/^K~UU5P$/Fga*g_^NRI50ucaf^FRI00wB:45Q+c*00=5&!~uv9^KK7cfGz;(^Jr~6A[:6~Mj^[@M8E(.clZL,]/?hO0B[?Q.N?Qy^NkQo5NE&U5dZ)o@/oWU3/)6-]/NwiKl/hdAV44u,~b:Z8vphI0tz"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P181

namespace DiskCovering.N24.Lower.B14.Leaf.P182
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8WIl*L]ugsV*n#X&.!;be2ydlRagM~00s!P^1qCgyucS.0B:Lf/8y&C2eg0./D-Vcm-&Pe0K1R=jzAK^?nkhmf#v^X!3_%?j^XF+0[5K=xd1aDKnunIczS=2z!]JL1;d88K7bb:H_L:)pD18R000qr(182?fB*ph001BY^Nr![005u?KqLHs:@9*OLckjTzq9~A,~a#H,vAH=01y!G^N8IG];s4/0I:i600/+-0z~uxL@h!tKmZ5;06,$dKtx19)IdN0fq(!1^JZ/W02crM002M$M+g,:^Nq.o[+xv0J,[3^fB-+^^9_91fB/9-0Dy/824]Z&=BjUXKmY,7[~Uz1fCeyx00aO29]:N[000WI1Oh,nPe=2W^Nq.o;jR5m^Nr#:0s#UW0w4SUq9ecp06+)+^No-*5D5SQ5dk0I5g[B&C!hcY2q0OYAus;CFaQt]fAkX_^JmR35D*XV2=vrB5byvHu_NhU5JBDl0z2R!KmZ?j[~V6fU-eyE002Gz00/+^L/G~*0RRCC00:wB1b@GdfA^0Z=Bjb?]NMd^SO5n1@yB+fMJy2s^Ns3Y032ul7ytkLfB?tV0RtF?Q4ati0AK.C0Du.-00MxBAi*sFfCvN,0l^on"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P182

namespace DiskCovering.N24.Lower.B14.Leaf.P183
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%,MO7vuasV.!U/K)We6A.~m1qF@q&^3,02-sk14aMUSTFjZe1KB[0L)+u3&-Z!2k8c&0~o*,0Z-*=v4AZg.N&w[Wc.JuFdCTwyj[xBgZlY-1,t:E]Qxd7B#-0U$p980lmw&zz%rl)1nU55LP5XqgUmz300aL34_aDG^NkKXBtQTfM8E(*fB/Au]]gs(t?fc51K.DA00IyI,~a$4001Td0E[2[@z3s@^G_?R0DuVhm-aD_5%2&2AOHd_fB=no?Zxi_,~c1vIClU10pI[sU@bx:[JVs,0B[]h2^NHq5ikG%U-qFk^4;os9S]Pc03rY_=*+L_AOHd%001HY1ONZ:fB*tu00@WG1Bj3S[]CXI0RMl@5C8yx^NqDUC3_GX1V5~V0RR/-na/.KKL7v!]tyDd1Oxy7z(4:10][9(0Ss6Wfp[D@H^#(%^G)qL0LTDkm-e940001h001_v0006Y07ODMgv0-.hyVZp5C8v%0000I0003Y0G#kY(EtDF7Qz4kG$1Dc0Crdah:QRLIEi/wCIA8d000041b@eJ,~ax/kAMIC5CIVo0wFOIL_CHv!~@5U2mpYD]r~,lyZ[??KL7w@5dV(/^LXt%02qJ/hz&/8^M3s]8sGo_"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P183

namespace DiskCovering.N24.Lower.B14.Leaf.P184
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-/.G*c!bf&eo[kONm_zDE[TrCb1g^M=6ofAJ5Z[Je*.gBSvf=qj7(7y@670Pui5BIpC6U.w2M0Kx$13P/FTLjagyasbE%0GMD3fXWEw&^nIDe0(?7:~uIFKnzjf0bzhCU-$6)4Z]MV7*G,=ivYrapbRVl@5/ez=B^t3&-S4ZC-$KgBj5l4000D55C6-n0S$lv?6&rtU.3dEM_PnR000085dZm!03xsdGvWdOAUpyZ003S91waErzyt$01^To@^0)0g1@S?9z.:Y%hy93#:@Tve7XSbM^9_7h07M[Gd-7pt2;z[X^Jr~6L?L1&tVDPKi2wkI=e&W13LpIbfB%t)5I@JIBM*/P^NQ?^3y/Ua];G/9ANg:905A]$N&)_[AOH]fzw:4A]!$153.LlFfPer1L-%1qF8__m02_?r^JVU30_.c.00IAy06+r(^MH*!0?lY803iSXRstXZ1atsI00D;:0_)t&4N(995g[B(LI5HwKtwho0%Qa5hyVWIzytF)00smEzyw87APhuHBj5k:fCNKe2#UZ*7l=bu#5X@ytbjlO0Du9ALqr$J#6$2zJOAJLg3$m2009("⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P184

namespace DiskCovering.N24.Lower.B14.Leaf.P185
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-//R8%G+VgNE!kPTN;a#+9(GB5%6u[aO7fD$kNtN)/~#s5$N=(q]*@ND-0paWO[RUimYm-%9n0Jr:&O&_A,k?wA$pb?Lf7D)bav-sK50Kbp]!p3?YH.yd0(/8SR0W.gjKm#901-zlfzyVL70b~OSVxS9*5Dol5m_S%00ssNQh(gc+mw*U_05J)OLL(3m0ssH_ARq)F0zd!%cmPBu0EmnP062+&CLulmL_UU0!~@4x03QGO$N&(CfdBx15C8_O^DgxS01yd(LL(3mRv-h(2mnMv0EmdhAqj]O[2i375C8xV00031^NqXb000hu^NqW@xd1f(zyJh7AM;OV2tXhJ7pw#TcmPBu0Emo4hsg.m]eSp;00/,IKmX(a002M$h)e(k7/Zu)0ssLK]_K.80T1~9@y2GJ00R*K00I)Q1V#Wr.N$yGKmY)Pcitc^m-e9(5dZA_00ICH0i:$^zyN:XCXfce^L@qYfEy7mKqLT[j0AW9iGTorz5D.-^Nl4vga80xzykmm0q?)704,1e2mk-6fB*ml^Cofp5fP9Fs_K+XKmY&^002e+JLCX:])GSk4$uQ%^Ns67CIGYp2jBnz00aL706+o&^M6e^03ZYZz5YM^]s-xkJOID]0l)wMKtuol3@t(+04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P185

namespace DiskCovering.N24.Lower.B14.Leaf.P186
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn3IqTL9vKo3MMXp+W?!O80,y&+[+THmc~ocs1rhNKBmk6v0c,#2/8y%.A$))h3Bf,/SikzHasX2R0F+/00@XxV%mHK4I#3P^n3k6TNFaQg,68.8bmYha0Azp*14-r;Twn[O?Z:E^ohSzfBpdwzug[!mgAg1L03ZMV0ssI3&-aic03Z1j0ss&I^Dyl?^Ih#b^3[oS4^xCo[HVnt2Ot0c#DD+*]S&_D!T/_,0[LF*^Nl4u^NjI309ph800J/*01_[89pFG39,v+T2mky4^Nqzk^Nr@u0000t^NqhgfEwUo$N&HcfB?shW556X0Pq-s2mi9**AN?)]r;b]5C0Jn&.?nuh#5~40003c^Nf95pdSMN^NT3=^No)/000la001z6aQWlFgTMX=]_7x2]_B/14)GEH0qzn%00Hm#03iSn]&8afJO_?,00C^PUVs1)0Dz1[?#J$)U-r!K^4]:o^M,/;98dxO^Nr?[f&r8V0U!VW0CQg#?T$8]ga8Jih:(B)i3k7)iTDS2000E%UH^;.1h)VHK!5-1xt0KP05]+N^Nemp0Moz!FQtG"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P186

namespace DiskCovering.N24.Lower.B14.Leaf.P187
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTx5Q$!]rVgN%!2m)46-;ckeD8K]mHPjfj0H9y/3VeV=rT@F[7ym]80JvZZp#2~?APa?7fCQin35Ecq1b^pDh5)A?V6tEd)PNd4W~))AX*L;^7y?jX1wMcl2nhrL05CuW0fhk_7@bZ^049FG,;#$@C86OU,#~$4kAM8V5C9ke0uul7L_ESwG)O/I[i6J@N4w+=006)M^2OxE0O8-N#_EJj5B~T2A??^.^NoW%bj5%F[4^8HFaQA]001N)^NsA%fB*n9J?%m%^KI:p0umqpL_EMuG)Mpd[G.G@FaQ7[^NI0X&Hw,%[2YX?:mnVZ1XlqM+yDRo0000GxB!r@00aI&0Duet[Bi[bFc1I#0ssI2fB*;Dfd8lmLf8ZVhyV!e03x?shTtFofPer1AOHWA^Ns2_0001c01]jX1[rMa^Ns1m000-W^MLJK0AK.C#7lqx^NkNY00tx.9mIqH0sIgF^2P1d0024v^NsBWV1P[3zz@fcmw*5OzxWUO00Te&^NrOs^NrM60Q,D5[haKvBfsbm06[D]AA$lq^4lvu]s9fY4GRGO]@!P%8S3!g00R&K0f-S,4IcjR]$K(Cd-^c$fB*l60AK;?%D@9kfB+Bw^MCz42!H@Z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P187

namespace DiskCovering.N24.Lower.B14.Leaf.P188
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-//L@-PbVgNHmkPSz0]FHbBknjQaFZ![s=&g(A]$:ED%)k[Cm-#0WFa.CEq&)z13-]rYKo~$B0+Ij;kiaGwIRF]~08B6ifHeejK41!b,c$e=D/H[uq5!5XYyea6P/FX?5Ca4NfEZ8[0gC]@kOF7y8~T7Sz$[Q*Ko_F8^3H8Q2Y:np^Nn#]09Z%/h-9G;LJWW4l%N0t5&![Z00JU0Ogo^?0Hg:2^NsAD000292nh%B0U,u/^NBr7^NkTZk#L6pzr-vC^NZ5/AOHu4hwuQn26z9FZ~y)/^MI]93kd)R[#/H!mw*7D0RRFJ00bg25R];.=d5w/17H5K0EmiE5SRaeFaH1m[~U(X01QH17:K^8$ba^%07N7_^Lea5^FnQK^JXnOx82^W?Z)..fB*ph001Bc01**TO?)#Ge)s?0&-bz@hz$=Ckbnq-01*+0A[/lIG6DD;01UtZKuiEXMIZoRM7#h*^H1&oCIUVG1b6?MfB/Y$008)j]tzKF&:#Q*1ONa4KLkW3&HwB~fB.g)0iZ!:fB_YZ2ZR6s5C1gc^2PN$0SE&.^NrO+0MP*,]r~[Y01+Z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P188

namespace DiskCovering.N24.Lower.B14.Leaf.P189
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv8x-//L@]VcVgNE#isN=sytIG;m:d99m[@^*=c/l#Tlocq^NBz@^7ZZ!%:WuNG5^Gy3+AW.=+[m:PZ$E.vH:)JAQDIfn@7TJO#%noH2=ZE&wvbmfEO47@W%Vxcz8%N02gUsKmde52mk~AfB,,Q]RlolED#(2^L&,O051RkLK6T0MgkxB1ONZP^NnqY^8,ag0dxQVNAv&y000m80096Hi34:233vbi00aMcfB??u^Nq5+5ea~gBM_^^LSO(Q]vaXp5C]C.[2YX]5C9MV00961AOHXP0000G=gVsE5dV+/zxMzD02qh^=IZ/ypa1^t02UA!Kl;x/0RW4]l~]-;5&![J00IIr2m)dx0mMuI5g-az5ibAm0G5CUcmO~o0Dz1H0C.Uj=BsVx1Bd@o0K6aof!qK%0018U00IC3,~m*yKmYu]09+t100"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G17.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P189

namespace DiskCovering.N24.Lower.B14.Leaf.P190
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fm*%9vd1FL]%dqa]xj^AQv,Mgz[8X02IeVqnHAr(Z~QF15i&xL;8%/2uySVc!4;~3J;HE]y,L_MXrE!^F^RN6u.trzxtej00]u^hCnF9^G5Av2:Ae^$O7O2WDDQ:L-wh*6XB5o0YG;wNCVQcd@W-6zxMzI08xs:Ks*viAO!#d-vfV~dO#=v4O0L=N+1S+0GH:O82_C/s02uW0csflVjx9E=DY[P01wxJ0I(z**qFc11YiI@2EYIm]]sL5APfKh]lID9-4%OYhJXM7NuVMt01*ws0u7,f0Qdv?pb%?T=$o@5KmY%~BC$*c.RqQ~#7F/C5zg/d]^E#pNB]rh@yik31A2T1^DYh)fB)/1L+_Iyd/)di$N&H10005N^Nr^fJOBWHgJKK[KY#v!00n:m4WK39]sII95N,ee3Ge?VfP,KF^F7+TlfVFffCJaH^M~(A2mkuRoPPVju/?kX8~?^RvG4!=;;3.rZNd,$05AX[17H9S?8bK/H=tuU02@1@5f1.W[2+9)kT3uL0_ucIUH^^A5C8v:zyKE%-vs.(@y7P5AOHV3cmM$CzyJ,F00zQoNIre/0AIgs^M[Fb0T2)WQxot2/l_pTN8kVr000Jr?AG/=J?%p!00U3_^B!$D0W*h(fB*pQ00FoM07M2L0!26gOi(_oo&W-2^NrC$00z820055wAZ,&63FMF.0Rvzl^NfGJ3.w*400L]E06-+4U;2biKmY&)lmG_D*Z:0n.e)%6M1TMPyh_U)&v]e7](ysGe_3QZ3-+ll+yDRk2@Qf~1^UEb0,gc=fB/8;^L6!dum/V2@P-.u4Yzk!H?u$_AZ=+7^L]-CfQXO(A[?*k02BLU0w90=+8@V[.e&gR2EZH_^04hbA^wCbAlh00uY4ciipV;Lke7&v^MU;5KdUks^Nr-m00aO*06*ju^NcP400amB5XCqEns?8R004i,00=YJ00a1d^NlP#y#5Fu01H3+Dz[^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P190

namespace DiskCovering.N24.Lower.B14.Leaf.P191
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vT%9Q&b_&a]zNgAO^y6;-^cpLqh,)qhmuOIDj5w8XXuCgaEM@2tFVOxPS)[mto[q^Kb@g-pqSZ00Yba3qhoS0I^pb05AE#0swgV0Nni[VFLbphyve@AOHXbe@$2OkOsgk0RSdH,~3O_Iv?VP^Kk6gd07Aj1?nOu03IFx0G5rALxc#hKmh6hQUDJ?1Hb~Z4YCwk2kXH2S[rLE2vSxOyZ@zj#E,xL00-lm00Jw5^M#u]^L(ze^NZIz[~U#C^Mye[5HW#&][eRGz(J1p^M[D?Jn#koFaQ7g,~a%SLwo/ecoKL4^NsBD0008T^M(;]^Ng)K([)#=009J^,~hZd0051r03,*%004)8^EmD4000&v000yK?lgE7-6eZY7JvW(,~a:@]R3cW*a!dr1Vo0T5Zp(A^4+jKRs-Y4+z_Ai6%Yu^bN~ca!2l540E)t^00fVKVj)n?kai*Xi1,MIaPI&F!_[cW^KKYQ^A1_(0RE:300]B[1N?!GAgjRq0[LI.,hY5EQ2Y,7.NzW4fB+U15Wj$j3IP8xyZ]gY,~aIy]s0~56z~8A.WLUr^JVRa41fRvfB?#,fdEhv3-+li^NsB^2^NG*AOHWTpa2O0[~nPP1OR+XU%(Jz&/Lb-J?%oL40FH&@C?2%09FCPh_6G4F&ceQ]]Q$0L686cFhBo51Pnj[^Na61ARuGA015(d0RaOLkbnRa2nYxm!~g.,AV2?:20Oo;T@yej2r&Tu[xp/K0D+JH05AZ+aD+mD0D+84^9[+hz(7R50D+80H^M~:1ONXx0tkQCH~.%a0eUNyJOH/A08@vT]DFV~0#E.]:L/g-z.:Y$=BjkZlR~fqFQ5Pm^Kaz5960"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P191

namespace DiskCovering.N24.Lower.B14.Leaf.P192
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fv:&9vT%9R74]pa]zNi5DhX[c$8RL0Pm4(%0//1s#7TxB~qDGqyZXB1~SP^i~#q60PNrcHlu]]?uPNHk6]:J0A:I4fOsU3Kn4H:[alVq9Dol0APfKtG]7T0^Ikc-xcLBO%m1JN1#^R([d_NFAIJ.Z(2Rf+APK*_XmBs-,~7?l1foEB0I&dtG5]Zd^DXq$]@+ER&GG~L11[WN:@8UyX8[d4B@Ip^v@yax*MUqI5)1$jz$9K-fB+9o-;Mve;a&2ahyVZn0l.KP1?^G#00-sC^M~#_0#G3T:M6hiK*Rt4&.X;$FaQBT7cdwQ]kRAaAYuRg03x730D*uYKoE+7fB*!5007)i^Nl;J07;b@3[Dp9kAeOI5Hb0:^Nkfmfr1bJ01ANs0tNtxA^NOP01y%Z0s&DiAYvtgE&=-:z(If=^M[D?=WcYY^Nq/W00Kh)04gQm4Zu7?74PdYpkM$1KmY&)=Bjc=00q(@003P85Jm!ifp[D@A3y*H^D*5#F9QG%0]8#[P!R9]^NdeBNS_ZWfB,HbUH_7!,~dV.^Nqga;s0&BEC2uhZaM$_7vO*Z^NfmJ0Nek^1JL]sANBbFLZAQWltcc/hkyV8=c-k]@yEK&G7tbB9;$@~]QZD~3-/&$zrFqfB7gt:#3Y?q[+r~]gB#zo((V0#7;AG%^8MLB5Mz7x+#SELgK;eT]XhQ.hzS4x06+kN1?=skVgLOB2pIqW1L%wZ03cuh=&AG@06@n*2jB$m[?sKG1^R;b-3otE2p9k&ga8l@K*uNi55NFG0RsR4^Nnu356Qs)nMwBe=&IMQUC-$?-s5]tJOBU*003XW5HSge1@DSBKtR9]^KsGq0D%J?e_B*L!TtgaG5h[l2mkm8Aiw^yr~4nE0wG(!AYvtkECNs.0D*!aNUjM$0t^jg]eS/d/m-.Y=7eyxU!WkyTi.WHC-8$cKL^uB00ay~^Ns69egGmR84WCA0]?7"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P192

namespace DiskCovering.N24.Lower.B14.Leaf.P193
open Exact.Certificate.CompactStream
def code : Payload := ⟨161, "0RdA(3jzV59u*M_Lq#JZ1OQSrg#koBmUH4jO2kkA0bl/F^IjZW7V,c?3jc=z5Ch+k]DBwog(Lu*KrtQu7stR)fCSSXIbcXNM,effL-wIp55NEbzyJT@zyv_,0Rvn306+l&01!2R=8_3H[~Uz(%m4yJ[~U.4AOE_nHNap3@!s~XgI=Rk=bCVB2u5x0fD_9Z^NsBrzyJY,cmM+j9smgl=Bk(MFaQtv^NsAx00031^Nqc01Vw_Y2!_?NASZqZVqO3uLTCU1:@hNG00Mvk[G==Q!Vu?G00PkeM=[,ULT[X11OxxX"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G18.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P193

namespace DiskCovering.N24.Lower.B14.Leaf.P194
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0Q$r&na]xkAhz3Vi0DZhl1bV2nzxl:[Ixqzw0K]Ma=gM,[0LFj[lSlyQ0DzbRr^bcz7[~taS9~Y.Q7Dh@VyRH3Qvg#%1waNa1[@~d0AX?VKu[fn768+LfY@)JA~XQS3V]hgz!*:n0+aw?f.eEC3(Wb-^NbHYDS#RO003x&13&!mfCv0g^Nqzt03ZRs2!!B5,OwO@^I~mn05m[U02&YgwiVz3fPeo0r~m*EF#rGgfB*pC1cq/J;(7gi001BW^Nr/)000ml2t=(@SBZcCG(Z2u0RjSm[KN$=^2P2w0015TzyJUH=Bjb;cmMzb000mC009VyxBxMT,~a#r00005KL7slaEn22=BjXd=BjdS000pJ1d4Dl7Z;-kfB*A.u.!r:2y#-OzyLeC^L@1D03aj33Iad;6yN~:u!BF]-79,eK!1P#2tWV-fC&uL+1/2f694~?fQWAZ0Emco[=)ET9laAj01zP&2ml07fB/XX0E~fvu(%)y0EmPE^NV#f^NY(nCKm7iL@h!p38!!W-SvB5i2w+Q^NGZa]sCzB03iVn^Nd^Q00-!b0DlmGs2G3%Q2,Jd^NbH^]DfK^cnOF9Lwp27NI(QcVgex)^KK6~$U&eVfrtP97/Qo:0e"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P194

namespace DiskCovering.N24.Lower.B14.Leaf.P195
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu3LqsDYV*pZ92m(fCx5c17EQ.gSG9OS!0K]Mac#r?S6(3*&(f~C88L$DooCS[702r@SF&uymR0T/?kOrVAWWW=jn;.MswVJI)m-)MXN&qp2IJ-B:C-,Jk0HII~Qvi&60:a/N7?nuDC.q3;LBAj.%/%0M1OEwwKmq?&0H6Q.^Nrv9000Jm0002+f9Pv;00cxs^NlC~00H0s]@y^+]*ONY?#A^;0w4k1^No#M^NrDa002OHL;jFVZNUHlA^t/@AtC;,[XXQgL?uEcTnIn_5CS2G01oL9-s6j300#g6fB*gn000C800O]B?+h,U1m5_&^Nr@R000C3A^2E~x_iY-]6Zsx1Rw$b0wEv(A^fIH-bI?F9*N)G0ssC200Z6f]z3pCfB/pE7ytkSfB*o900=kMfDxD/5e=(O7Z3pf^Ns9#/?KvSood*B:aYL,AAk3FPyg?1]2Kk//m@[!H]bvN07N?l]6u1+@f$jw[=jD@6UTqQA]+oBVn6?Q#vmdQA?rj%j[vOi0FQ@S]qFzhArJr&pWV![^F]K*07rl0CL$_q00KY&07M7;y1-+]C-%iy^Nq2:0RT0@^IhytAOYY15nw.9pTr?_;^ldQVg3L9A^NZrL_I]V3q(5%2nYZ0#ee@,fq(!10U@S2KhgvMARqt&1?=si06H"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P195

namespace DiskCovering.N24.Lower.B14.Leaf.P196
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x-[;MMEPZg8(u$AO~1yz9T:f(Odw1U-ntJfD0M)Dli44^Mrjr7GMiPU.*z@?Q,^nEWj4uz!t]H+kja70-l!:+CUbdBeno9j7LL&U~DxR)y7~8une:S0d0UaKsKPz4X6Ors]rM^pc@yD5#0kCgoA(3SD6Ht00=T=01?I(0WuK)5Qwn/AAkRN^Na4J^N0Od^NcY&00Ex/1codCf22;VL@5F)Bm4kNL[(nx2LJ#65)c3p&-Rdb;TG(w008dZ001Hn]mh@3NBRfffCKyhE5HAM0vtjD0E/J%5,C?!0wF*FAR+(!,[~Ju1R($gh/:4)h/2%yyZ[?f1V]Qnz/T8qzy3f!00abk13$.:8BhQKpbtS2ga5b%fB*=Ipa205C-$LOlj@jUfA=g200AKo^Nrt(000bsKm.l0[?1C]NB](bF:C+-,~avy0zc8[berA)AwU2BA@L$8U@byOP(TQZhxdsH,~eq1z)S!C000BmA~K*tNJ3%&Ttol7^MC(501S[+^KTJ6]UCe)Mcx1,fB*!95eYyCL_4)is7ycvpnwRB01?I:&-eTj^KR[:8~%ykAOd0^1ONU&KmY?)2!y_=A_^-LOa/e~ihuzT5B~8X^NAxJhyVir060K80Ifg(1b@kPiTD5j00AHQ0W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P196

namespace DiskCovering.N24.Lower.B14.Leaf.P197
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT%7R74]pasWa?5CunIia~%VPXHfpXT~O&0=wf4^EN!x1waOi$N.+MpeZN]&?-g;FcnAu01BWFPtXCW0clVW&^mc)[2eT=0oec/vQ-RNrjrSDpaJ7ZKsG/I2.!l9$*;Mf0P@H:4[:HivH&%p,@.GsCFUU=L7=dA^Lgn&5eXju5fB~#V*:yIR6qnr^J(vN03,k*KmYOo^NP(p^NV&X000~R14bkO^IUB@2!H?H@y@.HAp?g=t?=o40SEwy!vPV40UzlP2nBBdAXo$d00crJU-;xZPyhr+1OOFy^GoeK^NqbL08)te=Bjcb0058t0097q2Y,Bk03p_[00JYv]lH*AQQQQ52mg//AiyA4K);V53-+N[01+bG^A[J2J?xsL006[Q^Ns7s0005607L/^fc~rmFrN;y#oyijhyVBpL.8T^]/h&C5Rm[:uL1A;0TCUF/N-id-07Q7U-qCf^Nr(PfB*n*zz_GdMV$Asfd~Kq5P$#(A^Nvu^A3A7!UEU,,v7P,0SEvA0DuI52mpu_1F;aC)F/QVApigZ03QGT^Nr3t0Ea^:[~UzNb(^mi=BjZ#zyJZz0001wKmX4W!UETy=Bj7vh//%x00F1;A?2h/^Nn=NfB/Ap002RN00=DAj2IXIIG@LkVgLRj00O9"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P197

namespace DiskCovering.N24.Lower.B14.Leaf.P198
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x^4^L@-DTasV@n5DiCQi9!HqPXHfpC(-:s0fqnc^LBj113(4:Fa-0N0Hy!?2B,rD!vIo1KrR:r0H+[ggkTAVPmmg*29L_E0]?Knu#CVI5Wo~iT&z+8$^a(~v-e_C6c7dwgaE++pav8K0Aj!_NC7kZ08+ph5C(/+2L3.]GAk@!^N91q04@iO11SIi^F3[m01y!a^Nk%m06G9a01.cq2~Z#aZ~qVgfV4yY00Msi0$:1Q#0UTYge4#Vfi6S+5Ey?/l:h(^0ssI1KmY&(00c&00TNtLh-mT;A_oLa00bZa00JNK07yh&!W85HUElrQ=c,[t^NR4[l#]#v6954a(hz9Rk$;aG&Hw,Yn1BER/l_pRhIE7aXg~k^Y7hVbzXSwB^Nih50K0qUhyVxx5EB3ifB+0.G~9s*^G(Sc148_(4?RLA14BRn^NsBMfB*n7@#[2-]]RZ#lmHEX2mk-700zJV04taPp[IW7kN?M#0003P/m60Y;,_3!14sY/cmM(7^DFH+2ml_70K?8t08u7=^EdC!^KcJu2n1pu=]^AoU;2bg1ONa42oM+iM2rXkzyJTl001Br01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P198

namespace DiskCovering.N24.Lower.B14.Leaf.P199
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc!1MMNVaasXmOAO~kw;k%7PszLxh!n%PL0O242^K/sc,hd4Y*h^m;(f~C8j.5l^Hvwxv0B9HgXmS8Flm%n_NCQw520#Xn)=rvwHj8PnYc*Pp4wM0:*#H@)*aam3/[aY,tP3Xq02)vY(E$Yi.:4UTz/h?u5gmv==gUIv0Pqk0000)S^Nq-#001!G07PT_1G+%K1bhTQSVTYwm-eAz000pP000m33F]I7-V_RJU-*Fx2mk,&LI3~(?Z&cWh/2Hy[B(sW0AT.B]8&H$Xc&M000zVZ00EEy01D6m@i%?+2.Mu2H~-*/^K.Py0FHnEKma;WhyV_:0Du3-2mk.p^NqDU004l0pI8V04uAz.KtSdIq96a@^NH.300-:8Uw=DQfB*bd0RPA!5CDJx^2O~uzyI@9001BZ0B!(40/NJG]9ph81M7ePBmw?bzycBiA^v8IqQYVT$S_Z&5C8Ec^M-gr01zMlivj/u0ssI2pa4J9]~+)A^HvQRy*@vUJOBUU5BLBZLvR8R1-/~.5fA@XkPrY7Alwon5C8EY7.:M3Aj%-C00-UA9q*h303iV$U.2wA5DthC012"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P199

namespace DiskCovering.N24.Lower.B14.Leaf.P200
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTx5Q$!-of&gMf2mwfN-;TeZA%G9JexQk&9:4xdqW^SU.N#0s0cijlXfOF*zCaWJKz2X^2IT;Chv=?.faX9302Kgvo.Ihq([dKBcC%He0D7AZ2ebpK*#H]Q0LS$J(E(JLC.jUa06f4e,]b(+eWk%55*z[7[4IpA5C8%1001EX5&!=BAOHXm000*M1O6z0f6NR30KNYp008d*0ze1/L@k0Q#6$o9eE.LPL-w6q^NqDU3+Mm~-V_RaVgMp1KuDs(04+![^MCz3hyVfa0ssL2AOH]n@mB%v00+JQ^Nr?I0001Q^Nrr.000sm^9I~a^Noo6009Uc000pl1Xlt8L_UN_?TYhaKu3S(1O&hUzyw4j5fN*^EAbEkA^J#eA?,jY?HhXJG]67.000]R0zc4TBmf[)9F@n8]lH5g0%8Im^NkHWh-9Hs4S4VXAOHd)]vskW^L@vwe^ztL2oQ(:fCAfi2#62:kw_ODBar[L0AK&$#0Mn/00-DK5IATEA?,pYfB*MRA[n12A^gTn;j#=rc8CB700ICw^Nj-Mh)x1O2#9b1Usw.T0e_FA0003I4*~!%000000T7S?5fKm&5Rnl8)c!C5^NoeP000LMz(2yo2A:"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P200

namespace DiskCovering.N24.Lower.B14.Leaf.P201
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8xju,L@-GYQvgymkPSv)Z-5yYW+nh1WIlk205QM*a$o$;jsMjE=&M2Qc/P~cFZz_MkQx9nQh*G9s1g+d1VuoMll/(lK!lhA0B8WkDF7jmu~ev2mWu?)/l~9Q9I61ZC-,Pm0gq4(CI$tN0AWA]Z[1?e5c2SlAuvL79o?HQ00IC2KmZ~V00JT)2![qe5fB&v8vp.RzyIez^DXT?0Av6E,pK#_#6]o#LIeN*?h5wa]0R5^]]g=MA7/mmKmY&$]J-bt0SG-V5fK0Z2=n7gF(3dDfQ$eJ^3L=f?LKy.Vj]cW4b%Vt-2-4JAOR5,2#9W/Kl/fI02^%YVFBWx@3![h![b$KSU:-&000Ls$Ow1.fB*o0,~XI=03ZMX^NsAx00032hx^^/^JVQd1_Ok(]s4p!@lSUp00Rhr^NsAz0001I^NsBW00aN!06+jhh%_4.H?2Y?GHsv#003eF]&B4j0029[0OA6MzyCLYf&sIQcYqQ92mlZO03Y!v0stUDU,AS117KhP^Nr7p002Ng]_coO#sUBX02AT:urB_b]XL[s6YKx"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P201

namespace DiskCovering.N24.Lower.B14.Leaf.P202
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WIl+L@-DTQUE1IkPT-W@:=2aO.)7.]Kz6=/0o#-%mHHmfGx,X]Wt.~24D+c%mHtZ/_ZBmGXPk:U.,dBOF$5wm-%9n1(Ezi6u@P?P?MZeH05HcNC2?bU/1h+(m)BH0MYgUEnp2Y17Ruve/r4%@Ll?M=bDH1AV2?/000C4FaQ6B000*OKmY&-=D.Digc_@HgaAY#Km.fYAq~t(KpOlI1Hb;0^Nh@r006iDp#eGo5S)MkyZ?*j^9_A0Zvh@vi0_Z2iGToz]J;^Z00/,o^NjgC00IO52w*;_aSy:U00VdapCB5H01yBHT!P+!aqs:C2mp7!^HuddYJiXbB4O_AZ+zeW0QdjS$N&(CfdBx15C8_O]R_/BQV.*e^NsB;KmY&:^HBZ301yEXfQB#t^NjA8Ko%SBf9$]j01AKrcmIGa^Lgz;00fW!0EmwOS&4uEj1K.*f&*_Z0RJKoh/:2=5[cgZ]vr?8Fd;8HZ~&+f0Bil.06@qH,FN?10s!+r"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P202

namespace DiskCovering.N24.Lower.B14.Leaf.P203
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTu0G(-mJV*pY?5Cc^b?3Ws!s/x#700.Fk]S5kvm-#Z14eS7yG/LO.JY)cGrU5fx08$J8QaJ!4pa~NIkO/=pJirv5Aa8(h*w)g_0,oI3r2sIXKno=SczS;^z!*:f1(?b3K7bUUH_L:)m?p^=00uE_3qbq-AUFT-fB*k3@yCAV000hv00I7x03ZPX^M-)~^IiZu00F/M0U$yEx&j~o0l)x%^Nrq^001B(^E:Z+0Riv,1BieB00bh!07O85BRmKIoG2gwfC5GS0RR905C8xHcmM$KH~MfYfB)7X5Rd/=-]yNz00NN#XaE2I2:.]9Fc1I$^NH.F00-mFwSWMC/imSU03iX5]r?w?Bj6wLfB,^FzyL%;03tKM-1$AvfCm2m^Nq)^0Lt+mxR8JVMW6rx5BLB-^Ih&,AOrjVy[Vw:1jzIIBm=9_K)?sm3.Ly30s.pE]sCMl0ud1Z^M:s@LvRrPL@=#-v[7E^7VrP_Kyd%yAOHX89]:OOfCvEaL@/?G2mU]:ghT[Y0YE;e0EAG092gh;0Qda:fB+DH7;2zl0tW-=^Nrs-^AGPp1Ry]EL@oX%JPZH-C-$K:.N@tUgI)dq03ZMmH~-@lKmY@p^NiyF[hTV=]2Jij2oL_NfdBvi"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P203

namespace DiskCovering.N24.Lower.B14.Leaf.P204
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu4R7E2qasX085DiCQiA4ZtQ2,xreBg-[HGls^i~s5XU-RJ?0j2/3n7^hKkOm^Hq!&OJj9;2Nr~uM^z!s1J0Neyveqal74NQQt3S^.Qu2w3Q7Vrk3?Z:ZPl0X1cBmh[^P!f-:0Lp+G6RZKNgoA&-2N-)@^L@RoKs*1_yZ[)v0ulfKA^PM=z6JmQ6aWAbfByiE^M38bxBK?h009U!01*)&]o=h.01dtWzyIWG^Ns2Q00006m-i).BmLL?004Xb01QL~^Ns2J0000#=WetyzyyDz07w8o00cY$0Eid:41s@EIG@LkA?+S0001Nc0006W002Zt^M.j!KmzZ7.UjxZKs*2c2mk~CJVZbw^L*m[5P$&w^NqDUG24Lu.R92#fB$$0005AH0000O^Ns2Y07P#W-3I?9AOau#i(mi(1VT-,0EmnLAMhK1A^L.)S?xkf]oXMQ01_7aAOHU+J?%mk2!v+fe=K[B8h3yQ03r^o0wN+t01g0P02u%PAo.V$15f^~Km+~&06+u;5edMA0(Sfmz(53q1:gVs^NoEx009F35RfnccN72t002Y+,QWAb^NrwE00izo;^_FKfB*!800e]&2mkzl^Noc(^NrtH0000RKmY~-0zvn~1VBI@+gt.yL@z/]0USf]^F8e.0f:Nm^M++a01z+$UjqOT3IGTQKmUM7ArJ#x0961"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P204

namespace DiskCovering.N24.Lower.B14.Leaf.P205
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%.L]uUkasVVmkO=X[[8,$xm7oLf]X_7w.d5QC$?bQgQvg[MU.,dB0c,#2dO#nH)B)K50:J,5G/Mu8qyQ:@fKD(408^4hoL~!bstEP~z!v!c[0)X#$:2hHHBX1L#sIYd0,vA,#syNqpe0Zn0hItW8CU~Wgo8goa~Tzv002T[00cxx00G2+5)YpNzv_/102qh^^Ns4f[~&~zAOQdc?Sk?S,~a$W=d$t!001_t^NqVe000aB.]^JvC-ng[^ML@9007@rf&sVycnaVDhyZ]81Q,Yah;oEXiGTnApa1]@^K0+)Vu%4=$N&HXAOHXr9]:OW01*F:0T2NI^NoEx^K^W7004LY0Bi?V^3!ZQ000Mf^KtP&E5LvM5AhH91%Ljq0t2)F,~c8K001EA03a*yi4ZUVfB,,s0006&t[E!v7ytnX^NsB701GkUe=*_ZzzKi/01yp[^Nqwj]qb140_&Aa]$l@D^D1pSC$8WBz[y[N00yA?2:.]5KmY(Z006UG]sbkU045:,5C8y!000pa0RoXR0G%Mg(EtDFD8c]$gY!dx@y8D)0Du3,2mk.p^NqDU004l0].sJL62-&B34j0i=Bjh8d-k7#,~a&J1OgiI15?LZfUlU~AOJ+b0RR91(GVE^L?SaaEC2t90jOaB00bW~02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P205

namespace DiskCovering.N24.Lower.B14.Leaf.P206
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-//L]uUkQUD_HkO=a-[5a&ZS#SaNM0]bE03/[iul$7h7x@R2.O*O5)Jy;ypaWO[B9H@pOaWlOfGz(C6G#N]B!EjG/mc?B3nYJ1Dghi^059YKcsSNFgz=n78e=?bfD/Cek?mU/04?]ECjbRKFa;kd0g8Ywct^(#CSj0C00/+?^Nr2;002Ng^7,*Rfe!Ef^5yM20E7TN^NrC!013cH02:^vzt;~O^A7y[]l:U^000f^07w7[Yl(mW^L8yvkN@Ir78n2k@+l?scnIPjhyaKG(HH-#TmS$6L-eF_qg(@46aWALpa1]-000?lAOLH8Y+xV)kN?M(09=OD2!GE2+_nTv0dW8S02G7(=H@w),~a+Y0f+#ifBYB#00.BO]DA,nSO5SI00N);e_MuSfOmii7zh9m^NsBN0001h0SCwsLJ5I=d[3Z;gao@)OF#es001Tc002aI2tGu:Lfiku03!er^M4LB0C&Ex/l_r#fWO2AJm26TeFzG~08_slm-XNCVgS;tzyJUM5QyLW?AUgm-s5]tV157n2mkO30006J5C8vz0027x004x%1On&;B47d[Z~y/HApj8&5CI]O032"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P206

namespace DiskCovering.N24.Lower.B14.Leaf.P207
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]Q(4l3j@cM8x^4^R76A~W=Atz29O0t[+THm=_f8Z14MjS5&%sg0d=cV?GE:95WYYL3E,cgxWE3W.N:At1hIfF27n[wz!x5n(tvP0iD@?Xfd$E@q(B!GIWhpdW.UkqlmxN:09[-07a#=WfN(y5zn~M+!3)AciAjrm01*f.0TB/q]@z1I0[X1%000nx^Ns0L000ONfq#Jjz/#R~5eIcpgAf1$5dZ,Y5C9PoPXF%@2!Jp3]D1%f2mlBFfB/915C8xK000O[L@hU[m@Pss00#g6^Ns3!^NsAo00I-a00-gc2FY9i^M!6a=gjluXaP@E,~aQAd-kC[AOHXo2mk-hctD@D]zL!%.OF-F1ULWxNI(DpXaDz.JR(pp],gi=04MkV[,%@%-1Ul%1R=Xr0R]j9A@M]eAV44h2m$~j)F4rA?oRfd0UiJU,cSGl0F%G_/2nOQz(=c80000j5D_0e&=K.[KmZ%v#f$&^AOH~w$OL0:5NtpHKnEC6-s636KmY(gKmWu-7*POh]/Hxa/zz5D1b@ehh!/nWfq(!2AOHxAV@E%J^NrxuH~-@ZkN?MzTR-1_zz8w=000PnfQZNt@y~XC#kdFm05?a9001fg000tz=Dfho@kU0SHMhU!zyJUA^J~))0z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P207

namespace DiskCovering.N24.Lower.B14.Leaf.P208
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT%7L@]MZVgN!?5CunYibnt@S?z%Z&&L*^1%m&mx5x!Bzy78G^J1,1FBk&FAEX+91:*o%1yBZ%#sIW]fLSmJ0d7DFX227S05pEVRH98OOeNCE1(7C?eE/:n5/a0FWPl40N&,:.U:Q&YO#Og0a0Ze9n1q9W6b6Wx^NqED!0,R,fRBIw[2YX@0002=%mhXVQU0s]5CCs/^BwIz0RjL2kRSj60Q=l#KmUM7000O;0006E002Y;5,q=h6X8Gr5fA;0FaQBE;,&4F0A26=1ONZv^Nr?G0096V5D?&y5&n./ArSxo0k8ky^NO]6MIC;tJVE[25dZ%I0006I01*fy1V;Z%Ncczq07L)0i~s-g^NsA(zyJUS=Bjb@0w4@_6Yu~400AHQ08B,2^NIyPh)4*3D_eX@z+eC(KmZXP03,b&0%9TFh,[o00SK4;5CZ=J5dZ,Z(*O^(F%@Ec5MTfSAVL5l1Rw$-AAfg@^L@1#03ZM#ZU6!R0e_FA5IBIH^Nj9I5I@JLB0vBlBme:-@y2c_00KYz^N3jdfB(!s^Nrxk,R.q$1b@FRLMwnk0:B?u=B^qUL,0gKzyL=3Km3401@1)V1?=sdU-qLl0Emv=]]ax7=A(k@MQ]KC7ytmokN?OL000Px^NY~M05+lhhyVY~,T(jd,~H[T5CI;g^AYi?0p9/XfB??q"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P208

namespace DiskCovering.N24.Lower.B14.Leaf.P209
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x-//L]uUkVgMvWkO=a][8-;6g[flNU*vIG$P]Pd[j[UWQvh23U.()jz!tyqLev4+7y[imfHZ(R1*8BfDS%EeasX5V0Gwb80ICS~e83j=dFTK%v&rB:fGv,w04ex*fEs7E10(/g8c,6Ds]qP;0%z.2[hYZ$w7eu6ARDB:AV2~D0sevk001BI00IIa009O903rkcBOpKkt^9+~hyVA0fPe[IfB*nN000Pq0EoyK-46v%2o=jx^Nr(W003Nn000sIAo&6C5D)+X[2YYCZ~@1S2Y:(mfdBviuiyX-fbH+,fPjDiLJ$C6]a@#B0wECpAqX%K5fC5%!2$pRE$]+P0RRWL]1Jcv$PfSjfPesq^Nr7E002NC^NjJF00II31:hh6paj49B0CVf-z6PS0%9Nk^NrJN^Nrwx0004,^Ns2p00IA(,~i14z(=c8!T.mPfB*zd1OsRBCLjVKVgMo]f&=h(&-VLN0ipl=^NO)N38wG/]U87U,U0vv0Du3)2mk.pzzOI8cYpu*L-w6q[~V05]]R3RBj5k.00=TQ^FqYSn&Uoy1O=(?Ap!y:5C]MOeu#+3f7Pdmp=aah02#-zr~m-7OKHRq)&KwE5da5&^M:v[LvRrPYsbI=pTGaw0ek"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P209

namespace DiskCovering.N24.Lower.B14.Leaf.P210
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv9vTq~L@]MZVgOP?ise:Na*%)qBrpL_6~q]/Kn?eJ]z0K!]SyFKpaVt!0ieJB16Tb_qJTpnOaWlN0I~lIO&_A,k?wA$pb?Lfg7oCn1)54g10RV%#sIV60Z*U:2;qVZ4/*t:2nYZs0EkEc01JtLAP@(R65s#kfQSEZ7ytm62.!kBB)EU!03rYWMgRZ-KmY-^001H&],C_D^NY%FfB*N5^Nq=F^Nr,o]r~@2fB*Q3^L@1dhTtRruZI8t]6GXD@y7$*5C9MV00961AOHagh/dvOf5,p$]eS/nh/_9gPB4H02:/L)00=YW0f.il^N8&]h/2n@^NsB@0H64w0RRVh]1JeF2oL_VfdBx27yu9a60!hT=Ba_5mVgTq0Elb/0Eme2zypbZumM5e01yBF0A2uqzIOOD1ONbgKmZ6pK/:d#3(x/m000XJ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G19.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P210

namespace DiskCovering.N24.Lower.B14.Leaf.P211
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fd#$9vc/BbY&wVa]y9QKp#R;:UvmMe_FaOvp@-#A9%6/vjGF(.(LYb0HgvBML&@[zx(L.0Hy!+pa4YV=Jx?Z7LWpf00=u*FvB1e.N(D$6W@oV[IthOSwsRC#0H4~Q2-Un0&;@#LYMvam.t%#0-WI=6lnmaKtPZn.j*]m-sAv_zKwtipaJ?u=CyP#2FZ&2[7Hnd=G$=X8u$PJ^Nr-!U-qE_0s-o0005pVAP=)^@y7ES0Du4ge:LC$cmMzc8~@L!XbbxM5P%:c^G*#O2!Q^pNTz=IiGTlqgC~Fhzx)NiKl_niKtR+[02BpafdK.R^NsAjAOHXU/AHlm3C1%Gp)wHgDFOlp8Up?me3%FbAZQ2p:yUszK!Knw@y2i7^L@j~01!0~7WL?k06-*]U?~O*mUnmy?DhVZfB*l?fA^P?^A0sz2lRn^00.a:]EF_Z2q1s^[X@(=7zh9a000HJ000KO01XiT003FuwHyUFi+lh9;h[NfP;!O66afJPEr5UkY2W_N]$LOwL9P$kz.9sF0S3SS0KotK00.fYfA].ZZ~!1]t[FJLNk9OB2DkrznF.5~2pR(Z001Be^9A9+01z~P7xno#pg/&,pg,T:i#z,UZmM@p&/6^V4h#SPKmdWDxA%X*CjbHl8sOcZ]FDF)AZvej+0Y-$%):qn5BLNcv-%;kG?Tg//qLaXK,TX67o;y70E0jrpW7e*002UN0SO!o[4sQ_us]F*3qSw;fFFPWfB,f#JOCSa1PB?K?7Ja$^L@oM,]1fJ-ot%QK!gB4P6PxEEC2yO5CJhDU;9-6yR1L?fCvM700J$K00a#:z54P17yuA8*Z/;c0AK(:13&-6+!K)j1Py.nLH.qvK+t9Z8~^Vd00,az-1FrP6Th?55C8wp000Dl00ejt0(et?*ib+KIsgCv2A%)]!~g&!000C)^NrC^00KP&07OUt]zWtZ1PlZJeG[BH%m4rW00E;%fB(yX2#A4*cZin&B.UH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P211

namespace DiskCovering.N24.Lower.B14.Leaf.P212
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(5eWo/A^4wRH8mz9WB@F&-0rcZ+yuEIhHL.RBmgM2fpY))fDix;(EuT^$N:fa0RRCRFa#UY!Vnkz.?qq#0!RUs5Cb#h4L9gQ.ge;n09d]~CVvQ3Ka4~MftU[zZU9&TgMI)%iSd:M00aR9^Ku0^0zCu&JV*clDZl?%ARqrc!~g?aKmL6a^MScM004jg^Bx:LBLffr-#uG#9x1/w1?=s5x4/Y32]XII^Ns6t0Aef4K?E[-#P^S2eh3JJFc1I!CEx,g]$d~U?*_[*00cy5000BP075^g[/kf_yg.YM3/cp5hX4Qxd8dE:00AH+^NhYM^No[m006+l^M,=G^3[vn0f7Ji=g4vGZUR34^J)!D006)L011wO0E+w(qCNlsL?J:ah.+FV0006tzyKOP3V(P*008Fr004#nhz6U$eh2?r0006N003=Y]15/00U,JC01Xfz0ye$;nE3qw5q]tT%J2X1^NrN9002OP^Kv^V1H[_oK&jvW5C8xE000kc4eg2e09pV5Yy~s[,~a$&Bz?z@6hI)_cmM(@3:APMvfcmykHY[]+yDRnZ~y~gzzILR^NsB.5C8x8=Bjc1^Nr:]01*%$0uvF;Kvno4#C!k*!2t.2zyN0tDjnbe^F96700d630:-O]=7.pO007hf^Nr6O03*Qz6T-j8z/8k(cmMeM000,70jF"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P212

namespace DiskCovering.N24.Lower.B14.Leaf.P213
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3jzdz9vc,AV?$@2WB=WlAO^-BcaKDeDz5+?m-cmlNdO27TSx%^U-PjQpTi&!fHKGc3eG;Y,jE0Y^DAv$C*xrX$OO0pgdhiJU:k4H;.8N(r~.;BaP#-/H_C/bh.S)e07*eefdU8se_Di0oB#j/f&c&Vng9SG000x_00[iK00wvf^NlM!02&4VfB3V&05.BU0v,SW5(nS@AYcFh1RwwXoB#j.ARqrC-s62&AOSw9F@s7b8~6YK?S_TZ3UB_b0EmCc0T2d)NuB?M^KJhe@z2)%004LY%Ge)(1)u,[Ku?E[5ClK^cnAPAp[HK=AJvHr00JX]Kmsk[@rOE^0Ehg)5CMN,?8U]O,*zG&2!IHc^CoP(FzgTz[QRb^zycy4#DpdV2#i1Q2!8+xfp[D@4#FV[Km:~s%m2Utb@f7_0096OA^lWJi3m%e!B@v@GvERu5]7?PARmT800cmG00TgLf.Y*F8(.-*2mk-76Yu~4AOHXPpa1~S55NEe00s)c01Mv$KJWpc00(dYF8_~uAo0)u2=TK%5HSDn1?=p6K:z:w^Nj7w^KKAL^L]Va03c!i4d^W#)@;#25CDy8aXtVMzYGLI00=X~A^W[JAOAnNDHY_b5fKaAL;-r?f,CSuiFg2r!x0Ge^Nqeck5KLZApWr,00JO,^GlCB^L*I*000gD03kT&0fk;J+b-kBKL~?*0SJsl00-j7)rj~2^MLI&^F9vC00W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P213

namespace DiskCovering.N24.Lower.B14.Leaf.P214
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4Fd#$9vc,AWJM+,0]~M*5Ct+-Jsf0-kPy)R]5b$#0S(^E7z*rjIvjv/fT!]StH/0x*8l4a(7&mF^N8%O02%^!4IF^/00PG#kQ!h0:L3S;AHp-*9n?pm(tnuv0Mh]vU-w.*0KbR:dKm$z5GKX_L-&y)4D,;hv_@^:NC8X*AT+:NBtUZ^BJTgG.mg6@.N_xk,dp$e96*bsSR3X9LNtJvuLlgjBp3i65X:Yr000jNzyJpL]ooBlcmWW4^NrxU^Nr?FfB*o[1Vn-2h*U:F5r?P@J?&&lXaE4:@(CB@h:&I:1Bmzt2BF:nu=J2QNJ9^+#C!k%$ba[t0K7l]-s5^dpa1Ue9sl4f1OLD(1OyC41?s;jFc1(hNDuJ%PX7TS000*Q000_n^G+5l1Pnxj]W;wr5D+j05BKRPK!8BN0AJG~?MHW?4gdfDF%SRn[8WU&K)=IE,]7D;[~+Y:=Bk_20KDx~K!AaP0JpEoC-^co5&@-HaTM.G!~eVk@yibW1A+9HQ#/3&1OyB[^G)YUI1msq!4MVk$KU[!0%R-!^F8f2B:;~bqMiTX5C8xE&-S4&Prv]Q00RiX00G@L0tOJzzY4ek[~(/=^NsAo^L@oFfB*~+z(4;j1~:nIzbOI&2p9tX@.W!czyJsb7*xO$@zVCD00-m93@z2B]t5&H5HbJ%1@2lV5C~8J2pAD/cl,nZK)_a-6a/6E0RsR4^G.%e00azw0fFvHKF9.%pa4L[d%yqS^G)qM40r$m1+o4D5HWo?^M&.10RUhB0Rs]6e=_sc00ayG^N8.47yuA4zz6rp0AK(:]]Q2=hwuUqKoo/504)qR?z,llzJdS$NB]r/zyJcg^New202B-A[uZn-Z!iD.lmGwzAOHVJ07Oa%5e:xn^MdJYM4(?)luLjFa1r,+^CoSAh@3(tA,QM(],1&ZybJ(8CEy^/%s:8wF%aAPM2s,_]7b+=M!UcOn1lMn0ssII"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P214

namespace DiskCovering.N24.Lower.B14.Leaf.P215
open Exact.Certificate.CompactStream
def code : Payload := ⟨157, "0RdA(3jzV19vc,ALPaJb1OQVrgylt0CGp_;)hVC:@(%XT1?:eT0F2_SKo^W$Q2-YO&*1=o@aJ__%m-~Y-oW/$=Bo(Z4qg%s.Oot[?.Dq_0MGyb1EZh,6~6/kUH^^Lc7OmjIDQBK01W?G:-M7aQ2($HiU0rqi1+]iA[sk50[d;4hkyYQfB*mb1ONa2@y7P5^Nr=k001yA015=5^N2kB006K515:,e^NNhT02m+t1p=E=03qH0^D?9g1X/(802F)x004)80-OF"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G20.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P215

namespace DiskCovering.N24.Lower.B14.Leaf.P216
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8MMEPZa]yvPAO_ZPA8!(%9-mGV^K_O$ofra/fDCW]3i1FBr~t,*6oI4xI0OX16+d7N-A3;F-ID9:NTN^6ip5f)T&4h~#tMK8Knx_TlmNoz0DzzZA_j%;ivh7vfJA5k5ETLv#eguN5Ctdzmjr[.lNFis02sm)^NlGy]sK6E=Cc$G01*/ZM*koHB!mCJ#RLDq^MWm8003^Q000Ca@y~&d5hw=$B4PjFCLjI+AN~P-0T7%B1VnKF^M?4!00IC1^HL2w0EvhH7:IxX000mW2,D3x]eS/X05l)_]sAz6@z2.u=D7LnAO.i0^NsB.0000D@yB*1pg*U1zyJC*cmMzA0000$^G*:&^A^2Z[v3v^^M!3Y003^Q]wN3llmq^&:-M1%^FQr700TGw001cffV59Q^NV#mcmMVwe*b@#Azy2WA?,6JfB#;t,~av(5dZ)W00H#=0;-C8^DFH,=c-qOAYcFg1?=s6fB)bT[=lw?=Bi!nzx)Dk,WE-60Dt?k=Biok0003W00U4G]+=gQfBZ@o00-pGiGL7)^G*#u^M5V,^6(E[16%)pqCy_5[QQKyi2wXr,~Z;c000602,i"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P216

namespace DiskCovering.N24.Lower.B14.Leaf.P217
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x^4;MMEMUV*n&I-0H!#[+SrK%L/#v^D,-VPyvX)2Js*R04hGfd87fV0yAI(].sSrKn5Vc3[Zah6#,I!qz0%8nJ=(:Dk&,eKQ1jSa]yu#C-,GDaph1APyvd70Yab_rU4lC1%.#kF-ERQP!J7(gML6zne:+g^Me3E1K/YM[~qqK=DaoR-2jVDfEb@u^NsBY0000t,~s+1]QjNi2mk:8fB+Bx.NyEnKzslH2mk-8zyH7@;^@X!KmgbOCI8;MfB*lY2mgSB-1KJ9]GvhsJ)i?sZ~y/92@OIf6W]-.pa0,3z#!J-1VqFC6ih$,C;Ea,^Nf0;]onu2fB*n7AP?VyqyPeV2900/^NoHy009F30FW:MH3R;uU-my00e/7g=Ck;j-4KgSR~;[IfBZVo^L6b=009l_0H7iOaX$b60Kfh#]?wi,^Nig)AOIcz0Ez^x#RL!kh/7-:0FM9sH~-?5]DeRNfB*mkA?,7207@rRAUps3$M66D6aWAK0Gt8,KmXCL]*VAR0k8l6s]8,^]QjH(2mlFxfB2XH9sl4HfB%4v@y@wa^L?qn=Bi*EKmnt@gZwA_THC-rfB%4TU-p4O5C8y1002Zp^Nn@V009911yxW"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P217

namespace DiskCovering.N24.Lower.B14.Leaf.P218
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x^1;L@-DTasV@nPz@dB@i^VRmlSXTqW_4#5&#Tq0^a0S0][ZaAOkQ3CKv*T1?+dGgc*P+]J.2A0BL^(r~s+?5B87&umoj*Dk&%@C.tyX0LLkS3^IyfDgY?90^Ei0-eZ+,hycR;pkgQn4E+HaWD-HyA[(p&i(nuC07xPTv[=f5]D1d/?Pm6!^NH-]00wve0y3_wlHz~:](t_g]!tJAi~xK8caQ*oLI2.=paK5M^K^SfJOBT[5C8yZegXa_^G,)RF#q]KAOJ7[^M~z1fK0#tAOIsg^M~yq00uk%AL5V=[e0q)JOBU#)8rrj#3BF!#]d)[0JA&)^KxxG02%,P@X:ajC2j(**t^f=S?xk54*&oE#4C?ky!,$E0000bKD[7R1Hb;wfB*zW0D!N+Bwz#q0w4ea^Nr;)^Nqbu000TU07[)fD~bpJ20#D+KmY(lNB]rj0002M@j=P@00n-k^0zHK1^%Q.M1%kU!~g&#kp@~)yTu3-CH)h:8xQ~hfB*S_goFS97#IKm0]]RKfB*tB05FMQ0m1:mX(^8!kN[OlegED90SM"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P218

namespace DiskCovering.N24.Lower.B14.Leaf.P219
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vTu4R74]pasXmO5Cd0G3qgPwkpLfeuAqse3t#?+^1hp#27nD0kO8hhKvGZ=G.rZC%mq:aKmn)&6Z8OTfLc=pG#C8WzCaoPKz2X^GfL7lRMa%:0C,Ic4Uhq,I]+F[Yzm.Qd4N@kv-(XF02.H,%GChb.]/:8-Kd:(2uJ?P[G60A5gq?k:jD4(K:z@80006Z-D[.)^Ih#Y[G_7H01f~DD,r+zN1y%R]KNnR]&0wY^NqOs000aA^GZQ_002PqKfXXf00aa8LO;(SL.^4[z[y@m002h%00]@C^M[f3,~TWG^A1?C]sOpn[?97b07Q5H^KtQf]y-.n1OS7,KZrm83@t(;us_vE00LNpKi=F[2ml5EfC93:1ONaL,~X6f^0=6h00sa507_3B%q=Tb3LWov^K0#Y1Pfw)2mk:9fB+Bx0RR8^BLom/E+zl~@y7P2=(/N:VkQ6oLx2DN#Do99&-RdQ06j&bga7~b;*IrervN@x5BJ0W^L1=J2mk.g00ble04+d(000rb0s/x4zy4w%07rZP0Ne-bA.@T-e_8y=fCvbW0e_2_AOIK$zyI;700A=O2(T~#Fb?:So&W$M01qGk^Nr=r0004h7zj#-STrquKmY.8000QABmfN^79aos"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P219

namespace DiskCovering.N24.Lower.B14.Leaf.P220
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0MMEYcVgNHlAO_[Z;j;W+az+3;p.MzQ0AMfwzvmL,LNx#w?uQE9z!Vq%0M!6s!vIi7KrR:r1qUDvBLGY/e1O#i(enUMznvxk?3woNLjX_8a.NDVD3*%@&-trmP(T.$5Ca4NfEZ8[0gC]@kOF7y0HuI1APoqp2K-~+GAS.!=D3/60;[luY9asri=*Q9Z~y=joB#j*.[4h:1?fU1G%x=FJ:mc%1^R:!!~hxq^M^cG00Dph@n8O)6_P_sB:(?L5C8xF0001J^KL3W@!8oOtI~)6KmY&+fB%3=f_B66[~W~0[5*Jdzz6?T]r~?=^A2By-46uL^H:c#&Lm&^25.lWQ854jx&QzJ5C8w.000dFAPk?F^DXrp:-M2m01WT]CLjPHtN/??@.#3+Z~z93$N&HTAOHXb,~a$M]RjW^^NQ-[c0%y)KmY~+0SEkp5CMn)p%4H95P(R50/NhM0AK&WL-wK9fCN9~2!ISg1gL/kkeC37AN&9,00-mY^Nr;w00TsS0H__vfDeF(00R&C1^TC4^N1~61i(Z8h!22:FaZz^5df7S^Iq-P8UO%4zyF8-2oMMe01yd;AR[bUDj+_r0sdkE-V=Pt4ZsB-KmY(o05~A30001R000(&2/C"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P220

namespace DiskCovering.N24.Lower.B14.Leaf.P221
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu4RYM~pasYxvAO_cRB;.s/ngBlDJc2Dz9UuVV[NVjD?Z-uA!ajf%APcAl:i[$ca2B)(0iyrsYmfoZlm%n_kQY!C41f(DtW@;8MH10qRw^VW9Vi1%vH&!ounI~6(qIvvSQbtJ05qT*q5/v2mxP0V0u,5p045-?07FCogup,m=gM*HH~-@UfB*ml006(h0FDFz?q2Sm6A%CYjvN307/Qo(NB]r/k75E-A?,peo[3)VhyVbH^NjYq00IOb@+UZ+=G$=X0BHbQ01*HH]_B)X5cE#_FaQ7m00-m40Du4p^Ns1ezzFCM^NprnA:aS-AOHX$]*$f%*)RY9NB]!ki3k7ykbnRP,~awN000X[00T(4^Nqzc^Nr(q000AT^Nn$Q]&NHm[~UYpLEr!W^BQeci2,N,-fMeLzyN:$AK(A_0_ucJh5]oq4t0rN^Np1_fC9Jw0]]R2fB#0a^Nqc[&-q&NL%-w2-vfJb2Y:t-fB*-q05*RR;g)s;0001w0RQ_e5C8_O2r+-Ft%w6e0PzA101Du"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P221

namespace DiskCovering.N24.Lower.B14.Leaf.P222
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s8x^7_R6[:oa]yvB5DPYE2*UtaE&x97SENkC4sZY2694v~kOiOv7AOG6LjT&_kQRUpbf5ztDg%W-p$AYKN&qn*pbl6L0~r7okHMUvqaegEK+ZD?Gyvs8fH_^(8c+d@fDC=1F(4[@R0E2D0CK/8&yWKgVWr@90:D8c^MCC-02Y7[fB*k=#]d8SlmGw#EC2uh004jfhxh-V1OOO%^Nr+4L-wH,zyJb307QfM^NX:3^Nr6j002P4BNPlkSRsNU[#/N$zyCe^?dJB[4FCuK=jwCqpkM+2066sO^Nry/000bs^Nq$@2#F7So$CmI^K0EZ^Nq@Z000BOBRxQXgdgT2L-wIp00e*jKu7/t[)#VgKZYVO0006a^NKe.2AB]3^Ns5~L=,PXFFHUtAv&l4A^t:eqCf&74.Qj40Ra*b^NqYs03s5qL?onUq(A=!h(D_I9FztTi$DMZAMgMG;h5e$y?sI;]v,eYgaiNo!~g&U5r_]w5DgFjVE@OC1SFL_L@~N16i5I7Bme**^AGO/0RbQXkOBYz01yBF5dZ)Ipa1?Q^M4U103t#EiX.QaAHe@,00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P222

namespace DiskCovering.N24.Lower.B14.Leaf.P223
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu4R755sQUGH!5CcX~i$j1IQ2,CO4?Tw11~31a7ymUtzviG00MG$^x&Sfq/Bofa&-fui05SX?5()&O5THgV^8hEk2txo+13(58qyU6~%~qpH+H5u2pa44JIH&?4hyccb0L!Qbp=D$NAO-8kgMOeS7:1XG0Riz84*&n00SSNrA~7HU)+7J[000pR^J@j#pa60I1poj4$zT8g3w!@nONamfKfnM8//cBq(BJ;6ga7~lKmY&%f0zIV0000M05kvR^Ns9WWB;eCh(81bH~Z!@05(7X2;&7j[G?1jFaQDn002M$[Y-^AA8,NxfdBvfKm&vafD1pw^MP$V9l!rQ^NRgE02)96![OfX,~NCB^M?vZ05Ko[t?=!8^F98_aDXr%X#fBK5&!=J022TK^MGwU^J1Ml^NOuI00A%m009;(^0=vyIs!lcj5q)QfdBviKma9600@hU^CoRP0]]U3U-rQhNB]r/0U!XxejolI003kk^E0#@t~dYx00=W/0v%*L^Nj63KolSU^NkO908#._=Bjc4^MaU9^Nevj0Aj"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P223

namespace DiskCovering.N24.Lower.B14.Leaf.P224
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vTx5Q$r:qQUG&92nJYa!Z83CIDikg]~$!l]vq]$V*pUUFa.dP^H_YO3_6Zc.?ZS2[6d9-i~&F^z!d%wCV(MafG7dqp&$%7m/lHoVj6~l8HQ1i3K#.i!hm3a0GjpyFJKHL0K*?+5ugH/0HJ@r-UM4UMIvFP^Ns3!^H=D/^N9sJ00tZX00qPV01E&B)Sy_b0uTTHLI3~=,~a,kfB(*:=@+yi0]]R2+7JK$qW_N=0ssI1005&tp*]iv0ssI2zyJYi^Ns1p]]R3NBj5k_zyJPVhyVaDfB*[C82^nT^Nqng01E-C4xm5)^MU0&fB-^v5E:K!KmY&z13&,J^NW%?Tb_:@0[LF-00aN~0Du8t^Nra&^M[FqfC;S^@-,K+=c-sh004LY0mKH#0Yr=e]eXtV5JNnN04MPR3d9cr1CM^JKmY$KcmM/6004=@^A45FQ6M-XJNySQn;3&ie_fPW;%9C^*Yf_XAOHd%07yXo^0zTOcdh?b0Z0G-08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P224

namespace DiskCovering.N24.Lower.B14.Leaf.P225
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc!5R755sVgOQ85Cc^bi$s7JQ2,xr0Kkh;._:Rc%mHiv2KE3-X#g%jJxBoFn*g0)Fa;YM0Jk6mBOnPzJs/i.a6G?ki(#*THCl_(kO60Fz!pFZ1Y[iXfCIzS1k(Uy3m?s3fH)sOyd)d/n54[cegFUf000DF^NoU#^NrF/00=kGL-83K1H/FTAOHeFU-qCW^NrI!fB*nD0EkEs2#^n;#aH+MfRF$G2:.]9,~R3xAOIpm^Nj+Y00IO58Q;$wAwd8U004.L^NpgE01d.c^KcD39/;g+zyIq1]$KzF2dn=8[2Yok08jt@5R;D@0Vx0h-XnbPpnd/U^M;IS^Njy100INQ8Q=;5AyEJk^5yPmzyI@9001B(0Bznt]xSdnk![:KtPv0Y^MKtu006(g^Nbz5002OF^M^c[8At#O03tJhDO?H-$?ak#=(1@,0G.E-]xARl07Jk3]y-.k.OD!JKnOek@/Ere!~g&Tf&d,B]&L.OtN-Ul5fPt=?x?:kfB*mo^NMjpiAB6W2#7!fh:(DQf5;CU0Du4(SO5WtAMilp03aX+.?lj:]6qi$cn?R70wOc.0LVgsm-e94^Nr_d000Cx^M.j&28FhN^Nr:@0G6^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P225

namespace DiskCovering.N24.Lower.B14.Leaf.P226
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8yOQ1R755sasWa?5CuqRibVh=tpFcyJ^Pm)8o&OeMgP;RFZ!SZfKvci%wP+A$O94p(1)N4j9;27r~uM^z!s1I09*uEeqal74NQQt5/j)8E^yBA7Vrk4?Z:ZPl0X1cBmh[^P!f-:0Lp+G6RZKN2;qbb/[b%Z0DuT47/OqJzwdwm5P$%82mi.bfB/DjBe)m.1SkL?AOHd+00bZM]6YXA002Gz^NsB;&-S4d@kaKR0K=(o^E9bI^IBy)A+GQLz&ykN5C8xX00LqE045*-^Ns2p0001Q@+SCpfB(Q+^Ns2N0001Y000Qg005AR1^blD,~s*sLvr2)-D7)BKzslH3-+NC=c#hpVgK+~AOIi$^MCC?03bjAG6Vns#2;lIfB/W~oI:7z03rUdhxXzA7Ki[.Z~/%wNH8D9egFUf0EhnK]1J!%cmV(ZAM0iJLH(ctLI3~&5P_GS0TD0(5CZ=J5dZ,ZOaz2B5dmC35D=;X]Qv*~y]0$,0XX~n0Du3$2mk.pzyYWL000n8[?.2N00Yne00JQp03sqJkcQ$wE06GiKp+AjjNphCQSblx9]:OUZU6uP0C^ZBcYQ]A1mpk--E0DnfBvmM!3+Qe06*3M0E4;g0z?OrTmS&T001!&02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P226

namespace DiskCovering.N24.Lower.B14.Leaf.P227
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vT%7L]ugsf&fB95D7.U6UBf;lmLCc$c!;~NPJ8G05li/1%SWGxA2KDzyBrx0r.cc9gqj45BDWN1F;WC1gHZ=-]aMfKr)yF0Jk6sk6-PLZ-%q85E@gDgU)%6hluc/Py.Cg09-=TSO8P]19,ry29yM.YQQp_/mRSNW+5QYWdSB,NB~4b0TC65gf._]Tt9:a0RRyJ346aW^Nra&^Nr^B0005IM1(dV0bD:lkpTb!001BF0C&IZAOJ!D1OOlZKmq?)[VfZTJZF#x^Nr@hNOoiY90Wh[FaPfW^G[870D%AhNDu%3iGTnAAN_AX^ML,E01iL=00]s9]DAlX2mk.wfB*/90RR8^zyJT(002@o=A[[V2mlBU002k[00=Bq0oV[#^MC7J0w4eb1@A&/1ONg7KmZ?j0SDsX0FZX=F6amV0F05u2;z)P7Ki[.^Nrzr000etNC1D_LI2.o^Mz&_0059D^IrwT^Moxs&v$SC-eY=C^NjI605$;Y^Md@601xs1NB3^p1-e_m5C8!o5CIT@01*)r0V0tx%5NaSfBjGY5C8&)0XP9J00-lT@.#U@Cx&.b03YoDLJLj)=.0FrU-rQgF!%re.G/zTpdaNm00e([0uWq001*KIHvj+,gunnqfB*mh=PI_=1O$Xb^NO*2.~RT*7/Q!+f&dTz0]]:I03"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P227

namespace DiskCovering.N24.Lower.B14.Leaf.P228
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc,8LsKRqQUF6l2nJVY#BqQaVt=~~2:OOu03cug7yktLU,AGjBNzgJk$==u02sgjB!D4ZfG7dq0,yY[Fn~=N2n3/5fJPt?Q6u@@kO-#70Kbp]pyNGA;mG?n!44z90Gjv!kO0f10bzhBH~/c:fGB[q3/]!jLP5WXDa;XP:VN=(H2;qq-(!1E-64H$cmR*;]z40X00sa5]J-PRm-nF(5#SLJKmq?*@lNml001A^@/Fb!^EvH15C9S1L?lBf2!y_]fdBvib]Ze$JOBWH00IzP5eZQM0kI$eBRBv61Y!SR#6SQ5fDHl=kN?M#0003P^NFZUw15~tM)&]slt2IkNB]r&8~?^F^GcU[004-l^Np9hVgLY8$N&HSkqB&OBDjD5q96by00zJR06+d~0RRTb[#,&)AOHd(^Ns3-hpflH$M/8-00jgIOb[IS03sp)^J0&Bh)6&G5s2?ru?.2u1Uvu%01*TU]2l,WkN[9PcY@EE5eb0k8g@sIPyhb[fB%3/000AsG5_HlU-qFA55NQb^NjAO^Ns3+^Ns7:^NH[8A?~IrB47Ri$N&Ha^L@*SfA^Mr0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P228

namespace DiskCovering.N24.Lower.B14.Leaf.P229
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8xju*MMEPVVgNNXU.XEKzDhI$QCI+di24H@075@pQvd#.(f~66FOUJeFem5)7ys1(KpJ2Q5)1)O4FE(yz!W@ol7MhL!lJkdp#$R5a).(i%Znfi0fGQ23=8Z*VSp(:&-p17GEfc&Bpdnxugnm.^M?Im08kPC6a-@(6yN]/]!-#(6bJwR0ssI21OLD!@(D8^20#D*08jt[cojSV^Nd+G]Qv+P1mFMvNC*G-^Np:OnP32-,~a#nKmWiv0YU+Skv]+cqyPK[,~aqA^Ns1:001ZsfJz1cq/E.k^3Clv=*+F[0&oBSB0vBD@W%F[hyVBVJOAbg&+q?Lj3592fF6K.Pygz60g!+L^NnqU^M0ef^NMXl-2VMc0bU*d];Y&cfQ!HZ=@:i[pdtbP0SABlLI40L000U6fNp@?[gisR0k8k_-s*kNfByIi00dB55DWwk08l]S5C8w*d-kCCNpFil2m3$.CIA2P-3LJN[yxUA5Eg(3fB*jo2l(,D35Wss00-Ge^Ns9)0002b^G).%^C#@@LI4fl^KJ-,]~oSC0Riv-"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P229

namespace DiskCovering.N24.Lower.B14.Leaf.P230
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq77[BzMMNSSVgMsm5CcbW%SQkhPXHfppQ]$33kCl%Z-%FHfBeh/^CxX,UN8lVeuP~B0[Y(:0jL8/-]aMfKrEO90Jk6mvtS9vfEqtw+St@8mY]yzU.*d36#4*MAS93g0LcIr29yM(YQQp_0Gay$]==KHF)-_S]3r.#cnAT1^9?k~^NeXb2ml9vcm#of]Wt%Z.Ny1C^1tmt01N-B-1d7.cnF@?^0.]d01f~D0U3Y*5)nWEs_KMH5C8B8^Nj9I0w3cL^MFel^M#E&^NrIxz$CkS=DV&eAO8:k00IC87oY%Q3V(0@009R0tOtmIzyJgy0006&713,20060C00Aff5E*I!fDi^P*q;v*^9Zf303kpB0wM#zBOpKkLM8wJLI3~)U-Y6V0006a]sJHd[=^vt0En~y#aI9UfdBvh5C8xGKL76+KmY(l^Np!P*8l)rzyJh90U[asG@eo:^G*#s[~*aQ@l!sX0wVYSBU+#U%02)8c5nax+5g?uGymri05u:0pMnAs1O4*V0RRA;H2=&U0sr@QAOH]m4NCw34gdL&^Nk%m^NqJ#,g]Pe*Ad.SUElw:09sH"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P230

namespace DiskCovering.N24.Lower.B14.Leaf.P231
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8xju*MMEYcVgPbQU.XHLzDhg-M2rA?]&EH=-TkjM^4adI:3_VNFa;YM0I*-EE1(X:Fa;kI0BHbr3rGOfQvjS[.N:G#0XV/G15?;0d4MhQ[A[68R8mlZL-,AC*Z[y9u:drRAO/VP05qT@16Bc*AOy$QH_wE%iD[&P02x3=0ulfKh~OXSnJ54NZU6uOfG6*P!hh#~fdBvh5C8xGfB%3-^M&/r^L~B900KY%03,ka-64BVC-$Km2:.]DzyJR=zyJV45C93l00b7#0Eh;(1b~2mh!6k(fdBviU%UU-fB+bO0_uoF0b:vV^J~&P001IE5Urp9002$v000pHhyuY7&-S4V/l_o!g!upsF8__W0ssI4^Ns0Z^Nl4$^CrgoRRaJ200UTn[2ZjQ5CH%G0?k4t5C9P&^Nr4J002P4L_Uy/O+)ZN5C8Z8000mG0xbXm]?9~~00DRZLtq5,KmY@t^NI)v^2P2mhTFgY5Ay*LPyg#z2-P7L=I*!c^BYNf0RR9WPyhk^05u3O15ki8zyJJT02.S[xCj9Ni~t(72!Du(h/2%*0aO1"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P231

namespace DiskCovering.N24.Lower.B14.Leaf.P232
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv8WIl)MMEMUVgNHmRmVn9UP;d%p=sk^-XMNt-s9m*r^?vl^NTY)^EK[P?#B+zAOit?;sR_c?3woNIA98Yhy/m[fJh([Eh+&RN)SITDgY:o9];Eq04y*C;f;pXiHJxyxiDFI^K.Py0KmWhm/FK_5C1@C001IQKm,5/0AX!FMIrzISV8_SJOBUy0EZ+X0Tz$^us0w8IDh~EN&o,d,~a#fH~-@uN8kVcL@h!lKmY$J^Nr?^0WDlNMgQUeL-wH)06+ib2mk/U^Noc(NY=enfB%R82mj/2006)M3=88r]sIyJ01Y4i0000/000q*^KTto2+]xl^Ns9n^NrZ+2m*rt01N.3?GIF*]Nw,s%eMdjpm+cP1:gVsfC!KP^6TwK$N(Due_hB;0HA?:00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G21.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P232

namespace DiskCovering.N24.Lower.B14.Leaf.P233
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p=;u9vcx4WMm?E0]_uq5D7z65T1kx4G-iaBmpRZhyfNDrk+3-r^?gi43MG1Rsl933;C2[2edzh015Aq6)A!$^Ktey3BUg(yZ@H10Db=lZ~z,/FCYRzDi_fd5Dh]Bfbjq-fO!B@0dxQafVF@^kHiEJ2dwiv]~!Y:lK/S&06c&N#d1IrAp8IZmH~A1c?[%U5&$ZfMaFx;5J.oIejpUS0Slhl%1^/1xDk:8.bMEeAqM,6:%fQ%5)FU],]pW.03d8l00-swfdK.x^NsAiHSYichyVQG0tV0,0G/ZN01!3+^NrO+06:AafH$srzy1OZZU6uO=87Tx17H9L^A2r22pfO=0^2B5fI!#;AOr-f*fYRj002wH5H?931ppWTz(KG8fB*P=o!^gJfB((^01E*a5H:Tw1:hhM^AjaJ8vro:1hfDE@nCu$=Bjb;[~Uz7U-qF03@w5r&-S5z^NsA#zyJpl=JE3YARqt#C*A,6f&c&V00lAP^N5z*00CeBCJ+w*^M_b]0kARu%fmnbBM.,hE&u=#zz_T[4dbw1vj%qn5D+$Q^M:VIJOBVkzyJP3yZ]6I1RFpT0PvUi06?FP^L9-~00IWz005o?^L@PlC-uFnK:!3q002Zp=Bjd800Ol0fB^g)0T6,r5fKvr^B)]M0RQv.zQ9so)PMi_qCNlu!TJIXZF#B#^Nrn118v]mFcN;P=B)AU0u7X^$;O0A000O,009v&01FcEPYeUR0MW2@^0Cc4jsySy3UB_j1ONml^Nr%cJOBV6^NrC(2pd3yhybt]h/^OPM6U[6MK_Ni3-+NA6Mz5&5djJP0E/Ki004jhA2/5PL.S,NM6:@^d6+Z2!~eh^^L@sO^NkIgfOqI0fQbM9$BJkFiQoVL^Na3!@kgwsAOKhYL-vOA00zLs^NAWf^Eui3^MCC,0NutPmkF;d?8f$-001lQ0MTCX03)CP&EkFl0e_d99]~?n?br4%Q9j[R07b0O2pc:A0]]d7KtR^4^Nr1%0s-o#005vT7yuA9x9^V:f[I?m0=Yu"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P233

namespace DiskCovering.N24.Lower.B14.Leaf.P234
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;GRy9vTr3Rc0n4V*pY#z%MgahokJ*!TT.c1skpaeL)8RXl($H^5zfJxqtQFdyoRa(1TzA1%Ys=fB^%Xf7T!oJ=A2H[-oB#0cHWY?Z;9AAF^(m3lIf/X#i]htos2Lz#EbP[3vvf&5#0bfPeG?4S).W-R9;y!VQ2hULX(9kP7jD+#djiV8j4?h8,n/0R_u7^Nr6r/m-?_00sB^zraC:N5B^1!TtgaWBva#06+jB058$,AyMD_]/c:6i3^V#=@+yU@%8qca3KHx13&,(KvTc~2mnL/zyN[aKmad*^Na6D0ssGtkN]Bd0ss&H9]~UX=eluyP#^Le1fVV-0s#XMe~*9!KmY(lfdGMwK!^@_PzVGJ1Oh_r:N)=bjBr2y3BZ7X3@ysu&Hw%akx%^VArSroZU6xiAHV.nHxB:+*8P6;^MQ:!AOIi#^MCamH(+1?Pe1;wzyJT@,~a/_^L]Pm4[6=)Prv]G#6SP!zyJO~fB*ydKmI?d02B,acY$yK?LP=5M8E(4g+KrV5?#VB@_~B$5A*-3=lO8lfB+0C7/QflhWCg6Arg23JO.zZ@?$i?,+&1xAOIG(kX8lYi0A+acprcF5C8xC@y7oqpa27i@y!:%0Fw40c3AiTKgaL[F1x=5mw.o:9pC?sAK,!z0IxEj[~(/x00RU6pg/&xKmY&WD*?%rF#-f.5I[Uh000RA1V6+;C(S$ryg)/i@w)o9!~g.&pdbK120#D*z9^3#5HSJ(0Rcb^0D*[IfG+_p1OyB~0ssIE5C5I^0#N[l-pLzJ4c1[J0000H00IUv03hH8KoAfyI0*p^1Rx:(5fB05f6oz47:R(01QG!Q7/R&902l_eL3jLo#QX$AUu*-z$9nGf[(NN703ZM7y8%uB9soZ![QzYB5HJw[000P!^NrFt00Bh.005SNcvuQ_AHV.r01W?D"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P234

namespace DiskCovering.N24.Lower.B14.Leaf.P235
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(5CjB)A^4wRMKmTOa]xp%2mmu=NkE%[6er110I8If0W]O%fFJZxPyq7(R#aA01qdpr3o4XAM/Hte^KWf9kN?Q9E.gYhBwzjkAOsKq-64%b1R(&g02llS5Cczy1k~.8=FV~L5CkFL**ph)0H?Se0001yrUB)o@aI-s,xdL=6aGK_^D*?32!JMk;T,K#;*HK=03]Lw0IHUNA]xQ~006L!s1U8f03WY]NpM&-u[@9x@&[8[4Zr]Yf&cyjAZ!3Z^L@n10RwOU08kTv2nZVi1ONb,KtMp)zyK3~0ssOAHvb.0=h^WQ09X(L+5%1y0RTWi2H)f$y(QiO2sQxV9hvUn5+UFIL]bF+ia,DWxTk/KDj*?u&-S4&JVZruA^bd5h=/Pt7lC*PAO2)Q0*8PeA^ZHyiR2~%ke7&v]z3ouU@ja*2^$_f1PzxU0RWBwKmX.g=BkdJ0tVCj/Jg)]0w6md2ns=g0Qi=H&ja]C^E;S!NnoNsxKF=HC;F&w^NsB)Gyp(R5D)#u2m-@R19zf$NDu%75C8!Iej*^%h:(Wj1VnJ4^9VS2^Hp!FuL1x6[$$9kCJgU8]sEBSfQ^;M07w7,[2z3&-9;*DmWTiV1mFM!0077=^M!mo9sm4cc!Gz3^NsBU000RB^NkOBf1~=y9dCgFA-16v2/D+AAbtV:5I]fw5CBa~^M:AwnqXid!O#E(f7l:^000@?LI3xB06qWyC-)K(@hJA7QZN7ah-RS]AN&X*fBtXI^NsBk0000TzyJZT5C8wm000]U,~a=416;o@-Wq#PfGBTy03suY0D5J:Og]Vo?TYrA4*(HA00=uMKdG4b07Li-X8[~M.p1w;fsg.H8UO$Tle@:DhyVUS0Rw0e04=?&00.iqd-kClzkndv!~h3;CH;?h]6Ppb&:]c,0]]XBHUI#i5C7-0^L6bv1a^=lFCb9h^NsACzyJVe8wpg-5f8io00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P235

namespace DiskCovering.N24.Lower.B14.Leaf.P236
open Exact.Certificate.CompactStream
def code : Payload := ⟨313, "2;0^:]]aHI4+-efA^4wNR76xGM][hO!-?.YVIYWl6%2(!VF.(~A?=sFh9D4#SkwWKq5u:=4xgY4)ukFBfbcPB^CQcC=0.tsAd^oH/KuWOi2:#R&+p6JQTrtTBpUz*0)uh=0KvA90FVr86aWo!03AIDgdiFG1c31Xq5x~*0*O12izEReeB/Qt4IjvtKlGG9=1DSM0x$UzCIPsRNHzcy7/d^c^Nr1Mm@R=L^L;FA0bL*e5Ro4MZ4dtx-xGUpgJ1v-^9$?_^Nj4h00VFTzyY?@lK@A@2sZuzzxWT_z(Kb5!GJ!$^MSBK^Nrzy03dA#01f~!fdK.x^NsAicmza[2!LP7AZ,c/Dd3.$h:h;f2GFPg^KI%qKv&)W^KxlG06)+_BndbGMF2!VOMpZKwg=4,^Ns9#^Nr&n03d9C01g6BfB?$w^NsAyIsgC*Kp-TczyJ?21@A-G7ylms.a[7GKm7y$#1udPzyJT^000ZX,~a+X0u7)c3I%og&/767zyJOp](ysR5CC9*W9$SQ+xK+-yI,In2H)GS1/#%oAcXz:iMWU01?=&N8=:O&HbcMw@y70?L[V1?8$Un/0H6p6^I[Qw2nZX0jHCF300LqF0sr?j0Oi1dkv].d0]]:Iv-Y7b3HSg2^NsBUfB*o2007t*0K@61A_ho]05!k:.CgdUKmWkPyZ_=DfCK-Iz(7Pm=BnN_es~lP002w;04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G22.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P236

namespace DiskCovering.N24.Lower.B14.Leaf.P237
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x]_:RYM~pa]xj#AO_ZQ0Q,2ANc9zH7yr1/]n3Ca&-g471o_V)bO2*O08?v?G~f?u095?e]]t7)]tEAel!@%0XslH!#mZm[3_C1LQ~.(YDL=P?a0m(j0wTZ~7@b[?C.I1-0Rd1U3^IpS=c:eQIdDif(KmUQ0J$Ii^Nl_X1b?cHNB_;p^KtDw06+),GyH%6@.#TaFfafAzx=CPA?,v(00E!/001C:07O=SHNZdsA^Jo_NBh76!~g(5000TZ02p9V^L[CH]onu3^NKc/00=wOnTUu0L-wH)00BS*&Yo%BKfnF^-Q#.MZ2$lNfB*mk-D9j)Ktq531V8[)-2-1L3D_kg^Na61@kaKT4Da].3BUjVpg^D-zy1Ht^Nr(s=Bjbiga7~-^NsB-.NyEqzyJV$00Gvm0YC=.!khpA01y1y^Ax2,00-N~JAnWI2mk.1-Q_)X.o*Bu003YH4Y(0@0s.rdAR.5l^Ns9W00067hy:tZ/TIOBfBXJF3=qFPAS0Uq1mXZ9(0~Y#96#It5+MKqArSzI0T2,U^7~yp^G=^EP+Ps.f+8Rj5fBE#01+SffBXNi]DedR000Eb93[FJ]]PPb0iXZh4M+e"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P237

namespace DiskCovering.N24.Lower.B14.Leaf.P238
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8x]_:L@-GYa]y8@&.$5sKJH2dIZ0Lk^K:%~13(5Vzy.Vx)Bsfe0e;sUj)57lU-Nw!0B8WjlmKGnKv1X(3VjF,Q~=$zT2=q2#1!6Kh#]r[pc+sC6#(PPKs2BOXY2xn0OFVgG_smwHUPyy0YN_Oup_G#6CBH/4S)2M^Ns1-0009Y5C8y(000pK5C$.J^Np:O1V_vl5STy!^8NF?^NejfL@[OFGr)iVK!N_w1V8[-=Cg6x8SoJQ[2YY25C8yY5C8y*000pb02Lt+001!W^Nn##2#^tj2uO&4h/7OzcnEk9Ogsca2mk-G00=YQ1V(rW(pXSHe_C/&]]R2r^M*nA0FR.~]RjX61Reh$LI45)^NkHW00IO50U$sCS@l9j]XhT!5BL7x0C)fVh/2eHZ~$;CMt_eSL-hp]03Yx89smE(L@[1r^Nq%Q00=w~i3muDz1x5Q@y6uc,vJQjL_y&RC4~e-]r;~R00ICb^DXOq3lo3-KmY&$06b7jpTGb701yBeA-I/wAs@$^0ssUdNB-M2fcOB2zyL%;0wX$r5)3E+fA]]tkAMIC00000001%x=&DBDASNH*]$c.CfB*m)2_A$F00-Vb^NN7]IA@2A,M]~U0SAJ/"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P238

namespace DiskCovering.N24.Lower.B14.Leaf.P239
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc/9L@-GYg8)K95Di#oi9rBpqW~Xo^Me860MVaUD8LlR^LQ-t8ej=bm-#.a^EmB=8GtDZ1t5*&-1)kHsr[U7kO8OwumOGsS_Xw:VyQ=;Qvg#1VW0*sYypjcq]=H@Kn5ZK2Mz#f(tr$D/opm%8~%Wd$RxBRfH)frKixn7]fHt60/vKm/Ar,m^M&m=01WT]0Bt_34EcZmNJKyW,v9rc0l(k:M8p69bN~PuL@[1L@y7Mu5D)+dfrteHn0$aA^2O~u006[P^Ns6F2mmHu5ikGn5dZ%H03ZMPyZ[/h9[FDCAOHXX000J2FaP+T^Nd^RfB*kC5dZ)W^Nq4T^C)dKnHBH.ML)m*L@~K%gX91JKtKQl6aWB70ssI1AOHXYfQW@Q5fKm/gZmN;=T4Hr^J~p~2$J4;KmC9J:(T&fJOBV4=Bjb]5I]smhzN*;@wlcQ^M,XY01yHH4F4biT^xi/3J3?=fCNNO0FV5H2:/KH^NMXe00-:GvVf2PA=BEhkq[k90RR#Z+&@D#5&rN16A%CaAR-4m1Vn=/NCHFv0bD/-18=HV1Vj74)I.OP,H3:eAOa#s07w2p0RS[vApih:0058x01*QKM(]8I*bo3jApU^PF#h+.^AYVl0Av6EA-^y$5;TNP18=Kl6~F*U2LIq7c94Vsdqf080Z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P239

namespace DiskCovering.N24.Lower.B14.Leaf.P240
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L@-GYf&fxPkPUcXZ-4n2Ln]CuV;IF:0I.LQ^K/0s27nC$fDH~n0+N8N(da-GFcnAu00y8B](ub$7L==6YX9lrd:_Lc2V;+f#Zs9:S_YaHfCq=80NDT.Bd[Ib7Qm@y1Iz,mJ)j+6$N.)W^5B(1FE0rO+Xl,J]/z=K0kC)f03*Ht,e5oi3J8dZ5D*a^0RjM#=E]Qp^NoH:051U?07N&y5X680AI2a60ssI4002Mozwi9u1N-B~U@bx:6Mz5K0000407QS_]=;w-yZ]4WfB*nT5fQw/B0:[Z2BH8WhyVZp006i6^NQ0v]1S@MxBvi-:@PkgQtx-Ff(YCI0D%wf5Cn*T2#5#(A%K7ZK);V*3-+Z~00KpP01,SY*gvrV^NhJ%zy)Xj^IsK.3=HF.,~aw[00067umEZz=IU^mpgaHn051R;2!#Xy*oc4t]]OlE^NoH:0096W0Ppeu9LPWbk!Sz@@x]iRfB(pb004mh]1@O3JHY$=umAu72Y.u/fB/92^HuFkT7dum0s-?KfQjN=AM/0!&,eVofCqp7c!&T103ZN&0001Dhx],v^F]4E^L[UK03aj3[Tk,c2minT^LK4F2mgQU4_bssg_;!*Cx6$NCIA2-^NsB]5C8xHzyw4g07OJY0a;"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P240

namespace DiskCovering.N24.Lower.B14.Leaf.P241
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x-//R6[:oasX09kPTO0Z-4.Ary~F#/Lz!+!~o*^HGlL+e&iYe[OE/eqX1g_KmpVN1mgf&2S6?Ei~(*yK;/YV1,/j+z#2a/1&-od5&I)B1Tlatg1K0vDHKaZ8E65e04yL42_l8wWk3xm@5js=G:[&kr~tKq8Xygb5)J%,hGbG&^Nr.60003G0J0GP@D$db[v;F31,t+M24DaH]%5/Z0077T^Ns4v@y7i.j]pfL2mkkY2mp^X0006Q002Y[AUnXo;!bTo045+H^Nn*n009911TYW)*a!fK1b]*PAx_gA[~Uye005AD00]@)Fo1%9B47d@AOHRY00KY&000f(00JQs0XiUHpa1=@00e)f^L^wP03bpCW&^Jr!2AFGfB*=H2k-n(0SEvH^Ns1e000ON1G#^!d;)_S=DKvi??gNc3f_+!]%8Mi^Nh7KzyE0OzzAc1[]#f7z#t,FAR/Nb7$6xykq?K==Bjh+001BW5J4g?VqgFO0uc~=7h(@q,~a#w06+2t9&6wL=BjbL3-.Gqf9HSz7r+1nhr$Ai34i~ABme*bKmY(B^DG5?pZy]~5Lb[_pa1]+5dZ)E0006102"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P241

namespace DiskCovering.N24.Lower.B14.Leaf.P242
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x^4?L@-GYV*pY@kO=Xrw_=y2QD%S,0)+I75Cg(MFaM~I3v:W%2H@t,/8yuY1bV-*?:7y2fDM6v8xBAU$?y9nLIqG19DogvSSlR?f+3*5EENfa;4S*tAOmFp0+~QJOae3P3p0RrY=i#g0tx&8fgs.aS)yEJ01$(~h$sMnfPer9005AD00]?P^Ns1e2mi-2fB*.?LU.4W*bo3f]$Kz9^I[5^^NQ?^003tH^NbNZ50nT0000Ic0006A07OLegX9E2]/fhL^K^@h004i#LMRY[oCrVwtpES+5&Pd!!av]w004+mfA=%pf+:0=;^oqW!~g)@Z~y/NNB]r-f&c&rf7JiVzyJOJC-$L80006Z2U=nG00IC22mlCA00=r:[?O0gf+=TIe^!2h4*&n[]~,VX2tWfYCV:cm^EE^1004LY1S9__L.9f-AV2?BKa2nbL-wUx^JDD=zyI@8h]YwphzHpK$Or%cfPjey&HcUo0C)%gP#@Tiz(fQm004,9eAT!B0BHa3004jhB7lGZzlZ.;AOa#o07w2pKfmMv^M^d35CPurD4-O[G7Ydo7V/ia0000000J=u^McKs01*fO[J=p5Wsm:/!~m[U^L@PC]]ayo09yY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P242

namespace DiskCovering.N24.Lower.B14.Leaf.P243
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9vTn_RYW5qf&g+eAO~1rd=H~QlL!F&Df0wO1Iz#Sp;~^RkOj~I3rGOd)&Dv0=Pg.72V;+gZcrSQe&k(10nC660@p(s.N#;POA7oMGRm:6l(a1CKsulY0j&Uge?3pO6,j?$bf66o%mT82Kn,96SP~8X!Hgx?0000h^M=ts^NkNX000HQ^NqIrfB/O500=Wx^NMXm4)@Rv0KfnM1ONZzKmY(h001lm00:Cv0Emc)^Hz1d]eTF60Uz)GaUlQz@#gs0KmY(&000C-2tWQnga8BtKmI?K00amC-lO^dK);h4000C+002Zp2mk&+fB(z;hyVbGKnJJ*N5DV.Ktx1B1VltcOh5ia^NqPY^Ns3C5dZ,l=Cb1seDME300JVgKmYz.cmMzB00013P~Pxyh(+%JH~-@-5C8xC00008^Np~*kc5GM2#5dxlYjsT.p2Nw001Ze0ub2v1R_5i[@te6N*n+GfB*mi5Wj$jA[t)*A^Jp)00bZaKmY&o01BhxqA~ygA@O1Z=&W(/ARq!C0stZazW@Rp0]]:ZzyJHDm-dj04FCP?5)j!3[49jA5C8xl000625C8y&000pZ-3Kgi07Y6KAN#,nNb~=52Y:(m5P%94brJv&^Nr2C006*8007Yd009sX00^Kg0T1H.,w*%*5dHs/09F$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P243

namespace DiskCovering.N24.Lower.B14.Leaf.P244
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L]lRoQUG%?kONm:,x2r$!%P4?WIlls0KmWh0e^~QU,M80gcg7dE[SUVeA2)VMW6!*AOi#bfgqqt5efuihyInQph6e^09pVrIRGFe4x?alL%]Ak01mj1Dgd(R05PBrGU==MU^/!-0fGQ1zo,ca1Ixle^A4bh^J(orKmZN;^NsA:0000F004%e01]Z3Kl/~:]=;%r003X@^NQ@000E!:^NWEz0057@]^=*7^KN_B016KO0A1uDB_4!Kd%VB?1V]fz@W$$%=BjIS000XP003Y:7::XIjQI!PPypZg03.+I2=HS$5ZC^!D*yljAOHYD][MdT06bp*2mk-0#]d8S00DpjkN(s/0sjBcLLdtPL-qkPfGh^AT7duvh6w%u],Ot.Mcx1=EC2g^fPe[A00-l,0RRPo0KZTmh7$k~EC2t1fB*:yfCvBbPyql2F8_[V,~GTMKm:#p^Ns8L^Noc:fE^$Ee~5sF2#fzX0B8RJ^MCI/;Y/+%=G/P*06+Tw2ti,~^5N^~d.Xyk0%8h]L-qd;fGh+6h/70yKmPnc^2Pl-4;zGK^NsBu04abl[,%7n$N.70?gsXqKzIND"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P244

namespace DiskCovering.N24.Lower.B14.Leaf.P245
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws,/R6[-jVgMyXkPT-N=hE=-Twnw4^D2*?]N!G5Ie-u*U.+~p^4sm$1DFEW.?Z;C/_ZBka]yTHz!v^IEdWA18GtQy0:F;q3Sdtdrcx~y8gj8zBmh]zum+R?(m)B10ipH)TEH4)2EtST]$L9j4KE1:-R5Xvz[z6lXai6FxWE7Z-lKa;cz?%[zyJUNS?xkGzvh4R^Nq/S001xk000pP^J(%pzvln^003Bj^Nr*@000aB^Nn$QKl/m!001$c^Nrhp08RJ*$QOVBfB*o0&OhJt^F;ht00Z6s7GOdE]zE@joCE^z^8MU900Y235Ws*$q91=@15p4c000W&AEFI#@kzqWYyaPW^NqYr@yCAcfCz^);**8U5&w^yF#!Pp01yA*[2hkD5Fh]l0ssI2^AB^Y1Orij;*J7400AHP01?NY2miwWfB/C20H@cE0k8i+^Ns4%0004R-2.Il2!HM+FQ5&8cmM.:06-[UfB;))xIrp+[QR_D00aL406+o&fka:c0vP~ky95DXh9&=i00030000mH^Ns0j00DRh1sK2p01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P245

namespace DiskCovering.N24.Lower.B14.Leaf.P246
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vT)BL]ugsV*oN#pa(Z~.e*3fQGgG(02+%[(Vv2e0JvZOy;@zskOs&A+CT-7U/!8=3xR+A4nP[U0$9Ko4L_jdU.-2zcfdG4Dk&%+cP/d_fEkbh1:*o*eLzPb49EaH?no?DKnsup@.%S+IcP]X0W)ckK:Ppz002Y-00h6_089Wt^Noo,=Bjag0T2lR]NS)5=%]hT-3NP42KWE^fdBvi5C8xCfCvBx0Ehg5,T&AK4_bs7fRF$H?ZWo8L.B%YKui8W#J~gu^NcNj00ay:1wh0A5TJ-N^6%^Q,Tyd-Z~y+[0002D6MO&)KtMo&3-sYr^Lg./Fc1O#0RNB:00]#D-II$;]r_hew*UXnh2Q[G^NsBl]D000xBw6L0vrGTAR+(&C*S_806*_S=BH8Z^Mp:z004Xc08^J,Q3;nE^C^1B^Ne3QE_6);S!aL%vrqnVU-F;60uTTI0Zsq?5C8xX03,iUNC2V&NWcHU7ytkO0001_009C7KlK0rrXT.U,~a)*0006ZL-xxx0F*ySsDJ:7009yI^M&iJ5dZ/#i0/:~0FUi~]D/Sm2mk-FfB*o1^Ns02002l2e7S)D007Vh]D2!i*u/uYgAV[y=BjZ@009yL03itx0uc_Z5eWbP^8N2DL[Q%BjX-0?5TJ+%K41VX0058y0T23!AO#QtW*@7tpa1~6@8@OF6u*D_"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P246

namespace DiskCovering.N24.Lower.B14.Leaf.P247
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8G(-vMa]w^#5Cd0Wi$wq!QUD)sL+XiU0~[P5#J~BV3-t*T5E+0el3)scpbQiNxd]MVOaVwA0AiqG6vzNHcnGAxfGOkvvI5EZXtcm+vsI;j0AmeyESLhH02KWIQb0&hpav8G0L4H?F^Z6Y=C40(rJ*3,0F33q5&![bAOb/iKmYO^NJXFkLP!J%L.^4~K);V*pa2Mu000OO5dY^i^4]$]L-,]U[=jFl0UrPVaUcKymw*5P5a.AiQ2+oE^0DnZ8Uj82KgdJ;gaAZDn2;7+[c-Sj^M:s?01zJk;E(M*9sr?L^NnrV5C7#;0MP-gA@M]-CI9]bz(hZ~^GKOD0P+9,14sY:h!2Q:0T2J:^Nl@]fB*jf5fA[xAOFz-Jz=Xk!~g(NfB*mfga7~lfCy9l002lw0Dt5@2mn9-0xSRkBnSWiK!5,Q1ONa-004vJ00/,p^Nblh00aa7LO;(OgaiNpL-wUtKmbSr00ck-01y+vL[LfX0VA^PgeMRHfc=?E0UrPW=&Et.000E.KmbMv1Vn?TNCHGefJ8(.0z?N/+(di;5a0j*ks$yO]y,4[5djbo5EB28=h^_a^NoE:009CH]cs=wF/+R==BIV+CVj6D1ONa6U-qL#005EVxPUQ$=c-k,L-wH-3%~#T]b/!Q^N4*b^Nr*i01,#~0w4Zh[T@s^KmY[PcnJVB^NpoD0005s2ty!1A^fO9]~]m&0ssI3U-qFhKmY&nA]-Z^AVOdO-s5^5,_DFk00V"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P247

namespace DiskCovering.N24.Lower.B14.Leaf.P248
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTu0G*l)cg8)K95DiCY.nSy3rGN+9(x=SoA=v3S02tr:08)4LQa^J)FaM(e50d~/r2u%K^I$bU9VP&z5[Zy4fGH9HWLN~rM.4[%0Wx3-fhZ%Km-#aTemp:E=?_#57_MG4CIF?=3V%QgFe)nm1dRc;!$1sF*aI5;4E_&HWKvoZ^K.$N031L60C4~S:WjbtKfmbz-P;Ok2jBnyFn^C6wFdwI001HX1ONXZ2!JjC^LA_L5YPYrgt7ks0T2J!Kml.A07M7[:-M210%9T$0cBty07OS%-1P&W#8(ghD1ZP2NB]%?fB,-5Km,Cr2;x]o^Nr:6fB*kOA?]6[LGl0MA^N0j0s-I4AOK(h1Ofm5Kp+4D]sti+06+2p1OOla]_uoM0t5g7AV2?hLI3-XAOIjD0k8jH00-zF0sr@A004i$^ND1.000BO[:X&!U-p3T[~Oe:3BUje2LJ#NM7#h1zyJV1^M0HM^Naku000gDKsNyZK!Ah*zrX,MKllI[1ONyCKqLT!0mJ^RAsqk!u=C;e^9[](^Nejg001A~L_vm3?E:Q,5AXjNfdBvq^Ns1e2F7:~5EuXm^Ih%=,~ayp00U0&0DwpUB1;Y^oI)Z15&r+]5%2%@Apign00030L[QHTCCEd_5fA^p=BTmg^Np=M000l)fssJ~-3E)yL^Om-7z)4u^Ns2N00=K?0O8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P248

namespace DiskCovering.N24.Lower.B14.Leaf.P249
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L@]VcQvgCVkOfC)#UNk;VSo:_J^KoxFfae2)F-RRQ~+&%OaXD.0?$E7FaPM6g!BMxb:vb2^I17PpBMt+$OPE]0VY5t(9j6,0?lTlH2]wo0KXCdO(QtS66s]B17b*~kOF7mazFzffESDbGk?k~U.-583~B(pLP5WX8O(x90ssF2AOHdY^NkHW00II3@~0M@2hV?9h/2eA*nj]C^MCC,03ZY33En?e96$g7Hx2**L@h:Y01**fKmTzN1-hjh5D*~%AOHXP0000HKi~xdh/?@gBDjcvVj/._fB*mJ0000K^NRl60006^00aV]00=ad01%-o03uQVA@e3C:i@=^n7]:p2LJ#6=xTB80UrPF[49jBumAub^C]&!^MVXJ00JBT0U]s(+8yKq@y3:(0Du4o5CDfj-2*$(00-a%0DuSp^G^I&XMq3z003YB5C^3E1Q:t,h:!pXfdBx22ml9!04e[i^Ns2O^NgFj[df;t002L~]R]vE0)PMi:n]KR$y[=IfcO9Z5P$#x8~?^~fB/8a01x-4fdBvqm-jD^@WlD8KmbHP022?g00FT8,~bLZ=&W(:ARqu80ssO45&]J_B.%n~=&Et-AOHeC001Na00037000Ui002Y)Ko:*+^Nki50RaQ/FZlrg0k9AO^Nods^NrI:0007efCBUcL@fF!0Du4f$N&HYKmY@k001Ni2OQ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P249

namespace DiskCovering.N24.Lower.B14.Leaf.P250
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p)+t9vTx5R74]pV*pY!5CcYL[9?:kDnJA69~2n!5Xb-A^ML[p0n7nS02][Tet.&x/Ab4*m-#dj0H/=vi9ix2?dLF@1Iz(P0W&BEt4*ZW6w3[_0ZX(%DR#4DPy,480AipdESLhC?Z/y*nUn*85)J(T,]c5h0U!8H5&#eY^M:s@01y%X4FMnkB76V.-2-11KY!-IFz)~UF#rGnfB**Y009u7APEov0;@~g1E2l[1Vj74#6$o9JrlqG1ONmG00h7!Kfm+900/^[zyLrb06+pj^ApKHw*UYE0Du4h0006&0E/8iEdc,kIsgIyv-YKvcmDwZ-8-Kapnd/U.NyE!KtKe41NaC4j]pDE,Twdj1?=s62p_K.2oMC8fdGhz^NMx50O$z!0TAB+2=(JR591I30T2KI0RSKQ^NS*?000l~^MGzd00INwAPE5g0T2KY2:.~S5HJ7$0]]R4KmY(4M1SP4Z~Z@3fB*o000MuA^NhVbzPUxc(0]l70Pp^*/nwz?AKL?G5dZ,a5C9.w00I#Z^NaXBL_Uy9a/.@UAOi#b^NrzT018UqAO.i1zyJM(03u6?MwP,q^No$b01*fu2#W9;j@;/&(4YVa-s5]w,_DFk^NkHV00JUk0iWam0Zc#uh:m~&gn$45hyVZ(fB%695O=fL2mpwP=DK8V^Nj942$FXI004ghLwEoXxC]UU0TCV3Kn0-d5BbCZ9sd8F^N0OB05pI900]s9D$,a"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P250

namespace DiskCovering.N24.Lower.B14.Leaf.P251
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vT)8Lqj7XV*p_A2nI%A=/;GTm7oLdhJ7(-fGG;A1wRNervLshm-c590@4CHf%_oD0@4CH22chlCIF?D0byVh1w4Q.P5@xO154_]O3I3m0S(KGODZWSfEG*v6aWQY02GiC5,0(M4FEAvU.@-n6o3.7Am6wHA@e8)5)g$Md%FMt=Bi$,d-~&mfB,~C&@qH&07OIo2tq(W;(75r0T7S.5g!5YP6Ge^e0@KTC-$K$^NsBZKmY&:fByh%^NH]E^Npe100QIx00WQ!^J1$!^NQ?^151AY^LS*u00E)=^Nr=j0001Q07*Z=00c-Q1b?g2NB_;p0TciL5(WSOARq!FAOIpH00Kf103-$J004;001*)Y5s(l7&jA1t00e*@07wKx^JIa1=hJQMqyWhOA_~OFG2&nX^KI=00l,WD00RI3*8u.kD6]^n]]R7r0t6rb-6eZZargiD03,h!0RRpH5P$%G^NqDU004mhjQ9[$5TF2v5daYq]xbk$0FU4Q@7]Kv^1kdl^IR!A5*KgxARb_:0ssI603tvV0we+-000sI00JODf:Hzk1R=[R5+VQsARquh0ssUe009t+01*)b5gG6:3gJKi](t_gpg.T85C8xDKmY(2yZ_H1F^R^w[=5ikfCNH+07OIw;)Jcd0RQCg00bTX0Ue"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G23.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P251
