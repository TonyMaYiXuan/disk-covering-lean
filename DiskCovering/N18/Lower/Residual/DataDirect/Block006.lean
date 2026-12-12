module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block021
public import DiskCovering.N18.Lower.Residual.DataForce.Block022
public import DiskCovering.N18.Lower.Residual.DataForce.Block023
public import DiskCovering.N18.Lower.Residual.DataForce.Block024
public import DiskCovering.N18.Lower.Residual.DataForce.Block025
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block021
meta import DiskCovering.N18.Lower.Residual.DataForce.Block022
meta import DiskCovering.N18.Lower.Residual.DataForce.Block023
meta import DiskCovering.N18.Lower.Residual.DataForce.Block024
meta import DiskCovering.N18.Lower.Residual.DataForce.Block025

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData021 forceData022 forceData023 forceData024 forceData025)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData006Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨46591, r"2mw./0Rrp)00V~53IzlLMG@4RaAY$y1?=:#tiB?JoN2#0zdg9$oO$i#X;f;j6t^vhiVz0:-F]L+IH)DO&I#;W?MZ;ey#D6mZ#XZwo6oMU:ht?SyS)1DZ!bQ):)X$,zWVcus4u+Y/uAv#:rk0IZ5MttKMg:9g1@n)8ivp6NP48OkATj+),^9p01WCNPHpD_1?3n.od1b?PPG4;c$D/~O8?0P?DtQeT@T]mnDtpe00DP+BO,uLg#mOS)#7v2bb;$31/0vXghogq[%xJp5n&$lu55&KO0*GDff)oxyEgOtI6,s_Jvtu~(w%A@:hVG9A$~pr3;PEYH,NgNuN0oH3#DNmfV!^mb@nc[QR;!6)(g7vz_f/pGrU,OKqY@z;im=7U5Vymj79PQtV-i/z,lKy=oDQKmH,JJSYkc?Xbj-4ih;[sYAXOU&+9V1(673S&%9iEfF*zcMg^x$txX1aTM,QNWp^6u)C8~q*5xoWt@X&C4Ex3hcmh_eBuiw5uNa/WWE0?2,f:EvM_ib17[nwGMq+C[twv^3GCg!tsK8xbbyW1oaW^&]8.Sh3W=ApZ-W&fomH$!MsQjN=y1Lr^=i:9_3j;VPYDYh:nd]Q1J@CyJh#(Y2rhMRooYR2f$*s~=-^CIwd]@NR#HBKQ2U57f4kurh8XmwR6/658uu2XjIFAQ9aXSRi-&u?msq8W!))0#Es!junRO~_S9eylDhM-[y!D;GQm(T1]dl-@Tfa1Jt2&j/!D.n!m5h(Z$#?.rhSO8Famk9&]EDNXE;-IY-319(1mW~UcgF7V9K6X)Z$;UQt02Cha-Nk$5BiIm#PRuSseVSZ?=n8,j7LM#o!RliIna_Lvdpxe%1sl9]5I[k:]zV8?4HRfVmj^/7A^0n@;-W1f319#;PlgSkGeF[Jg~7z@NP~&mtH+16sRbBOMywK^jvQm5J6O/=UuzN3s2;c#nwrmH?ZQ(^*emX)IPV?wpb20A5OIbL;UO*@+eOI;w#bJW4lBpUZYvcSV__@ip4/#6050zz3m?$#x)5iE0qxR&E&_TE1R%OWWDtVsTajAID,KPV/*X~YC%1^M7z;Y&tg=LECv-#g%$][S[]H$_ulk+Dr;dNf9?fnn-Q6m1N(^%[i,69s0L_/)KpDrTUPC:;U0cC]P)NwY,b6jb62Jk0%y,Bj8DW7w2YD3t080P]1Y~es.YU~0EC3gMLO@B6LIx5jJ.3oQ0A1ck7C-ifbRzi,gWSad03BWA!t4PobCefx7k83RumrFGP!~rFUP;XCI48heK;w10aUhWH;Fuy1DHHFm:HJS@b*cRH$!EGscmNB#5t$SM:L;4L:aQjqU^p=;!E[6^.kQ@[JOBmV(8BBik9HIV07iF]7cc~]83/YmJojlq00DP,Fj)Xg1.-7h0d!9/pecUrP+(Hh]oGT%l~YtX@mmHJ1n:YE#2xY^o#0:=d&Gz]0~framVhOIB7+t.;(&iE0G0p(320!lVt=-wo$8A)Llo~a.ul%dJOBoL2_Ftk.wM=4B)kRHRAsRYIK]&aRXyxczyMv^3=*SE@qjk@0d-v-nD,*1jEoDlbKeCM00rIU;1_+Alm*a&ca]%)1h4/[kV6+R(LosqcX;#=080P;ifk_hJ,[LfaQD]A9s,*X,(?qLR5eMTd1&^HPXGa*f![v4d2ILTO8?E31aTt(!]5aQ00rIU!DIm_7eW#+T^NF#zyMv^k4T?sUOoU^Ou$[Urz+6BR4.hfPNl?Lr&?[YyuN$]Cx8IEx)=!60q[P#00Qpw.Ej9bz]&#X3%krm$O2dZ7i3WaG9LsmeRd0]5Jdcb7*Dtc5Me&VtmEAKEkPAAS,kr5.Um*L+#!Do.s&eK?y+L,N@DDitIVgt/=mE&f(symK)PCMXM*Vjpe_+Jyv%$UESG;~Ai@nUa[+3X:hnSH6hTG-x$6WVQ3B^R3jmC)tIa3Ec=.a,-4ZH2bv[JvI=LaU/A+:yii[!,1&___T;lqT7j/R#MFDhp)#kI^0c5NNW?i:;)#k(D0c5,ddC+xLJvyTl!kucP:ho#vx.xhu,e(jb+6c%+pJEqhAc[O?wvY:^3;P9yG=vemy1d+cu5ed;E~t!GC[MyouQ#6#Bo$yTh%SO?x,t%[$@_WYtIh^*X9XAw:GqlmWFw,2eW)&.X9b^T0@Z7]&PT)w$ruZ(yR1@JC;h1muQ]I)7iHisx[,=,d[QL%f,/15b@gt$Lr^(Auh^0V3!*=bI,e6L,~cY~X]1mIJ0BD.6yS[nsvs$x#Z4ex3%kze*aCO_2gQtqcq1#%Mq&lIiGg-od^aW[0K2?MU4SQmf[Gah%Jb3j1/[*Sl7ccu;(?C40G.E:=uMQ]0@yYOAi90FkS1sL5RrNIaZ+g]f/FcEK2;xgTLsuHU19@0IHb[~RXOR?PmPr8Fc(*!7kthuh0qsO)#u~m;24/f!3B?)FkJ~52^-v%MoR@K/^Eisb$R?wKv?:Z7ghvh1LMU^oCVeB303rhx*%QFJvyrt=^^j]:huZmy2WM!-+s4RtI6k8m?F=8kQM([h1G6./p*DMio6DOb%]4K#XejHuFp/ce2Ax7fV#Z~D.hFpg6JYnkVGWm0zoJ)$?z,btI&tY0;Bv@W1$^Z&m/S;K1xJLz,L~C9Z(p^LFpL=dK~#NAfo^w41y2_BytE(#RM[%DS:n@RBjj&[8;^U3_K2=$-$t$!)nJr?g-51#a-tCq^gsay1f#71rbqzA&Nx?U@C1o?ilGovR(q_/shZc%FPKFmJt#&8P_rER0cCJROUhHEcELv%Sv?t3#,wGg6S04S*x5,0@paFE[kXn/&^l@r?^]0m.y_XjfQ6h7[O^nGt12hkC+h:=EO-m8O+WKF:o2y&zO[wFc(*&LlN:S1dU:zkwa=Ab$USgjbO6=q%j==C_Me-?ojFA!CnJ8)X)hUy1gWPu5eL+r[ZgEkdulF@Mp0boD@oTFd)lGNuM;,,~cY~wq#HVN*?~c6yS[nfm^z[g6J1&;)0hi0G.E:?OGTV0@ya!6v1vzc=R=-/gx]km.y_Y3m_NejD%*QeC(hugQ~qSb@gt&+5+eyqQJYaPdqe(K6*t50B7ErNT3tIo@u*~eEf(rgVMb-k%6AKJpj;.[Uw,s0iSwo&j3#VMuD6#$b&iPtJ8.jX9ZY48S0L93J:V[yVIx90(bxm3!#Q6Paj1n/3x1+L5qkMHo4(-)92BOcmNB#p=rB2A4ez)VDGO[.KSJcpGYXp050!P7hnnCB%m&as/Y*gfp)orD4?.(yS+wzfG2.efVvo6?&#_KeYOJX/k@4FZYXuCRp%5zVQxi1VAP3r51nKeML~6lr&-2wQ:^I&UZp-mIIX~4T~wTNOjYE,t4#Fk$J0u6SPQGvBCt6X69a+?/:%Z93#1Z)x(JMpIrQRyZUXA]2*[l4jFt.eP./e0Q,Hd;K=6]u3%FwTGNKpaxU9;qt#WzRwhg(J:IF~LR5fp(dZhY?-.EvrontjjF.X,XTx9dEoEy[t)QWejs%q-$?,/XQMNR[cc=(r:QG+3di2@/%OFkeo3jeFTYV$wUS=lxDW&/9)K5Br*jS0BOkrQ*(*Q*b!q6#n:cE_+B27O;buW;.X)~^EZR,afYR$wl#?T5iiCPq]%h:WT0:($5BQ56?r7?F~u11hmXDj+kHRQ0lh?Xr60%m#JpWmN%-loHX9SF8[N(kZYP*EpdC1._K65=b!h[td+r0d-!Bd(7ao69IK%dikLv@5vbC13LAQDuIGV4C.k(O%/$P5i66_*R0R6)(bEhIFaBpW&QWGeSjIp[x#JmR4rfUUbH?QGReSa[,@DT=~pv(Kxa@~%27weU0$@5Em$qUQFg^GUba5WI4Hnf(kZUj1Q^pH2h3xCkD2V]*5_#;cmNFh7[YSzX*3Ms)I/H2Enc[jS2!ubGt[GInpe?AA[IuX;@8g33E%)TGlm)9265;tu8+2m6EI6xP.+G-/Mw[J;E7&-00DP-FuMRx;d1V.5tZx1d.(VA7!eP2SN&jOSULXSPq:x;02%kM3]V8].Y?H=%!(qO&b=qnCXrKskfIuy]x$_B[S(JG00QpyVTu5r,AV%J3#,=%A@cj)SY42l@hN_M0[B$+b?x9L$?z(NtJp[~:Gs$Q:z~+y/M=2Qq+ELCy=q^=kyU[Yx.v:sg6R^:f(xWjV7dq_5Q6ChU5*Q+h.)U?Q,Hd;K;[t=/:(^;Q6?!6!*E=ZXQyFe?i!:2U0%gL&&a93P[e@P1.*l+fV)?D@D~l=U0%jM0*ENUmJuL;cnh@HPQ%5Hr&[0$y?ekG5mA7-x.v:D7i$zCN&=LHtJw$N/=i%t:zq)60@g!Gh~-M7efXd*fV#bsx_YqP-JPqH,?vTQ3#,]jsshP43!-P~0HH]py1kZu/5SGfE^6IK@X&y?3m_5&$[~$!OAe;YyV,__0(bxmp%jS_pMoe0-Eb.kkt:[O*cWPK-K~cQF6,InzGnqk-sVJFcrJ)8@(Fp20[B&KG60;cN&=I&:DnjZfmi*4@T$g&f:2#P!3YC;kWFiOf,)JTpIHUi*qqrH7w27Eh+UmxN^$,.).Jd%bzp&c*qE_y:sXoTw2#9SDlivU7eN4[)pM%?#h!cx#m[Q~ejKM,fV#b/2riLLh1ejnE^?jv0@wpK/pr&MhvEtX7z;Y~Mq&cVkAS+cek7obcrKl/s35vUj3Xd^h^UNojNpRk]g5t:ZKeY1h1en1+ehMy$ruZ(sK/rLU6FvgxPC04nSpk@noXcAS@0=G0@m5Zj3]+xF7Iz2PzhiFE]sNGzJ4?IfB;I@$X$RZy_*7rGP#28/5S2]pN_q#050!v7hnnCK%g#$yS:DIKqY@xx(K@GA?8&?*I:GL@KAvTC)k4th%^__K@(q~/:(!Wgd,z_Ai5ChosEl3PPL7mdz_1]Hq!xhaN7[BOU.l7kt^IlkkUa05xz]~L8K5_xsVrBJv$#3GM#H5:i0qUnn6wisDj9*3!w03crKAd0@Y@o,6!P/[FIPff(syp0@u/3)@zpJQ,Hd;vIt#~T2[tctPuj_.%.A_3#-9SfKe3qXMzhLC;L9AKrX0)Foc03a)7!B:i2:9fU,?kE~_2HN9GJbI18)Z3%+Ls3!sJhcrKrA[I6!;1/]zaqoP4pqbLiis[sh+/6%i%P3IM&0:~iJf/1.8V%upMWM[*jKQ:dXz+GPVJp;YwRDpyL7WvQ=Cp^kS[NExR0@yj]NSVcEvI6R%U.-yop/@T1[pUuX?Zs.Oo,9VPGp~G~N2FC;K?QZTIRv227?mHXeIK7JCSWeFz:$axiXsB)6#4=Jv,BiGoCbC8GEwY-0gF)v;95zeb*#+v,,qam6@?XFGf**WghLeib;;*kM2fryuo/_%J2w^OoohEe@wo8tMNR@hi8!eWlZFeRpt;a2rwmyHpQb1a-4ZI!j-ISI!1RxV5hFgFd-tAHV:1DrWF,^q6U+ys,.tvH0i25amM2,*)@#A~6ZJ((d.J#!C@pHR&%IkR5K^BtRa1eSR#22hU0(t_(:N=?z+F?HS5QkufC2#;VPdtRy/dqC13y^/E5K)8X9W02R39_EA2C6k!4KCI3UC)!PqksPAtw^U;Ll./I4K3w7eSnJ20va.Nx)rS1!9-MM42K6d:s9OyE6fGR6%4A@9jqZ;1+pBBx~UZAcGlrM!#-]pkj*xz7l=SCx8IE!rqZUz7&4Ya8,gvcDVDVpS3Q5050!?7hnnCh99-v.zOzada+Cvqy3Krz8ZeqikX7$$pE;@D1)bn;_s0@3E%)OafTxxEJ~Il;n=7;#%oVM@.8%HD&[Cdg91JV@.]Sfo&W-wh=,v$6YmT#Pu[JX=OoFo8Pv[Sk+3mU&)*at=E2Fau:hm(Lk)q;D1l@kL8PnB%d!QKAYBFJtUzq*7g]O]Q$0IV[^@P=0@ymo$RU1iqzoW_z$.]dF0YFpU_RO[eh=5*6NT6zpKc4Je*~~DfV#dgD*TXDYGArSi=eAeT$.ghznXQez.w0wDekqiTKPZ1NZ,]HY+wL=^AtuI757?;SH=4[(kn0/z-RU[;W^s9I=;)1:u(10&,@xL7?qs=&b~B%Jdss?I3c.#Cu9+Wh/OjWap]0F&*P8/Fc(+GO~eJ069IKlenFu(]F35s[9wtA2Nm(d)d95J7r9V=cRf3I]IZ:E0@ynbTiU=+6u[PFGNXd&+t^LsTHeX6fP1y4&k4jIFt1wQ,Ed@8-TP)H#Nr3TEOxkat_Oq_$McHem._uBAVBLCJQP[L?U8Ows%w)![1$.-MNR[c:lCyG6L_y&.-0jF^3s&]DkizJuaF.o3_#;6jD#YnKTOb^Uz,s=s2=ab[sdGKGyhPr)hbrHIIobO0Yp:amAbJ)I$$[Am--Ee??1dvasc8#I]6X(nZafQ13JQ:gGXW_Bu:Qrb=DU&11y]d&$yzoZz]^fL.V&b[$Y;c1/aFH64ip,W]$*Y3!RDkkvkLjSIJNA)(bEk[?KP6@sEI44C~~@,U$Ubn_Q5t*nrLm4CmPi&ImDzAcJ?dl5~V/zD^FDCx8IE!lRKuzEFRJa8,gvss&E2@/@N23%lhf*aCO_NBGQzSPQG/tWyQK?CQ7mm7nA&Cg3iwh%AC5x+)RsVg6EpW)7.Ph1ejnzi11f9f..&J3pAxwEsC200EzTF=XS2H&GN+Q]8mpy0U,JU3ksZr_UOLAL/4*VEM0;.KS$r&+9aNpV(aaf3%1/0OP)1aeya).3QpV.,x=M2!o0JYvu;1X9aje9BPf8N)XuCyXGhS0(bxm3!#R1nIG~f/HQmEL7IpbFDYSm/4brMcmNB#p=rB2/$:E-NXe)IE7rR(uH66hhy6.XxFl/l7_yxAr~Qfv01Lb3j0ggF/Ewca@V?2]uh=W57UHIc72a@~FX60IW*1~ob%+g_V*f/!cW0+_Kk!qnz+GQAlCL.f2pB-H0@=OT?Mn5,io6BY1(8+ET;t&lL3DyJM+MRdKlEHiz+GQC84wmulEHLAkNuPpuoqX(A&v41cMM+0R6@hgDX~CCQ)m7fouB.8R?T(Q.X%~v@[u!@yYhM6OZjQmJO^~[-.)R:n(=#7cz?t?Re-XEMJ(5mSBPProF$^bap]0FFaU4]z+GQGrBD[4L;-yo?Wy*)f_91@ie%397(0ZFuPow5$N=UzzzxJm0iAsOoP8pvcoH:/0Um*z3gQgp&c1+P1rbkxY9Pi4131_%i3O(ILlyut/q3Qp$v6wEh0Lk~#hweI5r8^OZUXB1GzHqh0S.(Y3#-g6q6N8FET3?SAj(~sdS,&;h+q/vU4Xj2ivlvRfK#GJ0@yrHH;l!a-f2[+E_wAx/peEPf()U8LNXB?/*9tVcmNB#6xkF47~~70GQN&ru5eX;U8xOH/sKfdzLH/XESrG3/z]Jb/u#(wzLsDda94w:sR$RYI,/k%nqVI2oq)Q&g(4s.QYC[upkN?Af7mXbAXx^%2mybJ1faS@Ayy?lBoZJ.u6/TW%c)Pq#yX)9:E3w4bn9Mu,%:CU62Jgm%[;cLCtzJV,Ssm80XzT&1l~gI7gyCx#1T;(1Z7d*y)lQM*1a:+tY9eVPk@3.K;u2#3#zA1s%Hfdx&r7U=2i*!3E%)O=E2rIzOrB_C4d4mFzS&&0[7pi3%lz?*aCO_m.&9H0F3XgE;=~=x)5K6h665u01Lb8g2)0[H1H!KyS_.$Kqr6z+rW&G:iY43g&I_=sD$^z4m=E.F7L0HU.u#/U?;-@0K2_x:VPGH5rFgP00Qp&K(YXqyam_5ud$d9q!M5*E^5YCXc9pv6!WU~F5rZ;2)mI-Sn7i2r3.(,xWvK:Ub*SsFd%g6z+GQtRT-:ri:Co~Wb;hTDh-c9,#!E[1WuxBBx~%ZzzplS4B(6;XCOxOV**DIj0Sb~5JN1AoJ&Cy8v]LH1hf!m*~^%DumEEBJMstwncQN,FMXiE080P]gp6/qBxDKR(qK?HfCCr4PY?&QK,NVF)~W+I*1j,FbKp^zRO]_(&%V=PfF*zccA1zlZ$X^4aSZYW,)k=^62JlTl?ip[!vfbq00rIl!xRB5E@4OaQD1E?s:rLt6N4tq@k2Co753u,1/YMI[o/blCH0feDqf~A?Wb3MV(KQo(!SncGmuw.8:+!5Pe9HzaRzb*UvMxpXIsIG&[U@beZ-[gO8?A7G3g+Haf1~5t$t!L/fKt1+1K5Ew^&UKfJ*/biV&V425?C@GmtlWnSsNI00TbzV8#HJGNBd7l?_BTLj$J~02y8P!#n]jJ9HUQ#b0$W(0k6n%n^D=dJ=w^h;bB%[;,PZmH,1jrVOfpL7ai_,V6[iumBnNLk2JeKxZIjgE.5TyqF,k,~co4S)=/26QKT(+(,0+bKZ-)?FF%.8qc[rP,]NKu[-y#$/*Q.pude[)4#Eg:DIrqzV/].kyn7a0@v-l:4Gc5P6F!t$RTz[m+[2AjOYuby1x8i2M^$!vw_egtWyH%Bf9[yF0a3sI3!hI&49YIa^O[IUw^,3h?W9@5LpBR1.-3NOh,r~T?R&r69kt)tOeEh5s;98M!-QE!70#20d-,^5M3gdDG),-KF_[3K;FcuZD1Ev7(oJaw;JJ4)%Y@6+/8qHQ3cRQ7e+xD$3Yns)%ZgM?MZ?8:/6wTq+Ha3I3xwp7ePpq6u~vn00DP;)gpjTV+7_cj0M&Baw&q[1V%**7j+P$a^HK%yam.x1&~B!c)[@CUx@eK7D~YxH4wW5fpl3H7eNt[D8WV0rvmMMk.nb:-E)$bT;BPZ!v!Zmyam.x7jXe(c0gTN,-FR+6Tkpn-6@NGemKEVKGy+tbo&rpBQxzmmjp&ZDh(tMM5LR_O0o,ZV7mn_tU!$G89FKp^2-eZ3a*[N3#-+wzGoGfxC?R@o&k)koooXq91~._D;1?u7qBe&$QUcTRp2wPtS;ENGV.Uv9(s5l79Bd+7gywrHF7F&CkPfr2*VT+NF=c*5rHfh%~b-wd/?^voru?b*W_C/1~V[jXCPw4%mys*bpeYL*e(kcd/_kF9ZJ^X*X0Zs-tDVseaImIOhNMu!wm34Eh3m12gYXMTL-fise.dLUIOa-&.t9^]IP/bMOFgp3#zA=5scjUwh?A5a^QQKj0M&CC@p%h7ep_.f*~CYbZ8!x3:X~&uoqY6,9!bF7Xfu)1]Xr51/abJRRLtY9Z_G!nlNH;rNCWZB7@%6L6lHk&$AJbT^UGvR6!I#([@IZ&/*8ser&-w-I9F7bzzpwK?YeT[NIZBf~*DA1.+3nMnTn4LDdu&[Qrvxf]X:#)F8!k[%qmzGw#83FlKfmz+GRTVwe@4K@&&/2;lqi7&JJl-4[n#F=hMS#taIG]Rx9hvQ[Ni-D#t5M!#@HCU8iCpe_-s]Skvxo&W-w2ChW@?kxlj1vn!sph4Q@W4Z-_+Wj$ufU-f%E~*arh8JQ$gKMFy1/]?NJOb+85$Iudk4QH;puxSw00EzVFvS2*93Gs6-?O2a&c9M%pk.kWsv&kwIS8mF$VfRosKL#_*8!b/[w(Y7Q^&:V?T-7L5jP,^haoeH;7=tR8Np@f5F.Lsc8Y=Qlg^mpD9r8;!mt2f-OObz:ZZc-zgA%CkyC)q&P6Hi-DcBo5NC!A1fb4A8RLUFv(Phw+(Dd!*Xs,&-tDVsG]@+Ur2]/o)59?J:DI$Dzgl4M5mA7-x.v:F7?=T=x&rAiuh$qn45VQBeV8tSg6L,cx_q6j5c!D!0@Y,6*O)yz6ksl^5,sVRFp482@F%dQr[Uq&2rP-VgD7CS3#3#KVqo?=k$_3t5SAb-6wnK+9,0pM2gd:5!F2mG@CTxt2)B]v1,K#.xq/BK*Afm80yQ4z.3j*ChUce,!S&Ov0d-/R5DFrn3$Q@Cy9gIcPzBW:1.*q5wJ;5kNx)rSNe2)X@ml.Ibo*lm1/1@QOkK#KT=VPpR6z6)BQc-C0njeRb$-B!OyH*h0d,*q-KBvvp8.7#2uobxe#jR=-FSS&y9A@6lL#k300rIq+/:A@j3C^xa2HqZUBnA/-R5Yoe(b?#PXGaTfV(1q[=-xV)9/A@7f,PTfL%VsKu^(FDHAxP%q@?I6%$b/O*BX-*/m^Np6ojgKRyu75bmOE4D0u%nz.D;v^ux-9bt7e9X-5F*p7T6j3Qk[=EO.d!2qHuv%drw2^/8K(J&d,P#M7z0s-Z&U,l(]C!YwX2)AH126g,MaRH2+z,LqwXAn)tf7qrVu6!dMBVB-le?:Af!3Od00iAsGLv/RT;bQLC:tfg;[S6Z)k9GHAXJ5fE,?eMzBLSUMft*1%b;ajoV:$4UFp+ilz,M2/8CN(bDh6=^!7]TrLP@Wu5?f-Q4Ey+I6ashv4CD^wXCWx)LkU+9oCbCL8Sw)w$H322LRsi%67C~D4Ey+^6ashvOg^HOWyG7v,+vgwz(W88j%(d^)5fu.:DI/xzm8!vCx8IE5Mq%)iRJ*hVoHE6xa=BQb3PMp6OOuU4Ey-82m)9Dgl3@JgzL~VC!9f;8Tax[Fa)pwQ[0jBedrm%4j^4#[_sx[0(bxnzX[b%#2Ls;e/Nd=LjVbvrt$p%8.@rv;*3tg0G.E:/s_7@=ED*15XB)#]L:0oEC2;5QOEQFFs5[20A1hC7C-if6e05rq$%EmVNl]20MEakkw7Pag,h@3Dx5)@26OZbgc,-$f)HmQ2Ju0hkpw@NRz!+LvrE(NF2s4ths+zTYT*WQ,1PC:Rl0StVz20!L.?+gk$_3efVv3B[bHIwSO6D$j9CN%TJ9HNcfY1#KqY@yx,lb/h850$01LbNg2)0[E[&(osfBx:*I:GS@L~N0C)k4tFrQ)!)*xy;WL4/%O@55^/z]Jmjk&6V:lj!#RA4TzEP;;.HcLu~i=5-0V(1H;y1%Yr5#Q-6Wh@TQ(SdXjfL&1o5+cpE3nxHb1/an76;1_&U^k;05!o^:EZqTg7kBndC.O2Tw0IGcU0:QT7EQFk5Lq@F:@8a%5ENv0Tg~hM6YS@TC&-rALp5f?5YHyTQYj5Y:_zfvvF!Bmm^D7Z-4ZK2f(xWogL-T81pvAN3#SgLx;ybSRe,v[i6tg*AhHNBU8x25]x$NT*#3HWj4j.duoqYNK;Tw(Asqx3)(F9L1.@zG,!QmzOu$[V1Z7Ybmq1+?)&2tu?MafOtPnXCQ48=4x@E&ZU0:ob7f7kVFkK:q)(SGT8yR3OgFQTh7jB(w3#.HQsshP)UOZsCF0b+!0K[*Z,UwNO+6CC9B8Us8Bm(M)0@dm[?cY?cB-YQup&5t?2!pD9U=oYG?q5~e7GN%~yntP,ul1N-oD^;L5DK&Vq7j$;m=a_N@Mp0b/iP$oVSwx^fp)*xsTYt]!88Kux(bn*rWh[O01LbQh1ddk@ZVS3.zOzas.BKKqGFE&^9OTRDrN/RtODqQVmhFVF7NmlPzm4witr-OGQZ;u/5SYn0d_Z#G8it4W*E+b*bA%v*nlziPOf!lUU5hVEP=RsDUw_~E=1,bR2N/ic=8#oI=u0,]R_bP?Kche1QtOH1/S#7Qw)b(yam.&(g=6o7f2%oa9tpj1.*uf@AtqGO~74Wff*1Mr$hzS)&Fx06oRY-7qSRbXF+#U?ztlix?/QFulyKgtXAMIHuFHc9(s8mGaWkF7gzpFSQ09*,9#2eKwTUK^Dz1oWZVVSP+ipl&U6uxU0;e!0f;r+Qtu*!(967v7f,ljbP!DtMMiRg!#&U!0d-=y:dfG[69IKl4F?FP1/au4=dDhez[Il~MbM-1b$^H7;O;Y7KwTOF^MLwef~*DA1(8~8KHV[vL1a)_8AAooH)1mcb?s3z1n:YCcqtMnU-?-e-I9N@;QvjCK?YSQ08b59=BkNfLkqA3!&%T55tV/&F#@D&EH20+4R/EC7j?)Tumtb[&/*4sfGfjcwcHVv1Y~Rr13WfezyMv;.XylMfIGu![)mc(*X%$T&MFbrNN.(P0S?tgD)1Lp7DYgkf?]PV(g-Cx+%CrjfJ;)1f~*DAid1Q_9aDnr6!6[2s]wUjik3YhbZ85-yf:Wz!PQs/Mc,e##UK^&,2rq^SOz:d&%44i0d,Ve2SIlmRspXLG77L41QtnBbo+AeK;RUO5M:M(I9,HfyI2Rj?EfNOz+G70iO;:?,GGC[0XzT&,U:vDNC:.*3cu@Z#SkonSp)#T1~Xj]A5]PZ2=Ny_q(d~)5W7CmN9A+tjZ!?I)5$Tp:DI^Jz)9iAo&W-w/wWsMcyhV^fV!]~,auQ8Xcuam1s)vF,~cY]7i3TgRpHL;00@:&V&(vr3!xWyS:e#/00Qp7V6p&~3!x)8UE$K[00Qp7GDQHM9vx2t0K4o4BOnQ2W#QKP00Qp7V6p&~c035kyRaH~Kqr6zYru;/s]yx%Sp[=NsNW%%,0+3o;!a-30G.E:;*Vp2:.3-Q319#&-QBhC;!bNF0G0p(*%UysczC/8fV!^C2riIG1R%OW45EVR%7]sVx%HrCyMrJ[+#tG8C!R_.@ML2(elbkG4#~5;?Wo&[/IR#7I:3eD6h$=zsDl@FGpgpG$a*^r!@~wY64ikda6znWO~=w(7y+Gift(SK4CFnYjp6R%)(on?!]!4zTtS;N*b+QG62JkU4D[q#,%D]f-6D!rbpK=-WjXNr=cVTe27h2mX8/n83OhB:9X-7r*.O4.JU;AT0iW0th#(TcYa)avo[!rN-wI!jz=6d#mH,1jW;-qu26!qKGsu8FL&OEd03dyV4D^slc=QT^c!9Wv0MD/~F=Pn2IRTy+$bvc$#1+JWCiQ@+Rve0~-OW*WJhL0wXPIVCpzOC8yFMV!Anu[TXRHd^4CEDH27a(gL(nsiTtS;O*cLoO62Jh=3]A)&h#YXwboXWWW*PAc=e6em13zF^%K%FN=PVu@kqmkah,,*v4EqA,7y;)Tgh1hgL/GS[I)Aeqvn/;Bc!#/-*fWqX#mt%Y@8[[MXV[-Th#[-,2E&=YrTv,3-*)vx7(,4Dgfrm].9]eKndhgO#6i/o1/WFrw/-?ogay=11_@m8DsUH87C]TLR1muaA@dYkKKvI*5hq^:7gh#OL.N%Y0d,(To5W4od.E5k2tX)-SGO0k7e(o(M]yY,RtAp^&ML4M5J6-HKwVM:?GtAOb+b(LHF%1-Pk@3xst5%U73J6.qrkhY-w.P30@woos([XqBJVglF02jS3#3xu8i,qh-dTUrA@D350J=;G2o-,a3%DS]ICzXYRe,v%uxci7jE#W0mx#,t@zSB84c/!2+Jfo#pJEHAx@ziF]$~ZCIs)h=0P$"⟩

def directData006Forces : Array RawForce := forceData021 ++ forceData022 ++ forceData023 ++ forceData024 ++ forceData025

def directData006Force (i : Nat) : Option RawForce :=
  if i < 3675 then none else directData006Forces[i - 3675]?

def directData006 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData006Force (decodeDirects directData006Payload)

theorem directData006_check : directBlockCheck directData006 480 = true := by native_decide

opaque checkedDirect006 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData006 directData006_check

def records006 : List (Nat × DirectRecord) := checkedDirect006.rows.toList

theorem records006_check : records006.all (fun p => p.2.check) = true :=
  by simpa only [records006, Array.all_toList] using checkedDirect006.checked

theorem records006_length : records006.length = 480 :=
  by simpa only [records006, Array.length_toList] using checkedDirect006.count

def direct03619 : DirectRecord := (checkedDirect006.get ⟨0, by decide⟩).2
theorem direct03619_check : direct03619.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨0, by decide⟩

def direct03620 : DirectRecord := (checkedDirect006.get ⟨1, by decide⟩).2
theorem direct03620_check : direct03620.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨1, by decide⟩

def direct03621 : DirectRecord := (checkedDirect006.get ⟨2, by decide⟩).2
theorem direct03621_check : direct03621.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨2, by decide⟩

def direct03622 : DirectRecord := (checkedDirect006.get ⟨3, by decide⟩).2
theorem direct03622_check : direct03622.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨3, by decide⟩

def direct03623 : DirectRecord := (checkedDirect006.get ⟨4, by decide⟩).2
theorem direct03623_check : direct03623.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨4, by decide⟩

def direct03624 : DirectRecord := (checkedDirect006.get ⟨5, by decide⟩).2
theorem direct03624_check : direct03624.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨5, by decide⟩

def direct03625 : DirectRecord := (checkedDirect006.get ⟨6, by decide⟩).2
theorem direct03625_check : direct03625.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨6, by decide⟩

def direct03626 : DirectRecord := (checkedDirect006.get ⟨7, by decide⟩).2
theorem direct03626_check : direct03626.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨7, by decide⟩

def direct03628 : DirectRecord := (checkedDirect006.get ⟨8, by decide⟩).2
theorem direct03628_check : direct03628.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨8, by decide⟩

def direct03629 : DirectRecord := (checkedDirect006.get ⟨9, by decide⟩).2
theorem direct03629_check : direct03629.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨9, by decide⟩

def direct03630 : DirectRecord := (checkedDirect006.get ⟨10, by decide⟩).2
theorem direct03630_check : direct03630.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨10, by decide⟩

def direct03631 : DirectRecord := (checkedDirect006.get ⟨11, by decide⟩).2
theorem direct03631_check : direct03631.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨11, by decide⟩

def direct03632 : DirectRecord := (checkedDirect006.get ⟨12, by decide⟩).2
theorem direct03632_check : direct03632.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨12, by decide⟩

def direct03633 : DirectRecord := (checkedDirect006.get ⟨13, by decide⟩).2
theorem direct03633_check : direct03633.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨13, by decide⟩

def direct03634 : DirectRecord := (checkedDirect006.get ⟨14, by decide⟩).2
theorem direct03634_check : direct03634.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨14, by decide⟩

def direct03635 : DirectRecord := (checkedDirect006.get ⟨15, by decide⟩).2
theorem direct03635_check : direct03635.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨15, by decide⟩

def direct03636 : DirectRecord := (checkedDirect006.get ⟨16, by decide⟩).2
theorem direct03636_check : direct03636.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨16, by decide⟩

def direct03637 : DirectRecord := (checkedDirect006.get ⟨17, by decide⟩).2
theorem direct03637_check : direct03637.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨17, by decide⟩

def direct03638 : DirectRecord := (checkedDirect006.get ⟨18, by decide⟩).2
theorem direct03638_check : direct03638.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨18, by decide⟩

def direct03639 : DirectRecord := (checkedDirect006.get ⟨19, by decide⟩).2
theorem direct03639_check : direct03639.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨19, by decide⟩

def direct03640 : DirectRecord := (checkedDirect006.get ⟨20, by decide⟩).2
theorem direct03640_check : direct03640.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨20, by decide⟩

def direct03641 : DirectRecord := (checkedDirect006.get ⟨21, by decide⟩).2
theorem direct03641_check : direct03641.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨21, by decide⟩

def direct03642 : DirectRecord := (checkedDirect006.get ⟨22, by decide⟩).2
theorem direct03642_check : direct03642.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨22, by decide⟩

def direct03643 : DirectRecord := (checkedDirect006.get ⟨23, by decide⟩).2
theorem direct03643_check : direct03643.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨23, by decide⟩

def direct03644 : DirectRecord := (checkedDirect006.get ⟨24, by decide⟩).2
theorem direct03644_check : direct03644.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨24, by decide⟩

def direct03645 : DirectRecord := (checkedDirect006.get ⟨25, by decide⟩).2
theorem direct03645_check : direct03645.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨25, by decide⟩

def direct03646 : DirectRecord := (checkedDirect006.get ⟨26, by decide⟩).2
theorem direct03646_check : direct03646.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨26, by decide⟩

def direct03647 : DirectRecord := (checkedDirect006.get ⟨27, by decide⟩).2
theorem direct03647_check : direct03647.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨27, by decide⟩

def direct03648 : DirectRecord := (checkedDirect006.get ⟨28, by decide⟩).2
theorem direct03648_check : direct03648.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨28, by decide⟩

def direct03649 : DirectRecord := (checkedDirect006.get ⟨29, by decide⟩).2
theorem direct03649_check : direct03649.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨29, by decide⟩

def direct03650 : DirectRecord := (checkedDirect006.get ⟨30, by decide⟩).2
theorem direct03650_check : direct03650.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨30, by decide⟩

def direct03651 : DirectRecord := (checkedDirect006.get ⟨31, by decide⟩).2
theorem direct03651_check : direct03651.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨31, by decide⟩

def direct03652 : DirectRecord := (checkedDirect006.get ⟨32, by decide⟩).2
theorem direct03652_check : direct03652.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨32, by decide⟩

def direct03653 : DirectRecord := (checkedDirect006.get ⟨33, by decide⟩).2
theorem direct03653_check : direct03653.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨33, by decide⟩

def direct03654 : DirectRecord := (checkedDirect006.get ⟨34, by decide⟩).2
theorem direct03654_check : direct03654.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨34, by decide⟩

def direct03655 : DirectRecord := (checkedDirect006.get ⟨35, by decide⟩).2
theorem direct03655_check : direct03655.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨35, by decide⟩

def direct03656 : DirectRecord := (checkedDirect006.get ⟨36, by decide⟩).2
theorem direct03656_check : direct03656.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨36, by decide⟩

def direct03657 : DirectRecord := (checkedDirect006.get ⟨37, by decide⟩).2
theorem direct03657_check : direct03657.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨37, by decide⟩

def direct03658 : DirectRecord := (checkedDirect006.get ⟨38, by decide⟩).2
theorem direct03658_check : direct03658.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨38, by decide⟩

def direct03659 : DirectRecord := (checkedDirect006.get ⟨39, by decide⟩).2
theorem direct03659_check : direct03659.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨39, by decide⟩

def direct03660 : DirectRecord := (checkedDirect006.get ⟨40, by decide⟩).2
theorem direct03660_check : direct03660.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨40, by decide⟩

def direct03661 : DirectRecord := (checkedDirect006.get ⟨41, by decide⟩).2
theorem direct03661_check : direct03661.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨41, by decide⟩

def direct03662 : DirectRecord := (checkedDirect006.get ⟨42, by decide⟩).2
theorem direct03662_check : direct03662.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨42, by decide⟩

def direct03663 : DirectRecord := (checkedDirect006.get ⟨43, by decide⟩).2
theorem direct03663_check : direct03663.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨43, by decide⟩

def direct03664 : DirectRecord := (checkedDirect006.get ⟨44, by decide⟩).2
theorem direct03664_check : direct03664.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨44, by decide⟩

def direct03665 : DirectRecord := (checkedDirect006.get ⟨45, by decide⟩).2
theorem direct03665_check : direct03665.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨45, by decide⟩

def direct03666 : DirectRecord := (checkedDirect006.get ⟨46, by decide⟩).2
theorem direct03666_check : direct03666.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨46, by decide⟩

def direct03667 : DirectRecord := (checkedDirect006.get ⟨47, by decide⟩).2
theorem direct03667_check : direct03667.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨47, by decide⟩

def direct03668 : DirectRecord := (checkedDirect006.get ⟨48, by decide⟩).2
theorem direct03668_check : direct03668.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨48, by decide⟩

def direct03669 : DirectRecord := (checkedDirect006.get ⟨49, by decide⟩).2
theorem direct03669_check : direct03669.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨49, by decide⟩

def direct03670 : DirectRecord := (checkedDirect006.get ⟨50, by decide⟩).2
theorem direct03670_check : direct03670.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨50, by decide⟩

def direct03671 : DirectRecord := (checkedDirect006.get ⟨51, by decide⟩).2
theorem direct03671_check : direct03671.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨51, by decide⟩

def direct03672 : DirectRecord := (checkedDirect006.get ⟨52, by decide⟩).2
theorem direct03672_check : direct03672.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨52, by decide⟩

def direct03673 : DirectRecord := (checkedDirect006.get ⟨53, by decide⟩).2
theorem direct03673_check : direct03673.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨53, by decide⟩

def direct03674 : DirectRecord := (checkedDirect006.get ⟨54, by decide⟩).2
theorem direct03674_check : direct03674.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨54, by decide⟩

def direct03675 : DirectRecord := (checkedDirect006.get ⟨55, by decide⟩).2
theorem direct03675_check : direct03675.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨55, by decide⟩

def direct03676 : DirectRecord := (checkedDirect006.get ⟨56, by decide⟩).2
theorem direct03676_check : direct03676.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨56, by decide⟩

def direct03677 : DirectRecord := (checkedDirect006.get ⟨57, by decide⟩).2
theorem direct03677_check : direct03677.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨57, by decide⟩

def direct03678 : DirectRecord := (checkedDirect006.get ⟨58, by decide⟩).2
theorem direct03678_check : direct03678.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨58, by decide⟩

def direct03679 : DirectRecord := (checkedDirect006.get ⟨59, by decide⟩).2
theorem direct03679_check : direct03679.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨59, by decide⟩

def direct03680 : DirectRecord := (checkedDirect006.get ⟨60, by decide⟩).2
theorem direct03680_check : direct03680.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨60, by decide⟩

def direct03682 : DirectRecord := (checkedDirect006.get ⟨61, by decide⟩).2
theorem direct03682_check : direct03682.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨61, by decide⟩

def direct03684 : DirectRecord := (checkedDirect006.get ⟨62, by decide⟩).2
theorem direct03684_check : direct03684.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨62, by decide⟩

def direct03685 : DirectRecord := (checkedDirect006.get ⟨63, by decide⟩).2
theorem direct03685_check : direct03685.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨63, by decide⟩

def direct03686 : DirectRecord := (checkedDirect006.get ⟨64, by decide⟩).2
theorem direct03686_check : direct03686.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨64, by decide⟩

def direct03688 : DirectRecord := (checkedDirect006.get ⟨65, by decide⟩).2
theorem direct03688_check : direct03688.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨65, by decide⟩

def direct03689 : DirectRecord := (checkedDirect006.get ⟨66, by decide⟩).2
theorem direct03689_check : direct03689.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨66, by decide⟩

def direct03690 : DirectRecord := (checkedDirect006.get ⟨67, by decide⟩).2
theorem direct03690_check : direct03690.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨67, by decide⟩

def direct03691 : DirectRecord := (checkedDirect006.get ⟨68, by decide⟩).2
theorem direct03691_check : direct03691.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨68, by decide⟩

def direct03692 : DirectRecord := (checkedDirect006.get ⟨69, by decide⟩).2
theorem direct03692_check : direct03692.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨69, by decide⟩

def direct03693 : DirectRecord := (checkedDirect006.get ⟨70, by decide⟩).2
theorem direct03693_check : direct03693.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨70, by decide⟩

def direct03694 : DirectRecord := (checkedDirect006.get ⟨71, by decide⟩).2
theorem direct03694_check : direct03694.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨71, by decide⟩

def direct03695 : DirectRecord := (checkedDirect006.get ⟨72, by decide⟩).2
theorem direct03695_check : direct03695.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨72, by decide⟩

def direct03696 : DirectRecord := (checkedDirect006.get ⟨73, by decide⟩).2
theorem direct03696_check : direct03696.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨73, by decide⟩

def direct03698 : DirectRecord := (checkedDirect006.get ⟨74, by decide⟩).2
theorem direct03698_check : direct03698.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨74, by decide⟩

def direct03699 : DirectRecord := (checkedDirect006.get ⟨75, by decide⟩).2
theorem direct03699_check : direct03699.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨75, by decide⟩

def direct03700 : DirectRecord := (checkedDirect006.get ⟨76, by decide⟩).2
theorem direct03700_check : direct03700.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨76, by decide⟩

def direct03701 : DirectRecord := (checkedDirect006.get ⟨77, by decide⟩).2
theorem direct03701_check : direct03701.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨77, by decide⟩

def direct03702 : DirectRecord := (checkedDirect006.get ⟨78, by decide⟩).2
theorem direct03702_check : direct03702.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨78, by decide⟩

def direct03703 : DirectRecord := (checkedDirect006.get ⟨79, by decide⟩).2
theorem direct03703_check : direct03703.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨79, by decide⟩

def direct03704 : DirectRecord := (checkedDirect006.get ⟨80, by decide⟩).2
theorem direct03704_check : direct03704.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨80, by decide⟩

def direct03705 : DirectRecord := (checkedDirect006.get ⟨81, by decide⟩).2
theorem direct03705_check : direct03705.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨81, by decide⟩

def direct03706 : DirectRecord := (checkedDirect006.get ⟨82, by decide⟩).2
theorem direct03706_check : direct03706.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨82, by decide⟩

def direct03707 : DirectRecord := (checkedDirect006.get ⟨83, by decide⟩).2
theorem direct03707_check : direct03707.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨83, by decide⟩

def direct03708 : DirectRecord := (checkedDirect006.get ⟨84, by decide⟩).2
theorem direct03708_check : direct03708.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨84, by decide⟩

def direct03709 : DirectRecord := (checkedDirect006.get ⟨85, by decide⟩).2
theorem direct03709_check : direct03709.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨85, by decide⟩

def direct03710 : DirectRecord := (checkedDirect006.get ⟨86, by decide⟩).2
theorem direct03710_check : direct03710.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨86, by decide⟩

def direct03711 : DirectRecord := (checkedDirect006.get ⟨87, by decide⟩).2
theorem direct03711_check : direct03711.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨87, by decide⟩

def direct03712 : DirectRecord := (checkedDirect006.get ⟨88, by decide⟩).2
theorem direct03712_check : direct03712.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨88, by decide⟩

def direct03713 : DirectRecord := (checkedDirect006.get ⟨89, by decide⟩).2
theorem direct03713_check : direct03713.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨89, by decide⟩

def direct03714 : DirectRecord := (checkedDirect006.get ⟨90, by decide⟩).2
theorem direct03714_check : direct03714.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨90, by decide⟩

def direct03715 : DirectRecord := (checkedDirect006.get ⟨91, by decide⟩).2
theorem direct03715_check : direct03715.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨91, by decide⟩

def direct03716 : DirectRecord := (checkedDirect006.get ⟨92, by decide⟩).2
theorem direct03716_check : direct03716.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨92, by decide⟩

def direct03717 : DirectRecord := (checkedDirect006.get ⟨93, by decide⟩).2
theorem direct03717_check : direct03717.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨93, by decide⟩

def direct03719 : DirectRecord := (checkedDirect006.get ⟨94, by decide⟩).2
theorem direct03719_check : direct03719.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨94, by decide⟩

def direct03720 : DirectRecord := (checkedDirect006.get ⟨95, by decide⟩).2
theorem direct03720_check : direct03720.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨95, by decide⟩

def direct03721 : DirectRecord := (checkedDirect006.get ⟨96, by decide⟩).2
theorem direct03721_check : direct03721.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨96, by decide⟩

def direct03722 : DirectRecord := (checkedDirect006.get ⟨97, by decide⟩).2
theorem direct03722_check : direct03722.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨97, by decide⟩

def direct03723 : DirectRecord := (checkedDirect006.get ⟨98, by decide⟩).2
theorem direct03723_check : direct03723.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨98, by decide⟩

def direct03724 : DirectRecord := (checkedDirect006.get ⟨99, by decide⟩).2
theorem direct03724_check : direct03724.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨99, by decide⟩

def direct03725 : DirectRecord := (checkedDirect006.get ⟨100, by decide⟩).2
theorem direct03725_check : direct03725.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨100, by decide⟩

def direct03726 : DirectRecord := (checkedDirect006.get ⟨101, by decide⟩).2
theorem direct03726_check : direct03726.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨101, by decide⟩

def direct03727 : DirectRecord := (checkedDirect006.get ⟨102, by decide⟩).2
theorem direct03727_check : direct03727.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨102, by decide⟩

def direct03728 : DirectRecord := (checkedDirect006.get ⟨103, by decide⟩).2
theorem direct03728_check : direct03728.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨103, by decide⟩

def direct03729 : DirectRecord := (checkedDirect006.get ⟨104, by decide⟩).2
theorem direct03729_check : direct03729.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨104, by decide⟩

def direct03730 : DirectRecord := (checkedDirect006.get ⟨105, by decide⟩).2
theorem direct03730_check : direct03730.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨105, by decide⟩

def direct03731 : DirectRecord := (checkedDirect006.get ⟨106, by decide⟩).2
theorem direct03731_check : direct03731.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨106, by decide⟩

def direct03732 : DirectRecord := (checkedDirect006.get ⟨107, by decide⟩).2
theorem direct03732_check : direct03732.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨107, by decide⟩

def direct03733 : DirectRecord := (checkedDirect006.get ⟨108, by decide⟩).2
theorem direct03733_check : direct03733.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨108, by decide⟩

def direct03734 : DirectRecord := (checkedDirect006.get ⟨109, by decide⟩).2
theorem direct03734_check : direct03734.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨109, by decide⟩

def direct03735 : DirectRecord := (checkedDirect006.get ⟨110, by decide⟩).2
theorem direct03735_check : direct03735.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨110, by decide⟩

def direct03736 : DirectRecord := (checkedDirect006.get ⟨111, by decide⟩).2
theorem direct03736_check : direct03736.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨111, by decide⟩

def direct03737 : DirectRecord := (checkedDirect006.get ⟨112, by decide⟩).2
theorem direct03737_check : direct03737.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨112, by decide⟩

def direct03738 : DirectRecord := (checkedDirect006.get ⟨113, by decide⟩).2
theorem direct03738_check : direct03738.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨113, by decide⟩

def direct03739 : DirectRecord := (checkedDirect006.get ⟨114, by decide⟩).2
theorem direct03739_check : direct03739.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨114, by decide⟩

def direct03740 : DirectRecord := (checkedDirect006.get ⟨115, by decide⟩).2
theorem direct03740_check : direct03740.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨115, by decide⟩

def direct03741 : DirectRecord := (checkedDirect006.get ⟨116, by decide⟩).2
theorem direct03741_check : direct03741.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨116, by decide⟩

def direct03742 : DirectRecord := (checkedDirect006.get ⟨117, by decide⟩).2
theorem direct03742_check : direct03742.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨117, by decide⟩

def direct03743 : DirectRecord := (checkedDirect006.get ⟨118, by decide⟩).2
theorem direct03743_check : direct03743.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨118, by decide⟩

def direct03744 : DirectRecord := (checkedDirect006.get ⟨119, by decide⟩).2
theorem direct03744_check : direct03744.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨119, by decide⟩

def direct03745 : DirectRecord := (checkedDirect006.get ⟨120, by decide⟩).2
theorem direct03745_check : direct03745.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨120, by decide⟩

def direct03746 : DirectRecord := (checkedDirect006.get ⟨121, by decide⟩).2
theorem direct03746_check : direct03746.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨121, by decide⟩

def direct03747 : DirectRecord := (checkedDirect006.get ⟨122, by decide⟩).2
theorem direct03747_check : direct03747.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨122, by decide⟩

def direct03748 : DirectRecord := (checkedDirect006.get ⟨123, by decide⟩).2
theorem direct03748_check : direct03748.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨123, by decide⟩

def direct03749 : DirectRecord := (checkedDirect006.get ⟨124, by decide⟩).2
theorem direct03749_check : direct03749.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨124, by decide⟩

def direct03750 : DirectRecord := (checkedDirect006.get ⟨125, by decide⟩).2
theorem direct03750_check : direct03750.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨125, by decide⟩

def direct03751 : DirectRecord := (checkedDirect006.get ⟨126, by decide⟩).2
theorem direct03751_check : direct03751.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨126, by decide⟩

def direct03752 : DirectRecord := (checkedDirect006.get ⟨127, by decide⟩).2
theorem direct03752_check : direct03752.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨127, by decide⟩

def direct03753 : DirectRecord := (checkedDirect006.get ⟨128, by decide⟩).2
theorem direct03753_check : direct03753.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨128, by decide⟩

def direct03754 : DirectRecord := (checkedDirect006.get ⟨129, by decide⟩).2
theorem direct03754_check : direct03754.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨129, by decide⟩

def direct03755 : DirectRecord := (checkedDirect006.get ⟨130, by decide⟩).2
theorem direct03755_check : direct03755.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨130, by decide⟩

def direct03756 : DirectRecord := (checkedDirect006.get ⟨131, by decide⟩).2
theorem direct03756_check : direct03756.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨131, by decide⟩

def direct03757 : DirectRecord := (checkedDirect006.get ⟨132, by decide⟩).2
theorem direct03757_check : direct03757.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨132, by decide⟩

def direct03758 : DirectRecord := (checkedDirect006.get ⟨133, by decide⟩).2
theorem direct03758_check : direct03758.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨133, by decide⟩

def direct03759 : DirectRecord := (checkedDirect006.get ⟨134, by decide⟩).2
theorem direct03759_check : direct03759.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨134, by decide⟩

def direct03760 : DirectRecord := (checkedDirect006.get ⟨135, by decide⟩).2
theorem direct03760_check : direct03760.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨135, by decide⟩

def direct03761 : DirectRecord := (checkedDirect006.get ⟨136, by decide⟩).2
theorem direct03761_check : direct03761.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨136, by decide⟩

def direct03762 : DirectRecord := (checkedDirect006.get ⟨137, by decide⟩).2
theorem direct03762_check : direct03762.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨137, by decide⟩

def direct03763 : DirectRecord := (checkedDirect006.get ⟨138, by decide⟩).2
theorem direct03763_check : direct03763.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨138, by decide⟩

def direct03764 : DirectRecord := (checkedDirect006.get ⟨139, by decide⟩).2
theorem direct03764_check : direct03764.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨139, by decide⟩

def direct03765 : DirectRecord := (checkedDirect006.get ⟨140, by decide⟩).2
theorem direct03765_check : direct03765.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨140, by decide⟩

def direct03766 : DirectRecord := (checkedDirect006.get ⟨141, by decide⟩).2
theorem direct03766_check : direct03766.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨141, by decide⟩

def direct03767 : DirectRecord := (checkedDirect006.get ⟨142, by decide⟩).2
theorem direct03767_check : direct03767.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨142, by decide⟩

def direct03768 : DirectRecord := (checkedDirect006.get ⟨143, by decide⟩).2
theorem direct03768_check : direct03768.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨143, by decide⟩

def direct03769 : DirectRecord := (checkedDirect006.get ⟨144, by decide⟩).2
theorem direct03769_check : direct03769.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨144, by decide⟩

def direct03770 : DirectRecord := (checkedDirect006.get ⟨145, by decide⟩).2
theorem direct03770_check : direct03770.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨145, by decide⟩

def direct03771 : DirectRecord := (checkedDirect006.get ⟨146, by decide⟩).2
theorem direct03771_check : direct03771.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨146, by decide⟩

def direct03772 : DirectRecord := (checkedDirect006.get ⟨147, by decide⟩).2
theorem direct03772_check : direct03772.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨147, by decide⟩

def direct03773 : DirectRecord := (checkedDirect006.get ⟨148, by decide⟩).2
theorem direct03773_check : direct03773.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨148, by decide⟩

def direct03774 : DirectRecord := (checkedDirect006.get ⟨149, by decide⟩).2
theorem direct03774_check : direct03774.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨149, by decide⟩

def direct03775 : DirectRecord := (checkedDirect006.get ⟨150, by decide⟩).2
theorem direct03775_check : direct03775.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨150, by decide⟩

def direct03776 : DirectRecord := (checkedDirect006.get ⟨151, by decide⟩).2
theorem direct03776_check : direct03776.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨151, by decide⟩

def direct03777 : DirectRecord := (checkedDirect006.get ⟨152, by decide⟩).2
theorem direct03777_check : direct03777.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨152, by decide⟩

def direct03778 : DirectRecord := (checkedDirect006.get ⟨153, by decide⟩).2
theorem direct03778_check : direct03778.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨153, by decide⟩

def direct03779 : DirectRecord := (checkedDirect006.get ⟨154, by decide⟩).2
theorem direct03779_check : direct03779.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨154, by decide⟩

def direct03780 : DirectRecord := (checkedDirect006.get ⟨155, by decide⟩).2
theorem direct03780_check : direct03780.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨155, by decide⟩

def direct03781 : DirectRecord := (checkedDirect006.get ⟨156, by decide⟩).2
theorem direct03781_check : direct03781.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨156, by decide⟩

def direct03782 : DirectRecord := (checkedDirect006.get ⟨157, by decide⟩).2
theorem direct03782_check : direct03782.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨157, by decide⟩

def direct03783 : DirectRecord := (checkedDirect006.get ⟨158, by decide⟩).2
theorem direct03783_check : direct03783.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨158, by decide⟩

def direct03784 : DirectRecord := (checkedDirect006.get ⟨159, by decide⟩).2
theorem direct03784_check : direct03784.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨159, by decide⟩

def direct03785 : DirectRecord := (checkedDirect006.get ⟨160, by decide⟩).2
theorem direct03785_check : direct03785.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨160, by decide⟩

def direct03786 : DirectRecord := (checkedDirect006.get ⟨161, by decide⟩).2
theorem direct03786_check : direct03786.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨161, by decide⟩

def direct03787 : DirectRecord := (checkedDirect006.get ⟨162, by decide⟩).2
theorem direct03787_check : direct03787.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨162, by decide⟩

def direct03788 : DirectRecord := (checkedDirect006.get ⟨163, by decide⟩).2
theorem direct03788_check : direct03788.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨163, by decide⟩

def direct03789 : DirectRecord := (checkedDirect006.get ⟨164, by decide⟩).2
theorem direct03789_check : direct03789.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨164, by decide⟩

def direct03791 : DirectRecord := (checkedDirect006.get ⟨165, by decide⟩).2
theorem direct03791_check : direct03791.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨165, by decide⟩

def direct03792 : DirectRecord := (checkedDirect006.get ⟨166, by decide⟩).2
theorem direct03792_check : direct03792.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨166, by decide⟩

def direct03793 : DirectRecord := (checkedDirect006.get ⟨167, by decide⟩).2
theorem direct03793_check : direct03793.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨167, by decide⟩

def direct03794 : DirectRecord := (checkedDirect006.get ⟨168, by decide⟩).2
theorem direct03794_check : direct03794.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨168, by decide⟩

def direct03795 : DirectRecord := (checkedDirect006.get ⟨169, by decide⟩).2
theorem direct03795_check : direct03795.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨169, by decide⟩

def direct03796 : DirectRecord := (checkedDirect006.get ⟨170, by decide⟩).2
theorem direct03796_check : direct03796.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨170, by decide⟩

def direct03800 : DirectRecord := (checkedDirect006.get ⟨171, by decide⟩).2
theorem direct03800_check : direct03800.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨171, by decide⟩

def direct03802 : DirectRecord := (checkedDirect006.get ⟨172, by decide⟩).2
theorem direct03802_check : direct03802.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨172, by decide⟩

def direct03804 : DirectRecord := (checkedDirect006.get ⟨173, by decide⟩).2
theorem direct03804_check : direct03804.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨173, by decide⟩

def direct03806 : DirectRecord := (checkedDirect006.get ⟨174, by decide⟩).2
theorem direct03806_check : direct03806.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨174, by decide⟩

def direct03807 : DirectRecord := (checkedDirect006.get ⟨175, by decide⟩).2
theorem direct03807_check : direct03807.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨175, by decide⟩

def direct03808 : DirectRecord := (checkedDirect006.get ⟨176, by decide⟩).2
theorem direct03808_check : direct03808.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨176, by decide⟩

def direct03809 : DirectRecord := (checkedDirect006.get ⟨177, by decide⟩).2
theorem direct03809_check : direct03809.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨177, by decide⟩

def direct03810 : DirectRecord := (checkedDirect006.get ⟨178, by decide⟩).2
theorem direct03810_check : direct03810.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨178, by decide⟩

def direct03812 : DirectRecord := (checkedDirect006.get ⟨179, by decide⟩).2
theorem direct03812_check : direct03812.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨179, by decide⟩

def direct03815 : DirectRecord := (checkedDirect006.get ⟨180, by decide⟩).2
theorem direct03815_check : direct03815.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨180, by decide⟩

def direct03816 : DirectRecord := (checkedDirect006.get ⟨181, by decide⟩).2
theorem direct03816_check : direct03816.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨181, by decide⟩

def direct03817 : DirectRecord := (checkedDirect006.get ⟨182, by decide⟩).2
theorem direct03817_check : direct03817.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨182, by decide⟩

def direct03819 : DirectRecord := (checkedDirect006.get ⟨183, by decide⟩).2
theorem direct03819_check : direct03819.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨183, by decide⟩

def direct03820 : DirectRecord := (checkedDirect006.get ⟨184, by decide⟩).2
theorem direct03820_check : direct03820.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨184, by decide⟩

def direct03824 : DirectRecord := (checkedDirect006.get ⟨185, by decide⟩).2
theorem direct03824_check : direct03824.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨185, by decide⟩

def direct03826 : DirectRecord := (checkedDirect006.get ⟨186, by decide⟩).2
theorem direct03826_check : direct03826.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨186, by decide⟩

def direct03828 : DirectRecord := (checkedDirect006.get ⟨187, by decide⟩).2
theorem direct03828_check : direct03828.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨187, by decide⟩

def direct03829 : DirectRecord := (checkedDirect006.get ⟨188, by decide⟩).2
theorem direct03829_check : direct03829.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨188, by decide⟩

def direct03831 : DirectRecord := (checkedDirect006.get ⟨189, by decide⟩).2
theorem direct03831_check : direct03831.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨189, by decide⟩

def direct03832 : DirectRecord := (checkedDirect006.get ⟨190, by decide⟩).2
theorem direct03832_check : direct03832.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨190, by decide⟩

def direct03833 : DirectRecord := (checkedDirect006.get ⟨191, by decide⟩).2
theorem direct03833_check : direct03833.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨191, by decide⟩

def direct03834 : DirectRecord := (checkedDirect006.get ⟨192, by decide⟩).2
theorem direct03834_check : direct03834.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨192, by decide⟩

def direct03835 : DirectRecord := (checkedDirect006.get ⟨193, by decide⟩).2
theorem direct03835_check : direct03835.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨193, by decide⟩

def direct03836 : DirectRecord := (checkedDirect006.get ⟨194, by decide⟩).2
theorem direct03836_check : direct03836.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨194, by decide⟩

def direct03837 : DirectRecord := (checkedDirect006.get ⟨195, by decide⟩).2
theorem direct03837_check : direct03837.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨195, by decide⟩

def direct03838 : DirectRecord := (checkedDirect006.get ⟨196, by decide⟩).2
theorem direct03838_check : direct03838.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨196, by decide⟩

def direct03839 : DirectRecord := (checkedDirect006.get ⟨197, by decide⟩).2
theorem direct03839_check : direct03839.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨197, by decide⟩

def direct03840 : DirectRecord := (checkedDirect006.get ⟨198, by decide⟩).2
theorem direct03840_check : direct03840.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨198, by decide⟩

def direct03841 : DirectRecord := (checkedDirect006.get ⟨199, by decide⟩).2
theorem direct03841_check : direct03841.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨199, by decide⟩

def direct03842 : DirectRecord := (checkedDirect006.get ⟨200, by decide⟩).2
theorem direct03842_check : direct03842.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨200, by decide⟩

def direct03843 : DirectRecord := (checkedDirect006.get ⟨201, by decide⟩).2
theorem direct03843_check : direct03843.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨201, by decide⟩

def direct03844 : DirectRecord := (checkedDirect006.get ⟨202, by decide⟩).2
theorem direct03844_check : direct03844.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨202, by decide⟩

def direct03846 : DirectRecord := (checkedDirect006.get ⟨203, by decide⟩).2
theorem direct03846_check : direct03846.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨203, by decide⟩

def direct03847 : DirectRecord := (checkedDirect006.get ⟨204, by decide⟩).2
theorem direct03847_check : direct03847.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨204, by decide⟩

def direct03848 : DirectRecord := (checkedDirect006.get ⟨205, by decide⟩).2
theorem direct03848_check : direct03848.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨205, by decide⟩

def direct03849 : DirectRecord := (checkedDirect006.get ⟨206, by decide⟩).2
theorem direct03849_check : direct03849.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨206, by decide⟩

def direct03850 : DirectRecord := (checkedDirect006.get ⟨207, by decide⟩).2
theorem direct03850_check : direct03850.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨207, by decide⟩

def direct03851 : DirectRecord := (checkedDirect006.get ⟨208, by decide⟩).2
theorem direct03851_check : direct03851.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨208, by decide⟩

def direct03852 : DirectRecord := (checkedDirect006.get ⟨209, by decide⟩).2
theorem direct03852_check : direct03852.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨209, by decide⟩

def direct03853 : DirectRecord := (checkedDirect006.get ⟨210, by decide⟩).2
theorem direct03853_check : direct03853.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨210, by decide⟩

def direct03854 : DirectRecord := (checkedDirect006.get ⟨211, by decide⟩).2
theorem direct03854_check : direct03854.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨211, by decide⟩

def direct03855 : DirectRecord := (checkedDirect006.get ⟨212, by decide⟩).2
theorem direct03855_check : direct03855.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨212, by decide⟩

def direct03856 : DirectRecord := (checkedDirect006.get ⟨213, by decide⟩).2
theorem direct03856_check : direct03856.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨213, by decide⟩

def direct03857 : DirectRecord := (checkedDirect006.get ⟨214, by decide⟩).2
theorem direct03857_check : direct03857.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨214, by decide⟩

def direct03859 : DirectRecord := (checkedDirect006.get ⟨215, by decide⟩).2
theorem direct03859_check : direct03859.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨215, by decide⟩

def direct03860 : DirectRecord := (checkedDirect006.get ⟨216, by decide⟩).2
theorem direct03860_check : direct03860.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨216, by decide⟩

def direct03862 : DirectRecord := (checkedDirect006.get ⟨217, by decide⟩).2
theorem direct03862_check : direct03862.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨217, by decide⟩

def direct03864 : DirectRecord := (checkedDirect006.get ⟨218, by decide⟩).2
theorem direct03864_check : direct03864.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨218, by decide⟩

def direct03865 : DirectRecord := (checkedDirect006.get ⟨219, by decide⟩).2
theorem direct03865_check : direct03865.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨219, by decide⟩

def direct03866 : DirectRecord := (checkedDirect006.get ⟨220, by decide⟩).2
theorem direct03866_check : direct03866.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨220, by decide⟩

def direct03867 : DirectRecord := (checkedDirect006.get ⟨221, by decide⟩).2
theorem direct03867_check : direct03867.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨221, by decide⟩

def direct03868 : DirectRecord := (checkedDirect006.get ⟨222, by decide⟩).2
theorem direct03868_check : direct03868.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨222, by decide⟩

def direct03869 : DirectRecord := (checkedDirect006.get ⟨223, by decide⟩).2
theorem direct03869_check : direct03869.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨223, by decide⟩

def direct03870 : DirectRecord := (checkedDirect006.get ⟨224, by decide⟩).2
theorem direct03870_check : direct03870.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨224, by decide⟩

def direct03871 : DirectRecord := (checkedDirect006.get ⟨225, by decide⟩).2
theorem direct03871_check : direct03871.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨225, by decide⟩

def direct03872 : DirectRecord := (checkedDirect006.get ⟨226, by decide⟩).2
theorem direct03872_check : direct03872.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨226, by decide⟩

def direct03873 : DirectRecord := (checkedDirect006.get ⟨227, by decide⟩).2
theorem direct03873_check : direct03873.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨227, by decide⟩

def direct03874 : DirectRecord := (checkedDirect006.get ⟨228, by decide⟩).2
theorem direct03874_check : direct03874.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨228, by decide⟩

def direct03875 : DirectRecord := (checkedDirect006.get ⟨229, by decide⟩).2
theorem direct03875_check : direct03875.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨229, by decide⟩

def direct03876 : DirectRecord := (checkedDirect006.get ⟨230, by decide⟩).2
theorem direct03876_check : direct03876.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨230, by decide⟩

def direct03877 : DirectRecord := (checkedDirect006.get ⟨231, by decide⟩).2
theorem direct03877_check : direct03877.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨231, by decide⟩

def direct03878 : DirectRecord := (checkedDirect006.get ⟨232, by decide⟩).2
theorem direct03878_check : direct03878.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨232, by decide⟩

def direct03879 : DirectRecord := (checkedDirect006.get ⟨233, by decide⟩).2
theorem direct03879_check : direct03879.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨233, by decide⟩

def direct03880 : DirectRecord := (checkedDirect006.get ⟨234, by decide⟩).2
theorem direct03880_check : direct03880.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨234, by decide⟩

def direct03881 : DirectRecord := (checkedDirect006.get ⟨235, by decide⟩).2
theorem direct03881_check : direct03881.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨235, by decide⟩

def direct03882 : DirectRecord := (checkedDirect006.get ⟨236, by decide⟩).2
theorem direct03882_check : direct03882.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨236, by decide⟩

def direct03883 : DirectRecord := (checkedDirect006.get ⟨237, by decide⟩).2
theorem direct03883_check : direct03883.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨237, by decide⟩

def direct03884 : DirectRecord := (checkedDirect006.get ⟨238, by decide⟩).2
theorem direct03884_check : direct03884.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨238, by decide⟩

def direct03885 : DirectRecord := (checkedDirect006.get ⟨239, by decide⟩).2
theorem direct03885_check : direct03885.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨239, by decide⟩

def direct03886 : DirectRecord := (checkedDirect006.get ⟨240, by decide⟩).2
theorem direct03886_check : direct03886.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨240, by decide⟩

def direct03887 : DirectRecord := (checkedDirect006.get ⟨241, by decide⟩).2
theorem direct03887_check : direct03887.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨241, by decide⟩

def direct03888 : DirectRecord := (checkedDirect006.get ⟨242, by decide⟩).2
theorem direct03888_check : direct03888.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨242, by decide⟩

def direct03889 : DirectRecord := (checkedDirect006.get ⟨243, by decide⟩).2
theorem direct03889_check : direct03889.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨243, by decide⟩

def direct03890 : DirectRecord := (checkedDirect006.get ⟨244, by decide⟩).2
theorem direct03890_check : direct03890.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨244, by decide⟩

def direct03891 : DirectRecord := (checkedDirect006.get ⟨245, by decide⟩).2
theorem direct03891_check : direct03891.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨245, by decide⟩

def direct03892 : DirectRecord := (checkedDirect006.get ⟨246, by decide⟩).2
theorem direct03892_check : direct03892.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨246, by decide⟩

def direct03893 : DirectRecord := (checkedDirect006.get ⟨247, by decide⟩).2
theorem direct03893_check : direct03893.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨247, by decide⟩

def direct03894 : DirectRecord := (checkedDirect006.get ⟨248, by decide⟩).2
theorem direct03894_check : direct03894.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨248, by decide⟩

def direct03895 : DirectRecord := (checkedDirect006.get ⟨249, by decide⟩).2
theorem direct03895_check : direct03895.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨249, by decide⟩

def direct03896 : DirectRecord := (checkedDirect006.get ⟨250, by decide⟩).2
theorem direct03896_check : direct03896.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨250, by decide⟩

def direct03897 : DirectRecord := (checkedDirect006.get ⟨251, by decide⟩).2
theorem direct03897_check : direct03897.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨251, by decide⟩

def direct03898 : DirectRecord := (checkedDirect006.get ⟨252, by decide⟩).2
theorem direct03898_check : direct03898.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨252, by decide⟩

def direct03899 : DirectRecord := (checkedDirect006.get ⟨253, by decide⟩).2
theorem direct03899_check : direct03899.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨253, by decide⟩

def direct03900 : DirectRecord := (checkedDirect006.get ⟨254, by decide⟩).2
theorem direct03900_check : direct03900.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨254, by decide⟩

def direct03901 : DirectRecord := (checkedDirect006.get ⟨255, by decide⟩).2
theorem direct03901_check : direct03901.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨255, by decide⟩

def direct03902 : DirectRecord := (checkedDirect006.get ⟨256, by decide⟩).2
theorem direct03902_check : direct03902.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨256, by decide⟩

def direct03903 : DirectRecord := (checkedDirect006.get ⟨257, by decide⟩).2
theorem direct03903_check : direct03903.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨257, by decide⟩

def direct03904 : DirectRecord := (checkedDirect006.get ⟨258, by decide⟩).2
theorem direct03904_check : direct03904.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨258, by decide⟩

def direct03905 : DirectRecord := (checkedDirect006.get ⟨259, by decide⟩).2
theorem direct03905_check : direct03905.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨259, by decide⟩

def direct03906 : DirectRecord := (checkedDirect006.get ⟨260, by decide⟩).2
theorem direct03906_check : direct03906.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨260, by decide⟩

def direct03907 : DirectRecord := (checkedDirect006.get ⟨261, by decide⟩).2
theorem direct03907_check : direct03907.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨261, by decide⟩

def direct03908 : DirectRecord := (checkedDirect006.get ⟨262, by decide⟩).2
theorem direct03908_check : direct03908.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨262, by decide⟩

def direct03909 : DirectRecord := (checkedDirect006.get ⟨263, by decide⟩).2
theorem direct03909_check : direct03909.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨263, by decide⟩

def direct03910 : DirectRecord := (checkedDirect006.get ⟨264, by decide⟩).2
theorem direct03910_check : direct03910.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨264, by decide⟩

def direct03911 : DirectRecord := (checkedDirect006.get ⟨265, by decide⟩).2
theorem direct03911_check : direct03911.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨265, by decide⟩

def direct03913 : DirectRecord := (checkedDirect006.get ⟨266, by decide⟩).2
theorem direct03913_check : direct03913.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨266, by decide⟩

def direct03915 : DirectRecord := (checkedDirect006.get ⟨267, by decide⟩).2
theorem direct03915_check : direct03915.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨267, by decide⟩

def direct03917 : DirectRecord := (checkedDirect006.get ⟨268, by decide⟩).2
theorem direct03917_check : direct03917.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨268, by decide⟩

def direct03920 : DirectRecord := (checkedDirect006.get ⟨269, by decide⟩).2
theorem direct03920_check : direct03920.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨269, by decide⟩

def direct03922 : DirectRecord := (checkedDirect006.get ⟨270, by decide⟩).2
theorem direct03922_check : direct03922.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨270, by decide⟩

def direct03923 : DirectRecord := (checkedDirect006.get ⟨271, by decide⟩).2
theorem direct03923_check : direct03923.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨271, by decide⟩

def direct03925 : DirectRecord := (checkedDirect006.get ⟨272, by decide⟩).2
theorem direct03925_check : direct03925.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨272, by decide⟩

def direct03926 : DirectRecord := (checkedDirect006.get ⟨273, by decide⟩).2
theorem direct03926_check : direct03926.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨273, by decide⟩

def direct03927 : DirectRecord := (checkedDirect006.get ⟨274, by decide⟩).2
theorem direct03927_check : direct03927.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨274, by decide⟩

def direct03929 : DirectRecord := (checkedDirect006.get ⟨275, by decide⟩).2
theorem direct03929_check : direct03929.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨275, by decide⟩

def direct03930 : DirectRecord := (checkedDirect006.get ⟨276, by decide⟩).2
theorem direct03930_check : direct03930.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨276, by decide⟩

def direct03931 : DirectRecord := (checkedDirect006.get ⟨277, by decide⟩).2
theorem direct03931_check : direct03931.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨277, by decide⟩

def direct03932 : DirectRecord := (checkedDirect006.get ⟨278, by decide⟩).2
theorem direct03932_check : direct03932.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨278, by decide⟩

def direct03933 : DirectRecord := (checkedDirect006.get ⟨279, by decide⟩).2
theorem direct03933_check : direct03933.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨279, by decide⟩

def direct03934 : DirectRecord := (checkedDirect006.get ⟨280, by decide⟩).2
theorem direct03934_check : direct03934.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨280, by decide⟩

def direct03935 : DirectRecord := (checkedDirect006.get ⟨281, by decide⟩).2
theorem direct03935_check : direct03935.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨281, by decide⟩

def direct03936 : DirectRecord := (checkedDirect006.get ⟨282, by decide⟩).2
theorem direct03936_check : direct03936.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨282, by decide⟩

def direct03938 : DirectRecord := (checkedDirect006.get ⟨283, by decide⟩).2
theorem direct03938_check : direct03938.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨283, by decide⟩

def direct03939 : DirectRecord := (checkedDirect006.get ⟨284, by decide⟩).2
theorem direct03939_check : direct03939.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨284, by decide⟩

def direct03940 : DirectRecord := (checkedDirect006.get ⟨285, by decide⟩).2
theorem direct03940_check : direct03940.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨285, by decide⟩

def direct03941 : DirectRecord := (checkedDirect006.get ⟨286, by decide⟩).2
theorem direct03941_check : direct03941.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨286, by decide⟩

def direct03942 : DirectRecord := (checkedDirect006.get ⟨287, by decide⟩).2
theorem direct03942_check : direct03942.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨287, by decide⟩

def direct03943 : DirectRecord := (checkedDirect006.get ⟨288, by decide⟩).2
theorem direct03943_check : direct03943.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨288, by decide⟩

def direct03944 : DirectRecord := (checkedDirect006.get ⟨289, by decide⟩).2
theorem direct03944_check : direct03944.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨289, by decide⟩

def direct03945 : DirectRecord := (checkedDirect006.get ⟨290, by decide⟩).2
theorem direct03945_check : direct03945.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨290, by decide⟩

def direct03946 : DirectRecord := (checkedDirect006.get ⟨291, by decide⟩).2
theorem direct03946_check : direct03946.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨291, by decide⟩

def direct03947 : DirectRecord := (checkedDirect006.get ⟨292, by decide⟩).2
theorem direct03947_check : direct03947.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨292, by decide⟩

def direct03948 : DirectRecord := (checkedDirect006.get ⟨293, by decide⟩).2
theorem direct03948_check : direct03948.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨293, by decide⟩

def direct03949 : DirectRecord := (checkedDirect006.get ⟨294, by decide⟩).2
theorem direct03949_check : direct03949.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨294, by decide⟩

def direct03950 : DirectRecord := (checkedDirect006.get ⟨295, by decide⟩).2
theorem direct03950_check : direct03950.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨295, by decide⟩

def direct03951 : DirectRecord := (checkedDirect006.get ⟨296, by decide⟩).2
theorem direct03951_check : direct03951.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨296, by decide⟩

def direct03952 : DirectRecord := (checkedDirect006.get ⟨297, by decide⟩).2
theorem direct03952_check : direct03952.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨297, by decide⟩

def direct03953 : DirectRecord := (checkedDirect006.get ⟨298, by decide⟩).2
theorem direct03953_check : direct03953.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨298, by decide⟩

def direct03954 : DirectRecord := (checkedDirect006.get ⟨299, by decide⟩).2
theorem direct03954_check : direct03954.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨299, by decide⟩

def direct03955 : DirectRecord := (checkedDirect006.get ⟨300, by decide⟩).2
theorem direct03955_check : direct03955.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨300, by decide⟩

def direct03956 : DirectRecord := (checkedDirect006.get ⟨301, by decide⟩).2
theorem direct03956_check : direct03956.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨301, by decide⟩

def direct03957 : DirectRecord := (checkedDirect006.get ⟨302, by decide⟩).2
theorem direct03957_check : direct03957.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨302, by decide⟩

def direct03959 : DirectRecord := (checkedDirect006.get ⟨303, by decide⟩).2
theorem direct03959_check : direct03959.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨303, by decide⟩

def direct03960 : DirectRecord := (checkedDirect006.get ⟨304, by decide⟩).2
theorem direct03960_check : direct03960.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨304, by decide⟩

def direct03961 : DirectRecord := (checkedDirect006.get ⟨305, by decide⟩).2
theorem direct03961_check : direct03961.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨305, by decide⟩

def direct03962 : DirectRecord := (checkedDirect006.get ⟨306, by decide⟩).2
theorem direct03962_check : direct03962.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨306, by decide⟩

def direct03963 : DirectRecord := (checkedDirect006.get ⟨307, by decide⟩).2
theorem direct03963_check : direct03963.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨307, by decide⟩

def direct03965 : DirectRecord := (checkedDirect006.get ⟨308, by decide⟩).2
theorem direct03965_check : direct03965.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨308, by decide⟩

def direct03966 : DirectRecord := (checkedDirect006.get ⟨309, by decide⟩).2
theorem direct03966_check : direct03966.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨309, by decide⟩

def direct03967 : DirectRecord := (checkedDirect006.get ⟨310, by decide⟩).2
theorem direct03967_check : direct03967.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨310, by decide⟩

def direct03968 : DirectRecord := (checkedDirect006.get ⟨311, by decide⟩).2
theorem direct03968_check : direct03968.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨311, by decide⟩

def direct03969 : DirectRecord := (checkedDirect006.get ⟨312, by decide⟩).2
theorem direct03969_check : direct03969.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨312, by decide⟩

def direct03970 : DirectRecord := (checkedDirect006.get ⟨313, by decide⟩).2
theorem direct03970_check : direct03970.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨313, by decide⟩

def direct03971 : DirectRecord := (checkedDirect006.get ⟨314, by decide⟩).2
theorem direct03971_check : direct03971.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨314, by decide⟩

def direct03972 : DirectRecord := (checkedDirect006.get ⟨315, by decide⟩).2
theorem direct03972_check : direct03972.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨315, by decide⟩

def direct03973 : DirectRecord := (checkedDirect006.get ⟨316, by decide⟩).2
theorem direct03973_check : direct03973.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨316, by decide⟩

def direct03974 : DirectRecord := (checkedDirect006.get ⟨317, by decide⟩).2
theorem direct03974_check : direct03974.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨317, by decide⟩

def direct03975 : DirectRecord := (checkedDirect006.get ⟨318, by decide⟩).2
theorem direct03975_check : direct03975.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨318, by decide⟩

def direct03977 : DirectRecord := (checkedDirect006.get ⟨319, by decide⟩).2
theorem direct03977_check : direct03977.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨319, by decide⟩

def direct03978 : DirectRecord := (checkedDirect006.get ⟨320, by decide⟩).2
theorem direct03978_check : direct03978.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨320, by decide⟩

def direct03980 : DirectRecord := (checkedDirect006.get ⟨321, by decide⟩).2
theorem direct03980_check : direct03980.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨321, by decide⟩

def direct03981 : DirectRecord := (checkedDirect006.get ⟨322, by decide⟩).2
theorem direct03981_check : direct03981.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨322, by decide⟩

def direct03982 : DirectRecord := (checkedDirect006.get ⟨323, by decide⟩).2
theorem direct03982_check : direct03982.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨323, by decide⟩

def direct03983 : DirectRecord := (checkedDirect006.get ⟨324, by decide⟩).2
theorem direct03983_check : direct03983.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨324, by decide⟩

def direct03984 : DirectRecord := (checkedDirect006.get ⟨325, by decide⟩).2
theorem direct03984_check : direct03984.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨325, by decide⟩

def direct03986 : DirectRecord := (checkedDirect006.get ⟨326, by decide⟩).2
theorem direct03986_check : direct03986.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨326, by decide⟩

def direct03987 : DirectRecord := (checkedDirect006.get ⟨327, by decide⟩).2
theorem direct03987_check : direct03987.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨327, by decide⟩

def direct03988 : DirectRecord := (checkedDirect006.get ⟨328, by decide⟩).2
theorem direct03988_check : direct03988.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨328, by decide⟩

def direct03989 : DirectRecord := (checkedDirect006.get ⟨329, by decide⟩).2
theorem direct03989_check : direct03989.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨329, by decide⟩

def direct03990 : DirectRecord := (checkedDirect006.get ⟨330, by decide⟩).2
theorem direct03990_check : direct03990.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨330, by decide⟩

def direct03991 : DirectRecord := (checkedDirect006.get ⟨331, by decide⟩).2
theorem direct03991_check : direct03991.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨331, by decide⟩

def direct03992 : DirectRecord := (checkedDirect006.get ⟨332, by decide⟩).2
theorem direct03992_check : direct03992.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨332, by decide⟩

def direct03993 : DirectRecord := (checkedDirect006.get ⟨333, by decide⟩).2
theorem direct03993_check : direct03993.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨333, by decide⟩

def direct03994 : DirectRecord := (checkedDirect006.get ⟨334, by decide⟩).2
theorem direct03994_check : direct03994.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨334, by decide⟩

def direct03995 : DirectRecord := (checkedDirect006.get ⟨335, by decide⟩).2
theorem direct03995_check : direct03995.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨335, by decide⟩

def direct03996 : DirectRecord := (checkedDirect006.get ⟨336, by decide⟩).2
theorem direct03996_check : direct03996.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨336, by decide⟩

def direct03998 : DirectRecord := (checkedDirect006.get ⟨337, by decide⟩).2
theorem direct03998_check : direct03998.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨337, by decide⟩

def direct03999 : DirectRecord := (checkedDirect006.get ⟨338, by decide⟩).2
theorem direct03999_check : direct03999.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨338, by decide⟩

def direct04000 : DirectRecord := (checkedDirect006.get ⟨339, by decide⟩).2
theorem direct04000_check : direct04000.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨339, by decide⟩

def direct04001 : DirectRecord := (checkedDirect006.get ⟨340, by decide⟩).2
theorem direct04001_check : direct04001.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨340, by decide⟩

def direct04002 : DirectRecord := (checkedDirect006.get ⟨341, by decide⟩).2
theorem direct04002_check : direct04002.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨341, by decide⟩

def direct04003 : DirectRecord := (checkedDirect006.get ⟨342, by decide⟩).2
theorem direct04003_check : direct04003.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨342, by decide⟩

def direct04006 : DirectRecord := (checkedDirect006.get ⟨343, by decide⟩).2
theorem direct04006_check : direct04006.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨343, by decide⟩

def direct04007 : DirectRecord := (checkedDirect006.get ⟨344, by decide⟩).2
theorem direct04007_check : direct04007.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨344, by decide⟩

def direct04008 : DirectRecord := (checkedDirect006.get ⟨345, by decide⟩).2
theorem direct04008_check : direct04008.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨345, by decide⟩

def direct04009 : DirectRecord := (checkedDirect006.get ⟨346, by decide⟩).2
theorem direct04009_check : direct04009.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨346, by decide⟩

def direct04010 : DirectRecord := (checkedDirect006.get ⟨347, by decide⟩).2
theorem direct04010_check : direct04010.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨347, by decide⟩

def direct04011 : DirectRecord := (checkedDirect006.get ⟨348, by decide⟩).2
theorem direct04011_check : direct04011.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨348, by decide⟩

def direct04012 : DirectRecord := (checkedDirect006.get ⟨349, by decide⟩).2
theorem direct04012_check : direct04012.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨349, by decide⟩

def direct04013 : DirectRecord := (checkedDirect006.get ⟨350, by decide⟩).2
theorem direct04013_check : direct04013.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨350, by decide⟩

def direct04014 : DirectRecord := (checkedDirect006.get ⟨351, by decide⟩).2
theorem direct04014_check : direct04014.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨351, by decide⟩

def direct04015 : DirectRecord := (checkedDirect006.get ⟨352, by decide⟩).2
theorem direct04015_check : direct04015.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨352, by decide⟩

def direct04017 : DirectRecord := (checkedDirect006.get ⟨353, by decide⟩).2
theorem direct04017_check : direct04017.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨353, by decide⟩

def direct04019 : DirectRecord := (checkedDirect006.get ⟨354, by decide⟩).2
theorem direct04019_check : direct04019.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨354, by decide⟩

def direct04020 : DirectRecord := (checkedDirect006.get ⟨355, by decide⟩).2
theorem direct04020_check : direct04020.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨355, by decide⟩

def direct04021 : DirectRecord := (checkedDirect006.get ⟨356, by decide⟩).2
theorem direct04021_check : direct04021.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨356, by decide⟩

def direct04022 : DirectRecord := (checkedDirect006.get ⟨357, by decide⟩).2
theorem direct04022_check : direct04022.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨357, by decide⟩

def direct04023 : DirectRecord := (checkedDirect006.get ⟨358, by decide⟩).2
theorem direct04023_check : direct04023.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨358, by decide⟩

def direct04024 : DirectRecord := (checkedDirect006.get ⟨359, by decide⟩).2
theorem direct04024_check : direct04024.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨359, by decide⟩

def direct04025 : DirectRecord := (checkedDirect006.get ⟨360, by decide⟩).2
theorem direct04025_check : direct04025.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨360, by decide⟩

def direct04026 : DirectRecord := (checkedDirect006.get ⟨361, by decide⟩).2
theorem direct04026_check : direct04026.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨361, by decide⟩

def direct04027 : DirectRecord := (checkedDirect006.get ⟨362, by decide⟩).2
theorem direct04027_check : direct04027.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨362, by decide⟩

def direct04028 : DirectRecord := (checkedDirect006.get ⟨363, by decide⟩).2
theorem direct04028_check : direct04028.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨363, by decide⟩

def direct04029 : DirectRecord := (checkedDirect006.get ⟨364, by decide⟩).2
theorem direct04029_check : direct04029.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨364, by decide⟩

def direct04030 : DirectRecord := (checkedDirect006.get ⟨365, by decide⟩).2
theorem direct04030_check : direct04030.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨365, by decide⟩

def direct04031 : DirectRecord := (checkedDirect006.get ⟨366, by decide⟩).2
theorem direct04031_check : direct04031.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨366, by decide⟩

def direct04032 : DirectRecord := (checkedDirect006.get ⟨367, by decide⟩).2
theorem direct04032_check : direct04032.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨367, by decide⟩

def direct04033 : DirectRecord := (checkedDirect006.get ⟨368, by decide⟩).2
theorem direct04033_check : direct04033.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨368, by decide⟩

def direct04034 : DirectRecord := (checkedDirect006.get ⟨369, by decide⟩).2
theorem direct04034_check : direct04034.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨369, by decide⟩

def direct04035 : DirectRecord := (checkedDirect006.get ⟨370, by decide⟩).2
theorem direct04035_check : direct04035.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨370, by decide⟩

def direct04036 : DirectRecord := (checkedDirect006.get ⟨371, by decide⟩).2
theorem direct04036_check : direct04036.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨371, by decide⟩

def direct04037 : DirectRecord := (checkedDirect006.get ⟨372, by decide⟩).2
theorem direct04037_check : direct04037.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨372, by decide⟩

def direct04038 : DirectRecord := (checkedDirect006.get ⟨373, by decide⟩).2
theorem direct04038_check : direct04038.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨373, by decide⟩

def direct04039 : DirectRecord := (checkedDirect006.get ⟨374, by decide⟩).2
theorem direct04039_check : direct04039.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨374, by decide⟩

def direct04040 : DirectRecord := (checkedDirect006.get ⟨375, by decide⟩).2
theorem direct04040_check : direct04040.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨375, by decide⟩

def direct04041 : DirectRecord := (checkedDirect006.get ⟨376, by decide⟩).2
theorem direct04041_check : direct04041.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨376, by decide⟩

def direct04042 : DirectRecord := (checkedDirect006.get ⟨377, by decide⟩).2
theorem direct04042_check : direct04042.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨377, by decide⟩

def direct04043 : DirectRecord := (checkedDirect006.get ⟨378, by decide⟩).2
theorem direct04043_check : direct04043.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨378, by decide⟩

def direct04044 : DirectRecord := (checkedDirect006.get ⟨379, by decide⟩).2
theorem direct04044_check : direct04044.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨379, by decide⟩

def direct04045 : DirectRecord := (checkedDirect006.get ⟨380, by decide⟩).2
theorem direct04045_check : direct04045.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨380, by decide⟩

def direct04046 : DirectRecord := (checkedDirect006.get ⟨381, by decide⟩).2
theorem direct04046_check : direct04046.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨381, by decide⟩

def direct04047 : DirectRecord := (checkedDirect006.get ⟨382, by decide⟩).2
theorem direct04047_check : direct04047.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨382, by decide⟩

def direct04048 : DirectRecord := (checkedDirect006.get ⟨383, by decide⟩).2
theorem direct04048_check : direct04048.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨383, by decide⟩

def direct04049 : DirectRecord := (checkedDirect006.get ⟨384, by decide⟩).2
theorem direct04049_check : direct04049.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨384, by decide⟩

def direct04050 : DirectRecord := (checkedDirect006.get ⟨385, by decide⟩).2
theorem direct04050_check : direct04050.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨385, by decide⟩

def direct04051 : DirectRecord := (checkedDirect006.get ⟨386, by decide⟩).2
theorem direct04051_check : direct04051.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨386, by decide⟩

def direct04052 : DirectRecord := (checkedDirect006.get ⟨387, by decide⟩).2
theorem direct04052_check : direct04052.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨387, by decide⟩

def direct04053 : DirectRecord := (checkedDirect006.get ⟨388, by decide⟩).2
theorem direct04053_check : direct04053.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨388, by decide⟩

def direct04054 : DirectRecord := (checkedDirect006.get ⟨389, by decide⟩).2
theorem direct04054_check : direct04054.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨389, by decide⟩

def direct04055 : DirectRecord := (checkedDirect006.get ⟨390, by decide⟩).2
theorem direct04055_check : direct04055.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨390, by decide⟩

def direct04056 : DirectRecord := (checkedDirect006.get ⟨391, by decide⟩).2
theorem direct04056_check : direct04056.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨391, by decide⟩

def direct04057 : DirectRecord := (checkedDirect006.get ⟨392, by decide⟩).2
theorem direct04057_check : direct04057.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨392, by decide⟩

def direct04058 : DirectRecord := (checkedDirect006.get ⟨393, by decide⟩).2
theorem direct04058_check : direct04058.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨393, by decide⟩

def direct04059 : DirectRecord := (checkedDirect006.get ⟨394, by decide⟩).2
theorem direct04059_check : direct04059.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨394, by decide⟩

def direct04061 : DirectRecord := (checkedDirect006.get ⟨395, by decide⟩).2
theorem direct04061_check : direct04061.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨395, by decide⟩

def direct04062 : DirectRecord := (checkedDirect006.get ⟨396, by decide⟩).2
theorem direct04062_check : direct04062.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨396, by decide⟩

def direct04063 : DirectRecord := (checkedDirect006.get ⟨397, by decide⟩).2
theorem direct04063_check : direct04063.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨397, by decide⟩

def direct04064 : DirectRecord := (checkedDirect006.get ⟨398, by decide⟩).2
theorem direct04064_check : direct04064.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨398, by decide⟩

def direct04066 : DirectRecord := (checkedDirect006.get ⟨399, by decide⟩).2
theorem direct04066_check : direct04066.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨399, by decide⟩

def direct04067 : DirectRecord := (checkedDirect006.get ⟨400, by decide⟩).2
theorem direct04067_check : direct04067.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨400, by decide⟩

def direct04068 : DirectRecord := (checkedDirect006.get ⟨401, by decide⟩).2
theorem direct04068_check : direct04068.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨401, by decide⟩

def direct04072 : DirectRecord := (checkedDirect006.get ⟨402, by decide⟩).2
theorem direct04072_check : direct04072.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨402, by decide⟩

def direct04073 : DirectRecord := (checkedDirect006.get ⟨403, by decide⟩).2
theorem direct04073_check : direct04073.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨403, by decide⟩

def direct04075 : DirectRecord := (checkedDirect006.get ⟨404, by decide⟩).2
theorem direct04075_check : direct04075.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨404, by decide⟩

def direct04076 : DirectRecord := (checkedDirect006.get ⟨405, by decide⟩).2
theorem direct04076_check : direct04076.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨405, by decide⟩

def direct04077 : DirectRecord := (checkedDirect006.get ⟨406, by decide⟩).2
theorem direct04077_check : direct04077.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨406, by decide⟩

def direct04078 : DirectRecord := (checkedDirect006.get ⟨407, by decide⟩).2
theorem direct04078_check : direct04078.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨407, by decide⟩

def direct04079 : DirectRecord := (checkedDirect006.get ⟨408, by decide⟩).2
theorem direct04079_check : direct04079.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨408, by decide⟩

def direct04080 : DirectRecord := (checkedDirect006.get ⟨409, by decide⟩).2
theorem direct04080_check : direct04080.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨409, by decide⟩

def direct04082 : DirectRecord := (checkedDirect006.get ⟨410, by decide⟩).2
theorem direct04082_check : direct04082.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨410, by decide⟩

def direct04083 : DirectRecord := (checkedDirect006.get ⟨411, by decide⟩).2
theorem direct04083_check : direct04083.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨411, by decide⟩

def direct04084 : DirectRecord := (checkedDirect006.get ⟨412, by decide⟩).2
theorem direct04084_check : direct04084.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨412, by decide⟩

def direct04085 : DirectRecord := (checkedDirect006.get ⟨413, by decide⟩).2
theorem direct04085_check : direct04085.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨413, by decide⟩

def direct04086 : DirectRecord := (checkedDirect006.get ⟨414, by decide⟩).2
theorem direct04086_check : direct04086.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨414, by decide⟩

def direct04087 : DirectRecord := (checkedDirect006.get ⟨415, by decide⟩).2
theorem direct04087_check : direct04087.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨415, by decide⟩

def direct04088 : DirectRecord := (checkedDirect006.get ⟨416, by decide⟩).2
theorem direct04088_check : direct04088.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨416, by decide⟩

def direct04089 : DirectRecord := (checkedDirect006.get ⟨417, by decide⟩).2
theorem direct04089_check : direct04089.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨417, by decide⟩

def direct04090 : DirectRecord := (checkedDirect006.get ⟨418, by decide⟩).2
theorem direct04090_check : direct04090.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨418, by decide⟩

def direct04091 : DirectRecord := (checkedDirect006.get ⟨419, by decide⟩).2
theorem direct04091_check : direct04091.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨419, by decide⟩

def direct04092 : DirectRecord := (checkedDirect006.get ⟨420, by decide⟩).2
theorem direct04092_check : direct04092.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨420, by decide⟩

def direct04093 : DirectRecord := (checkedDirect006.get ⟨421, by decide⟩).2
theorem direct04093_check : direct04093.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨421, by decide⟩

def direct04094 : DirectRecord := (checkedDirect006.get ⟨422, by decide⟩).2
theorem direct04094_check : direct04094.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨422, by decide⟩

def direct04095 : DirectRecord := (checkedDirect006.get ⟨423, by decide⟩).2
theorem direct04095_check : direct04095.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨423, by decide⟩

def direct04096 : DirectRecord := (checkedDirect006.get ⟨424, by decide⟩).2
theorem direct04096_check : direct04096.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨424, by decide⟩

def direct04097 : DirectRecord := (checkedDirect006.get ⟨425, by decide⟩).2
theorem direct04097_check : direct04097.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨425, by decide⟩

def direct04098 : DirectRecord := (checkedDirect006.get ⟨426, by decide⟩).2
theorem direct04098_check : direct04098.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨426, by decide⟩

def direct04099 : DirectRecord := (checkedDirect006.get ⟨427, by decide⟩).2
theorem direct04099_check : direct04099.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨427, by decide⟩

def direct04100 : DirectRecord := (checkedDirect006.get ⟨428, by decide⟩).2
theorem direct04100_check : direct04100.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨428, by decide⟩

def direct04101 : DirectRecord := (checkedDirect006.get ⟨429, by decide⟩).2
theorem direct04101_check : direct04101.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨429, by decide⟩

def direct04102 : DirectRecord := (checkedDirect006.get ⟨430, by decide⟩).2
theorem direct04102_check : direct04102.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨430, by decide⟩

def direct04103 : DirectRecord := (checkedDirect006.get ⟨431, by decide⟩).2
theorem direct04103_check : direct04103.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨431, by decide⟩

def direct04104 : DirectRecord := (checkedDirect006.get ⟨432, by decide⟩).2
theorem direct04104_check : direct04104.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨432, by decide⟩

def direct04105 : DirectRecord := (checkedDirect006.get ⟨433, by decide⟩).2
theorem direct04105_check : direct04105.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨433, by decide⟩

def direct04106 : DirectRecord := (checkedDirect006.get ⟨434, by decide⟩).2
theorem direct04106_check : direct04106.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨434, by decide⟩

def direct04107 : DirectRecord := (checkedDirect006.get ⟨435, by decide⟩).2
theorem direct04107_check : direct04107.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨435, by decide⟩

def direct04108 : DirectRecord := (checkedDirect006.get ⟨436, by decide⟩).2
theorem direct04108_check : direct04108.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨436, by decide⟩

def direct04109 : DirectRecord := (checkedDirect006.get ⟨437, by decide⟩).2
theorem direct04109_check : direct04109.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨437, by decide⟩

def direct04111 : DirectRecord := (checkedDirect006.get ⟨438, by decide⟩).2
theorem direct04111_check : direct04111.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨438, by decide⟩

def direct04112 : DirectRecord := (checkedDirect006.get ⟨439, by decide⟩).2
theorem direct04112_check : direct04112.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨439, by decide⟩

def direct04113 : DirectRecord := (checkedDirect006.get ⟨440, by decide⟩).2
theorem direct04113_check : direct04113.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨440, by decide⟩

def direct04114 : DirectRecord := (checkedDirect006.get ⟨441, by decide⟩).2
theorem direct04114_check : direct04114.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨441, by decide⟩

def direct04115 : DirectRecord := (checkedDirect006.get ⟨442, by decide⟩).2
theorem direct04115_check : direct04115.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨442, by decide⟩

def direct04116 : DirectRecord := (checkedDirect006.get ⟨443, by decide⟩).2
theorem direct04116_check : direct04116.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨443, by decide⟩

def direct04117 : DirectRecord := (checkedDirect006.get ⟨444, by decide⟩).2
theorem direct04117_check : direct04117.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨444, by decide⟩

def direct04118 : DirectRecord := (checkedDirect006.get ⟨445, by decide⟩).2
theorem direct04118_check : direct04118.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨445, by decide⟩

def direct04119 : DirectRecord := (checkedDirect006.get ⟨446, by decide⟩).2
theorem direct04119_check : direct04119.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨446, by decide⟩

def direct04120 : DirectRecord := (checkedDirect006.get ⟨447, by decide⟩).2
theorem direct04120_check : direct04120.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨447, by decide⟩

def direct04121 : DirectRecord := (checkedDirect006.get ⟨448, by decide⟩).2
theorem direct04121_check : direct04121.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨448, by decide⟩

def direct04122 : DirectRecord := (checkedDirect006.get ⟨449, by decide⟩).2
theorem direct04122_check : direct04122.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨449, by decide⟩

def direct04123 : DirectRecord := (checkedDirect006.get ⟨450, by decide⟩).2
theorem direct04123_check : direct04123.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨450, by decide⟩

def direct04124 : DirectRecord := (checkedDirect006.get ⟨451, by decide⟩).2
theorem direct04124_check : direct04124.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨451, by decide⟩

def direct04125 : DirectRecord := (checkedDirect006.get ⟨452, by decide⟩).2
theorem direct04125_check : direct04125.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨452, by decide⟩

def direct04127 : DirectRecord := (checkedDirect006.get ⟨453, by decide⟩).2
theorem direct04127_check : direct04127.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨453, by decide⟩

def direct04128 : DirectRecord := (checkedDirect006.get ⟨454, by decide⟩).2
theorem direct04128_check : direct04128.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨454, by decide⟩

def direct04129 : DirectRecord := (checkedDirect006.get ⟨455, by decide⟩).2
theorem direct04129_check : direct04129.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨455, by decide⟩

def direct04130 : DirectRecord := (checkedDirect006.get ⟨456, by decide⟩).2
theorem direct04130_check : direct04130.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨456, by decide⟩

def direct04131 : DirectRecord := (checkedDirect006.get ⟨457, by decide⟩).2
theorem direct04131_check : direct04131.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨457, by decide⟩

def direct04132 : DirectRecord := (checkedDirect006.get ⟨458, by decide⟩).2
theorem direct04132_check : direct04132.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨458, by decide⟩

def direct04133 : DirectRecord := (checkedDirect006.get ⟨459, by decide⟩).2
theorem direct04133_check : direct04133.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨459, by decide⟩

def direct04134 : DirectRecord := (checkedDirect006.get ⟨460, by decide⟩).2
theorem direct04134_check : direct04134.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨460, by decide⟩

def direct04135 : DirectRecord := (checkedDirect006.get ⟨461, by decide⟩).2
theorem direct04135_check : direct04135.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨461, by decide⟩

def direct04136 : DirectRecord := (checkedDirect006.get ⟨462, by decide⟩).2
theorem direct04136_check : direct04136.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨462, by decide⟩

def direct04137 : DirectRecord := (checkedDirect006.get ⟨463, by decide⟩).2
theorem direct04137_check : direct04137.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨463, by decide⟩

def direct04138 : DirectRecord := (checkedDirect006.get ⟨464, by decide⟩).2
theorem direct04138_check : direct04138.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨464, by decide⟩

def direct04139 : DirectRecord := (checkedDirect006.get ⟨465, by decide⟩).2
theorem direct04139_check : direct04139.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨465, by decide⟩

def direct04140 : DirectRecord := (checkedDirect006.get ⟨466, by decide⟩).2
theorem direct04140_check : direct04140.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨466, by decide⟩

def direct04141 : DirectRecord := (checkedDirect006.get ⟨467, by decide⟩).2
theorem direct04141_check : direct04141.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨467, by decide⟩

def direct04142 : DirectRecord := (checkedDirect006.get ⟨468, by decide⟩).2
theorem direct04142_check : direct04142.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨468, by decide⟩

def direct04143 : DirectRecord := (checkedDirect006.get ⟨469, by decide⟩).2
theorem direct04143_check : direct04143.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨469, by decide⟩

def direct04144 : DirectRecord := (checkedDirect006.get ⟨470, by decide⟩).2
theorem direct04144_check : direct04144.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨470, by decide⟩

def direct04145 : DirectRecord := (checkedDirect006.get ⟨471, by decide⟩).2
theorem direct04145_check : direct04145.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨471, by decide⟩

def direct04146 : DirectRecord := (checkedDirect006.get ⟨472, by decide⟩).2
theorem direct04146_check : direct04146.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨472, by decide⟩

def direct04147 : DirectRecord := (checkedDirect006.get ⟨473, by decide⟩).2
theorem direct04147_check : direct04147.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨473, by decide⟩

def direct04148 : DirectRecord := (checkedDirect006.get ⟨474, by decide⟩).2
theorem direct04148_check : direct04148.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨474, by decide⟩

def direct04149 : DirectRecord := (checkedDirect006.get ⟨475, by decide⟩).2
theorem direct04149_check : direct04149.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨475, by decide⟩

def direct04150 : DirectRecord := (checkedDirect006.get ⟨476, by decide⟩).2
theorem direct04150_check : direct04150.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨476, by decide⟩

def direct04151 : DirectRecord := (checkedDirect006.get ⟨477, by decide⟩).2
theorem direct04151_check : direct04151.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨477, by decide⟩

def direct04152 : DirectRecord := (checkedDirect006.get ⟨478, by decide⟩).2
theorem direct04152_check : direct04152.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨478, by decide⟩

def direct04153 : DirectRecord := (checkedDirect006.get ⟨479, by decide⟩).2
theorem direct04153_check : direct04153.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect006 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
