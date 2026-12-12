module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block028
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6381, r"4FOX@2k0?F)~J9Blz.1hfCJp;0q(WRzTSv]*TR4Sn&p5muY[bi&9cB:?Q@Q2lIVaA/GmYo2Lk]dARQVBL@.U.2XjYt9.:5O$PEAk7mGju20+jNg0@;ZOrxe-6@PlIfofE$eqa-Sl@1-cP9Q$^N2EX@MCygja!$l=fL-#NLKP#Bj^~U31sDLP4P)s+yOdUdqW_)WTyS6:+#/8b8j!8Mb9/ZUW33#8LPhMnPo;]eIKTq*7a~eKBn6lNL;i$#)/&BB=sg$7CXoOqQa1%s/CVJJ[EpV&uN,0m3QAgio_:U=N$(,57!K(w2:pPwMre/#L.(^%3o.06rsea%qg0EzDG&nLAOP%X.Nz0q%ohKMS?yCb)T%,NxvZbVpT;z21?c.I)/a77Kmi%tte;lSjY?ZbN@)s?hzQ^Hd&p]sFn~YuAQy_XsqiEIBm+8ln=k&!U^L!t)HyorUvBLUUu@!HZ4$;T74&_4MZxYJEy*Sb!%s0EFp&V5QaT6,e)^lSVZ?PF^1db&!rXnJ0HFtQj!V0iT0k8P+Aabt+dw*VeEo4]a4!4T*Fq0pu(dgfOsWFtUv&XgLH=pDR24APYz^P=iI4$Ehl~Y-p5Qpx3K9!IFs^JS0fzbvCZS[5g7!qGIFf$biiL.;4qa!57LOsz$#DQ!Cfgklckag~/jG;fsr=N/64=Cpsk[-aAR^TSa,HMrDfd,p1ENqW@N5Ea0R?*G8[~BIj2/2b@vT99J;axsV3n,XD1Zzj9B#ZIVPY$4vd2MB6$8.Nt&j$jG[]t/Tp$NV8h[)fORyxA+ATyn*&U*t1I6Veyc3P#Mh2Za[1o5O&TlCNC;QNbjB;*:Dwe[&2=e+6R5zfDV!A%IwcMlV2v6K@eI/[RVz[qNEXcIY&_qRMx:0BFWTny]]r(fLE:1$f;Axl/td;.a+t^kL?ph@$+u*S:x&QyWk@8=cCRWkYI17xqJZKHEm91m&5R#OI,,D8v?j2K*X^&J)%*,uC(k3=JU^u2mc7:sYg:$0KOmGr0N&s?a@omJkv-ZO]q4ORW@@s4h%&RU^!r0g9qg?/k+qGe*ToX,!!sjK-*X]DcoIl%8*A-~qg[/Y6yV6dMir?3ir,j6@;YSqxv5m^].piA_4Q!LN@0_qqj7Wd~/!Sqw-l,cypgkCpTCrdnbL_.)$(M_C*Xam%)C^/P5A[TN5j;x[Dm^wW3d&Lhjji;,AD(~Z#88K687(Ifri#~chxno^OtWsKb?F#6-%]/IqoM]jELX9CT#?zh+Ybs]r3j2X3;Kc0FpC6J29NxGcosO@&/nSzmx]mqJc]Zur*uSvMe,VkLSb#F7_HGSw@qu=r[L~,6=auD]q,sE(a:HLji2xQg-g&Aeg@6nKmP6ELHsF:x*QT~EFdTA*%5N1NgFBwuD~LqeDx^!810.)k$NBFAr$[-l*K*byde;:-tFVk9eI^S/YZCb!bcgw4.2bc7/l^_/j0z=1!_Ak04N].ja]#XbH;;,GGO52fBH5G0R5X~O*]hK9^vghrXN.J!U02q8m%!=O)bspX8Q*Y9bR1wu;r9XqVBTkrO%DuoHPLtH^@_:rUT674]Nb-NMdN2sPEG!R0q?AxO[VRg@=qrF*6A2j~WA9T368VGodP8=2r@loqo4W[xHkfr62qIF5n*tFC~x/OYG.lbbH]3uHIzY3(ifgLde,?Tf(FL*#-*=7xuZ69j+.!dk9?D28jlz)64(IoH59z^G&)hEfhs49BWBL9i2Ys5l+e28QiX,mCi!WhbWL*9DM%OB47GjoSsSnYy~XjvZSq7s2xKf8qBj=S.+eQ=,1&8q@Dz#BqahV(==k:$euhd)2SIw;^-@$enzQllacWZ]qG~j6BhG-/fJqpav=]rgLwc(j5EY:50UQ!lD-I_n;3V!Pn,JKZNh!toLVAfvCL]H-1wkqr_/^4cq5T6(qeTPLv3ggy0C4l!0*Z-2Ph[d]Ovu+M_kgg1^xGO2c&=ZG6k;,*77&NT/G$tQ*vB7XrKZF+=e:t=nB#vwg2BMv~]wax+8PVqYE8UySS*zr96+c.mW1KM[w5Av&VUgMm(J&o^1L)n#kr4[d@1~$8+[.Ud!eH6rnt)td6N5R^@,MxP3iI]a$r)gPc.U5%@P5jXkdC+?[]z@g!rc6]UnuZS@SSQq3I,*t5Sm=8$V.;Msb=&t8#=7ylG^[AmJGfRc~.K#PE@Ab)B@FC^?pnh/*TuK)Nf3^m(&JM!Hm8(Mb4):j.N,46/z:S&FwAXr,bai_23AKwhXq?PAa)gryDF@lHiu4T4t#=-JjeE=a&zG;&zWjGS7i5Nhfuu;+^6_Sagu1$c4D_NPeDz.XxBY*%v9FR!CRDj1Hl(r7~qq)Wk&dJD%00xFY4UISeBN79K)V[#B7vPN*LFM.r@kBMZtds$@%Ya6*&)8xJ0.KD!@poi0ZdP7Y]Eh1K^3!Yh.9*::c7b.qWKQmVM~0q@s9X#$@wAiBvi:I#XOKe?)5g6_0XhjW2e.$PPe6zyaAPahINQK^f5Je4bZf,ziXmg^f%K!oUUbA59i:fN2oa)tXvc?eT/Vcgzv-#yCRA.$C1hYSqLF#5V4u@zS^=_fx;ppF6itGyIl/Cmblj]8cQ!KcNkOk=kn;F#Xs8V8JUTx[N-,ue:9IUtS63+P.?*469oN+$d*9pd6uLRzZ?xH!U7P@myj08g,~nR6855xC[vq*Va,n[!Qt1.Z,ys2g?(M29422y1#4YmV%9pttGZ~G?UgMIk)8;EPZyD._WmMtS6zgl~+*Bp!,mYY/gSwfpH0HKt3(&&Ei*$ggYQgsRL^f*E2):4xPzK;hk8YC[FrDxHiE3MqR19jdufVf:e=%tiOaL[ChH)9WB%nS/KW[(=FPl=qTi?5EJ7+(x3KxX,a)@g1#]f8Gb;QU~E#nrVlL@T8S&oHk8.AlN1:g8K!t!cFlO?-i;)q.Qt[M?r3N9=YQ7xUr0k@266x/PKXaRS=D^%X@y#eolLK]XP0n?-?9em5(.dyhp0Nl@*jo*Mma1A_13.3xsIJG!a1R#RIk8iP.1OO5Mrv=Dh(+*~m*7zj]HWYX)gV%_J0+bk!VKs2DlEW*1E~gP!/4JxOGh3994oGX*Ljnr[us2MrWYun/pad+?y_MmQsK5z$l2EZh4!u[vTyUa*odV3D.[QRy.-N2ao*33RoGsAJ!/@LI0p0.rfmmwru8TfOhNBqG$v)8te4kwaCN3#*!xD],-cXBOsV2f(LP1m!HE0aBNY))Vqz.%/c)$U1NSPPpk$qx~bXqwHh0~QrGEspT(SQ(S/Z00Rlm;*uz#5S@s%aJJA&)1300(3Xh$SMi#(rQU)V5CoxvZblI!FRDN.;B(dp$?~NRzJo:&+xR7fDE[B@dHN#0WS/f%Xs=Fainqe$P@59nR*m5P^j_JwsA8f5&_zWTyJ;B!C06d-?2/n4h0xNJ?OYlfbiOi6SFLbME.eW&k#a=wUb+k.r^,Agm)$f#W2YJ^0r#NQ=cB*wh3VVD[w(#&HlJ8z:Eofk6/nfTHH8#GD[!qdt-t3rGW;&KpKWd8t-DkR]@j&f?ThlQkLX.pdQadImi-4%Y$Dn%x7W*~cy@G9cx1Z,79N2IFsRf.h^Fui]uh6($m&5G,(rVsuTMPdo*)5V7cImT-]Q.#dp)E+7i3x[P53$bq,d0E;&tcYG$~[0!t:lvxHUh!kMSW#3blwTDd@U@]U&zS~f;%D+-?2TLLl*_B05,lwRkN$,bew7IWB8!HexWPvo$G0QZx3#Zc0(qe![m4[DR0a)?)4NKPeqyta:)LcU81wn?Bi,gAIC.t[C;1)m[e=SRst&t]_vqj0%mW$&I2lA(K(-?cRYE@U;-N(kg&/LE:-/qLju@zWBX7P5.Faj1B4LB;4%zW!L!A~3#&Pq*K$-em#+H7eB-_3TUnUW7*K0G2UDco;gKhMj9CNcpSuPhhbb~54,GFZ,_mdu&4DlPl?l2ZawNS4-&NTwOE/NfGRlC/-UG9@YD$EQvV%w]kF%sFq&1c!tx1@/p3+oVA)Az5CnZ(F&0g2D6/oFZx^gkdFUuV*@3vkz6,.cWc%so)4-$eO^ZtY~~=K0Y%vq@x)Q0BJ5Vfnk6H3x!=Q;3F*^wFA8C@M+=Ks!9VwmQi9wR3WIqjDzxZa64:YvHg8OUQ#q([+5$0NP[FeMF2GAi=$$fel]&fr@pIN,MllgVn^Ja&Y%WVG%d_UP6d7Rsn~i7j=K.;F^+sL$udzMm4swQGl-(~2E:ufP&A1wV4^:T%&xA,b-N_5]]++?!2d8%U!OGgD6~asR5&B,J@g(:9RDn2oe.UHtF]1*GjSp?Kr~WzEEP=[ap3,w]RRcte~XaioD:c/jUMM8fSe$yi5wTnW~/vu&H*S]B-JcU0vi(w/_ZMO)r92])6eDo]3ws-a-kwj*j6GRJ0br+/9ND[:Tb,h#b2#db$Z^aXJ_$@i:~!YPfOzJW^b@wV2O7sO&*n8-tX$Z?]_KR(eid)8IZ-06apc;06./2vrgFj2P^S:E[r;/,U274On:Ek/I]S:lSFVUITpuDA$?y^:Otb/8i@r+L*^hmDpki22qRrAMTWe1m/K)I=O~l^s,cufq%TwQEk?T5;b.Xx5*d*/]uxk~w7I,NUi0=1oh@Yi-t._P63rJ=&]V^fK#ts?U?$sDo)c*1G?77twRe,z(24;%k,v];Bo:[;w,Vp8TR[k5NO$Xot9if8pOR8?*x45k/_6kuLczISd.#D;uYl=ij^AZ4r62I]2&.w9BvTc61OoB+qw5JN[Dqe8;ng6CFrBq7at9YyINwC3SaprE-A_AFIlnbenV*Ccl1ACL[5uG7oAwiY4~^E[%!nzRZFp=62z(=1E;[N0G/9VRL#EsC)&sP^KLb-Kk1P2,nsfNWN?mvztf[ZowP$+4d?8Get93#??jDkD@ppO5i-RU,OjJY=0O?T~mm8O8$(/LlUYWh/RkBV]2bi:9m3eHkfrSss!Fx]U/H!qXMYz2zrYEh%!SkUMhmSF5-$#]upmT+2o:2gRPPke~+i8ys*cozlR~L$nlzFq];]l8B/Bq!*m(i9K7~RTCi,7$Z5W&CVOl?~H8o-HHFj@*7ihIfyUSuFPgjH3gvE!kXi6]DfEgzPm1bVsfR5R3S6$LyrfVH)#GOH78)EdouG@F3/.2Wo_n4E)9%d?$OVb$LdBGXuD=:QTdp~Cizgy=_-5,TsGOo6X!(aOo;LI7/2t-V5%B!l[t4~iBDU:D=eFyglW9Kqm#&Da!f4QQT_86j]04#lPe7K*bRvWK9A4DT*V5D=F3003Z9ak19[YQYqQdni730:b;OfLQnS0i&$+kKx$B8E?^rBZde,!!YfgW(w12)y!2p!NipXzncJ0K3QGoLO9dHPc=gF+6SO]T1rcXt_P)Sz;oBPmaVb;w%Hd+0N@2+lyN5jC]s;55:%;,gl!@3H3wK~L&Y!e7M-[iM?+-3&)&5Qn%w5AL5=tP)36$vdPZ:/#&Jv@.jG+0XRXIdCTKe66gLIa4sZZPvyKH!qc^L)Cug73ha,:&MBmX#Gpp&!c9fR*G]uPk!y;UD9$r-?Mp_M?=,VsdZwN?_)0/.1nudlZgV5S,o:Wp9dh/fZO!LiFOf=(FYKpF6h7*r_cHNT$dWof58_SX53O^??DYoB:R_ybZrufWm@5sC9uqI[EbYE5U;iZDC]oBft,9u4X5dgM-w6ywho8!^.:Y_D=HQ+T7r@V;foQ[MXyS*$;3spR.:pBk]=@3h~YEO4uoY3-JZ)@JdDNv0&,eRa*tMRYfP8!B2):?e[+2NOZimd+Z2r[;YAGrQ:Amn2vvfvI&OlR.b8;K~xfqD%7S2s^pnH8M8hsJA/c*OE6dzQ?.(BK)^4EgwgWJnewZSBN)BM?kZXYg,5d6F!s01LnXPzoz$630YxL?2/bN6Ar$$0S!N+pE4jGeyD^oN1ITbw&UqszjRaa8$3Y2iri/cBv8SMaJ+?,U/,PjItuYbJV^N21vjJ%;lo,]CbkgMt3!n$?LnO2sS&K01L:G/CW]4BFz3SqyRf.r^^)OkOy#pG]is!7s?,y=PO@RMkIt=]F)d5XQ:z:617bT0PLwL%Lu1qNB~-?oWH,Q7yw2b/Ct_LZIOYB8CIR^!ee@#nBFiEwePcR!g!dLguu2!7_$/dvNmfI=Cf=sYQSw5d:szSB;v/iVvjA!q)PA][]QCy-0Mw,R:@ceiW(3$LY.S8ph1n5PfX(YkOo1oA;su5frFvg9XsMcBygYyBL1idhHLBU(EyXzGCRK:AP:PDyao*&E)lLZgSI=EG%oL+YL4(MlEWvXEV%dyLWzii&707G]zZ3s1[0p#)Rh[di)FEo5Tk.1KgF1k@_G@mVsan(ukR3X8ve&n(of4p6nJ+TIqm/11&]yo(c*~XsEWkL1QfHiI[0#lUSql_SmcbI+~~N30pjv~oVQkTXe(a-s[ry9SwsK:W9Gub1+[QrY~7eJ-RwjdEv9&-KmY6GuY)EeF6oZVO#Qxec0+@H(,6.%h!kG54l$5&KNA5BsA5/?nVgA-WY8Ar7[%e1;I2Dz(E=r5D-VI(rI%D8(uDRy-RrnlK):o$FFd2IBS,uD0-l3&Aq5-u,7@.hRV.nk*3%b&L5,vdkuacNXYc=#+;K/p5qlF[*-k^*3]ztp[H=dB!;GX$%]GG_P(=oord&y6*]lLSNYg[(3e05E^N5mHD8YwMhoxKAiw.i//heBf[(xL^gvz.Iom,34A$G3A(m+F?)rkKxcv:hdthvvepR+K##^h=Di^-*PN-7BRrUD%k;^+PNof+[a+81cgk]D#91AU[D]DejaQQNQ1n!y,~^9&^xuj&()=6EN7;HKy!fRhEwjl/[#P%E(67NgJkYeZvDZf2E[m9,YPIkRP]e$D-eMr_9fEqGJa5.6t.&hBWcF*v,!Ky-P=m!X+k!eZS/TK)BEP~9Fql@:,/v4rN[3&T8E5C8x(h7.^q#@DYkC#w16etlxEbeHCoB79MVBAIHyn;5HNd$Dz*3#VgZPy@HT+wQz5gU#*?%v8iVnni=a1(zF[/wjF#f]$:Lp^h_bBPaR)1;)[y=El?E6CVP~BwG?:bAC@^AlId)p+#-1?*LIE2pi%GE:7S8S3w:MGHGL8$Z+6ma#,:!fuu@nt?fc5$?rvJp!w_CK3-L7$bU#w:EW1a*YhPm-1=]ER]%OPyl6Sxal!$kM&.Vk-@1RZNU+H_VdS+XP5=EnVdcbv=Cdy!,48HB$1yy)&DA[&$qFd6=el.Cwu,wahOLV0Rvh3T97oUyA2OPscOM]c@LtQ+?Qg:DGhhX66?tp:sdJ!5yPPpW?mEUZU-q*NZ301/]d79tk4;)fD*gWP9$p.$qA,sqgferzAB9jf+l1MQb%V)$wbummSm9-llJVoPPha9CzWjJZfB^cN,7FV~V.EO#?~UO2,3e&@kWWdX(f7^i0zw-&PeEhABql];fNiEa$A+VCZ3&TCj_eF9!g,7ZEumWEI[_VZFL;fdMUOpqWxxP/ggv7H5qNfA^2#$5-NXC-1JVb:1BN$,#/&Bt4jEo_FHi(@f&gtkDjS0Za[[YaR_L12.%$j#%N,b(0d$jl;I=5~e!&rMQnWcGd!)f&nODy=6iyaTs0jrCSWZ18Nm/eY)ZQ2rc:MGwSs)(7=+5Ew4JsIXVq]Fb&LTiT)IWJn/T;@B%W*785UlIo0XYm0#K]~)EG0fo#gAG,Ja5CaMaL$$DcVm^EkR;z9:bucBSAK)cQuuufIhWIXaFt/ngd/r)Q-w^8OzGJN]j$?ISHJ,p0g508lw.^Fbt4C4fl31VzU6!/?[Sy7iWNt0@SsC0@mcFRQ=Rd5&+gwMiQOVz=@m3xRgTpoX!nM9F&S^QZN8?M4$zT9fS$Ay].+e-05@XjArBcW559!djZA~Zi9*z5sY*jb6HIS9RJA2VcH#:+7-[0JN7^?ijb089#_d(lLQ,ykpAi9,T,[zL.77#5rF]09-F3Boz;^^*#KY)TF?j1:%cvDgJA=AvntQ_T0js4O?Wy[0NMqvUHAJTO27wh:)Er/AhE3]MyylWce+W^/@~C+lSB&*2Jm1Dgo%&[p-lX#P]7hQq9zg_5OQ+4g#i.hi,19cy%)+@W:~vy@63bqa$/Pq*i&PN$#DQ#1IFk$9eli-L%lKUOgs07q=xk&-Wv75qJtv^l.u$e(C1:q?iJKgtvgl~dgAtYNDzzb/JFmoIE]8--TG5Tsxg50Fd%[1q-kM=xOyM=,gx=O6B9/=()a[i)HbF[9Z%HK9Dkq8hd7EjI*3p2se8?N#pLxT,^;VBUDz/A+P4ObhznQ.58bH*!P(%I4rLQl4+nspgoca*6?Si^G-*~jpo?bKX[C9i*P4vK@Fl5jalrvV(QQajeKz^x])(U-Lcjm]8U!#,KG_!^Dtp+9osC[o/a%_#ZM9B@Ai=9sCp!.YFsj$f;:0KWpuFxl%0aWq7WJuVU4fGr:[bqGz,%P=mi*cNl=Z^4CI@0Sybi+-zwDsvb!~%$08^1Yj%W%=E.ZWk--Do#T3uYYW=zf]hl-#4nXyAtLspbQPt~hmCA.myJBH%t!~fRA*Az1Hcv8HjrH3SO000m=kO2$-S@2I?+pz;J7.77b8NwHRiJsW[1hR[uvUh?UCG1:uK,VtLdQ$W!Me)fF^IbVP-^:=.:=Kz;2eUyAR#~!FYn;?ciL2P6vl5yi$gwd_[/]WLE=.DAbz$O]1Bzd;r_3/eNuc2Rx+):rU_;-0FBFKO#:2XPHxJf^am[o;O_Oy@V!t*L=@R42G)16pimoH0,XOn]J^Skr162n*o0m]sMNDkyR?$N&(W;m%5!#rel1=Xo;J+Qt^NgZ(AQ8j/(u;~l)6W]201sP+X=k~R9Kn0]FUwwzm]ViYCUgkc&4Qjvc(GdqZ%sLk=cT/QsoOdF[_]KM5)s)C#coz$pk4o]@eiFP8(nnoU9!,R0g^&w.?4#bIJwF7w[DNlptB.$FUvb(fe9a5*eB$?cZWSre_NFg00VR~0O&vfANjkUaa2f62d:9uA5klY2prx!q,7Lj7Iy$CRGwXw+PH4Noze~xQS1!w%NXvzwN@?=82CPApno?0(,?]MR3Q+y#?eMLWlb-(^CJP%%/(&tu/eRnoB_@/C?Z5X[-%(SepK]vJ+)6B:FVy6XP0Q:RG37_3sx7b4KI3-@xM,z38f$ZwA%up3X5#NEH]r*mJ9k[3vGG.!g%*gXXNDF,???a3Y;BgbE9zr@3ps%Y#7gN/]?btM3G%PayB~bzo);N97QPqQ(n^DNo)0vo,M-k2usJ-NT7cCNCyGwhte0BzQGg/7;c[%!m1AnX0745afOGPNB?[*b6O/V#g=9BX2069ESjy.a]sV^&oBV/kp.XSSYZ)%F0SNdY/oDEq9zN;6Cn:6V#E;0h4ztu4iU^7ZCwW~+$jvRn1Y!kyMiQiFt8IRU/j34r;/8mSz%7@!s0NT+cy*fx#8p2VZxz.@PfBPWrhbTJB!)H#UX;&D,l$:m=5-]Ks1VX99L/_-Qv@+QyIIMTF^~rnT:NDX_$?R000Lv7p.tk]xXYt=!dnZFL6hifV5[UOaedG3nh~xbvf4O1/uU@fweZYGw~!CDcD1HeybQ(ed67S2@wHsQ!Uu.kmD_Yu2$wn-N,D9VHk@6tO9==jbY4;K_wXMU&rL/1FfF?lt]rQV__Tf)9;kT3kiy:XN~732c,:a:.0(vH,W;bcwhO4Zh,94wCA-E[_Ku=MpDoJebUG)/;q^-QVwLT+U6a~hNHd#u]-:tj!t,B37qnGw%&TW9Anw(CAKsTyR#vN^Nd6Zd&DPk0ukoo.ZSC.CwR/Bc)l:N;^XEd2nfFLEwI[TZlIvY:W@FJ0JA331B%/LHsefWR:547Fc21BV1:W]mC^b=hFjOf[jFUCzFLxj62*v@000Bf1P2FP;Zfx5dG+C4pDBkwiPlTE:toSouM3sOWxzj//lO969Ne6*uD#IblM7]&)R2X5!pyTDZYZ?C%]dz2ldO^XMsBA,ynu!cDyvUd9yhoiZbT^v1,]E*JjD^XZ~y/RBLDz28NnzUu6CUs1_vI,qK8,EDhHn-*8?h+dMaROL_ZES#tHv+b/*ER!etCCyGG:/xVi?T&=A0#6EJ5)TPq[]LEuI+]:PA#.GZRvfxSEisNUqoo$v=ReIjss9?oK!sa80ByCljstOAuZ-+J)rG%-Z*6L~2%TJoZ5$J0L0trE[yPYa%II41n]O,leC/Hp,o;v#d9*sHcCLCI!(Ppat[P0_k%t*fJmbXi/Sl5M_bQ;54i!ijR8%4U:F^Lqf@&NA0l8P(C8v:FMH*]Yavr^L*HQ8-#0=6C=$,H1!E+*73Ww?1z3Cq3Dd%zVDGb[ImhuyEXICI=K@13pk,nUbvt.&KlBl!EKrvnbO!Vg[[1QF9MGcn3Kk#+dbQN@!;rFckm-G^bZ8HN&?:)L*BSj%!lCzpxH8n%nt@@[Tl9%@7Q$n/.9#?Xr!V#&Wb+zTZdavB$yzvCAz@tE/@I0^sQp/&F2[%@Bna#SjfRl!j**1GI6S#T2S&SHWSOCJfm-(03FE29:ubtol^3vj0m]lh;iy)!!dRgCWFk82uct,BQ8KUAvy2o%n[RxZs6z1zl?6V2JA6M-ob-B_b;6MLU2ZPUI7vY$7p%0K(BBoZ)V@yb5.fo+9iBxIj(+k@C)Ya=Nnlt4$lV%6Ct01H:ixZ~=)[01t=^=/TG$yvVcUOip%]=F78K.l(4weS5OAbBF:mSsmI!v/Gw[KKnYWq;:37jY$:+alCiry=.dBjYyl.3B7ycp;+F97/%rR:1rgMXi.O#l;F:%QX-~Y$dD0?8Up^bRh*vkARU(/d&p]rJ-VXpgt]Wa&lDEUEV)09xpKo&Bx/JJ@%alx3~qG1JKxA?DP-8[0F3O601.:Bar[d42w~:[se@.cIpW$/+/f8WOzLLP$.ooS4lu3^ishxo-Gno_xg=~~B@#vp5+Ebu$s7U(7.J(.nyWMj2FL=G0*$~zyR5WM#sml!QouYeQqlnU;mCdMz*#[m;%C*#0(NIx$EITtK;Q/KOWN3g]&r^03/2TE1WP;-7#xH7)Fe!RG=^yj:M=M9Pl0fg;:G@B94HG/]SE?R(Q$sF8gOVwbObP,s@O:q3Haz?ONan1Ce+r(xZ-G6$AG3qNkXc?GC8~t6AtG*;,;:_wr6*@=c;FA5*IA%,I+ksbBz3006h83FmVCW]usDpeT3;MRTH.XgbAfc*l8UONlt&kvwSP^xE:Jrgith;(C:?wo@9#()BOIWQY7O*;ABG-[elhz9WNoIzId7QR+[D;iQjF5F~7X8nX@LWZ8]R$u~_N)EC@hk#OW,64s2F/xg6De;9qDEk3lyXsrZ&:K~O8/j)P7LojsH=!lzRkKga&NXX/~]XE7MS=(IAZf?tsnZAKDt%==iJ27~h;[aX#H/-T4d^NXK@u$2Z65k8,qg0843:eT.5Ju&di;fgdhn81]^JI(a-JH(b-d-:FrD?4^14KzgLE(EG&E5LT,&9N5NXFn/+f;=(WV:*sCYW_e;HLL5+rh4HSqI#Z0BuofbPMi6.LY3Yj4(kg$7&#:)jwU(;%duHHzB_U5N!T:7x)]n=005:DFeQ]%f2YKP2%6+!SrZ3f(t;^WrmH$n^NdUc0$5?0I[ST3ZFCxVI_*N4a@xjD?,D$SI#gl]*aH@Sf87p/CzJ06T(QfAVXVQsg_Lx4.PVQ1yG,6)wf[L=1.n&Fq.tHs;bG[ay/ga&D~EJK368MWBaU+&I1QZ@;Dhng*(hxfD?OnH0,*X%s%Gb,/9x0S1UP?H/@Uj+Qo(EY9Yj%sX0PURR.*@[&SLVe3,pAKgqRx:ce=NP]l^y+(TUYmXJbAM2S@cM^0~lIK^3M-KvBaai9qca[z,o%,clDWv-yvnnuz/K&ZI_Ua*fu#bl]H?cQzqj?+CYXej?YA0$gKvM@@vU&JgezAh?4Z;X;5^d^XIFsx%P%iDMr;1F3^j0E-AyBfL5BW8ION;bp2SP6=aFCY$G!@.mu[vAMXxn6[SaJoec*U)9ZF6:70%PL6?i/o,G3VOmTa(@(e.qk@]JUPS:Gl,vu:2W099QowxOOPrzB/sW7$*@e)Z;W0u6-3^IjGyy_,XcOIDqyGQo-gj(+O~PBdoco=;B1pmx1IC2V%0.hRpu2OwFU1eR#R0*-ci.j%C0o.IRGU)Qe~i&8$8kGKFHBB1@=S/QNf1x:msY[QHdUH_9FV*&z8!8j7$z-Mlh%rG6tgohUp^E5U.nm!V/5CYtxU9QGsy%B;oAG9#Uz]UY00u1N4W.@qG,Y;akqaB&H[SaZKn.YD3;#cVSblhSc#.taz5&Bp0Cp-LpAgEVRna121d7DGs.zpseBH:SdwBla4#-rt~&7l:aLXUUW+3i64g*xg,;NcU9gM3md$l/mUXk=/$vUzGu*Hx&jv/Dv$q,^JvlXiQT8sojP7!^K;T-kR(ZWf9A2p#6/.U,w[c*l08xbE1fqUY.@!w?:1U313fy)WY,!#aU^-gO8+O84qDxo^z;=4U4#P[?TFeTT9Yz=iI0MF8iEAEoS%DJkZxJ7&AQLY4gaJkX&w^$+M74,iP_4:Ci%z/AHkh%MW1Xig2DeH]wcdc;pi9s.OtO!6K8H$foBg:MfV=6T*r^Uj=;qmgSaiUzvf7y[f+dONRS_AXZ!Tkc62FrH13dVz-)up?A(y5=[GSW,pg:_/;&R9KJe=d.TZC*s[Bd75w:LXKe:l2&hGUcwYBHN7&2VFDq.shC43:Z2-1QG1S(dr(sxRkUm]ZvE5qyA1UcopHZ29xYFjB~AA72q:,;S&]9/&#ii3K*,9X&10DwsY:]Vje&[=qKH$9pv$kCpw(s7IXj0WHf-Hwy&9seM[b3jqli5/tFfw*WvUr=%1cv9?oeDD10fZ~z7d@5&FtFybf+xtH(2kJY&zD@lZzV6BSv*8l(j:%lR:0gJ[_H*;!*dowGNTScD,crIF@O[=93LK$!ia$Us)ngyo7pAE!X36T=m:?O7hNrf*du%liCHWOhhWf^c@UOeixKn:@U]W+qo,51]3-]5,)*-~YK01-f_fcF3Zjy^Fk%VO;l2+85/6~=8UQOy=vnDi94rbmRAI.jnl/&hx+x5+NV4LObf?HRisXozrBLwgC20I?$5(Iz0a]eF(~3kerF0ZtBZF+?n9$!MXT@?+m;eJu4k8D1BX55h7H7nRDfC$KGAVe.agS9V[$op8lr/62N3wkq(4AHtMp82Dm/ag);68qHTr/w0NAYM1F#*9^,Xi;FwuY:@.B3iT,JI[ef?nk0#YF#$+Sy#jGI)CYK(Oh@.IDX+SW%qZ%I2iNp&U6e,eEK9#,Zop=+)-R;~4+!xgIxxG;v5kM467;b^=a.NgYvL^-p9Mw~&:bhsdmmyM$NHD8v%wz(PX,j~53!Rey7$x]+Xp$+Q7~ba+R8;xyA(qmPN9mm;CrvSH2qCNl!&3:r9So$2S%2^$&jaDdpRL,BMOjoJT(X3WTQ-/5WX9MNAa,KMl=NBj4N7]00ZV((6a;/@FI/&p=f3mg2!iT@RU2eqaZcn=qi=-(iMz]ga8HN@%28Br.70I=.C#7uu7G/UBVX@Rwk@h#sx2zx&)2k&n2uYKvuDxa&8;v%5AD?Km)O/-#]libT)xhZBi#fA?H/f18^J8*wl-JCq0T9P%Btg8AHbu7VyR(@IRJhk#]wb5^OtmasUy.DaIr;vWUh^W[vvogaEP&77QY@^A=0-k&J~APW;R?hbO5N]_$.aUOy3Me#q!JMPffe-Q=]%jUfUIn#uqdcAfwc3!Tkm;+Ro9.Y0J!8D-?0x3p),WWchBn7eGh6:u7I#Zhi82B+-N&aE27ohrc.2Fc61%W@FVe)y1s0RssWk%5~Fb@5J)0mxuwARz,_Y6;OZ1QpKgGy%bb02DkDz,Ta-cIjB!C6Jo=aIYCuhXjluvMmFeFi;_V)P4TaAPYM8x/-,r(i-tGWeh?SG~Qg?E2?R:=8s[D4q~b!LdlANf[CgvjLV;j3qR,Ggbzgr#8khMf;^O^*HBQiz@7DI@wd~]v&BNsk8UGNp)nIboK&2NOB:O3l~reOQ6395A,+dP^NP]jkD%dW2iJ8XixPr3ie+Z7K;PK.E=N&0SOXS0E$xADI2X?p$FFosfT4!,004N[D6p1Melfl1g(#02Ob~cLxH,oS^9ee?$%zmD+hAxg2VOm*-N~&*%H5B;h#&%UVf7!?BLgI:Y6?fr]B)F*!Kk=sA2:b!!xWLDOpin~r~)!]m;@L&*293pdGG._+PYi)gJ3ZK$?ZX%R0sfImXe7.7cBdV1Hargk~C,M/z?GLU[#2MobRAe*oa8.xlNtL6j*PFuWlh:]r)FnumC_mw*b)M7@A2hdYyg:cuJpAR~4DDJ0=vBK:aowJ7x]w+sU9%VmF5D)FraIE*LX2^NqxHz@1)_8%mH^CwA#GGzf6oHL%sYCw#?,+&x8xI3g9Q@dZx0Y%f;dli$E6BElrXtBuFYB$JQ:PuqjmhT$0D[02y9a,B2&7.6ED81Pv*a@[ONs&ub4a7[$b2(z:Z3JPpxEN%Y_g333Qu1W.Oy,XnEPkd0^7:ZF_A6gg=h(n][N(ABG[BCucIoM?=8It8N3;&44JHgz&XIkTf8p@~AI$Y5=n;84C]AlRQJF,Vf=x/vuTmcjIvNLEvyji$&=FFodjTS;f8z[%^664#tzPiZNJ!-*#Q#yOG*KY]S0^4_oiRBOgTEv+X9se5Q[?!g:&F03)x^F#nz_LyV4#/&@Z.#3XtM1h&9OiW,,Ug~p@Re;:y5j4kP$b#k(e#=rbl=7LWKhM7;+5_w#51.wDE-?czkEnXaIx?M0F6uh#^:dY2pAL-3Kme]c7yx5K::ay#O;q94*n5:5Wsg5BHh[23$%DX914UbI?X~R%v,)PDRFvI#e+~9DWw-@=IcN.)@Jg:f?Go6V[6dRwr;sJm/xYq/?P+@/1XTtDdFIX9Eh+?0!Sp@O.O!vQzxwWZ)k9jAOT1.l26hV!PI+K!aef%$1Mu0H~:(LAG[=sP3f5QzjeXaP=qk:OQ,2F8129=fXJbX!QK!64~%1NLQ((lY,J%u:vY2gZ/:^~y9ik5Ei-M,oU$w-dlr66c+n]?[SD~ujYf6!m53HPvT*c^QVh%pk@.4_DPoNlh&1(:+jv.SQ*?]6]-wcC3g7p2[Yr5NTv1zx&v3pDOA4t#Q#?%_WiQ,=H_)@).iCQz(g;d&dQkF=a=iXN7Xf]4KSBp-F1,Q!(SXQe8+^vmS+#z&c~LwIO4krNS^cHZ;~#Q@eQp^qX%,-0R~OYI1-AsmyjZ3&20JF]MguYYT]t,97#3pm!FcZEE=Cot!r?0~wNnG^T5hv!hlP?BjLY&xNxfx[5SIWtz39(87-GJqmk[Kel-B*D&y(Q[#T5OOv@d2tTM-Ex.~yGx!yA@;8L=cUOSAw,hhGC;&b3Y&42BYVD9)p36SYW^EPhn4saz])*?!PyApRo=?Kxw%R[IDA:pw;znv,M#kCPnHQg^sI^1WF:ON$5vj4,eK2mxy=CV5M*ZV[CGlQ;*Zl96]c?/&LS!bldwEXW7hL,3-z=C4kzj!7:()9;ViYokb4nAcgGv+P9@#GKQ:,nNNBaffv8S1hrQam4bpHrjL:CI~k/9v:~q0O]xmU.fdgj*D(zyFfs^SPP:*$Py4Xoa0pg*g+k(h!:&IkOr~K3j:Q5ze=w%/*r)XVh]%?[Av.]Wl0rNNOlA+q6(l;lFR8OeM3[3@ucQL0dT/!han.l=*5kBl~XpWwN-CRsUE$eVBs)3;J2+rqwG+:6,F@pTdo0Mg.Bsn4g4eA3?ZI&^6f5yjB=$+iElN?lk3k=(,LO_[*:Oj=Q~4hcvHl)3y[FPpCDbpz]ttMp&;Nq17&_?0tgO_0W+L8xmxHvu&+4AAZ/37&],gMPd7-]/N%bOffWov%-BWPq/X+yHE9bjAL%UUTt^S1Z#Tx@hUEdwc]d,ik#S)0CW/?42?h]fprh_b]%(CYJ;6DgH(]x0!1ZBroI[B[fJhMyAalm0m!D5J[L@rtyLKvqTi+xVa7YmR4B.E$):2jHOkGV-kgxuJ0uc,oop,/Ex2MKQ%PwO-wYNaL.SmuJ#xQ=M6Ibe%J997f(ZCP=&Jz8(,6VES1:~s~J*gzd=uuIf4:@^+X)YS3o#~$LWXQKF.h/T=LBK(KH-[S=3JtAs!-v%,x=UrASVmp/Sv)wN+ui5jdJbCaFlWmmM0K)/B&H:0$$2)#CWtV:9&YYS0q$x@Ccv^$lvb=22FB0yETXson1vC6&AFG7?#n4mzNSnL-kai+[SEu7!xA6/)g6-k.6,PU!^+1RmFu~9?8m~!c.XUc:;fo18&QF)tev(j9:S@~r*ze~,#^,Cc5E(R40=*Q[c3+?GmW%GkDfTL7A!TLTF]azP(!tcGjA?liM_Ug/#Vg-^7C/1gSc/n!NMCG6-okUG#h=s&G3(v^NRTd](up~0Zh&#G@MSwmqutLRM!LF#NKpXx!g%4*qBu$fkjbJwR~cKsCdY^9.AQj4c)ggf*(T]XaD#Ep4aq4UB5ucTFrQWxBsNXO?J/.FvBhMSlDqWI0l4v=NQ3=HbV@NF6d0?CwE_O:lL4bM/]P)DT]x58Nr~6-.2kNaDA&*9L[Mty2t4=Y6=K~Dz-/d!5&Kb0RUNB%(y_jYOPMYR:n0WGx%Q_&))(mig!Ugs[S.Ysg8f7miCduL5F#J*mR!#nDX1xV$4V-B9$vjT.t@V9!PdiDV3/uFck.yb&)HF8KA.YxD.K@fO=d$c9dR2!.qi$!j(l4hF~guj.#Jrc;W&p[[pVLW(N7dD)N^iXW#X#&w@pE^NnHg$O36c*tK,vO,KQA@n[9dMA$tvh/]tiF3cN_aqg(pH9QnOTt!KTgC+S!!uLw9.~AbjQ]w3Rm!vib5a[YSKmYpG0Y;!?M]3oR0$p4_y7Aa4D84RL?Jz?~rEt4NawY,XLb_/zo-i+$j4N?Rl2XAFq9d.]J[X%(Hc.M2x=j-cS.clHa_(121sp$42fYJ~0CF6;eH0I^fg~(:cHjj?VS9dag_:#CwMI[Y,[m&SkLLwm[BjPuzKyE~9tyhGT+z~EUX;xLBK:9D*bB]qCl@c#yDkEbw.C(Al[i;jg:E_f?X1&L.4+UKk_xD15!5QqKkK2%5MfR?+v9@xUfJt#-3JPTO/PJH]/^]S3V3iu:%I4Y003E66tO&@Wk;MnO+3tGQ9/65b8_l6F+25;%+&hz7XJP5I&KE;aBslB!vux:gl%R&gA]V_8)f02hniLxwFZahqfN*zkbwpCu;&Yv($D^-=C0uMzJJq[a6*=zJN;gK[OXV7OTS7nzW%ZOiC^+ZwxF#$$Uo?MwS*TDlNx?WP:/@-%SBZ06=m!C1D;Cztrs;kK@_^H?Wm8XUr#@l69.F.o$pBlvJi7z5+?~gZUJGP?ML[yxXa*7ByV/$,~bna778**XtW(9/VJ+N1:iZ~beXAoV27Uft?fc5W5VNun&:rAm]n54zXpDAd@L[~=/-eXlUftRgfieB6F_nF6cn_DG7J-,wAvPezgXXLlUH9(B.^LI+WeX7mF_ALUWGaN;dmu8+05h0EqOck*kr@6vBVNX0ZMoQB2EAR6W7G)tsR8e=tw8ia*QOvK0qc)nv/KRCF5#cj^=::o?V_fRgPLBSV@F7#9Tv6;G8K1MRxhVY1zjIeR)uC0nk2V7]sDMFQtG2cAy%XG4@A.!J,fiGH3JLD%-gU=Wy++h57g?.~YI9TgSu:YcPKIHbNN+L317Xo8(^Eio:7$I]_Qeu=yIG=sA5ftOjoXG=MBmN3!~4bI);cAJ3QR1oGnP+PDYRq?q2XQ%-Mz@!!mdg$;J-gCX9a8Pf~WtZqW]Di%;4*FBmiS?Tq*ze%223]G@qZ4%B.:8=9wQ3[kgnJC37oTG-yu(CeLWH.j;DR%N9j$.RVpo?~$9GMYCgP7rP3/?rjS=g3oL#Zm1?Tkhb8V/o9!fUS^]vj5uax49HLtGx9qyw.!-R,_mE^VKXI!t%A=5JsrAuMO8^DqwQ%7@x6UT44Nb-k_&HqNj3YnM+]&UqiP0kwU;#_R!nT6~eN5g.c?c+)Q/gc)dAi86!Lm6,D$0~tfura=!Cx73&yXIXUyg0&c)FHC~R/6KpLp*EJ_j_vNMD4&FdW,t~!AMkKb3lH!X3mm-L;A1(^)=VN?rYahj0Mi(k=7-4n7GMBaZJ-Z,KxhC2ETjMdkvFbT#1)XY:O=t)uS8v[[]F~GM$.Te;U=*WXUP-;64D^~ANEqINM12YVIUT(HHLv=2KK,dkolf%HQE3#wMgX4hCGVxwex5eWso-6p6?stP1*n#C~tei(87?-L)58~[;-*309eV@YbX)uf6_Dx3$%a,At-OhqyQ0:/2O&.0[ZFR.X,5&$N(czNdN,xxvZc=0dXX!0A4JBzyTUa0sjynn1H@kFg3&lH~az)00]npte@*[gx)i[fS(]83y$WpA*&u:X(~zY8nK83DJh/vKVSe]lvs,m&r:s@F6OaV04yz1WB;t2Xn+Q]E,(NtWFRkv5P$@S0x^(M]y.,VAAdkKfCm5gRo#FcYbXry-sA]9K[SB5C#f9:5.34wS;1=dAt=C&SW+b-6xqbnMlgWZf9GAPEN@4W7SOJv[VuqUp?_]n;-]TQXcn6DHx7e?XqmNW0%GWINi0IZHcz=HGB(-ii9V51aC4m*#E?g/IN4?tG&7x81rl[mK1,k:4bHE&lupP%[eY@ht#;?iP+(z$4-t8K0^*/@MJlu&Anm7Pe/:C705!@az(NU1^4@742@H@-)%_10j^Y+0-K9,WvbMD=/9LsNPvfbTzzqOHlV?V&xAc^XFqnW5)!:EvU@UKkCdXi36=W0)[CDY##3V.=I4cjQ(k_xF&t15LDF6SDzyH[o0egfE3CLLaHKrLwTiHOcRrY1;+2f)DHWj)9I_a5Q?AJo77z(:]$kI.#V,:?Vl0x5W7Qiu6L%Yqvag1Xd7ThxC0R$(tWe=,Wx&n%c;?=/NdHYG[(Aw5-ms5xOkpKVxrvZ,[eJ15(;^dXt5:_-6xTQtd18jKD.AM&(AN_!s4R9DdI*/uKn=M.Zs&hJZ]h)TdQd@p%P*B58MUCp$[QRg[$FG-^O9drsj9BPv!MqJ=9)Ou~T@dmV4xjh[hyb$*1nDLL0.*JULnxM/h9g&O=jZ%XIqnD+#]^OD@l(8Fi@tV,j;imYOQ83N%]4#d9/G]803QGS:G/a4olIf58m*b==L:S,A9-VwdB:F$78~Y!6S5*xd1inTLKUWBYEtkX.3i;15CDvkV9?k/rPtX7[qd;A%*apwo7rKCg*_V+d!rPC0eqm+Y&jXSweL)WCISQWdXJL:0)!$VMo.:PT/(-+9(s=]rD,reivv@)a*Z3v-dcnuDK0a76d=BzfDcASm9JW^J_vcG]TKa%l7i/[0z%(2m]lNGS2%v-89.6rT7Z*SesYx*BC6NV5q0%DlF_L!PG[YPKaj/Ub^bSm,e@$:0oky&Mf6~0Nz;??8^~s#jEMAgxObcT@$0e6l9C8?Z~.okfc+95*BQ0yGJ!a;T[8^XcAPCI[5rGS]z?&AA-30.T_&uC(hx[1X=prFq)Ir&5C8=Mo^XyapPj=X!~Q7bg?c]Ab3YfP)rFgBJp^?G0XC0K&g7leKAt#AWsJo[SUb7QV4jA?)]Dm0)u@K(M&ysFuRN:evdJ*RGSmcwYvlTV#5J_8F6&g]HI/)1jE%OQ-~xUl4C=VB)Sey;p;EFsVMPuBSdwNb9nUIbDo)=4[OLJ;l!~4.[?5c*ftp@80002Y.HQaCsuhM+g%-AcbI5]g@qmN-2yv,ezgCyw8^B,:L?9wSE?+Jx6bV)Sly@Afau(hKgvY9$ZFTHD-m72O6-_3,B2EB!!VF*~$XJ^)/]&h]mz5SkNb$K8ynJ(&F3v43jGDwF$cady5U-C:UL4:F(8PK&qo);ac!5.7B:UMjiC4bBBaie~7[Un-!aVuh$FXGXzBu1Vvy,r,hya+v)wn.z/2Xc6q:1f;?[[C6dH_u5H5#-!T^QlmL&%d4LDQoTAxA__h^4yPN,0nLwWeSa?Cb2C02$%b;MAy&90sLnz;pF.g,ZSDK8M8,x]zU@6h!*S0Jzptd%!XyCFX!.Bbm;?xZi=4os_3=+gEwu#IYH0*:3kJ(rK(4Et(A(F]C0gX;BkKXOC!2.DVu/jh2dmKmni/SK$~2HHC7M&?p[/U0$H_kAQ0Sxp;mAfo4(:.JiH01[Kj;)4&o85nnQG)9cUm1ajdZ=O)aPgo4QUaOd-cF2^uTiUJe:PXi:/g]rF-JQx?IXA3ZVAO;.NGX5qZ9(aO~k%X05Jjs-(06g?5wG09j=q-+7P%SCn9Ae,Q/zLPXwtB$ePOw?xfQ^5hE~G;*kpNC)s1,o9n$~mVi03s,Lw6$(=F7f53uzb3h-a*z0oi]Tg^vV:G_d&O&nLBLw?r37U-%i7i]a9^z_f&iQdNfW@l@4W=U(I]2)8gn&Z?ci;EnkX63+]C]q[tko-$6kUCm?Z*kOvKOg6,wX2w[QY^#h,2oPkIE0~m506R[W@2BM^Cx8KU0y0D+::z[H0ydGB-9yU]j3rI^i*8~Db6G5h7NV&a0Zd?jvq&6a-s9F!76O0yEWOZfyzs9m7D,Tpf1smi?h-/O*J$sW/&$=oZd5#MTarx:pVg#3eIf!owh764.p4flvQK1djxf,H%:Wi/NJ0zmw)Xc;kbpL[0JM/EaN8vZ02-V=(qU54NjX!PpH.pkngU=Rx;xMRj%^XVC&op?qTmsKu+v#1.#?I^NV3l,On=HbkBqz^!6]eD(2:hf-VREy4Bl$E3JV,4n8[=JC[xbB2rLRs[kPi]fnKc!2_[iU;I_q=S1z!sb*2j=YLKsKI_G?M(URf,-pm8Hc&76FS.HMK%jfU3/KPiO)..,VmVicrowy-a3wU5t99lqw%kxfcJs&Y/pbGV:&.H;u2U&PSw3eAEADSIc(F6MyM9VFaH3g4K2?Df#APRh[oB^LgC0aNMOuBwkrklt!96*&&rcJTfkWg6klaW?:%L1gyjvI$deul/mfwrx(p?kM)C0ELKVQ^jTQ4v);9WQ]5*#WTl]97lo0vkZ;D$Pm9VYfH;osd@ca#KClFw/r&]U^:mW4:fY]JMJi0Rn;h0WhwJCvTwHoP(g:74$e=)(:k1p@&kR$_^W.M:]]%SyG#CLg9d);EpGeIG7ETx_pQ(WYbe7cQ&/~Ff1!&k-xb)9~u*hdD-Nw(koC-Z?Sl:@@iyK:zg*Y@jPn5g%#Qxm-e~5$qr.g0Ak^7E?_[&.tPBwL%7W/a=(xmd@Jk=VsRXRqklj?4oQjkjRye6T,mzjNLC%?:dTGzxhc)^06D(n31t.);r=Qej-=BSDt[!,q)I5HogA0l^Np$@7Z]NL)EzU2GD:Elw@0OI&vS:BAI?icPvEH93X&ML%Ha@33pVQWHFXaBjni?V/3EMS(Sn*rvd:K-B)8UOm7gVVmBtg5D@+/Qk.lMclB*?AqZ@b38DlxG,UXV9qz6S=?Y#6_Fy5:HH&5&uUea1Oi/OCQA:z@T@PDy!1oETacu^dzIUjzyCy8A6D)Z/1jO%@nN%5JelSVOE3Hk_chy/pBV7aLQZViB8[dBVE1YL+yQ/b%.A^nQ_Aw-%,U*cj2fRT:Kn!tJnVQ@e^@B#xghzTNQs-a+rh@m1l4mO0hTbyPu*r:fXuqxo/4,6+6Y&f(u;~Bfp0RP^[y&wq7K~Liu05^+h9^lGMs#(:m(L.G#mIzKE0K67SK@zXEIPV(d(ERd,181T@cId]0)9/Cg+q$HyZ*%^afQf._jU#oSOfW.;WC%W;!jO,:h9d_t=cX]48bSZ~XZuxe]4Nq0*Z1yb;_LhwhFax4QTBCzC;YT7o];@u;k,.Z:;G,?yVa;p)yNh40~i$_-.JiF&#LkTz9fu)]uuxU/a+wbgfrB_0%(c1ir$Z0Q.^Y!-q9;06l:3p$#SV2@nwQ^CSlwJnzj9h133./PSn4]%OROXTr+jYjb&VL2_Bc0fbwo5qAhuPi-fu#I)SzCAHc22QOwu_uJ(C3jZ*m@fQ7B:WoSA5YJ~[qjVpvX*kW%yC~tSorSrrv#*O~ISO34%I+h_o7T!N,A*(WFIRw,1Qtj6mpH@7#Y?w#rK/YC)kR=0th-d@@B=MHX9S40WSBA6E$V]qtgbf!9iY2Mq3a35HOwlq+oV~=63R$nv;DZB/hrAeU,&/;C+Ibl),$$&[EPJiCT*d&x+^%rMm5cz#$EefPWM*x%J:KLUPN;ovmOfm8!GS^$h#fQ?#lYZG=/*@pPAhRJ+eCdV2O-yxtQz#mR0pn-x+f0Vjn%666F],=K4s([S[s+7Z;%L[._4+,4((NoYlTe@Q-M^YMo)qMI1fxP[D:YRGiKkm0,bUk$?v-tVYI+t,=cm/0i%/IvbgyBt;/[uM4ikM,vWTn/ute6prIMbke9yaq-fN!qd#oBUn3#=M3n9]0@FqcTPve8gqM~k*9?xcUn[eNAN=c_R+$ATB3?7nH,6dz(g^v9?diRw$T^Vi0G]6d=WW.8%pQTe9uz8?K+c]05L_V/R&#4@O_AYC/=PqdPgdY&Q0hHGdi&^m1E8IdChJvL[m~S10:DRe=T=E#Nm[d~pb(Jx;e5~:a194,1wjofX@QFa$K-f^M*si_AW$KainwImS0Pph!wxc.hR7VQ01Unk9dG~umofn%dtrPj4f%EOj+qk)V+-^B.u6wcE?@10P=LyGVP?mkm%mSRGLd34SM+rD1BJu%E9LK]zV(KU1PSCi78[@JN5wl]g2OtC)tWj,z~VE_xgh+PN8SbaIz2M3Eq&k!3?TB15?w+v:!.,v[B;1/Tmo6GhT~ZCQ[63vw:y6+2s%OzMwfK4vH(ZWNq#^0a=S0mlO;yogzQj;k:vClY*&OceB3iW]lE_/V/=.;Wl0N~/K$0L+wdhYJD)g4w&EKP[)%2/Szg1PPL_._jT%ob)Zd-vGHY6(k!G!$(cnQjA6Mm[FVs@3Ze:a_TX@CyL,i_0L:bVzi(.)KS(cbFKbjXF0BVAL3cyuB*C!eIX^3A+4s]rhA4z[U&W:B1h,9)6k[K)%cBvKhTNISM5qge#G)59]N5*6R7/Rt]KAK)~#m@zeR$*=^vu*;xHu9z6;)CK.SIt,gS0].6cQ;aEPN~u;*+Op,Ez]47IE[1*Y)ldU#F~s=7238+wmnD,k!p97aDPFfljE&YU8*]tVMzTQY%6Z[Vx/Q,xG_ojD4-]*I1~&.8qdlOQzEQLE&z[F(h!-r*H;WQL9sAp=jGL-mk7%*PRdM1d_X_wj8z8L*%!yCVIif$2A2#V7k6-9*lGx01Rx/$O#I-#fJHRJl_#[ZB,2SCQ=_z261TD=kgz_.Zo/mw1Zu/w!oXyjI4-b@Y,xDx3jhOp#*9[:(*)5]EE3z[j-snG.nhVTumJ[&5D;=b(,W/m!eH#.UD;fo((%_E00y*_1a:A1RpoKxE*F/M;-(?d#8@s^V3GuC28/+AA)CWo4)6?g%!Sl^0A2tG$w0M[OL_~pZiY[UEv2Fn[69fy!^o#NSK/D%R4sOsZ2$.;KcYSnprzUai~tuviC3a;CZsD/aexl%]w$h[MAK+]Fx@k@(bjij@=e+0gbf]OBSnTQeDM+NB7&i=$#y]XA*I4/)RPF7J;1B~*oL^A[gi~;E@XGOguHM75&lP$k%0y.UM6^aZ=PFi04@@LqAjf$y9DLq?3ix(tyqOgt4YvpYS8Xx(e5BRuL)rOM=POes[i0pcDg,71SNqfrl4e#&=.u#2?T~aK^@Iq3.R0d6k_Qn.7EL#(=r5?j0uAvt%!^,FBu#=Gf1gv7YeUrgVWJ7Vy03[ryf5g!ZlX8YfJ^MG6S-Dsp..eL~6B1%CoVzCO[]!@s$9u)P4oy2uWpfpH6K60OzR@fQAkddU#-ngb_V%7CCOct4eP8,.0qh!~vljGr+;oc0giOEJ-u!RX^GUi-o+9R86C944.WoRlXI7ISuP-izH;%G-!;Fl^AGoC]EIRczEeRL3A%F1i!L^7VWZ=f(BI40a1kj[gUEq(GY9)Q5b4BY,$/z(jRW~Ngn@EY5%@U.9Y[8D4RM+XdqIl4wscwC&RL/@%LH=1d7p?zCM+Rj+ues(~d.n1cl1Hx9mCvsA?k6FW&QxsUA.m;sCDmE69rFA1t+B1nB2DBZ_dtXi7#jBAj=b3jgo?qHw[EZy^w)RXQy#xwP7.W8jk+Idy7MBM1Ng6BD/hw1/-E[EWm?qbKnD1h]h:P*haS!VpYgH7R?X?5&mfQ4Q&@Xn[e.8hnK5?O@flsY[Fv%]jWv0l0#c2RK.U$+?/DY(G+[tT@9YtV3$5ZBeGpH,LU_00P4hPGoN%ky8CV#)pg;Yi?PlA)RByZ5@9PUdIz7FiG3o$_4~Xh;p1:D5K:[X7n,.B8X$etLZxP,z-0)F(Lo^YYGJ]Z&sNnGuT%pVCWVQixROw4bSf@.vXi23a$NfN!~!H;vyHN2zMIfynwK:G9qj$ZHua,fsH3BGI]!Zeoi&oWGC[LAvWDmD[Cu2BV49Khok$C&Wn;HXwHB_JFLW1yrawvN7o!9E$B#x.)thiKi^]il^2R.s@4F,[SljbV.WuxnibiS5VSEL,qVC[hz*H@ozhuK^2v9OeqsgS@_:r3MbZ1b.IKe^a5jJcZ90ThoFW2UJ8P3mLQ;:JelXXCSH&i&CuN,FZVN(4ke$M5z+ejBEuw9a8gyja*fALasZKbF.kFw,bj;vetf%mf8[v1IZy71Ok/0GbM_7^e?(uiI7ZG-rm:@?0v3+-tykscLi,Brs1YbSFa=OTbp#M.&.WS%r3o1/dCj:+_p?^//*/1GcS2DwKk:zZKM@b:bX!A(Z*EJ!(h:%1/&pwmFID2J)1r0yaONnky)5oH$im9MY.q59nQw0-HBS8PyTz27&P_6(6MTqDQ6~&#yX0DNLb/-n&f9u,Nn0@Xd/HSne=Ll=kl5G!#-cNzPvBY&FxkTtZ.+gKqeYYcIWf0)A[4=ncWJl56T+~903O=)9M0@16.ENz)6r/vWssiL-U0D%2[y[#v*lY~45HY4+#JTXSRZgCzd/;iD*aZOG%h:H9D_chjnzdD~b~pyTYK.~Lv_X,VAWrHL(%xZyft9INKHANZJJo22YK.ogvk)@#./uKzfMj0egKp:pt-y+3Pbd)q2X)]41/ix+mSj4CmyVq1GUeVVEtAYVAI1H_ghV]JaZ;Lp[Qr$_ktSD.y$P9fgJZ&p#4Ge!c:WM+-Y6KWe4QmWMuFA)wGCT/Pgz-w)5K!)xiT1GDN+Y=q0u![2ly.lmeKvT02CSGewvM/dzC22Dvc*gvk,Hg./r^Iz+@(J!!D:p;a8T34/52qM^I!4Mb=I+mLxjCm(HB%a-2UqZIg@AU&XzJgakbJ?3w_r.nYpjd/HvngC+:8DMNv;0jU&ZlG4Dy3R9qGC0ze5e^WBOhwjL;g8~iUV:OuEqie,;XWo!Ju5G*hO+k]*;YLetS$kPpKj+Hti&z0m4zk1FRQJd.[bq@4*=/b?s~3tyr3&Q)k-WP6gVk:8e4=D3Z(gf$2v_@FCD4fRh4__i:oN#d/x5vdGUnmWUr/Yaa?EEA5LZCY3Jw8%b3Zu2Xh39%.=IbpxB+-~,hu_e%eps*vSrT4fB+zIC^JoOBws7403X]LvEkIfA*#x*2SS5PU-qFDIPcX1pm9W73%)I8kQaL7NGSZT7k]Uz4NCx3CDQ~ButqpH6oZ6Hzz%^n%8J9F$/pFjLOul[5)jLPRZbt6p+sG8qbxY@YoE5;lgml@Oe;n=*PRFq-f(p]WOojyp?Pv-cc*Z3XDu@sq[nMR;/5$9s=$x)0RtiDq/&cwolGeJomI!OXvyH$i]OMo29hh7XpI:Wk~wc22XAgT&(GT%JtI3$wctyqF/GxWJDW/R)ryyBlkSQ!6b5yQjcZ&12U]=F==R8@6G0O~Q_F~*!D7Z)zc*!cDTsmov7@_)5Su?ed,BELVoIJJ[/g-B4!F2jKg)u^]+1Fwd-VP&REeosViP/-EmOdnl1Xhu1Qy0yP9RC(m;S0,y,j:wi4B=!cwn8TO#2DZEI24C=YIDAix)^@PEA4!ocZah#Z=X3mp44Q;xFKy(cB7ccQ~HpM1oR4wx:P#e[uCz%~i,Nwo0guLfR6lta!e/,N;0JC+r,%U70vD*)yZZiK+cx#St=uHPBtXKV&9oWs_#+xlgdL+Nfmz$:+TuKsP34DO1OaP=60aKd1L/)=90.3qW9t)2c)SLj3Uu&^REB6B5?aF6u3ZM+q^PKteE9SBYMvQwGj.qOx6[z5z?Ac4[!53DyqHq(D!wpI]TLvjp/1mvX4UD_M23z$BicyYrg=.)g6RfDI[z6D&e[Kap[@Eg?;oMNllH08%+C7H8)1:llO*ab#]!Y2k5!F$yk~8Vg8IfCOYo#J_;PpRENR0$Y#O,M=ueWvsPGXaHW4LnO-Hjel]LXaHV%z6aOsPIu4?My;:JM~*).(MY=]MN6~nc&!/gKmz&F$N)zk3jhM*!UFhq6#rV8S%B]tXEsy,$?m#*FKGa1-5L]*N]^^#Vn7mG,8/vnM-*-x0JyXOkOVdWk?m9L5.meM6WBmg9smo%K&SZu0;GjzXPBbkks^KSJBplo7yx!_6a55c,tinJEr4aHy23O7X?Uo23vqR1Dcmzm6/Y!AEe+DSw13gk(Wi1hnT!mX/a%ERBpvu)BJ3y91K:YbI*rV52nQP/#NU9OL:%5mAZ8rk?vD6tI(fYjL7:MM41gVD1[s$vbrUE-Km#nyHt&&W14D)S0tSwdS3M#[k(h]pO.7T,MoJ7C5zG;tP8(VTM8udJPQoFfD+sm,g&+UwQx/*h^D&mVQNcwFCS,Vceae)2IS:E)Ht2Anqy&@.sVSjYN5AqH2YHMmAVQ!3gwy]XZ+nzwGc;BVu,so&Ox2=@$v[M@*P?/O&7TE[[3Div=XbH~ETRAa5r7d..PTDYD3z+cBlv6.kYb8Y5+DEh8;Zrx,yFJ2ShELcHpBDu:JaGdtBx-rghmS.v2lGi85Zr9g%UB(&2z/dpd*?c/z*^9*N6mQ&Y+!CKmzF.p2+&imB]00]zU~r-$cVs1Sm*;E:V5[.P5)PT/#pksey2?AP=y/KqF?l37$#,y-(*LFb.jXF7rigI^d5]-xmsqkd2=Jb^kUS=7tc-ym68JKBA4iRDVcVbfWpy#6tHWrisReqv$XbuY~y~+LVCmrpdC*(?B55A97zv#y&$Edvw]8NA^yOHumtwAz_N9/2cPs+/bGM4GoE.fK&Kiy29?%XF!*lv)N_Nd#s6Ausr!RMJTSrglq@iyG%/mN?@$(eZq5A50M+:WHaglE;30p@Q&P4BP9V^I)iW[+1F:TA;GIYJ)bm^n:zFlm-;lomhcnfoPbZxoL;n9lPD1o,rd/rABIFq-jb3]4B91Ioh:H?SF/EGehqPjhyVhWK*=yi@IUWO!5.t4@]MnMKy1D1JXRJeLhg2D;h8j)5=E,@@K~!3E(Rtao&;Im]:!=TU)zz0jg!r+]kA-*;?j(FBeY]+s+N?kJ~Gj4(#u9-0Lb[ufEqQ]No[Ot39/dy0ShZ^*-tT.0CYQBQg-9V+I2BeAN#Oef$k6s:X4BX00zXO86a/~Mp6d:96yr5R7RL-d:c_p?z@Ezx.xA&A-Fgb!LkuRvXykqoTFF5RmG^cwB40r6Gs5ra0TyCP3a-M$A~;?A$A):GOQmY4j~#8***$y42PENFZXZl05pJykP;vRw)y==kf.xwkD_!a0mZ$(TAwY~ds,fdos54I!*V=mP@_IizyJfGkp94mK4El[6AIEmR5xQ[wAiN[Z5Wy-hV0k5(D!UT]y7(=pMy*sJF_?.aGI+v/Z*_5g-iu1R/o8M0KLccU]b+LMb5If5ixoDyDV]zz-1lW22-=97j?*18v$u~evAukpxYCUXbmY]#ygtIn@rL/W@9M0(Os1FEs(NCTLd-S4kw24m*dsWv.A,&TRR42gk)XVZQldA%xu=w-2=Y+2RC]eez#YXAYrzu1.Zs5irTpL-!luq3B&EkyfiEj@sPvu9VU%5kpQvVXlkO3Q+TI2N.zQ^?@Ks0w^aUlR0^lDpj68_6th9@d;)~?lxux$!:SlEL=/X;k*caDP120zo&rL_yGORxt3pW+RnHmzl,7WA+S--o.Q250J=S/-a$VEJgh2A3B_M~jHkg@W.,+OU!WOy)2(AQ^TR-P[3THiKF0)pEZ2:UH7om#7rsvuKv-;0pk#5i&c7Tf,mVtU:ggq3*tn0_bc7O@G5uiKQZm;fo)us=r9fY?=X8pz~vFb#;c-aNXOl,gb&2WH=-B61aFhT%X1([r2vK)cN+28/VM6N,/N/2#azyTPS*hUs5kA-bF=c/Dg7F,0QhsltD@:8s@2ZD,[7js!O$=w!=ke[T%#GZS;bSpt7s_yonuQ)2S=jHxrji6frq1t]]+r~p_Ic@VU86;pO?;AWm7f!*PW=P$BV@xFHA^/oe8z2BT+)=n)w3!Ku5P%;hJ0Qdo*$4tLg4a$Zd9V/B1CGJOQWPy97Ew.CO:a*01W+eo:q0$yR5Dm~t.)f#o:[GN3@&iT?amSILjjKnLPW:^b^b2Qot?DkfRhLui%,~vvBCf@SqL!j%2!-h#UjMIR#[y-x4cRFfB+=3+%O/NVO([j(6Tr1VvLSfY:XN1E+7C3NMBqTt[dmO68xS_0?f1@7b~DcU9%/g1ZbTOnGHYyFf7k$5waZl(:%S%h3Mc50sQ:ZL&rz_+6L)^bFpL;qEBD45FokXC^?4PVMnZU5(+2vKviTcwy?SIyaI60J?(JoUbi)B-@=2ReZ;RVdVsTVcWYX7hS&zqDr(Wj)gh4QFkf/BhmET?iek6G&l^=JP%@12ZK0iUi-b$1PMk=VYYJGiFyM$TGm0XVBi8%:^NUIbif^Cqx&aPUWUrrICoZfu^7vO%!]3?!a^hnHCs/A/n(Sp.F+5IA8Egb#mh=*R@&t:z)W!,Kxk%vzVRrzWNsI~G*QHB:t~w-v5q#xNf/)M8Fspb3A9c$ax&/z(EcPkrWkA(*4JJ4t:m=kp*j,n95.w9YR&am:+5#;,1TMVR)Vpcmt%ZCL.2/H]adVPVNR!TwFx5&]k:kUoVfK$01vAZ0h5!Hr:(aVI#Ab*FG27~u?HN7.Eq:wJM3X[h03!lfIGG=#Ue*%!;e1MPUs3f.=X)8b5dZ)GU:R^V3reWCFW^#2BLuFToPw^d?tW8m=Rp7HDo/ct(^4QZ!?+-5[Ej$xFnLI2RYK*#;U0kI@w@h8BGd*~qcdPeD0^S:1Sw354[QD:qXh%K#]BTO;+YzQL6L_YtXe*FCwARKylP:.vc~knGu)qJzuVFlqIvvxhX(sAzQFkYhC)bdcyqE&A0G8c!&[$X0=PaTMb3u(B-oTfd[v3QY[8]fw7CV(BF_5&M5%=v.@3jE+YT!u?2Qwn0sg@6c36,i#^5p=(&DBq2CA9QhLj__]vi4x[-ylw/G]xO0!KR@nrh^_0PbeDOmdzAi4tvbhdIzuaw*q$W#/KLNGhZ6w*H4x/9iLF#[OOQ^Jp=hJmlAVHs+AnJzY/nMFtJBVAPL[85]rr,4MVKcap(=$tVE36w_waE&KLy!42gMhXtRbGT@5nM;2ussQC*ik[wMYicZn1c:ugC;%K88OAt-[L1=U=2I%!%A]VF-qyPwxYyp;epi-1h#ZW6zzLBt@t+efM]cra&rr;%PD.DF:iIA^Ok5^K?zi$f;HnMjVb_]k.e&WNXeVHZIj+(nl^Ng(nWKlGuXny+uTn3_kTD)/bwO,~!;SB=_8!nh5F,()~[,pTLab=NhT2A7S-h6NN2TRmND.uA)JZ!_Y=@7gkP4Yp)^MffGrU.1Uo)@-M3@o&d6m;f2I/ro0lz6P*2R#(c5[t#;$UQH.T6d?,J-zP~lEe*:b/52/dmacMQhDc:V?B%4B:zlWHJH/g]yoDo0D[8a0ce1jnrcF*vl;D*Hs0G?mo.(y)D?nWD(c_EDaG6-B],*bke3]EV^vP4T)((uc@;S[R]%G=/~h)hWj12%!ksAjqKH9RqoDb^OcRPllLUV]4]L:gw9,~Iow[a#b5_75Ssc$XZ[BQLQzIVv8QnW,q8#TI[+JdoS^=]5PPAOS3(7rA.v;P_yK9@It,4y)DpX^bfPTe2I*6W8KvfIq2zFz[#PZs@Zc)9*6DL*u36%T]/mr[tn&kXhlTK5cJ&n.lg(v4tR;T$d]],a&f:S*Z#1V9bkDS,MJZF:qs0Pb-:4]iD]dL&DT-Yl*Ae=,XDxM.8ve,giNupjB![bua3h*!51Xg0/k=e]MI=Mq6Z~UNCRAlQa!*)S]buT?FJhN&aoPvhNMPz7!f~bOGscMb53l;U%IrGwDZZ4gJ:-S:QrKZ*Z2tfxcoseS)pwhP(/(h]7j:rgK000ANsu(12X6l]xP:PeW1L!6tGYAq)0D@DGrvLx^D;!2m6v]_c,J]wgW?,Y/FD5uKSRzhbNX9mc3GkX,M-UMc!jE[P7yH/2YO&=&T@R64u8ijP)/;Mw5uA)+t^qh[Ybuh=;:9.SRb3DjG^U$?M~bfXL3Qit+QZqKq;ip8ke;SuCjbBd!7xPeRYURmr3%(Xx_Z2YYG%u3:%f:0+Z!0,-sIitwtl4p%0EB(0gzq&F.9RhAdq@QVjF;OghSuT+/u:)khcUvX_=skg9#L&56AVN15?%h(XsD/K(a_aBBFg+O_Pk&g.(b+;f_D7lNf;C*ct[hmzP^&;ogm_2RvaF2w(?uWBdmo@PK;i;*oe8g7Uy88D.?$IZ54B-*%?53=Sv5SO8d7mq)A#s~mPp:VHo)fO4lssbTKf5UTjVJeg6(8cVoCkI9,-*0I^v7IY]AQ![$2T$xQiziB]wm!J#9sBs?MJyT4&=$NC23%VR9B3.ZlPdFUFHG+tZU~~~XTqt8D26Ken&P*/hi%B)?j!;5/W#R$]G0=$&q_vOJ6J#m_scIYMw7UdBlEDNDe%8[6J&=iY%KV55Qmu#@.It4&//c92WV11moZUJ7-19w*k_ja$E]SY~i(w_I,~s(kz288).DZj30UU0[V,ly.,3vW^rDhWwaWV%PLwk]TTL1@?%&(,&z##z&Hf(VHgak[7IrgmpfD$+$bZvoP:-dg1Og+vMk~xK(hMCcuYGgV.iUJq@Tz3W1mZiKx5MfM9c(tkcJUSowU-!s$$4WvW?U^^1l*p1lLox:iSTM7CKn+Zn4]jJ1j1*e/G0^9Z8L/Q)]#AZ!v#NfERTNf#F?%q@1+0lHr6YODK2O9gP]aU1Z-ZyTZn04+a:+Qrh:hb*I_u[Ggc!5]7yvG_Vmo#lxR!v@00q%pu6rA8u*Luj0Jym9j;4sL2GPh%$(Sn9vCxEIS?yEF*GFQK(l/NV=.uyfn#sy_a3h900sq7Sf9qVtz#^BsfX8oGpW,7M(B~^cS[:_;5s.(J0[zmPWng85&(I6/uap%0kjjlngbB3wY.:V[2g&Id&=WIaY,3K.Bn;FJdl+s^-_&-2qE!H4k62i:#cuv;Bdrl].s(Bu1[-V%%=]KW5noZuTl9BGus_fByt03Np$GQ5.DM,7KpG9lAU@evF]~hwsP-D0OGp4fQR9I]YnYPR8*l+x$NovQ@kjUm0u~&T[.)F%B;O]@uO7ZtbZlTojMv]i5RozfdCVb=t?*@G*q1?CT==QMEO4MGJp5.~]VQUvpecrK3GwS7kw.NFB@IaM^AHe2c~*wRW#^knIM:i@0C7E;(*@HO(sLY^!+6JmFoh1V1RTYm,:oL.7z0sQ&$PDBwB[Ay)I,0^C(U,SVv;d$0H?Z501*Mw%-w1?k?/EYXw9@y!~kIYi$lvq3&4pTQW;ParUuB~#IQh?HsFihc(YDk?HKhH=dKua+,ZC(jp0?@y+DE~F99^Co)8[]kzhUo)~/a$Iy!rZa4v)hVXHN]J:kS7PSANNe&n!tewA#cv/ZQ_[chw~PQ)zzoY?7.M6[rI3G(sQ?+Cgq2!3e_I0HA6KhN-Zg&PzO2C9FNdwTYjayD.:)zKk:%ft#!vk2n(P=^An*WBBs^Gxz^3dRYvG!:;qc0P6NwY7Y4IZmz3W5cmFz;8D]sH@B,q!c9px4XzwVtFYh/[!@Q$tkL@?C:d#fmOk:Cx,U%U--#1n3:/bL?EsEe1jN:RP!~xg*0!b1z/dEs;86g%bxaN953:PIVLIqGo~aLIR6g2]r2OWBLL.0Wdu~K006^IV(.iDcYDlTWj*A062dehJ;E.tBUa88FeQ^TswCn9(1ERmxXdZ%c[uAaz9-lk^NnmS3S44C+Ur/REpUzL^9:=hqB,e3raysWY8A#[;&8@^KSNc~6qg4)D[ryw)qKQZaS3n]#jBa&gHP&6U4fp_9#[l[*kZ2=?jThvG=IHnW]fU1&RlQ,4F3gA(Yt6#0_ve(wwele1/5;g;ZH^=.nGE8P4%sxppSHZ/*S)rKqv2J)(av/cXL7VjmVgpT/tBICN0u/&=[C@sSC@MbXm^$3Lp~,V6Xp(vidvbZe%2F.7~hWR$x]d.w~p$@CkW2A?(fp!XZXGu(@sbyO[to&@._2WIXLO@@41+b^nc5jVRpKqks1PNZk/W)!v)(@iVaxM[Ewtu31Ak7S_XU2-W+$vO*!/008*XiG?txtXlR%nD]J@X%jd,96;sS3mr-j&=Qlqi(F%#&tBLl6fGLscV+Y@fEKr45uwfg+/CAEI;sW:K^Jf$9Nr/W7P&r3%6yC:)NMuPjy~a$LM@hkF^A7fv!C//Z2CA%wXBto4G(JiF(.-A-~(;:84bU@pW^CoxJ-x.W.u:4;Os](N.e/m^Nd66BtbNzg--F%5PgA6LLZAn!;BNK.gg;2iE*vrEsxfJ53*6mkNzj(v!_aed9*!70IjML=^^o.Lo*^jW+?~xQz:5@AOHJt1to~3?$tR17C#.MJi[(yJ3#m9x;mHr!0*+Vo37IPkt^!&Z:~ihvrsD7FXCvX[AK*F9hGp#,5h4X;v&1qE15X+M1-RA:jwk?7;ySJ0uyDD?nErm!wD70?Y8;iCV;Y~icJUhx6.tmF]w9(cxe^nIMl9wI$4~$eQGPYcD*Jd3o129+MvIM+Em/z^IiB((89%y6N?:6Yd8x@F=_J7:/xrf/+5FIi9joD1nP/U&H%;+=p0X.AuyM!ZL)K5sMq_(]C:PEDK=Z,cfiBA:Dn&q.c/,rg8aDD+~bH*0KV%IYIvSer5h6wXNZm&u7.CZEenNWNNOj4$([w9$6q@M5:TUbIaJB5j):Q-$8/k)ZXTGsfow_JYMaI/Oqt;(agFWE(prJYeH1n%Kdd9Q3FrQ:oruzkv@j(,b6,gDB^gkGI[:KV)fW+1AKt]&R6d/+Hi7uWIVT0TorcyRsXa-F:jfQ46m6D+=!nAHbfpfW+$Ri[yo7VR[AHO*q,=C[8twW!Tf]gV+kSJ%fnX4U0AJ:@4l8g9k2aHNTcAoBz+5xaf/2)VTM5CT4nAZfYK)XEI,E+4b3a=7000jG0U-f5b;9)*EI0goG[GY3x5YtFx3NA;MoaANzp^690DwCE090^8op-nAsIH3ku_!rYL$lX/SNCl0p^:MYU_N(,R*LCd6X@BJOW5_m$uK*()lOWM=yCDWmvo+BQ[L)O+7cW/01ZV5O%iYb3:*#7u2)^jdxY%UhK?#!?PLK3]GE;3u;-anp,x]nvaqHi;)XEE?BZzHES;NKq8;NEf.-NcI*tZ36[iO=DA;MFXm@#Zcue!UWgzDO]U1W%q%[=x1%g2(9ytKyd4JkfE)X6:C-PKH[n%,,V3XzxsEGbvn)wTlsK3]f*1!+nKU)S5V#LU~C+-T_K13q]]co,U*,+.i-T+5egp~jer%U5WlP[yO94ntORS!O;+gQYpg0;pcF%MPGmFsnO1Xp7MBmgL.sWy_gR/sf4dMNs0]]Pi6(!sD#k,EX%ooHaJUV&Up4ZKKGCzU:*S391?*+O0fH&bxHG:ui!sO2=8Cj0OH0)hIhZ]~upKZuxR@Zs$kL%Zrzu0Avd[3c;Sv2)^TN6L59KHmzf$&4l8AnY(;IKT;]-SSA,Na@]!kTUDl]s0iZcQtt;ObdES++xijLgi]-!=@h/h?0.k3yy2lB4oMA3eDqc;h+;m]-Fd/H_J0gS%Tl86C9#Q:Zm1bV6wWQBXUO_SP-[Xzzs~73oapVTR:ZJAkY8[oA:^&=&G_?mZGv2/-tvU@L,GwTFjK%;cYxh0Zznd&C_~G3&J4ZI3eu,MgSv?c$DkELcO2;OH@&YW;+*U,%ZwrEdUGC$Y-K%JHFmBBLEK1+.DxxJ;hY7*FSjOmR7Xl7/&9e(vSc~p3eXXQYq)-]:[P&d(u)Q9I;Ow2Xb:Z]-WTQfJR?_C-$/q=Rxi?1aOxRtdlFG&!6+1goNbqofrUKsT]~IsuAPi(GUQ3xe?J&QyM=3$u9T+&PIvL1,fvv+4!ZPLVF0IETRZF2T*E83Lmep!~_E%?(3Od7GQvLYjYcbr$V,ZMzzQq70R18!Z0%JyLoLQ@U![jhICu_sD6B_aQtPspGcbQZn-#zMBopZY;TPO6*aURns7.N%kQ9a4Hw&u).=GU4cl-TP1b[0-XpaN(%^qojQbc-F=Qk-kNo.j8ahA--V.Th$W*e4UIWjr8o+3L)F4=FYSpIH5Ck8V]DFlN=svaWf8=M1*HAhXT:QN]1&y*O!XUv%Q2A4xKlHX)-R2,OEoJwiJO)/fJ*etb-7yO^fB+q*;t6L)FjsSdOAUd!8NXMQrh5?GsmXa%%=lxmy@Yz0jFS=oDnr/00;k-v:LQ:3p7nFob$S@G/T]q+fon^9w8t2qRe=0~,zMX~US-6)9vYfas)rl?fB*ORKw!j$U@%-?3(K3HFZsQ_QVCQ&-VOSPgN0vgVvU1gNI7^HseR.xWXecnaNC~i!CZ*m78p7&NXHYu1XDa*jl+JpTVPaeUbY3oVE,3b]yWnA9WY2e5JoIQ05Jbvs/?%($uRN4]4ORJr-HoLHT#-Du!5tvvJ^:Li@iH3*uVgQTG*ptHdYE+9V%aWy4f.4H/Hu#m+)66#ej]S@/Pf2D@yCxF/_#)TCTzAP]zG3tAv,o@F?[FdA~7W7tTR?VLQOKskMN:,*7M99y:Pv8xafrGB&ak(5aXL=sxn$ddQah,y-(=ChE0%QOn*@sX*A8A8O+JWpiNm$Tp+%)I)padQVPQ%Qq+D:@cTPH?wYJ*~l,C2Us=ZHjp;h&IS9[/VssgAr!xZ:FS^UcsR@5riH~F9+JhPJ11VMLU&YgZi7t!,Y[J:$cYj5fDVU+R?2Kt7l/)#vHV.Xf$;$E1o.Zyirv^Xyx@YMLUCIZ1++ngtf)U^?/F+(:j4F!C~NJBY:/;j#=srSc3U=3kpKjifDXrn7M&@CSBOpL=%$Vs!SONE1i2;y%AJ^Xyr8:M#PXX^:R:/g8$6Pzk71Or2TQsn$F^5tRO0eBY^^zDHiLgwRDBJKCFbjIsDT0_Ou$OD:YajZ$S[UELHNTuTT0?0D1mPaX&Elp-2i[V=;e~qvGDJgD!qJ.L@lExi^N/*6jtC3-mY^oSt]]d#4Z2.$lsu%NCzE#y7ytq+^:D]00#e&I?X~RfP=;_(JTc(nX~cs-Iq6@Mv6xj*1pjigDwDjhsGddT(wCRp-!M34O#Y)B-3!IX#a)p2G=~l2u2:=084]nn..(QSED;5n;n[JZri3Kg43HLvU[#$TI4!OA.h8_zD+a*JLz=k7k[3#M7w/Ep+3j7byNPnqtl05*xzt6.1+x1137Dh0G0p-BMGCOe6w5ii#):[kPT7AD3+c6$s$d[z30aq1l#F4/?UuFgQjPlTo+:L13My$yV@v;q)tI9*cHrGc/M?l/onRkWyqzh$F@[GRZqVD4ckK6r9rX$H5:r&c.%8s@fd~#j0/.B*+#Ub8A]w:CU5.w+[V,vX^J*_eQ_ok+A*[,1#v(]]Imyu1m6JF-0EaE9sHY_r,1a_a&=E01SCt(Dr32^J;_/2A!8@hlIH,1.ru#Pg?650s-Joz3UihQKLAxX%8fh_O,EhX-lye9aZM%xD[[Li$0xGLnjiyb0k?/OMM+-CCkhGj!WOzJMr]LBKqH4WcB5#7&?8QE]6y_en;P51h43doZBsaaPsMg#RI~)QD3).H#MB*Vg3y^MH29PcH~#ctMgUEunnT[5Lgm]4NiZ1RY0+rJJPY3$F6H4P0Q?8ZMu;OQKnikz=&FyuY2X7^818E(YYspJ!UT9tfo4Nj5qQm&vKWGfwBnB/$:gDc!xE8^0M-:S5gpMRGFL?u*uuO;7?12*vdvL9#JpI+S6T&-x/V.[8=N#,*kqGLQ]t*M7nyG4UZK.J0rI*OU,G9_fP=W@2&x:[5Pt%7Y10x0fgK?0/b*%dDn7yj3jl,xsh.d6sc8UidabRnz:jQe%+Rl/fAvc#=Ng7[uA--,Jv#(FEHeAeFIV]/eE17X3qe.E0um,bP_2%dv/d!RQxdpAomlV-g?m.~g.FcZG~LiW76$=AU*HrpLNDISqyQ-Uj[QI_Zr?behp5oduONYiabETcKmi)?pm=n~woe5/z:#)YG4(Jb,AaM$j#4dDC#Vb+&&Fk/mr*y~lLB#G@qLnn%PPq]-:!m/9y&k-!88s8%k6g!qaF,Qc+0:?ZcQYROb?S2?iy2769.iA2m_X])i1?gQ$X#p!RAqQq::&Y[EjhsYnSPO=T?~o1Eu9)sLf3SOa-Y-Tl3j^4oQXW?_JANdhfeV&^fYTL:rEb8B9.gD!8Zk:j!@(O;#]Pvi6N+13B[L!B8-/@MNz4f=87dPJ,3FAR(vzo*5L8F*(?-THLd/3L,8_hYSeYn([qTaIfMcIh)HfYPgDP[=p!t%y1:jqgsg.F#K5~oFmR?rd/;@5^^YhYsr!vfqh_FJx6L3;PX7NJ.sA(8[%L4J4txH1kBw,eTj23kjP3P;%%WgqFgT;?@:LIA_J1eN.m4EH;&)$*rjUuDf4H+B!r=SkN;8QtJ^tH1VDWQdTQ2s](krZ^L=?0g~YOoXVp.xPclSb[gqdQ&g^Y7&U$EDNPqwR/0Hn~7yIPP,xZ,V3&Y.KJbz8//Y0rK+NGcL%Ih^^Ttjw~CyGj;KkUts97+XvwvYubJ[d~?QDr6:d%D-BJUb+i;&A;nLY5ZC]26QW3P6W[l+QI2aX?B:qR[o8uMiRQlSZY(@,N3,zxCjIPFncxPNSgmW=~hG8e8%B49JJVyrR)B@Rkr;kWwn~UMW)qBz!]xC68::1qL^mW5Qu,I,%d&EU5yyTwF.~t~6%h4Ux2SIh/%RVg[Mi1P@/45eWCjXUxF.X;1v-6v;6p9wC7*/awom-~Z8pA/woILq@Dvn&?n2kW:=BDIqc8mGgLg.Z!0#&c=A1p,ZiNCw(KzAWJAU3C1D98+:dYnBq3N]#%dAkH8E?=4s9^0OL_TcEBj4]=[y;bMl2hl50hxfeA@9$U/UNs#Dh2G,jZQWs.~nSr0cNjXBNnLQl66qtncMkhO=SOF+PczvBs80f!]R5VPD*STHnEuClJ2]:#12*kw(qg.+xc7J,,1E]#.0m&:V24731,*Hos3kU]WPo*UmKB*bPEW*sUm+Ye3-;dD87+oaM/QBVK/+pdVgUq5,m-tqFjy1g#LcM*nnh^e+(13CS+nz-I;OAg?M)92P(%5RSvimA:WbWhf]!y6-Px1)pv+;D=QsoIHZ/wfMhM1A-xYJ-4wBK-UCUw%!$JbPGb4uV/q4ubrHW^#r?U[AYBU_AF?*QG1)Q*L?-3AU/[%DBs57?=%!6sS%+N.aJMYAQ()4qjKLH:B94T,W!6kmpr!FnJOs;w4By4pRv,t%y_^vYU^(H-&DcBwU@&;qRGA4?I?C0g]~W[IT(&e1K]n(=O&(B!57OS5UCUIu,F8]t#M:92DQK+d!bL,4Vqwn@XsoJx6!=+JBO~AP+t^,vYfv5iM]DdmzSNU,goQO4*EGg/KDUJKPo4pE@/-k^z_i.oDoOWzRtu*F&,pu,mrR2filu$L8z;$e*SPpnk3TT%9$Z26_oN!$Z*Uzw$H~9UDo,l!^i3$Pl(iwS_&yT#8,z-sAj4-XI,Nb4Y*[scRk:%62DDZ:h#omJl3dQG(y#?NWb.-o:cF!^h=LMMvL83I$NGz9I3uD@OV&?)Lz7K[[TR-qmzkCf:Mw+2SRe#i)8#laKLvK%J:TGTn:69sNZ[BkUCVy:(Fl&/e4j=vn&)Z$bRD!EjtzS?usBp+~H(uHTeW7iZ@kkG~IO.~Ad)5.0q;)+n/,/[6LEfE;hK.WuRs0AHDIp@hRKaIT#:Ja7-t5mK2qrEUSps[lZ5ci6O$7/kV7Fi7A4+uiO6jmW#~z_epl-c#.I.LriP0005t3FG5V!B3/B?tEnrL.6aB^JfE;5e-jnLLkGh5&ahjiY(wAlEG,0y,E71dK6iDSYQh:buQJ$%%^puqB3(ltj/zA+.sr;z*,2Y-r.f7Nc)m)yTu?4WHDEAZYP$dPJ;Ze0Du6LNrFxQ-?#3Si=WSjNWk5kvB[T/I9B%^yE_U?GH[R]d5s:-,hR-kw$TywSk-8$%$W7ZB6soWsbK5^C(!0KMQI)2dA,Nvj$mT501zGi2=VdYjeqbEMtJUA%S;TfnEHVdIc%y#nMyZes.REnrSYwicX;JDC)4LTIY1cQ;Cq!pYgCy6ClP]Kh:TIjeDFLC)^[)Kc+GbQq7h.+h?PJz80/pl-=3OYc^~x(4y;wb!9Ppz,HL$wbjwF3:2J,Mos_41%Z#Q.P4lp/)!44*(tynP5M6EkqiF:,gZyVeZ@vJntJBv4AYON?Xp)EkVfZh&TDQrO(,1AC+.JM?8/IEpA82vS&C!XA%S,2E:LmRzDVhvN=M+YEaNUZgGfj.uT)PhxO!K/O!p6J?xj[j]9HH[7*%OYzgm;ZTcLyMftT&h.@Vb=7rXmHP1pp9S9hk/jY11Ot!C_0R?C:_7%laES7lDl]+7GF*Z:haYd-cl.&SViXE*5t*-:4;9ZV,j#YdGr(MT@do3Xkqa6G3Lc=79^8U,12EOy;Y8CZf%p,cNtsg62Ll0jGmzh2qfUgaw,o7HlbTI;wXZ5VK=mkg/enz1EG[A3X%a6k_l2J$EOJ7@(_6"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0472Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0472Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0472Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0472 : Input :=
  mkInput 157 1 .bound
    (29189366273029504814547987740379095103340521457153268840424134787860452953103 /
      189072502646010575059999925475348875034190204928711250000000000000000000000000)
    half0472Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0473Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0473Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0473Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0473 : Input :=
  mkInput 157 2 .bound
    (1257467513649713366273686021541960180413144343326423478751524168826811759251901640947 /
      8055159843822414573169070279277809515608671345600624434466250000000000000000000000000)
    half0473Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0474Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0474Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0474Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0474 : Input :=
  mkInput 158 0 .bound
    (4490655290650181055006163160039514315036319 / 20833333208333333500000000000000000000000000)
    half0474Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0475Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0475Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0475Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0475 : Input :=
  mkInput 158 1 .bound
    (52668795399787857923741827513463055768435749701872012037224559149433594266971 /
      340330504082158024221039772504386030789916265929200625000000000000000000000000)
    half0475Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0476Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0476Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0476Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0476 : Input :=
  mkInput 158 2 .bound
    (8648553799843433626558225088275686944723272837208114528101388984490678468355429178551 /
      56721750566916169456230789271654598676888213459844256128319750000000000000000000000000)
    half0476Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0477Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0477Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0477Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0477 : Input :=
  mkInput 159 0 .bound
    (13404237875317879108983663200222956469414759 / 62499999687500000375000000000000000000000000)
    half0477Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0478Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0478Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0478Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0478 : Input :=
  mkInput 159 1 .bound
    (266327485467490538669915302927188159244123464286915501270666378886994120831487 /
      1701652520410790124508503927166645814639938033075203750000000000000000000000000)
    half0478Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0479Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0479Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0479Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0479 : Input :=
  mkInput 159 2 .bound
    (266327485467490538669915302927188159244123464286915501270666378886994120831487 /
      1701652520410790124508503927166645814639938033075203750000000000000000000000000)
    half0479Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0480Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0480Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0480Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0480 : Input :=
  mkInput 160 0 .bound
    (12629191559437332922667712265768859336229111917152319 / 62500000562500001625000001500000000000000000000000000)
    half0480Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0481Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0481Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0481Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0481 : Input :=
  mkInput 160 1 .bound
    (709569203649655299300795057869764973321372281434921928801549575482764678980599 /
      4325772724236781942558556647851605405974664787988415000000000000000000000000000)
    half0481Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0482Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0482Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0482Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0482 : Input :=
  mkInput 160 2 .bound
    (37632086217389261882180473718061725014191578122968917033422441736559201934232194441511 /
      225300662495365064130161090775520092384552833534913621834298750000000000000000000000000)
    half0482Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0483Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0483Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0483Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0483 : Input :=
  mkInput 161 0 .bound
    (10295316000354891753356745591365996460435407 / 49999999650000000500000000000000000000000000)
    half0483Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0484Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0484Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0484Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0484 : Input :=
  mkInput 161 1 .bound
    (1923249207633388629953533335708472932574820188639332226907561011172230505475703 /
      12109965079030073575458012194412010902080291662527215000000000000000000000000000)
    half0484Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0485Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0485Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0485Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0485 : Input :=
  mkInput 161 2 .bound
    (49032508640432832461595620763874379870985336474570099953670261097603 / 302749127278500966059453013940758326457879750000000000000000000000000)
    half0485Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0486Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0486Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0486Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0486 : Input :=
  mkInput 162 0 .bound
    (10173628632272757359964699333608249391061553539349903 / 49999999749999999800000001000000000000000000000000000)
    half0486Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0487Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0487Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0487Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0487 : Input :=
  mkInput 162 1 .bound
    (175827359799546666812017211125298481104121275797636926270494288965598398289743 /
      1081443179977752301336114123412687073880122012662805000000000000000000000000000)
    half0487Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0472, half0472Geometry⟩,
  ⟨half0473, half0473Geometry⟩,
  ⟨half0474, half0474Geometry⟩,
  ⟨half0475, half0475Geometry⟩,
  ⟨half0476, half0476Geometry⟩,
  ⟨half0477, half0477Geometry⟩,
  ⟨half0478, half0478Geometry⟩,
  ⟨half0479, half0479Geometry⟩,
  ⟨half0480, half0480Geometry⟩,
  ⟨half0481, half0481Geometry⟩,
  ⟨half0482, half0482Geometry⟩,
  ⟨half0483, half0483Geometry⟩,
  ⟨half0484, half0484Geometry⟩,
  ⟨half0485, half0485Geometry⟩,
  ⟨half0486, half0486Geometry⟩,
  ⟨half0487, half0487Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0472_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0472, half0472Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0472_check : half0472.check = true := half0472_accepted.1
theorem half0472_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0472Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0472Rows = true := half0472_accepted.2.1
theorem half0472_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0472Geometry half0472 = true := half0472_accepted.2.2.1
theorem half0472_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0472Geometry = true := half0472_accepted.2.2.2.1
theorem half0472_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0472 = true := half0472_accepted.2.2.2.2
theorem half0472_source_rows : half0472Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0472Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0472_source_check

private theorem half0473_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0473, half0473Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0473_check : half0473.check = true := half0473_accepted.1
theorem half0473_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0473Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0473Rows = true := half0473_accepted.2.1
theorem half0473_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0473Geometry half0473 = true := half0473_accepted.2.2.1
theorem half0473_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0473Geometry = true := half0473_accepted.2.2.2.1
theorem half0473_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0473 = true := half0473_accepted.2.2.2.2
theorem half0473_source_rows : half0473Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0473Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0473_source_check

private theorem half0474_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0474, half0474Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0474_check : half0474.check = true := half0474_accepted.1
theorem half0474_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0474Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0474Rows = true := half0474_accepted.2.1
theorem half0474_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0474Geometry half0474 = true := half0474_accepted.2.2.1
theorem half0474_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0474Geometry = true := half0474_accepted.2.2.2.1
theorem half0474_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0474 = true := half0474_accepted.2.2.2.2
theorem half0474_source_rows : half0474Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0474Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0474_source_check

private theorem half0475_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0475, half0475Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0475_check : half0475.check = true := half0475_accepted.1
theorem half0475_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0475Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0475Rows = true := half0475_accepted.2.1
theorem half0475_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0475Geometry half0475 = true := half0475_accepted.2.2.1
theorem half0475_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0475Geometry = true := half0475_accepted.2.2.2.1
theorem half0475_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0475 = true := half0475_accepted.2.2.2.2
theorem half0475_source_rows : half0475Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0475Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0475_source_check

private theorem half0476_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0476, half0476Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0476_check : half0476.check = true := half0476_accepted.1
theorem half0476_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0476Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0476Rows = true := half0476_accepted.2.1
theorem half0476_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0476Geometry half0476 = true := half0476_accepted.2.2.1
theorem half0476_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0476Geometry = true := half0476_accepted.2.2.2.1
theorem half0476_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0476 = true := half0476_accepted.2.2.2.2
theorem half0476_source_rows : half0476Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0476Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0476_source_check

private theorem half0477_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0477, half0477Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0477_check : half0477.check = true := half0477_accepted.1
theorem half0477_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0477Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0477Rows = true := half0477_accepted.2.1
theorem half0477_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0477Geometry half0477 = true := half0477_accepted.2.2.1
theorem half0477_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0477Geometry = true := half0477_accepted.2.2.2.1
theorem half0477_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0477 = true := half0477_accepted.2.2.2.2
theorem half0477_source_rows : half0477Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0477Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0477_source_check

private theorem half0478_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0478, half0478Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0478_check : half0478.check = true := half0478_accepted.1
theorem half0478_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0478Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0478Rows = true := half0478_accepted.2.1
theorem half0478_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0478Geometry half0478 = true := half0478_accepted.2.2.1
theorem half0478_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0478Geometry = true := half0478_accepted.2.2.2.1
theorem half0478_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0478 = true := half0478_accepted.2.2.2.2
theorem half0478_source_rows : half0478Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0478Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0478_source_check

private theorem half0479_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0479, half0479Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0479_check : half0479.check = true := half0479_accepted.1
theorem half0479_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0479Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0479Rows = true := half0479_accepted.2.1
theorem half0479_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0479Geometry half0479 = true := half0479_accepted.2.2.1
theorem half0479_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0479Geometry = true := half0479_accepted.2.2.2.1
theorem half0479_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0479 = true := half0479_accepted.2.2.2.2
theorem half0479_source_rows : half0479Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0479Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0479_source_check

private theorem half0480_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0480, half0480Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0480_check : half0480.check = true := half0480_accepted.1
theorem half0480_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0480Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0480Rows = true := half0480_accepted.2.1
theorem half0480_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0480Geometry half0480 = true := half0480_accepted.2.2.1
theorem half0480_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0480Geometry = true := half0480_accepted.2.2.2.1
theorem half0480_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0480 = true := half0480_accepted.2.2.2.2
theorem half0480_source_rows : half0480Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0480Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0480_source_check

private theorem half0481_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0481, half0481Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0481_check : half0481.check = true := half0481_accepted.1
theorem half0481_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0481Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0481Rows = true := half0481_accepted.2.1
theorem half0481_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0481Geometry half0481 = true := half0481_accepted.2.2.1
theorem half0481_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0481Geometry = true := half0481_accepted.2.2.2.1
theorem half0481_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0481 = true := half0481_accepted.2.2.2.2
theorem half0481_source_rows : half0481Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0481Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0481_source_check

private theorem half0482_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0482, half0482Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0482_check : half0482.check = true := half0482_accepted.1
theorem half0482_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0482Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0482Rows = true := half0482_accepted.2.1
theorem half0482_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0482Geometry half0482 = true := half0482_accepted.2.2.1
theorem half0482_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0482Geometry = true := half0482_accepted.2.2.2.1
theorem half0482_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0482 = true := half0482_accepted.2.2.2.2
theorem half0482_source_rows : half0482Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0482Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0482_source_check

private theorem half0483_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0483, half0483Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0483_check : half0483.check = true := half0483_accepted.1
theorem half0483_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0483Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0483Rows = true := half0483_accepted.2.1
theorem half0483_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0483Geometry half0483 = true := half0483_accepted.2.2.1
theorem half0483_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0483Geometry = true := half0483_accepted.2.2.2.1
theorem half0483_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0483 = true := half0483_accepted.2.2.2.2
theorem half0483_source_rows : half0483Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0483Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0483_source_check

private theorem half0484_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0484, half0484Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0484_check : half0484.check = true := half0484_accepted.1
theorem half0484_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0484Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0484Rows = true := half0484_accepted.2.1
theorem half0484_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0484Geometry half0484 = true := half0484_accepted.2.2.1
theorem half0484_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0484Geometry = true := half0484_accepted.2.2.2.1
theorem half0484_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0484 = true := half0484_accepted.2.2.2.2
theorem half0484_source_rows : half0484Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0484Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0484_source_check

private theorem half0485_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0485, half0485Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0485_check : half0485.check = true := half0485_accepted.1
theorem half0485_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0485Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0485Rows = true := half0485_accepted.2.1
theorem half0485_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0485Geometry half0485 = true := half0485_accepted.2.2.1
theorem half0485_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0485Geometry = true := half0485_accepted.2.2.2.1
theorem half0485_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0485 = true := half0485_accepted.2.2.2.2
theorem half0485_source_rows : half0485Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0485Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0485_source_check

private theorem half0486_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0486, half0486Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0486_check : half0486.check = true := half0486_accepted.1
theorem half0486_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0486Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0486Rows = true := half0486_accepted.2.1
theorem half0486_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0486Geometry half0486 = true := half0486_accepted.2.2.1
theorem half0486_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0486Geometry = true := half0486_accepted.2.2.2.1
theorem half0486_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0486 = true := half0486_accepted.2.2.2.2
theorem half0486_source_rows : half0486Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0486Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0486_source_check

private theorem half0487_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0487, half0487Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0487_check : half0487.check = true := half0487_accepted.1
theorem half0487_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0487Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0487Rows = true := half0487_accepted.2.1
theorem half0487_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0487Geometry half0487 = true := half0487_accepted.2.2.1
theorem half0487_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0487Geometry = true := half0487_accepted.2.2.2.1
theorem half0487_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0487 = true := half0487_accepted.2.2.2.2
theorem half0487_source_rows : half0487Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0487Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0487_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0472_check, half0473_check, half0474_check, half0475_check, half0476_check, half0477_check, half0478_check, half0479_check, half0480_check,
    half0481_check, half0482_check, half0483_check, half0484_check, half0485_check, half0486_check, half0487_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block028
