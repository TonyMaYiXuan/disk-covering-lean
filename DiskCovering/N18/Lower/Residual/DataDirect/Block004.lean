module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block015
public import DiskCovering.N18.Lower.Residual.DataForce.Block016
public import DiskCovering.N18.Lower.Residual.DataForce.Block017
public import DiskCovering.N18.Lower.Residual.DataForce.Block018
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block015
meta import DiskCovering.N18.Lower.Residual.DataForce.Block016
meta import DiskCovering.N18.Lower.Residual.DataForce.Block017
meta import DiskCovering.N18.Lower.Residual.DataForce.Block018

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData015 forceData016 forceData017 forceData018)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData004Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨45231, r"00C1&00QB!2L%KIMiLAO0D=OD4*&/.ZW-@cyz9TczrORo-eUNQ-)i^o=el(4,,;twj]I1uEO+wd!E;W!FPA&Q!pVcYylojfca4RUXL#E*ICqW1L/33i0sBt/]A=0f:+qi8PM?Yi,3FA*3E%)OcJsVwIHqxdV*zyN,VnQ;h5ZCV;.N--Ti!%2UEXMzo-$^y,sSu+!+Y!Sl+aF_-4Ym9CX:8w07gtfF5;B+gbHa8daxHx7xWYhyr5meqggOn](^fv:+hb~PM?Meod_fFoNr(*,TJ@cdi(F*[@7,gKZ7hU2fksbO/R[@[TQ5Z(2,4q#@j@,+CT]zE_aRKgS:6v5-#guCy*CnAiH=X3$TLBdk8GTC]u9+wSc-G1)0wA7fwtORHpJ!V*zyNW)hpDVl]X]LEnrQrXZ6?cH)o/Sf:Gjs]wTA1ZF?45zrS,+~]1V-J2:=3T*d]V)n1m]fpmUV5cH.djWLlLYqC~a_XD07fyysF5WjVg6,uKZXH^7igXYc=E1-oH5Ym^)#kum)#[O9hRSvXHn17aXE[al5jJMPPKQc&9s6*PVhObrV#tJgV$^;Z4-1nUHQ+Oy#n7Y_CIdOhQ@zDKgVJ.9OCXQkbOP*!ATGiroe&iEE_vlZ2($9wCqyMa2(8#KVFen:KwY#(IwC3bT^U8g5JqLdPKe5W=8$3p)(^z6-&)h_5J8O^vqXnx5!iut*hF^;+rqiu::rF6m%hH[Pvq(Q0[1WuMu46G0@-NX(J4:=#[Xf~ge~ejLhc~H@:Xk^PvSlGiHd.I=BkNXV+*(h%7PFVuoq5/RgT&g;9?T8@ixt%E8ky/s4]f?0e0x1yMRvsK::C!bm*k04WoAfObfGAely,b)A,MQqN1TmJOBmT*uw4svY~@poCVXOOU!qLyic15U^pIE::j22pRjxD78MRo,~cY&#uso2l=K5.-4YmOaZ^i2Uko8];.N-.UEV_4W+]6hZ5n@VhzqeGr$xm;0;jxJbfv$V.wXcaxC?I6&/+SLQDP3P0@o9#/7DckBRvUk(TP!l#[Xf~6D$bHWK;K~wSc-GrCgrzM+hS]3#Ue9nC__n-JFZ4Got_;G%7qo*T7vm*qo.$l&s~5y~Yc$l7jCL7feAWVQIM@N]^p2a2HOEbu.N.5JqWBPK_C=1/]d+azq$m:dq4;8.iv/p5W=8X^rH1M+HfUt+*p61lo!SWI,7*N^X:6uoq5@T-UN~(;J/8,9KyvW;z0IuKt7sY6JOu,?Y9Sd,W.$EKncFz;~fxC;oe?BZNuoaSqne6zJ=!K*75MEFhy.2n)7[r$:cMD)QJ1gAL;B.5-[M5Iu~hIu#0Tgm~c+IoS~_:7Sr7*S=~BQzYs70[1Z1Mu46G0@-LF(eYD4Le2u^1:CHU-AgyRepJ_@fB;I67+t@8RN#QSfVy-mhy@rsW=K+dROy)DfVy-o8K5lFg6~Q/bc9s!(X)WMyGE*(g6$e0.Ko4c:Czcf6,KrKmz?3Q24cmT$.iTIAiGuw7jT0N7%b7K0@/h@jKUXoB9%fQG~ivGTJ*vTjwXR[LIUilyHYt+&+i,H0K*8,#6)J_+lYwGbH9,V9aupIU4$5D*ms36K)VP!xI,;^y[%99diU4fDvX?!0A0FBc+e2Q7h/:~(]15UkU(98T]/oCb!c6]b^AZyk7obD,aYmA%B3ey02gkOnluFP5Eo(*PLm3z,Z$@U3%Qh=.h^;pKa%&;PAZ(8T).sAWS=I=0d&Yllgg+W=BkNX5t/jvsSp/p7fzH4DH-~Ak%TSbHY&~%/+P,!?P?,gp#gRxbm:H=Kv_Z?1/.iMU4#]3u;JR/bm:T];Bjm]%B&ayp9R]KKOzgac,TN)x0GqS2rSAAg3KVhR*)^63#UqjyKftq/nJNibgETw(Y1iOAhQTv3$TUUs4mc[EnvGshzqc$r%J@F0;n8Ux?N:h.yZ/UxH@jwI_QcC5ix8dZk7tM1TX*:N/Du?tb@&IBQvFvG/lEj.q#I$BQt]SU_#;;mWs0#H*gnDT]Rba5YuG9PL^5F7klt?!V0yNBdahjR,yvz0@oD::@KmC&Lc30f,@hybh/frA%Ft!IT@KQ0@:tQ(*aiE]LT=XksQxGcgCc5]2,GV;M_%BPkj9W.vsQJO1LLa02gkU,ZTU,RZm=Bh?vrA00DOCyQ4r)p#gRvbm=$%*[t2_K)Q[l[_YgD@t)7y;43VkUAkl]&/bG@U5GB^Wh(GMT).sAp-f+U,i/Y!Mas]G:6oj~PXGaSAiJYLee:Ht.N.bHGcx_Ee/XtH=73[?[9gm&&UDUI0&%~9d.W;RHS6!qzwbJKfc?[q?Pc%Q]a@Q.ljrl?@e_+00(bxn=dkYw?.fkYC1HXL*bL[QY?OaNXTk-4LGWL/]Rh6kQCNiO00QmPi$-K+q5^we:C-(Qd&1rVUCSRDMev[.]TIH!VOYfJ00QmPcSeAo-sWeJ:C.UgxyJSa6@7X!0507(?k=m,.z$d9I18suD6IVpUS@lOpk2!z%uEADfmuQb@5$hC8Y__wv~GyaAYH==oj8=27WLpRyv4uBVm:fgvjj+61/FV=5tEJl(vH;h-7,/8oaxN0jN?L&3eOw@p9R]TKOzgac,KH(x0I~g7jG&Hb[V*FVFj2$O3)yW=E1-.1vB0=bOqBPI(92W/,I$s5LtvSb_a/n1/.vWU4_jHcPmIhYrtJPff.k%Ok=Sq)jD[90Jl8B!X!2nqpJ[uT7pNs0[1eu#(-(ZGiiL/?j4?mzks=QA$*;kYY7K(MrTiDFpHgdHu0u97jGz~b[V*V-RTpMKwXH8I(#c!XxzYE0d&,Ln)nab1GS%DI(-i(/,a;u0d(ZMWJN8PT];a%;:O1O7id&Muw9]41/vbPr_DOhX1oQ]G!dBrMrFWVpbFa%n/ltnpmk&g2UhT1:IAL9qkjm=@gOGm%L42oMYx(5GpHiB1/IW?-TaxG,0BRiK?4CR%pj],hzqoc/TL/j3#a%l0tn2Qz0=gOfQA4IE!-OoIb0$p8]oTCv_l6ur++#Nz;gx^DI3U)k%SRsLhgk?Xi*oqVcJj?&e@6]L:0se,~cY&7j$R^#vm=lE_cY[/e%#/v3[kFp8ETzaucWS3%5~48UlC#3$X:/QDt(73wR5s!dqGIzTxZN:HCMi)L~r2o&W-vL3c)gT-c,k0@oIgsMkjJ]][I^:+N2,PM=[V,A5JB3E%)O#20jEmC@(CU=o0UcBi~8]Ds[p:+askPM?Db,AEPG3E%)O#20jEmDV6GU=o0V!gX]k,KmIM8i98=3$Y+/Qbl$M%~%VkCPJD5c8ErF3#U;L7iSyT!Vavk:C~ZJfp1-]Jn4^8sa=hD]sQULBnZjISAd8U@%78f[4C-a#.BwG(3gIDmEs@bU=o0YrKh_Ybb]:DC3y%&7z;LUFooS47H1+0;hwC,1/.wCyccLy0[3.1:S(Vqp:G6aq-oL0K;UA),0Ezv0d)HX)I#r.89JORP(?ORGYBZu!UFB0:D1^7A_d_3BQZU!%YeFO749I6-JckqYbYYOkr]+XuYnCV0@?I1SwOeHh1;*ke25FQg6&iVq6=TdyvQ!mr+E+xDn=*92.qp&]U?hJr_UosR3&]AcmNBx2+bM,eTWOO3#U];uKf#G=vIkegJVse;bR7yfSv#X/;D[:x?+lb1yHYmX@G:T=p#i@x?+rdpe)sZ;;N/$Ojr1Vy!bBF:G/:]d&a5)fE9]H3#U_&fK;j!q6=TW!w4;Xaf0k1F3@YG-JZSoF7TIqRRw?E3s=IthM9%E2qQEnXH@ME1,)1ov;qp^MS+M5GlK0?7H%X9;:@uQ(uRG^;!,Z6ArqsJxndyOMROhC@BQaQ%LrY@@_QW$A_2K+U4#zno8mu?[fq)H!odmCtOe7mB9XU+7fk_*xUf.XYXNlXjSyX.1(?c/U64j$!FGip!vgK*:D75)fU],,E_RA2fnegGz5;mh*JL_!;qPR;0[27jF2V?i;53M/iD3c).?t)_rlYe$SV,s#fVy:LX_0jSyAWN(L3Z+hEQ0Oju&EuqWrYX_01LNPy&3]^p.!eTRs!kO/NiFpSYaS8fp&FjyC90$s3Ru-b!/E=Cx8IE97v47jGbGSO_s7OAYGao)xlxpo&W-vfgyJQx?-9^hkq_C/9@ua8i1Ily2*vTh%VtqXSWg2qvF35[j35n!o*3@yam&%nMlr!ghpZo0d?2!7hw;=b[ZOi?sylUYXNlXg%k-)F3iII@?~oDa]+Yf(?1)=.3C&luYG:2#R/2-1/FkYQx/V?7hwzeF&&]yc0:[A0I?X4vjKGL1ZF?4nJ?bk62*iOd.E020%&)QU=pyz0@:.0))8XjLgoVLg6t%3vLK9=AdJcjone+Rye(iZ=@;[:1([v1WsDbLk%it6cIyzaKu,VxXo1zET]?[qSS]+nBn8~#&asOd5nC[WWY8C6LDiE4y2mVV6TkpnU5rLx$Sia~TfrGRJXjle$A&./1:3BW;g2aiD6#TFw*hqPS5ZK:wgucFWsnjJO=i%NcvS@PyF%%oojnSm(p@^FHfW%X7HNBajKUJO2-jRgx?.XYF43ug-de%e46*^3!niKN;/_MInpqIyfB^/PV$h%?XBI^cU-tg+#uo4imPkRS0508U3or:@!pFAe7D?y4-EbJUs$Fz#5Cf[lXIdqbO$&Gzpz55O)]$i6mH,9agR4S,b*5QCC4d2Us~B6rs98w?fB;I77%adgSy2P4gl2WB3n01Owu[(,#g&N101LNTy&3]^2n(;bw@4;v0$2bG3$u&7TLqSgSO5#R=q)^(ATGo%,E5Xz3E%)OkRvo[;OR2ce&3CPgAL]vl;EHgP0*zGSRCMpiKyI5tYf/I$[?4CmS82]U=o0)!V9!*bdLxuv;&7Z2wm0,S%[qUfVy;Kh%V8qtf0F@*F7+TAd3ht(vS.L1/%6St.ubdg]%eBD;Bv!Znujw1n:YC2oahz)2-H&vuRuf$anIfl,P*Birzz3u,nGS8bNm=9sdrkd+YU^YEGZlE_d__r=Sp,;-0Y7AG#5lzQ0_a#OeKa:DL)%yGGUmn1ak83$y@lT!ov6&6o;Pa3eAToC.)t3#VMglx+(*Y3ZCOB-bsg:DM[DiN=Xn0@lpOVe((L]fEB4NoPdq&I0Mza%Pi8]ta4FAYIHt:![D[S+fCjWEXQle#@,Q)B7)duCmVwjeG?u3986.1:8m7kqf)ZB*+W5O~AVdhzqiyr(K1f;+cg.Gdd$V+F9?^w_85J:8YsDgR3;Ib/+C@(6fNLLNgj*:^*.,1:4C2Z[*iTKoA#U7jC/DGz9Pf7h)Y+ybD1PdT.v[)i~A*5MAhjPP^J(5t_d.RKylxi$fm/=J3F&JuwBE5Ep0$ZoJDx1n:YC7h=NAy$eMU7O+N6%=K~;v^:-$0e0)uyMRvs@AMNc:cCw(%-Q)sM)]ryI[/IgMQp)$W[JFgL[HkW+pmJs0XzT&1/z%9uaeS)v&.KB1:SrM:*%zxPXGaSFp.=O)jInvdw5&Hz[HbQO%Qcv7f!!RQ19jNNi9D*.46[]!VNVYEbNdh[ESfs)8AjTwBmIB0d(v5W)Q!(G6ony)5XAD1/FwsOTLY~FX9E6g:bus;d8FC5o!Yh)&l9+3aoQNU73RI,!c0j+j]%.ulvrQs6T_]]l~sxziK57MG?hiIoKI$$42G=xD4i@]pZbor_v)vV5O-(8(0gc3o?1jiwI/IBxed;g$68-poT4KIoL63fX8kFeyA~K[u+FL6Q_pyr(or),3vGi#hfhCA3giP-Ct)%7Oqa8U=o16fWVw;*hy-y#;Aui!m3i)za$9B6k5oG*;@us4*8%gf%D(80y8ha5D39GSNL84p8c&9t(0f=4Ci5G(C,=fXPYUM8Ch.;!q)?C%mvf1go(F:j!Xs9G@_zLrvY?AB[!d:iGt1MT[:k)5T=inPQ!~]P8V.&nEjwe8TI:b?4GvN%mvf1kP(xGI_j~?Xj#Br5LuSU1/vJp,bhDeAhReg46%aj!ZA(4F5QThXbIo^u=GN0BPU[,N$(3,1/*lYiI&DP,~cY&5*Kg=r(%V&1,)1c!AP8IvWV9+3#VeGFo;~#gl1w3%pfkx:Ya,g!V5NFfV&7;NEdVRws8.90e0+McYsd,fdO@gRP1230@?h#q(iHpUAq_A-1j;AKwXS3I~pyhcw52MyF8$K5Ork0ZpO/N1n:YC7h;-!#^vx@dvHchpu6M;76!1p:~yx#PXGaSb_+kuc(&mI@XK3=8Jhy?A1%B/zyMvlBwgSWPRI*z=8$3p,9I[^NG-@]Y%QJRBWA.A]BNNDPw~C/$V+i2H;S8=AhS]43$X(X.RD$zE_fAUq-zfIM+hv+DT3=u(4q?p-xjldc1By6EZu-*;1D2O2qQIur(_h;jSE,]FLWrwe-~WYpd%(BZlV-70@oW)hTF#Of8e[C[u.1J6Q_ter)0&uZ5vn%7j$aLLd7V;0[0-x**R^Fvu*.Es5+*AZvqI+0@oX7VL8Ii!ZSv)VRur0c2Zl&(X)WM$-Qp(fV(?hc2rx;=vnfo?4LudwwMLkATG%Eot2jM3pC&?$[%G@g70[Pc34~BaJzuI8O-H9mX[V.?.XZY#FoewSuk0/g6ts6zX)_93#VnpBPR:k-v+n-:DhU2!$Qsih20A@Z!q;-5Ltv523Wy%fEbM7F3!wLGu]=k1/Awb5e43CcI;QwKu,Vx2!sivT]^,@kS*/N!tOzL-KV5#9aFPXakquMTm]pQxIqV20e0,z8Gug!Q2_,@bnM);K)1UA3%Luvh7h~!7jDiAxCHP35Eo+$+RlrI3pSet:7Rcpg,~6*h)2kGOT)a@R~iod,NuZO3-T$RR.pj55(~IOULpl^zMJ?i%J.juE+Cyhz+F2#gcoSn!#NOHDT3=EaH.QmUCV&FNPxQtx?]S6AS_~:3#NvfdR$Q[sern6X9zCQv4ZR&m^emQ@CQ?]pchO)aw9#Z#l;shI18s^4fAgcVJHiyx?]kC4)Cvlrr]9Tc@3Yp)AFFZw_n&%0[3x#;EtvZPXGaSfp;/oJ3%fuE$P5rvw;SzE.A(@0A0I6F5nZu(94h].uDgc+sK0Lgd?w$3ArNgo%olWB4TPZiKfW~znS$P:HcTF+97fzM$Q813#O).ch!Fw[QG~erO6Yg@zS0Kh2L))3$TU!h%V5k3ZT0_%$N(OhzqcYr)b5/0;jxJx?UkzAdJm[ouij1471;s:G]:dO^,BAQ2_-CbnPIyO[&H2j0MwExnTrm0d(yot3Bag3%8U5KwUp7F8g:;mk.^W7jDvvGz9Pf.@H~H1/F-$c::-;z[HaTnGjv)7jDxFxCHP35Eo+$ZqrMe1TX+byRh%Xu@va$cI[a5fJ*/YibgP5/L7_V1:3a(W&tb!QJ&nv/R?hA1:3a_jR8CW1/xk&wIb()3-,QlTgBc1GUvpq00rB%!tMb)/mZ7W1:3bkRsk#kL.QN$+qF]Y0W1Io9azC-q7WBi7jD&yGz9Pf/*SV8!FIKRl_m5NohWzn$USVIYXd3WG*A_u6*tb@A[400x[[l62X&EBcM$5r@/4-~:,ryAPM@#^ovfEg?etd62r$yS;Hb?@-v+SJujzevI)A0@cC/k7U)g_V3;Q/zU=n-h+TnD/M%Du9g3KXzv1me/jL=VDIDorwx?_)=PVuvV*5L)20d(PU)cX(C^5M*zfVzTouK]%J1ZF?4xo]UvQtCttYz5P]I6,!ejEvz6GkGAl1ZMK07hwdMc2[%pn7W^:a]+Yi3p5;!$pLm?msVIVU=o1sDlT*@,c%QFUA(9+4Y!4m!2xy=cI~LTKu,Vxw1Ib]T]~+oSS]+no(0@FF1SOhz[HwaU64g/R1uSayKOGK6TkpnAVz4/PTPyH,WKpiF3k(BL/l-/+qUxT0XzT&1/zyww*u?hd29vK2J#=g-S0M~LhFPlW7KzzvO#YMzcEy?eScf*$.zIB)3*_rM0VT,7,0pN7Xft0PTY&M8aD73Oc!V/g,~6g5t+euwGbC!7f#&EWCfdW0d(L,,AlF+7O)pi/uu2s)?bc.eW&h4vG1;!UAa1cfVy@.Dv]B(BPJlT0s[#d:D#$;fU^A@eyAfR[u?A3lc)P$r*8$?;Hbq%=0=6Y1:4G?U4#:4*,=ULlJ0~B+y&FOL#wxiW/sXs/)185s]wTF3PwP-Ij_CxvhM?V+y&FOXbZE2yU@u50d(!~R,2(~Ojto;$@uxbV7mw[MsR~HZ:8T1cmNBx6pb1J+wphg!rlnU+2X+4f,=!scK%)fCx8IEyBJ,,0A2[y+k!H81ZN-yUG-@Ca3$dgcmNBxv4z^MMd64GxFaWU%,9!a8F+#S00QmYBJTj6cL,i7Z!Lhj=@s_Y]&BF4UD2Sf5F5CdFu/QUx@1g*1ktyE93ZnQ3$!b#I4-nlUO3=*fVy[K%O23RGzHnhUO.DZfVy[M%O26SGzHnlUPyqugQ^BBMc+R)#h=2up#gSO%.d$,yWVdIHUjCWURZ+ffVy[SN^DgDP39o8f(6]e;c7--fSv#XX#(#;GItnWHt=HCfp&4SoFI(LF5SkLa0%c5ATGuiwZ^8p7Hu]Q9X^e4DH#Zz-ZW(_!V+;wMH;4Y,,,p;q9w-k5WBe9EDn3/ABlIxzQ4Km1nK@g:D+mGt47uWC.~?ecOYJg(XoKKAhQTvMsS7P!jLY^GbRG*LIvC+:D,BWfU]NtE_RI/k$PjGwgTzg3uHUOxnUiIyHLc*CSIU[t$=0BMu-xaBPQX0C^-:_sern7vj]HHu!zhc7jG~N(,6y$6KQA#!Uf!j:D-M$0JAm%d&&-2#2923*CPRR7f$7iF3uLPT)l$8TLE.Lm?VG)9iVk!.iU0kPs)Pr,W3oR3%F1wxq^jYJOBmT3Pz0q;qt29-bR13Vi.Cr;U#Xe3%7Gc8UlC#dxQnu0@oh=oPlpvpk161+~Iqpo&W-v0e41#cRF72Zz+JfF5W~JfL*+ZG_uB-uCO![sF+*Pg6.Rzh/D!E@r;X/1/G3WXSa:4Yz5PVe^zq~)BW##x$?i4jf=4-1(,tap/_xAc7-$~VG*0b3*itKuoq6~Mq~w/n*nstFNi=Iz+F3[Y/;MOEF,Xi.85GP-~)fN7f$Gl1//-R+%M;S.Sztd7f$HQ1//+*8H5&L.?gsQ6LJFWEdaV/yOBukq%V]_X24xLLDirZ41([=pe~q$?9U~U3#W9Y7iSAtOkX)*t$=0B0+F8Zl;B@&=VX1PjKYC7)0fa7,~cY&UG!)Pbp[a03m79OpezaR)ItT:F5T3ZXbIo^??g~I3#WBOas^Cufp%y]*dZCsF5T6aXbIo^@K.,z3#WC3g6#?Jq6=Sr%P20-Ym2,fiXgk3A$MWlgRp^@b*1+S]MZYp!V0j30@m@Y*B9PiGhmFJxGusBG7*[/i=kum@y[wpMt61PrUDoMUx/s+0[GTV(4ZxNfV(p9cVb@VC4d6&/4dX!yWQCrC.$NyFvKFXpn$s&yLV.?z$JhHP1~3(sDQf*t9NK$z$JhKm+WX/0509y3or:@;m%6_8J*h~jPz^[2AXlI0x8-WXLjZM3#V8]B70ppsolYUyF%6ub!Q5oLIUjYx!uWs0@oNZ*n%=o;]]/xpe29-;,/UPc3.G)fCBG#I4,~;U+97_0[GTt(4ZxNK*JEZf5HOn0[1,DvjCO/u=[([#s7#406MpKh1:#I00/Jg3%7UX%mP:d#20ab7y/+JHVd[jgsxA1$b$]!H.1P#h#b%imos$SL3TosAV,GHbngVfJ:zcy7i9~:1cjvRPVkHax-AhZ#1:%,U6(Hmz[J:XcZOgfEZ2a#AZF:H2+d%,,XVaZ!oC9OgbZXm7jt2I5$$u7JH-:.INQKo0m/b)1/GA?Lhg,x)eE]b3judH)4X#60cN_fnb2L$g91bmTm]p,G(mQa7,0q4d2qXgcJd*2F$7rwc9ei!2r$A0U]HX&fVy]*J+^.,&49XT7#1N&-4YozZWi/wF3ub7V1*,Cx@6dfc5t@Vh6a/Y@zS0biwkcG.w17y+sK0L3%8X8r1tQ#93YIsF5TvsXbIo^2atg=BPV&rl.x~T3$qZz&oDr&zyMvlBrf0+PV[I:3wrQI;9hzlFkO,Y!66I20@?WdUIBFPgmrD.Fib*[0A0J&F5nZuP(WRbT^3k-3pSO&(uaQ]=+BL2y9VSl09Xa*x,?3B19uk,@_E;^*Z4m3oj:6BJJv8%I9kA6(qQhT+W~aYU*h_kbpMOr;@9xR.8uLYXGT3e3:Od/uoq7DVGFu8AsvJk+7!Wd7id)lFfQI~o$Qz_3pQXb:A-N07&0mXU=o2QqNDUILa6M_h5R9RL@my~:E79c[$onBG6L*s0y1I;dxi~=8rTb[3owH1y9r3b0e15MT[:e%m0)CmFmOP,z+F4t)u0w/g70_jE^[N1=q;pa.?t*7NCnx#o$r[Dv=BpQK.dV;g6twYl;B@$=UjcHUBZm?=EATI,~cY&I.#mBd;pYO3s=s3g[qj[LQVzQF5U4Ma0%c5W)Tt:SPQ3ooNEQWq-tU-e1-K,t(X?Qa0]]s5(.Jc3%7ix8UlC#gro;~2+7^u0?7pgHU,(DVK9O,fVy^kL:F%=%8fRDJI0VKS%eyDDU(;sE?z^v-+VGLukwBeI)BOUchX=wU)zAX3;Q/z-4Ya1,%*7EM&1JHg6#xnstdF!ytppVFr-8zz+F4*8ITrjL.Q4.JM1v1/vu&Cd!a:0;[ughG-0Fvei!s3&F[/CVOctVfVy^usT.L[pRNMwzQ57.gz5iB:ECgMcShC%=Pf/Cm=dRdEDO29VQ7H6fVy^ysh_*[f,?D:ci:=gaIt]8ajcJO7mNZj3#Wc2@NN-dBPR-T.Y9oot$=0Bvj]HH*!HF%q-:,AVjwQcE_i+9a0=hGx=Zq,AiK$co%$GLoGxH4hGc+U0@oqWJ*mRRP+h#T1/vAmcZ3-Z@At.4zyMvlb!gBN]meBW7O+N6Kzmc(*klW]UAy/&-1j;AOgAJhuoq7L/++B*9pO^hs$vy&B9X^0o&6YaBR1eJnTRaHfV(OYclKe(EZKrG?6sw)zDO5y=WY[C00DOI#iKw?]V;o/TfrGSG)6mkMrOdf^I9oPn]XFS-B]mLJrMzP7jFOzm-~;u5Eo++PXJ6l;d7l+GtbC?(hGT#iA[sC]9XG9*ZRL3oj:aLJOVKMc-3KWFoMlTXfDJIVgP_6fVy_FDW/i48f+l5(54HqyF!RABZ$o4:EI!VfU^Z23$h5zgdmL8:Yf6aK%33r$P2fbz[F/23$mSDfW]$+3)l-%3$m1rh#,vKE_jFJX^yfi,v_(qL3Z,x7hwgM,VkMsAjDCH00DOJ)uTX92]9Of;!a9.L3fZX7ka^(z@Ss/&8ES2r]Btgh^Uv52xc~.#!:(X/8U*N4*XH3jFBz+h/_dRzL5qSoHRJ+.X!NKul9aNI)B-kco.;q(XW8IAj;c-oGXItBQoGFk]~X?E_jP%L%b@s1]grLzl0TIoC~vHJP.J[Xx6_85Ltv5JO-sA%z.@Q#Ig[B0d(+05M85FI/De*,b=!@AbUVA($EX01/$O_!6Op]g?UH$1(,$dbkrDO3]58iuoq7SceCCVAiH=H.w17y%(x4usfojgHUjD3y&Ax;V2qoE-IWD2Z$.?#oC56uyehz57jT+w0t,s"⟩

def directData004Forces : Array RawForce := forceData015 ++ forceData016 ++ forceData017 ++ forceData018

def directData004Force (i : Nat) : Option RawForce :=
  if i < 2625 then none else directData004Forces[i - 2625]?

def directData004 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData004Force (decodeDirects directData004Payload)

theorem directData004_check : directBlockCheck directData004 480 = true := by native_decide

opaque checkedDirect004 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData004 directData004_check

def records004 : List (Nat × DirectRecord) := checkedDirect004.rows.toList

theorem records004_check : records004.all (fun p => p.2.check) = true :=
  by simpa only [records004, Array.all_toList] using checkedDirect004.checked

theorem records004_length : records004.length = 480 :=
  by simpa only [records004, Array.length_toList] using checkedDirect004.count

def direct02572 : DirectRecord := (checkedDirect004.get ⟨0, by decide⟩).2
theorem direct02572_check : direct02572.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨0, by decide⟩

def direct02573 : DirectRecord := (checkedDirect004.get ⟨1, by decide⟩).2
theorem direct02573_check : direct02573.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨1, by decide⟩

def direct02574 : DirectRecord := (checkedDirect004.get ⟨2, by decide⟩).2
theorem direct02574_check : direct02574.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨2, by decide⟩

def direct02575 : DirectRecord := (checkedDirect004.get ⟨3, by decide⟩).2
theorem direct02575_check : direct02575.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨3, by decide⟩

def direct02576 : DirectRecord := (checkedDirect004.get ⟨4, by decide⟩).2
theorem direct02576_check : direct02576.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨4, by decide⟩

def direct02577 : DirectRecord := (checkedDirect004.get ⟨5, by decide⟩).2
theorem direct02577_check : direct02577.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨5, by decide⟩

def direct02578 : DirectRecord := (checkedDirect004.get ⟨6, by decide⟩).2
theorem direct02578_check : direct02578.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨6, by decide⟩

def direct02579 : DirectRecord := (checkedDirect004.get ⟨7, by decide⟩).2
theorem direct02579_check : direct02579.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨7, by decide⟩

def direct02580 : DirectRecord := (checkedDirect004.get ⟨8, by decide⟩).2
theorem direct02580_check : direct02580.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨8, by decide⟩

def direct02581 : DirectRecord := (checkedDirect004.get ⟨9, by decide⟩).2
theorem direct02581_check : direct02581.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨9, by decide⟩

def direct02582 : DirectRecord := (checkedDirect004.get ⟨10, by decide⟩).2
theorem direct02582_check : direct02582.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨10, by decide⟩

def direct02583 : DirectRecord := (checkedDirect004.get ⟨11, by decide⟩).2
theorem direct02583_check : direct02583.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨11, by decide⟩

def direct02584 : DirectRecord := (checkedDirect004.get ⟨12, by decide⟩).2
theorem direct02584_check : direct02584.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨12, by decide⟩

def direct02585 : DirectRecord := (checkedDirect004.get ⟨13, by decide⟩).2
theorem direct02585_check : direct02585.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨13, by decide⟩

def direct02586 : DirectRecord := (checkedDirect004.get ⟨14, by decide⟩).2
theorem direct02586_check : direct02586.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨14, by decide⟩

def direct02587 : DirectRecord := (checkedDirect004.get ⟨15, by decide⟩).2
theorem direct02587_check : direct02587.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨15, by decide⟩

def direct02589 : DirectRecord := (checkedDirect004.get ⟨16, by decide⟩).2
theorem direct02589_check : direct02589.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨16, by decide⟩

def direct02590 : DirectRecord := (checkedDirect004.get ⟨17, by decide⟩).2
theorem direct02590_check : direct02590.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨17, by decide⟩

def direct02591 : DirectRecord := (checkedDirect004.get ⟨18, by decide⟩).2
theorem direct02591_check : direct02591.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨18, by decide⟩

def direct02592 : DirectRecord := (checkedDirect004.get ⟨19, by decide⟩).2
theorem direct02592_check : direct02592.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨19, by decide⟩

def direct02593 : DirectRecord := (checkedDirect004.get ⟨20, by decide⟩).2
theorem direct02593_check : direct02593.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨20, by decide⟩

def direct02594 : DirectRecord := (checkedDirect004.get ⟨21, by decide⟩).2
theorem direct02594_check : direct02594.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨21, by decide⟩

def direct02595 : DirectRecord := (checkedDirect004.get ⟨22, by decide⟩).2
theorem direct02595_check : direct02595.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨22, by decide⟩

def direct02596 : DirectRecord := (checkedDirect004.get ⟨23, by decide⟩).2
theorem direct02596_check : direct02596.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨23, by decide⟩

def direct02597 : DirectRecord := (checkedDirect004.get ⟨24, by decide⟩).2
theorem direct02597_check : direct02597.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨24, by decide⟩

def direct02598 : DirectRecord := (checkedDirect004.get ⟨25, by decide⟩).2
theorem direct02598_check : direct02598.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨25, by decide⟩

def direct02599 : DirectRecord := (checkedDirect004.get ⟨26, by decide⟩).2
theorem direct02599_check : direct02599.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨26, by decide⟩

def direct02600 : DirectRecord := (checkedDirect004.get ⟨27, by decide⟩).2
theorem direct02600_check : direct02600.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨27, by decide⟩

def direct02601 : DirectRecord := (checkedDirect004.get ⟨28, by decide⟩).2
theorem direct02601_check : direct02601.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨28, by decide⟩

def direct02602 : DirectRecord := (checkedDirect004.get ⟨29, by decide⟩).2
theorem direct02602_check : direct02602.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨29, by decide⟩

def direct02603 : DirectRecord := (checkedDirect004.get ⟨30, by decide⟩).2
theorem direct02603_check : direct02603.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨30, by decide⟩

def direct02604 : DirectRecord := (checkedDirect004.get ⟨31, by decide⟩).2
theorem direct02604_check : direct02604.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨31, by decide⟩

def direct02605 : DirectRecord := (checkedDirect004.get ⟨32, by decide⟩).2
theorem direct02605_check : direct02605.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨32, by decide⟩

def direct02606 : DirectRecord := (checkedDirect004.get ⟨33, by decide⟩).2
theorem direct02606_check : direct02606.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨33, by decide⟩

def direct02607 : DirectRecord := (checkedDirect004.get ⟨34, by decide⟩).2
theorem direct02607_check : direct02607.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨34, by decide⟩

def direct02608 : DirectRecord := (checkedDirect004.get ⟨35, by decide⟩).2
theorem direct02608_check : direct02608.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨35, by decide⟩

def direct02609 : DirectRecord := (checkedDirect004.get ⟨36, by decide⟩).2
theorem direct02609_check : direct02609.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨36, by decide⟩

def direct02610 : DirectRecord := (checkedDirect004.get ⟨37, by decide⟩).2
theorem direct02610_check : direct02610.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨37, by decide⟩

def direct02611 : DirectRecord := (checkedDirect004.get ⟨38, by decide⟩).2
theorem direct02611_check : direct02611.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨38, by decide⟩

def direct02612 : DirectRecord := (checkedDirect004.get ⟨39, by decide⟩).2
theorem direct02612_check : direct02612.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨39, by decide⟩

def direct02613 : DirectRecord := (checkedDirect004.get ⟨40, by decide⟩).2
theorem direct02613_check : direct02613.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨40, by decide⟩

def direct02614 : DirectRecord := (checkedDirect004.get ⟨41, by decide⟩).2
theorem direct02614_check : direct02614.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨41, by decide⟩

def direct02615 : DirectRecord := (checkedDirect004.get ⟨42, by decide⟩).2
theorem direct02615_check : direct02615.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨42, by decide⟩

def direct02616 : DirectRecord := (checkedDirect004.get ⟨43, by decide⟩).2
theorem direct02616_check : direct02616.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨43, by decide⟩

def direct02617 : DirectRecord := (checkedDirect004.get ⟨44, by decide⟩).2
theorem direct02617_check : direct02617.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨44, by decide⟩

def direct02618 : DirectRecord := (checkedDirect004.get ⟨45, by decide⟩).2
theorem direct02618_check : direct02618.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨45, by decide⟩

def direct02619 : DirectRecord := (checkedDirect004.get ⟨46, by decide⟩).2
theorem direct02619_check : direct02619.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨46, by decide⟩

def direct02620 : DirectRecord := (checkedDirect004.get ⟨47, by decide⟩).2
theorem direct02620_check : direct02620.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨47, by decide⟩

def direct02621 : DirectRecord := (checkedDirect004.get ⟨48, by decide⟩).2
theorem direct02621_check : direct02621.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨48, by decide⟩

def direct02622 : DirectRecord := (checkedDirect004.get ⟨49, by decide⟩).2
theorem direct02622_check : direct02622.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨49, by decide⟩

def direct02623 : DirectRecord := (checkedDirect004.get ⟨50, by decide⟩).2
theorem direct02623_check : direct02623.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨50, by decide⟩

def direct02624 : DirectRecord := (checkedDirect004.get ⟨51, by decide⟩).2
theorem direct02624_check : direct02624.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨51, by decide⟩

def direct02625 : DirectRecord := (checkedDirect004.get ⟨52, by decide⟩).2
theorem direct02625_check : direct02625.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨52, by decide⟩

def direct02626 : DirectRecord := (checkedDirect004.get ⟨53, by decide⟩).2
theorem direct02626_check : direct02626.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨53, by decide⟩

def direct02627 : DirectRecord := (checkedDirect004.get ⟨54, by decide⟩).2
theorem direct02627_check : direct02627.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨54, by decide⟩

def direct02628 : DirectRecord := (checkedDirect004.get ⟨55, by decide⟩).2
theorem direct02628_check : direct02628.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨55, by decide⟩

def direct02629 : DirectRecord := (checkedDirect004.get ⟨56, by decide⟩).2
theorem direct02629_check : direct02629.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨56, by decide⟩

def direct02631 : DirectRecord := (checkedDirect004.get ⟨57, by decide⟩).2
theorem direct02631_check : direct02631.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨57, by decide⟩

def direct02632 : DirectRecord := (checkedDirect004.get ⟨58, by decide⟩).2
theorem direct02632_check : direct02632.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨58, by decide⟩

def direct02634 : DirectRecord := (checkedDirect004.get ⟨59, by decide⟩).2
theorem direct02634_check : direct02634.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨59, by decide⟩

def direct02635 : DirectRecord := (checkedDirect004.get ⟨60, by decide⟩).2
theorem direct02635_check : direct02635.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨60, by decide⟩

def direct02636 : DirectRecord := (checkedDirect004.get ⟨61, by decide⟩).2
theorem direct02636_check : direct02636.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨61, by decide⟩

def direct02638 : DirectRecord := (checkedDirect004.get ⟨62, by decide⟩).2
theorem direct02638_check : direct02638.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨62, by decide⟩

def direct02639 : DirectRecord := (checkedDirect004.get ⟨63, by decide⟩).2
theorem direct02639_check : direct02639.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨63, by decide⟩

def direct02640 : DirectRecord := (checkedDirect004.get ⟨64, by decide⟩).2
theorem direct02640_check : direct02640.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨64, by decide⟩

def direct02641 : DirectRecord := (checkedDirect004.get ⟨65, by decide⟩).2
theorem direct02641_check : direct02641.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨65, by decide⟩

def direct02642 : DirectRecord := (checkedDirect004.get ⟨66, by decide⟩).2
theorem direct02642_check : direct02642.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨66, by decide⟩

def direct02643 : DirectRecord := (checkedDirect004.get ⟨67, by decide⟩).2
theorem direct02643_check : direct02643.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨67, by decide⟩

def direct02644 : DirectRecord := (checkedDirect004.get ⟨68, by decide⟩).2
theorem direct02644_check : direct02644.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨68, by decide⟩

def direct02645 : DirectRecord := (checkedDirect004.get ⟨69, by decide⟩).2
theorem direct02645_check : direct02645.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨69, by decide⟩

def direct02646 : DirectRecord := (checkedDirect004.get ⟨70, by decide⟩).2
theorem direct02646_check : direct02646.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨70, by decide⟩

def direct02647 : DirectRecord := (checkedDirect004.get ⟨71, by decide⟩).2
theorem direct02647_check : direct02647.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨71, by decide⟩

def direct02648 : DirectRecord := (checkedDirect004.get ⟨72, by decide⟩).2
theorem direct02648_check : direct02648.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨72, by decide⟩

def direct02649 : DirectRecord := (checkedDirect004.get ⟨73, by decide⟩).2
theorem direct02649_check : direct02649.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨73, by decide⟩

def direct02650 : DirectRecord := (checkedDirect004.get ⟨74, by decide⟩).2
theorem direct02650_check : direct02650.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨74, by decide⟩

def direct02651 : DirectRecord := (checkedDirect004.get ⟨75, by decide⟩).2
theorem direct02651_check : direct02651.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨75, by decide⟩

def direct02652 : DirectRecord := (checkedDirect004.get ⟨76, by decide⟩).2
theorem direct02652_check : direct02652.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨76, by decide⟩

def direct02653 : DirectRecord := (checkedDirect004.get ⟨77, by decide⟩).2
theorem direct02653_check : direct02653.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨77, by decide⟩

def direct02656 : DirectRecord := (checkedDirect004.get ⟨78, by decide⟩).2
theorem direct02656_check : direct02656.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨78, by decide⟩

def direct02657 : DirectRecord := (checkedDirect004.get ⟨79, by decide⟩).2
theorem direct02657_check : direct02657.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨79, by decide⟩

def direct02658 : DirectRecord := (checkedDirect004.get ⟨80, by decide⟩).2
theorem direct02658_check : direct02658.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨80, by decide⟩

def direct02659 : DirectRecord := (checkedDirect004.get ⟨81, by decide⟩).2
theorem direct02659_check : direct02659.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨81, by decide⟩

def direct02660 : DirectRecord := (checkedDirect004.get ⟨82, by decide⟩).2
theorem direct02660_check : direct02660.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨82, by decide⟩

def direct02661 : DirectRecord := (checkedDirect004.get ⟨83, by decide⟩).2
theorem direct02661_check : direct02661.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨83, by decide⟩

def direct02662 : DirectRecord := (checkedDirect004.get ⟨84, by decide⟩).2
theorem direct02662_check : direct02662.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨84, by decide⟩

def direct02663 : DirectRecord := (checkedDirect004.get ⟨85, by decide⟩).2
theorem direct02663_check : direct02663.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨85, by decide⟩

def direct02664 : DirectRecord := (checkedDirect004.get ⟨86, by decide⟩).2
theorem direct02664_check : direct02664.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨86, by decide⟩

def direct02665 : DirectRecord := (checkedDirect004.get ⟨87, by decide⟩).2
theorem direct02665_check : direct02665.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨87, by decide⟩

def direct02666 : DirectRecord := (checkedDirect004.get ⟨88, by decide⟩).2
theorem direct02666_check : direct02666.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨88, by decide⟩

def direct02667 : DirectRecord := (checkedDirect004.get ⟨89, by decide⟩).2
theorem direct02667_check : direct02667.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨89, by decide⟩

def direct02668 : DirectRecord := (checkedDirect004.get ⟨90, by decide⟩).2
theorem direct02668_check : direct02668.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨90, by decide⟩

def direct02669 : DirectRecord := (checkedDirect004.get ⟨91, by decide⟩).2
theorem direct02669_check : direct02669.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨91, by decide⟩

def direct02670 : DirectRecord := (checkedDirect004.get ⟨92, by decide⟩).2
theorem direct02670_check : direct02670.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨92, by decide⟩

def direct02671 : DirectRecord := (checkedDirect004.get ⟨93, by decide⟩).2
theorem direct02671_check : direct02671.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨93, by decide⟩

def direct02672 : DirectRecord := (checkedDirect004.get ⟨94, by decide⟩).2
theorem direct02672_check : direct02672.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨94, by decide⟩

def direct02673 : DirectRecord := (checkedDirect004.get ⟨95, by decide⟩).2
theorem direct02673_check : direct02673.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨95, by decide⟩

def direct02674 : DirectRecord := (checkedDirect004.get ⟨96, by decide⟩).2
theorem direct02674_check : direct02674.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨96, by decide⟩

def direct02675 : DirectRecord := (checkedDirect004.get ⟨97, by decide⟩).2
theorem direct02675_check : direct02675.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨97, by decide⟩

def direct02676 : DirectRecord := (checkedDirect004.get ⟨98, by decide⟩).2
theorem direct02676_check : direct02676.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨98, by decide⟩

def direct02677 : DirectRecord := (checkedDirect004.get ⟨99, by decide⟩).2
theorem direct02677_check : direct02677.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨99, by decide⟩

def direct02678 : DirectRecord := (checkedDirect004.get ⟨100, by decide⟩).2
theorem direct02678_check : direct02678.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨100, by decide⟩

def direct02679 : DirectRecord := (checkedDirect004.get ⟨101, by decide⟩).2
theorem direct02679_check : direct02679.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨101, by decide⟩

def direct02680 : DirectRecord := (checkedDirect004.get ⟨102, by decide⟩).2
theorem direct02680_check : direct02680.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨102, by decide⟩

def direct02681 : DirectRecord := (checkedDirect004.get ⟨103, by decide⟩).2
theorem direct02681_check : direct02681.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨103, by decide⟩

def direct02682 : DirectRecord := (checkedDirect004.get ⟨104, by decide⟩).2
theorem direct02682_check : direct02682.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨104, by decide⟩

def direct02683 : DirectRecord := (checkedDirect004.get ⟨105, by decide⟩).2
theorem direct02683_check : direct02683.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨105, by decide⟩

def direct02684 : DirectRecord := (checkedDirect004.get ⟨106, by decide⟩).2
theorem direct02684_check : direct02684.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨106, by decide⟩

def direct02685 : DirectRecord := (checkedDirect004.get ⟨107, by decide⟩).2
theorem direct02685_check : direct02685.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨107, by decide⟩

def direct02686 : DirectRecord := (checkedDirect004.get ⟨108, by decide⟩).2
theorem direct02686_check : direct02686.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨108, by decide⟩

def direct02687 : DirectRecord := (checkedDirect004.get ⟨109, by decide⟩).2
theorem direct02687_check : direct02687.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨109, by decide⟩

def direct02688 : DirectRecord := (checkedDirect004.get ⟨110, by decide⟩).2
theorem direct02688_check : direct02688.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨110, by decide⟩

def direct02689 : DirectRecord := (checkedDirect004.get ⟨111, by decide⟩).2
theorem direct02689_check : direct02689.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨111, by decide⟩

def direct02690 : DirectRecord := (checkedDirect004.get ⟨112, by decide⟩).2
theorem direct02690_check : direct02690.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨112, by decide⟩

def direct02691 : DirectRecord := (checkedDirect004.get ⟨113, by decide⟩).2
theorem direct02691_check : direct02691.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨113, by decide⟩

def direct02692 : DirectRecord := (checkedDirect004.get ⟨114, by decide⟩).2
theorem direct02692_check : direct02692.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨114, by decide⟩

def direct02693 : DirectRecord := (checkedDirect004.get ⟨115, by decide⟩).2
theorem direct02693_check : direct02693.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨115, by decide⟩

def direct02695 : DirectRecord := (checkedDirect004.get ⟨116, by decide⟩).2
theorem direct02695_check : direct02695.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨116, by decide⟩

def direct02696 : DirectRecord := (checkedDirect004.get ⟨117, by decide⟩).2
theorem direct02696_check : direct02696.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨117, by decide⟩

def direct02697 : DirectRecord := (checkedDirect004.get ⟨118, by decide⟩).2
theorem direct02697_check : direct02697.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨118, by decide⟩

def direct02698 : DirectRecord := (checkedDirect004.get ⟨119, by decide⟩).2
theorem direct02698_check : direct02698.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨119, by decide⟩

def direct02699 : DirectRecord := (checkedDirect004.get ⟨120, by decide⟩).2
theorem direct02699_check : direct02699.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨120, by decide⟩

def direct02700 : DirectRecord := (checkedDirect004.get ⟨121, by decide⟩).2
theorem direct02700_check : direct02700.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨121, by decide⟩

def direct02701 : DirectRecord := (checkedDirect004.get ⟨122, by decide⟩).2
theorem direct02701_check : direct02701.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨122, by decide⟩

def direct02702 : DirectRecord := (checkedDirect004.get ⟨123, by decide⟩).2
theorem direct02702_check : direct02702.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨123, by decide⟩

def direct02703 : DirectRecord := (checkedDirect004.get ⟨124, by decide⟩).2
theorem direct02703_check : direct02703.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨124, by decide⟩

def direct02704 : DirectRecord := (checkedDirect004.get ⟨125, by decide⟩).2
theorem direct02704_check : direct02704.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨125, by decide⟩

def direct02705 : DirectRecord := (checkedDirect004.get ⟨126, by decide⟩).2
theorem direct02705_check : direct02705.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨126, by decide⟩

def direct02706 : DirectRecord := (checkedDirect004.get ⟨127, by decide⟩).2
theorem direct02706_check : direct02706.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨127, by decide⟩

def direct02707 : DirectRecord := (checkedDirect004.get ⟨128, by decide⟩).2
theorem direct02707_check : direct02707.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨128, by decide⟩

def direct02708 : DirectRecord := (checkedDirect004.get ⟨129, by decide⟩).2
theorem direct02708_check : direct02708.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨129, by decide⟩

def direct02709 : DirectRecord := (checkedDirect004.get ⟨130, by decide⟩).2
theorem direct02709_check : direct02709.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨130, by decide⟩

def direct02710 : DirectRecord := (checkedDirect004.get ⟨131, by decide⟩).2
theorem direct02710_check : direct02710.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨131, by decide⟩

def direct02711 : DirectRecord := (checkedDirect004.get ⟨132, by decide⟩).2
theorem direct02711_check : direct02711.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨132, by decide⟩

def direct02713 : DirectRecord := (checkedDirect004.get ⟨133, by decide⟩).2
theorem direct02713_check : direct02713.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨133, by decide⟩

def direct02714 : DirectRecord := (checkedDirect004.get ⟨134, by decide⟩).2
theorem direct02714_check : direct02714.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨134, by decide⟩

def direct02715 : DirectRecord := (checkedDirect004.get ⟨135, by decide⟩).2
theorem direct02715_check : direct02715.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨135, by decide⟩

def direct02716 : DirectRecord := (checkedDirect004.get ⟨136, by decide⟩).2
theorem direct02716_check : direct02716.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨136, by decide⟩

def direct02717 : DirectRecord := (checkedDirect004.get ⟨137, by decide⟩).2
theorem direct02717_check : direct02717.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨137, by decide⟩

def direct02718 : DirectRecord := (checkedDirect004.get ⟨138, by decide⟩).2
theorem direct02718_check : direct02718.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨138, by decide⟩

def direct02719 : DirectRecord := (checkedDirect004.get ⟨139, by decide⟩).2
theorem direct02719_check : direct02719.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨139, by decide⟩

def direct02720 : DirectRecord := (checkedDirect004.get ⟨140, by decide⟩).2
theorem direct02720_check : direct02720.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨140, by decide⟩

def direct02721 : DirectRecord := (checkedDirect004.get ⟨141, by decide⟩).2
theorem direct02721_check : direct02721.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨141, by decide⟩

def direct02722 : DirectRecord := (checkedDirect004.get ⟨142, by decide⟩).2
theorem direct02722_check : direct02722.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨142, by decide⟩

def direct02723 : DirectRecord := (checkedDirect004.get ⟨143, by decide⟩).2
theorem direct02723_check : direct02723.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨143, by decide⟩

def direct02724 : DirectRecord := (checkedDirect004.get ⟨144, by decide⟩).2
theorem direct02724_check : direct02724.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨144, by decide⟩

def direct02725 : DirectRecord := (checkedDirect004.get ⟨145, by decide⟩).2
theorem direct02725_check : direct02725.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨145, by decide⟩

def direct02726 : DirectRecord := (checkedDirect004.get ⟨146, by decide⟩).2
theorem direct02726_check : direct02726.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨146, by decide⟩

def direct02727 : DirectRecord := (checkedDirect004.get ⟨147, by decide⟩).2
theorem direct02727_check : direct02727.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨147, by decide⟩

def direct02728 : DirectRecord := (checkedDirect004.get ⟨148, by decide⟩).2
theorem direct02728_check : direct02728.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨148, by decide⟩

def direct02729 : DirectRecord := (checkedDirect004.get ⟨149, by decide⟩).2
theorem direct02729_check : direct02729.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨149, by decide⟩

def direct02730 : DirectRecord := (checkedDirect004.get ⟨150, by decide⟩).2
theorem direct02730_check : direct02730.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨150, by decide⟩

def direct02732 : DirectRecord := (checkedDirect004.get ⟨151, by decide⟩).2
theorem direct02732_check : direct02732.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨151, by decide⟩

def direct02734 : DirectRecord := (checkedDirect004.get ⟨152, by decide⟩).2
theorem direct02734_check : direct02734.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨152, by decide⟩

def direct02735 : DirectRecord := (checkedDirect004.get ⟨153, by decide⟩).2
theorem direct02735_check : direct02735.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨153, by decide⟩

def direct02736 : DirectRecord := (checkedDirect004.get ⟨154, by decide⟩).2
theorem direct02736_check : direct02736.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨154, by decide⟩

def direct02737 : DirectRecord := (checkedDirect004.get ⟨155, by decide⟩).2
theorem direct02737_check : direct02737.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨155, by decide⟩

def direct02738 : DirectRecord := (checkedDirect004.get ⟨156, by decide⟩).2
theorem direct02738_check : direct02738.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨156, by decide⟩

def direct02739 : DirectRecord := (checkedDirect004.get ⟨157, by decide⟩).2
theorem direct02739_check : direct02739.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨157, by decide⟩

def direct02740 : DirectRecord := (checkedDirect004.get ⟨158, by decide⟩).2
theorem direct02740_check : direct02740.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨158, by decide⟩

def direct02741 : DirectRecord := (checkedDirect004.get ⟨159, by decide⟩).2
theorem direct02741_check : direct02741.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨159, by decide⟩

def direct02742 : DirectRecord := (checkedDirect004.get ⟨160, by decide⟩).2
theorem direct02742_check : direct02742.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨160, by decide⟩

def direct02743 : DirectRecord := (checkedDirect004.get ⟨161, by decide⟩).2
theorem direct02743_check : direct02743.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨161, by decide⟩

def direct02744 : DirectRecord := (checkedDirect004.get ⟨162, by decide⟩).2
theorem direct02744_check : direct02744.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨162, by decide⟩

def direct02746 : DirectRecord := (checkedDirect004.get ⟨163, by decide⟩).2
theorem direct02746_check : direct02746.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨163, by decide⟩

def direct02748 : DirectRecord := (checkedDirect004.get ⟨164, by decide⟩).2
theorem direct02748_check : direct02748.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨164, by decide⟩

def direct02749 : DirectRecord := (checkedDirect004.get ⟨165, by decide⟩).2
theorem direct02749_check : direct02749.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨165, by decide⟩

def direct02750 : DirectRecord := (checkedDirect004.get ⟨166, by decide⟩).2
theorem direct02750_check : direct02750.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨166, by decide⟩

def direct02751 : DirectRecord := (checkedDirect004.get ⟨167, by decide⟩).2
theorem direct02751_check : direct02751.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨167, by decide⟩

def direct02752 : DirectRecord := (checkedDirect004.get ⟨168, by decide⟩).2
theorem direct02752_check : direct02752.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨168, by decide⟩

def direct02753 : DirectRecord := (checkedDirect004.get ⟨169, by decide⟩).2
theorem direct02753_check : direct02753.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨169, by decide⟩

def direct02754 : DirectRecord := (checkedDirect004.get ⟨170, by decide⟩).2
theorem direct02754_check : direct02754.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨170, by decide⟩

def direct02755 : DirectRecord := (checkedDirect004.get ⟨171, by decide⟩).2
theorem direct02755_check : direct02755.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨171, by decide⟩

def direct02756 : DirectRecord := (checkedDirect004.get ⟨172, by decide⟩).2
theorem direct02756_check : direct02756.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨172, by decide⟩

def direct02757 : DirectRecord := (checkedDirect004.get ⟨173, by decide⟩).2
theorem direct02757_check : direct02757.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨173, by decide⟩

def direct02758 : DirectRecord := (checkedDirect004.get ⟨174, by decide⟩).2
theorem direct02758_check : direct02758.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨174, by decide⟩

def direct02759 : DirectRecord := (checkedDirect004.get ⟨175, by decide⟩).2
theorem direct02759_check : direct02759.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨175, by decide⟩

def direct02760 : DirectRecord := (checkedDirect004.get ⟨176, by decide⟩).2
theorem direct02760_check : direct02760.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨176, by decide⟩

def direct02761 : DirectRecord := (checkedDirect004.get ⟨177, by decide⟩).2
theorem direct02761_check : direct02761.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨177, by decide⟩

def direct02762 : DirectRecord := (checkedDirect004.get ⟨178, by decide⟩).2
theorem direct02762_check : direct02762.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨178, by decide⟩

def direct02763 : DirectRecord := (checkedDirect004.get ⟨179, by decide⟩).2
theorem direct02763_check : direct02763.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨179, by decide⟩

def direct02764 : DirectRecord := (checkedDirect004.get ⟨180, by decide⟩).2
theorem direct02764_check : direct02764.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨180, by decide⟩

def direct02765 : DirectRecord := (checkedDirect004.get ⟨181, by decide⟩).2
theorem direct02765_check : direct02765.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨181, by decide⟩

def direct02766 : DirectRecord := (checkedDirect004.get ⟨182, by decide⟩).2
theorem direct02766_check : direct02766.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨182, by decide⟩

def direct02767 : DirectRecord := (checkedDirect004.get ⟨183, by decide⟩).2
theorem direct02767_check : direct02767.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨183, by decide⟩

def direct02768 : DirectRecord := (checkedDirect004.get ⟨184, by decide⟩).2
theorem direct02768_check : direct02768.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨184, by decide⟩

def direct02769 : DirectRecord := (checkedDirect004.get ⟨185, by decide⟩).2
theorem direct02769_check : direct02769.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨185, by decide⟩

def direct02770 : DirectRecord := (checkedDirect004.get ⟨186, by decide⟩).2
theorem direct02770_check : direct02770.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨186, by decide⟩

def direct02771 : DirectRecord := (checkedDirect004.get ⟨187, by decide⟩).2
theorem direct02771_check : direct02771.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨187, by decide⟩

def direct02772 : DirectRecord := (checkedDirect004.get ⟨188, by decide⟩).2
theorem direct02772_check : direct02772.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨188, by decide⟩

def direct02773 : DirectRecord := (checkedDirect004.get ⟨189, by decide⟩).2
theorem direct02773_check : direct02773.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨189, by decide⟩

def direct02774 : DirectRecord := (checkedDirect004.get ⟨190, by decide⟩).2
theorem direct02774_check : direct02774.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨190, by decide⟩

def direct02775 : DirectRecord := (checkedDirect004.get ⟨191, by decide⟩).2
theorem direct02775_check : direct02775.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨191, by decide⟩

def direct02776 : DirectRecord := (checkedDirect004.get ⟨192, by decide⟩).2
theorem direct02776_check : direct02776.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨192, by decide⟩

def direct02777 : DirectRecord := (checkedDirect004.get ⟨193, by decide⟩).2
theorem direct02777_check : direct02777.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨193, by decide⟩

def direct02778 : DirectRecord := (checkedDirect004.get ⟨194, by decide⟩).2
theorem direct02778_check : direct02778.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨194, by decide⟩

def direct02779 : DirectRecord := (checkedDirect004.get ⟨195, by decide⟩).2
theorem direct02779_check : direct02779.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨195, by decide⟩

def direct02780 : DirectRecord := (checkedDirect004.get ⟨196, by decide⟩).2
theorem direct02780_check : direct02780.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨196, by decide⟩

def direct02781 : DirectRecord := (checkedDirect004.get ⟨197, by decide⟩).2
theorem direct02781_check : direct02781.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨197, by decide⟩

def direct02782 : DirectRecord := (checkedDirect004.get ⟨198, by decide⟩).2
theorem direct02782_check : direct02782.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨198, by decide⟩

def direct02783 : DirectRecord := (checkedDirect004.get ⟨199, by decide⟩).2
theorem direct02783_check : direct02783.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨199, by decide⟩

def direct02786 : DirectRecord := (checkedDirect004.get ⟨200, by decide⟩).2
theorem direct02786_check : direct02786.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨200, by decide⟩

def direct02787 : DirectRecord := (checkedDirect004.get ⟨201, by decide⟩).2
theorem direct02787_check : direct02787.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨201, by decide⟩

def direct02788 : DirectRecord := (checkedDirect004.get ⟨202, by decide⟩).2
theorem direct02788_check : direct02788.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨202, by decide⟩

def direct02790 : DirectRecord := (checkedDirect004.get ⟨203, by decide⟩).2
theorem direct02790_check : direct02790.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨203, by decide⟩

def direct02791 : DirectRecord := (checkedDirect004.get ⟨204, by decide⟩).2
theorem direct02791_check : direct02791.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨204, by decide⟩

def direct02793 : DirectRecord := (checkedDirect004.get ⟨205, by decide⟩).2
theorem direct02793_check : direct02793.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨205, by decide⟩

def direct02794 : DirectRecord := (checkedDirect004.get ⟨206, by decide⟩).2
theorem direct02794_check : direct02794.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨206, by decide⟩

def direct02795 : DirectRecord := (checkedDirect004.get ⟨207, by decide⟩).2
theorem direct02795_check : direct02795.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨207, by decide⟩

def direct02796 : DirectRecord := (checkedDirect004.get ⟨208, by decide⟩).2
theorem direct02796_check : direct02796.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨208, by decide⟩

def direct02797 : DirectRecord := (checkedDirect004.get ⟨209, by decide⟩).2
theorem direct02797_check : direct02797.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨209, by decide⟩

def direct02798 : DirectRecord := (checkedDirect004.get ⟨210, by decide⟩).2
theorem direct02798_check : direct02798.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨210, by decide⟩

def direct02799 : DirectRecord := (checkedDirect004.get ⟨211, by decide⟩).2
theorem direct02799_check : direct02799.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨211, by decide⟩

def direct02800 : DirectRecord := (checkedDirect004.get ⟨212, by decide⟩).2
theorem direct02800_check : direct02800.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨212, by decide⟩

def direct02801 : DirectRecord := (checkedDirect004.get ⟨213, by decide⟩).2
theorem direct02801_check : direct02801.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨213, by decide⟩

def direct02802 : DirectRecord := (checkedDirect004.get ⟨214, by decide⟩).2
theorem direct02802_check : direct02802.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨214, by decide⟩

def direct02803 : DirectRecord := (checkedDirect004.get ⟨215, by decide⟩).2
theorem direct02803_check : direct02803.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨215, by decide⟩

def direct02804 : DirectRecord := (checkedDirect004.get ⟨216, by decide⟩).2
theorem direct02804_check : direct02804.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨216, by decide⟩

def direct02805 : DirectRecord := (checkedDirect004.get ⟨217, by decide⟩).2
theorem direct02805_check : direct02805.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨217, by decide⟩

def direct02806 : DirectRecord := (checkedDirect004.get ⟨218, by decide⟩).2
theorem direct02806_check : direct02806.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨218, by decide⟩

def direct02807 : DirectRecord := (checkedDirect004.get ⟨219, by decide⟩).2
theorem direct02807_check : direct02807.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨219, by decide⟩

def direct02808 : DirectRecord := (checkedDirect004.get ⟨220, by decide⟩).2
theorem direct02808_check : direct02808.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨220, by decide⟩

def direct02809 : DirectRecord := (checkedDirect004.get ⟨221, by decide⟩).2
theorem direct02809_check : direct02809.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨221, by decide⟩

def direct02810 : DirectRecord := (checkedDirect004.get ⟨222, by decide⟩).2
theorem direct02810_check : direct02810.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨222, by decide⟩

def direct02811 : DirectRecord := (checkedDirect004.get ⟨223, by decide⟩).2
theorem direct02811_check : direct02811.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨223, by decide⟩

def direct02813 : DirectRecord := (checkedDirect004.get ⟨224, by decide⟩).2
theorem direct02813_check : direct02813.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨224, by decide⟩

def direct02814 : DirectRecord := (checkedDirect004.get ⟨225, by decide⟩).2
theorem direct02814_check : direct02814.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨225, by decide⟩

def direct02816 : DirectRecord := (checkedDirect004.get ⟨226, by decide⟩).2
theorem direct02816_check : direct02816.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨226, by decide⟩

def direct02818 : DirectRecord := (checkedDirect004.get ⟨227, by decide⟩).2
theorem direct02818_check : direct02818.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨227, by decide⟩

def direct02819 : DirectRecord := (checkedDirect004.get ⟨228, by decide⟩).2
theorem direct02819_check : direct02819.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨228, by decide⟩

def direct02821 : DirectRecord := (checkedDirect004.get ⟨229, by decide⟩).2
theorem direct02821_check : direct02821.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨229, by decide⟩

def direct02822 : DirectRecord := (checkedDirect004.get ⟨230, by decide⟩).2
theorem direct02822_check : direct02822.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨230, by decide⟩

def direct02823 : DirectRecord := (checkedDirect004.get ⟨231, by decide⟩).2
theorem direct02823_check : direct02823.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨231, by decide⟩

def direct02824 : DirectRecord := (checkedDirect004.get ⟨232, by decide⟩).2
theorem direct02824_check : direct02824.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨232, by decide⟩

def direct02825 : DirectRecord := (checkedDirect004.get ⟨233, by decide⟩).2
theorem direct02825_check : direct02825.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨233, by decide⟩

def direct02826 : DirectRecord := (checkedDirect004.get ⟨234, by decide⟩).2
theorem direct02826_check : direct02826.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨234, by decide⟩

def direct02827 : DirectRecord := (checkedDirect004.get ⟨235, by decide⟩).2
theorem direct02827_check : direct02827.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨235, by decide⟩

def direct02828 : DirectRecord := (checkedDirect004.get ⟨236, by decide⟩).2
theorem direct02828_check : direct02828.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨236, by decide⟩

def direct02829 : DirectRecord := (checkedDirect004.get ⟨237, by decide⟩).2
theorem direct02829_check : direct02829.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨237, by decide⟩

def direct02830 : DirectRecord := (checkedDirect004.get ⟨238, by decide⟩).2
theorem direct02830_check : direct02830.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨238, by decide⟩

def direct02831 : DirectRecord := (checkedDirect004.get ⟨239, by decide⟩).2
theorem direct02831_check : direct02831.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨239, by decide⟩

def direct02832 : DirectRecord := (checkedDirect004.get ⟨240, by decide⟩).2
theorem direct02832_check : direct02832.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨240, by decide⟩

def direct02833 : DirectRecord := (checkedDirect004.get ⟨241, by decide⟩).2
theorem direct02833_check : direct02833.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨241, by decide⟩

def direct02834 : DirectRecord := (checkedDirect004.get ⟨242, by decide⟩).2
theorem direct02834_check : direct02834.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨242, by decide⟩

def direct02835 : DirectRecord := (checkedDirect004.get ⟨243, by decide⟩).2
theorem direct02835_check : direct02835.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨243, by decide⟩

def direct02836 : DirectRecord := (checkedDirect004.get ⟨244, by decide⟩).2
theorem direct02836_check : direct02836.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨244, by decide⟩

def direct02837 : DirectRecord := (checkedDirect004.get ⟨245, by decide⟩).2
theorem direct02837_check : direct02837.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨245, by decide⟩

def direct02838 : DirectRecord := (checkedDirect004.get ⟨246, by decide⟩).2
theorem direct02838_check : direct02838.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨246, by decide⟩

def direct02839 : DirectRecord := (checkedDirect004.get ⟨247, by decide⟩).2
theorem direct02839_check : direct02839.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨247, by decide⟩

def direct02840 : DirectRecord := (checkedDirect004.get ⟨248, by decide⟩).2
theorem direct02840_check : direct02840.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨248, by decide⟩

def direct02841 : DirectRecord := (checkedDirect004.get ⟨249, by decide⟩).2
theorem direct02841_check : direct02841.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨249, by decide⟩

def direct02842 : DirectRecord := (checkedDirect004.get ⟨250, by decide⟩).2
theorem direct02842_check : direct02842.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨250, by decide⟩

def direct02843 : DirectRecord := (checkedDirect004.get ⟨251, by decide⟩).2
theorem direct02843_check : direct02843.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨251, by decide⟩

def direct02844 : DirectRecord := (checkedDirect004.get ⟨252, by decide⟩).2
theorem direct02844_check : direct02844.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨252, by decide⟩

def direct02845 : DirectRecord := (checkedDirect004.get ⟨253, by decide⟩).2
theorem direct02845_check : direct02845.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨253, by decide⟩

def direct02846 : DirectRecord := (checkedDirect004.get ⟨254, by decide⟩).2
theorem direct02846_check : direct02846.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨254, by decide⟩

def direct02847 : DirectRecord := (checkedDirect004.get ⟨255, by decide⟩).2
theorem direct02847_check : direct02847.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨255, by decide⟩

def direct02848 : DirectRecord := (checkedDirect004.get ⟨256, by decide⟩).2
theorem direct02848_check : direct02848.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨256, by decide⟩

def direct02849 : DirectRecord := (checkedDirect004.get ⟨257, by decide⟩).2
theorem direct02849_check : direct02849.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨257, by decide⟩

def direct02850 : DirectRecord := (checkedDirect004.get ⟨258, by decide⟩).2
theorem direct02850_check : direct02850.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨258, by decide⟩

def direct02851 : DirectRecord := (checkedDirect004.get ⟨259, by decide⟩).2
theorem direct02851_check : direct02851.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨259, by decide⟩

def direct02852 : DirectRecord := (checkedDirect004.get ⟨260, by decide⟩).2
theorem direct02852_check : direct02852.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨260, by decide⟩

def direct02853 : DirectRecord := (checkedDirect004.get ⟨261, by decide⟩).2
theorem direct02853_check : direct02853.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨261, by decide⟩

def direct02854 : DirectRecord := (checkedDirect004.get ⟨262, by decide⟩).2
theorem direct02854_check : direct02854.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨262, by decide⟩

def direct02855 : DirectRecord := (checkedDirect004.get ⟨263, by decide⟩).2
theorem direct02855_check : direct02855.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨263, by decide⟩

def direct02856 : DirectRecord := (checkedDirect004.get ⟨264, by decide⟩).2
theorem direct02856_check : direct02856.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨264, by decide⟩

def direct02857 : DirectRecord := (checkedDirect004.get ⟨265, by decide⟩).2
theorem direct02857_check : direct02857.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨265, by decide⟩

def direct02858 : DirectRecord := (checkedDirect004.get ⟨266, by decide⟩).2
theorem direct02858_check : direct02858.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨266, by decide⟩

def direct02859 : DirectRecord := (checkedDirect004.get ⟨267, by decide⟩).2
theorem direct02859_check : direct02859.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨267, by decide⟩

def direct02860 : DirectRecord := (checkedDirect004.get ⟨268, by decide⟩).2
theorem direct02860_check : direct02860.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨268, by decide⟩

def direct02861 : DirectRecord := (checkedDirect004.get ⟨269, by decide⟩).2
theorem direct02861_check : direct02861.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨269, by decide⟩

def direct02862 : DirectRecord := (checkedDirect004.get ⟨270, by decide⟩).2
theorem direct02862_check : direct02862.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨270, by decide⟩

def direct02863 : DirectRecord := (checkedDirect004.get ⟨271, by decide⟩).2
theorem direct02863_check : direct02863.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨271, by decide⟩

def direct02865 : DirectRecord := (checkedDirect004.get ⟨272, by decide⟩).2
theorem direct02865_check : direct02865.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨272, by decide⟩

def direct02866 : DirectRecord := (checkedDirect004.get ⟨273, by decide⟩).2
theorem direct02866_check : direct02866.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨273, by decide⟩

def direct02867 : DirectRecord := (checkedDirect004.get ⟨274, by decide⟩).2
theorem direct02867_check : direct02867.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨274, by decide⟩

def direct02869 : DirectRecord := (checkedDirect004.get ⟨275, by decide⟩).2
theorem direct02869_check : direct02869.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨275, by decide⟩

def direct02870 : DirectRecord := (checkedDirect004.get ⟨276, by decide⟩).2
theorem direct02870_check : direct02870.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨276, by decide⟩

def direct02871 : DirectRecord := (checkedDirect004.get ⟨277, by decide⟩).2
theorem direct02871_check : direct02871.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨277, by decide⟩

def direct02872 : DirectRecord := (checkedDirect004.get ⟨278, by decide⟩).2
theorem direct02872_check : direct02872.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨278, by decide⟩

def direct02874 : DirectRecord := (checkedDirect004.get ⟨279, by decide⟩).2
theorem direct02874_check : direct02874.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨279, by decide⟩

def direct02875 : DirectRecord := (checkedDirect004.get ⟨280, by decide⟩).2
theorem direct02875_check : direct02875.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨280, by decide⟩

def direct02876 : DirectRecord := (checkedDirect004.get ⟨281, by decide⟩).2
theorem direct02876_check : direct02876.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨281, by decide⟩

def direct02877 : DirectRecord := (checkedDirect004.get ⟨282, by decide⟩).2
theorem direct02877_check : direct02877.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨282, by decide⟩

def direct02878 : DirectRecord := (checkedDirect004.get ⟨283, by decide⟩).2
theorem direct02878_check : direct02878.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨283, by decide⟩

def direct02879 : DirectRecord := (checkedDirect004.get ⟨284, by decide⟩).2
theorem direct02879_check : direct02879.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨284, by decide⟩

def direct02880 : DirectRecord := (checkedDirect004.get ⟨285, by decide⟩).2
theorem direct02880_check : direct02880.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨285, by decide⟩

def direct02881 : DirectRecord := (checkedDirect004.get ⟨286, by decide⟩).2
theorem direct02881_check : direct02881.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨286, by decide⟩

def direct02882 : DirectRecord := (checkedDirect004.get ⟨287, by decide⟩).2
theorem direct02882_check : direct02882.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨287, by decide⟩

def direct02883 : DirectRecord := (checkedDirect004.get ⟨288, by decide⟩).2
theorem direct02883_check : direct02883.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨288, by decide⟩

def direct02884 : DirectRecord := (checkedDirect004.get ⟨289, by decide⟩).2
theorem direct02884_check : direct02884.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨289, by decide⟩

def direct02885 : DirectRecord := (checkedDirect004.get ⟨290, by decide⟩).2
theorem direct02885_check : direct02885.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨290, by decide⟩

def direct02886 : DirectRecord := (checkedDirect004.get ⟨291, by decide⟩).2
theorem direct02886_check : direct02886.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨291, by decide⟩

def direct02887 : DirectRecord := (checkedDirect004.get ⟨292, by decide⟩).2
theorem direct02887_check : direct02887.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨292, by decide⟩

def direct02888 : DirectRecord := (checkedDirect004.get ⟨293, by decide⟩).2
theorem direct02888_check : direct02888.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨293, by decide⟩

def direct02889 : DirectRecord := (checkedDirect004.get ⟨294, by decide⟩).2
theorem direct02889_check : direct02889.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨294, by decide⟩

def direct02890 : DirectRecord := (checkedDirect004.get ⟨295, by decide⟩).2
theorem direct02890_check : direct02890.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨295, by decide⟩

def direct02891 : DirectRecord := (checkedDirect004.get ⟨296, by decide⟩).2
theorem direct02891_check : direct02891.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨296, by decide⟩

def direct02892 : DirectRecord := (checkedDirect004.get ⟨297, by decide⟩).2
theorem direct02892_check : direct02892.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨297, by decide⟩

def direct02893 : DirectRecord := (checkedDirect004.get ⟨298, by decide⟩).2
theorem direct02893_check : direct02893.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨298, by decide⟩

def direct02895 : DirectRecord := (checkedDirect004.get ⟨299, by decide⟩).2
theorem direct02895_check : direct02895.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨299, by decide⟩

def direct02896 : DirectRecord := (checkedDirect004.get ⟨300, by decide⟩).2
theorem direct02896_check : direct02896.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨300, by decide⟩

def direct02897 : DirectRecord := (checkedDirect004.get ⟨301, by decide⟩).2
theorem direct02897_check : direct02897.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨301, by decide⟩

def direct02898 : DirectRecord := (checkedDirect004.get ⟨302, by decide⟩).2
theorem direct02898_check : direct02898.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨302, by decide⟩

def direct02899 : DirectRecord := (checkedDirect004.get ⟨303, by decide⟩).2
theorem direct02899_check : direct02899.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨303, by decide⟩

def direct02900 : DirectRecord := (checkedDirect004.get ⟨304, by decide⟩).2
theorem direct02900_check : direct02900.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨304, by decide⟩

def direct02901 : DirectRecord := (checkedDirect004.get ⟨305, by decide⟩).2
theorem direct02901_check : direct02901.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨305, by decide⟩

def direct02902 : DirectRecord := (checkedDirect004.get ⟨306, by decide⟩).2
theorem direct02902_check : direct02902.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨306, by decide⟩

def direct02904 : DirectRecord := (checkedDirect004.get ⟨307, by decide⟩).2
theorem direct02904_check : direct02904.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨307, by decide⟩

def direct02905 : DirectRecord := (checkedDirect004.get ⟨308, by decide⟩).2
theorem direct02905_check : direct02905.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨308, by decide⟩

def direct02906 : DirectRecord := (checkedDirect004.get ⟨309, by decide⟩).2
theorem direct02906_check : direct02906.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨309, by decide⟩

def direct02908 : DirectRecord := (checkedDirect004.get ⟨310, by decide⟩).2
theorem direct02908_check : direct02908.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨310, by decide⟩

def direct02911 : DirectRecord := (checkedDirect004.get ⟨311, by decide⟩).2
theorem direct02911_check : direct02911.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨311, by decide⟩

def direct02912 : DirectRecord := (checkedDirect004.get ⟨312, by decide⟩).2
theorem direct02912_check : direct02912.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨312, by decide⟩

def direct02917 : DirectRecord := (checkedDirect004.get ⟨313, by decide⟩).2
theorem direct02917_check : direct02917.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨313, by decide⟩

def direct02918 : DirectRecord := (checkedDirect004.get ⟨314, by decide⟩).2
theorem direct02918_check : direct02918.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨314, by decide⟩

def direct02921 : DirectRecord := (checkedDirect004.get ⟨315, by decide⟩).2
theorem direct02921_check : direct02921.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨315, by decide⟩

def direct02922 : DirectRecord := (checkedDirect004.get ⟨316, by decide⟩).2
theorem direct02922_check : direct02922.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨316, by decide⟩

def direct02923 : DirectRecord := (checkedDirect004.get ⟨317, by decide⟩).2
theorem direct02923_check : direct02923.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨317, by decide⟩

def direct02924 : DirectRecord := (checkedDirect004.get ⟨318, by decide⟩).2
theorem direct02924_check : direct02924.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨318, by decide⟩

def direct02925 : DirectRecord := (checkedDirect004.get ⟨319, by decide⟩).2
theorem direct02925_check : direct02925.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨319, by decide⟩

def direct02926 : DirectRecord := (checkedDirect004.get ⟨320, by decide⟩).2
theorem direct02926_check : direct02926.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨320, by decide⟩

def direct02927 : DirectRecord := (checkedDirect004.get ⟨321, by decide⟩).2
theorem direct02927_check : direct02927.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨321, by decide⟩

def direct02928 : DirectRecord := (checkedDirect004.get ⟨322, by decide⟩).2
theorem direct02928_check : direct02928.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨322, by decide⟩

def direct02929 : DirectRecord := (checkedDirect004.get ⟨323, by decide⟩).2
theorem direct02929_check : direct02929.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨323, by decide⟩

def direct02930 : DirectRecord := (checkedDirect004.get ⟨324, by decide⟩).2
theorem direct02930_check : direct02930.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨324, by decide⟩

def direct02931 : DirectRecord := (checkedDirect004.get ⟨325, by decide⟩).2
theorem direct02931_check : direct02931.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨325, by decide⟩

def direct02933 : DirectRecord := (checkedDirect004.get ⟨326, by decide⟩).2
theorem direct02933_check : direct02933.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨326, by decide⟩

def direct02934 : DirectRecord := (checkedDirect004.get ⟨327, by decide⟩).2
theorem direct02934_check : direct02934.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨327, by decide⟩

def direct02935 : DirectRecord := (checkedDirect004.get ⟨328, by decide⟩).2
theorem direct02935_check : direct02935.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨328, by decide⟩

def direct02936 : DirectRecord := (checkedDirect004.get ⟨329, by decide⟩).2
theorem direct02936_check : direct02936.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨329, by decide⟩

def direct02937 : DirectRecord := (checkedDirect004.get ⟨330, by decide⟩).2
theorem direct02937_check : direct02937.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨330, by decide⟩

def direct02938 : DirectRecord := (checkedDirect004.get ⟨331, by decide⟩).2
theorem direct02938_check : direct02938.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨331, by decide⟩

def direct02939 : DirectRecord := (checkedDirect004.get ⟨332, by decide⟩).2
theorem direct02939_check : direct02939.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨332, by decide⟩

def direct02940 : DirectRecord := (checkedDirect004.get ⟨333, by decide⟩).2
theorem direct02940_check : direct02940.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨333, by decide⟩

def direct02941 : DirectRecord := (checkedDirect004.get ⟨334, by decide⟩).2
theorem direct02941_check : direct02941.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨334, by decide⟩

def direct02942 : DirectRecord := (checkedDirect004.get ⟨335, by decide⟩).2
theorem direct02942_check : direct02942.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨335, by decide⟩

def direct02943 : DirectRecord := (checkedDirect004.get ⟨336, by decide⟩).2
theorem direct02943_check : direct02943.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨336, by decide⟩

def direct02944 : DirectRecord := (checkedDirect004.get ⟨337, by decide⟩).2
theorem direct02944_check : direct02944.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨337, by decide⟩

def direct02945 : DirectRecord := (checkedDirect004.get ⟨338, by decide⟩).2
theorem direct02945_check : direct02945.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨338, by decide⟩

def direct02946 : DirectRecord := (checkedDirect004.get ⟨339, by decide⟩).2
theorem direct02946_check : direct02946.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨339, by decide⟩

def direct02947 : DirectRecord := (checkedDirect004.get ⟨340, by decide⟩).2
theorem direct02947_check : direct02947.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨340, by decide⟩

def direct02948 : DirectRecord := (checkedDirect004.get ⟨341, by decide⟩).2
theorem direct02948_check : direct02948.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨341, by decide⟩

def direct02949 : DirectRecord := (checkedDirect004.get ⟨342, by decide⟩).2
theorem direct02949_check : direct02949.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨342, by decide⟩

def direct02950 : DirectRecord := (checkedDirect004.get ⟨343, by decide⟩).2
theorem direct02950_check : direct02950.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨343, by decide⟩

def direct02951 : DirectRecord := (checkedDirect004.get ⟨344, by decide⟩).2
theorem direct02951_check : direct02951.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨344, by decide⟩

def direct02952 : DirectRecord := (checkedDirect004.get ⟨345, by decide⟩).2
theorem direct02952_check : direct02952.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨345, by decide⟩

def direct02953 : DirectRecord := (checkedDirect004.get ⟨346, by decide⟩).2
theorem direct02953_check : direct02953.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨346, by decide⟩

def direct02954 : DirectRecord := (checkedDirect004.get ⟨347, by decide⟩).2
theorem direct02954_check : direct02954.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨347, by decide⟩

def direct02955 : DirectRecord := (checkedDirect004.get ⟨348, by decide⟩).2
theorem direct02955_check : direct02955.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨348, by decide⟩

def direct02956 : DirectRecord := (checkedDirect004.get ⟨349, by decide⟩).2
theorem direct02956_check : direct02956.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨349, by decide⟩

def direct02957 : DirectRecord := (checkedDirect004.get ⟨350, by decide⟩).2
theorem direct02957_check : direct02957.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨350, by decide⟩

def direct02958 : DirectRecord := (checkedDirect004.get ⟨351, by decide⟩).2
theorem direct02958_check : direct02958.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨351, by decide⟩

def direct02959 : DirectRecord := (checkedDirect004.get ⟨352, by decide⟩).2
theorem direct02959_check : direct02959.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨352, by decide⟩

def direct02960 : DirectRecord := (checkedDirect004.get ⟨353, by decide⟩).2
theorem direct02960_check : direct02960.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨353, by decide⟩

def direct02961 : DirectRecord := (checkedDirect004.get ⟨354, by decide⟩).2
theorem direct02961_check : direct02961.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨354, by decide⟩

def direct02962 : DirectRecord := (checkedDirect004.get ⟨355, by decide⟩).2
theorem direct02962_check : direct02962.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨355, by decide⟩

def direct02963 : DirectRecord := (checkedDirect004.get ⟨356, by decide⟩).2
theorem direct02963_check : direct02963.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨356, by decide⟩

def direct02964 : DirectRecord := (checkedDirect004.get ⟨357, by decide⟩).2
theorem direct02964_check : direct02964.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨357, by decide⟩

def direct02965 : DirectRecord := (checkedDirect004.get ⟨358, by decide⟩).2
theorem direct02965_check : direct02965.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨358, by decide⟩

def direct02966 : DirectRecord := (checkedDirect004.get ⟨359, by decide⟩).2
theorem direct02966_check : direct02966.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨359, by decide⟩

def direct02967 : DirectRecord := (checkedDirect004.get ⟨360, by decide⟩).2
theorem direct02967_check : direct02967.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨360, by decide⟩

def direct02968 : DirectRecord := (checkedDirect004.get ⟨361, by decide⟩).2
theorem direct02968_check : direct02968.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨361, by decide⟩

def direct02969 : DirectRecord := (checkedDirect004.get ⟨362, by decide⟩).2
theorem direct02969_check : direct02969.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨362, by decide⟩

def direct02970 : DirectRecord := (checkedDirect004.get ⟨363, by decide⟩).2
theorem direct02970_check : direct02970.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨363, by decide⟩

def direct02971 : DirectRecord := (checkedDirect004.get ⟨364, by decide⟩).2
theorem direct02971_check : direct02971.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨364, by decide⟩

def direct02972 : DirectRecord := (checkedDirect004.get ⟨365, by decide⟩).2
theorem direct02972_check : direct02972.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨365, by decide⟩

def direct02973 : DirectRecord := (checkedDirect004.get ⟨366, by decide⟩).2
theorem direct02973_check : direct02973.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨366, by decide⟩

def direct02974 : DirectRecord := (checkedDirect004.get ⟨367, by decide⟩).2
theorem direct02974_check : direct02974.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨367, by decide⟩

def direct02975 : DirectRecord := (checkedDirect004.get ⟨368, by decide⟩).2
theorem direct02975_check : direct02975.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨368, by decide⟩

def direct02976 : DirectRecord := (checkedDirect004.get ⟨369, by decide⟩).2
theorem direct02976_check : direct02976.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨369, by decide⟩

def direct02977 : DirectRecord := (checkedDirect004.get ⟨370, by decide⟩).2
theorem direct02977_check : direct02977.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨370, by decide⟩

def direct02978 : DirectRecord := (checkedDirect004.get ⟨371, by decide⟩).2
theorem direct02978_check : direct02978.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨371, by decide⟩

def direct02979 : DirectRecord := (checkedDirect004.get ⟨372, by decide⟩).2
theorem direct02979_check : direct02979.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨372, by decide⟩

def direct02980 : DirectRecord := (checkedDirect004.get ⟨373, by decide⟩).2
theorem direct02980_check : direct02980.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨373, by decide⟩

def direct02981 : DirectRecord := (checkedDirect004.get ⟨374, by decide⟩).2
theorem direct02981_check : direct02981.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨374, by decide⟩

def direct02982 : DirectRecord := (checkedDirect004.get ⟨375, by decide⟩).2
theorem direct02982_check : direct02982.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨375, by decide⟩

def direct02983 : DirectRecord := (checkedDirect004.get ⟨376, by decide⟩).2
theorem direct02983_check : direct02983.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨376, by decide⟩

def direct02984 : DirectRecord := (checkedDirect004.get ⟨377, by decide⟩).2
theorem direct02984_check : direct02984.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨377, by decide⟩

def direct02985 : DirectRecord := (checkedDirect004.get ⟨378, by decide⟩).2
theorem direct02985_check : direct02985.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨378, by decide⟩

def direct02986 : DirectRecord := (checkedDirect004.get ⟨379, by decide⟩).2
theorem direct02986_check : direct02986.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨379, by decide⟩

def direct02987 : DirectRecord := (checkedDirect004.get ⟨380, by decide⟩).2
theorem direct02987_check : direct02987.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨380, by decide⟩

def direct02988 : DirectRecord := (checkedDirect004.get ⟨381, by decide⟩).2
theorem direct02988_check : direct02988.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨381, by decide⟩

def direct02989 : DirectRecord := (checkedDirect004.get ⟨382, by decide⟩).2
theorem direct02989_check : direct02989.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨382, by decide⟩

def direct02990 : DirectRecord := (checkedDirect004.get ⟨383, by decide⟩).2
theorem direct02990_check : direct02990.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨383, by decide⟩

def direct02991 : DirectRecord := (checkedDirect004.get ⟨384, by decide⟩).2
theorem direct02991_check : direct02991.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨384, by decide⟩

def direct02992 : DirectRecord := (checkedDirect004.get ⟨385, by decide⟩).2
theorem direct02992_check : direct02992.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨385, by decide⟩

def direct02993 : DirectRecord := (checkedDirect004.get ⟨386, by decide⟩).2
theorem direct02993_check : direct02993.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨386, by decide⟩

def direct02994 : DirectRecord := (checkedDirect004.get ⟨387, by decide⟩).2
theorem direct02994_check : direct02994.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨387, by decide⟩

def direct02995 : DirectRecord := (checkedDirect004.get ⟨388, by decide⟩).2
theorem direct02995_check : direct02995.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨388, by decide⟩

def direct02996 : DirectRecord := (checkedDirect004.get ⟨389, by decide⟩).2
theorem direct02996_check : direct02996.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨389, by decide⟩

def direct02997 : DirectRecord := (checkedDirect004.get ⟨390, by decide⟩).2
theorem direct02997_check : direct02997.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨390, by decide⟩

def direct02998 : DirectRecord := (checkedDirect004.get ⟨391, by decide⟩).2
theorem direct02998_check : direct02998.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨391, by decide⟩

def direct02999 : DirectRecord := (checkedDirect004.get ⟨392, by decide⟩).2
theorem direct02999_check : direct02999.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨392, by decide⟩

def direct03000 : DirectRecord := (checkedDirect004.get ⟨393, by decide⟩).2
theorem direct03000_check : direct03000.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨393, by decide⟩

def direct03001 : DirectRecord := (checkedDirect004.get ⟨394, by decide⟩).2
theorem direct03001_check : direct03001.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨394, by decide⟩

def direct03002 : DirectRecord := (checkedDirect004.get ⟨395, by decide⟩).2
theorem direct03002_check : direct03002.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨395, by decide⟩

def direct03003 : DirectRecord := (checkedDirect004.get ⟨396, by decide⟩).2
theorem direct03003_check : direct03003.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨396, by decide⟩

def direct03004 : DirectRecord := (checkedDirect004.get ⟨397, by decide⟩).2
theorem direct03004_check : direct03004.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨397, by decide⟩

def direct03005 : DirectRecord := (checkedDirect004.get ⟨398, by decide⟩).2
theorem direct03005_check : direct03005.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨398, by decide⟩

def direct03006 : DirectRecord := (checkedDirect004.get ⟨399, by decide⟩).2
theorem direct03006_check : direct03006.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨399, by decide⟩

def direct03007 : DirectRecord := (checkedDirect004.get ⟨400, by decide⟩).2
theorem direct03007_check : direct03007.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨400, by decide⟩

def direct03008 : DirectRecord := (checkedDirect004.get ⟨401, by decide⟩).2
theorem direct03008_check : direct03008.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨401, by decide⟩

def direct03009 : DirectRecord := (checkedDirect004.get ⟨402, by decide⟩).2
theorem direct03009_check : direct03009.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨402, by decide⟩

def direct03010 : DirectRecord := (checkedDirect004.get ⟨403, by decide⟩).2
theorem direct03010_check : direct03010.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨403, by decide⟩

def direct03011 : DirectRecord := (checkedDirect004.get ⟨404, by decide⟩).2
theorem direct03011_check : direct03011.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨404, by decide⟩

def direct03012 : DirectRecord := (checkedDirect004.get ⟨405, by decide⟩).2
theorem direct03012_check : direct03012.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨405, by decide⟩

def direct03013 : DirectRecord := (checkedDirect004.get ⟨406, by decide⟩).2
theorem direct03013_check : direct03013.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨406, by decide⟩

def direct03014 : DirectRecord := (checkedDirect004.get ⟨407, by decide⟩).2
theorem direct03014_check : direct03014.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨407, by decide⟩

def direct03015 : DirectRecord := (checkedDirect004.get ⟨408, by decide⟩).2
theorem direct03015_check : direct03015.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨408, by decide⟩

def direct03016 : DirectRecord := (checkedDirect004.get ⟨409, by decide⟩).2
theorem direct03016_check : direct03016.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨409, by decide⟩

def direct03017 : DirectRecord := (checkedDirect004.get ⟨410, by decide⟩).2
theorem direct03017_check : direct03017.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨410, by decide⟩

def direct03018 : DirectRecord := (checkedDirect004.get ⟨411, by decide⟩).2
theorem direct03018_check : direct03018.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨411, by decide⟩

def direct03019 : DirectRecord := (checkedDirect004.get ⟨412, by decide⟩).2
theorem direct03019_check : direct03019.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨412, by decide⟩

def direct03020 : DirectRecord := (checkedDirect004.get ⟨413, by decide⟩).2
theorem direct03020_check : direct03020.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨413, by decide⟩

def direct03021 : DirectRecord := (checkedDirect004.get ⟨414, by decide⟩).2
theorem direct03021_check : direct03021.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨414, by decide⟩

def direct03022 : DirectRecord := (checkedDirect004.get ⟨415, by decide⟩).2
theorem direct03022_check : direct03022.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨415, by decide⟩

def direct03023 : DirectRecord := (checkedDirect004.get ⟨416, by decide⟩).2
theorem direct03023_check : direct03023.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨416, by decide⟩

def direct03025 : DirectRecord := (checkedDirect004.get ⟨417, by decide⟩).2
theorem direct03025_check : direct03025.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨417, by decide⟩

def direct03026 : DirectRecord := (checkedDirect004.get ⟨418, by decide⟩).2
theorem direct03026_check : direct03026.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨418, by decide⟩

def direct03027 : DirectRecord := (checkedDirect004.get ⟨419, by decide⟩).2
theorem direct03027_check : direct03027.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨419, by decide⟩

def direct03028 : DirectRecord := (checkedDirect004.get ⟨420, by decide⟩).2
theorem direct03028_check : direct03028.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨420, by decide⟩

def direct03030 : DirectRecord := (checkedDirect004.get ⟨421, by decide⟩).2
theorem direct03030_check : direct03030.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨421, by decide⟩

def direct03031 : DirectRecord := (checkedDirect004.get ⟨422, by decide⟩).2
theorem direct03031_check : direct03031.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨422, by decide⟩

def direct03032 : DirectRecord := (checkedDirect004.get ⟨423, by decide⟩).2
theorem direct03032_check : direct03032.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨423, by decide⟩

def direct03033 : DirectRecord := (checkedDirect004.get ⟨424, by decide⟩).2
theorem direct03033_check : direct03033.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨424, by decide⟩

def direct03034 : DirectRecord := (checkedDirect004.get ⟨425, by decide⟩).2
theorem direct03034_check : direct03034.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨425, by decide⟩

def direct03035 : DirectRecord := (checkedDirect004.get ⟨426, by decide⟩).2
theorem direct03035_check : direct03035.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨426, by decide⟩

def direct03036 : DirectRecord := (checkedDirect004.get ⟨427, by decide⟩).2
theorem direct03036_check : direct03036.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨427, by decide⟩

def direct03037 : DirectRecord := (checkedDirect004.get ⟨428, by decide⟩).2
theorem direct03037_check : direct03037.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨428, by decide⟩

def direct03038 : DirectRecord := (checkedDirect004.get ⟨429, by decide⟩).2
theorem direct03038_check : direct03038.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨429, by decide⟩

def direct03039 : DirectRecord := (checkedDirect004.get ⟨430, by decide⟩).2
theorem direct03039_check : direct03039.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨430, by decide⟩

def direct03040 : DirectRecord := (checkedDirect004.get ⟨431, by decide⟩).2
theorem direct03040_check : direct03040.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨431, by decide⟩

def direct03041 : DirectRecord := (checkedDirect004.get ⟨432, by decide⟩).2
theorem direct03041_check : direct03041.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨432, by decide⟩

def direct03042 : DirectRecord := (checkedDirect004.get ⟨433, by decide⟩).2
theorem direct03042_check : direct03042.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨433, by decide⟩

def direct03043 : DirectRecord := (checkedDirect004.get ⟨434, by decide⟩).2
theorem direct03043_check : direct03043.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨434, by decide⟩

def direct03044 : DirectRecord := (checkedDirect004.get ⟨435, by decide⟩).2
theorem direct03044_check : direct03044.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨435, by decide⟩

def direct03045 : DirectRecord := (checkedDirect004.get ⟨436, by decide⟩).2
theorem direct03045_check : direct03045.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨436, by decide⟩

def direct03046 : DirectRecord := (checkedDirect004.get ⟨437, by decide⟩).2
theorem direct03046_check : direct03046.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨437, by decide⟩

def direct03048 : DirectRecord := (checkedDirect004.get ⟨438, by decide⟩).2
theorem direct03048_check : direct03048.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨438, by decide⟩

def direct03049 : DirectRecord := (checkedDirect004.get ⟨439, by decide⟩).2
theorem direct03049_check : direct03049.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨439, by decide⟩

def direct03050 : DirectRecord := (checkedDirect004.get ⟨440, by decide⟩).2
theorem direct03050_check : direct03050.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨440, by decide⟩

def direct03051 : DirectRecord := (checkedDirect004.get ⟨441, by decide⟩).2
theorem direct03051_check : direct03051.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨441, by decide⟩

def direct03052 : DirectRecord := (checkedDirect004.get ⟨442, by decide⟩).2
theorem direct03052_check : direct03052.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨442, by decide⟩

def direct03053 : DirectRecord := (checkedDirect004.get ⟨443, by decide⟩).2
theorem direct03053_check : direct03053.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨443, by decide⟩

def direct03054 : DirectRecord := (checkedDirect004.get ⟨444, by decide⟩).2
theorem direct03054_check : direct03054.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨444, by decide⟩

def direct03055 : DirectRecord := (checkedDirect004.get ⟨445, by decide⟩).2
theorem direct03055_check : direct03055.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨445, by decide⟩

def direct03056 : DirectRecord := (checkedDirect004.get ⟨446, by decide⟩).2
theorem direct03056_check : direct03056.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨446, by decide⟩

def direct03057 : DirectRecord := (checkedDirect004.get ⟨447, by decide⟩).2
theorem direct03057_check : direct03057.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨447, by decide⟩

def direct03058 : DirectRecord := (checkedDirect004.get ⟨448, by decide⟩).2
theorem direct03058_check : direct03058.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨448, by decide⟩

def direct03059 : DirectRecord := (checkedDirect004.get ⟨449, by decide⟩).2
theorem direct03059_check : direct03059.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨449, by decide⟩

def direct03060 : DirectRecord := (checkedDirect004.get ⟨450, by decide⟩).2
theorem direct03060_check : direct03060.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨450, by decide⟩

def direct03061 : DirectRecord := (checkedDirect004.get ⟨451, by decide⟩).2
theorem direct03061_check : direct03061.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨451, by decide⟩

def direct03062 : DirectRecord := (checkedDirect004.get ⟨452, by decide⟩).2
theorem direct03062_check : direct03062.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨452, by decide⟩

def direct03063 : DirectRecord := (checkedDirect004.get ⟨453, by decide⟩).2
theorem direct03063_check : direct03063.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨453, by decide⟩

def direct03064 : DirectRecord := (checkedDirect004.get ⟨454, by decide⟩).2
theorem direct03064_check : direct03064.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨454, by decide⟩

def direct03065 : DirectRecord := (checkedDirect004.get ⟨455, by decide⟩).2
theorem direct03065_check : direct03065.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨455, by decide⟩

def direct03066 : DirectRecord := (checkedDirect004.get ⟨456, by decide⟩).2
theorem direct03066_check : direct03066.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨456, by decide⟩

def direct03067 : DirectRecord := (checkedDirect004.get ⟨457, by decide⟩).2
theorem direct03067_check : direct03067.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨457, by decide⟩

def direct03068 : DirectRecord := (checkedDirect004.get ⟨458, by decide⟩).2
theorem direct03068_check : direct03068.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨458, by decide⟩

def direct03069 : DirectRecord := (checkedDirect004.get ⟨459, by decide⟩).2
theorem direct03069_check : direct03069.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨459, by decide⟩

def direct03071 : DirectRecord := (checkedDirect004.get ⟨460, by decide⟩).2
theorem direct03071_check : direct03071.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨460, by decide⟩

def direct03072 : DirectRecord := (checkedDirect004.get ⟨461, by decide⟩).2
theorem direct03072_check : direct03072.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨461, by decide⟩

def direct03073 : DirectRecord := (checkedDirect004.get ⟨462, by decide⟩).2
theorem direct03073_check : direct03073.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨462, by decide⟩

def direct03074 : DirectRecord := (checkedDirect004.get ⟨463, by decide⟩).2
theorem direct03074_check : direct03074.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨463, by decide⟩

def direct03075 : DirectRecord := (checkedDirect004.get ⟨464, by decide⟩).2
theorem direct03075_check : direct03075.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨464, by decide⟩

def direct03076 : DirectRecord := (checkedDirect004.get ⟨465, by decide⟩).2
theorem direct03076_check : direct03076.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨465, by decide⟩

def direct03077 : DirectRecord := (checkedDirect004.get ⟨466, by decide⟩).2
theorem direct03077_check : direct03077.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨466, by decide⟩

def direct03078 : DirectRecord := (checkedDirect004.get ⟨467, by decide⟩).2
theorem direct03078_check : direct03078.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨467, by decide⟩

def direct03079 : DirectRecord := (checkedDirect004.get ⟨468, by decide⟩).2
theorem direct03079_check : direct03079.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨468, by decide⟩

def direct03080 : DirectRecord := (checkedDirect004.get ⟨469, by decide⟩).2
theorem direct03080_check : direct03080.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨469, by decide⟩

def direct03081 : DirectRecord := (checkedDirect004.get ⟨470, by decide⟩).2
theorem direct03081_check : direct03081.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨470, by decide⟩

def direct03083 : DirectRecord := (checkedDirect004.get ⟨471, by decide⟩).2
theorem direct03083_check : direct03083.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨471, by decide⟩

def direct03084 : DirectRecord := (checkedDirect004.get ⟨472, by decide⟩).2
theorem direct03084_check : direct03084.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨472, by decide⟩

def direct03086 : DirectRecord := (checkedDirect004.get ⟨473, by decide⟩).2
theorem direct03086_check : direct03086.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨473, by decide⟩

def direct03088 : DirectRecord := (checkedDirect004.get ⟨474, by decide⟩).2
theorem direct03088_check : direct03088.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨474, by decide⟩

def direct03089 : DirectRecord := (checkedDirect004.get ⟨475, by decide⟩).2
theorem direct03089_check : direct03089.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨475, by decide⟩

def direct03090 : DirectRecord := (checkedDirect004.get ⟨476, by decide⟩).2
theorem direct03090_check : direct03090.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨476, by decide⟩

def direct03092 : DirectRecord := (checkedDirect004.get ⟨477, by decide⟩).2
theorem direct03092_check : direct03092.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨477, by decide⟩

def direct03093 : DirectRecord := (checkedDirect004.get ⟨478, by decide⟩).2
theorem direct03093_check : direct03093.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨478, by decide⟩

def direct03094 : DirectRecord := (checkedDirect004.get ⟨479, by decide⟩).2
theorem direct03094_check : direct03094.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect004 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
