module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block002
public import DiskCovering.N18.Lower.Residual.DataForce.Block003
public import DiskCovering.N18.Lower.Residual.DataForce.Block004
public import DiskCovering.N18.Lower.Residual.DataForce.Block005
public import DiskCovering.N18.Lower.Residual.DataForce.Block006
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block002
meta import DiskCovering.N18.Lower.Residual.DataForce.Block003
meta import DiskCovering.N18.Lower.Residual.DataForce.Block004
meta import DiskCovering.N18.Lower.Residual.DataForce.Block005
meta import DiskCovering.N18.Lower.Residual.DataForce.Block006

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData002 forceData003 forceData004 forceData005 forceData006)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData001Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨48651, r"2mw./0RsGs00G0O2L%KIMiL7OfMhl@1#k!/#@qhY&NR/;KRme4v,8[#?N&5etuH+CtUwF=:sw3D-#$[8IG(k.&L!/y?ZSc;yx=M[FF2SNo6qiUD)alR+p7:a@VV,lzP,Hq0rRgvxR=TX**!g(uWS[lK*j;K2;8L(f(synfVwC!]mthR5_;9FX4[[ah%$l#3VHC/B):MF/Yaku!FH@[47Y!00j*coOc2dCq6Y9m[r6.%zWD/Bo&)$Q2H6z1xs/zZ=S?qg6!)G:7oP[O[v:2(H,PG?:NuZ~6gBpMiGlk_J&gg:-9-xmg/.rJdsTXH0[uQ]&jjKhgl$T=t%_Rfbyfw0uQ,~(x3LEi]Gd9hTKR[Ro&)$#@)hio!k6#F-S#F~aDq7H2$ev%t)Sr/&4@T2KZ&a?xm$VQLwWGE!;3,(12@(.AlfbGI8qe&Pev].3]:.@fv&7eMZjs74Rj#lH35WV4XYNzf(s;#Ai@ABq):)9R0a[H[mB2mAYYq/1]natxHD(o!5Oj_3hT(cOU#EZt0Kd+9aiB!Pv,6L4?-k7gyyWP!VsLB1]DH8@eso53gqTP4H9!ALMqF#kZA*$=sJ%-%Mnx:IfNptYA7&~iV0T&Fq$VIX4sCP3hW?j;9H^VR,VdvKTa~g@n(HKpAuBH64kaBgG#LHRlt:.iFhEsCaA~e21Qx+jex;t*q)%5oD%hDITrK#1saqPWkEV_+kr1Q67WRqPdym1x6-$m0WT0VD7h;ex,73gty)$oO(JsvtOHtAmz#OOY1pc-OaKNQ(8DwV/=r=?rHd$!OTuYZ5U~@Z8L1Y84EYj_EvPeL0fk!DC(Pn+dJshpV8Sp7i:(G^#q:io-5Dmef&oX]eYJ=J8TKRwDHS1*O@(!~8MGrtZ12ldRN3Bo!:y^rASr+V!Vt_ow@@TBCvX?5Fcw.QV/Ezs=EBFQL:Uq$g=S^?O]M#8I,5(+7*)SxYt9C+IPigVAj7B/u*+mig.KXiN_@iG)f0~bUWv%oqUL06*IYI;08-.~fz&Y9AnHdJYk4+?Xpzm;aaih$iOdI8-zSL4$z!?R25/Zv2_q~vsDPn?hg[NiKvMt#;d72&[ijtz2DNio33[dlbJ+gSOaKNQ5W@S9iy%_PFMz@XK!?np42WrxVlpS%T@DJxY/dGJ.?u_4#g^#cg,9?S0_8sVD1m,XWEf%~.rprXL.JcvD(kWxRTH/jsf2hEG]Q)h2j#w&o)~IABHk9)T?9GB:aNQpIZ,))VYEpBqS@:ntzFhgK@X[XL9F^o&$1M8Yd+K(kVABE[y^*VFMz@Xx(EdklW5i-(uNEm6igx=/lo~_tHQ_u3#8yMg(q[_Y;o-P#sdnxEQxu*f.!F]Xq19Vd08=_]HzQ$q(w3UB%/T=HlQ$qB~?LZ5J6.DZ#bJ0DxnOrsQ%)ig.h6U5W@bC22epHn&2:?%]F(Z9^/w0i@a$z&y(znlq_1ez,w2n97=QWdiy^YK:el(Wg4,HuozYCr6p1(e[H[VKeAG?pV/wbSG^/e$eF,(fa-].R,((1CY5~ILtKHZNVFhvgwli(TF[5ZuUs^BSfU!@0o7ktyg+d)*bb=&mTeH&%T!2g-SH.qbciSB@kh+xmhJ-t%alQ?-S#Iz;eH4b]![E9+$H(6=?Jz2cGbGP*6t+v+?hD:XeZ^24G1ffplcNch&7V??;zA]16te~8$yOY6%j)wHR_JfTnYKup=J!8I*ImZ7*+#jOV92wXmCK(B2l2ihNMz~7)AzA5Gyv^%$4#)05I$dWJn5Nc4e:@G6a/i8VnGl60jI)e%T30()9Cbv#-Hz,ViEWe9dCr&t~3U16sjsAl5*xAO,&tV1s!Qmz[n[B3?Zn*ok=8f^&Q80EBiRmqYpyGN8WsqOfL$1]H%=5J7ZY7#BeX0_4k[nR&p(Aj$^8nrZ@Gz+qTL3P3KXkSdNOAhIYhKIDcNs,qBs1]H,@L4.+4p+N/Eln_!Ym;Wq]n(G4yz+qTjD&QARL4*)#HdGQ*fWolL115iY$[E6TrUMATpfG^Y6?B]2?ZTp=ED$]!2r%e^4V~3jy!g]/[MUJIzWBbp2DOLT25N!K3Y6AF7*,/?4AKU$dW082NXU$iCmUZvla+s/S.a8p+y@-OO(@AyDrZQ=VOX7/Z$G)fwy?@^z^ya[b*T:I0fl0g12&*=Vzzd)AZG!E41o~C3?D]mzT&w.])+,ii&=?Fbj$[7/s&3e#VH0.&[=Pl*0Fm$ub/CH1@(8RrTGGjooE=M)?&(x(1MtNY6Wl@XR0bD=H191kp]vA4InV6BCHvlR(q%n9^479D:Q&z%V,QK7*-oDkPE7CDoy7CR3%g+&$R-#U=)w9f(#=M.z=&j4IqX%b.i+?XX;Pha2QrSl^c,1gkWV1*9.cOma+Rk/6[vFhhJ#nR4~Lr1z&;8NoydqXa*ISB(Os)15g,55;aWuX#s@1I:@w:K)PNGlF*Df+R:4KQ0U1)P;SgM3qgLB1FFd@2lYViHK27K9/JM[5kwtI1FFfbA/W@NF3?LB+6PhstAnXTbV1ajI-=[2P!1.xi9^z7$_JgC]pJG,*~VpA!m@JI)@,+;QP)y4X!.dpFdEiZKpCnBR$FNc(gv?;gcm?!&Xp0KrS0jA4!eCXJTTOJk,0DLzc4R8(G7Bv:ay!eAUK.V&lw5zFSMmd].sV)g9s@rkT9Mgfvy[1ScbXQCWs6tQvrnt=LJ+vtxp8:7-7/KgJA-rAQ)6gOH:Rqf/aV1$@QbRkOmYWRPi%[()9s?U=)xG3s4KBU=)N)n5ZPA0flC?fuLP0(gZ.td[h.k[:_=vH35WyFs$0sf*5CDfWkQ;s]-wQOIf^9FF(D)N.jpYYJ.].l6rYBoLX+D3fv?MA(kuyq+$#:a,znGy]f$Wy[0*10XzT(Uy-K!ugOnZ81nmAcreuX:I:lBj4RKlS/Fd7s2IVeI8q?H*auP&(1WQ?R8&bIM;rNx5ZcczCB8t[.a[HJ@SBUIreQv-eNZe5P#8vn3eW9J!a(K&-DYEN2xE=FVGs/kK(#eMIk*fff(oF9fWkmBsq2Or!gE:-QSU#zh+=G6Q*46]@ORijO~zL3FHAebj7!g^+7+sA6Tkp#,w,oER)MS%x**n7PF9C%Em8(BE#Padv@Y(?HSH4B&.WrGRn-&xYWg77=Pt-4s1?+_tSo?Dz+qZN9RyBGP/SOIAkD%PLo]JISk;v+fWow?d)9w%w0bZlKE!9w0~^B?u;ADET=)Bjkimoy1Pj3imdX*IrP^7f^6B$YL4+0%8AM=lG62GmA[oAZ:H[Qv![f_Ez!Sg#AY_^M)^CN,05I)77+;wDY8JJ+AX=~LL6i@,rL[C?VbCi@vIp*9D@d3Pje&,:V,5&1z2pWIB&$/k3j*l)QXg5I7@vYZaZoV95;a+QC;L8.kdo4aT+]].frhnf4hY4Mhz1nnQcE*^*Hr.805I)d3!n+$!Vx8gv1@[3=Bn&tK;TqRVLrqdS+(V0cmO:+Ziy%YVcOlVKoh@Kfh7zVYh1PU2;E$jJfsMNxm1xN?d/=Xwf(Fx@zWvu3!sKLg%C1/ErD^Z00th^(m-To!)zOa=BlFOT;P-Y(zYvM2r[d=DFR^j+*AsQlGt]=3_Gd$VNyLLYhqhKHG:YeJ,9BB!h:.urhjPwxRQkEb+g+R0_8AdYK-O[NmkQrxDpbu!h^WuVVP^JwObyrJOC112[qsD;XKAu3E%*dl8y[=w%aD4lzb9Z7b;&_AXG@6?ZQXDlo1ssK=rgeUm]FNh~]c)b+/n80_9L,!I]9cC@u?xl(Ox2zS)#_,~cu4jv1f]%Qnz8EuBOf#sga12x4kPz)n+hvd0Z?+,-vyo&W.5XkfYks0.+n?/;+sy#DtG#];2cDh3)LZ5o6602p=X3=[,n*pVow.AHknzAfRGy!%R@TTa,.+#l7tjXnly)u~EDTC]XHtwBSL1Fqd^!T@EC;E^RcEJ4(=d;Fcs;:sQn+Z7e=&CW&VLu+/nd/9m?+f=i[-4rP;Aj?093Y$U.,vk#$tpS7*7exjWq%dIw!CTNlH9mzNZ#LVa!lwvr7,N+HZOVYcFiBST=I(dDw1C2*mv7eHKu,V!i4~zD+tvh:0Fv$gBp;akod[09Ex$!=00R!,V7dUF3;UW:a8_=[PXGoV4bZ~;3@F9j7y=@zCAhAJ8NumXbqtZnyb=YTh(ppuHMr?.slkU@i6!7LbE=RDI.8tf@U53sV+7=Js&gM8nZU:cPG$(t7c(w.Yl*i,134HCYe;qgP*BLgF5=lJfSv#i5+n]pr.x5Zw)^/2-LYIS,Bqqlb;#N;*X_mmpb6jr5j%z?K~#crdG_/!w]4kC01bPNgE#@s4TM^ahReFqLuKDwarW;]Qvd.iAx$DcUN(W$FDl?bx1A7m08%=Uins!J?so,3de-Y1y]Ln!0Cn7r96%Gmz2RXDtq3_o)$v4P,!v8~U?/c&ki/9:#77RY.t@D4o&W.5xL~:fs0.+nm2%emzaVP_K;Hj+DF~M6y_v3@s//FFB@zNw@R!6S]al1g^Dr,A0oQXD*8o!h7J.^,$RO%qWWZ[pX5dt34B*$U:rO$WP-1FRe&+560G.F15U6631gJIP0f%$9T:wu22t.h:;t0+13E%+Dm2MbdOd88t;hi$+00Um.V9o%Z4PhDx2D1pXx(kHSDS!ai=i~zoT)IpuqFp8z&vZ8o08ao33CwX#;uy~H3E%)Qp=s]f:VU!!PFG8CxHB?F3WO3!rBQ5&)%dXK!Tv_m=cSIQLgzB[4As+IL.3s9254et,95x/6u.ysVGJ[ssJN9tcmO5)jENEgn1&1:)Z9*[JOB(mF~NiZtBO.%n_LS9DpnA^FyM:04hZ##p?O+~pkamJ9o5[c0XzT(D]#SdEl;Oj2[cL=9^H^-xV/Fo01P]/h8O~P7?n-*0flwf#=oNw5Mdy4f[K_L6F7!MR9UsTGpskmFvH0VC7KcG*W6_@9DD]9p#])G7*UKp!sAwuqu[RRm=tA20,(Y[EQ^&f)C=32mb)8[Kw(vcyDN=dl#PJGXd!+GBn%[EsevU;$7qs=!b=G9DF@!yXhFmg0^@V;,L/Q66TkuK4T;w*,m=_G:mQ=,ataRJ0DSjvA@N5R8@1Cg4MFn/3@G~F/mK~Egl_PjOp4HEZbw8j022Q0A(]Z5[q/^n-3Am=m#%H#;sezn;&]:X3E%)VoRS*g,Q1dx^7,:ofs[W1C^PPHK-VMuo_n~^3?m;d1%Y&oc;el*s0.?Chj,T~08an[gp=E]l+*;gfWo[[S@qJfrHKM&UxFCoB2qo5Y/l1)0@9Z~OkgmtVM=DXYQIXrqhF;1t#~&q3L-+tFhQ&kU?Sy3Evbg(21R&xP^YA;1wn*;X%Ls]G^R0966N$m4B,B+Yf:^0P,e)$,tn$sfSv#hXvRiBgv=PWLS^L?k8;Ub=BnFdrw3332~dpbm1dMrE?9&XJ@-K0kcc4OP-1l)kqROP5eOT^$+=*ccmNDLVS;xapfH4VJ:?]90XzUF8d1Xx;wOogcTCP_;/I(53E%)aI*uCPhRp8JLuPqgd6zw+B4Yv77n(7vnBmq)ZO?I~zyM+13:QEX0fZpeuR7/Tm,?r?E?45&h8jSSh4~VJLXjj]7)L~f?X[FAM8*RO1]Er%H8E72]-xvl3;vQUz+q4,VFY5v(Yh5t6;ib~1eBZx;=H)(3E%+3hCL(*,4eLN02qDg!Gr,kqSO*m0_s7R5FjUj%0!4vssji:hu*c(Koh@LK@wg*:)5(IDHE75R-1gHMMAAYu8~qP00R#84nTmOY6A$vVP4(R7*Dmp3yk]2[w(RWv+Pe;#1BMCA;f0tmIz~zV2FqzW?pJO7n=[lAVzJ7s]-wPVP5UhyEvV^0O$#w(&[L20Ab$s$dDAk;wMf2&I1bfACXzWlu1YtR*!*(=ZC0]iOdES5M3Vg3=Cw/5:qtDJL0,?0+-]]AqgoGcTcDcV*!PHfe-QL7-0i%5;NIkJLI~B0+-]]3;YUXe78_kzt-hUFkuH(Fz[bBKF~114Eqqnqqfll1WLeRZev0dzH6ybE^Gx342N^f+nf+#Shx%*J/E$FoWNmU+(2QdkQD&*$7+,SKmh;XTKX/lfs#%G8KNQh7&D(@gINj&R-Y*P0fl[x0$!qbUb#.i:y=k0:bk[R6F3cP)Hhvc[%r5:264fxvtY/.0_A=;ARI),b5Mf@xC^*X)~XWtz+qo)6c^XAfcg+!p=u+)3WEs(aj+OvXn#SVqCcj$ZGG2V5Nj(2GSET1n+O=gC.9tSE65;5UwzkVFs#9msAZ&Jy;z&7K[S!?/s@fl?%lq@TKy%FuuxeafY!eo7^W3_2DE_+Hj6BbDkYX^X4mC*v/dWsa)eJwq0EYc)%o3y10:uGp#-)x3;iUrewSpZ-#&cQDGEQ#7CM1Lm3j5DK*9(t-Q%;74C8@Wc3Os702p[c=+1W;YqMB5kAT9z4lN*GiGhZk,JYT-00tfV)QJI1-@Vg?,~f]Eh8N%of/Uqfck@0d1n:YDlEVeiRX^^~3@JR_5(1b2+UyTW0f*n+Nk9^8WkH7/3@JY0/mK~Ege0MY&9:6*Zrw$800UnCsziXM]dW5VQt%j8u^h-K;TLmm^J_l(OaKNQ5W==s54h9=#sdm~ofkDkfQf-I0e#A&FaQ]I3?F7I/TI0zB)S1U@yTwUgi9fXebS(k02p)w1.(ZWV+gIo0#Qy!;bd(=03an4Ku6uEQvd.4f%76j/nDJ23E%+8$c[o827Th7=BkQe!v)X-s3!.Zj1!y9?ap+F1uy?@*d@8L3V]#3hCXHk$kag;RDy9Z4uLPe0Hy!~0^-S-K&RhoPXGajgmLo#Tkq8YfB;gw7%qS(0^,OrK*!(eQvd-nfh8h9s2cnQpWEOtSdHkHo[aBLvED$(2#.*Zj*2~[5=XT[,r3NpfvW[P3?fE@E3?BIU-zN1g$N#trvWJei,4RJ)D;aX43cn58pIpHrt_bRcftm6i,6XVueG7V0M-(:33@MVd_v-OY79RMX9D-Qf;4&@:[hKk&$(o;IR7jffT?Fe[,Y$c00-[1P,XafNEpD?fY!34S!Qr8h6p!/1QWc1+(iHo06-,IgHOcJo&W/0xM0ozv.+bf(FU[M8iTLJAyz~RWC^1L84ZvdYZ3!pm5KCFN_&7k09]!FVGwCZK:TeW.iMAxA#Z]h,zNhNZ/7^aB7Q!Js~~3716d#$L9FC0p&RlvGnatY1E6If6Pgg~Dvv5MVbGEJKoh@K#~=TR.D8wpC4N$mCNLV*eM1=2kO7*mepaKI02p*81.(ZW0SGfg0Gzd[DSlpz6EK^AgoDKm&WwZ:XHH@&6~8k?b+9z5hLmsyBT92uP@g-CU[l~Qx.$VPOMXTM6~8&ls9gN*HP*n@S]m]I/#6:LtwQ(bKxZ/n)&^qMR43FS?c5c*0K/h!Xn,exuu;#%P^5llG0nl7nh@fmfWj&XP^?A,F0O#Xuoz.i6%AjbgzH/e1]177#hK2r[xFH@bL:fM5l+Ke!GsXQs/Lkv@FaOsAp.BPbz5W%7*DWM8$U=]6Zi_&Ai7oO3;Tz3g-sDd)CLe13WpEUhD7cI5x;^dnz9257*slbI1&dij2B21kthL%exAlJuozT3&/@hb:M8:W0fj=;SCJrZ3=C#PY$8bLR8b[A*P,+EASr+V)*zRWYdX6Ce*I+,4B$1WX=XcJxp2_5HHgrL$es-wK]*J;sDS,#3#H&N!a~1=P/bgc@0=0~fWo2+0K,u^h):tp#O4DE2:OwE0^.#$VhktQx-QYOEEWhLg+w:(yy9-GqQn.RVL[WAkJ#8i&I1aF2.]F.XfWafg$O2,HlGp!@Edp]fWo3HN+2$mbOsdysE+,e3#MQ&g(1R@M5@_4sF3_o3npOn!Z/=oP%6^Q@O$@ogqEUH!XRIr,Ub+ewyY$l7.Cfg5Q7Zt!:AGl$L-F;HwGO.Mhp/tD5wl6*X_9@cLp6qgiv835^Zr%VKhlWoc+x_/ip(eDwk*%Qv(eMYA8Q,XZKhb#_tiavI7htTrk2UswlsAgK5wtVMvCc1Tn+@]pCPmU=)krgV874G0F&E7,B~Vb[UOtg6RTptr9p.dFj!/zk5=o@zWs4Aa!RG?,dQRFsQ8kVbo7x;9K&H)CLe.3X2clN.[)ZQYYwQ5:ap%i%-NGK-8oiIRdXvLJT5^#iaoyxA16-djW+,Z30T76-FIM;f0-2Ob77iISur$03ZurPV=XKpNCQ3:g-M:SHP@YR[bBae~D6Gi&pDi5Be=Y2m+V=O65@9AP/*+6#Qxc$Q=6/JxhIiB8WPk9aLR?H!3G?:^gfq)mXheU7N#AtIzUm@wuaWYXPlAl87Fl$[u$jp-wnm1NoF3fB=H]rjZ~i+d$S3br5SjHK=Y/P_EM~hI#g&iTw&9zyNE_3?l+Mo]gcee=cioFdEcj5l?xPvW,5,=N0=mluEip]+$y%-4rAjNf(;:Ku%DC^FZ=W#pkDD%KoKJ.zO(V#qWq0?kBMu5ZqLZqci%oQ9Xddrlx=.YW1mC[PTz@uRsI/5E/k;JNpy:JAmq/$N=P~/d)meAKIcoyau%zOF1)%aY3y68qcy6aBDuqCon-rw=7J33=S9gMQ0OOfWm_P8lT*:iHrsnr4F)+0K$_dh75Lyt?L_8O2A/Jfh7.Zdcp$/7*uS3[pyP$0fi_mWgvdk+W!4l./^ncB4m&k!xRC96#-_0mZNk02rQR[/M!Q/b^IEkEI/!Dd-B#boq)olAesna7*PW#s[^^?udj,Z2l(hJa]-YKtZ?$MGAr!;Dh6nfg+~^pRU&TzJ@8C-K3hn,Gu]+knt%ubAR^5RC-8^AYXQ^qs*]f*i_F4LQO*8_$Qr@FLI)(]C@yxv0^/-1M=RZ.T[K]FN[HDlKC41.pIvpAf3k^p=EufjghU4ti,78&f3~3ru$.I(%Cs4C-9&%3)q#Zj/A*m)z+qj4,%,rQGip3PS@ui*B^,[%P#8o(:O8-U1]K&aH3XDw4x[ilppc(~C;Zl@sHJ9!H6Gvc0]r^8!39$7Kw&g6sQUk%pWNVK9Ah0,xC_6Z!vr(U]QsqJrofV=BUyqC#_omDwE/@:!lVQK1s[vK)FFNdL4-lw7(ooM,%Q^eqCFyp9Ux!!0Zae_5QLP8Py5sc@5%u#O&M9lDP5bUgW0.N?n,uq1uy?@YNHI$NB*dtYXOBwrt@=eb;pA[q$~fFDS!aiju:Wu8UNahoxovIV.C~K*0@c.M%qvMdPBee0+-]^NMVL(h.E@$25/ZuX,Ix5/yBnObcuKZ1uy?=7()y&6z~bq3*a!RUxEQd?e5s7gA8LscttWNDn+~l0@ivm9[n9Z3XzWi4Mgq(qE#LPB&tAHNY]YQ$twY?N@ZMTfbNNY0fk8C0$!qfL(*T3mlVGs)_(vD)?Rm_0,p1V0_7H4HJwDxBJeHrOW,i6E[k9:C5knOGNFSAMWD!p1]5PQ9p7YF3X)F)fVxft*SzlZ/A=gz2r!p_H5MSs861GZl8*zOg:DZ=McW;%q?rR9keh,?Aev2_gj5n#&jcL,Rs#x:j2I$9Qd1#Nyb*K~*f8o#C0YpyK@x-ZNznI1VW_^iXcy-T4G1WeKw%LBq^3oKkt/_0!bFHL-Dab2R,I-HB1(0Mrafo&q#~?XK;YF=VIWKx6:7?c,F=wg=KMF0U=)mPN,*RPVZ?]-Ht.!=4d5[TP$C#)7)8P9gb?tij^H6pb?]8N3?-(gl9CK1b:O;8y1,#l#CmH#rGp6qp=)JbQhDIR$Q]68fWnm_%hP*]rxy1h)_-HvW]=;2X8u5kyjV~)bd/IWDo]Kd0@nI6=sNDdyc~2AI1DOKat&wquwfuvVvt0.Q9K/V12@ySqzHovK@y1TdC(Y1FsVlH3;vHR09$#+7*4PP5Meshu:pkZ-4q-I:fNLY)TDSm!Uga!FsP9R?@&eL0fZKSl&/UKo&W.57+^?po)EkSd.GRMF~a.bpkbteDc%u1:YN4=dBCg!U5NOVCXfj&ct+wPuozUR3@Q*Uj:rrtg,WM]!yt13ut9VX1Tn)fg!;eV1]1EqRlFs3:G%vP45iuv(r7S($Ar#.@W?_UVd.:;E1na)[=9AfgojTvp$1SvKGL8tBiU$0)%BLf+r02F?Wj6arPE(:v8j3RrF+7sP&.I;TgQOcV(@ie4d5[TE[l25pdF0_Smi6Gxa);f3gN02ODBcSaXSIkDifMOy~I+rFsWwnb)Vf_TC/Qos9=v07[P~y2DL374Jv[$PY(h:++GBRT9&U2u0YlUhPeVEMjGS=[$tAwHIUKi+2N~*&A=9;gf=?FU,4ILC_cKrw^H*i]csx82C!QzfH5WE8s_I6h,-l]xPaDmFdEQ-ESo9;ONWOJAYTJD3W*SGnZVKmkg@XiOP7Z(PXGaj3=_])bOsQEDqTD_X#*HC=G#T1mv0W.o&W.5kD,PDg,geWfWIRF7,:Bmx([Vh6)#:M0@v-/m3hFVJza=iKw%ILrTfF=kUN0FAi4,J7,64i!U!?g0_0naFdiSf9P9/aLpQKPz+ng(5FNt^0_7Zg4@UyzFF&-dOF-yZih~Y@-tQiK0AbS!7eEuhgd$4_ZxEdU#tABzkqkXRhVp=iVbsNV8U=oZQo$vt5gbas0_7bW2c.yvS3qGJ!lpySVURh16d.^;0fca#nJ*EY]oVr#2q2Gn0^,M7&9E=hJCCJG-OSDL)XI2_vIg)P8psg@L/a~Lv.9$7Vt]6?$dd34=hQX@-5Dh1v/y8SL9FXDu;DlPTM$l81@7)P/_COfiEbhT0f$V,T:wu25R8m4yi9Zk7$xdv(wP^pma;!gXFN=GcmNDKBZe3Pc%0_Aut[+UF[Ccs#7HGF:7emF3E%)QFpd~tMdE];uE8Z!bz5Lz0FV^#klhqqCjbNm*QS%jfG2.eK,M?BL9B]znr]?xM8*SJK3HV7*HBC2(HBO*sjBf+XWrmu2rz._S:6^wFzKxEpb6jr5SNAvitd2I0fkL:#.oA#Fkv8a&+QQ-g0b3L$4S*S:rlfwGps[l1TVo1Lo6[EAF)i3IH,20H8x%:L6mF?F~J4U[hdcaRN8p51/27]l=mx3#gYKRPJxC9l_)#c5M:(#1./C[QSL*bawT9G2w_oq#kW9Vfrh5*h&B)_X#s?q2$Ia-0fZ1[oDUZro&X6hub]#JhfXJp08an[1e7pcoNpJNLN*LKNsJgGjcz/o2[vdH@d?dQ!lxs_2xE@c1]7lsE5,,ZGlSBnK&UW~!zK!~GsYJ]k%JDW-z^gVC$t6:ho;)%ASZwUib,a0-~Su10K;O*7(f%i+VPR_O.?Uek7gt!2c,!1,0@v;Wnf]cAdhG-/LQ[J:EQ913E%)Ql7.VQ$:Te~OTi?mEh6AZG6?aXjSh#V0f$dVAV5z5!Gtt5p065RK-8)^[2wMaSD)I2)!2o($teNpXN?uG00D.jFkJvo1[w0vd%SCO6BrCCoCuzIFw#b8bd1t)I($5A0(bxnBL*1~c,rU-ut[+-G=H,wq6~0BH#*;M1^2=03-]d.bOsT@s(rj~3?mv!9R!qY4xf)40G.E;0^;/UKVCSx^6B$YL4+8@@F^f7XWX#)pkand6Q[ziaM2ry;-M-&z6Khf5+K+:YRCo?.C_.[!Rb?148Sm^AdFd=c.AU1aADN~,9!b@k$_RG.Ex-O0f*EPNRSi25$O#+9i0J$0_i0CM1ZCMj@(7~2d7YHg8)weaDyB%ym)jN06jW]g9rk6LmoW7JOCb=QNe=(yn1vJ01P?Yg6INx@V7I+Vbu;KDv_1UT9O*W?pPzE#6X/8svz.47*$_y!xEBUk=f5D.MWT*0Bh7mGe8u-@n:PG4j^S;ZBZwX-~,_SN(Q/fkS:be25(VEH2@Zlu!saPyn/KY044g1g9rk62J^K45yVT$HR:^*-0fRW&5.MwYa_c1)5vEKfCD$EIBS3:knV#v12s^Ci$VD:Kd49qIzfo&9Y:x,0Zae_5QMymyoq!McqFQil$-DT0V16Q"⟩

def directData001Forces : Array RawForce := forceData002 ++ forceData003 ++ forceData004 ++ forceData005 ++ forceData006

def directData001Force (i : Nat) : Option RawForce :=
  if i < 350 then none else directData001Forces[i - 350]?

def directData001 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData001Force (decodeDirects directData001Payload)

theorem directData001_check : directBlockCheck directData001 480 = true := by native_decide

opaque checkedDirect001 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData001 directData001_check

def records001 : List (Nat × DirectRecord) := checkedDirect001.rows.toList

theorem records001_check : records001.all (fun p => p.2.check) = true :=
  by simpa only [records001, Array.all_toList] using checkedDirect001.checked

theorem records001_length : records001.length = 480 :=
  by simpa only [records001, Array.length_toList] using checkedDirect001.count

def direct00700 : DirectRecord := (checkedDirect001.get ⟨0, by decide⟩).2
theorem direct00700_check : direct00700.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨0, by decide⟩

def direct00701 : DirectRecord := (checkedDirect001.get ⟨1, by decide⟩).2
theorem direct00701_check : direct00701.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨1, by decide⟩

def direct00702 : DirectRecord := (checkedDirect001.get ⟨2, by decide⟩).2
theorem direct00702_check : direct00702.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨2, by decide⟩

def direct00703 : DirectRecord := (checkedDirect001.get ⟨3, by decide⟩).2
theorem direct00703_check : direct00703.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨3, by decide⟩

def direct00704 : DirectRecord := (checkedDirect001.get ⟨4, by decide⟩).2
theorem direct00704_check : direct00704.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨4, by decide⟩

def direct00706 : DirectRecord := (checkedDirect001.get ⟨5, by decide⟩).2
theorem direct00706_check : direct00706.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨5, by decide⟩

def direct00707 : DirectRecord := (checkedDirect001.get ⟨6, by decide⟩).2
theorem direct00707_check : direct00707.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨6, by decide⟩

def direct00708 : DirectRecord := (checkedDirect001.get ⟨7, by decide⟩).2
theorem direct00708_check : direct00708.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨7, by decide⟩

def direct00709 : DirectRecord := (checkedDirect001.get ⟨8, by decide⟩).2
theorem direct00709_check : direct00709.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨8, by decide⟩

def direct00711 : DirectRecord := (checkedDirect001.get ⟨9, by decide⟩).2
theorem direct00711_check : direct00711.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨9, by decide⟩

def direct00712 : DirectRecord := (checkedDirect001.get ⟨10, by decide⟩).2
theorem direct00712_check : direct00712.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨10, by decide⟩

def direct00714 : DirectRecord := (checkedDirect001.get ⟨11, by decide⟩).2
theorem direct00714_check : direct00714.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨11, by decide⟩

def direct00715 : DirectRecord := (checkedDirect001.get ⟨12, by decide⟩).2
theorem direct00715_check : direct00715.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨12, by decide⟩

def direct00716 : DirectRecord := (checkedDirect001.get ⟨13, by decide⟩).2
theorem direct00716_check : direct00716.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨13, by decide⟩

def direct00717 : DirectRecord := (checkedDirect001.get ⟨14, by decide⟩).2
theorem direct00717_check : direct00717.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨14, by decide⟩

def direct00718 : DirectRecord := (checkedDirect001.get ⟨15, by decide⟩).2
theorem direct00718_check : direct00718.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨15, by decide⟩

def direct00719 : DirectRecord := (checkedDirect001.get ⟨16, by decide⟩).2
theorem direct00719_check : direct00719.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨16, by decide⟩

def direct00721 : DirectRecord := (checkedDirect001.get ⟨17, by decide⟩).2
theorem direct00721_check : direct00721.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨17, by decide⟩

def direct00722 : DirectRecord := (checkedDirect001.get ⟨18, by decide⟩).2
theorem direct00722_check : direct00722.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨18, by decide⟩

def direct00723 : DirectRecord := (checkedDirect001.get ⟨19, by decide⟩).2
theorem direct00723_check : direct00723.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨19, by decide⟩

def direct00724 : DirectRecord := (checkedDirect001.get ⟨20, by decide⟩).2
theorem direct00724_check : direct00724.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨20, by decide⟩

def direct00726 : DirectRecord := (checkedDirect001.get ⟨21, by decide⟩).2
theorem direct00726_check : direct00726.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨21, by decide⟩

def direct00729 : DirectRecord := (checkedDirect001.get ⟨22, by decide⟩).2
theorem direct00729_check : direct00729.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨22, by decide⟩

def direct00730 : DirectRecord := (checkedDirect001.get ⟨23, by decide⟩).2
theorem direct00730_check : direct00730.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨23, by decide⟩

def direct00731 : DirectRecord := (checkedDirect001.get ⟨24, by decide⟩).2
theorem direct00731_check : direct00731.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨24, by decide⟩

def direct00733 : DirectRecord := (checkedDirect001.get ⟨25, by decide⟩).2
theorem direct00733_check : direct00733.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨25, by decide⟩

def direct00735 : DirectRecord := (checkedDirect001.get ⟨26, by decide⟩).2
theorem direct00735_check : direct00735.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨26, by decide⟩

def direct00736 : DirectRecord := (checkedDirect001.get ⟨27, by decide⟩).2
theorem direct00736_check : direct00736.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨27, by decide⟩

def direct00737 : DirectRecord := (checkedDirect001.get ⟨28, by decide⟩).2
theorem direct00737_check : direct00737.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨28, by decide⟩

def direct00738 : DirectRecord := (checkedDirect001.get ⟨29, by decide⟩).2
theorem direct00738_check : direct00738.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨29, by decide⟩

def direct00740 : DirectRecord := (checkedDirect001.get ⟨30, by decide⟩).2
theorem direct00740_check : direct00740.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨30, by decide⟩

def direct00741 : DirectRecord := (checkedDirect001.get ⟨31, by decide⟩).2
theorem direct00741_check : direct00741.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨31, by decide⟩

def direct00742 : DirectRecord := (checkedDirect001.get ⟨32, by decide⟩).2
theorem direct00742_check : direct00742.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨32, by decide⟩

def direct00743 : DirectRecord := (checkedDirect001.get ⟨33, by decide⟩).2
theorem direct00743_check : direct00743.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨33, by decide⟩

def direct00744 : DirectRecord := (checkedDirect001.get ⟨34, by decide⟩).2
theorem direct00744_check : direct00744.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨34, by decide⟩

def direct00745 : DirectRecord := (checkedDirect001.get ⟨35, by decide⟩).2
theorem direct00745_check : direct00745.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨35, by decide⟩

def direct00746 : DirectRecord := (checkedDirect001.get ⟨36, by decide⟩).2
theorem direct00746_check : direct00746.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨36, by decide⟩

def direct00747 : DirectRecord := (checkedDirect001.get ⟨37, by decide⟩).2
theorem direct00747_check : direct00747.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨37, by decide⟩

def direct00748 : DirectRecord := (checkedDirect001.get ⟨38, by decide⟩).2
theorem direct00748_check : direct00748.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨38, by decide⟩

def direct00750 : DirectRecord := (checkedDirect001.get ⟨39, by decide⟩).2
theorem direct00750_check : direct00750.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨39, by decide⟩

def direct00751 : DirectRecord := (checkedDirect001.get ⟨40, by decide⟩).2
theorem direct00751_check : direct00751.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨40, by decide⟩

def direct00752 : DirectRecord := (checkedDirect001.get ⟨41, by decide⟩).2
theorem direct00752_check : direct00752.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨41, by decide⟩

def direct00753 : DirectRecord := (checkedDirect001.get ⟨42, by decide⟩).2
theorem direct00753_check : direct00753.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨42, by decide⟩

def direct00754 : DirectRecord := (checkedDirect001.get ⟨43, by decide⟩).2
theorem direct00754_check : direct00754.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨43, by decide⟩

def direct00755 : DirectRecord := (checkedDirect001.get ⟨44, by decide⟩).2
theorem direct00755_check : direct00755.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨44, by decide⟩

def direct00756 : DirectRecord := (checkedDirect001.get ⟨45, by decide⟩).2
theorem direct00756_check : direct00756.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨45, by decide⟩

def direct00757 : DirectRecord := (checkedDirect001.get ⟨46, by decide⟩).2
theorem direct00757_check : direct00757.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨46, by decide⟩

def direct00758 : DirectRecord := (checkedDirect001.get ⟨47, by decide⟩).2
theorem direct00758_check : direct00758.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨47, by decide⟩

def direct00759 : DirectRecord := (checkedDirect001.get ⟨48, by decide⟩).2
theorem direct00759_check : direct00759.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨48, by decide⟩

def direct00761 : DirectRecord := (checkedDirect001.get ⟨49, by decide⟩).2
theorem direct00761_check : direct00761.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨49, by decide⟩

def direct00762 : DirectRecord := (checkedDirect001.get ⟨50, by decide⟩).2
theorem direct00762_check : direct00762.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨50, by decide⟩

def direct00763 : DirectRecord := (checkedDirect001.get ⟨51, by decide⟩).2
theorem direct00763_check : direct00763.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨51, by decide⟩

def direct00764 : DirectRecord := (checkedDirect001.get ⟨52, by decide⟩).2
theorem direct00764_check : direct00764.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨52, by decide⟩

def direct00765 : DirectRecord := (checkedDirect001.get ⟨53, by decide⟩).2
theorem direct00765_check : direct00765.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨53, by decide⟩

def direct00766 : DirectRecord := (checkedDirect001.get ⟨54, by decide⟩).2
theorem direct00766_check : direct00766.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨54, by decide⟩

def direct00767 : DirectRecord := (checkedDirect001.get ⟨55, by decide⟩).2
theorem direct00767_check : direct00767.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨55, by decide⟩

def direct00769 : DirectRecord := (checkedDirect001.get ⟨56, by decide⟩).2
theorem direct00769_check : direct00769.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨56, by decide⟩

def direct00770 : DirectRecord := (checkedDirect001.get ⟨57, by decide⟩).2
theorem direct00770_check : direct00770.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨57, by decide⟩

def direct00771 : DirectRecord := (checkedDirect001.get ⟨58, by decide⟩).2
theorem direct00771_check : direct00771.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨58, by decide⟩

def direct00773 : DirectRecord := (checkedDirect001.get ⟨59, by decide⟩).2
theorem direct00773_check : direct00773.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨59, by decide⟩

def direct00774 : DirectRecord := (checkedDirect001.get ⟨60, by decide⟩).2
theorem direct00774_check : direct00774.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨60, by decide⟩

def direct00776 : DirectRecord := (checkedDirect001.get ⟨61, by decide⟩).2
theorem direct00776_check : direct00776.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨61, by decide⟩

def direct00778 : DirectRecord := (checkedDirect001.get ⟨62, by decide⟩).2
theorem direct00778_check : direct00778.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨62, by decide⟩

def direct00779 : DirectRecord := (checkedDirect001.get ⟨63, by decide⟩).2
theorem direct00779_check : direct00779.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨63, by decide⟩

def direct00780 : DirectRecord := (checkedDirect001.get ⟨64, by decide⟩).2
theorem direct00780_check : direct00780.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨64, by decide⟩

def direct00782 : DirectRecord := (checkedDirect001.get ⟨65, by decide⟩).2
theorem direct00782_check : direct00782.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨65, by decide⟩

def direct00783 : DirectRecord := (checkedDirect001.get ⟨66, by decide⟩).2
theorem direct00783_check : direct00783.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨66, by decide⟩

def direct00785 : DirectRecord := (checkedDirect001.get ⟨67, by decide⟩).2
theorem direct00785_check : direct00785.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨67, by decide⟩

def direct00786 : DirectRecord := (checkedDirect001.get ⟨68, by decide⟩).2
theorem direct00786_check : direct00786.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨68, by decide⟩

def direct00787 : DirectRecord := (checkedDirect001.get ⟨69, by decide⟩).2
theorem direct00787_check : direct00787.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨69, by decide⟩

def direct00788 : DirectRecord := (checkedDirect001.get ⟨70, by decide⟩).2
theorem direct00788_check : direct00788.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨70, by decide⟩

def direct00789 : DirectRecord := (checkedDirect001.get ⟨71, by decide⟩).2
theorem direct00789_check : direct00789.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨71, by decide⟩

def direct00790 : DirectRecord := (checkedDirect001.get ⟨72, by decide⟩).2
theorem direct00790_check : direct00790.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨72, by decide⟩

def direct00791 : DirectRecord := (checkedDirect001.get ⟨73, by decide⟩).2
theorem direct00791_check : direct00791.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨73, by decide⟩

def direct00792 : DirectRecord := (checkedDirect001.get ⟨74, by decide⟩).2
theorem direct00792_check : direct00792.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨74, by decide⟩

def direct00794 : DirectRecord := (checkedDirect001.get ⟨75, by decide⟩).2
theorem direct00794_check : direct00794.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨75, by decide⟩

def direct00795 : DirectRecord := (checkedDirect001.get ⟨76, by decide⟩).2
theorem direct00795_check : direct00795.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨76, by decide⟩

def direct00797 : DirectRecord := (checkedDirect001.get ⟨77, by decide⟩).2
theorem direct00797_check : direct00797.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨77, by decide⟩

def direct00798 : DirectRecord := (checkedDirect001.get ⟨78, by decide⟩).2
theorem direct00798_check : direct00798.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨78, by decide⟩

def direct00799 : DirectRecord := (checkedDirect001.get ⟨79, by decide⟩).2
theorem direct00799_check : direct00799.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨79, by decide⟩

def direct00800 : DirectRecord := (checkedDirect001.get ⟨80, by decide⟩).2
theorem direct00800_check : direct00800.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨80, by decide⟩

def direct00802 : DirectRecord := (checkedDirect001.get ⟨81, by decide⟩).2
theorem direct00802_check : direct00802.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨81, by decide⟩

def direct00803 : DirectRecord := (checkedDirect001.get ⟨82, by decide⟩).2
theorem direct00803_check : direct00803.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨82, by decide⟩

def direct00804 : DirectRecord := (checkedDirect001.get ⟨83, by decide⟩).2
theorem direct00804_check : direct00804.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨83, by decide⟩

def direct00806 : DirectRecord := (checkedDirect001.get ⟨84, by decide⟩).2
theorem direct00806_check : direct00806.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨84, by decide⟩

def direct00807 : DirectRecord := (checkedDirect001.get ⟨85, by decide⟩).2
theorem direct00807_check : direct00807.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨85, by decide⟩

def direct00808 : DirectRecord := (checkedDirect001.get ⟨86, by decide⟩).2
theorem direct00808_check : direct00808.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨86, by decide⟩

def direct00810 : DirectRecord := (checkedDirect001.get ⟨87, by decide⟩).2
theorem direct00810_check : direct00810.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨87, by decide⟩

def direct00811 : DirectRecord := (checkedDirect001.get ⟨88, by decide⟩).2
theorem direct00811_check : direct00811.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨88, by decide⟩

def direct00813 : DirectRecord := (checkedDirect001.get ⟨89, by decide⟩).2
theorem direct00813_check : direct00813.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨89, by decide⟩

def direct00814 : DirectRecord := (checkedDirect001.get ⟨90, by decide⟩).2
theorem direct00814_check : direct00814.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨90, by decide⟩

def direct00815 : DirectRecord := (checkedDirect001.get ⟨91, by decide⟩).2
theorem direct00815_check : direct00815.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨91, by decide⟩

def direct00817 : DirectRecord := (checkedDirect001.get ⟨92, by decide⟩).2
theorem direct00817_check : direct00817.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨92, by decide⟩

def direct00818 : DirectRecord := (checkedDirect001.get ⟨93, by decide⟩).2
theorem direct00818_check : direct00818.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨93, by decide⟩

def direct00820 : DirectRecord := (checkedDirect001.get ⟨94, by decide⟩).2
theorem direct00820_check : direct00820.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨94, by decide⟩

def direct00821 : DirectRecord := (checkedDirect001.get ⟨95, by decide⟩).2
theorem direct00821_check : direct00821.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨95, by decide⟩

def direct00822 : DirectRecord := (checkedDirect001.get ⟨96, by decide⟩).2
theorem direct00822_check : direct00822.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨96, by decide⟩

def direct00823 : DirectRecord := (checkedDirect001.get ⟨97, by decide⟩).2
theorem direct00823_check : direct00823.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨97, by decide⟩

def direct00824 : DirectRecord := (checkedDirect001.get ⟨98, by decide⟩).2
theorem direct00824_check : direct00824.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨98, by decide⟩

def direct00825 : DirectRecord := (checkedDirect001.get ⟨99, by decide⟩).2
theorem direct00825_check : direct00825.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨99, by decide⟩

def direct00826 : DirectRecord := (checkedDirect001.get ⟨100, by decide⟩).2
theorem direct00826_check : direct00826.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨100, by decide⟩

def direct00828 : DirectRecord := (checkedDirect001.get ⟨101, by decide⟩).2
theorem direct00828_check : direct00828.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨101, by decide⟩

def direct00829 : DirectRecord := (checkedDirect001.get ⟨102, by decide⟩).2
theorem direct00829_check : direct00829.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨102, by decide⟩

def direct00831 : DirectRecord := (checkedDirect001.get ⟨103, by decide⟩).2
theorem direct00831_check : direct00831.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨103, by decide⟩

def direct00832 : DirectRecord := (checkedDirect001.get ⟨104, by decide⟩).2
theorem direct00832_check : direct00832.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨104, by decide⟩

def direct00833 : DirectRecord := (checkedDirect001.get ⟨105, by decide⟩).2
theorem direct00833_check : direct00833.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨105, by decide⟩

def direct00834 : DirectRecord := (checkedDirect001.get ⟨106, by decide⟩).2
theorem direct00834_check : direct00834.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨106, by decide⟩

def direct00835 : DirectRecord := (checkedDirect001.get ⟨107, by decide⟩).2
theorem direct00835_check : direct00835.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨107, by decide⟩

def direct00836 : DirectRecord := (checkedDirect001.get ⟨108, by decide⟩).2
theorem direct00836_check : direct00836.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨108, by decide⟩

def direct00838 : DirectRecord := (checkedDirect001.get ⟨109, by decide⟩).2
theorem direct00838_check : direct00838.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨109, by decide⟩

def direct00840 : DirectRecord := (checkedDirect001.get ⟨110, by decide⟩).2
theorem direct00840_check : direct00840.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨110, by decide⟩

def direct00842 : DirectRecord := (checkedDirect001.get ⟨111, by decide⟩).2
theorem direct00842_check : direct00842.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨111, by decide⟩

def direct00843 : DirectRecord := (checkedDirect001.get ⟨112, by decide⟩).2
theorem direct00843_check : direct00843.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨112, by decide⟩

def direct00845 : DirectRecord := (checkedDirect001.get ⟨113, by decide⟩).2
theorem direct00845_check : direct00845.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨113, by decide⟩

def direct00847 : DirectRecord := (checkedDirect001.get ⟨114, by decide⟩).2
theorem direct00847_check : direct00847.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨114, by decide⟩

def direct00848 : DirectRecord := (checkedDirect001.get ⟨115, by decide⟩).2
theorem direct00848_check : direct00848.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨115, by decide⟩

def direct00850 : DirectRecord := (checkedDirect001.get ⟨116, by decide⟩).2
theorem direct00850_check : direct00850.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨116, by decide⟩

def direct00851 : DirectRecord := (checkedDirect001.get ⟨117, by decide⟩).2
theorem direct00851_check : direct00851.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨117, by decide⟩

def direct00852 : DirectRecord := (checkedDirect001.get ⟨118, by decide⟩).2
theorem direct00852_check : direct00852.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨118, by decide⟩

def direct00854 : DirectRecord := (checkedDirect001.get ⟨119, by decide⟩).2
theorem direct00854_check : direct00854.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨119, by decide⟩

def direct00855 : DirectRecord := (checkedDirect001.get ⟨120, by decide⟩).2
theorem direct00855_check : direct00855.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨120, by decide⟩

def direct00856 : DirectRecord := (checkedDirect001.get ⟨121, by decide⟩).2
theorem direct00856_check : direct00856.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨121, by decide⟩

def direct00857 : DirectRecord := (checkedDirect001.get ⟨122, by decide⟩).2
theorem direct00857_check : direct00857.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨122, by decide⟩

def direct00859 : DirectRecord := (checkedDirect001.get ⟨123, by decide⟩).2
theorem direct00859_check : direct00859.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨123, by decide⟩

def direct00860 : DirectRecord := (checkedDirect001.get ⟨124, by decide⟩).2
theorem direct00860_check : direct00860.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨124, by decide⟩

def direct00861 : DirectRecord := (checkedDirect001.get ⟨125, by decide⟩).2
theorem direct00861_check : direct00861.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨125, by decide⟩

def direct00864 : DirectRecord := (checkedDirect001.get ⟨126, by decide⟩).2
theorem direct00864_check : direct00864.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨126, by decide⟩

def direct00865 : DirectRecord := (checkedDirect001.get ⟨127, by decide⟩).2
theorem direct00865_check : direct00865.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨127, by decide⟩

def direct00866 : DirectRecord := (checkedDirect001.get ⟨128, by decide⟩).2
theorem direct00866_check : direct00866.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨128, by decide⟩

def direct00868 : DirectRecord := (checkedDirect001.get ⟨129, by decide⟩).2
theorem direct00868_check : direct00868.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨129, by decide⟩

def direct00870 : DirectRecord := (checkedDirect001.get ⟨130, by decide⟩).2
theorem direct00870_check : direct00870.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨130, by decide⟩

def direct00871 : DirectRecord := (checkedDirect001.get ⟨131, by decide⟩).2
theorem direct00871_check : direct00871.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨131, by decide⟩

def direct00873 : DirectRecord := (checkedDirect001.get ⟨132, by decide⟩).2
theorem direct00873_check : direct00873.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨132, by decide⟩

def direct00874 : DirectRecord := (checkedDirect001.get ⟨133, by decide⟩).2
theorem direct00874_check : direct00874.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨133, by decide⟩

def direct00875 : DirectRecord := (checkedDirect001.get ⟨134, by decide⟩).2
theorem direct00875_check : direct00875.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨134, by decide⟩

def direct00877 : DirectRecord := (checkedDirect001.get ⟨135, by decide⟩).2
theorem direct00877_check : direct00877.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨135, by decide⟩

def direct00878 : DirectRecord := (checkedDirect001.get ⟨136, by decide⟩).2
theorem direct00878_check : direct00878.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨136, by decide⟩

def direct00879 : DirectRecord := (checkedDirect001.get ⟨137, by decide⟩).2
theorem direct00879_check : direct00879.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨137, by decide⟩

def direct00880 : DirectRecord := (checkedDirect001.get ⟨138, by decide⟩).2
theorem direct00880_check : direct00880.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨138, by decide⟩

def direct00881 : DirectRecord := (checkedDirect001.get ⟨139, by decide⟩).2
theorem direct00881_check : direct00881.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨139, by decide⟩

def direct00882 : DirectRecord := (checkedDirect001.get ⟨140, by decide⟩).2
theorem direct00882_check : direct00882.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨140, by decide⟩

def direct00883 : DirectRecord := (checkedDirect001.get ⟨141, by decide⟩).2
theorem direct00883_check : direct00883.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨141, by decide⟩

def direct00884 : DirectRecord := (checkedDirect001.get ⟨142, by decide⟩).2
theorem direct00884_check : direct00884.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨142, by decide⟩

def direct00885 : DirectRecord := (checkedDirect001.get ⟨143, by decide⟩).2
theorem direct00885_check : direct00885.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨143, by decide⟩

def direct00886 : DirectRecord := (checkedDirect001.get ⟨144, by decide⟩).2
theorem direct00886_check : direct00886.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨144, by decide⟩

def direct00888 : DirectRecord := (checkedDirect001.get ⟨145, by decide⟩).2
theorem direct00888_check : direct00888.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨145, by decide⟩

def direct00889 : DirectRecord := (checkedDirect001.get ⟨146, by decide⟩).2
theorem direct00889_check : direct00889.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨146, by decide⟩

def direct00891 : DirectRecord := (checkedDirect001.get ⟨147, by decide⟩).2
theorem direct00891_check : direct00891.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨147, by decide⟩

def direct00894 : DirectRecord := (checkedDirect001.get ⟨148, by decide⟩).2
theorem direct00894_check : direct00894.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨148, by decide⟩

def direct00895 : DirectRecord := (checkedDirect001.get ⟨149, by decide⟩).2
theorem direct00895_check : direct00895.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨149, by decide⟩

def direct00896 : DirectRecord := (checkedDirect001.get ⟨150, by decide⟩).2
theorem direct00896_check : direct00896.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨150, by decide⟩

def direct00898 : DirectRecord := (checkedDirect001.get ⟨151, by decide⟩).2
theorem direct00898_check : direct00898.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨151, by decide⟩

def direct00899 : DirectRecord := (checkedDirect001.get ⟨152, by decide⟩).2
theorem direct00899_check : direct00899.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨152, by decide⟩

def direct00900 : DirectRecord := (checkedDirect001.get ⟨153, by decide⟩).2
theorem direct00900_check : direct00900.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨153, by decide⟩

def direct00902 : DirectRecord := (checkedDirect001.get ⟨154, by decide⟩).2
theorem direct00902_check : direct00902.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨154, by decide⟩

def direct00903 : DirectRecord := (checkedDirect001.get ⟨155, by decide⟩).2
theorem direct00903_check : direct00903.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨155, by decide⟩

def direct00905 : DirectRecord := (checkedDirect001.get ⟨156, by decide⟩).2
theorem direct00905_check : direct00905.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨156, by decide⟩

def direct00908 : DirectRecord := (checkedDirect001.get ⟨157, by decide⟩).2
theorem direct00908_check : direct00908.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨157, by decide⟩

def direct00909 : DirectRecord := (checkedDirect001.get ⟨158, by decide⟩).2
theorem direct00909_check : direct00909.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨158, by decide⟩

def direct00910 : DirectRecord := (checkedDirect001.get ⟨159, by decide⟩).2
theorem direct00910_check : direct00910.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨159, by decide⟩

def direct00911 : DirectRecord := (checkedDirect001.get ⟨160, by decide⟩).2
theorem direct00911_check : direct00911.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨160, by decide⟩

def direct00912 : DirectRecord := (checkedDirect001.get ⟨161, by decide⟩).2
theorem direct00912_check : direct00912.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨161, by decide⟩

def direct00913 : DirectRecord := (checkedDirect001.get ⟨162, by decide⟩).2
theorem direct00913_check : direct00913.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨162, by decide⟩

def direct00915 : DirectRecord := (checkedDirect001.get ⟨163, by decide⟩).2
theorem direct00915_check : direct00915.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨163, by decide⟩

def direct00916 : DirectRecord := (checkedDirect001.get ⟨164, by decide⟩).2
theorem direct00916_check : direct00916.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨164, by decide⟩

def direct00918 : DirectRecord := (checkedDirect001.get ⟨165, by decide⟩).2
theorem direct00918_check : direct00918.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨165, by decide⟩

def direct00919 : DirectRecord := (checkedDirect001.get ⟨166, by decide⟩).2
theorem direct00919_check : direct00919.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨166, by decide⟩

def direct00920 : DirectRecord := (checkedDirect001.get ⟨167, by decide⟩).2
theorem direct00920_check : direct00920.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨167, by decide⟩

def direct00921 : DirectRecord := (checkedDirect001.get ⟨168, by decide⟩).2
theorem direct00921_check : direct00921.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨168, by decide⟩

def direct00923 : DirectRecord := (checkedDirect001.get ⟨169, by decide⟩).2
theorem direct00923_check : direct00923.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨169, by decide⟩

def direct00925 : DirectRecord := (checkedDirect001.get ⟨170, by decide⟩).2
theorem direct00925_check : direct00925.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨170, by decide⟩

def direct00926 : DirectRecord := (checkedDirect001.get ⟨171, by decide⟩).2
theorem direct00926_check : direct00926.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨171, by decide⟩

def direct00927 : DirectRecord := (checkedDirect001.get ⟨172, by decide⟩).2
theorem direct00927_check : direct00927.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨172, by decide⟩

def direct00928 : DirectRecord := (checkedDirect001.get ⟨173, by decide⟩).2
theorem direct00928_check : direct00928.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨173, by decide⟩

def direct00929 : DirectRecord := (checkedDirect001.get ⟨174, by decide⟩).2
theorem direct00929_check : direct00929.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨174, by decide⟩

def direct00930 : DirectRecord := (checkedDirect001.get ⟨175, by decide⟩).2
theorem direct00930_check : direct00930.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨175, by decide⟩

def direct00933 : DirectRecord := (checkedDirect001.get ⟨176, by decide⟩).2
theorem direct00933_check : direct00933.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨176, by decide⟩

def direct00934 : DirectRecord := (checkedDirect001.get ⟨177, by decide⟩).2
theorem direct00934_check : direct00934.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨177, by decide⟩

def direct00935 : DirectRecord := (checkedDirect001.get ⟨178, by decide⟩).2
theorem direct00935_check : direct00935.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨178, by decide⟩

def direct00936 : DirectRecord := (checkedDirect001.get ⟨179, by decide⟩).2
theorem direct00936_check : direct00936.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨179, by decide⟩

def direct00937 : DirectRecord := (checkedDirect001.get ⟨180, by decide⟩).2
theorem direct00937_check : direct00937.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨180, by decide⟩

def direct00938 : DirectRecord := (checkedDirect001.get ⟨181, by decide⟩).2
theorem direct00938_check : direct00938.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨181, by decide⟩

def direct00939 : DirectRecord := (checkedDirect001.get ⟨182, by decide⟩).2
theorem direct00939_check : direct00939.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨182, by decide⟩

def direct00940 : DirectRecord := (checkedDirect001.get ⟨183, by decide⟩).2
theorem direct00940_check : direct00940.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨183, by decide⟩

def direct00941 : DirectRecord := (checkedDirect001.get ⟨184, by decide⟩).2
theorem direct00941_check : direct00941.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨184, by decide⟩

def direct00942 : DirectRecord := (checkedDirect001.get ⟨185, by decide⟩).2
theorem direct00942_check : direct00942.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨185, by decide⟩

def direct00943 : DirectRecord := (checkedDirect001.get ⟨186, by decide⟩).2
theorem direct00943_check : direct00943.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨186, by decide⟩

def direct00944 : DirectRecord := (checkedDirect001.get ⟨187, by decide⟩).2
theorem direct00944_check : direct00944.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨187, by decide⟩

def direct00945 : DirectRecord := (checkedDirect001.get ⟨188, by decide⟩).2
theorem direct00945_check : direct00945.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨188, by decide⟩

def direct00946 : DirectRecord := (checkedDirect001.get ⟨189, by decide⟩).2
theorem direct00946_check : direct00946.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨189, by decide⟩

def direct00947 : DirectRecord := (checkedDirect001.get ⟨190, by decide⟩).2
theorem direct00947_check : direct00947.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨190, by decide⟩

def direct00950 : DirectRecord := (checkedDirect001.get ⟨191, by decide⟩).2
theorem direct00950_check : direct00950.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨191, by decide⟩

def direct00951 : DirectRecord := (checkedDirect001.get ⟨192, by decide⟩).2
theorem direct00951_check : direct00951.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨192, by decide⟩

def direct00952 : DirectRecord := (checkedDirect001.get ⟨193, by decide⟩).2
theorem direct00952_check : direct00952.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨193, by decide⟩

def direct00953 : DirectRecord := (checkedDirect001.get ⟨194, by decide⟩).2
theorem direct00953_check : direct00953.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨194, by decide⟩

def direct00954 : DirectRecord := (checkedDirect001.get ⟨195, by decide⟩).2
theorem direct00954_check : direct00954.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨195, by decide⟩

def direct00955 : DirectRecord := (checkedDirect001.get ⟨196, by decide⟩).2
theorem direct00955_check : direct00955.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨196, by decide⟩

def direct00956 : DirectRecord := (checkedDirect001.get ⟨197, by decide⟩).2
theorem direct00956_check : direct00956.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨197, by decide⟩

def direct00958 : DirectRecord := (checkedDirect001.get ⟨198, by decide⟩).2
theorem direct00958_check : direct00958.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨198, by decide⟩

def direct00959 : DirectRecord := (checkedDirect001.get ⟨199, by decide⟩).2
theorem direct00959_check : direct00959.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨199, by decide⟩

def direct00960 : DirectRecord := (checkedDirect001.get ⟨200, by decide⟩).2
theorem direct00960_check : direct00960.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨200, by decide⟩

def direct00961 : DirectRecord := (checkedDirect001.get ⟨201, by decide⟩).2
theorem direct00961_check : direct00961.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨201, by decide⟩

def direct00963 : DirectRecord := (checkedDirect001.get ⟨202, by decide⟩).2
theorem direct00963_check : direct00963.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨202, by decide⟩

def direct00964 : DirectRecord := (checkedDirect001.get ⟨203, by decide⟩).2
theorem direct00964_check : direct00964.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨203, by decide⟩

def direct00966 : DirectRecord := (checkedDirect001.get ⟨204, by decide⟩).2
theorem direct00966_check : direct00966.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨204, by decide⟩

def direct00967 : DirectRecord := (checkedDirect001.get ⟨205, by decide⟩).2
theorem direct00967_check : direct00967.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨205, by decide⟩

def direct00968 : DirectRecord := (checkedDirect001.get ⟨206, by decide⟩).2
theorem direct00968_check : direct00968.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨206, by decide⟩

def direct00969 : DirectRecord := (checkedDirect001.get ⟨207, by decide⟩).2
theorem direct00969_check : direct00969.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨207, by decide⟩

def direct00970 : DirectRecord := (checkedDirect001.get ⟨208, by decide⟩).2
theorem direct00970_check : direct00970.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨208, by decide⟩

def direct00971 : DirectRecord := (checkedDirect001.get ⟨209, by decide⟩).2
theorem direct00971_check : direct00971.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨209, by decide⟩

def direct00972 : DirectRecord := (checkedDirect001.get ⟨210, by decide⟩).2
theorem direct00972_check : direct00972.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨210, by decide⟩

def direct00973 : DirectRecord := (checkedDirect001.get ⟨211, by decide⟩).2
theorem direct00973_check : direct00973.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨211, by decide⟩

def direct00974 : DirectRecord := (checkedDirect001.get ⟨212, by decide⟩).2
theorem direct00974_check : direct00974.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨212, by decide⟩

def direct00975 : DirectRecord := (checkedDirect001.get ⟨213, by decide⟩).2
theorem direct00975_check : direct00975.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨213, by decide⟩

def direct00976 : DirectRecord := (checkedDirect001.get ⟨214, by decide⟩).2
theorem direct00976_check : direct00976.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨214, by decide⟩

def direct00977 : DirectRecord := (checkedDirect001.get ⟨215, by decide⟩).2
theorem direct00977_check : direct00977.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨215, by decide⟩

def direct00978 : DirectRecord := (checkedDirect001.get ⟨216, by decide⟩).2
theorem direct00978_check : direct00978.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨216, by decide⟩

def direct00979 : DirectRecord := (checkedDirect001.get ⟨217, by decide⟩).2
theorem direct00979_check : direct00979.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨217, by decide⟩

def direct00980 : DirectRecord := (checkedDirect001.get ⟨218, by decide⟩).2
theorem direct00980_check : direct00980.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨218, by decide⟩

def direct00982 : DirectRecord := (checkedDirect001.get ⟨219, by decide⟩).2
theorem direct00982_check : direct00982.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨219, by decide⟩

def direct00984 : DirectRecord := (checkedDirect001.get ⟨220, by decide⟩).2
theorem direct00984_check : direct00984.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨220, by decide⟩

def direct00986 : DirectRecord := (checkedDirect001.get ⟨221, by decide⟩).2
theorem direct00986_check : direct00986.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨221, by decide⟩

def direct00987 : DirectRecord := (checkedDirect001.get ⟨222, by decide⟩).2
theorem direct00987_check : direct00987.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨222, by decide⟩

def direct00989 : DirectRecord := (checkedDirect001.get ⟨223, by decide⟩).2
theorem direct00989_check : direct00989.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨223, by decide⟩

def direct00990 : DirectRecord := (checkedDirect001.get ⟨224, by decide⟩).2
theorem direct00990_check : direct00990.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨224, by decide⟩

def direct00991 : DirectRecord := (checkedDirect001.get ⟨225, by decide⟩).2
theorem direct00991_check : direct00991.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨225, by decide⟩

def direct00993 : DirectRecord := (checkedDirect001.get ⟨226, by decide⟩).2
theorem direct00993_check : direct00993.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨226, by decide⟩

def direct00994 : DirectRecord := (checkedDirect001.get ⟨227, by decide⟩).2
theorem direct00994_check : direct00994.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨227, by decide⟩

def direct00995 : DirectRecord := (checkedDirect001.get ⟨228, by decide⟩).2
theorem direct00995_check : direct00995.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨228, by decide⟩

def direct00996 : DirectRecord := (checkedDirect001.get ⟨229, by decide⟩).2
theorem direct00996_check : direct00996.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨229, by decide⟩

def direct00997 : DirectRecord := (checkedDirect001.get ⟨230, by decide⟩).2
theorem direct00997_check : direct00997.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨230, by decide⟩

def direct00998 : DirectRecord := (checkedDirect001.get ⟨231, by decide⟩).2
theorem direct00998_check : direct00998.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨231, by decide⟩

def direct00999 : DirectRecord := (checkedDirect001.get ⟨232, by decide⟩).2
theorem direct00999_check : direct00999.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨232, by decide⟩

def direct01000 : DirectRecord := (checkedDirect001.get ⟨233, by decide⟩).2
theorem direct01000_check : direct01000.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨233, by decide⟩

def direct01001 : DirectRecord := (checkedDirect001.get ⟨234, by decide⟩).2
theorem direct01001_check : direct01001.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨234, by decide⟩

def direct01002 : DirectRecord := (checkedDirect001.get ⟨235, by decide⟩).2
theorem direct01002_check : direct01002.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨235, by decide⟩

def direct01003 : DirectRecord := (checkedDirect001.get ⟨236, by decide⟩).2
theorem direct01003_check : direct01003.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨236, by decide⟩

def direct01005 : DirectRecord := (checkedDirect001.get ⟨237, by decide⟩).2
theorem direct01005_check : direct01005.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨237, by decide⟩

def direct01006 : DirectRecord := (checkedDirect001.get ⟨238, by decide⟩).2
theorem direct01006_check : direct01006.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨238, by decide⟩

def direct01007 : DirectRecord := (checkedDirect001.get ⟨239, by decide⟩).2
theorem direct01007_check : direct01007.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨239, by decide⟩

def direct01008 : DirectRecord := (checkedDirect001.get ⟨240, by decide⟩).2
theorem direct01008_check : direct01008.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨240, by decide⟩

def direct01009 : DirectRecord := (checkedDirect001.get ⟨241, by decide⟩).2
theorem direct01009_check : direct01009.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨241, by decide⟩

def direct01010 : DirectRecord := (checkedDirect001.get ⟨242, by decide⟩).2
theorem direct01010_check : direct01010.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨242, by decide⟩

def direct01011 : DirectRecord := (checkedDirect001.get ⟨243, by decide⟩).2
theorem direct01011_check : direct01011.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨243, by decide⟩

def direct01012 : DirectRecord := (checkedDirect001.get ⟨244, by decide⟩).2
theorem direct01012_check : direct01012.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨244, by decide⟩

def direct01013 : DirectRecord := (checkedDirect001.get ⟨245, by decide⟩).2
theorem direct01013_check : direct01013.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨245, by decide⟩

def direct01014 : DirectRecord := (checkedDirect001.get ⟨246, by decide⟩).2
theorem direct01014_check : direct01014.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨246, by decide⟩

def direct01015 : DirectRecord := (checkedDirect001.get ⟨247, by decide⟩).2
theorem direct01015_check : direct01015.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨247, by decide⟩

def direct01016 : DirectRecord := (checkedDirect001.get ⟨248, by decide⟩).2
theorem direct01016_check : direct01016.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨248, by decide⟩

def direct01017 : DirectRecord := (checkedDirect001.get ⟨249, by decide⟩).2
theorem direct01017_check : direct01017.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨249, by decide⟩

def direct01018 : DirectRecord := (checkedDirect001.get ⟨250, by decide⟩).2
theorem direct01018_check : direct01018.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨250, by decide⟩

def direct01019 : DirectRecord := (checkedDirect001.get ⟨251, by decide⟩).2
theorem direct01019_check : direct01019.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨251, by decide⟩

def direct01020 : DirectRecord := (checkedDirect001.get ⟨252, by decide⟩).2
theorem direct01020_check : direct01020.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨252, by decide⟩

def direct01021 : DirectRecord := (checkedDirect001.get ⟨253, by decide⟩).2
theorem direct01021_check : direct01021.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨253, by decide⟩

def direct01022 : DirectRecord := (checkedDirect001.get ⟨254, by decide⟩).2
theorem direct01022_check : direct01022.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨254, by decide⟩

def direct01023 : DirectRecord := (checkedDirect001.get ⟨255, by decide⟩).2
theorem direct01023_check : direct01023.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨255, by decide⟩

def direct01024 : DirectRecord := (checkedDirect001.get ⟨256, by decide⟩).2
theorem direct01024_check : direct01024.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨256, by decide⟩

def direct01025 : DirectRecord := (checkedDirect001.get ⟨257, by decide⟩).2
theorem direct01025_check : direct01025.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨257, by decide⟩

def direct01026 : DirectRecord := (checkedDirect001.get ⟨258, by decide⟩).2
theorem direct01026_check : direct01026.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨258, by decide⟩

def direct01027 : DirectRecord := (checkedDirect001.get ⟨259, by decide⟩).2
theorem direct01027_check : direct01027.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨259, by decide⟩

def direct01028 : DirectRecord := (checkedDirect001.get ⟨260, by decide⟩).2
theorem direct01028_check : direct01028.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨260, by decide⟩

def direct01029 : DirectRecord := (checkedDirect001.get ⟨261, by decide⟩).2
theorem direct01029_check : direct01029.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨261, by decide⟩

def direct01030 : DirectRecord := (checkedDirect001.get ⟨262, by decide⟩).2
theorem direct01030_check : direct01030.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨262, by decide⟩

def direct01031 : DirectRecord := (checkedDirect001.get ⟨263, by decide⟩).2
theorem direct01031_check : direct01031.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨263, by decide⟩

def direct01032 : DirectRecord := (checkedDirect001.get ⟨264, by decide⟩).2
theorem direct01032_check : direct01032.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨264, by decide⟩

def direct01033 : DirectRecord := (checkedDirect001.get ⟨265, by decide⟩).2
theorem direct01033_check : direct01033.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨265, by decide⟩

def direct01034 : DirectRecord := (checkedDirect001.get ⟨266, by decide⟩).2
theorem direct01034_check : direct01034.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨266, by decide⟩

def direct01035 : DirectRecord := (checkedDirect001.get ⟨267, by decide⟩).2
theorem direct01035_check : direct01035.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨267, by decide⟩

def direct01036 : DirectRecord := (checkedDirect001.get ⟨268, by decide⟩).2
theorem direct01036_check : direct01036.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨268, by decide⟩

def direct01037 : DirectRecord := (checkedDirect001.get ⟨269, by decide⟩).2
theorem direct01037_check : direct01037.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨269, by decide⟩

def direct01041 : DirectRecord := (checkedDirect001.get ⟨270, by decide⟩).2
theorem direct01041_check : direct01041.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨270, by decide⟩

def direct01045 : DirectRecord := (checkedDirect001.get ⟨271, by decide⟩).2
theorem direct01045_check : direct01045.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨271, by decide⟩

def direct01048 : DirectRecord := (checkedDirect001.get ⟨272, by decide⟩).2
theorem direct01048_check : direct01048.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨272, by decide⟩

def direct01049 : DirectRecord := (checkedDirect001.get ⟨273, by decide⟩).2
theorem direct01049_check : direct01049.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨273, by decide⟩

def direct01050 : DirectRecord := (checkedDirect001.get ⟨274, by decide⟩).2
theorem direct01050_check : direct01050.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨274, by decide⟩

def direct01053 : DirectRecord := (checkedDirect001.get ⟨275, by decide⟩).2
theorem direct01053_check : direct01053.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨275, by decide⟩

def direct01055 : DirectRecord := (checkedDirect001.get ⟨276, by decide⟩).2
theorem direct01055_check : direct01055.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨276, by decide⟩

def direct01056 : DirectRecord := (checkedDirect001.get ⟨277, by decide⟩).2
theorem direct01056_check : direct01056.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨277, by decide⟩

def direct01058 : DirectRecord := (checkedDirect001.get ⟨278, by decide⟩).2
theorem direct01058_check : direct01058.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨278, by decide⟩

def direct01059 : DirectRecord := (checkedDirect001.get ⟨279, by decide⟩).2
theorem direct01059_check : direct01059.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨279, by decide⟩

def direct01060 : DirectRecord := (checkedDirect001.get ⟨280, by decide⟩).2
theorem direct01060_check : direct01060.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨280, by decide⟩

def direct01061 : DirectRecord := (checkedDirect001.get ⟨281, by decide⟩).2
theorem direct01061_check : direct01061.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨281, by decide⟩

def direct01062 : DirectRecord := (checkedDirect001.get ⟨282, by decide⟩).2
theorem direct01062_check : direct01062.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨282, by decide⟩

def direct01065 : DirectRecord := (checkedDirect001.get ⟨283, by decide⟩).2
theorem direct01065_check : direct01065.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨283, by decide⟩

def direct01067 : DirectRecord := (checkedDirect001.get ⟨284, by decide⟩).2
theorem direct01067_check : direct01067.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨284, by decide⟩

def direct01068 : DirectRecord := (checkedDirect001.get ⟨285, by decide⟩).2
theorem direct01068_check : direct01068.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨285, by decide⟩

def direct01070 : DirectRecord := (checkedDirect001.get ⟨286, by decide⟩).2
theorem direct01070_check : direct01070.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨286, by decide⟩

def direct01071 : DirectRecord := (checkedDirect001.get ⟨287, by decide⟩).2
theorem direct01071_check : direct01071.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨287, by decide⟩

def direct01072 : DirectRecord := (checkedDirect001.get ⟨288, by decide⟩).2
theorem direct01072_check : direct01072.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨288, by decide⟩

def direct01074 : DirectRecord := (checkedDirect001.get ⟨289, by decide⟩).2
theorem direct01074_check : direct01074.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨289, by decide⟩

def direct01076 : DirectRecord := (checkedDirect001.get ⟨290, by decide⟩).2
theorem direct01076_check : direct01076.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨290, by decide⟩

def direct01077 : DirectRecord := (checkedDirect001.get ⟨291, by decide⟩).2
theorem direct01077_check : direct01077.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨291, by decide⟩

def direct01078 : DirectRecord := (checkedDirect001.get ⟨292, by decide⟩).2
theorem direct01078_check : direct01078.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨292, by decide⟩

def direct01080 : DirectRecord := (checkedDirect001.get ⟨293, by decide⟩).2
theorem direct01080_check : direct01080.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨293, by decide⟩

def direct01082 : DirectRecord := (checkedDirect001.get ⟨294, by decide⟩).2
theorem direct01082_check : direct01082.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨294, by decide⟩

def direct01083 : DirectRecord := (checkedDirect001.get ⟨295, by decide⟩).2
theorem direct01083_check : direct01083.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨295, by decide⟩

def direct01085 : DirectRecord := (checkedDirect001.get ⟨296, by decide⟩).2
theorem direct01085_check : direct01085.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨296, by decide⟩

def direct01086 : DirectRecord := (checkedDirect001.get ⟨297, by decide⟩).2
theorem direct01086_check : direct01086.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨297, by decide⟩

def direct01087 : DirectRecord := (checkedDirect001.get ⟨298, by decide⟩).2
theorem direct01087_check : direct01087.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨298, by decide⟩

def direct01088 : DirectRecord := (checkedDirect001.get ⟨299, by decide⟩).2
theorem direct01088_check : direct01088.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨299, by decide⟩

def direct01089 : DirectRecord := (checkedDirect001.get ⟨300, by decide⟩).2
theorem direct01089_check : direct01089.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨300, by decide⟩

def direct01090 : DirectRecord := (checkedDirect001.get ⟨301, by decide⟩).2
theorem direct01090_check : direct01090.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨301, by decide⟩

def direct01091 : DirectRecord := (checkedDirect001.get ⟨302, by decide⟩).2
theorem direct01091_check : direct01091.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨302, by decide⟩

def direct01092 : DirectRecord := (checkedDirect001.get ⟨303, by decide⟩).2
theorem direct01092_check : direct01092.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨303, by decide⟩

def direct01093 : DirectRecord := (checkedDirect001.get ⟨304, by decide⟩).2
theorem direct01093_check : direct01093.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨304, by decide⟩

def direct01095 : DirectRecord := (checkedDirect001.get ⟨305, by decide⟩).2
theorem direct01095_check : direct01095.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨305, by decide⟩

def direct01096 : DirectRecord := (checkedDirect001.get ⟨306, by decide⟩).2
theorem direct01096_check : direct01096.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨306, by decide⟩

def direct01098 : DirectRecord := (checkedDirect001.get ⟨307, by decide⟩).2
theorem direct01098_check : direct01098.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨307, by decide⟩

def direct01099 : DirectRecord := (checkedDirect001.get ⟨308, by decide⟩).2
theorem direct01099_check : direct01099.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨308, by decide⟩

def direct01100 : DirectRecord := (checkedDirect001.get ⟨309, by decide⟩).2
theorem direct01100_check : direct01100.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨309, by decide⟩

def direct01101 : DirectRecord := (checkedDirect001.get ⟨310, by decide⟩).2
theorem direct01101_check : direct01101.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨310, by decide⟩

def direct01102 : DirectRecord := (checkedDirect001.get ⟨311, by decide⟩).2
theorem direct01102_check : direct01102.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨311, by decide⟩

def direct01104 : DirectRecord := (checkedDirect001.get ⟨312, by decide⟩).2
theorem direct01104_check : direct01104.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨312, by decide⟩

def direct01105 : DirectRecord := (checkedDirect001.get ⟨313, by decide⟩).2
theorem direct01105_check : direct01105.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨313, by decide⟩

def direct01107 : DirectRecord := (checkedDirect001.get ⟨314, by decide⟩).2
theorem direct01107_check : direct01107.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨314, by decide⟩

def direct01109 : DirectRecord := (checkedDirect001.get ⟨315, by decide⟩).2
theorem direct01109_check : direct01109.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨315, by decide⟩

def direct01110 : DirectRecord := (checkedDirect001.get ⟨316, by decide⟩).2
theorem direct01110_check : direct01110.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨316, by decide⟩

def direct01112 : DirectRecord := (checkedDirect001.get ⟨317, by decide⟩).2
theorem direct01112_check : direct01112.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨317, by decide⟩

def direct01114 : DirectRecord := (checkedDirect001.get ⟨318, by decide⟩).2
theorem direct01114_check : direct01114.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨318, by decide⟩

def direct01115 : DirectRecord := (checkedDirect001.get ⟨319, by decide⟩).2
theorem direct01115_check : direct01115.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨319, by decide⟩

def direct01116 : DirectRecord := (checkedDirect001.get ⟨320, by decide⟩).2
theorem direct01116_check : direct01116.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨320, by decide⟩

def direct01117 : DirectRecord := (checkedDirect001.get ⟨321, by decide⟩).2
theorem direct01117_check : direct01117.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨321, by decide⟩

def direct01119 : DirectRecord := (checkedDirect001.get ⟨322, by decide⟩).2
theorem direct01119_check : direct01119.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨322, by decide⟩

def direct01120 : DirectRecord := (checkedDirect001.get ⟨323, by decide⟩).2
theorem direct01120_check : direct01120.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨323, by decide⟩

def direct01121 : DirectRecord := (checkedDirect001.get ⟨324, by decide⟩).2
theorem direct01121_check : direct01121.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨324, by decide⟩

def direct01122 : DirectRecord := (checkedDirect001.get ⟨325, by decide⟩).2
theorem direct01122_check : direct01122.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨325, by decide⟩

def direct01123 : DirectRecord := (checkedDirect001.get ⟨326, by decide⟩).2
theorem direct01123_check : direct01123.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨326, by decide⟩

def direct01124 : DirectRecord := (checkedDirect001.get ⟨327, by decide⟩).2
theorem direct01124_check : direct01124.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨327, by decide⟩

def direct01125 : DirectRecord := (checkedDirect001.get ⟨328, by decide⟩).2
theorem direct01125_check : direct01125.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨328, by decide⟩

def direct01126 : DirectRecord := (checkedDirect001.get ⟨329, by decide⟩).2
theorem direct01126_check : direct01126.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨329, by decide⟩

def direct01127 : DirectRecord := (checkedDirect001.get ⟨330, by decide⟩).2
theorem direct01127_check : direct01127.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨330, by decide⟩

def direct01128 : DirectRecord := (checkedDirect001.get ⟨331, by decide⟩).2
theorem direct01128_check : direct01128.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨331, by decide⟩

def direct01129 : DirectRecord := (checkedDirect001.get ⟨332, by decide⟩).2
theorem direct01129_check : direct01129.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨332, by decide⟩

def direct01130 : DirectRecord := (checkedDirect001.get ⟨333, by decide⟩).2
theorem direct01130_check : direct01130.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨333, by decide⟩

def direct01131 : DirectRecord := (checkedDirect001.get ⟨334, by decide⟩).2
theorem direct01131_check : direct01131.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨334, by decide⟩

def direct01132 : DirectRecord := (checkedDirect001.get ⟨335, by decide⟩).2
theorem direct01132_check : direct01132.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨335, by decide⟩

def direct01133 : DirectRecord := (checkedDirect001.get ⟨336, by decide⟩).2
theorem direct01133_check : direct01133.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨336, by decide⟩

def direct01134 : DirectRecord := (checkedDirect001.get ⟨337, by decide⟩).2
theorem direct01134_check : direct01134.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨337, by decide⟩

def direct01135 : DirectRecord := (checkedDirect001.get ⟨338, by decide⟩).2
theorem direct01135_check : direct01135.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨338, by decide⟩

def direct01136 : DirectRecord := (checkedDirect001.get ⟨339, by decide⟩).2
theorem direct01136_check : direct01136.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨339, by decide⟩

def direct01137 : DirectRecord := (checkedDirect001.get ⟨340, by decide⟩).2
theorem direct01137_check : direct01137.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨340, by decide⟩

def direct01138 : DirectRecord := (checkedDirect001.get ⟨341, by decide⟩).2
theorem direct01138_check : direct01138.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨341, by decide⟩

def direct01139 : DirectRecord := (checkedDirect001.get ⟨342, by decide⟩).2
theorem direct01139_check : direct01139.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨342, by decide⟩

def direct01140 : DirectRecord := (checkedDirect001.get ⟨343, by decide⟩).2
theorem direct01140_check : direct01140.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨343, by decide⟩

def direct01141 : DirectRecord := (checkedDirect001.get ⟨344, by decide⟩).2
theorem direct01141_check : direct01141.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨344, by decide⟩

def direct01142 : DirectRecord := (checkedDirect001.get ⟨345, by decide⟩).2
theorem direct01142_check : direct01142.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨345, by decide⟩

def direct01143 : DirectRecord := (checkedDirect001.get ⟨346, by decide⟩).2
theorem direct01143_check : direct01143.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨346, by decide⟩

def direct01144 : DirectRecord := (checkedDirect001.get ⟨347, by decide⟩).2
theorem direct01144_check : direct01144.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨347, by decide⟩

def direct01145 : DirectRecord := (checkedDirect001.get ⟨348, by decide⟩).2
theorem direct01145_check : direct01145.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨348, by decide⟩

def direct01146 : DirectRecord := (checkedDirect001.get ⟨349, by decide⟩).2
theorem direct01146_check : direct01146.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨349, by decide⟩

def direct01147 : DirectRecord := (checkedDirect001.get ⟨350, by decide⟩).2
theorem direct01147_check : direct01147.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨350, by decide⟩

def direct01149 : DirectRecord := (checkedDirect001.get ⟨351, by decide⟩).2
theorem direct01149_check : direct01149.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨351, by decide⟩

def direct01150 : DirectRecord := (checkedDirect001.get ⟨352, by decide⟩).2
theorem direct01150_check : direct01150.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨352, by decide⟩

def direct01152 : DirectRecord := (checkedDirect001.get ⟨353, by decide⟩).2
theorem direct01152_check : direct01152.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨353, by decide⟩

def direct01153 : DirectRecord := (checkedDirect001.get ⟨354, by decide⟩).2
theorem direct01153_check : direct01153.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨354, by decide⟩

def direct01154 : DirectRecord := (checkedDirect001.get ⟨355, by decide⟩).2
theorem direct01154_check : direct01154.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨355, by decide⟩

def direct01155 : DirectRecord := (checkedDirect001.get ⟨356, by decide⟩).2
theorem direct01155_check : direct01155.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨356, by decide⟩

def direct01156 : DirectRecord := (checkedDirect001.get ⟨357, by decide⟩).2
theorem direct01156_check : direct01156.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨357, by decide⟩

def direct01157 : DirectRecord := (checkedDirect001.get ⟨358, by decide⟩).2
theorem direct01157_check : direct01157.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨358, by decide⟩

def direct01158 : DirectRecord := (checkedDirect001.get ⟨359, by decide⟩).2
theorem direct01158_check : direct01158.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨359, by decide⟩

def direct01159 : DirectRecord := (checkedDirect001.get ⟨360, by decide⟩).2
theorem direct01159_check : direct01159.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨360, by decide⟩

def direct01160 : DirectRecord := (checkedDirect001.get ⟨361, by decide⟩).2
theorem direct01160_check : direct01160.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨361, by decide⟩

def direct01161 : DirectRecord := (checkedDirect001.get ⟨362, by decide⟩).2
theorem direct01161_check : direct01161.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨362, by decide⟩

def direct01162 : DirectRecord := (checkedDirect001.get ⟨363, by decide⟩).2
theorem direct01162_check : direct01162.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨363, by decide⟩

def direct01163 : DirectRecord := (checkedDirect001.get ⟨364, by decide⟩).2
theorem direct01163_check : direct01163.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨364, by decide⟩

def direct01164 : DirectRecord := (checkedDirect001.get ⟨365, by decide⟩).2
theorem direct01164_check : direct01164.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨365, by decide⟩

def direct01165 : DirectRecord := (checkedDirect001.get ⟨366, by decide⟩).2
theorem direct01165_check : direct01165.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨366, by decide⟩

def direct01166 : DirectRecord := (checkedDirect001.get ⟨367, by decide⟩).2
theorem direct01166_check : direct01166.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨367, by decide⟩

def direct01167 : DirectRecord := (checkedDirect001.get ⟨368, by decide⟩).2
theorem direct01167_check : direct01167.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨368, by decide⟩

def direct01168 : DirectRecord := (checkedDirect001.get ⟨369, by decide⟩).2
theorem direct01168_check : direct01168.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨369, by decide⟩

def direct01169 : DirectRecord := (checkedDirect001.get ⟨370, by decide⟩).2
theorem direct01169_check : direct01169.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨370, by decide⟩

def direct01170 : DirectRecord := (checkedDirect001.get ⟨371, by decide⟩).2
theorem direct01170_check : direct01170.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨371, by decide⟩

def direct01171 : DirectRecord := (checkedDirect001.get ⟨372, by decide⟩).2
theorem direct01171_check : direct01171.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨372, by decide⟩

def direct01172 : DirectRecord := (checkedDirect001.get ⟨373, by decide⟩).2
theorem direct01172_check : direct01172.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨373, by decide⟩

def direct01173 : DirectRecord := (checkedDirect001.get ⟨374, by decide⟩).2
theorem direct01173_check : direct01173.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨374, by decide⟩

def direct01174 : DirectRecord := (checkedDirect001.get ⟨375, by decide⟩).2
theorem direct01174_check : direct01174.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨375, by decide⟩

def direct01175 : DirectRecord := (checkedDirect001.get ⟨376, by decide⟩).2
theorem direct01175_check : direct01175.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨376, by decide⟩

def direct01176 : DirectRecord := (checkedDirect001.get ⟨377, by decide⟩).2
theorem direct01176_check : direct01176.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨377, by decide⟩

def direct01177 : DirectRecord := (checkedDirect001.get ⟨378, by decide⟩).2
theorem direct01177_check : direct01177.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨378, by decide⟩

def direct01178 : DirectRecord := (checkedDirect001.get ⟨379, by decide⟩).2
theorem direct01178_check : direct01178.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨379, by decide⟩

def direct01179 : DirectRecord := (checkedDirect001.get ⟨380, by decide⟩).2
theorem direct01179_check : direct01179.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨380, by decide⟩

def direct01180 : DirectRecord := (checkedDirect001.get ⟨381, by decide⟩).2
theorem direct01180_check : direct01180.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨381, by decide⟩

def direct01181 : DirectRecord := (checkedDirect001.get ⟨382, by decide⟩).2
theorem direct01181_check : direct01181.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨382, by decide⟩

def direct01182 : DirectRecord := (checkedDirect001.get ⟨383, by decide⟩).2
theorem direct01182_check : direct01182.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨383, by decide⟩

def direct01183 : DirectRecord := (checkedDirect001.get ⟨384, by decide⟩).2
theorem direct01183_check : direct01183.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨384, by decide⟩

def direct01184 : DirectRecord := (checkedDirect001.get ⟨385, by decide⟩).2
theorem direct01184_check : direct01184.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨385, by decide⟩

def direct01185 : DirectRecord := (checkedDirect001.get ⟨386, by decide⟩).2
theorem direct01185_check : direct01185.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨386, by decide⟩

def direct01186 : DirectRecord := (checkedDirect001.get ⟨387, by decide⟩).2
theorem direct01186_check : direct01186.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨387, by decide⟩

def direct01187 : DirectRecord := (checkedDirect001.get ⟨388, by decide⟩).2
theorem direct01187_check : direct01187.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨388, by decide⟩

def direct01188 : DirectRecord := (checkedDirect001.get ⟨389, by decide⟩).2
theorem direct01188_check : direct01188.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨389, by decide⟩

def direct01189 : DirectRecord := (checkedDirect001.get ⟨390, by decide⟩).2
theorem direct01189_check : direct01189.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨390, by decide⟩

def direct01190 : DirectRecord := (checkedDirect001.get ⟨391, by decide⟩).2
theorem direct01190_check : direct01190.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨391, by decide⟩

def direct01191 : DirectRecord := (checkedDirect001.get ⟨392, by decide⟩).2
theorem direct01191_check : direct01191.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨392, by decide⟩

def direct01192 : DirectRecord := (checkedDirect001.get ⟨393, by decide⟩).2
theorem direct01192_check : direct01192.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨393, by decide⟩

def direct01194 : DirectRecord := (checkedDirect001.get ⟨394, by decide⟩).2
theorem direct01194_check : direct01194.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨394, by decide⟩

def direct01195 : DirectRecord := (checkedDirect001.get ⟨395, by decide⟩).2
theorem direct01195_check : direct01195.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨395, by decide⟩

def direct01196 : DirectRecord := (checkedDirect001.get ⟨396, by decide⟩).2
theorem direct01196_check : direct01196.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨396, by decide⟩

def direct01198 : DirectRecord := (checkedDirect001.get ⟨397, by decide⟩).2
theorem direct01198_check : direct01198.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨397, by decide⟩

def direct01199 : DirectRecord := (checkedDirect001.get ⟨398, by decide⟩).2
theorem direct01199_check : direct01199.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨398, by decide⟩

def direct01201 : DirectRecord := (checkedDirect001.get ⟨399, by decide⟩).2
theorem direct01201_check : direct01201.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨399, by decide⟩

def direct01202 : DirectRecord := (checkedDirect001.get ⟨400, by decide⟩).2
theorem direct01202_check : direct01202.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨400, by decide⟩

def direct01203 : DirectRecord := (checkedDirect001.get ⟨401, by decide⟩).2
theorem direct01203_check : direct01203.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨401, by decide⟩

def direct01204 : DirectRecord := (checkedDirect001.get ⟨402, by decide⟩).2
theorem direct01204_check : direct01204.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨402, by decide⟩

def direct01205 : DirectRecord := (checkedDirect001.get ⟨403, by decide⟩).2
theorem direct01205_check : direct01205.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨403, by decide⟩

def direct01206 : DirectRecord := (checkedDirect001.get ⟨404, by decide⟩).2
theorem direct01206_check : direct01206.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨404, by decide⟩

def direct01207 : DirectRecord := (checkedDirect001.get ⟨405, by decide⟩).2
theorem direct01207_check : direct01207.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨405, by decide⟩

def direct01208 : DirectRecord := (checkedDirect001.get ⟨406, by decide⟩).2
theorem direct01208_check : direct01208.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨406, by decide⟩

def direct01209 : DirectRecord := (checkedDirect001.get ⟨407, by decide⟩).2
theorem direct01209_check : direct01209.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨407, by decide⟩

def direct01210 : DirectRecord := (checkedDirect001.get ⟨408, by decide⟩).2
theorem direct01210_check : direct01210.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨408, by decide⟩

def direct01211 : DirectRecord := (checkedDirect001.get ⟨409, by decide⟩).2
theorem direct01211_check : direct01211.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨409, by decide⟩

def direct01212 : DirectRecord := (checkedDirect001.get ⟨410, by decide⟩).2
theorem direct01212_check : direct01212.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨410, by decide⟩

def direct01213 : DirectRecord := (checkedDirect001.get ⟨411, by decide⟩).2
theorem direct01213_check : direct01213.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨411, by decide⟩

def direct01215 : DirectRecord := (checkedDirect001.get ⟨412, by decide⟩).2
theorem direct01215_check : direct01215.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨412, by decide⟩

def direct01216 : DirectRecord := (checkedDirect001.get ⟨413, by decide⟩).2
theorem direct01216_check : direct01216.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨413, by decide⟩

def direct01217 : DirectRecord := (checkedDirect001.get ⟨414, by decide⟩).2
theorem direct01217_check : direct01217.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨414, by decide⟩

def direct01218 : DirectRecord := (checkedDirect001.get ⟨415, by decide⟩).2
theorem direct01218_check : direct01218.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨415, by decide⟩

def direct01219 : DirectRecord := (checkedDirect001.get ⟨416, by decide⟩).2
theorem direct01219_check : direct01219.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨416, by decide⟩

def direct01221 : DirectRecord := (checkedDirect001.get ⟨417, by decide⟩).2
theorem direct01221_check : direct01221.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨417, by decide⟩

def direct01222 : DirectRecord := (checkedDirect001.get ⟨418, by decide⟩).2
theorem direct01222_check : direct01222.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨418, by decide⟩

def direct01224 : DirectRecord := (checkedDirect001.get ⟨419, by decide⟩).2
theorem direct01224_check : direct01224.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨419, by decide⟩

def direct01225 : DirectRecord := (checkedDirect001.get ⟨420, by decide⟩).2
theorem direct01225_check : direct01225.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨420, by decide⟩

def direct01226 : DirectRecord := (checkedDirect001.get ⟨421, by decide⟩).2
theorem direct01226_check : direct01226.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨421, by decide⟩

def direct01227 : DirectRecord := (checkedDirect001.get ⟨422, by decide⟩).2
theorem direct01227_check : direct01227.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨422, by decide⟩

def direct01228 : DirectRecord := (checkedDirect001.get ⟨423, by decide⟩).2
theorem direct01228_check : direct01228.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨423, by decide⟩

def direct01229 : DirectRecord := (checkedDirect001.get ⟨424, by decide⟩).2
theorem direct01229_check : direct01229.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨424, by decide⟩

def direct01230 : DirectRecord := (checkedDirect001.get ⟨425, by decide⟩).2
theorem direct01230_check : direct01230.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨425, by decide⟩

def direct01231 : DirectRecord := (checkedDirect001.get ⟨426, by decide⟩).2
theorem direct01231_check : direct01231.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨426, by decide⟩

def direct01232 : DirectRecord := (checkedDirect001.get ⟨427, by decide⟩).2
theorem direct01232_check : direct01232.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨427, by decide⟩

def direct01233 : DirectRecord := (checkedDirect001.get ⟨428, by decide⟩).2
theorem direct01233_check : direct01233.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨428, by decide⟩

def direct01234 : DirectRecord := (checkedDirect001.get ⟨429, by decide⟩).2
theorem direct01234_check : direct01234.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨429, by decide⟩

def direct01235 : DirectRecord := (checkedDirect001.get ⟨430, by decide⟩).2
theorem direct01235_check : direct01235.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨430, by decide⟩

def direct01237 : DirectRecord := (checkedDirect001.get ⟨431, by decide⟩).2
theorem direct01237_check : direct01237.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨431, by decide⟩

def direct01238 : DirectRecord := (checkedDirect001.get ⟨432, by decide⟩).2
theorem direct01238_check : direct01238.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨432, by decide⟩

def direct01239 : DirectRecord := (checkedDirect001.get ⟨433, by decide⟩).2
theorem direct01239_check : direct01239.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨433, by decide⟩

def direct01241 : DirectRecord := (checkedDirect001.get ⟨434, by decide⟩).2
theorem direct01241_check : direct01241.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨434, by decide⟩

def direct01242 : DirectRecord := (checkedDirect001.get ⟨435, by decide⟩).2
theorem direct01242_check : direct01242.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨435, by decide⟩

def direct01243 : DirectRecord := (checkedDirect001.get ⟨436, by decide⟩).2
theorem direct01243_check : direct01243.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨436, by decide⟩

def direct01245 : DirectRecord := (checkedDirect001.get ⟨437, by decide⟩).2
theorem direct01245_check : direct01245.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨437, by decide⟩

def direct01248 : DirectRecord := (checkedDirect001.get ⟨438, by decide⟩).2
theorem direct01248_check : direct01248.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨438, by decide⟩

def direct01250 : DirectRecord := (checkedDirect001.get ⟨439, by decide⟩).2
theorem direct01250_check : direct01250.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨439, by decide⟩

def direct01251 : DirectRecord := (checkedDirect001.get ⟨440, by decide⟩).2
theorem direct01251_check : direct01251.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨440, by decide⟩

def direct01252 : DirectRecord := (checkedDirect001.get ⟨441, by decide⟩).2
theorem direct01252_check : direct01252.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨441, by decide⟩

def direct01253 : DirectRecord := (checkedDirect001.get ⟨442, by decide⟩).2
theorem direct01253_check : direct01253.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨442, by decide⟩

def direct01254 : DirectRecord := (checkedDirect001.get ⟨443, by decide⟩).2
theorem direct01254_check : direct01254.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨443, by decide⟩

def direct01257 : DirectRecord := (checkedDirect001.get ⟨444, by decide⟩).2
theorem direct01257_check : direct01257.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨444, by decide⟩

def direct01259 : DirectRecord := (checkedDirect001.get ⟨445, by decide⟩).2
theorem direct01259_check : direct01259.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨445, by decide⟩

def direct01261 : DirectRecord := (checkedDirect001.get ⟨446, by decide⟩).2
theorem direct01261_check : direct01261.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨446, by decide⟩

def direct01262 : DirectRecord := (checkedDirect001.get ⟨447, by decide⟩).2
theorem direct01262_check : direct01262.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨447, by decide⟩

def direct01264 : DirectRecord := (checkedDirect001.get ⟨448, by decide⟩).2
theorem direct01264_check : direct01264.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨448, by decide⟩

def direct01266 : DirectRecord := (checkedDirect001.get ⟨449, by decide⟩).2
theorem direct01266_check : direct01266.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨449, by decide⟩

def direct01268 : DirectRecord := (checkedDirect001.get ⟨450, by decide⟩).2
theorem direct01268_check : direct01268.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨450, by decide⟩

def direct01269 : DirectRecord := (checkedDirect001.get ⟨451, by decide⟩).2
theorem direct01269_check : direct01269.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨451, by decide⟩

def direct01270 : DirectRecord := (checkedDirect001.get ⟨452, by decide⟩).2
theorem direct01270_check : direct01270.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨452, by decide⟩

def direct01271 : DirectRecord := (checkedDirect001.get ⟨453, by decide⟩).2
theorem direct01271_check : direct01271.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨453, by decide⟩

def direct01272 : DirectRecord := (checkedDirect001.get ⟨454, by decide⟩).2
theorem direct01272_check : direct01272.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨454, by decide⟩

def direct01273 : DirectRecord := (checkedDirect001.get ⟨455, by decide⟩).2
theorem direct01273_check : direct01273.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨455, by decide⟩

def direct01274 : DirectRecord := (checkedDirect001.get ⟨456, by decide⟩).2
theorem direct01274_check : direct01274.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨456, by decide⟩

def direct01275 : DirectRecord := (checkedDirect001.get ⟨457, by decide⟩).2
theorem direct01275_check : direct01275.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨457, by decide⟩

def direct01276 : DirectRecord := (checkedDirect001.get ⟨458, by decide⟩).2
theorem direct01276_check : direct01276.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨458, by decide⟩

def direct01277 : DirectRecord := (checkedDirect001.get ⟨459, by decide⟩).2
theorem direct01277_check : direct01277.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨459, by decide⟩

def direct01279 : DirectRecord := (checkedDirect001.get ⟨460, by decide⟩).2
theorem direct01279_check : direct01279.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨460, by decide⟩

def direct01280 : DirectRecord := (checkedDirect001.get ⟨461, by decide⟩).2
theorem direct01280_check : direct01280.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨461, by decide⟩

def direct01282 : DirectRecord := (checkedDirect001.get ⟨462, by decide⟩).2
theorem direct01282_check : direct01282.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨462, by decide⟩

def direct01284 : DirectRecord := (checkedDirect001.get ⟨463, by decide⟩).2
theorem direct01284_check : direct01284.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨463, by decide⟩

def direct01285 : DirectRecord := (checkedDirect001.get ⟨464, by decide⟩).2
theorem direct01285_check : direct01285.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨464, by decide⟩

def direct01286 : DirectRecord := (checkedDirect001.get ⟨465, by decide⟩).2
theorem direct01286_check : direct01286.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨465, by decide⟩

def direct01289 : DirectRecord := (checkedDirect001.get ⟨466, by decide⟩).2
theorem direct01289_check : direct01289.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨466, by decide⟩

def direct01292 : DirectRecord := (checkedDirect001.get ⟨467, by decide⟩).2
theorem direct01292_check : direct01292.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨467, by decide⟩

def direct01293 : DirectRecord := (checkedDirect001.get ⟨468, by decide⟩).2
theorem direct01293_check : direct01293.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨468, by decide⟩

def direct01295 : DirectRecord := (checkedDirect001.get ⟨469, by decide⟩).2
theorem direct01295_check : direct01295.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨469, by decide⟩

def direct01296 : DirectRecord := (checkedDirect001.get ⟨470, by decide⟩).2
theorem direct01296_check : direct01296.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨470, by decide⟩

def direct01297 : DirectRecord := (checkedDirect001.get ⟨471, by decide⟩).2
theorem direct01297_check : direct01297.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨471, by decide⟩

def direct01298 : DirectRecord := (checkedDirect001.get ⟨472, by decide⟩).2
theorem direct01298_check : direct01298.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨472, by decide⟩

def direct01300 : DirectRecord := (checkedDirect001.get ⟨473, by decide⟩).2
theorem direct01300_check : direct01300.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨473, by decide⟩

def direct01303 : DirectRecord := (checkedDirect001.get ⟨474, by decide⟩).2
theorem direct01303_check : direct01303.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨474, by decide⟩

def direct01305 : DirectRecord := (checkedDirect001.get ⟨475, by decide⟩).2
theorem direct01305_check : direct01305.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨475, by decide⟩

def direct01306 : DirectRecord := (checkedDirect001.get ⟨476, by decide⟩).2
theorem direct01306_check : direct01306.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨476, by decide⟩

def direct01309 : DirectRecord := (checkedDirect001.get ⟨477, by decide⟩).2
theorem direct01309_check : direct01309.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨477, by decide⟩

def direct01310 : DirectRecord := (checkedDirect001.get ⟨478, by decide⟩).2
theorem direct01310_check : direct01310.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨478, by decide⟩

def direct01311 : DirectRecord := (checkedDirect001.get ⟨479, by decide⟩).2
theorem direct01311_check : direct01311.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect001 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
