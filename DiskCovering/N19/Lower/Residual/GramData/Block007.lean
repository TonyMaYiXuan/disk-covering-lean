module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block007
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6177, r"4FOX@2k0/N)~J9Dlz.1hfCJp;0lwad;zPH*n&p52&9cCEiL[(@uY[aT*TR5b@3*$i/GmYNlIVaP?Q@P&2Lk]O9~:D8L]mg42ZKmt(:(%03R!Xw0gxyF@DJFYC7;d+fS:;gCCC5@N^vMO@ZpBb3e9NV1K,rCO[-UyknAUE%!=eW5D3E!h(e=tx.rLCWCf~202j^[$WCizI?@TtHI$%0FWRJc0F4i+ht.MRrK6Cx3h*O2?V,HCBB:HIj&Meu@yGnG09ZhY2,Jv3Q]2]2-Ymoz3^5E*/#.G?;,&4Hq.fmkB_loRj35BL.5B.=Nf3H/fa~!^!U8).0p5=ThyW,1e=3Lz1a9WC$Uz4XBH.^!M*@^=2MtK5QZu[xo/Qf7z7h#Yv/]LM3IE[Oemt1~QY4Up#1oTaXz.jFB@iw5:IxWFj;fcdcjjeuC$b8I-i%W_(7e5o6)sRLvuM?sp_dg?D)_zW(r:pa(n*3X@@BxQEb.%irSymb:3%DC5Ks@eC-?Aj1T6-_7BzjKny;%qkkmj+#LG$pe]h6YmWAUg)Y!D0xW@IE6eFQznTy#D/KESyHu-^@*Fd%w0CeuFKv0n~P@Nk*P3BCt.tISGvu[@pEO3x9UwOU?M6qxJu$b!Z%cpaY%o~wjAPR186iOE?x(7v8mU)cXS3J*HKD??J)#3Pw#&ld/m&4Xi]ej^Idj0sOf6$DZdP?$@ga/3g+JzbcfLzWg+VK,qF0bZ^%A7P1XGGW-DE^eB-6vyq(86K:%cDM]R~OGc1n=o(z)s?ssUAzHoBkD1bZor81gEI#J~4c^Gy$x8Vsi*!]+gxM2g*ms5x?)/ud?Z$;:%li.bDl,?_Xl%b9mFxq[s[8ECs0ZJv0nB(FaXBnXa:D$X9QdRe(kbKEG!=4P@B^6n6JZTNc@1)-7K10~kO5ym!~pcmx11=:W:9?*b43df]1d0)p1hWAJiAg23zkz_Nmbh)fld9BatkPAc.YS^-:alUf]t*dp7-!ifL;0Vf^]@]7k0D+w[QmBhV[GaXl*i4#n~+Gmhz3Y0=O.hrA*f.Yu)gocI5a@HB^bu.rcCpvdW008&gfh@S];yoQ*KxnLMTB]BM?(7L/yq)sv^Nr&&qJt72,N1L#H26)D*:@tHm/q1tuTVKqM9Eokr^,M-RHrluxs]q^No@z%,Uz=,]b?M,*(I.PmS*#akomn2-hZ@nTy7oJ#e1-^9E;tbbq@&MZ0MK/0gI#v8vi#@$,N_8k,X+iU?DjHBHHJSv,~~ep_8:8iud!4ouxx]94S;J5;e6I2p7W0[D==(pfRy9bo9$Jy]]ij&p]~h*5k0/fo^2][N[r9)3P7[@P1ao*0Hay:$mABl$Z1@OHlf=1yAM&hZ:!YNz94?eMgbWpP_l:4z^M1j?9Cr#eaymbya/w0,Z/HLC,)5lsJ9o9T-$1nl3E3yQ4LS8dph.5NYp=wD8=C$ag)I4?(9k6Lo6%04D9ezh8CGjmf~c5,H^u%$lK.!-eHml5:7h!s]]nnaf:Z8hPz!As4!?2]^B1?!Z!.,_u%Dq]90CIO%?$Sl2AhL^?+BNu4EJ3Y/glKmY&r/h+rLL[;Cc7=_SzgIqW%bFRv!JE_VvWMRYg.oJ0=yvk#g1ERU_BkJjYhQa]R2B!IW%nPS/ll^EB6Hk?tU/-~Fi/+G%te,*]MVe;y^0Kmk]J$qkQD~+Y5!I#5PsXICQw^9)QbGn]kCXWiwrX5WIEG()^9_7L1Q8VRkx=/I^AA#eLItP*v,_OB1w&2bu^UBM;R6;cEK1nQ?,kB,v[*_;$cz?zUps!d1M.Ec(NZA!/&36O63.w&pWTp4L)Pg02XlmvxKU&NZlcGiuf5.2EzOST%c$^9t@87V9H_fxyWGY~8qnbY7%$hYiAqUf[]J^RES!ME.JXd:$CeO8F?_e(KKA=~D!6_Bd/VY/#&Bytqw;jI8X*yS[^6.XDC!ySB$Kf=;Mivk)9+lUVfon/Z3s!;-Ty!zJU_cS?%)pXvoYkr-Zg*,1tn!P+Dbtl=qG9DST:2Vj[~*h&W:~A9K-Sk&s^$]NXMEb/]HXJqrjVpN+w0x1beOM?SGK.]w/Ph.-T/x,[]MMs3yk.:?P;n(k0u32ExFU=N]jfpG:9G=9wGSD2,KPy+ZJMWGAF8u[cfPk]T&OQmMBs8v?icQsFbcJ0U6Msl]8eXb3.Reja5fp#?f@$XHW;-1U-rPzD,S.1c7N*XVBvjsU:;FeHNnKG1X.9_#.F8Dv,MZNX0&000aRHag$]%jc=%A-f_f%I%PbF^k44d6E?3]$I1)&H$Bm0eXj[#Whf-(pc2aJN7yI;0k,ei))Q&*0JnTU$Af7L:SAxRJ&[%bhs~[pLY&1Im/Coy;XEK1O8PVB-Wu5$TA*;CUFegZ2_bwIU@lfK~!gONp-t%VJTR?elFtR5Sc+XJ&BNv9&F])qX,?PG%*$1P4lgR+c=QP)#G~v*sgLpDIv_QrWThZ@+lT!FD6uJR(h/*PjGfdSAwfnz.1)f(1]2qw^$@k?8^Uh#0p(zV+v3+2pKa~-BY;^B%sRU[6eE197H(Q8Gbox)B[1eAQ*9@O^qpt1Po4:t0Hai+rt#dPzu.u4W!U(,6bR51o&Dzv:2AZ#%b~$4aGz&crGJkdJAEAhBSNhFW1IRZKQRhX7/v~WCENc96KM~]ZBs7kDsd)m&C8)EXAmbn?ugdySJFwpy-appDUV[UYH8mL6ozd^0^mLy+55vUkGzFuSm-.%BG)I3gm,P#91b90a64usSq1Hp,va6x-,#$Dh0Ce8o*2LWf&5bL.Z**.k^9Sc1*Wd#w3ahb2jM~A^gvoy(J#bfbZZHfYtn#q,X=cKq4keC.7n;e+Z[G!N))g&2vv:?W4;cGWeQq91ZSWQkZ_QaKuiOS(mU7?CdCzF8YFJLV?5pCB9R^K9Clv777WZSxs~pU2f77y!.EtJGT$B%EP_1SEk?h#yi*~fDICH]f7X86kOZF3J9A%FNDMaF[(EbTqpp@o55X3,]WzO?,!QVnH8:MgbtuKlrKs7.6Hv02d=zE96$$n,~fEd1i1hOEs~~v7pS$3Q68+Pwp)+Z-jNZP0E^[8=]sjm?/0t-bC4E*lm~_Y7b%[d4_7!$pa8kI8dwzM51gPrM.FeD%/CSm3A9260T^G(P2OFgRsaRiF.VTJ!Vwa_g?X%M8j)%nVH4.G!wRIN;l0JcSs+H/BRWC/!UP!rM4_KWl_NTqvg:rrlAUgu5&%lp#6tIl.%^XJX#.SnT(M]YAR/J?a3vyHvRsCw5h)(#z95Xl1Q+-@PD?EwwJwu($@.oo8qgD)+1C=T#&eVlgIXo8sBVnBMiA*ph%0D~fx]U/Ur3C^:H?FOBRmJf8zBFx[Kg!(TIoW*+i(ORsJ=AWgv(0+lPIr^HG4MSuLaSy/H7126c=Kw8oX_=$pYoiv-/~slhI7d093kQL6CtmD*6e;!UQdyf73dHus5z3tYj!~qPiV72t+0[,5_tjE:kcEAm[8zH8U12AYXxSnnLjvZK^JeCK3Id9pswi:iNJ_vJkewnj#UjnV/0A!K69uNC2]NNWeqKda^;hZ%7Zsg7S8wXb/x4-%B.XuXos!B&D-oFv4Q+-,;#6,CW%q5BPKN.0phef&ihVm)D?x7,+na$B0dY*)oP-9OvF9UnBqXeqmq$z)%.c(E*]T6r;V@V,uemd8(DSW^cM+h,JMW52d5r1[IeRc9#?8BgI8WSN~:U!?MfnStIjJuDs~ZtAI6Qrt-Sf,^ii[q8k/JgO~j&o_(Wa![Qqrt?ZWI!dTJlBeEj[uhZcKE:picnbT58*D$3rf;z&M=?jMjQ3-*@-l%?PJd((UQ(NHVF]x3dx5zf^!PMB8CdB!^@8(7qlce@4ijlV7GzeJab2*&=3E1m1UNk~CW*NiG0bmzYVJz[n)COU3kG;k4v3BcV,5x_Bx7n^]5+C:Tv%o=wlh+YQG)1.3&B09E&SaXPWzh_x0@-@:Lk3!w(]=nwSGHSZ1WFDf+67x*Et;K9VNVw@O@J(KxWYvbNR$YnKtL%*&TMbl6v280/&1/rw47vQ5R8?#1fRv&ho7waT_CS,(1j:Cfs@9pRKRK&)Tcg0?o_ki)_nEM%0h,~qFGw*-gK,#?g!97y!?Yt-*9pRCw&Oy!F4OZ^M5,kGsChURH9_8ZCl.qohP8)zeOSgK2ST^bTDomwu/*j$oaC^d?g[kWo@L^K=q%K!k)dWeq4RZ#@H5,01ZodO8LSM-/j(uwNZE]!8V;UCZaaNDPQ?(jx_:+lynv3xy[.L!M9b+3p@~ks+n.p=7ju&9=BEXjPU7iPXt5Pa*-p5^Il@7M)lnaSfWKY2[G$:trGEz4c-n9ZJJj]qAj#lDk(?Cp0B+RnMLN+baecHtKF5*f6wyu4CqZf%pRNAt~xuGaeHe(6zt@Dz4L$$%5F1BrZ)5=FbmVBh/&_zzd7v47([Z2W?OCga0-!p]laB[L]rE7n1Ddg.sWLZBLW]qpv3b+&azq)=?XbJp-zrljtNl(R-!X)sdBAE9CoQ5M:R])V-UDejA:fY@g^l0dQ-Ce13;AyB!Tk5([TqL+^G!]vaPA@(S~cbuEgiEdF_j*UnRM:QO9U%R7xWN:=-^5r/T]fv+3KNmMz~%fe^Nf]-ii(KtL0ZacQDR]cmYE;I;.v47tD2fqqEGDC4+kcgq*Qw85xY@eEn!]c~O5hXOlDU27LO#sBy@f5R:fq5=7^007J?42]iQ*nw3jt]tSNC@Zg$s/l$eghW+Xp:8cpB0uDvkfv6!O),Jd%0gK@nDlaO&zjl=9z3kpjKV)_:dL;zofJ.##Q9A.3RnZWmtLFmV-)wPZe1?&X0!?v?U[VA*p0no;65L7dj=hX5JE&eC-QBPs-G-JXoa5dYS*oSBPe)J]lB%1Zwu5=x-[:JyI9K7b??V0nt!(w@vjp18*]U3,:FVR.Nb:Q8tSYdq2xzXR[]uN/1[1TY.5^=:X[E*F@aeW+9=)chB^LN6[7F(I+OS~wl]CnK475,jBTeJ7*?mH0?&H71$6ob004~Q-3DLX@WsUT)1iqeGjwx;z/E@w5FdKBG&.k@5Gvjb?652Fce9LrbqSn@/jtjydX$6ZgDwCmxyG#rUVD]mP%e2UFO6ABbS#hY$K[yxn~AlpaEk$#.:@kcBui2H8fM^PZOMNTb6[:[A#mDN01yz6@J$.j10kUr;Z_m~hMc:i.XcbN)n=U[ML)*0EdgQ6xaN1T7FnMz8eyD#xZBNF0y/SkFGlJsH+clxJ4wFF@d1$T0nPyUR%E7$O*ED02POXnCgq5Y0qMx8&eH2Ku!0V*7c@$4$B#/Yjp:p9S[SYV4-&wbw~z?,YrqKTJmlkFV.*:*QEWQG7oMMjnuR3*OvqFKE,S@Spt#4pKVgD98c*$%pLa6t69AruU*.4*pGoNoJEP*PDphBq#))R9Y[s/bOJW)/2W0E~yytJqZn1-?BQ_A;[y:RK[i@]D1I@U,[^ROJh_^7/yVHpjn%QWEygl6eM*M8ggmsOL50lhhHSQZpy!UJ:RH,11PPnS==Y$zCg;aO]c8f!rLA!R)7VH3qOE0MqU/T4?1zSmhh-:E!YGvH9S3f^jQXnpvfOi&;Cz4::W:GFoDJ~M?t9P,Ts/zeZX^j.4j007GK:~~#Mp63lxoj*li318du_fYE0F+_uXR!=NBu6cX8!X6uPoR+?Mg@840g%P;A83t6.ny09.y0F$j3I,!,%3*&l_=g&Q!?]#;$DF~lmHhIqjDr8goCsO;5afHAgyJfOv)/u+5i#1T:UTm.T9HY!XyvC2$oO@t%OGMAr]Ofk3?(WQvjIM+*Kp7Ih~Evxd-bfpWr#n!/,.Sf50Z:fVMyaHvo._APayd2n)Z[kt^U+00@pCKoz)hlmH@Z7Z$ZDN7#%202.D=!UCBRq+1ekDFS^e.N[c7K(hb~enhVPDZg+yLsB@FH*-A(C+N%qX-SWM+YCS:Cd5JM7o(3LvKmGJ00r*m(E&^K/!4U;HKdRTU;6?g0J8zc-mS#Lhl8Wqih+F=LwKt7%ynM,Kda:ioR)/YDm#!X71]YbeNst6EnCh/[b71o%GNJJ+R#1;*#,Ypl~4#kt)!N^U^^FkY2Tz0ra%b.)lRX[)&t_D7wi!(2$O?kwZG)90uol.agBoV0bzl!$pM3-igenXicNai1[gO~kQqxo;a!Z1KzBqT-1E$USjn4N]26WlAprqL%=y1gO,.Bj=&pucvvH!,^KCm[Dkx4vL)b1TKx1;0.E!VMc&Cl9ssAqJ0DBM?NI5MzXg_-W/kmXFu:-MM3LKHLJ-lUA+],HnE1WMKA[xAefG[JY2&k5LEPLA?ri^XiDj!Jp9;YuF^N4wdP[QZ=czu)kSCyc]@,:;ftTLD62&A:,BH^DG@)*E#J4;)lDE$:eh=8AWw.T_ibXQ+4o,#BpdAZc.Ck$ao]!ZZy#6type[x%9LgHcKwyR#F=CUPM2Y[KB6:/46.](y_3;KD$?ODelOW#4KtkymIA]Ng389DRu3u+vR/n&D@ILO].xVbbrYDyWo@2(1ku]@R6d)s9Ykwzmz/ccfTrLNPX;l]0J:n;^IH4r:N;?~_!GQ&b4ohCS+@hLHHx!UzBvRUO~j@#0~vQvQTMgWbHRFIM:SoQvN8HaQ/QEi-Y28ti#b;arI4GE]]Z#D1G]OtO7C6:(i.is-akfuxO&](;gig=s]C6E~i24dROGK&x(MViw@gp3n&y_Hru*G;l-/=JD0WF-Dq/%Wt6tt_Y,evdw,xJh)~$;.9g7M@+INViGXR3OoOWFm3:e$o8?]%]!b;9HXr(5Nc]1&9CRp#IyoxY9SN2d[A1N++H!?z9HXd5:BP9TZHWu@:,gh4z]*EUsiV6B.5yVwkb1MR_:rktryD[FH1h4.3mk5H4CS@Kabq4eFV0Z$4gDcOO@!KK-&59no:;%Y)V*@Jm?sC7^UIT;lm86jtB[37&Ge=fBD/r0xI#xsF5v30*(QS7V6Df*i:500M+pFf[x*0VSl!SoPQ$:2[?ILZ@!i.Rz?00Gxx-po3#B-)f0WY7g4LB)KF^d^F*i7JS8m8[P(1L;rM7qXS+9OY3KiF_ij_$bI$dXIGTz6809BXW6HCoXf5EfhYipU#5M,TdQ#FgAR%vtu*W~&)huIyBh*2UKs8==oMg6bY-1$fP)1AAf9s2MPL1War*N!L[3NMveLNI/6+8H$sbLpO6dvm7LH9*1(g5*hw!B7q$.Hl5Ucmgu1dlNU4N4o,[1Z%yZy(~5SLQ8Mz?JZD#g?QZUkCIhaND67*k_rZm$&wn~M1ItZXO)R54CTbs9S-]P)k!0CmG[gq8TTJOROzcbPIdMje:[b(t76$_JmL!L0@@cuOqEATnffjF+aAF9+PMMpjYA^G]Gwj!z9^moJ?Pk-&rRkRJXv8nGr,*GGPv4a)o2ps*Ai2f7?YK-YnWBIk]E#6v-MJIF3.Kp;O]Y1s!yv[r2LK*GcA:wk0+CThj@2MYiN*s)z*&TygxKrFhEm(Wpk?.~+-Ag_;GKJALYnL/K1LeHhopSmc3HDdgA3jiXs(+(-EJ@+J6XSy~o+*U/5hl5u6E.[.8A?=F1cP2yokI1v~J=5ofN(0q^4(e))Q2o)#!~q&snx!G;0Upt0Vzt&~=^#qR03D0%h1-CU5ZV9:09@=?lI5mQp3qn9opP^#l]qC4;EyL5ZjSA[H6j&]cQupt^BS#RB@-LXiU1L=nQGjeiA[IRF9,)=09~X20eIoy3Sj@U3-/f!(K03I!2.vtl#3;Mkon.2G(aYQ@cfFFYJ:EY4N7~+XLDI6JDSP,4N%mnsZvjQ+_2OwVF2u.QctiAU:L!qzxt^y4k.?lKzsRInuBee#.UxAQQkwO;u0H]gP44%NhSz4)~M@AALBC!z#zg!zhpIMV1R/jKwf^8U@e0G5HwpKAqDoe36_6/Km[#?LXaw2zTf4K[v)@G-nYOIs?rm?u#5)?,I*Xj1FP_6i((A@vdO-v#sS(Y36KI7YH.z(d?4b+z%CFig:%s~V_t:I[c-a,CkYGrf/#)m8AX+aSv9ka09ZomhzQAXF#3PInH%nLmV#,!FIYsrmH@zxB*+x4qIuwB[o,,Q/3Ym,8a90NX*q:4lhsr;9y&k/,Jjl^fRMxH,+%rEfz+zDKzLvn#m49ICg,)40z!nxf[$@i)5PCz,JoeD7$40Ja$~+6eFfXE9OKWrhohzBKhj1vXAaubAM[;lX-HNCQ(aN;1Wh6Lom%:E&rY/tm$%t2(mJkwq33R5zULXjx[EeB$$vXIVZl&y?:bn1;hZUf[@v3WQuJYi28jQJelZqvE:2Thomg@v7HS6~QXo&Nz*5~dcE;a[!T.jW9g*M&M7xk)nSM6f5O_WPCTmD$?0DAGk[ovbsFEDP4$kgWVS@uTH_z1AyU*7v6[VG#(GS[RnDspAR%2glj$%we0ijS$$cR~G)$&.jtOC*tgS2-NFAvybj_(GbDE#b;C3)DpKqChvYs2]7aqu9hDweYtTMVsx*.wmo3-+Ng!w0$!Ma!jw)E;(wx3zL&,aNpLxnVWO3k(To7QZr4gp4(f/6#cXS!k4E!SX.vkpKVx@oWq:AnUlIL]22@67$mF49#:kWUuv]vK]LMtF44k2sk8fxBe$DLRGt1?a5Bh3ZA]]K5ufB6QZGyW/a+)*JRXd@kg7kc2/nTv6[ks^F.E$j#GlJM;?p(Ge2(w.?s&UfXa1qH:UZPt05o0dh=+w4WH,xP[o06KOx_4%q$japWrgIYVEtoR+ytghuH^Q0K$z4wk&&A%c_yR9Ai.bdV[#oX632m^DU[f0,+s]u%Nc06EA4JIp7;65NjuZ.8tQ8zHqi&G.JMcxz]Hu1iez1djjr*g/Tb;&+o.Za4k~A])0GRa!:((08!(bR3L,?5F7,-l^R~g)%D:Dp9htCsv~_x:?7a*js:Q.v_[,icB(!)V-wW)Dk=vOf-Qq*k1[Wu=8&0i-iF-EBqjDT5[,cjA^Gkgb^-q#!-:=P#%LK2/*y4HDqKIj]CH/tn=$fT,;ucKY5m;_m=w&nF9pHLW^(fsTd2-Qw1_ib]?o5z0%@y@gA-&/NhiQ7:r~+B*PlCU]orcwHvMofovuRP4lZKb%pkzI]l]B/G%g]M591#ZaX!)gR5ut./!FL7^LSOBj3S-tVI@Ik:ZvyK-0PD(A,Qh;Nh[[Q[WaV97anZ1XKjVl[Bl(sDSv%4WhbA^;2WEL/RQ$hV_Ps32e)3%(H=E]yRY]E3OQ4hHBbR;JKg&@CPHOnRtE+N99A5CKkY^[q/?soCv(,*%lg&7J7Zy^;nqwzcsoxUg!3XSR4(%Dw@frL+i-~0!PV0toPSWp5Wa#i=&S]St@JRv=(UY5(.Zi]+yYV:]J:~~ADZqav68H8AnO/^r=#(zqj8M~!3B;c;,r2,bC+nO;Y59MxAlsphyVnF5G9G]q9:pq9qd/EeA=1C6f#6XMiD]!*n)1m-K^~in~SE$:IOo*+XQDaut1!~/_C$dLX%A,@a0x4ohgf,bv&*N$q]v@+x.:Ec9wttu*)izSEY%W0h1$PQbW=Y^1C5yMZ.SRX@muMM[~[R%u@5-ybk*K3^T^$,*4g,l?WFMq;]lf5H~[I=8Ok1$-f/Oc9+$vBR.V/fNS+L32,.CE0&3@pdkbFaGwv1R?S5b;4$,7,$vO~E2oV4B#r;9iD3XE[mFw_Bw@HR]hU&Ox@fNS000:gHag$]Fj(Fsn[-:Y,N7&H:3bCw^Lc1KoR5nxE&&%/g%Bu110v~C?-2ldR;8cJm^a;a9SlXpS?fIpU=]S2vb-eCrD,uBB79aC(UcL?#8i*h*!mw0,t:4@m_/f_,~a#tyjYSXONu6+EfQ1Jzn#I%p4ftLi-uR88[Npe%eoC(PiwqF4:n_1uCcJUMli1GZX1zsZ:S^@X_Ls2s=wwBH~pteRC@SG&H.U&3*rgEX)].Pr4DVU?f=I]e6Iz#RJBChRuNCpYNwzS:=(lchEjp6n_C&(94RPtl347(mCCoX&+)jJyeI)fK$5z^wlBYGE&r-@fEkGgrdw(!Rny=Wo%CXS-tPn9-bo.4r@Rt0m0p-Fk=]I0sN-:^GWB,qHUN(B9ABVVONbdp4YUukNT5%NxiIX)3b$)VSd*w+kkxKl0XdNB,;nU^/NuU^!!Tk(6$LK6acmAywdaR^e!(zsvd,0tJzx%mgJFz0=rO9:%~rzmuCKnTffOW:&AL~@P:#?_=V&z=;SWb-XBI+q+4yXhOab6fa.w!Ss/K=&7Q&I,=O]eNQwWJxFlbCg+FC0z885&_(FO4JEGI=4rhQvA-6VY36$pbO1Ohv4hZ=p:32nABAwB]S7=p=-Oof60P~b_N,U8-~Iu-!SyD;:1VW%lp2w(td4h-=yi#kUtg:c!Ri]gM[3p$=K0FESG)P-qBquMF)Jvi_iv/SBzwF*.026mfsDG*qIZptD]QA;;MWMepWrnFSli8;WgX*z-j;1%P5-kHUq1plnG&/pK2/1yCF-_L.M7uiY*Z822BMlrEuxCLkmK%DV$iv@[1lcXC^$?a3cmz4a*;6O(]qn3@n(X&vE0xbs90X88rO%4qhOaKdrRW@LwhAFdz63npffMLO=X(~qselY,-D*rGJS3pXJLTnin]f$VRQZ5-n;DIE6xRhfHrb)tU0Jnjzt,olHqy=7mme3b1s=d,$l9_%zasUO$3P1um-Ya]S051p&Cd30+v.waqr,.kPs2AZ/8!+^SSsx6HXLg3;BPjR6v[b&7T=/G)0yXhbl1vb[&S6V7+DbZM#;^zSd/-ucA,R$8V1cp+18Y+73+&Yz#ZW~-K0Z!jBv[b7ubs4%/ad=Y,P-u;K3!Z0]6G6GtC3+SLcRNL!jT2T$__]Ex6[iM1&7,JEC:=ImPeLTAaV:FWK)/g-09;+CPK#xMf)-i(ErNaWeXs$cD1qw35$aWlHve,pcS#fEe105.xm)[V68(l0mR0^X!-O5kj6t?M97Q&.dPD:Kr*2SYOiu5xY]JLfHyd(EDSt!!9LiW%4JJy0gzr!BOvg)WxzSoRb.:hDNFoR3;;85Dw664u9vGY]_5.f&?V^tg7a+U4#WGjM~llT5rywSIQCwj]9DAXcYYc^&jHh05=gqI#cVO@1RgE92M%6H#J^:wthA@hl4~jWN8nd6aSUMdDOZff=WX,ts%Zqka/HavckwlNNL,wS,31Il&$R2$vWjO9!zjLHxcVKtA#;x!9Ku@&cdI0-RLa1X54HesEaNP]Ff1sO#yc[4J%eaw+BItOhH)!j-_76hVR^+^V.@aL[sxJ.1R*=q=RS&ig#x.:&$+.v2YYofk:(DiEu;BcZkb]HS8Wb9vyt7zit^aefW?*9r-/^:uw.JL@ImzIvI#oxD9WE5&lSKRh#nUbxT@vB&_9*YneeAmPpOey^38_+D/]JeX4vbJWpFf+UyB;tk=T5EVP=zS31?sr=1)Qz)J#J)Lz423g3E.Zux@/&b=d1cG:Piy5=^L6#UuBv6b(wyjnqc3,pErjam]s5g0Op(y!D+_0K~=1GDc2@T=YT1h_de^uNoapIx1r!G4ky3Kh#A)DsTiEZ~Tu*4#kxpq2VrJ;ADh0,sgaQ4?li&g8::7wMkzLHJ-kL(CzoAMHhomS!(]B^G)G,2thj[/oZmw$?dcb;-blmG:$!fXKWbO.g@6a,,lx?rlidTODmH;n8Vl^HK1?o)_BKg)wf.)AZwj(]oB~U06?U1&*W7E@AC-405&Jjyo@k(A=IPS130A_ubh^X7xMwjYGN#D8$wTSeZFn9KtXAs6d[oVLB=_zuR-#7t1(I;L@K;E9w0dcGG%~;9?&$Yr6C1DIecx]/?xv(@96j^V1,BAYFzo7;Hn^5-5)[Q#S]042P^sn-x;4cvTd$,,e$)@)5rh)LIKaj:*OVN4;SWZ0dzhvKykdlm)_(ypL@svW!1Vc-hj$eA;EAar@^8p*7XAmFKjlRgD0#)=Do7=^NHu07)3mP4XiK;n3:gSz~@;+yl(4F6Cu1pnnSXLZ,C[Xtu2ANe:hrc$SB_2UkQ5DEhKP2Av4JVfFasG&r$Mbh,(_sl.s*2G+/MDY#aX&uVPe_2ZuBu]$dr4Tuc8DBT!im6xK]xN+?(0N3c??8Y!Xi@@Vz#4lM.@Vds(#zp6!gFqM:i$[bC^O+$5SQ8=DBe_0a108P+Y+O^WFUxnuS&H]y+iXW2oCDsf+Rv]N9N;~OHHl4J]iL9@2MQjcf3uRj+fUxO7X7E%9rVF[@0]HW!08xMh,w,8K7AeCpkxDdhR/w;9J:^NoVXpv8Ek.(;OAVmwmmjMHw)i3f-)]k+s1p1fjl#6T/2YVx.W=2T&!WTAnY:x;5[?:a*;s^.rTh,wBcoRNZ;sbH%R0z:!&tS;)-aSE9Qf9k%aY:iEMxPSM8;Xb;gUEZ@Si(ZeOIC1EL2zrWF1c[VM.:Z=q)zr!%9E=0IB-2hi-A3spFDBoMY$MUArc6Cc$H~ELK&Zx/9veTF5T=S9lXsl3EHZco[h.H_**3KeJt0(_?3IYdE,uMh]MHq*4UQdc2:[0:C0W*i-lCnU66_BA^lHH!)(kD]v1FciNo]O:Kxfz^lU5A%aH$Qi&1pGF[jjQMpWV2t#7~0mwNcZ~y/Vz%v:hLM5u#Sb@F(F-ciownGkBl70@HfMD,JJ+u**D$+;OR90GF7Mc,&Y@p^_v!@v90t.dpDk.;kx2KUE;:1o.ON-$?DU6.wTCZ]D0F/ONfCD9e0a*DBZ~y/adYDKOSaWS=]/Y%r)d*)@Lu$Xf$Lgt/Ik3]cU?DYS5)48&!x@T9?W)[R0DKM--A&U_H,Cn%WEx;V:_:fqw!B3xGY7Va(B_Y:!CTX08T=C1MytI;[o0:nMMo$@(Mpl=6=7*.oG_]2p304xdz~I_T?]ZrmA;iZ1q!jw@~VeAI]!SCK%1K=QUR#+ytR$K#@=h@0h7Q1AI#RfyJtOcyT)MmR:^iz1GVHG0#r]aH)p_;(vQ8jK94pT8@XOb4PIS~Z-EYSZMIY))RoPub$wU;UYSN_RNnZ^0aoh4N.QN;0a7/.ny4AWtrApX@/%nvG.l8o/3RRKy*k@j?L)I9XhH.frOk*i-CuwVEaoKmff[j0a$vK)7cIC_fTB3NPBebZv6&%YC&)m]w7n15@]2TtnI:)k]t=$_c/6L!%I/J+It_=1mX%K)q(D_1RP#4F-iw;~xfrs_(1l7n#jPU5xI1jc!Hv+F+To,uTA1g-IIbogon+v#ty1L00j,9d4,m%SzyLUgi825;00aVD/?+@BCB*hay5,T!/t?mu1-wap%UU?FVpc9J8vX$6aVnpnAI65t6Y=.c+GQ$]w.;iCAkGRnql,r.k__A*YY[;Fnca*464S&.]T(K5G[pI~0JH#Jtb(JA0sHY4@;R~dNaR8,8j+.vdz!~^NcJA2t3MwJm@^1c5Fo,ZV]?e4)1xPxb6G#b05^BD=vs4Dx!l%I02-&q01:3AfB^r%kN@;a761jtQZ^smU-%p~C;MOUT16U:03D_@03#$GGD6w75qJP2051wdfCOR4EMQr*032ZhKtobN61Q@%YbXfVVX0E;r9I:^kN@=]asUy,o4?3L0dpk~KI2j#0]3%P0A756EQBvG53qoy.OCQ*1Z=IGzyg1$)bn*!MRMqN6QNn5fo,-mk:^DcVNJ:n=eY([@28(wB$OdrB-5;RucSul!zy#PnUw;K4UnwFZA%4%Kl;d.ZNi8WK*D7dXNvcL2;GH]X[9ak&@LmMR#idSC1~=^9o67L#LZDa8ahA(:PQ9_B18c_Ionu*xX5V~%/I/v0Yg8(5C$a)oPq=t)fT.FAB/w,sSFep8h*791y$NMwxD50p-%;GH_Ss]KtiPC).[(Fx-zmU2ktRN,DkjppYQFE+U/AIqX^Z)b~m7^o;a^!Tnzg)smTEp2_j=]HM:&qG8%lj@!VtN1OY*P31?4^6+EU2Zr:6.Oe^*;[qaKw^Nqm6=m45*q1W:Cy]/8jq=@^hm?(M81^(GN9)@VK6JpzOP@(VaCxojGwW0vlE=vHpBoz!Bc-wk_ML[rBA]!_#s4XTY3SRA5!O;R&76%wO*%FDRr-U%ij^Z]@@/w2H[x@Fn3.,yigSFg&pOScjL~;]T6Sl$E&b0if^Nps[2MryNrsTw(y=g?d:EDms!2la6,kQhMsyBON&E@-uV;31/[roUu6uIKe#hmpQuEc(#MJTtk7B(UuFeprF#(@l=Jz^It%=frfeA,Wi2uW9L=Y#Ebnof)0XwlxXUiD]v%X*B7VLDb~kzd,?ntBAI8,QTgn2]Rk$y4%0kQRxMN8+d%8Ta[9%0[6C5QwLX0su]gYePZ(U*POBbMUo6)eRge%/%hdR_c:&kUp6Q6cR#l*HLh!#JOh_9Od3VTBTv?gdKEJ-ZOhg9#/LL9xTPDKjuIunQV0@AWJ?GTOA$dlr:f&=nlkdI]O]=zOePskpY1bGi2i;*2(ts+xPPRA+_UiH&B4sm%sS1s2z@@coQ~n-At;PmZ?TyyJnj?wAN%hH~_cUA5&UvP#Q)SvB3;^tS*c4OiH^WrXr,nRsQ2c@g-g%nU_RyBCu3:.?z1SwN5@l1z4+OF*/4@vRVJ!d!&.fti]iP1OnoyOeF7yfCwSXhKNyHA=5WV1@H+/0Sgnjt.8:*?S0Jb==tFOnUHH90000[Ajt!OG]s&B=*NcA-x7Kk46#H-ENr1)22&SVlZ_kHE$TY3]#-A)Nqd?$Mf#SU5(e7l+)*8.5R::;eqq3A:)+XivPRA(&PsFco;7)B^9HeQ5b_a[rK?Fihd2Zv*7bpu8E!K=trR99rk]FJ;YU??%]S+uUv,W(/R7a+tUxV0RW&/&W:f$mzK[u5RmL3Zfn9,02MY?Ga#S%W%oY[gCI#Iu9Ut(]R+h-RhsLt;2w[Y#/%F^/w*b=B=X&?0Wdj,%Ct+4#elhw9W%3?&#Q+%a-5U/))/G13FavvT3M9zhC?pn!%W1aBBy7oyRvWV9q(E=7evQN;)=aLg8828~T)l6BwS5VU2fGDi1f+17KbQ~=,_wciEU%Gg-1LDzTG&aV0S5,4,f1bj92@BV3B@rsaBzvj4K8C)C/dd]EegmmBxs@A5TIysPGD,[M)1pYiGqL+IQX%Jl@t~PW:?XnlUIKt0K@jo$NUH?aLzWI:&d+%:yQw!3s/g^4Nl]36GH,kMXlBD=FNt*GN=x2;7~?Fkq=:Z0&?k#iz0l8#dLC,BjyvQ2v%SmMvMpNhs2F1nM,X0aIfAaORG$N04cb!L(XGbnov#rWeN!fEvjA36vzxF/O(QJXaHXN57!had(p_]j6!Mr#-zU=0pkD&e/)18tVy_7wDK@.wMgyqhETV)I7~yCCP^@%b6GvcawQx0MVO%~PRZQ(.z6EL(AD/#U]RkH2Eb9%T&KSsrz;~T[&uQV7*/g@%^vjGEGDfL9!*jHOc53a)0M[OZ&?/~BtTUv,tZa:F%y=q[b[jk4U@^QjwFHuzr^_?s9AiH#fwW*+Re+sZc5g*-E3D8Cy)1uL_:r3.[xv8rA.HgsC3GHv~aOxc]pRG4u=jIP;0i#h(rj1Z+_BjAxgqaCO+CyaIiC1T*w44S92p4bL/g0T/277f86^Nymn9+87;3SR)GSL6b1jD9i?jNhrq83),h8oM@K%yyCh?uuW!kD0Pbso5i9-?@zI/ia2ToYNdo:tTf#&K3JUoM8*RD.,94USED$*]@yZ_oNZ[e2s3,).Vp8[/qY/R3!?5)Z2zpinkM-PfB%p~yVzY^-SEwY&ytcIT-iv;BStO&eOa.n;R~Hc&7BuPeiDfFI@Of*7d+~tuP/F!wuFkCOkZv9%+L+4e-Sp6*gJ!kAaNOfXr:hcOFby~*Nh/%J+.s&(^DW9op9Y9D&sZOM!Tn_83Cp,0b!!yHNkVvHz25T.hx5DpR%ux+=90PzsH@,2LsYQ1*kkwF8&_EFDoj3ly*bCva]=9t5)%Lt&ChEm(U~6,MG69J.4I3%f]j:2R?-M,xtSZYj1N^I%m6Wu&E$YdAbn@gF*#1quESb5f1UGRF4*%k:_i1rH^xXz4~S@LypkC#xJY2+flm!^[ZQMnW08so,aUaAY00)y=mvA]*fD[DUDX5DP+k7CA8NGBJ5UXwqTVk75+C#NSaX8I!H]/gA4+XW+~^WmCPFldH(HanFdFBBa9hhCcB(r+NUhV)n[a,V.qH8tzwIc]8NTCE(GnhoA^1(Xy/7:-%3y8ZJ#9n;62VpMuug/dSon8K/&@*T$wUZn=:k%4+Kk$7y@s,Q6[~lgjXy:[d@]Tn(4oWq:lWyGN;M;X5dI0pc.lqQ(X.Ws0DRj-F!X95YCs]umzcsp/&L0Xt9jn4MeJ1^r_[_g[=w0OBeEa+9U!pO16c_IK[PUA-Ubg)np[8[pKL_OY=,:S1p(u@gq1hYe76DOx35u8i#=I8]Mz?6#MTPhL/z%dp1Lrikbn$@=Ka&S8,A,Q5lhYDb@Kg.!LJp@$s2E@*Lyz1z&M4-1jJ:MT?a~DXDD#l=3W.fR!?Z_Cjy)nFqm:dp_/1[ghR%:Vv)vBgO&bVAGX;+FdWvX.MKdSVOmF:CeDK@-@03dBo@qMHh;21G%T_g1;]/479^owxy3wx0Q53f=kHRpJb%aRgcSfyfAmLe2tmb87QFPUT@$zy(~Erm]7F~knkda[/%MV];$P-m4DrfmYya+$xK/eU(?pzFjSyHYQ&w4tQ?)*VdqNS!+tDHB%KbxU5UhxJ6!qWtyh$Y[9O?[nJkc6.)(kSm!X~yK+SZY);%x.w#JZ-LT%532lv-@aj85s~T!h#M)R;MDMhr(k*DzC8ga@8CAS-2di@,pB9suM+R//Bf[aX%VFIY~l&73EIA&$/EYj*JG,-Fxe5:@J[QC-n:qNIfvt/4o]c15E6M,z[$nlNbw2F)s%*gj.d(v_e=aMmQUkD1F?iwiJ~Npbr)LmSlx96^r(9e@8xu9,x*DYq6INGoNIxSH!/ySw/CfiO!+=c:w]7WA.?tm/N~x7=ZXK(2td]zLa5BTlXmoKzo71IrmBo@0PNsbwb7FJO(cNGv8xm4CPVOrZF@BFC7PX:j%Sd&x+!LHD?h[4UqN?wQ7w?3XJthu3*HqmG_3D$BntIuXJfCSy%[!kqP[o~jqH5u-mlNSqo46clO1$QK,/lO9tdKeB!1G=7;BQB*!?ev:=(?d?Kutf%-tuqu=^;F^S3czNVCJRqKLmOy1iTms0.s$YYQpIoLHhnME5zyL4=Bn)JcILhL4fB;).gfYQSAl+@LvEdj7TmS+B49W)wj(5[%XA$w8p%SwX,z3_S#-h,OKlSrs2xY(:5s:ojV@0%x,jzv#O^/#3vB)Oi6+j1,YVvHd9rCTn(#*hf:%&!yh$?Db9qSR3hyRA[I7JpmFXY4Xz%2#5gq#2Y;V&)Dx:TTIgwW$Y:QXOv*J_UQu^ktYco,4hQ^l:=4kkXlbEs%o.Q^uqY-*^pKs!JB1PG6dNk%rrSNBNK](-sWL6YLiIlvn,]~+NwHo1YE)o_Y%7?4oY(.6Y,L.iUp33:7I:*~$]0r9Y5b9s7:#mP^+5037URrj,yepJtDQ3]ktNY/3Vls*uqh358)zP;2u006;[j7H!!CkVZ^13UhPX!niW2MPvjLHe&%TkCq1dUVaxhNbShJZOll1:QR!QCxL~Q7o#4?#b;tL.bdjcGkYDH(qf(-?eObY2!s:BD8hx8GRIhuTr8P-;q2MFuy?Z5t_Q)]9lPz=W.8r/lTp8/-ZVkyr~%C.Z5UKfMeN3fcq6#9!FtI7e02?MYX-U#9Y#?sIiA^ho+M$)TmP*fH=v#vnGODS9,$siLlXiSYFm;DuP:uGTLpjhtGH8Z)9e/mf.mIQOB]s0#?MQ0Rbz1R$st?MMHe.4Fd/m5we4I1R!D+A4y*X1OjrMK+h_,F~F%Gc6:mcmGHDIwE6z3169%N2H0S*L/V-MCtMwQ8~DP-&7Tzy3Q[()C(H[~L;oE_aG9o6%G50W.MO6kQ%^.nAaJk&rpzGS&2m32C&qY.3x7ulLPwEsR$vmmcmN*~kv:2HGmcJ08[i41Z.InKk[/Rc,0xl?sz;Gc:GPI@0PHaeyN8O/=@+?8oaTHkN5eLNv-Y;zxSgYdfkmJt00qssWMR^gn%X%R6b=t1H52q/C-&zyo]%W7WJ@/fk[VyfCuC^xfL[uv[H;-N7fwb3U--RREwQD.!WaOKsfjRsBv?in0I~qqfJTsn:p%taJF8VM40_cZ01N4Sk2q2D.$xo~lXDkgzaWK=e-k[YpzRXNv=0muUj.*re97w3blF3)MSe0#&r~KOmcK,JtMd9pKC#Oj-.movpg7q&Dk8J60Or*19yLcQT0jrD;j%quW8eZrfQ^3R[Qm@rTYYek2(io?IX*k6xyv7WzzcAoxbNHH&]A?qgb9!Z::u3jTSZv*&L#p9&9e?+V_--05-OOKbj/e5nBVVZRXNfH@qf#Z08Dlcs9;!)n@GFy:Pr_)9$h:eK&Z)%n^a*XBkaDjQr-rtuYodWO$sfALwIe2,aZ[CDfM$Z9y(A9&XeX6k-J&:?=SI5cpZQz.*ur*)6,9f3A7By7K84,GN?[/DWBX:o@*:p9DnPNRvHij5xiXY=^jr^#pN_AJN/-_!wMV%rJ$X7GjmvWEV0ly#gabd16ED!4,(7-5T?AD&yJV&:RjOq$mj9I3:m~4jv7k]9.^X;X~9S.](^bbp&CSa[/h(1PC~!;bZP/HlkXiQQ~kyTU,xGJs0aC@^2F00pa]YLU/;sV&,1.!Wim,EnsR+uTSQbim/Tj*WHb*F[B]DkIRc_+XDXO*F#7wqTggbH?Vzf.ZC/^:yZG)RR7yY=mnW2JsocbwAlapOux%d$)Cgy7,GD)Q8.8]BEZ;v)q!]F[-3Eem(l3*4uhvn2S$vmSl/IN=0yxS:3-+NK-TpCCqo^yR0fLBo71yjqWLiWKuXk7OgA560rPKBp6DF=bQX#swL1wz?wBwOikpKU[jRh7MnjVC6MhYJ0.8n(4x#V.DuS?esust9Oe;.f!-2pWSp+!q#RLHtvDp)=-[U+vZ#4s$wd(uf2t4nHu8)5@4K]Fg#4t8WMq~R6Q:uk77=4$57ML.-1JA$KUTJu.0]Ob7$jv,m9DFPxKHWmp4/lOQ;^2~bM2LiJTu#h_Hijki1r-.n&kY#O(G&tNO4T*:8%j5bR8vzpqmALK)kn~=RZN^8,:YB&WkpKUqEf?r3(86)J&xX^ta!Wl6fgPHQF8UuBrueSsp?DMZ?#S:.fvqOmu4l67Kt.]eK/3#;BhLA$m*K&7?!OH:f&c&yCDn%vqx(o;E^U*yh[gii0@V8Ek?4tpzC_A3.P+J7FCH2,yYZ)*QtC2kSnrwDUd7IO-5,El((!^ak2FLsgd!ewqLz:Zauo.)@?E$rDYOgdQt^a!B#N#kLxa,-M*O~ZuF7)g]leE~uj,-pG?A$7r;03CRv5a8H^-5t17^s88WI2h[!d~l,,HtrI31t0?qI_!Stva/,,F(0@kv!,=++fEH%j%iW@Dc#DZP@msua6jWs-qVuBdfZ[chKRk:8aL@;mpPcwqqXr[L:qPQashRS0sZzJzCzBafEsW4O@XFwv)Uzt?VIC2%l-d+jiJIb/,cYL&Dyyi3KI/^e#pzyJ7+/)x)DZCXybR(_iEaK!XLqN;P4=#OUDqdVW6NIh5pt3XOQYm/6q5?^7jCU8^BTUS0Y8E-YMH3w0211?~ySD8w/m]/1D0HcoV+nid5%SJarfP%#R5]1b0F.Y@ZfNR;E(/p^TWYzE*m!yl8ZV]/Fdq5]W(V^r_76[1:L*97%1DWa^oGyDSLl,Ra3CF8Ps$B!4TPdX.RWn6l+#fG0eN!S&-#$YcJZ+W1F_h)s8v~5kyT#vh3p2nJ:@Ip)*YOty5uf,N4@;_[Mv/szOe^xTi~s-wbTNt+%8]=kr=W;FP^0y0(FD-mLYPwWe5JU?&jaVc1wX#E=Si9c]!QD)Ivjs1P=Me0yx6hRBb6Q4f7?_+vpd?iC!RE?A^;)&IZn51OUHO+SUejf[sC4*,;WosTAw]@7wh;Aw]hG^O,-ap?0q2UbN9(6fDwtNJ6;+:.kqa;:@@j$%l@l=!!mpv^Nmb&w9sN%%W#;Y4y0WCvW7@kXu0pWZ7R-nB~a#t)T0jMI]o-9c(Me[f#[LooH0Z-+S/n*bS2_fN%gR=gH[abKpd%p5:5MM5Dn7hhq.jD1Rw(V]a~SlfVy8hB.x?,3c%MJ0_d-2aLD]3kWpTP05CosQG!PR1WpR)]]b+solH(Gn90(j4KlaDZ~y/V4+I.;?GHSPXJsyPa4~j%Fu:Gb+Q1p8nd5^SA!h&*y9v::Qf/c/f_01n],^2T@SbGM[?SQ%X:kOyb5AnNN*G%_Pl(VTwMWigDC.F,W+Deqe2WOZv3DM73LVYr5?w+jwIef0TY.T2]=_ioP:?2V]=Exj6We6kdEgnAw/IU(2EqPj#iY,Z8=bTA].7ZUBf~9_pj,f+G-TpS;.m3Ay2+Z6][sI,-O794iFUv/AxcS1OnUK#I+-BMMP5W(ow;Quu6aA)/U,pbVu&J42an10L-Ck/Dz:w=vTCV13.+Dh4Wv&xN-uCbE631XeiW*3ro7MmQ=]v^:Co,#zCk-g*QIm]%[YNSo!6tz2uxA1W1q40j3UbhQ-!xtb.vMFSuBjjs;q9Ue%D&1AUYfo)24R[]?#kkwhZCqFQj5c5K?.VQWvd=,&VUT9*dBeAm&3X4V;xlt^-g:#O?^cmWKDg]dPI)GLAb?=U4?v2IYyQ0Hw5LQS95b0/kQ@B3%a-hAXoI+VFeiBIlq!8KUWlT7=NQBUS+HMSg-rSse!8bX#bs#E*doA~-J8a1&A:rMoPHecYd-&UN-MLfb3g=NQED0*[/D0HNg~D7Xb5=dpK%KFI@P5p?8^z7[fApFY%5Yr4G[-uKtf01ptICP0oD-1r#aA4vcMSu1C.mJ=MGAR[$[WPv:CQW2dSV]O^c-S3!!X:yr4fS70Ql_1sP,]X_;td&TY7vl%2QLAQ=&a=HRBb/jF6xw=BS?x]74G5%OYEUaD;rSIfnzMjj=*1ejA?/:Tk?m[;)9rZetWc4upa8qML-w,g07n]14nlQUHv9lDVFBDl3SWo~f4~KtOurFIy8u%P0cpr9TS$SfBOpL7JFkoY0cOzO6WF~YM1TZw#gG6,7(W0S$Y.Y:hu8z_bWV-TrW_wEQZkSL78l,QDmc[Q0PIVs0A+@D0ipS1y3Pi.:HrpjT9IdBy-f;V5RFl7l@,~9v=3+Q+=*r@[@Oh#g#ogoB$OdsSA,*dwt44mTN+IwQ3Pv3fwI07@Utea/E;^.slb8?0a7,xpG.%Ukm?p?5&-Gb*aC/,wLpQwW01&/LPArEMAH$#J~h(D$S[z(a^6cN349Ok!g-wvA~K&4v-T1!3n*j~MF_P#l3M3huUTmHbu%a/YvZzuP73Mp9g^VQy^mBK3CL?oZAd[]O*[C4loi/@-5E?s:ER&Axi1ty[+0_GPF-E8g;l2M1UL^aLz2/k3tsSHi3$r0o5RyuRTwV#4Tf:+6cW!6UF97WNoU$W/7:q35x_$3^NpPJ7Z))hgimOw$GCcogaI6kmC?/wvDNh3v^QbHiRiQafe2rtf[K1c&6zN%%gX#n&WTu4Hgv$nJcg[fgkr25ui^^@H9F@0Ez2c-)&CV2o;$Jrr_u0;bqL@:?EL]u,q4mX0T&Yw1&LIbA]Y7+eS%v3@cUQzsHy_3J0bt;mV5~sqIou7EwAAKYb.yz-L1-z7w6(VXs2;eP9_21ASpQ(JK9zz9wn$CamoF&]QU@[L@7-/;_,Fxc5@DP;yF:Ck8b]Hdv.CfKTCBZ$L#tM(guXnP/1eh2Hm9L*Eut:7jrXZxLzvGSApa0ghf1Q2?1tG-Z7&L!=UUw8I!j;l~ny*75g/IIvl?cDPqs:z-Y3VCj+%UVE3A1pf@ZsKQn=UF-JFBamG:PK~bGo^BCOZ*CGKpUPqGP-RKa,CiZ&Y?3$.4&p[X?&rCl;upeFvNC7RUF/N[9ocjo8lRGWF+;P5(17;;[5N.s-&[;.$$,CTyiit$;?$6LX?k+VyfHJo0ZrgLnadysZRnFXt@eyw8:/GY.F!mR7hp.H=BvZ&!uP)XJeKl&fn:?mMuO]OMosoddXHKbZq$y3dj%5mj&zEORSKF^psept40TMRxQComVQWM_]jYvcvleh,_)kc8^AG+G;m[B3eMFDA:07y@C!0UhjhjG9VBe~pu003X_0tixVFDBX?0VXIL42@JqHpVE.u7dg~5UD8HarY7wAn4b[V~ByX2z!8T*%9-Es:K1tK!enFnmbS^AC5VX*uN5gp^*d?[aI5qlm^Efrb?!iiFHQ4%zF:p[omWrlR;6*s5Q3y/fG%s6tTIE6Ot7F02DrS-9ek9JB%0b,f8n/aiLrBZvXv.*8Er]@zwu.QW%;P3K2c3+zOEfX]4x#i5=r?rcO;X(!uqLCek7jjx$z1Jg#(-@&9^t2rHS(2(v:E.P.!PfX7Pgh,xqcRz;N&K(~YLXDAHY-QN)dk%M6EkXztx*lGwrgQEl_af-wE+@,f5ZvfX~FI$8dE,(Omd&xS*gKAf%SY;wRDA2mH@y]ay]b#=*ccnwMVucy1)TB[C4e,5gWJ76y4~DyUSrg-]R@El@-13D:S^Jg5O@P+jF5)m7XfqTJOr^zCgj+d.]n%_wEdUhNkwMW5GbNd7+du;!??1&EWG2c5jB*-s#YX*_Mr]YD07g+v6m$n=(sDqxaDxOT)QJ;$QHK3?UO57Om.8~Fg2TU*hAR[47js!Waxp6YtiUgYfRN(:xvZWs48j7NnQ=/90:Dc-VLCu%]ecmW9x&X2D3H-gYbLtOY-^z7#[RHNNiaeg,j)DLmn,_50KmdTKWPNfk%Uj_Hc$[WOyX[1#bm[EL6]Igv6oF=3l=+C;J&.2oG_.wIq)N2V=uVWg/B%41_+6_e#~IbfBxw)*WNu(gL9Ay4^Yf2B4hx$P3oXQp%T@F0fdRbfWrnGAYp_Pn6Oykl=#Jok1._W-o)U5;bZ6JA/_/XGF(6jh3t[ZoxskHWgosg*mK&$CpGlz&fVgTAPCW0-/JXPpG~,kUn*vlQ*&ZWP.zg[1k@=+qlb//U;T#N&tv6SkS$^H1Rzl@b6a2,3]B9mTYVE=#DM)Ge;mc^?1emk?V1#!hM(@Zv=][.p;]i-4o1d!IO%zJ*vaRxc7cd+)Wc@9-lP&@lTdRC0v~~v5!fM-+QEaTGbNe2q3xa2g$o76.^5ii=KuRmYk6Yma8;G^$CMfxQ(VizMc~Wkkgxw6IG79*0huL6Mt6FuV67%wMHy;/!e+;2v=n0aaUF56ry.T;tBG_X#0.On-KSs(1:@W([ocuU?54*4lC[mZZ!SmZUP_f9;POr,!)L^oi[CE$GpNNZ1Ohv/-6aO%qscapzsh9U.&mmhlXvo57dCn,#_-c-CmQ_YQVIjy$x(g?2w([oY!hQvCjV+1]XBgJ0E-wn1#PDB0Yd,/?iU#$eTg5nI7#0djn!,J:?-LzS?QObnyDiKoi;:(O:QuMtLc-WFoOVK.o*~ai4gz)!(a(nJm^^l:Y/2~3&~)2[3M7-m7^7sSK;EOuv#v&vcI;.BN8FD=#%I)./_-8#(#NbW8sMrn0m]TeF#=+$EBkjyiNL3SuI[j$vH]K%=]aR35VM3z&3PNKA_&RRYoy+/GgG6U0,8eZQ]Z9O[_KH2-u%dG:T7vivN3Aqfst/Hi!kuXT*=RX!Cp[dDg,UtZ3Mnb42#odr#jcaU$x:nT;$1qGy1U]gx1V5!ny.9OzIANu@n@pOIe0uY]gAB+J3AH/VWm]ZAGw8AJBQB:NK2%Yh7q]XDrYRf8.Ry@gY^2W44WOB(Yy7EaAGXg~vnyRs*sVw:?EZ*Ep,4Y(Se,05Czmz#:)radhaH#EB7f%-h5w@3&apctpK%tO17&&Ox_]q&%$)?B$1m,Ur7LLu+YC)@^N:3j0O#fmjMw@R7NIHh:NS8QOpu_&I]!#Wr@k1&~K[#zU$%#LmD1Q+PeMHhgUdu#&TBF_m#Ouqoro.INcj]trq@V&,)LUfLRV8r5+G&^/-C.lYKa5PicFG5ief@:yO.v7Q[M#^O_Zc:HH6!#IuSE4#X(1Z&9]-Ce)-wj@)=6iYdjOEMS,e~/gtAAkvB/Ami[HRtL$&mX#.miPQ+y]oZuCo~Z@uIP;b3sU23,Ptl?Y5+^$3UqxmoLWpWDvr_nl#;OtUaqEU;4][wmKBEj]o4sw/l2dj%h3(K?$7Qj--5!3_F;2zb/ZG+57vjQ9LN9yQ/!7]:?0m[d%7iD!3#m;9DZ[@![9HgCmK=6l/A!iQZL-7d29G4^Xw+KQ[2DN/WT_4Xa.79er@n#BuUS5kO$./EP6n33uJFTOvl4UZBbE:96.#a+N;+VLaHF6pjF8-uzPSiWo7GaU&XCS98XH*N$7*;HYzPI+[I*%YMh!gbIeSeVJcZRMqYLypkwhbN?jb&2YYF(,l20n@3hc-&8U+C!c&xpo7kqaQ,twBGPkvH=7?LLPYGrF3DFX?YHzNz]55=WPlw7tiO$m.@t2tD/qJ%c5!Z:SIGjQEP7n[&9K.G5sjJ^LWW=8]~y.;Er1GP6m6Hc$aUvr![;xmP30nL3OI.WfUf0Om~^oaybc;0/a23hT-j_v:$ZqZpz]Q@d*+XJYzSeNg_O8OyZt)CaU=8I=L49HzatvfAPV3g@?4D2[Iy]VS&.Nd2~;JJ4J&X9#iECmNb@@y0OWv!A(9sW&Dei1061ZpikPb.1=e^gJU;eg000RE3LG79bxUxQu0lHZ;1e&W)(o1A%[t/9lRX(/mjHSj/&/+bWOw/)Y=b1AyPta~Mwc2!-4QOdJ$Xk.;U4g*@GkCm+45a:[e[9L:WCHXW6vP^q?~P=L.wjdf3bV%Z~y/W3Ia+Gk.]hM3**,Ho2/~w!)79^I!P,2(_Sk+xb2$u-sdg=Oz.OWA7R7^XVL4XS^(cX9HzLCX7DXjW%Nq6q~k!K-&cm&fSToPM_*+#ohP@3BVs#&V$q!0pkUk,K8wL5A7&BO)jZr5o139gy5mp54Bx!(i[3EADiUCUSa=^Bd~?lfAUcL;%lTlC7Hn8mG.$uO0s]wGD+81OmVw$~%NbXvn5y]RipR~(;V4gFH!v[CRVKI6O+j=1wy8Vm!Yk:cB#j;Sr_J~3*m/9Sr(;2/frrb9%dQ&xH7QqoD6IZbmI_W-15+cE8%Rg#:&L4.rhn:?jz(TE-,g2NL~2-5%Xdj@bTp/UseVnqd@dPBFQ*gU).ifx1[7E$S%,9Ry!XV6+^F/ne:2X)*]iSvfcx1a%voZA35Ecu*Fg&M4bJKyu)VC)7)NJv.ziwcly[VOMcfSA*m,.P90[Ul$U33Z0GK~zT(^@og0uyUC=qbc7=[q7?0XE![TVGtRnzRWP%c~n]*ik2lWa8@cm%r-BrCuGPmlm!pOevKCA+Z:+G1gV4NA1HFxt/)keF@WSA+mx[$Eb]S@Qd_eSCN1-DS&A&-cFe-.BG6u~vYS03$@5BBS$?mXs*lq7cH%(bboA;[-4Mmqw1JgNitHO3_t8#-F&l+g!yi&+.qFG(=2rB%g:z&M/8/7dx8CN;[~9+9FQ=^3X$vVhLDdMI!kO3!xg3Bm8Po01GB90)M)V5:kh1dqBC@2HmQ11zf?ojFh3dl2L6sDKEeN9u/VR.K;)b1&]2QfrAMUj/x9NY!JWbY=;YSw7:))cBr-Ikbr?c@K&ReEg%Deq&ONC;xGPp#7.P%nzgjpV8Tc11X#^;g+lq=LbH]%J9-XIcL~dSUawHz!bHddU7uKovz3&KzbFY44zu;V!hrb2.F+ud5D.-dBhIHIt.yryf4qe&IT&JLNMN]tG/-k9;:)K(MXbDnJi=7Dkv6uQgC-^Z)$=vhvxLCB@591^duDEbKuO?$2PU)B4iFtE?QfHk+Y&q,j@qa$Kw7[DImvQ@Pe0rfw?RB?L5A~7!2?ki91rNY-D#9e^K=N;:ktk.nM62&-uqtG:YaF1U;Jl2w-:15^8~7zS&^V24Sr(SL4-p%/Yy7Lr?U!vE[djY1#BPt0lGhw[M=4$y29^@K&)R8&hC/.ma3=!q!c*d9WATBbkR86]C[Y!7$+fLJc75f4A)I%qa?*vk%+*fPT2d)^Nk=lkeCEycX(Abylwfq%_L1X/?im;VZY2#j0;!07(GKtWlHwtq,Bb!j1pnxz8k2CZ~EA%UP);-muA3wV=Qz$CIBy0UK6;y91Ya!X8?~j!uU5(*_;x_mACXZBxp7:ITx#bK/;-[gOXx5g7ty]R#ui4ZZ+0EV].prp@GyL1P!8?1hd6(gpR&OdEzid+lqhWPREiaKqCwI^LJ0F3d~4.]K0l$x-O&%TBZeQLflFgV-,6mC4$K(CY:b77w_A,f+NF$vY5LrEFhlrWe0r$l$qie!xwX_I[Emle9s,z!4LbW/o;dT?&,&@o*M-RFP^b?rrVst;6I;/$lKj1wHkM(HMc9,5$-OO;y+tE^KptEK;e[_zR^[RFo0LrRL7vMBjS~5+[zj%,,E6.!?M?Z9:7Ng)v@a4P#3f:jP-jGT?Whvmq&S;*,%tO4#.E1auw##5c=o5%7K];fBWTD5G=1T/eNP+)0AO11@!je!4vm?e;guaAX/gZYUUpoP.XwXB(1ai$ME*V7A717y8%G_&%07=nrJto1K6DQ!-/?xhIwU?Kx9=;@HnS2B%rs_G4w&RJkEK++)S8&2?ymVf:ej0oO&doUn]#&4,N=84*=^D5e%#MKSyEVSOi5yv9R.-T!qF3Q_OL#w2A71QWwD@w$o%dT@hp!xp^zsQtR3sF!xgUJR~O#L*a?!=&6xdWfS2vf(mbKgQj2F=D3oq%-+Vosml1Ji44V70!u[az_i%RTklkF[ALUYpbnjgN[3j7C!3BHB[Y5Y[1)u-MG-RQ0p+kRk?S6Y%6d_Suj?EU$.cB]#ZPe#MtV_EbW)(.xL=9sq$i8CBSE5MW#;;$xmQv?lF6+Y:oJihYxp(cJ(tGv0R0p:v+o&5F2hC4:xDA[e7uiYyBY0^LNIVfw~1Fi71!eY0q!]b.x@x1D*d(nK,2Nj,!X?i?8Wbpv%;7flu4n2Kk8.0V3[z7q:,CFczA@R0cmt?))nrhOSx@bdk!BhB;3axf/Z?vcpZe[naTh:q1R@6OJ3C9J$RDSq[5dMW@i#g*Aw=/!~o!IG*U$KFv~l=Px&L~m_^pFV/R*Xk5AN-/tdIn--7RA?sIG1bLo[3WfBf~[FC(db0m*8UV-vsnNefOwrbAiv?zR]NdHj9KgGr)5]LmxF*k,mn;4@@7zS3^T3hB7NY!&u!X$%1j:%7[J*i;r*dqj0Ahnod?n;36H3?#T=wv)(?p[u[GHM]E4!,[+bTbW=WwLWTuj?zo7$EuqHRs^GfXFQ:K/%=m0gk^qI_R&wTL3dlU@sBL06-?3(UM010_pDT:3Tpv[k_7=Yx]j^,9tEG0000,A],rX$1-ya-Ay%fA~rd[sn5RZgjH!LuD%!GmjHT.YrwP,MOG%~bhN$=a^Ke_gzFk8MU;RG;w^SC#yqori2$(^V3M=6oXqA]X/U(]n~usk3_+$iyD-?J1cH385?w+y=&pV:9,$wJ,MLh~il9kQ=DQS&yl~tdgWbpU?EsKBI&DmB%RV.!=EbZ,!UffHDBg-jza)hfU9~AQ41;?$x/kxJV$l?z)WGKe.#ObvrEOadRshk=U3_?rIi?!_/0%+Gy5B7qs77O*AUE86:K6i$+nzu^E935Ye^sGF$xN31xXqDZ5QMym:HX.&Mg9XAfCcC./#4_ZyvS;2[J/XJHeRZ@+(8Jkxk[v2VfL?!JcwIpcmAHuLimhZbB%+2,Vl)LX=%+^HRqw=7zud+7g]vjC;,?1qL,[Ej4iLKQ9F?eY&SpzjY4Y*-rNjSd,=8Jk*.!GnuMNn(SG#)&Sb=fO1W7RpBVXmpWsLg-7gRd(Y7&DC7^FDdI(x0XxGgccq6[.(sUQ;$njxzRId;s/^vU*Us?Btzz([%g,i:+x+QdxJifpV/ovFarc2wc7-JDHWppm3AwkxS6_%mu=PMn_0:6b2g3J_%F2I[i3n~aq6OENk-1%2_01ptU2gMcGkOB;:-CmtTFGnqsX?QT@a_kG[dAmSY0(p*ngnt4[0K7RF?xQ?Jj!*#]0KG%qGGPKxmC]ur:Qy43)gyftV)[wb%9es41&.)G78DGO.p3bWsNz3*QzEsbQTS]A&-i(bA7&8=]Lse.Xxci^vQt]hDdDZTWQf#[H6qgB!hLtPVM#qmb]7-X3d2qK5m5hs8;XY)PL.:c0J*;ZKP[X6D[O@CAOMY^(f_Qml6W!hCNKb9NcT01N/dRwH~?0(A*jLv2/IYsJRoa;ro!L;QOJc~i,Y[vSU;L15RbwS3owMPsTQNexvYcXkBRC:x#4[2Su1,lP/L,AtAGUmWj(ePMPg2Y8S;1.mQssDc^x~iq1o/VUZHNpRFV_?%W+67m%0Lwcp~~lJ~!]s!HufGAUN3*pbKoXAqO#;rJ64QKnIJQ=DvOtd[?cII?y?+76zE~nH2-ML=6AY1[-gC@5$G/0gW%K0AZt~Q$[mG7dV3moW]dBalnHHPw(9j@KrgxQ87;yNKfK8i+q/qA!q(Q4;v*6v,4FJa74/Ktbn[_YIN(yL-eS]I%FtL2Rqxc*Wq=NBW]o!It(@-Fsc6k!(NIA2aDby7L1qk8FfF%w&mM[Ac[E5%oraHT$LVKBX;C@F(+0.Dga.N?WZ83O8kNliw*yk9~)6tJbj;nDkYz#/CgVPUlHL!1mQT72UQv+]*TE?n2=jkjSnh^aAG3W!SUgcuf&8S0:^O1Nd5Y)=QMO3j.f.(nDs$F!PpU@a_Vrf];%leqUS^$bMU9Yqk]k8[4W9]05d9wP+A(qi/W_-PAaPo@Q(~a7Exl9?j/#jRGvwVhleLr6ab5f#ZU10cr~@HO7^31;@whbzud@ljUABx16=q1ju~%JCOuJn:luAc0Lo)@!xP@-3?sqCYT7W401MJCr$Nv!:Vghy.X-TjIb^coA^L&Pyz[heY*LWzKr[&u3eJNr6hBdXRHRNm+26TjeUP]i4IPk.Qfls~t!R&od/[F),rWb,eOFrX&/A-~?dt.#U]eqThX2]_Ib~X^+Qd!QgQz8lDdNAnpnzmTu[uh;(.ok@,:+Lhla6FV*h(^g2YxkQA8T+z8,IVWrCR^JCHnz!fV)6]bGhp2m.MHf#bU%?YZVqM%JS%$$CVoCiGh&[5L&dYkjvYb8KU6VDoD*HvxIYNU.FRRS?~%LfFLM*u[r%?wZ(uF$mh[nVvdX1*5H9NOMxu^?G49(Xv3eAsyWbO^4:Lem&C]TfVbiQ+V]hAO0![j78o,^SN#qoL7d2*Y_t*$oLHI4z:Lhj;tr9oPJ9a[9)to%I-2D(K_!H=Ldx6&[ezmd1v~01g_;waRy7z=T~Xh50i9aUrh(Yu0Men;k#GP2E$19;)bk6Rwn)CfpM&Wk(_6._Mg?w$D?L%BEYCx)d_F[aRv),;M&acJz#T(_l[L#oUoXWcE*b]BC8-9QErf,mk:K_,!QB,h$i$og*9C+C(C36V?7t~/b.,zw#m;eatjP0G%qwic.r#fLIlwbG[izvM4?av=r7T0eYRKaujWUl_ya6B6,H%),,KodIl_%EHpsF/mGN1qfaY~IL*J)~/Tl,I@eA50I-wCVvQ:arE%_=m[8^pCB97n3&#HT-BfeS:V+WsUel)?uET&rQgX6C,)!Wh24I5aaqfhd1EiZ?HqJ0B5dLc9eJpdmaoQzk:tQ^s5E4q9b^ioNh~@YtV!@C1Up(uZWs#..2Kn/6fI0=K3]!svU_yZu(4zosSJ$9:l~FLh)T!pDleWy(juvsK;r1)GKeS:M@z-R2lCqOTFBK12aHj!&hL?RDXmgd#L2ZIS]9^9%]cg25t0Zu:1HC.w,5CjEoEt(RyCKml:oYjMfD8PwXOT2&)ulJ6a?3aG53kfjiZ.x)Mqdg)7)V-i08EgQtbk:tbmxFeYwzmlX(5pM~Z0?DV_0J,8o(gRV%6kr4y;(S.QhJf$=0;i9~J,eVTg/FT&Dz:Q:JF?h~KXzeAu7A6y0Nm5$1N=W/0NNG3L_KjMS0H+Nhk;VC(n(rPwy18EuK!4wFg#$Pi62S:fOoZjM?9f!2kn;HmQ0&0+6Nmi/K=UY3;NRJswHyVNCGp$M;r-)!8a+muqg$iq@B(fW7@vZJ,vyTvfF@c128P%2wWOtq#=*lNhI)xG61v#ig3V=LtSj!0!HEGB8T)tGyWrn1Tb*8)qTpifRsUfv1yl57gujUXPBafAPQz,d*m4^6qfpw-=@u(bVdyO&n_8e5cmKvXyMd/f%N1E.QN9]ZOQPfZ7cq,7(^2_.5ga$2S=]%=25aSj!h6k&kt%umGlr!WfTw_!OFCbg;mC#1tW(j-$mQ?9L,P/,Vwjs*zn;dLyz(CGIJIIqe5wSXEFslc)Yc]9Wa(m=I?&PrzRDk+f_XZN?&!^!La4ip%B8:(cs(ONjGUeV.%5nOI9!TokOq#6A;n~14MIX,Kzf-4md6Yh0N~(W(!q:SCgc$$XEaA-TJ]8LC?!wSF7Ppbt+@&Cm09u^L@hjV*waH+cC3Ell=n#ejvqyF^:MfQ%m$.V*+9#u~+aS+Z(T!Rl3!#hs@T$sSOH;Cy0%?mkF@/,C*aYk=8O@$%l,NZ:)~MlIS4qm~)H8vJscv/bueHjI=d1G5n8pC1iGo,^]ytT-zzj6IO&sgW_$pK)vV5Py&KPkkWFHTmm4t5rHi6jjoa~yk[B^z%J:]uk-?j)IPf/AOHAwcp];[usU=TD7?%kfxZ~9^MW~tsj@)^!rF_1VIg!*zA#ynhmYQS=8ZHt1%S%S+bscKCC@-e#-fmU*pU(AZJJgkEi0cxVZwSvbRI/IAJ%;@t=dD%-ArTOnaRG[&:XI_,ELFiNx_6O-eq47UdQ;uz!9@mRJAH$kb5jWw!5D8aA([)ak:z$5J.S_p)mZf+!wQv*E7zvG7x1N&h%OSVvEI^clPjHvLFBZSx?)cD%3g1gr44lXH?bEHRUo?)Y#f!9V%m$w:H.[w;D-m-:x]JQ6HrUMqP,*n6xXir;G$jjPVwEh:UwR5I@OIQ+aHG.@aLs0?qwuh~?uJVsWo*xXV#+sLJNW1%m_MO6ja#cNiHwLJz#3GJe$_-]!IELc+$;U2V*PkN.6akVHf8L8o/V4Ko1I7+P9816ho^d3U3(W?y6nEVS.~q4;IXGp%U16^Vb)MY7NS,u%;:d:_F4W8L9[mHKKC=8[@e@)R:2N3gS[^G+JI1x+-;rRQ^-T7_PH#?&UuSaIu7Z$8yMtPfYQ]G#u!j._GG3nGFq.uDVR:HLpSeW~1XQ?),NluOY:&Ut$U7?GoLW^,/;)l:==IqCeHRJa9s9;c/22R3KM*aNuZ1gAre21v9%vVyAzZk-#5$=5?Y%D?D70D?QkMLfdiI^FAw/X(?z=&U?aYJfvzN[H@?)*^f]xoNW5)eO;vrk;mu:!:_*r,=s6n2&XQxHpH(dL:izb)25f%~0#G?o-$YMH7!ET4]$TO0Bw@kJL7lFQTgMIooOPOu6dzS,dXkl*rgv16kE5,arH-&0q5&UbxK6L!Z-I2gI7AUOoqyo/zs^@@!M[p*,-bcX,eg[UgQ1]a%R:wiY!9N*kbcg^axsiW/WLzX^%A7+6Cbl;K5=/aFNBfrOQTR;j%_/oL7)A+yE*5R,@i3Mr%tZ%l,@(vSFY[J@Mq4Gl%K3Yd*CT?]oE@MB$qdN+4dmQT-zflO;GWMENFmD[Hc+y7L3pEb0XS_IoVi]%@HPARP8kc:)/Hc@Ld@Wmcw=h8WdunzXG11SgqmQEm-cpzp?K=!8~+yg-;6a~YI0quiTIgczczyL1.I4oe1u8O8[[nVozn$y]C!~wQf1K#cz$6Npa=sUCX8DKDora5qNb##ttVNjfd+uI)fzzBf2$bAH5]0vZl02Y~**^_0%bzP)@3fYvYUWk4w-oaN1.3ltR,Az20mfd,-?weuRX8Q-=ysXL);,6Z7cz,_zoB#p:cY/_x%39TsQ_ModoM~A)57%$eV;LNPf)A2J%yH%w4V1z,yjC$ooR~Z9i8G~I6jxRP-(KB%)5n#F^5Pz;:;m7U6RL/jFgd@3UXSB#!G7fkx6hoH*~tNQ#bLXCwB$7#Xyvt^V+u]=p+x$zC?ulVP%*oPejBqq:oU!?2)l./SMJm%ax=0t=,4A.VLp1B020![:5g:J=7L;gY/W?ykXm+o9.RaD$UY@ESc^t@Gq)[fsDt0V5o,;JO,(_AfUr)?va^Eqpis#&wS_t;TM/@jx-DYJc^;Hj]$:nc6bK[sTKYVXPEo.:-[9VLy(iga-VD@O9aK-!#S(zPxSu7-0(Kfn,^YwDk6F4wVWzjeIROIo5T!(ZAEU+.JVqdW+3Z(SEJPh5]f_@jfFcvl9-SlLL$YRjmUdr9*;a&8ag/gn,3@Wdmw(pMLd_A/qdk^x[n7^v$ovJ7$9e1mLy=.Fp?hRNjG-40y*;(jfM1KfA._;.1Li~f$N(.=$/I;dt#?aZp(o%Ga)7g8a%WviV82#[*h2d[69lF#pe%Vs+A1q-45a[R0*KC1#GK1zhHVT607iErFQ;Ba?3lkP?y]bhV[p_Pi~u@##7prR2/;8Vh]h,IBJOJ?k-wFwbj1Q&B7cYhb_$!QQ)TS_5,GF*zyTU5NG/y3S&#s:VJgf;o8gIHFUPs8qu/B!!dzGsF]ARnq1q2dZSu.u4w@ETV%WoWXcj[)ipgZ.e[ecq0+/O7hM.G?mgJKKR1E,u)TQ)@esNf1L/Y$dU~#g#A+]0-f(WeBP~$OxfFLEfu*@Jrpr)r:0ad4OA(2^u+H:!GNUc,4vVbvj25~iWmD98_DCjguys:6o2m,)K0^?r#UayZ]W]H:@!88mc*z/l1#^Q%d1VYsU!Quq(Ad9=bw)j2?t3l8805Itewo!uOi[Wbe:CD%[lX!*b/Yn1sz(bMzMhjMk+qHQ.Xl)QT@[B*(c,2~i0[A6ffE)uURv0]V%h3e=$]:a#23#Pp5U~SEMN%hH2zk2=eKwp?CME*Gq;rT@9=ww2Z7Om9bTt2eX,m@95C#P;8h:)+jmL_14k?1;&=exOOZaSQ:dl[$cVqzMmkI?uf?x4lrGXweILuhip/Kq)&z..HR0;9U1D.xUwp;b6-87uLz=XED:JUU+Q38yWfA]+!P+XjaBf~o)s~/JXV&jk)SzavwJwF^~5rh5yvreTj1Bg(g*6dN,-A&3QbXNoeE+hbsFqS1Sx[_%5E6uL+/n2iY*;CabJ0F0[tK:$Jrh#mY[jmuJl%V,Y(3Fy_+O:qIvUkOi-CyFTrpQl-](5]k3=q5,RSW8tq!]ZMMb1f=DJNlu[KPBA(VyI0XU=TN$GCR=6~G[D0T:d[@)7IS:ig6z)VN9(jl(qqvT0&%A?,nhyap?W4bl(:7_MC&YK58[gxg0+!=SDv+1+J]$9Wbhrq1l$Rm$#3,yNd4bg/GYg4.mzmGAHjG,zw,,$jgF:OUVRr-Ef?@t&ilUbP62uR[@9(+7YyiU3rUtwsipn7_2x%?Mw/0@qyHe-t-UGo3Z-KjmzB[UsF37zu_,8Pn-?Uv,I+-dms]&,d:356aDhm/78g0JKTC6mb=&RHVfDvy[_$Hl_jy^9?#!@z1vg%C_t8&Tr$o)$;G&ETAzNzMVZu%erS.YK2fv++)f75fk:9w.]aHuXJjVL.~YEJBcaJdhtA2KB+VNHhU).A1biLiTW%(3Iz)kF-aCZONLa$y!zAqK:!9l[2N&4H;GeGIlq&2zGA~GB&yp14E?wj@XLR]52jr+lCuf,N?V-iYT-[%x!Q=ox%/NJ3;BljF=9j=kK4ixK=ksLqHd)mjwE6IeM0srIiID[RXRNd3WR-khFGILyfe_me:hXTtRSzx-6!uI9Nc?,]F@X_EXFof08_N=^IhkX=ig)O6:IRrL!1(m0^yUe%3gQ^Ue^e5%7q@yQ!%MG6uSx2[/UCqjla5a-c?#2k;kxx]y)P5CP:p6vI!AxANTg.L[4x#A2eW~0)X4g%EyVe2Vvwto.:VtuI(&h;J.yut5[NX9gAtUCzlQ.rQ-9vH/rG8#RyEHUAqhoVxosyL%k^*O/2nv7WHuyu91/_,MbLekUIR:+kwW6WE]*JUZU+/$$[oE*Hz~r)iIIDr54p73~2rNLRKPfv_[hhXNJ*-tVR!wE+i?ZPCQ~5v!D;aXm3p_e^sjvm[@8NPQ*727-ELqV7lqF6Ht8b%ki+mB?fUzLmH2XBe&L][r2F[lEl-=Bm9dXBq0C],O0y/bW#C~(g(Ys4)%+US(ruPn_XCHomQ9BtbfT_Pf!%&u4:~W(c$uNmjFv0T&#:+x+7F5VBE$O=!6Gi2i$Qex)(GWDh9Z?gpoY:-9Pd[:9:&Nk90zDY)ZNE1J98I!$L#zW3RX(ZIUN%rB!-C5=az;osSn3?^4aZpw:D+4r*P_gwfU4+-MPP%IU-K=FGx(M9b1oR(ql%/~@iAz=:@_(O!YPLmco0A.V.-2rt^XcOx[l=b.Jso?7mbNp,&pAC6=NrHj!Vi93-!x1$[OB*AOp;S0eJ3u(IX7Ue+DO,KYFRW3cWz.[6AVg*NPD]uu5on&GSo7NNH09#B)f/2)Vpj7cOdK=~HNROJl+_n#].TbgQ000XQtN/#9.#zkVZ&]LtCoR(+n@Y+4?EoM6nqu3z$rBqF3H3,IO/6+v)?sd=&f(^x!nmJsl_YH06d])Y#d!UYrl~Uf0IJMt1mToHsR?E(6m84]*ipG87ZjlcM2.HMVyOyZ^9St5+(rnCTyPHn-y,pAX#%fI00_v2#nC@jW:_m]%yUkP:+=qqHwq$fV.1mntCfAQCpW/*N34S-/2sV8OH@kIqu17yc)6%CfXW#OD?=bWI35*@fVoz&A,GVe83@bPBeHgld:!Y]M~Z/($jI1zonTy;%#:*4BgDd+CJ0w6l@+jkD1Rm237?&;bW.?p=5q85QVkrr:*ux9dq0ls3Gf7()WGM!kiq7F,ubD)V)*JY9ohg69Ov4JPKW~U51q!!A@=&8m^;HbndA:TVCe0$!L[qkk3jfV9V#z1FoiVoFLz_z]#@rOe=.5OfD3BB-]E]:hCZ,.sjFC,C+9z9RCHCuJK_^/OeOv.dpMnqHlC,niOv[G]~@*l+Jxi7kI^13xbNy$JBF5/bLNRmf/M/Z^IKe@HqpG#Q6h#yR-We+0q!7,2,[d8enjXqEd4EtmFF6ynF4$NJ.0&NS%&1krkBF:N[[O&GEmHL:Cdo0z!2/QvjT$utdJaTTXeq(-U1zhMshmOhPZ[oF,L]~OGL:lO3aS!vl3ikBMg+1hgvm@=osh;f_?8WtLNZZXVve_kz8.)kBn4tPyif4YybpygnVI25C9aiZ6,*v;R%uMWT)Lbt9#kKU3E2~B:@C&tkV8IKlLRvX-hJ6]cx:~NF/#H2^xp~RFB/@Qw5ky!pO:[aRZ-gr5e)8fCcaO^GhTW@]Nq.ggW2L=_&Z!LHmV)s4!qmBV5V0@ezWaKFlVXIWUG^2V@8f2t.bnodKy8TZg%.WIp?t%%K.%hy~%2J:)eJ4#6O~X=HIyUpp)ZaBOp+DS0YB-4Kp7lviMvJ(7QR[RMCPG!^72B%uc65cT_2O=/q6fwV8A1L5IfzAtV%fP=W=8cM)b5G6)*uvKyh0Kjd!VI2BoJ[A/OjRfala5&*1Br)u0-O8l%0U)10IzS1SdwK:MAnV@3*wDWhC_;ExqRc25C.q.T0ipyG)dZ6elYuZgf87wgvNQw~zBTFs1%-U-,Lv5*]cC.$.UjuKXka3wZ^$pq2%g.hxoXC/UU4~VihuwOb6S9*,sKx[.Hf)ee,OKUB?qZ5IH_25d0mqLge&0e6&z,2]RA*W004$s3W-ZkkwkY5-4%%3o_l)26LBW^^No[)3:c9AR!1wEH@2w,TVii6vxKn2gc#FD6Q=#VLEB@76,p2R[Z^njO@0;eMjr44zAK_D!v]sZbH8CjY[Yx.H]Rcb(?-oOZUEP3Kj,Uz2rwodK7@GQ(2^~2V+i:r;LjZ:liOYJLI43cSOPY7$j:~+yP^(%Lh8]4CKT&pL$%$,fBGg=7[WN~2$)bxnMYmgh;:e1z)q6vD&!0QOhd)1*ob*^e1DaAEl~#cduO&1/#w*pDG6~pEt85^g6]nFhngTG)KGagz$GjCi*Wv:%]c7_zDDDI2KG%wLt.(3RC5=Yed&^?ar9(6ad%]ZR=eMKOjI%Mo,ruW.~%^oQeVtFeD7KaKq9?J^47kAW^9Kc4#XmyZh1%62$I)Vh%GqbE^9-URUhk?;CK5GCSFT(V1U!Xa(Xo[*$Xi_2%LKreMUJ6mTVrbzXXHJB)w)M$pfP^W[992ec_hr2VV4m3Fn9cW=50DzU?)gSftTzd&fGFS.X@hbh@&#JYs;[4?+~4n3lm&Oa_cX.r_9c2TFJ39#tlbRe/Q9#kvAMsJts(%Y6C6x(lYwL]:Ar:02$v7.Th,3cP%CaF[4S0Fn6YVX&gNB7(:V00w/10Tw54GqK-Y^45vLfW-S^!GXb_0002/=sbAs%[S.MnX2J[yJ_6[briVS9[z6N2S7uH0vs7^d_cot/G;?T:7&8vE0PnL8d$InX9*8Vga8kmR7cfRLD;T;1Fzw1.6]uGwS]#tl*u[vE5A#.$&^@11OgzK.KXzYXW#J7LQ%&2!wh0pC&E3;#hJgY2[X[-3r?mjA1MxSH^eDia$b;IV!E4/$%eoE97yi@xfn/xKiS?McD;b=%g*g908j[8B)_Z31SN^#BNv&4WNOPg;xA:8U-1;drALx+j*5c7sdsC##wFa+d+$y6InWZ_V;-Ospi;-ZStJdm+%Cf3h0iBG:zwhW/Sha!#=.DJR(OFY!JdiHU.F9%U8#]c&=SD,zo^Onn_4f800#VTS..!~#k75K([_Lnm@2Cj]BpjV4k?R~[I#u&Kns5a#SW*,C]WHGF#)Uj!sV4@X@z]DJecoz4e9$zSQuCsU@~mx0GQK^NAV!Cayl:)pdg=jAmQ^.:[nA().D9CP-!,^00Vh3,fjm9)V3:KD0)qw$AbJo(]&=xpr8Q,y7uT[m1R6R!Gefv.ts@72C?dHK:[W=8xgrEBE4SkwXS;-P5]t;0ZS,:5S3v70&?sBnGfuU4?PRkz#Mm0c+xU@NyVUiAv4&c]b:]C]c-[&Ybkj?J3vcuFN,@6ma.9!S?x[/JY(:+4bspj9Ef~/r]OMbUdu!w04b;^grh[Sm0,3?Bdjq.(TI=bMK+Wb#v%_EXog]+8~p$aBN+-dHItY%s8aCv9E2bRi+^[9bH)W1Tlprw)8e[m1*cSkmkXfS)[w&r8_8Lh,I6F-]?/c_!E%b[q_3i!!3ku~96xC!cmx@x7)Zav73~xVFkrXHCBU)J2pb:+o6k/HQnupgHLx5YQZ_@6MGHs*910#l?z4i:gHBSzh_NlM3$Xm(6[N5M/_&d;?IcBffh1y-kS?VTpph~FKQ+iPWmm%Hs)T_1ELjr&aG*CER6XD.OudH4JC*O[C;deHw*bJ.2wLn;[WG%B%FD:,V*4YmJwHt0U:Ir==Mz;@1Yq?#g6T7)[P;L4twkxgto+[Tu3u:/NC1!ufy/^kDMxsn,D4Y#4$Z%sBmoc!$5DzHnZA6M^A_(Y-$k^*lal~2LCb!.x1MjT1CRIpVu.oVXc$4V/xR/KaJ-&:0^g04k?Y0Tr^i^r?i?f%dcjx)whuW:TA9)&*7woElvhw^nZ^O=s)LeaifO[$RH9zOgp(f,4mc$Te94?wihHHE%;xD5$XEY/3xb9TZ+,NLK8tYk1sCFXQs/DX).M)VD-PijbwP+qy:MkEqAR?Uw5iDx!O]&,0#*(TKmhVX/1W+0[u2Zh#~[=,V5Oz09.Akuc4,+L$i6^x7?dcI#mNQ&-!U*j;g*UUX0U[roHx%yjUxO/2E9.2@=I#vQ$9(7.h[Ur8F&a@.U4u8eN3Sako=hY^FHrF12ClOEb&^b9.kwp;]CdnngSGLQ7go/wgA].[fuBJqY=wYyWyZBYTwgNVuAzcs(~QSKOGR[&ymmoLHKKqT9Py0yZ&FkHwB28ih_Md2vBCiCH-0lLZ_Zk0v_5^CJ,#exraf3@8RE.p1tFY(S-~evHW;WZ0M2@R^/FQkHiZ4iouprnl5CLOQ~x%wniI*v-X_$PiFFw9$Y1+lh=I8$e+Hg1QwWz)v/lm]Hs?:P-s#?2)E;Pk59UU?p/Y:EzF#:jb7Y*[i^,c)3P7[WI^!1tI^H!=-zzT!84YpmZo+(RHtaG/LsEAy[b^^/&s@60:uQUQG!c.x)]oaf30*ck0$+R2E:sz7LPy#f5h-vFnY$az_MI/O=tZc[Po^,Ybk^u#igdfueGKxwjl?Q32z455fWz5zdW&#M49E$;xNk0!/K/*jSoaawjy!)[n3.jU)POJ-:~T1SMmP(VjiDG(v(E#Oa@2%/(s+Z/Ur*s$3%z~R%.yO=jXtE]RBjkfB)QIc.fC)/-?DJo7vYg6V]hRr0_laDQ-k^MocfE;XuMH*cf$)8UeB/9XM]h&F.d+Yco-~x=E=Iw$.:aQ?)[PiwF:e0nY9B)an4N./C5MQVw$16xHQEH^%ApzTMOW9$w0kK=6T&Gb+X25H~U%tBV:r!)45_Ka@@(.^Y7M7DeDqOTs2X2Z6oscya&&F82&5fO6cjsyrd=2S,:8%j)zDjaPQnhy48bdul1:*5Z/:,K(-zh.KL0(N-F2gwcKGkFZ[Ikh;(:?_Z@&+*#6TrTJ;d0K@bjDRf:(yWY2vc0u9TBeA^pCyLHcVxpCQlOfKmHT(bdl8&3*lzr_[N$6k-1OVV_F33CK&lu#7H#9ui7DpU?A4@rxqhxgNe6=maTa,rRPX1V,pEIO;4Kdlg#HdQME5$7mhe4#KaQ@u/3IkgC98W!aTXIYhbS46y)be.WE-I(mOvoW^^Mo1(nLO_YU?9Y5HmukCjcndC8d.PQ$%vsn#n@SO2kpONl!4tl,0f9RJy_p,bN~N2%B_EpEX%kFOJ%R~=97gb(W0k+r#fq@[b0#rx!Up.6ta#L+Xp/[6NRtEH,4]Vv-Do#ccR7i5.YsL%VY3:Hko%1H!F3_,/#DL-1EC?p:&NOp#l_I!?XBF-0gxTR5lz^uI+%bh^g~A004noUgHFgR@~=QWL&b^itr(TfcIS&2qMB$I?X~R5(EM[zhGVz&wfpIvR+U&kXvY]aXo0bEzkV-N5d[w=o3QCUQ[:1Fm3l+mkha9Y3@z.#PcOP@rV?X)S-:HAlCP:%A](BO~zxSyw~g1%?tA+[Rvii017+(h#ueo$7u3C-vnz4@m*pdJqSm&I~u4[aPI6Im0h.OFLwc^K_l:qa@ET-#p,plqeXU=[+.=t.*G=%r9xXXmd8U101K?gAW1:bTM*o1[6Q&!PBkDo35Zd5Yj0NtB3M?4P&s1$m[QO!FK**$i3*JTL~=CAh0A4O5gVaN]%N@*Wo,x_@o0~dYiS]33;FLMO2;&u71G*RLBZerLZ*q$/D9TE&hJ?qbt1735xW91i-?Y3$X1,P[TnZss[rj9.3Q*%c]7:i9RC5YZ2#.[gFiTGdw$kkQ&TWF*hrj9r%=/VS)POa1nHKeUTtCAw]6@FW/]p-4~jp==TG,)@S$2~:qn2x4^]fqu@,D;Ev;IqC_^BeBzxa6U]Aub6ju0TDK~uc03gxPfix35Xtdj8+TFG.+hl=Z:WQ8,zto*=A$GN,Yf*[6-M_FeC2)^L#sX)D.Y(XTh._)w%z_ZGl%VnZpCzd(Ff0l*C$gI80J@^y-3*LQz&vl03]3C?"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0124Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0124Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0124Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0124 : Input :=
  mkInput 41 1 .bound
    (3094227465050434730436086271665170179954052252298735106271416385566098117 / 21774992093055934878524429756559753147816266198500000000000000000000000000)
    half0124Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0125Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0125Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0125Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0125 : Input :=
  mkInput 41 2 .bound
    (102622297554028824909943253328536347265374137021481964954784801 / 680468502227529462726358967166133318703125000000000000000000000)
    half0125Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0126Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0126Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0126Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0126 : Input :=
  mkInput 42 0 .bound
    (2313766622363073345968000158578346486907703 / 10204081581632653000000000000000000000000000)
    half0126Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0127Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0127Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0127Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0127 : Input :=
  mkInput 42 1 .bound
    (292576768305839080329626722094672377653733090599000784457248291639025318096657 /
      2270925025878495096969433649454457169396236524778005000000000000000000000000000)
    half0127Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0128Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0128Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0128Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0128 : Input :=
  mkInput 42 2 .bound
    (157996100485316167284036407815484433146032068212728408626919020617814063121868765610841 /
      1135462509532860009666974179273078110516432508294647712832992500000000000000000000000000)
    half0128Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0129Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0129Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0129Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0129 : Input :=
  mkInput 43 0 .bound
    (70517625853003635157845935636571978747362337905683 / 290697673546511626744186050000000000000000000000000)
    half0129Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0130Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0130Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0130Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0130 : Input :=
  mkInput 43 1 .bound
    (33912475063184498557849110289730107669799880981496609432479975153459735907901 /
      377991514097926380090608391819300823054170960493100625000000000000000000000000)
    half0130Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0131Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0131Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0131Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0131 : Input :=
  mkInput 43 2 .bound
    (94376398523308855241676759740897694511464212543684332770100144619941 / 755983031975767920060056383938883565802759750000000000000000000000000)
    half0131Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0132Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0132Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0132Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0132 : Input :=
  mkInput 44 0 .bound
    (20123901033076329981433620726189744037731647 / 83333332916666667000000000000000000000000000)
    half0132Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0133Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0133Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0133Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0133 : Input :=
  mkInput 44 1 .bound
    (27278356257602056300445515295778754685278237586323665028100709556105963330106731064327 /
      251994342227962234596503754425389359610379542923172469342532500000000000000000000000000)
    half0133Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0134Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0134Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0134Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0134 : Input :=
  mkInput 44 2 .bound
    (179288525906604212294224026864381578687452460777780463592011805788649300178198589325039 /
      1511966051855807351187317006189902590385073965322350974082792500000000000000000000000000)
    half0134Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0135Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0135Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0135Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0135 : Input :=
  mkInput 45 0 .bound
    (4561125101201024943204269361476399318339893 / 19230769192307692250000000000000000000000000)
    half0135Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0136Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0136Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0136Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0136 : Input :=
  mkInput 45 1 .bound
    (6280258812868310958975972661854485161300849557660353328051443260860741718709 /
      53998787674276409157532061684181804440675596798817250000000000000000000000000)
    half0136Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0137Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0137Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0137Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0137 : Input :=
  mkInput 45 2 .bound
    (651621825971640608172213607520101561101945708231051226431205073451417843976163 /
      5039886864718792160885017491724762759907393683944805000000000000000000000000000)
    half0137Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0138Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0138Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0138Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0138 : Input :=
  mkInput 46 0 .bound
    (7330987458182045976149423061504310872123573246466097 / 33333333033333334099999999500000000000000000000000000)
    half0138Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0139Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0139Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0139Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0139 : Input :=
  mkInput 46 1 .bound
    (17621216041482422074535055119935123470613460864628569850939926743471871 / 141764270730344886211716899220978635424706609414062500000000000000000000)
    half0139Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0124, half0124Geometry⟩,
  ⟨half0125, half0125Geometry⟩,
  ⟨half0126, half0126Geometry⟩,
  ⟨half0127, half0127Geometry⟩,
  ⟨half0128, half0128Geometry⟩,
  ⟨half0129, half0129Geometry⟩,
  ⟨half0130, half0130Geometry⟩,
  ⟨half0131, half0131Geometry⟩,
  ⟨half0132, half0132Geometry⟩,
  ⟨half0133, half0133Geometry⟩,
  ⟨half0134, half0134Geometry⟩,
  ⟨half0135, half0135Geometry⟩,
  ⟨half0136, half0136Geometry⟩,
  ⟨half0137, half0137Geometry⟩,
  ⟨half0138, half0138Geometry⟩,
  ⟨half0139, half0139Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0124_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0124, half0124Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0124_check : half0124.check = true := half0124_accepted.1
theorem half0124_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0124Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0124Rows = true := half0124_accepted.2.1
theorem half0124_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0124Geometry half0124 = true := half0124_accepted.2.2.1
theorem half0124_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0124Geometry = true := half0124_accepted.2.2.2.1
theorem half0124_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0124 = true := half0124_accepted.2.2.2.2
theorem half0124_source_rows : half0124Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0124Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0124_source_check

private theorem half0125_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0125, half0125Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0125_check : half0125.check = true := half0125_accepted.1
theorem half0125_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0125Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0125Rows = true := half0125_accepted.2.1
theorem half0125_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0125Geometry half0125 = true := half0125_accepted.2.2.1
theorem half0125_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0125Geometry = true := half0125_accepted.2.2.2.1
theorem half0125_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0125 = true := half0125_accepted.2.2.2.2
theorem half0125_source_rows : half0125Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0125Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0125_source_check

private theorem half0126_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0126, half0126Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0126_check : half0126.check = true := half0126_accepted.1
theorem half0126_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0126Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0126Rows = true := half0126_accepted.2.1
theorem half0126_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0126Geometry half0126 = true := half0126_accepted.2.2.1
theorem half0126_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0126Geometry = true := half0126_accepted.2.2.2.1
theorem half0126_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0126 = true := half0126_accepted.2.2.2.2
theorem half0126_source_rows : half0126Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0126Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0126_source_check

private theorem half0127_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0127, half0127Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0127_check : half0127.check = true := half0127_accepted.1
theorem half0127_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0127Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0127Rows = true := half0127_accepted.2.1
theorem half0127_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0127Geometry half0127 = true := half0127_accepted.2.2.1
theorem half0127_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0127Geometry = true := half0127_accepted.2.2.2.1
theorem half0127_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0127 = true := half0127_accepted.2.2.2.2
theorem half0127_source_rows : half0127Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0127Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0127_source_check

private theorem half0128_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0128, half0128Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0128_check : half0128.check = true := half0128_accepted.1
theorem half0128_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0128Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0128Rows = true := half0128_accepted.2.1
theorem half0128_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0128Geometry half0128 = true := half0128_accepted.2.2.1
theorem half0128_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0128Geometry = true := half0128_accepted.2.2.2.1
theorem half0128_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0128 = true := half0128_accepted.2.2.2.2
theorem half0128_source_rows : half0128Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0128Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0128_source_check

private theorem half0129_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0129, half0129Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0129_check : half0129.check = true := half0129_accepted.1
theorem half0129_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0129Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0129Rows = true := half0129_accepted.2.1
theorem half0129_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0129Geometry half0129 = true := half0129_accepted.2.2.1
theorem half0129_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0129Geometry = true := half0129_accepted.2.2.2.1
theorem half0129_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0129 = true := half0129_accepted.2.2.2.2
theorem half0129_source_rows : half0129Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0129Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0129_source_check

private theorem half0130_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0130, half0130Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0130_check : half0130.check = true := half0130_accepted.1
theorem half0130_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0130Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0130Rows = true := half0130_accepted.2.1
theorem half0130_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0130Geometry half0130 = true := half0130_accepted.2.2.1
theorem half0130_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0130Geometry = true := half0130_accepted.2.2.2.1
theorem half0130_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0130 = true := half0130_accepted.2.2.2.2
theorem half0130_source_rows : half0130Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0130Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0130_source_check

private theorem half0131_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0131, half0131Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0131_check : half0131.check = true := half0131_accepted.1
theorem half0131_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0131Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0131Rows = true := half0131_accepted.2.1
theorem half0131_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0131Geometry half0131 = true := half0131_accepted.2.2.1
theorem half0131_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0131Geometry = true := half0131_accepted.2.2.2.1
theorem half0131_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0131 = true := half0131_accepted.2.2.2.2
theorem half0131_source_rows : half0131Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0131Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0131_source_check

private theorem half0132_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0132, half0132Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0132_check : half0132.check = true := half0132_accepted.1
theorem half0132_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0132Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0132Rows = true := half0132_accepted.2.1
theorem half0132_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0132Geometry half0132 = true := half0132_accepted.2.2.1
theorem half0132_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0132Geometry = true := half0132_accepted.2.2.2.1
theorem half0132_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0132 = true := half0132_accepted.2.2.2.2
theorem half0132_source_rows : half0132Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0132Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0132_source_check

private theorem half0133_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0133, half0133Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0133_check : half0133.check = true := half0133_accepted.1
theorem half0133_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0133Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0133Rows = true := half0133_accepted.2.1
theorem half0133_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0133Geometry half0133 = true := half0133_accepted.2.2.1
theorem half0133_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0133Geometry = true := half0133_accepted.2.2.2.1
theorem half0133_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0133 = true := half0133_accepted.2.2.2.2
theorem half0133_source_rows : half0133Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0133Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0133_source_check

private theorem half0134_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0134, half0134Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0134_check : half0134.check = true := half0134_accepted.1
theorem half0134_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0134Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0134Rows = true := half0134_accepted.2.1
theorem half0134_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0134Geometry half0134 = true := half0134_accepted.2.2.1
theorem half0134_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0134Geometry = true := half0134_accepted.2.2.2.1
theorem half0134_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0134 = true := half0134_accepted.2.2.2.2
theorem half0134_source_rows : half0134Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0134Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0134_source_check

private theorem half0135_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0135, half0135Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0135_check : half0135.check = true := half0135_accepted.1
theorem half0135_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0135Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0135Rows = true := half0135_accepted.2.1
theorem half0135_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0135Geometry half0135 = true := half0135_accepted.2.2.1
theorem half0135_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0135Geometry = true := half0135_accepted.2.2.2.1
theorem half0135_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0135 = true := half0135_accepted.2.2.2.2
theorem half0135_source_rows : half0135Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0135Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0135_source_check

private theorem half0136_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0136, half0136Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0136_check : half0136.check = true := half0136_accepted.1
theorem half0136_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0136Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0136Rows = true := half0136_accepted.2.1
theorem half0136_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0136Geometry half0136 = true := half0136_accepted.2.2.1
theorem half0136_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0136Geometry = true := half0136_accepted.2.2.2.1
theorem half0136_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0136 = true := half0136_accepted.2.2.2.2
theorem half0136_source_rows : half0136Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0136Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0136_source_check

private theorem half0137_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0137, half0137Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0137_check : half0137.check = true := half0137_accepted.1
theorem half0137_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0137Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0137Rows = true := half0137_accepted.2.1
theorem half0137_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0137Geometry half0137 = true := half0137_accepted.2.2.1
theorem half0137_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0137Geometry = true := half0137_accepted.2.2.2.1
theorem half0137_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0137 = true := half0137_accepted.2.2.2.2
theorem half0137_source_rows : half0137Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0137Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0137_source_check

private theorem half0138_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0138, half0138Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0138_check : half0138.check = true := half0138_accepted.1
theorem half0138_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0138Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0138Rows = true := half0138_accepted.2.1
theorem half0138_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0138Geometry half0138 = true := half0138_accepted.2.2.1
theorem half0138_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0138Geometry = true := half0138_accepted.2.2.2.1
theorem half0138_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0138 = true := half0138_accepted.2.2.2.2
theorem half0138_source_rows : half0138Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0138Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0138_source_check

private theorem half0139_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0139, half0139Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0139_check : half0139.check = true := half0139_accepted.1
theorem half0139_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0139Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0139Rows = true := half0139_accepted.2.1
theorem half0139_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0139Geometry half0139 = true := half0139_accepted.2.2.1
theorem half0139_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0139Geometry = true := half0139_accepted.2.2.2.1
theorem half0139_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0139 = true := half0139_accepted.2.2.2.2
theorem half0139_source_rows : half0139Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0139Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0139_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0124_check, half0125_check, half0126_check, half0127_check, half0128_check, half0129_check, half0130_check, half0131_check, half0132_check,
    half0133_check, half0134_check, half0135_check, half0136_check, half0137_check, half0138_check, half0139_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block007
