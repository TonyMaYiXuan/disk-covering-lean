module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block006
public import DiskCovering.N18.Lower.Residual.DataForce.Block007
public import DiskCovering.N18.Lower.Residual.DataForce.Block008
public import DiskCovering.N18.Lower.Residual.DataForce.Block009
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block006
meta import DiskCovering.N18.Lower.Residual.DataForce.Block007
meta import DiskCovering.N18.Lower.Residual.DataForce.Block008
meta import DiskCovering.N18.Lower.Residual.DataForce.Block009

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData006 forceData007 forceData008 forceData009)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData002Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨47521, r"00C1&00Q%&1q1?EMiL7L0D?QzfQW_8p6,wboN1q(etB[9XXm$e/N=_[d4752aR4jv@W6Es@4fSY[_O(7gX]Byi_&Xj&Bf-j^8aT!y1BgI=2+n;:$^JZ[u6Vghyd)o[?yjygZ.^ho;qV/ixbP90^_%gTl0g)11uoB9sn3gfnArJxIf/mPI[KHk&,Y?cmNDGxdQA0VTds3k[gpPcmO1_vxXc3az@XxvjK$Cwwr+/fH34leR+c]PY!x[Hk1,P0+-]]ViH-^M34]^b?]5ek4!-,cVZUs(+FML@t&:0k^F~Q0AaMO7hn?:Fz&p_rG%0ggRTP!G#o*O51[=.T;)1]e@~a%go?KetD7RR7&t/yhmbJgY($p9+n%1=rKFP+k3Itlu!8I%z+otEO[,j^K]kialA2se!VI(E#)FtJat0Yq/fGhwKw*Sp/9iLGIu95y-4qmzO9&*i0_j(7zkp8wIE_@Ip(Vr&fB_bTI55B[B*1_(Fp^wS#yqqh/8K_OdQ4qYL@/BN!fClCt)lUOP6G*&B+!ZT=JUTL:I?g.&jZq6Nj4xbj0O[.Ns:Jm3;%[ef(b0x!;f?^U/zRqhJlP1cApY,0(bxz7-_RR)B-ZkMe@+PZ8l-.ka^duC&W*g0K-k#px[Hf0fr#InubaO/ssYQ48hbeF+tG,F?Mc8Qc#Et*8zmo:kwhSmJlklPn+yPkdyDR2^f?2OJW9Ds_N0ugAEtE%ou36+Ym3dJ8VFXF([%%fB;g4C8FRdqmqn)4:$_agxzn:VaTiSqVtQ8gB_pS)~Fa][RUO/Nk_I^Y#x(Rv:btkC7^LY;E![]Z;Og&G&ztMi/+by1]j7OYEdafF4KU*41*6KF!$L5gqc]#K@!y[W~LID0_R+n#4zZ&JRyfg!XmJSAj;3KN?pa0j5pO_46xT,LJP42qDu%&O,:~?1/;?JU7-rAB;[ts1]^0SH9VC9F;PUVKDj[=VFjA+2eQZ*I6!V75HR5_4XPxm0G.E;20UQ9RR^0*0ff~-2^&N20_QYUtU)D]3?uBgE&[YUD+o6l0K-mrlE5c[Xn;~w7)=CvZ@n-9Yj_t4gK:ne5ZFYvN=_?WB2z)gB(Q;aQxl=*O5sKx-9-7!n@r*YAlmT*4F/,~CNXe:Fyz2ttE8@Gi).2EqKy@H*;ev/Aj:M/mI4MG0AaOwFyIrw#B.Y,3;]G/=PyqkYGCLvu#(M)ki!pkFwJ5m-0vc.mShGT!Ra,O1932Uro.Cu3?=;npo7yY7-R)F*aYwZh%n-;64XFpPz)xsRj[EpTS#NbH3l4IF-:b9Gg/930@o=sxdDeT3?i#bFkzzhmKLv%23xHG#2Id_:lMMeH(1X-a$&fV5Hi9qowh*34,IgDhSsuNz(W85VKsThX)Z-8[+&l04pR=Hm.%L;r/DNlv,s1;P!Goq[6tiAA3j^giFSMC00z5TZ5IJd5Dju=K;b?B)=yk$;Bf4[(AS!ROz?MMt^Yz@gXRMX/1&E)/nN!-ZE@]_1uy?=#3l4x$$%g*tOgTY=Rkh+31Gq(S_z_yVbO6cjGl^/Fhm9zfWm8[,ykm8u!9W:XfVPGCJ:r0=EA:Xz%a~TYV1rgVZQ7b0_1.3qVtQw621_PZ;Xm%5M7)YOhN[8U=)5Qx4$?P$.bm99^44o39kgjzKhlabOssKgQzgjP_]+V#t-_[0^~DrEP%UakQht_n)FO=7xv)v0!ue^$Pq(i0_Zcai,3jz$c0*S36dZ%+$6JKoLqwrH[*bMkdoF6S4M-Vn)*zk/)T_EfWlN?mLa&y9+O]*tp*.a7,0okh7swg08GIFU-vWadT6)?G@fVD7,qneISCE8LDXUBh8!TnX9x?82[tzmJN3Tj(/K0$+XD.B55fZWc$5zd7-S@mcmyy205FjZPdz+ZpT(!AI(,ECphqnDGnjn&U9hClfTjQgxQ0fHXY%w00M]UCNXxN4PRRN5n+#1e/)d4KuSL]n6:rDEO+h%sU=)5y)xGFG45K$e08U7Qr/H$zPwLa#12(4@sV[o9y=B)Qwj[Rx6u.y$5S,C)rnx_Z6JQW)@zh-ouqP%jH0_B3Z$FDqaRB?o#~r-g]%[1;05l8+$*,fI8Fh2!XRkhOTVlz!0Zae~nFkFQAnOHx6.mK,-9-rwHwk/Mbhpi)4Q9p=8O]%Qp~Ebno_9j4q_~&k00RxNHj99!#0D6H!fbIj8KCokxI+FE%rN4?[w+vvO@:7=Mes1-0_M$2HawgH7i+*@[,#@(Q~3*ivQ!vp0&s#c]]e*A)&mU1A2/)g:dNxr;D=oNM4V?7Y[^+aibIexBtN.PCm=QG02pnO%v/O81LYt~lP4%6U+==BIbci7p*e(2[:.iGC+$Io&MycI!#Y(dl@xlWUoaR/gsM_Vg1!9nmM1[%Uho)A5e?faGd/;emnTSuUT@#qF2W;V3^F5B.RvkK2T).4][Z3o)F3dz1[_opB:]H4OJ=mfnI~9c+b^eSV0vT)?vQt2W]KD!7yKl%by.S#&=jR/,.gB[X35$L3H&6pi9-:_&73E25*zSggcWME0fx~f+dNM32w(t[MN*i!cnFg6V8dDhbp]$QedsXJz4jm##W&cViy0,xIucwUDTFZS7)RC,2JN-685Zq;N#Y3j00tXq9Tx#i2n-a:gxVr[ImQ10@Vq[xpS.+@ZKEfc1uy?=#29p33Fsg&yap3#I/zht#nfTwHI=Sm(v#Fgm-ekmPns;QZ81HFpz(mh9S0B!=*PRBn=&%13$==d/ty,a1o#k/]sRfMECv~iC&+[,b@@MC]irbC#oYmfXh!2XMEVdI,UA7:C0YiH4=~$BHmsjwQFy:%4vUBd7.61i3dZ9m!fjzcpf1-dC7~OP)^2!:FZeL#lH&#1E:R@=Tu.Q%@uyfhD%EHg4WWk!yr1F&gV,;EG#x:PVWR2[BWD*7S[0i:,C]8J[TdBJJ[hR0VFp;ZF$z/^!9ROrfj^Ld^A4_6hEa#0L:PO)!flyA&VP4+1]r2K0uZZh0^~aJ#D.H-No1KAFkQOHSV1O:#GkYh(hM,=iUuR100tXva^ZzoBQ]7Fn]H4+m@Oh!GBUuD+p:a*e)9o=X3+$eZwd;~2mA&T?H:Zs$8/z;E]ad;Ji^~w?c-)Jp#.L9z,u/AfhwQ7*94&=!+qE/gAMkeG[~1LqT^An4j]vI;zJVFSnf.qC=^k*fm^TdTf!PJaEcTmJOBn8[2!9C5Ex,Y3AkkofqzB/84=BA3K&[j00tXzLk.Bvn~G4/7xdutfqr7@0/GA5z:2e!VYe8ea1g)%WP/$nB=Yl7;gI(A6DdP^w^Ptka*7_b2mA&TRSZ1mh/MY92c+D:qYp*rVGKGCJV_HX3?+p[7%/X/8M&nrLw)83$b&5=Q8Az_U_2k]Jv%r&m^=U(@(J~oFz&P=h7eVd-RcxjM?BLSHs_-k0(bxnVe$qXDj+bz7-^(/o_CArdT/nxkwt[DfB;g8IAOpiD7b*b=JUV6B)QM-z:w/I7-V%jI0Wzj5Ey3+DY~T=4E@EI(wx/.SffB@zyM*loG]/Mlx#p=I1DE1.0N[7qDzwaECw0,DBy.U02po91/s_eVTdr_;38ps]g=/CXp,?-?=v~H-wU]iN&TEKHtm#n0vG=cNH,JqQSm4CV3M1.VLTXi5mw~D4ZFo40G.E;3@M[FkcbR11eD$K1eSjPL;vL$1],(?4gov:#0D9^N?c2B4;ll[5lIIFfB;g9IAOpiDJX!$a2QSF:9iz!h8]#LOeAK;1],+@4gov:#0D9^!*3_[U;G42WP/Ys1t.@0+QEjs#28=(.Ik=+5MjFVG0t/AYkq%XOzXrDZN9=)Mdue2a1t/TX7k$,)nKG.K*I.fcG(5^-QL^&;w?Cj6S]o#3B4sLbA#RkF2pM8gipkv?B16DKNkrHc/@qxdWuvh9?3]K-22~:rD6jNz+pGAm^=X,!bnRj(v_W=:j8w[6%#qZN:CSL/j7?w=1H$8Z+S~ZVcUShmjslE0_e1=o8VI6n7&]zrR4yUz+pGYn3B.Y!c0%ZAd.?~6MV]GeFuyNA[38:7,H4eDG;2XO;9jZA&D#?VK:mGC((SsG9beVL55rmo9t5_7xiE-2M8^2P3QMx0_LRe?ui0ZeadD)7pw*o2_Bq(gAXnPP5CLH?j.I+h%Uk~$AjK99K#L_pz-hfRc[QMO+*YhfWmLl7a%UzTm_-cQ(+V4-KQ5tBf.,]vLFu[0fulSoA?@47.Rxg.iK4nKw*esX8x4mf(;*Kl5nd;Fq]5U0N2~#8$#b/0@/;gpyVYnC&@SK(3wLj7)_5wJ+xnNgYYoYh7:ik1XHmAz2GpM=/P%3ATZF06M)Kiy$7rYl9)QAM3:A!oC-IW7.S+/Wx*vPS!~Q0z]Nffi]/9f!$b)w2Pyb~FaQ]C2=E&^!f,)Qhobd:N-C-EDhPuQa2QSsi!+/aqyq@4*n.v:Sx^(%[GCT3asv)xFnO6y0hyH4UBQJ!0Hy!~U*/((ia0gFMg$t@16jeP4B3m[gNlw/OaKNO25lDsqzFH-0fgZ4APqs?p^Fq4l]!x%IJ!V#ALs9]5GqJ3UoaR:gk2MyGB[#-aEVfZqW6HpL53424A;N@h$OLtgyABkImPDzZ;O~mAt]s;;Lmh77i$I?FoB1J3;~W^0BSDyU4&xc,-,^-S@26U6NO5efp&_rt6;76&H%zpfrkt~P8KR~Bzka3mPi.6AoS9N6NSp2Lk[RaC6NW#5PP%XK^R]2)?Nd8E28y);E$WFoVX;D2pO/CRN.1TfWmJHB#:s*eNzOcRYTu)VE&voz3=LZ59tuGT!M2tuBxH~I8^UlJYY4Pm=K.E6SUxK-nJ&#$*Ti2B?gG5hHStLtOyJ+2lV0Mt[J$Pkp:yW3?Rdc-sUIQzq1K?W&wskjrM:TMyo~)LRGLv&S5m1URp33aT!+xm)V5A4nV?Y]J0DzHmjzRNLAoN@2B,TsQkh+o1Foy5^w-GFL*zvO63L[5jUpb!y*ZJCMy7dCvbmGENu7-IGn5?NNvH95K*S!!y*YODJu^w;l3UUfvqpkp!)lGJqHu#+$AuXS8d:7W9K]^VYsNQa1@7*$Uwu.1[~=4sNEO58K5xA5J@VOS-eJgA[4??7)mH;-TXAq.z?5tToPHukMbb97;qr;@Sg(3mJkBJ2(xrY0@*?^,BW[~/cj/DD;pwDa2QT97GVrKEQFRsT0s^^0K-*aVZbSXP/Lc27)~=R!?~eW#0DB5!*Quvz$t(Lir7eDtOgT_$&XDJ9,31$alu.e-PZgO#%DL2VL0TihcSG:,@JOKw~2=/0fytEMZi,40_MkCIP9(hF;+yaCFy~O$E9%*gT=017.fP[Mnc^?VYv9Na1@7*/0e[l1]06U5:pqvAQjNCm-ekn=rE1%61s:m+W~~+93aC%EDA[B=3R.qhrYyNOfdOD6OfAR/NG&NcPkit0_04wQh^R)72wSTm.%T(5G1BA]J~%6erobQ$fbG*i]1lS@E,sd1]0CWfK;Za#7yY83_RnJWF~S0eW).sk9_anz7R?V0fgj^Aj3u5sOW.17yz&mVK8zA9)D,R3CTr$A&)),46uUCi;A=rQ$z+CODph.+Hf$/ws3X=0AVP5VT3T_CKdcZ%]V.L@9QTZp.A5dzzFH]0fgkz77)X-/t*Qjup$Etz+pK&sPxf!7]d-WlAp8&1$WxuuP^5QyFS4WP%IhmUN9QYHNpW=GCyR9naV^kHiOO&?cfjL%!pXtK+T-8/Y!_u(@u*MmKX/mSWD+AmnFInGjt#^.wC/V&8r9WT)~DAFUAYBkO73j0frHqoT?xX7*1gRME#mDB66[_ppe-vQXrE:0fuA_oUT_*7*1fr#1dLC4syX@z:wR6QX*ST5hg;uoU~ZMpWEOtU6@G&#IA8]A^#QFG(cgc3?y&7E&[YUV~7ko0!nh:+/yq@Kw+gD/Ps5!1/IL20s]@AFr2.w7,+g+Aj3t(DX=bqb)!ndJ/P,+?Pkv?4%-&c23zbyL.]V.Fv7[#m.u8x:3jwgwu7t!3?X1_ml!V6LavM.VL61dOVE74ApwM]3Cu-44ujSM-RV/33GzfRb+9nYETF)]Fc;l@:68WAo(wWUgyurZfL*r%BtfQ^4=[&*Ih3,(=4LWZAt]8z23Uh0=&GWFATYu(6Pe2]bNieIFvLzG5+KV6]PT1Mz;g!)7*1#[Fw7qCM4).L!gEPx!/UqkI6,z0%ot)Z&jgl!i!:lGyap4RRiy!TVoPTTPHQaK1/_zfbD:t0!p-cX-]k,[[w$AgC+tw:cwJCEIkdB)FnhpZXNv*pfWmWe5DK92?0yram=vW?BnPDZ3C,o7fV*A-mV@RX-93C$I$$uI/*$:sp/[x=4kf*X3@Gm=kQi:U0^?jCgqef3oJ&FqUu+CB35%0GvxC^L0fttAoaR~~3$tJ@5H+RnMrH#E1]0kNqyp)Ti/y*[G7;!4Eg*r1=EA?Z!VEMX.x:bQ4KRj0MZxJJ!gIN42xHlR11w~hIRF;,!D)vKcZ8O6aRIh_EVyIeMEQ]kXFQgi1[~KmmuClf0s]/BOF8VdpfH/lIrOz97iz(W1]_fI4R37X3D3o.hJ)4vVFlPhFky(S!z2b7fc=5h)rJf(0fguBK0sZw$P6Y7PJk@71:0~KGNFf.64r/4;*WA9V,KAEIt-bNKe=nRzj+y@of#jw(VJch5Vim*d%$ZtO90I.!gMKY&7kvu*g.v:V^I_YIvBP?7i+*@(S:eM:t-Zg.+KD#W&:H!EE0gvQ6q+QFr5%vR5toxLtzFOY,d5;w?^8&Fx@Gq5+IWxvj.!T7T6ZS*cfL-7bOb54%h_07F%%xbKsJlh%&+$!RP?m!z#DgjV,[]+3*,niEo$%T5uRhac)Es(_2Qsc7xC?3$z;Ti1?cPVUY).N0#V79k:i9E/h2PZL^Pk1,lp+.[P,bMZNj[B!s3A@^nKdNfz)D6PQV7(X)&ONtX0A6PQV7X9s8o0_P~:I#jp9Fr30mh$OUNr0HVcU^p]Vcpj4nTmb/w-4qyqgcxW&*A5U_R*;*Ohzv4-gz1vt5XZ9t23SE:asV)xqTvo0(*cC(Fv3-0)C#nSAlm%;vP+i-l.9ONrwfJ&Uu+CB35$@ckUMMxPMt0w3@0*g!bBNiY~b@&.-5.VP7FEIfy?O~T96n:32_rH)q~P;NrSL1i-hqatOgUPu!9W-2w%br3?IVjtpSEeat0*3fWmbd-~*~CWCjxkCsG$A0[0gAA[LX$VdOwz)TPQ0]oVr!X,S(oh072awgU-(muWfuzR.+rL3R;cJ,1)Hh%nu1)_X@67xjY-WRbYSrOX6QrUMDpvc&Z7Lk.vGGWG=7FpyS(JD/Qu02BthT+s^Z-9-F!F2W455.trc7dY$&@%P:KI5[6BFqA!e!g_/pi/H5101]iQJqH0i4kWRR4C?xJ5M[SK%pJxaoE_gx46!7/q98EB1].vlb?$y9VkEf1rP2=:01r*pAiDsbx=8G00qMHfNnjJe*9Fuxo&W.4EMU6-.hrB=cEU;K%Lp*gu!Ni,6RqStUKn]36RwM@Lmq4f8DRz3n_EVdr0de@fWl)3up)ff7-~;S9f5Xy%VGVT1]zTGb?&%oCx8PF!mXg,@h6T30(by0yJmw7!6iEg:4X@(iA=JF!to7D!.~p,8Yny90ffcG*u~vAo&XYEgqDMVcZ439gVJ@M5Wk=B2G~OmYuGR0D$*ruWfy#$6F5m]2d2CRot9n!7)-;MM1Y#[hjw]*-3t3qh]CO)NoQ#nu!Ahv!/Ua_h5ZLmeHWkFXc%yYi?yT$OdTdhUNBgRU=)DgR:%vp.?hDE7uk8iTtLeRP[rWkzyM*pkQZPR0frF6ovL0=/)2%Bf~^_%GfoB:*e=[a;/WG[g6-3mha;QJ$$7[YIf6/dVdj8gDfpb?Kon^dXWoDSqV$t]00FM-KxcqY2DrvXK$8oSd+yJ=v$o6D2D![[V1qYC7*5;UCkuTr:~Mn&$xeT91].u()EI8H[-cL_6bG]NIiyY&,Y-k)CNO@ahCOf$@XrFz1eERqCO_/EhzunTZsRX[1n:Y!-+1q.z/0*AB)4)G3.7un#G)~YOX46f00tYm!FB-W7,B1U+~x8Ro&XFznW2XO7-fk.*aYwZATZ+vDcxoC9)rdSl!y4qXuLrsEBwfMeMddm*!SI?8K,s?2PzKuKx-8?n3:RfI5ojv1RCq?S:46:0M9,H8p.zCL[0f!!gq-&VW8/N+6-~[-AW8p#AfKc3@?27$iG4ZzyX[PFVJukTq0dD%)el[zyM*pkQZPR*YMTb3-GDi00z6gO&0,7uD]0.:R.3d,~lw.(kCzpjz17J7ay.ycY7EF0(bxoC~?Zl4SN9?cfo+cV()-~Yu1ITAcW?QX,=et3$z^?5NWmMcS-$#[!FbxCU8s634M4BM83eq,S_W^3Sa-/IGpIXf(::EZ12+qFG1r5qz!W8V4((X0L^V0XgCSrL7SL/H,MNd0(bxn/(z&yKw*eWH,Q*10(by2XPbr[Flb4q02prr1/s_e4m9KB2ZBC!0j_?vMZi,4uz^$Cm@!h30896RiOd3c2;$H[12phs.$FQvkrCV84YQ$O=N)=;Qvd-mLSIF^!h!.~!6iH(wP0bIlM09/00D-Z;;u2.3NWz[=Bm3~aI].mE+CT31]1/_xP*qxgiB#cmis]?-~rW:Kw*n=H,-Es0(bxnaIu2yG9WO,1]1;fgAE5vxKfh%$YJ41d;6/GT.E$ua18s+ki)veOCS$P5*9KdCx-klhCJ8^@QDIWH35X6DdFZDTQ9Z/2OwdIm?y.EF;8TCI3Qud7.0r7Y6A(J6U0n9M5bH=8DR@f1eC;l0z,-&4DllmU^pXB2N*/AH6US-QxAv;00*Y/XF.SE1Cm?9:AYCPa1+1*#BMflfWrtfZx/BL1n:YD++zjUh(KY8Nq3AG90GU%WW-8MzyM*qj2B/N7;6O&xC^$aE)ng%bOu-LYC?3sLFt4SVo;b$-9-INVC)OClG24*Fo4527*8BASPQ0b#N,AYz+pUe4_;f$gAE5WFvzQMM5foE/O_t)JZr&UzU/%?Jb1+;=piy#8sPvdSuv4:l-:Up&mS:REq$-]IRgwvLBtqn.@=640_U]TJb/YwP.O$R35$p]SNY=vZ6YP[(~AK*n6w9[7(b@w4e*9,:p*KFMlKQ[01xftj)Q/nWDMDiwl5HWGZ+Ft00-K+aBF~1V,W?!0RG,e/(q]sKw+5@x04vi0(byFPsYv-FM@^#2!m,6C?npCyqv~:6Tkp#,H-jJNk5x:hM=dRQm;G:7k@8trt*UufKLDk38rw=o:F6R/)GYy^9i_@gg:$-V_U4?V3(d$)EH.zq71abnB+iV02p@b8V&+=gh;YA80bJ=02p@ch5Q0^FvJY8%Zzp)2Yd[OigBy[5hbGNTZs)9haxfb5tL:=3FYQI!+oX$(dX76.=tyf[w(TmsCd+dh%(T0m@e3.gdJf94HrOR26o$nh!fjl/)l8m7*8/VVGO%4AZ3IXTQUO)GcoXmUho)C1:0Yo!ca;LA4x5Md7+QNDS!aOA%~*iWB~z&U=)F)!~v*04y]]3*3%36AOzqeVZ7ML-1s^BLamH2C!3iF._Y]*?ph^!o*4[gzL*Rr!G-qL-tVt#NULn%Fvd5A5=^OGjTcx3?vHx8d%$5lDIYd*Fz3Kw/f*[4e;^idavO^+F5hGr69/al4aQ6co@/Iun7&]zZZtrW?aCS?#qR,x52gf?p&1_UFBl9b(QyE3mWzm#WCj;,VZO*p!G[,#t6:rvBteIW3=4$P1%590$b$;Z3;(wS5+#z=C!(1sAHJ9j*ujPtWDAi6t$,LylEw=:fWmq)+=LPefWlBIm:^Q/9+T0[7(tetF41!a5[:o+M3!I%lSCxAf/YTx@n/;b7,T?f!XBLHB^Rv~-4quPCx]qy1eEl%i$Ni;B&0-90v;:m!#yy]&=b%384yXLfWtBdPfs$41/(-Ih+^N8vK2],D$]xOmcYXZGBAK$q#-(z1]:527XeHF%48m$z+pW^=SbJ%kTSv,Md$+z9,P8Uy,:/66Tkq&WsFE*Q3DPjFy5+VunFJ*kYUCP:E^z(llipe5D&+2Rl(0E++6&uy-#cS6u.y$K*,T:6V/SH(,(XO42g6_$caNPFwa:sWChx/g:G:6v;3qN1]:Cl7XeHF3?55U?^LLAPXGairZB&N1O?y]!+PPDz$btJLk_1(%c27e0Aam!(Qp*NjJ!aStR%D7i?LB_TzP]Idij?cDS!aOhV7!=C$JfS1?svo!!WpV5pm@f4eTaifTjQgA]s7:FrLU_U!U9H((wv9ueXRzd7i!ZG=8SoV/-(5;*WAN5~y/Q5;*[-p3r7N#[.6^yY,k_5pX9z+7H*4#nE*ID1u86Fwbl/O%Z*tWd:R.*:X=A[v=e#h8@2bMZ!Hd+f2+O2YeD!n7D&QI6WXR8Dc^QoIxdo3?%tK:-iZI#29gc%+Me(d.GNS=rC?t0VOWOX%UC&3@0#bW+0n9j9enOVJ1m+?53?WKmed5B^X&5gc)do0^[S9Sb^GdVb6CnAPc78&4dg+frmZd?#CxNlQxJjs]-)800_=](js#Q5Y_[m,t/bS3E%)QlEw;Lc!0wYNl$w,5Ey2#!_Eg-@tQ8CWv:Y/WJW$v1]~,yJ?aohE_VfS5G1q!l/uTV0K#$v.]*-N1]2?+L5Ay0u;8EgzQh/Aw)+qUHrwn;+dkg&tig7JkK$Y!h9G5xTia_b4X_T)00BUJ!h8](yyE;UWrP,K9s!161w_KQ?x2/wbrWWM0_b$IhXAGk!UGIpVLlMf&T)Of7,U6uhBLV6Uho)CwI(q1-4qRDJP0uI0fhL2s-=!oWgeOi5NU)Mi/YDu,t2?y6Z=W=3GpU*DU0p].JG(gdVF-A!g^yD&lqYC]PcD8&u8D90BgP^Ghh@J=A2x)SI?8DVW:X?Nz$J=Onp4~vVS):o/?CieKze+U7.dHQ]v40Qy0t!?Sy[~]s0IA1]32.6z2z/fWlN?0DH,+ai9PJfB;gMIilbx1h*^A,2wm.03b@pK0MGsF;@&lpvnO+0K.HNX22.cAcG;q7*CNj0Ms4uH6ftl45(KbdBxHLhgrXUp+EsZfWmx],u&YE1eAy(4lrSuCTL*-?x!a[M5)LZ3?E^YjSRMMhNtEndXwjYkEfx]PvZUR)ISJ=.DWb*pP~du(I#:az-!,Q0M]]m69Tt6bWi]^0D&+o[BO!J,KzntSV5j3uRp&g8sP/]9uVD@ENH;TyWlXNMZ?K9IxZv+Fwt/o3;R!07,%@zAj3h#YX%w*Kw*XZXUm#24NZ@38URbl$)kh=ZGggju:dRozQh=CJqK6qFz7mvJ[iD)fD9x.QFhJ@AP.(bnlyL,FaQ]DF!WpnARsWr1]3DZgy$FB08d:MNPq$X0fza*!+/u&ApwRkFrPYU=^Zl_e9~rue86EoWJ41%L]q#NH@#eT0+-]]NLQLJ!hH#)3ZU@T*hH2PNJ(ShhtYwC/#4BPOaKNO7]d+$8KuMq;SR64]t#iH-.h+K!=kTg0_lHT!7zGd7*C[$lm*%@(.Wn2z+pa/fWt9,nh.(u06"⟩

def directData002Forces : Array RawForce := forceData006 ++ forceData007 ++ forceData008 ++ forceData009

def directData002Force (i : Nat) : Option RawForce :=
  if i < 1050 then none else directData002Forces[i - 1050]?

def directData002 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData002Force (decodeDirects directData002Payload)

theorem directData002_check : directBlockCheck directData002 480 = true := by native_decide

opaque checkedDirect002 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData002 directData002_check

def records002 : List (Nat × DirectRecord) := checkedDirect002.rows.toList

theorem records002_check : records002.all (fun p => p.2.check) = true :=
  by simpa only [records002, Array.all_toList] using checkedDirect002.checked

theorem records002_length : records002.length = 480 :=
  by simpa only [records002, Array.length_toList] using checkedDirect002.count

def direct01312 : DirectRecord := (checkedDirect002.get ⟨0, by decide⟩).2
theorem direct01312_check : direct01312.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨0, by decide⟩

def direct01313 : DirectRecord := (checkedDirect002.get ⟨1, by decide⟩).2
theorem direct01313_check : direct01313.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨1, by decide⟩

def direct01315 : DirectRecord := (checkedDirect002.get ⟨2, by decide⟩).2
theorem direct01315_check : direct01315.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨2, by decide⟩

def direct01316 : DirectRecord := (checkedDirect002.get ⟨3, by decide⟩).2
theorem direct01316_check : direct01316.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨3, by decide⟩

def direct01319 : DirectRecord := (checkedDirect002.get ⟨4, by decide⟩).2
theorem direct01319_check : direct01319.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨4, by decide⟩

def direct01320 : DirectRecord := (checkedDirect002.get ⟨5, by decide⟩).2
theorem direct01320_check : direct01320.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨5, by decide⟩

def direct01322 : DirectRecord := (checkedDirect002.get ⟨6, by decide⟩).2
theorem direct01322_check : direct01322.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨6, by decide⟩

def direct01323 : DirectRecord := (checkedDirect002.get ⟨7, by decide⟩).2
theorem direct01323_check : direct01323.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨7, by decide⟩

def direct01324 : DirectRecord := (checkedDirect002.get ⟨8, by decide⟩).2
theorem direct01324_check : direct01324.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨8, by decide⟩

def direct01325 : DirectRecord := (checkedDirect002.get ⟨9, by decide⟩).2
theorem direct01325_check : direct01325.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨9, by decide⟩

def direct01326 : DirectRecord := (checkedDirect002.get ⟨10, by decide⟩).2
theorem direct01326_check : direct01326.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨10, by decide⟩

def direct01327 : DirectRecord := (checkedDirect002.get ⟨11, by decide⟩).2
theorem direct01327_check : direct01327.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨11, by decide⟩

def direct01330 : DirectRecord := (checkedDirect002.get ⟨12, by decide⟩).2
theorem direct01330_check : direct01330.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨12, by decide⟩

def direct01332 : DirectRecord := (checkedDirect002.get ⟨13, by decide⟩).2
theorem direct01332_check : direct01332.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨13, by decide⟩

def direct01334 : DirectRecord := (checkedDirect002.get ⟨14, by decide⟩).2
theorem direct01334_check : direct01334.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨14, by decide⟩

def direct01335 : DirectRecord := (checkedDirect002.get ⟨15, by decide⟩).2
theorem direct01335_check : direct01335.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨15, by decide⟩

def direct01336 : DirectRecord := (checkedDirect002.get ⟨16, by decide⟩).2
theorem direct01336_check : direct01336.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨16, by decide⟩

def direct01337 : DirectRecord := (checkedDirect002.get ⟨17, by decide⟩).2
theorem direct01337_check : direct01337.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨17, by decide⟩

def direct01340 : DirectRecord := (checkedDirect002.get ⟨18, by decide⟩).2
theorem direct01340_check : direct01340.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨18, by decide⟩

def direct01342 : DirectRecord := (checkedDirect002.get ⟨19, by decide⟩).2
theorem direct01342_check : direct01342.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨19, by decide⟩

def direct01344 : DirectRecord := (checkedDirect002.get ⟨20, by decide⟩).2
theorem direct01344_check : direct01344.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨20, by decide⟩

def direct01346 : DirectRecord := (checkedDirect002.get ⟨21, by decide⟩).2
theorem direct01346_check : direct01346.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨21, by decide⟩

def direct01347 : DirectRecord := (checkedDirect002.get ⟨22, by decide⟩).2
theorem direct01347_check : direct01347.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨22, by decide⟩

def direct01349 : DirectRecord := (checkedDirect002.get ⟨23, by decide⟩).2
theorem direct01349_check : direct01349.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨23, by decide⟩

def direct01350 : DirectRecord := (checkedDirect002.get ⟨24, by decide⟩).2
theorem direct01350_check : direct01350.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨24, by decide⟩

def direct01351 : DirectRecord := (checkedDirect002.get ⟨25, by decide⟩).2
theorem direct01351_check : direct01351.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨25, by decide⟩

def direct01353 : DirectRecord := (checkedDirect002.get ⟨26, by decide⟩).2
theorem direct01353_check : direct01353.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨26, by decide⟩

def direct01354 : DirectRecord := (checkedDirect002.get ⟨27, by decide⟩).2
theorem direct01354_check : direct01354.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨27, by decide⟩

def direct01356 : DirectRecord := (checkedDirect002.get ⟨28, by decide⟩).2
theorem direct01356_check : direct01356.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨28, by decide⟩

def direct01358 : DirectRecord := (checkedDirect002.get ⟨29, by decide⟩).2
theorem direct01358_check : direct01358.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨29, by decide⟩

def direct01359 : DirectRecord := (checkedDirect002.get ⟨30, by decide⟩).2
theorem direct01359_check : direct01359.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨30, by decide⟩

def direct01361 : DirectRecord := (checkedDirect002.get ⟨31, by decide⟩).2
theorem direct01361_check : direct01361.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨31, by decide⟩

def direct01364 : DirectRecord := (checkedDirect002.get ⟨32, by decide⟩).2
theorem direct01364_check : direct01364.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨32, by decide⟩

def direct01365 : DirectRecord := (checkedDirect002.get ⟨33, by decide⟩).2
theorem direct01365_check : direct01365.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨33, by decide⟩

def direct01366 : DirectRecord := (checkedDirect002.get ⟨34, by decide⟩).2
theorem direct01366_check : direct01366.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨34, by decide⟩

def direct01369 : DirectRecord := (checkedDirect002.get ⟨35, by decide⟩).2
theorem direct01369_check : direct01369.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨35, by decide⟩

def direct01371 : DirectRecord := (checkedDirect002.get ⟨36, by decide⟩).2
theorem direct01371_check : direct01371.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨36, by decide⟩

def direct01373 : DirectRecord := (checkedDirect002.get ⟨37, by decide⟩).2
theorem direct01373_check : direct01373.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨37, by decide⟩

def direct01374 : DirectRecord := (checkedDirect002.get ⟨38, by decide⟩).2
theorem direct01374_check : direct01374.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨38, by decide⟩

def direct01376 : DirectRecord := (checkedDirect002.get ⟨39, by decide⟩).2
theorem direct01376_check : direct01376.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨39, by decide⟩

def direct01378 : DirectRecord := (checkedDirect002.get ⟨40, by decide⟩).2
theorem direct01378_check : direct01378.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨40, by decide⟩

def direct01379 : DirectRecord := (checkedDirect002.get ⟨41, by decide⟩).2
theorem direct01379_check : direct01379.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨41, by decide⟩

def direct01380 : DirectRecord := (checkedDirect002.get ⟨42, by decide⟩).2
theorem direct01380_check : direct01380.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨42, by decide⟩

def direct01382 : DirectRecord := (checkedDirect002.get ⟨43, by decide⟩).2
theorem direct01382_check : direct01382.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨43, by decide⟩

def direct01384 : DirectRecord := (checkedDirect002.get ⟨44, by decide⟩).2
theorem direct01384_check : direct01384.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨44, by decide⟩

def direct01385 : DirectRecord := (checkedDirect002.get ⟨45, by decide⟩).2
theorem direct01385_check : direct01385.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨45, by decide⟩

def direct01387 : DirectRecord := (checkedDirect002.get ⟨46, by decide⟩).2
theorem direct01387_check : direct01387.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨46, by decide⟩

def direct01389 : DirectRecord := (checkedDirect002.get ⟨47, by decide⟩).2
theorem direct01389_check : direct01389.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨47, by decide⟩

def direct01390 : DirectRecord := (checkedDirect002.get ⟨48, by decide⟩).2
theorem direct01390_check : direct01390.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨48, by decide⟩

def direct01391 : DirectRecord := (checkedDirect002.get ⟨49, by decide⟩).2
theorem direct01391_check : direct01391.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨49, by decide⟩

def direct01393 : DirectRecord := (checkedDirect002.get ⟨50, by decide⟩).2
theorem direct01393_check : direct01393.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨50, by decide⟩

def direct01394 : DirectRecord := (checkedDirect002.get ⟨51, by decide⟩).2
theorem direct01394_check : direct01394.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨51, by decide⟩

def direct01395 : DirectRecord := (checkedDirect002.get ⟨52, by decide⟩).2
theorem direct01395_check : direct01395.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨52, by decide⟩

def direct01396 : DirectRecord := (checkedDirect002.get ⟨53, by decide⟩).2
theorem direct01396_check : direct01396.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨53, by decide⟩

def direct01397 : DirectRecord := (checkedDirect002.get ⟨54, by decide⟩).2
theorem direct01397_check : direct01397.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨54, by decide⟩

def direct01398 : DirectRecord := (checkedDirect002.get ⟨55, by decide⟩).2
theorem direct01398_check : direct01398.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨55, by decide⟩

def direct01399 : DirectRecord := (checkedDirect002.get ⟨56, by decide⟩).2
theorem direct01399_check : direct01399.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨56, by decide⟩

def direct01400 : DirectRecord := (checkedDirect002.get ⟨57, by decide⟩).2
theorem direct01400_check : direct01400.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨57, by decide⟩

def direct01401 : DirectRecord := (checkedDirect002.get ⟨58, by decide⟩).2
theorem direct01401_check : direct01401.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨58, by decide⟩

def direct01402 : DirectRecord := (checkedDirect002.get ⟨59, by decide⟩).2
theorem direct01402_check : direct01402.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨59, by decide⟩

def direct01403 : DirectRecord := (checkedDirect002.get ⟨60, by decide⟩).2
theorem direct01403_check : direct01403.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨60, by decide⟩

def direct01404 : DirectRecord := (checkedDirect002.get ⟨61, by decide⟩).2
theorem direct01404_check : direct01404.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨61, by decide⟩

def direct01405 : DirectRecord := (checkedDirect002.get ⟨62, by decide⟩).2
theorem direct01405_check : direct01405.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨62, by decide⟩

def direct01406 : DirectRecord := (checkedDirect002.get ⟨63, by decide⟩).2
theorem direct01406_check : direct01406.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨63, by decide⟩

def direct01408 : DirectRecord := (checkedDirect002.get ⟨64, by decide⟩).2
theorem direct01408_check : direct01408.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨64, by decide⟩

def direct01409 : DirectRecord := (checkedDirect002.get ⟨65, by decide⟩).2
theorem direct01409_check : direct01409.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨65, by decide⟩

def direct01410 : DirectRecord := (checkedDirect002.get ⟨66, by decide⟩).2
theorem direct01410_check : direct01410.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨66, by decide⟩

def direct01412 : DirectRecord := (checkedDirect002.get ⟨67, by decide⟩).2
theorem direct01412_check : direct01412.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨67, by decide⟩

def direct01413 : DirectRecord := (checkedDirect002.get ⟨68, by decide⟩).2
theorem direct01413_check : direct01413.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨68, by decide⟩

def direct01414 : DirectRecord := (checkedDirect002.get ⟨69, by decide⟩).2
theorem direct01414_check : direct01414.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨69, by decide⟩

def direct01416 : DirectRecord := (checkedDirect002.get ⟨70, by decide⟩).2
theorem direct01416_check : direct01416.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨70, by decide⟩

def direct01417 : DirectRecord := (checkedDirect002.get ⟨71, by decide⟩).2
theorem direct01417_check : direct01417.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨71, by decide⟩

def direct01418 : DirectRecord := (checkedDirect002.get ⟨72, by decide⟩).2
theorem direct01418_check : direct01418.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨72, by decide⟩

def direct01419 : DirectRecord := (checkedDirect002.get ⟨73, by decide⟩).2
theorem direct01419_check : direct01419.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨73, by decide⟩

def direct01420 : DirectRecord := (checkedDirect002.get ⟨74, by decide⟩).2
theorem direct01420_check : direct01420.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨74, by decide⟩

def direct01421 : DirectRecord := (checkedDirect002.get ⟨75, by decide⟩).2
theorem direct01421_check : direct01421.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨75, by decide⟩

def direct01422 : DirectRecord := (checkedDirect002.get ⟨76, by decide⟩).2
theorem direct01422_check : direct01422.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨76, by decide⟩

def direct01423 : DirectRecord := (checkedDirect002.get ⟨77, by decide⟩).2
theorem direct01423_check : direct01423.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨77, by decide⟩

def direct01424 : DirectRecord := (checkedDirect002.get ⟨78, by decide⟩).2
theorem direct01424_check : direct01424.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨78, by decide⟩

def direct01425 : DirectRecord := (checkedDirect002.get ⟨79, by decide⟩).2
theorem direct01425_check : direct01425.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨79, by decide⟩

def direct01426 : DirectRecord := (checkedDirect002.get ⟨80, by decide⟩).2
theorem direct01426_check : direct01426.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨80, by decide⟩

def direct01427 : DirectRecord := (checkedDirect002.get ⟨81, by decide⟩).2
theorem direct01427_check : direct01427.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨81, by decide⟩

def direct01428 : DirectRecord := (checkedDirect002.get ⟨82, by decide⟩).2
theorem direct01428_check : direct01428.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨82, by decide⟩

def direct01429 : DirectRecord := (checkedDirect002.get ⟨83, by decide⟩).2
theorem direct01429_check : direct01429.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨83, by decide⟩

def direct01430 : DirectRecord := (checkedDirect002.get ⟨84, by decide⟩).2
theorem direct01430_check : direct01430.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨84, by decide⟩

def direct01431 : DirectRecord := (checkedDirect002.get ⟨85, by decide⟩).2
theorem direct01431_check : direct01431.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨85, by decide⟩

def direct01432 : DirectRecord := (checkedDirect002.get ⟨86, by decide⟩).2
theorem direct01432_check : direct01432.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨86, by decide⟩

def direct01433 : DirectRecord := (checkedDirect002.get ⟨87, by decide⟩).2
theorem direct01433_check : direct01433.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨87, by decide⟩

def direct01434 : DirectRecord := (checkedDirect002.get ⟨88, by decide⟩).2
theorem direct01434_check : direct01434.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨88, by decide⟩

def direct01435 : DirectRecord := (checkedDirect002.get ⟨89, by decide⟩).2
theorem direct01435_check : direct01435.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨89, by decide⟩

def direct01436 : DirectRecord := (checkedDirect002.get ⟨90, by decide⟩).2
theorem direct01436_check : direct01436.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨90, by decide⟩

def direct01438 : DirectRecord := (checkedDirect002.get ⟨91, by decide⟩).2
theorem direct01438_check : direct01438.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨91, by decide⟩

def direct01440 : DirectRecord := (checkedDirect002.get ⟨92, by decide⟩).2
theorem direct01440_check : direct01440.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨92, by decide⟩

def direct01441 : DirectRecord := (checkedDirect002.get ⟨93, by decide⟩).2
theorem direct01441_check : direct01441.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨93, by decide⟩

def direct01442 : DirectRecord := (checkedDirect002.get ⟨94, by decide⟩).2
theorem direct01442_check : direct01442.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨94, by decide⟩

def direct01443 : DirectRecord := (checkedDirect002.get ⟨95, by decide⟩).2
theorem direct01443_check : direct01443.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨95, by decide⟩

def direct01444 : DirectRecord := (checkedDirect002.get ⟨96, by decide⟩).2
theorem direct01444_check : direct01444.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨96, by decide⟩

def direct01445 : DirectRecord := (checkedDirect002.get ⟨97, by decide⟩).2
theorem direct01445_check : direct01445.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨97, by decide⟩

def direct01446 : DirectRecord := (checkedDirect002.get ⟨98, by decide⟩).2
theorem direct01446_check : direct01446.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨98, by decide⟩

def direct01447 : DirectRecord := (checkedDirect002.get ⟨99, by decide⟩).2
theorem direct01447_check : direct01447.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨99, by decide⟩

def direct01448 : DirectRecord := (checkedDirect002.get ⟨100, by decide⟩).2
theorem direct01448_check : direct01448.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨100, by decide⟩

def direct01449 : DirectRecord := (checkedDirect002.get ⟨101, by decide⟩).2
theorem direct01449_check : direct01449.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨101, by decide⟩

def direct01450 : DirectRecord := (checkedDirect002.get ⟨102, by decide⟩).2
theorem direct01450_check : direct01450.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨102, by decide⟩

def direct01451 : DirectRecord := (checkedDirect002.get ⟨103, by decide⟩).2
theorem direct01451_check : direct01451.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨103, by decide⟩

def direct01452 : DirectRecord := (checkedDirect002.get ⟨104, by decide⟩).2
theorem direct01452_check : direct01452.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨104, by decide⟩

def direct01453 : DirectRecord := (checkedDirect002.get ⟨105, by decide⟩).2
theorem direct01453_check : direct01453.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨105, by decide⟩

def direct01454 : DirectRecord := (checkedDirect002.get ⟨106, by decide⟩).2
theorem direct01454_check : direct01454.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨106, by decide⟩

def direct01455 : DirectRecord := (checkedDirect002.get ⟨107, by decide⟩).2
theorem direct01455_check : direct01455.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨107, by decide⟩

def direct01456 : DirectRecord := (checkedDirect002.get ⟨108, by decide⟩).2
theorem direct01456_check : direct01456.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨108, by decide⟩

def direct01459 : DirectRecord := (checkedDirect002.get ⟨109, by decide⟩).2
theorem direct01459_check : direct01459.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨109, by decide⟩

def direct01461 : DirectRecord := (checkedDirect002.get ⟨110, by decide⟩).2
theorem direct01461_check : direct01461.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨110, by decide⟩

def direct01462 : DirectRecord := (checkedDirect002.get ⟨111, by decide⟩).2
theorem direct01462_check : direct01462.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨111, by decide⟩

def direct01463 : DirectRecord := (checkedDirect002.get ⟨112, by decide⟩).2
theorem direct01463_check : direct01463.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨112, by decide⟩

def direct01467 : DirectRecord := (checkedDirect002.get ⟨113, by decide⟩).2
theorem direct01467_check : direct01467.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨113, by decide⟩

def direct01468 : DirectRecord := (checkedDirect002.get ⟨114, by decide⟩).2
theorem direct01468_check : direct01468.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨114, by decide⟩

def direct01471 : DirectRecord := (checkedDirect002.get ⟨115, by decide⟩).2
theorem direct01471_check : direct01471.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨115, by decide⟩

def direct01473 : DirectRecord := (checkedDirect002.get ⟨116, by decide⟩).2
theorem direct01473_check : direct01473.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨116, by decide⟩

def direct01474 : DirectRecord := (checkedDirect002.get ⟨117, by decide⟩).2
theorem direct01474_check : direct01474.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨117, by decide⟩

def direct01475 : DirectRecord := (checkedDirect002.get ⟨118, by decide⟩).2
theorem direct01475_check : direct01475.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨118, by decide⟩

def direct01476 : DirectRecord := (checkedDirect002.get ⟨119, by decide⟩).2
theorem direct01476_check : direct01476.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨119, by decide⟩

def direct01477 : DirectRecord := (checkedDirect002.get ⟨120, by decide⟩).2
theorem direct01477_check : direct01477.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨120, by decide⟩

def direct01478 : DirectRecord := (checkedDirect002.get ⟨121, by decide⟩).2
theorem direct01478_check : direct01478.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨121, by decide⟩

def direct01481 : DirectRecord := (checkedDirect002.get ⟨122, by decide⟩).2
theorem direct01481_check : direct01481.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨122, by decide⟩

def direct01482 : DirectRecord := (checkedDirect002.get ⟨123, by decide⟩).2
theorem direct01482_check : direct01482.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨123, by decide⟩

def direct01484 : DirectRecord := (checkedDirect002.get ⟨124, by decide⟩).2
theorem direct01484_check : direct01484.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨124, by decide⟩

def direct01485 : DirectRecord := (checkedDirect002.get ⟨125, by decide⟩).2
theorem direct01485_check : direct01485.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨125, by decide⟩

def direct01487 : DirectRecord := (checkedDirect002.get ⟨126, by decide⟩).2
theorem direct01487_check : direct01487.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨126, by decide⟩

def direct01488 : DirectRecord := (checkedDirect002.get ⟨127, by decide⟩).2
theorem direct01488_check : direct01488.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨127, by decide⟩

def direct01489 : DirectRecord := (checkedDirect002.get ⟨128, by decide⟩).2
theorem direct01489_check : direct01489.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨128, by decide⟩

def direct01490 : DirectRecord := (checkedDirect002.get ⟨129, by decide⟩).2
theorem direct01490_check : direct01490.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨129, by decide⟩

def direct01491 : DirectRecord := (checkedDirect002.get ⟨130, by decide⟩).2
theorem direct01491_check : direct01491.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨130, by decide⟩

def direct01492 : DirectRecord := (checkedDirect002.get ⟨131, by decide⟩).2
theorem direct01492_check : direct01492.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨131, by decide⟩

def direct01493 : DirectRecord := (checkedDirect002.get ⟨132, by decide⟩).2
theorem direct01493_check : direct01493.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨132, by decide⟩

def direct01494 : DirectRecord := (checkedDirect002.get ⟨133, by decide⟩).2
theorem direct01494_check : direct01494.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨133, by decide⟩

def direct01495 : DirectRecord := (checkedDirect002.get ⟨134, by decide⟩).2
theorem direct01495_check : direct01495.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨134, by decide⟩

def direct01496 : DirectRecord := (checkedDirect002.get ⟨135, by decide⟩).2
theorem direct01496_check : direct01496.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨135, by decide⟩

def direct01497 : DirectRecord := (checkedDirect002.get ⟨136, by decide⟩).2
theorem direct01497_check : direct01497.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨136, by decide⟩

def direct01499 : DirectRecord := (checkedDirect002.get ⟨137, by decide⟩).2
theorem direct01499_check : direct01499.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨137, by decide⟩

def direct01501 : DirectRecord := (checkedDirect002.get ⟨138, by decide⟩).2
theorem direct01501_check : direct01501.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨138, by decide⟩

def direct01502 : DirectRecord := (checkedDirect002.get ⟨139, by decide⟩).2
theorem direct01502_check : direct01502.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨139, by decide⟩

def direct01503 : DirectRecord := (checkedDirect002.get ⟨140, by decide⟩).2
theorem direct01503_check : direct01503.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨140, by decide⟩

def direct01504 : DirectRecord := (checkedDirect002.get ⟨141, by decide⟩).2
theorem direct01504_check : direct01504.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨141, by decide⟩

def direct01505 : DirectRecord := (checkedDirect002.get ⟨142, by decide⟩).2
theorem direct01505_check : direct01505.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨142, by decide⟩

def direct01506 : DirectRecord := (checkedDirect002.get ⟨143, by decide⟩).2
theorem direct01506_check : direct01506.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨143, by decide⟩

def direct01507 : DirectRecord := (checkedDirect002.get ⟨144, by decide⟩).2
theorem direct01507_check : direct01507.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨144, by decide⟩

def direct01508 : DirectRecord := (checkedDirect002.get ⟨145, by decide⟩).2
theorem direct01508_check : direct01508.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨145, by decide⟩

def direct01509 : DirectRecord := (checkedDirect002.get ⟨146, by decide⟩).2
theorem direct01509_check : direct01509.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨146, by decide⟩

def direct01512 : DirectRecord := (checkedDirect002.get ⟨147, by decide⟩).2
theorem direct01512_check : direct01512.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨147, by decide⟩

def direct01513 : DirectRecord := (checkedDirect002.get ⟨148, by decide⟩).2
theorem direct01513_check : direct01513.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨148, by decide⟩

def direct01514 : DirectRecord := (checkedDirect002.get ⟨149, by decide⟩).2
theorem direct01514_check : direct01514.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨149, by decide⟩

def direct01516 : DirectRecord := (checkedDirect002.get ⟨150, by decide⟩).2
theorem direct01516_check : direct01516.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨150, by decide⟩

def direct01517 : DirectRecord := (checkedDirect002.get ⟨151, by decide⟩).2
theorem direct01517_check : direct01517.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨151, by decide⟩

def direct01519 : DirectRecord := (checkedDirect002.get ⟨152, by decide⟩).2
theorem direct01519_check : direct01519.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨152, by decide⟩

def direct01520 : DirectRecord := (checkedDirect002.get ⟨153, by decide⟩).2
theorem direct01520_check : direct01520.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨153, by decide⟩

def direct01522 : DirectRecord := (checkedDirect002.get ⟨154, by decide⟩).2
theorem direct01522_check : direct01522.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨154, by decide⟩

def direct01523 : DirectRecord := (checkedDirect002.get ⟨155, by decide⟩).2
theorem direct01523_check : direct01523.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨155, by decide⟩

def direct01524 : DirectRecord := (checkedDirect002.get ⟨156, by decide⟩).2
theorem direct01524_check : direct01524.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨156, by decide⟩

def direct01526 : DirectRecord := (checkedDirect002.get ⟨157, by decide⟩).2
theorem direct01526_check : direct01526.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨157, by decide⟩

def direct01527 : DirectRecord := (checkedDirect002.get ⟨158, by decide⟩).2
theorem direct01527_check : direct01527.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨158, by decide⟩

def direct01529 : DirectRecord := (checkedDirect002.get ⟨159, by decide⟩).2
theorem direct01529_check : direct01529.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨159, by decide⟩

def direct01530 : DirectRecord := (checkedDirect002.get ⟨160, by decide⟩).2
theorem direct01530_check : direct01530.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨160, by decide⟩

def direct01531 : DirectRecord := (checkedDirect002.get ⟨161, by decide⟩).2
theorem direct01531_check : direct01531.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨161, by decide⟩

def direct01532 : DirectRecord := (checkedDirect002.get ⟨162, by decide⟩).2
theorem direct01532_check : direct01532.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨162, by decide⟩

def direct01533 : DirectRecord := (checkedDirect002.get ⟨163, by decide⟩).2
theorem direct01533_check : direct01533.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨163, by decide⟩

def direct01535 : DirectRecord := (checkedDirect002.get ⟨164, by decide⟩).2
theorem direct01535_check : direct01535.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨164, by decide⟩

def direct01536 : DirectRecord := (checkedDirect002.get ⟨165, by decide⟩).2
theorem direct01536_check : direct01536.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨165, by decide⟩

def direct01538 : DirectRecord := (checkedDirect002.get ⟨166, by decide⟩).2
theorem direct01538_check : direct01538.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨166, by decide⟩

def direct01539 : DirectRecord := (checkedDirect002.get ⟨167, by decide⟩).2
theorem direct01539_check : direct01539.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨167, by decide⟩

def direct01541 : DirectRecord := (checkedDirect002.get ⟨168, by decide⟩).2
theorem direct01541_check : direct01541.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨168, by decide⟩

def direct01542 : DirectRecord := (checkedDirect002.get ⟨169, by decide⟩).2
theorem direct01542_check : direct01542.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨169, by decide⟩

def direct01543 : DirectRecord := (checkedDirect002.get ⟨170, by decide⟩).2
theorem direct01543_check : direct01543.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨170, by decide⟩

def direct01544 : DirectRecord := (checkedDirect002.get ⟨171, by decide⟩).2
theorem direct01544_check : direct01544.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨171, by decide⟩

def direct01546 : DirectRecord := (checkedDirect002.get ⟨172, by decide⟩).2
theorem direct01546_check : direct01546.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨172, by decide⟩

def direct01547 : DirectRecord := (checkedDirect002.get ⟨173, by decide⟩).2
theorem direct01547_check : direct01547.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨173, by decide⟩

def direct01548 : DirectRecord := (checkedDirect002.get ⟨174, by decide⟩).2
theorem direct01548_check : direct01548.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨174, by decide⟩

def direct01549 : DirectRecord := (checkedDirect002.get ⟨175, by decide⟩).2
theorem direct01549_check : direct01549.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨175, by decide⟩

def direct01550 : DirectRecord := (checkedDirect002.get ⟨176, by decide⟩).2
theorem direct01550_check : direct01550.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨176, by decide⟩

def direct01551 : DirectRecord := (checkedDirect002.get ⟨177, by decide⟩).2
theorem direct01551_check : direct01551.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨177, by decide⟩

def direct01552 : DirectRecord := (checkedDirect002.get ⟨178, by decide⟩).2
theorem direct01552_check : direct01552.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨178, by decide⟩

def direct01553 : DirectRecord := (checkedDirect002.get ⟨179, by decide⟩).2
theorem direct01553_check : direct01553.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨179, by decide⟩

def direct01554 : DirectRecord := (checkedDirect002.get ⟨180, by decide⟩).2
theorem direct01554_check : direct01554.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨180, by decide⟩

def direct01556 : DirectRecord := (checkedDirect002.get ⟨181, by decide⟩).2
theorem direct01556_check : direct01556.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨181, by decide⟩

def direct01557 : DirectRecord := (checkedDirect002.get ⟨182, by decide⟩).2
theorem direct01557_check : direct01557.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨182, by decide⟩

def direct01558 : DirectRecord := (checkedDirect002.get ⟨183, by decide⟩).2
theorem direct01558_check : direct01558.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨183, by decide⟩

def direct01559 : DirectRecord := (checkedDirect002.get ⟨184, by decide⟩).2
theorem direct01559_check : direct01559.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨184, by decide⟩

def direct01560 : DirectRecord := (checkedDirect002.get ⟨185, by decide⟩).2
theorem direct01560_check : direct01560.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨185, by decide⟩

def direct01561 : DirectRecord := (checkedDirect002.get ⟨186, by decide⟩).2
theorem direct01561_check : direct01561.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨186, by decide⟩

def direct01563 : DirectRecord := (checkedDirect002.get ⟨187, by decide⟩).2
theorem direct01563_check : direct01563.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨187, by decide⟩

def direct01564 : DirectRecord := (checkedDirect002.get ⟨188, by decide⟩).2
theorem direct01564_check : direct01564.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨188, by decide⟩

def direct01565 : DirectRecord := (checkedDirect002.get ⟨189, by decide⟩).2
theorem direct01565_check : direct01565.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨189, by decide⟩

def direct01566 : DirectRecord := (checkedDirect002.get ⟨190, by decide⟩).2
theorem direct01566_check : direct01566.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨190, by decide⟩

def direct01568 : DirectRecord := (checkedDirect002.get ⟨191, by decide⟩).2
theorem direct01568_check : direct01568.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨191, by decide⟩

def direct01569 : DirectRecord := (checkedDirect002.get ⟨192, by decide⟩).2
theorem direct01569_check : direct01569.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨192, by decide⟩

def direct01571 : DirectRecord := (checkedDirect002.get ⟨193, by decide⟩).2
theorem direct01571_check : direct01571.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨193, by decide⟩

def direct01572 : DirectRecord := (checkedDirect002.get ⟨194, by decide⟩).2
theorem direct01572_check : direct01572.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨194, by decide⟩

def direct01573 : DirectRecord := (checkedDirect002.get ⟨195, by decide⟩).2
theorem direct01573_check : direct01573.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨195, by decide⟩

def direct01574 : DirectRecord := (checkedDirect002.get ⟨196, by decide⟩).2
theorem direct01574_check : direct01574.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨196, by decide⟩

def direct01575 : DirectRecord := (checkedDirect002.get ⟨197, by decide⟩).2
theorem direct01575_check : direct01575.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨197, by decide⟩

def direct01577 : DirectRecord := (checkedDirect002.get ⟨198, by decide⟩).2
theorem direct01577_check : direct01577.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨198, by decide⟩

def direct01578 : DirectRecord := (checkedDirect002.get ⟨199, by decide⟩).2
theorem direct01578_check : direct01578.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨199, by decide⟩

def direct01580 : DirectRecord := (checkedDirect002.get ⟨200, by decide⟩).2
theorem direct01580_check : direct01580.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨200, by decide⟩

def direct01581 : DirectRecord := (checkedDirect002.get ⟨201, by decide⟩).2
theorem direct01581_check : direct01581.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨201, by decide⟩

def direct01583 : DirectRecord := (checkedDirect002.get ⟨202, by decide⟩).2
theorem direct01583_check : direct01583.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨202, by decide⟩

def direct01585 : DirectRecord := (checkedDirect002.get ⟨203, by decide⟩).2
theorem direct01585_check : direct01585.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨203, by decide⟩

def direct01586 : DirectRecord := (checkedDirect002.get ⟨204, by decide⟩).2
theorem direct01586_check : direct01586.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨204, by decide⟩

def direct01587 : DirectRecord := (checkedDirect002.get ⟨205, by decide⟩).2
theorem direct01587_check : direct01587.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨205, by decide⟩

def direct01588 : DirectRecord := (checkedDirect002.get ⟨206, by decide⟩).2
theorem direct01588_check : direct01588.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨206, by decide⟩

def direct01589 : DirectRecord := (checkedDirect002.get ⟨207, by decide⟩).2
theorem direct01589_check : direct01589.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨207, by decide⟩

def direct01590 : DirectRecord := (checkedDirect002.get ⟨208, by decide⟩).2
theorem direct01590_check : direct01590.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨208, by decide⟩

def direct01592 : DirectRecord := (checkedDirect002.get ⟨209, by decide⟩).2
theorem direct01592_check : direct01592.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨209, by decide⟩

def direct01593 : DirectRecord := (checkedDirect002.get ⟨210, by decide⟩).2
theorem direct01593_check : direct01593.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨210, by decide⟩

def direct01594 : DirectRecord := (checkedDirect002.get ⟨211, by decide⟩).2
theorem direct01594_check : direct01594.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨211, by decide⟩

def direct01595 : DirectRecord := (checkedDirect002.get ⟨212, by decide⟩).2
theorem direct01595_check : direct01595.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨212, by decide⟩

def direct01597 : DirectRecord := (checkedDirect002.get ⟨213, by decide⟩).2
theorem direct01597_check : direct01597.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨213, by decide⟩

def direct01598 : DirectRecord := (checkedDirect002.get ⟨214, by decide⟩).2
theorem direct01598_check : direct01598.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨214, by decide⟩

def direct01599 : DirectRecord := (checkedDirect002.get ⟨215, by decide⟩).2
theorem direct01599_check : direct01599.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨215, by decide⟩

def direct01600 : DirectRecord := (checkedDirect002.get ⟨216, by decide⟩).2
theorem direct01600_check : direct01600.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨216, by decide⟩

def direct01601 : DirectRecord := (checkedDirect002.get ⟨217, by decide⟩).2
theorem direct01601_check : direct01601.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨217, by decide⟩

def direct01602 : DirectRecord := (checkedDirect002.get ⟨218, by decide⟩).2
theorem direct01602_check : direct01602.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨218, by decide⟩

def direct01603 : DirectRecord := (checkedDirect002.get ⟨219, by decide⟩).2
theorem direct01603_check : direct01603.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨219, by decide⟩

def direct01604 : DirectRecord := (checkedDirect002.get ⟨220, by decide⟩).2
theorem direct01604_check : direct01604.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨220, by decide⟩

def direct01605 : DirectRecord := (checkedDirect002.get ⟨221, by decide⟩).2
theorem direct01605_check : direct01605.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨221, by decide⟩

def direct01607 : DirectRecord := (checkedDirect002.get ⟨222, by decide⟩).2
theorem direct01607_check : direct01607.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨222, by decide⟩

def direct01609 : DirectRecord := (checkedDirect002.get ⟨223, by decide⟩).2
theorem direct01609_check : direct01609.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨223, by decide⟩

def direct01610 : DirectRecord := (checkedDirect002.get ⟨224, by decide⟩).2
theorem direct01610_check : direct01610.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨224, by decide⟩

def direct01611 : DirectRecord := (checkedDirect002.get ⟨225, by decide⟩).2
theorem direct01611_check : direct01611.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨225, by decide⟩

def direct01612 : DirectRecord := (checkedDirect002.get ⟨226, by decide⟩).2
theorem direct01612_check : direct01612.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨226, by decide⟩

def direct01613 : DirectRecord := (checkedDirect002.get ⟨227, by decide⟩).2
theorem direct01613_check : direct01613.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨227, by decide⟩

def direct01615 : DirectRecord := (checkedDirect002.get ⟨228, by decide⟩).2
theorem direct01615_check : direct01615.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨228, by decide⟩

def direct01616 : DirectRecord := (checkedDirect002.get ⟨229, by decide⟩).2
theorem direct01616_check : direct01616.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨229, by decide⟩

def direct01618 : DirectRecord := (checkedDirect002.get ⟨230, by decide⟩).2
theorem direct01618_check : direct01618.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨230, by decide⟩

def direct01619 : DirectRecord := (checkedDirect002.get ⟨231, by decide⟩).2
theorem direct01619_check : direct01619.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨231, by decide⟩

def direct01620 : DirectRecord := (checkedDirect002.get ⟨232, by decide⟩).2
theorem direct01620_check : direct01620.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨232, by decide⟩

def direct01621 : DirectRecord := (checkedDirect002.get ⟨233, by decide⟩).2
theorem direct01621_check : direct01621.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨233, by decide⟩

def direct01622 : DirectRecord := (checkedDirect002.get ⟨234, by decide⟩).2
theorem direct01622_check : direct01622.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨234, by decide⟩

def direct01623 : DirectRecord := (checkedDirect002.get ⟨235, by decide⟩).2
theorem direct01623_check : direct01623.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨235, by decide⟩

def direct01624 : DirectRecord := (checkedDirect002.get ⟨236, by decide⟩).2
theorem direct01624_check : direct01624.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨236, by decide⟩

def direct01626 : DirectRecord := (checkedDirect002.get ⟨237, by decide⟩).2
theorem direct01626_check : direct01626.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨237, by decide⟩

def direct01627 : DirectRecord := (checkedDirect002.get ⟨238, by decide⟩).2
theorem direct01627_check : direct01627.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨238, by decide⟩

def direct01628 : DirectRecord := (checkedDirect002.get ⟨239, by decide⟩).2
theorem direct01628_check : direct01628.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨239, by decide⟩

def direct01629 : DirectRecord := (checkedDirect002.get ⟨240, by decide⟩).2
theorem direct01629_check : direct01629.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨240, by decide⟩

def direct01631 : DirectRecord := (checkedDirect002.get ⟨241, by decide⟩).2
theorem direct01631_check : direct01631.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨241, by decide⟩

def direct01632 : DirectRecord := (checkedDirect002.get ⟨242, by decide⟩).2
theorem direct01632_check : direct01632.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨242, by decide⟩

def direct01633 : DirectRecord := (checkedDirect002.get ⟨243, by decide⟩).2
theorem direct01633_check : direct01633.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨243, by decide⟩

def direct01634 : DirectRecord := (checkedDirect002.get ⟨244, by decide⟩).2
theorem direct01634_check : direct01634.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨244, by decide⟩

def direct01635 : DirectRecord := (checkedDirect002.get ⟨245, by decide⟩).2
theorem direct01635_check : direct01635.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨245, by decide⟩

def direct01636 : DirectRecord := (checkedDirect002.get ⟨246, by decide⟩).2
theorem direct01636_check : direct01636.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨246, by decide⟩

def direct01637 : DirectRecord := (checkedDirect002.get ⟨247, by decide⟩).2
theorem direct01637_check : direct01637.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨247, by decide⟩

def direct01639 : DirectRecord := (checkedDirect002.get ⟨248, by decide⟩).2
theorem direct01639_check : direct01639.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨248, by decide⟩

def direct01640 : DirectRecord := (checkedDirect002.get ⟨249, by decide⟩).2
theorem direct01640_check : direct01640.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨249, by decide⟩

def direct01641 : DirectRecord := (checkedDirect002.get ⟨250, by decide⟩).2
theorem direct01641_check : direct01641.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨250, by decide⟩

def direct01642 : DirectRecord := (checkedDirect002.get ⟨251, by decide⟩).2
theorem direct01642_check : direct01642.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨251, by decide⟩

def direct01643 : DirectRecord := (checkedDirect002.get ⟨252, by decide⟩).2
theorem direct01643_check : direct01643.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨252, by decide⟩

def direct01644 : DirectRecord := (checkedDirect002.get ⟨253, by decide⟩).2
theorem direct01644_check : direct01644.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨253, by decide⟩

def direct01645 : DirectRecord := (checkedDirect002.get ⟨254, by decide⟩).2
theorem direct01645_check : direct01645.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨254, by decide⟩

def direct01646 : DirectRecord := (checkedDirect002.get ⟨255, by decide⟩).2
theorem direct01646_check : direct01646.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨255, by decide⟩

def direct01647 : DirectRecord := (checkedDirect002.get ⟨256, by decide⟩).2
theorem direct01647_check : direct01647.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨256, by decide⟩

def direct01648 : DirectRecord := (checkedDirect002.get ⟨257, by decide⟩).2
theorem direct01648_check : direct01648.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨257, by decide⟩

def direct01649 : DirectRecord := (checkedDirect002.get ⟨258, by decide⟩).2
theorem direct01649_check : direct01649.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨258, by decide⟩

def direct01651 : DirectRecord := (checkedDirect002.get ⟨259, by decide⟩).2
theorem direct01651_check : direct01651.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨259, by decide⟩

def direct01652 : DirectRecord := (checkedDirect002.get ⟨260, by decide⟩).2
theorem direct01652_check : direct01652.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨260, by decide⟩

def direct01654 : DirectRecord := (checkedDirect002.get ⟨261, by decide⟩).2
theorem direct01654_check : direct01654.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨261, by decide⟩

def direct01655 : DirectRecord := (checkedDirect002.get ⟨262, by decide⟩).2
theorem direct01655_check : direct01655.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨262, by decide⟩

def direct01656 : DirectRecord := (checkedDirect002.get ⟨263, by decide⟩).2
theorem direct01656_check : direct01656.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨263, by decide⟩

def direct01657 : DirectRecord := (checkedDirect002.get ⟨264, by decide⟩).2
theorem direct01657_check : direct01657.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨264, by decide⟩

def direct01659 : DirectRecord := (checkedDirect002.get ⟨265, by decide⟩).2
theorem direct01659_check : direct01659.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨265, by decide⟩

def direct01661 : DirectRecord := (checkedDirect002.get ⟨266, by decide⟩).2
theorem direct01661_check : direct01661.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨266, by decide⟩

def direct01662 : DirectRecord := (checkedDirect002.get ⟨267, by decide⟩).2
theorem direct01662_check : direct01662.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨267, by decide⟩

def direct01663 : DirectRecord := (checkedDirect002.get ⟨268, by decide⟩).2
theorem direct01663_check : direct01663.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨268, by decide⟩

def direct01664 : DirectRecord := (checkedDirect002.get ⟨269, by decide⟩).2
theorem direct01664_check : direct01664.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨269, by decide⟩

def direct01665 : DirectRecord := (checkedDirect002.get ⟨270, by decide⟩).2
theorem direct01665_check : direct01665.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨270, by decide⟩

def direct01667 : DirectRecord := (checkedDirect002.get ⟨271, by decide⟩).2
theorem direct01667_check : direct01667.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨271, by decide⟩

def direct01668 : DirectRecord := (checkedDirect002.get ⟨272, by decide⟩).2
theorem direct01668_check : direct01668.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨272, by decide⟩

def direct01669 : DirectRecord := (checkedDirect002.get ⟨273, by decide⟩).2
theorem direct01669_check : direct01669.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨273, by decide⟩

def direct01670 : DirectRecord := (checkedDirect002.get ⟨274, by decide⟩).2
theorem direct01670_check : direct01670.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨274, by decide⟩

def direct01671 : DirectRecord := (checkedDirect002.get ⟨275, by decide⟩).2
theorem direct01671_check : direct01671.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨275, by decide⟩

def direct01672 : DirectRecord := (checkedDirect002.get ⟨276, by decide⟩).2
theorem direct01672_check : direct01672.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨276, by decide⟩

def direct01674 : DirectRecord := (checkedDirect002.get ⟨277, by decide⟩).2
theorem direct01674_check : direct01674.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨277, by decide⟩

def direct01675 : DirectRecord := (checkedDirect002.get ⟨278, by decide⟩).2
theorem direct01675_check : direct01675.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨278, by decide⟩

def direct01677 : DirectRecord := (checkedDirect002.get ⟨279, by decide⟩).2
theorem direct01677_check : direct01677.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨279, by decide⟩

def direct01678 : DirectRecord := (checkedDirect002.get ⟨280, by decide⟩).2
theorem direct01678_check : direct01678.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨280, by decide⟩

def direct01679 : DirectRecord := (checkedDirect002.get ⟨281, by decide⟩).2
theorem direct01679_check : direct01679.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨281, by decide⟩

def direct01680 : DirectRecord := (checkedDirect002.get ⟨282, by decide⟩).2
theorem direct01680_check : direct01680.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨282, by decide⟩

def direct01682 : DirectRecord := (checkedDirect002.get ⟨283, by decide⟩).2
theorem direct01682_check : direct01682.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨283, by decide⟩

def direct01683 : DirectRecord := (checkedDirect002.get ⟨284, by decide⟩).2
theorem direct01683_check : direct01683.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨284, by decide⟩

def direct01685 : DirectRecord := (checkedDirect002.get ⟨285, by decide⟩).2
theorem direct01685_check : direct01685.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨285, by decide⟩

def direct01686 : DirectRecord := (checkedDirect002.get ⟨286, by decide⟩).2
theorem direct01686_check : direct01686.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨286, by decide⟩

def direct01688 : DirectRecord := (checkedDirect002.get ⟨287, by decide⟩).2
theorem direct01688_check : direct01688.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨287, by decide⟩

def direct01689 : DirectRecord := (checkedDirect002.get ⟨288, by decide⟩).2
theorem direct01689_check : direct01689.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨288, by decide⟩

def direct01690 : DirectRecord := (checkedDirect002.get ⟨289, by decide⟩).2
theorem direct01690_check : direct01690.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨289, by decide⟩

def direct01692 : DirectRecord := (checkedDirect002.get ⟨290, by decide⟩).2
theorem direct01692_check : direct01692.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨290, by decide⟩

def direct01693 : DirectRecord := (checkedDirect002.get ⟨291, by decide⟩).2
theorem direct01693_check : direct01693.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨291, by decide⟩

def direct01695 : DirectRecord := (checkedDirect002.get ⟨292, by decide⟩).2
theorem direct01695_check : direct01695.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨292, by decide⟩

def direct01697 : DirectRecord := (checkedDirect002.get ⟨293, by decide⟩).2
theorem direct01697_check : direct01697.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨293, by decide⟩

def direct01698 : DirectRecord := (checkedDirect002.get ⟨294, by decide⟩).2
theorem direct01698_check : direct01698.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨294, by decide⟩

def direct01699 : DirectRecord := (checkedDirect002.get ⟨295, by decide⟩).2
theorem direct01699_check : direct01699.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨295, by decide⟩

def direct01700 : DirectRecord := (checkedDirect002.get ⟨296, by decide⟩).2
theorem direct01700_check : direct01700.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨296, by decide⟩

def direct01701 : DirectRecord := (checkedDirect002.get ⟨297, by decide⟩).2
theorem direct01701_check : direct01701.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨297, by decide⟩

def direct01708 : DirectRecord := (checkedDirect002.get ⟨298, by decide⟩).2
theorem direct01708_check : direct01708.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨298, by decide⟩

def direct01709 : DirectRecord := (checkedDirect002.get ⟨299, by decide⟩).2
theorem direct01709_check : direct01709.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨299, by decide⟩

def direct01711 : DirectRecord := (checkedDirect002.get ⟨300, by decide⟩).2
theorem direct01711_check : direct01711.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨300, by decide⟩

def direct01712 : DirectRecord := (checkedDirect002.get ⟨301, by decide⟩).2
theorem direct01712_check : direct01712.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨301, by decide⟩

def direct01714 : DirectRecord := (checkedDirect002.get ⟨302, by decide⟩).2
theorem direct01714_check : direct01714.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨302, by decide⟩

def direct01715 : DirectRecord := (checkedDirect002.get ⟨303, by decide⟩).2
theorem direct01715_check : direct01715.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨303, by decide⟩

def direct01716 : DirectRecord := (checkedDirect002.get ⟨304, by decide⟩).2
theorem direct01716_check : direct01716.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨304, by decide⟩

def direct01717 : DirectRecord := (checkedDirect002.get ⟨305, by decide⟩).2
theorem direct01717_check : direct01717.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨305, by decide⟩

def direct01718 : DirectRecord := (checkedDirect002.get ⟨306, by decide⟩).2
theorem direct01718_check : direct01718.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨306, by decide⟩

def direct01720 : DirectRecord := (checkedDirect002.get ⟨307, by decide⟩).2
theorem direct01720_check : direct01720.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨307, by decide⟩

def direct01721 : DirectRecord := (checkedDirect002.get ⟨308, by decide⟩).2
theorem direct01721_check : direct01721.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨308, by decide⟩

def direct01722 : DirectRecord := (checkedDirect002.get ⟨309, by decide⟩).2
theorem direct01722_check : direct01722.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨309, by decide⟩

def direct01725 : DirectRecord := (checkedDirect002.get ⟨310, by decide⟩).2
theorem direct01725_check : direct01725.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨310, by decide⟩

def direct01726 : DirectRecord := (checkedDirect002.get ⟨311, by decide⟩).2
theorem direct01726_check : direct01726.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨311, by decide⟩

def direct01728 : DirectRecord := (checkedDirect002.get ⟨312, by decide⟩).2
theorem direct01728_check : direct01728.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨312, by decide⟩

def direct01729 : DirectRecord := (checkedDirect002.get ⟨313, by decide⟩).2
theorem direct01729_check : direct01729.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨313, by decide⟩

def direct01730 : DirectRecord := (checkedDirect002.get ⟨314, by decide⟩).2
theorem direct01730_check : direct01730.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨314, by decide⟩

def direct01732 : DirectRecord := (checkedDirect002.get ⟨315, by decide⟩).2
theorem direct01732_check : direct01732.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨315, by decide⟩

def direct01734 : DirectRecord := (checkedDirect002.get ⟨316, by decide⟩).2
theorem direct01734_check : direct01734.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨316, by decide⟩

def direct01737 : DirectRecord := (checkedDirect002.get ⟨317, by decide⟩).2
theorem direct01737_check : direct01737.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨317, by decide⟩

def direct01738 : DirectRecord := (checkedDirect002.get ⟨318, by decide⟩).2
theorem direct01738_check : direct01738.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨318, by decide⟩

def direct01739 : DirectRecord := (checkedDirect002.get ⟨319, by decide⟩).2
theorem direct01739_check : direct01739.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨319, by decide⟩

def direct01743 : DirectRecord := (checkedDirect002.get ⟨320, by decide⟩).2
theorem direct01743_check : direct01743.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨320, by decide⟩

def direct01746 : DirectRecord := (checkedDirect002.get ⟨321, by decide⟩).2
theorem direct01746_check : direct01746.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨321, by decide⟩

def direct01747 : DirectRecord := (checkedDirect002.get ⟨322, by decide⟩).2
theorem direct01747_check : direct01747.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨322, by decide⟩

def direct01748 : DirectRecord := (checkedDirect002.get ⟨323, by decide⟩).2
theorem direct01748_check : direct01748.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨323, by decide⟩

def direct01749 : DirectRecord := (checkedDirect002.get ⟨324, by decide⟩).2
theorem direct01749_check : direct01749.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨324, by decide⟩

def direct01752 : DirectRecord := (checkedDirect002.get ⟨325, by decide⟩).2
theorem direct01752_check : direct01752.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨325, by decide⟩

def direct01753 : DirectRecord := (checkedDirect002.get ⟨326, by decide⟩).2
theorem direct01753_check : direct01753.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨326, by decide⟩

def direct01754 : DirectRecord := (checkedDirect002.get ⟨327, by decide⟩).2
theorem direct01754_check : direct01754.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨327, by decide⟩

def direct01755 : DirectRecord := (checkedDirect002.get ⟨328, by decide⟩).2
theorem direct01755_check : direct01755.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨328, by decide⟩

def direct01757 : DirectRecord := (checkedDirect002.get ⟨329, by decide⟩).2
theorem direct01757_check : direct01757.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨329, by decide⟩

def direct01758 : DirectRecord := (checkedDirect002.get ⟨330, by decide⟩).2
theorem direct01758_check : direct01758.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨330, by decide⟩

def direct01760 : DirectRecord := (checkedDirect002.get ⟨331, by decide⟩).2
theorem direct01760_check : direct01760.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨331, by decide⟩

def direct01763 : DirectRecord := (checkedDirect002.get ⟨332, by decide⟩).2
theorem direct01763_check : direct01763.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨332, by decide⟩

def direct01764 : DirectRecord := (checkedDirect002.get ⟨333, by decide⟩).2
theorem direct01764_check : direct01764.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨333, by decide⟩

def direct01765 : DirectRecord := (checkedDirect002.get ⟨334, by decide⟩).2
theorem direct01765_check : direct01765.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨334, by decide⟩

def direct01767 : DirectRecord := (checkedDirect002.get ⟨335, by decide⟩).2
theorem direct01767_check : direct01767.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨335, by decide⟩

def direct01768 : DirectRecord := (checkedDirect002.get ⟨336, by decide⟩).2
theorem direct01768_check : direct01768.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨336, by decide⟩

def direct01771 : DirectRecord := (checkedDirect002.get ⟨337, by decide⟩).2
theorem direct01771_check : direct01771.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨337, by decide⟩

def direct01772 : DirectRecord := (checkedDirect002.get ⟨338, by decide⟩).2
theorem direct01772_check : direct01772.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨338, by decide⟩

def direct01774 : DirectRecord := (checkedDirect002.get ⟨339, by decide⟩).2
theorem direct01774_check : direct01774.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨339, by decide⟩

def direct01777 : DirectRecord := (checkedDirect002.get ⟨340, by decide⟩).2
theorem direct01777_check : direct01777.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨340, by decide⟩

def direct01778 : DirectRecord := (checkedDirect002.get ⟨341, by decide⟩).2
theorem direct01778_check : direct01778.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨341, by decide⟩

def direct01779 : DirectRecord := (checkedDirect002.get ⟨342, by decide⟩).2
theorem direct01779_check : direct01779.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨342, by decide⟩

def direct01780 : DirectRecord := (checkedDirect002.get ⟨343, by decide⟩).2
theorem direct01780_check : direct01780.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨343, by decide⟩

def direct01781 : DirectRecord := (checkedDirect002.get ⟨344, by decide⟩).2
theorem direct01781_check : direct01781.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨344, by decide⟩

def direct01782 : DirectRecord := (checkedDirect002.get ⟨345, by decide⟩).2
theorem direct01782_check : direct01782.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨345, by decide⟩

def direct01784 : DirectRecord := (checkedDirect002.get ⟨346, by decide⟩).2
theorem direct01784_check : direct01784.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨346, by decide⟩

def direct01785 : DirectRecord := (checkedDirect002.get ⟨347, by decide⟩).2
theorem direct01785_check : direct01785.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨347, by decide⟩

def direct01787 : DirectRecord := (checkedDirect002.get ⟨348, by decide⟩).2
theorem direct01787_check : direct01787.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨348, by decide⟩

def direct01788 : DirectRecord := (checkedDirect002.get ⟨349, by decide⟩).2
theorem direct01788_check : direct01788.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨349, by decide⟩

def direct01789 : DirectRecord := (checkedDirect002.get ⟨350, by decide⟩).2
theorem direct01789_check : direct01789.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨350, by decide⟩

def direct01791 : DirectRecord := (checkedDirect002.get ⟨351, by decide⟩).2
theorem direct01791_check : direct01791.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨351, by decide⟩

def direct01793 : DirectRecord := (checkedDirect002.get ⟨352, by decide⟩).2
theorem direct01793_check : direct01793.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨352, by decide⟩

def direct01794 : DirectRecord := (checkedDirect002.get ⟨353, by decide⟩).2
theorem direct01794_check : direct01794.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨353, by decide⟩

def direct01795 : DirectRecord := (checkedDirect002.get ⟨354, by decide⟩).2
theorem direct01795_check : direct01795.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨354, by decide⟩

def direct01796 : DirectRecord := (checkedDirect002.get ⟨355, by decide⟩).2
theorem direct01796_check : direct01796.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨355, by decide⟩

def direct01797 : DirectRecord := (checkedDirect002.get ⟨356, by decide⟩).2
theorem direct01797_check : direct01797.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨356, by decide⟩

def direct01798 : DirectRecord := (checkedDirect002.get ⟨357, by decide⟩).2
theorem direct01798_check : direct01798.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨357, by decide⟩

def direct01799 : DirectRecord := (checkedDirect002.get ⟨358, by decide⟩).2
theorem direct01799_check : direct01799.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨358, by decide⟩

def direct01800 : DirectRecord := (checkedDirect002.get ⟨359, by decide⟩).2
theorem direct01800_check : direct01800.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨359, by decide⟩

def direct01801 : DirectRecord := (checkedDirect002.get ⟨360, by decide⟩).2
theorem direct01801_check : direct01801.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨360, by decide⟩

def direct01802 : DirectRecord := (checkedDirect002.get ⟨361, by decide⟩).2
theorem direct01802_check : direct01802.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨361, by decide⟩

def direct01803 : DirectRecord := (checkedDirect002.get ⟨362, by decide⟩).2
theorem direct01803_check : direct01803.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨362, by decide⟩

def direct01804 : DirectRecord := (checkedDirect002.get ⟨363, by decide⟩).2
theorem direct01804_check : direct01804.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨363, by decide⟩

def direct01805 : DirectRecord := (checkedDirect002.get ⟨364, by decide⟩).2
theorem direct01805_check : direct01805.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨364, by decide⟩

def direct01806 : DirectRecord := (checkedDirect002.get ⟨365, by decide⟩).2
theorem direct01806_check : direct01806.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨365, by decide⟩

def direct01807 : DirectRecord := (checkedDirect002.get ⟨366, by decide⟩).2
theorem direct01807_check : direct01807.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨366, by decide⟩

def direct01808 : DirectRecord := (checkedDirect002.get ⟨367, by decide⟩).2
theorem direct01808_check : direct01808.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨367, by decide⟩

def direct01809 : DirectRecord := (checkedDirect002.get ⟨368, by decide⟩).2
theorem direct01809_check : direct01809.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨368, by decide⟩

def direct01810 : DirectRecord := (checkedDirect002.get ⟨369, by decide⟩).2
theorem direct01810_check : direct01810.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨369, by decide⟩

def direct01813 : DirectRecord := (checkedDirect002.get ⟨370, by decide⟩).2
theorem direct01813_check : direct01813.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨370, by decide⟩

def direct01814 : DirectRecord := (checkedDirect002.get ⟨371, by decide⟩).2
theorem direct01814_check : direct01814.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨371, by decide⟩

def direct01815 : DirectRecord := (checkedDirect002.get ⟨372, by decide⟩).2
theorem direct01815_check : direct01815.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨372, by decide⟩

def direct01816 : DirectRecord := (checkedDirect002.get ⟨373, by decide⟩).2
theorem direct01816_check : direct01816.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨373, by decide⟩

def direct01817 : DirectRecord := (checkedDirect002.get ⟨374, by decide⟩).2
theorem direct01817_check : direct01817.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨374, by decide⟩

def direct01818 : DirectRecord := (checkedDirect002.get ⟨375, by decide⟩).2
theorem direct01818_check : direct01818.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨375, by decide⟩

def direct01819 : DirectRecord := (checkedDirect002.get ⟨376, by decide⟩).2
theorem direct01819_check : direct01819.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨376, by decide⟩

def direct01820 : DirectRecord := (checkedDirect002.get ⟨377, by decide⟩).2
theorem direct01820_check : direct01820.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨377, by decide⟩

def direct01821 : DirectRecord := (checkedDirect002.get ⟨378, by decide⟩).2
theorem direct01821_check : direct01821.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨378, by decide⟩

def direct01822 : DirectRecord := (checkedDirect002.get ⟨379, by decide⟩).2
theorem direct01822_check : direct01822.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨379, by decide⟩

def direct01823 : DirectRecord := (checkedDirect002.get ⟨380, by decide⟩).2
theorem direct01823_check : direct01823.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨380, by decide⟩

def direct01824 : DirectRecord := (checkedDirect002.get ⟨381, by decide⟩).2
theorem direct01824_check : direct01824.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨381, by decide⟩

def direct01825 : DirectRecord := (checkedDirect002.get ⟨382, by decide⟩).2
theorem direct01825_check : direct01825.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨382, by decide⟩

def direct01826 : DirectRecord := (checkedDirect002.get ⟨383, by decide⟩).2
theorem direct01826_check : direct01826.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨383, by decide⟩

def direct01827 : DirectRecord := (checkedDirect002.get ⟨384, by decide⟩).2
theorem direct01827_check : direct01827.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨384, by decide⟩

def direct01829 : DirectRecord := (checkedDirect002.get ⟨385, by decide⟩).2
theorem direct01829_check : direct01829.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨385, by decide⟩

def direct01830 : DirectRecord := (checkedDirect002.get ⟨386, by decide⟩).2
theorem direct01830_check : direct01830.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨386, by decide⟩

def direct01831 : DirectRecord := (checkedDirect002.get ⟨387, by decide⟩).2
theorem direct01831_check : direct01831.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨387, by decide⟩

def direct01832 : DirectRecord := (checkedDirect002.get ⟨388, by decide⟩).2
theorem direct01832_check : direct01832.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨388, by decide⟩

def direct01833 : DirectRecord := (checkedDirect002.get ⟨389, by decide⟩).2
theorem direct01833_check : direct01833.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨389, by decide⟩

def direct01834 : DirectRecord := (checkedDirect002.get ⟨390, by decide⟩).2
theorem direct01834_check : direct01834.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨390, by decide⟩

def direct01835 : DirectRecord := (checkedDirect002.get ⟨391, by decide⟩).2
theorem direct01835_check : direct01835.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨391, by decide⟩

def direct01836 : DirectRecord := (checkedDirect002.get ⟨392, by decide⟩).2
theorem direct01836_check : direct01836.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨392, by decide⟩

def direct01838 : DirectRecord := (checkedDirect002.get ⟨393, by decide⟩).2
theorem direct01838_check : direct01838.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨393, by decide⟩

def direct01839 : DirectRecord := (checkedDirect002.get ⟨394, by decide⟩).2
theorem direct01839_check : direct01839.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨394, by decide⟩

def direct01841 : DirectRecord := (checkedDirect002.get ⟨395, by decide⟩).2
theorem direct01841_check : direct01841.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨395, by decide⟩

def direct01843 : DirectRecord := (checkedDirect002.get ⟨396, by decide⟩).2
theorem direct01843_check : direct01843.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨396, by decide⟩

def direct01844 : DirectRecord := (checkedDirect002.get ⟨397, by decide⟩).2
theorem direct01844_check : direct01844.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨397, by decide⟩

def direct01845 : DirectRecord := (checkedDirect002.get ⟨398, by decide⟩).2
theorem direct01845_check : direct01845.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨398, by decide⟩

def direct01846 : DirectRecord := (checkedDirect002.get ⟨399, by decide⟩).2
theorem direct01846_check : direct01846.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨399, by decide⟩

def direct01847 : DirectRecord := (checkedDirect002.get ⟨400, by decide⟩).2
theorem direct01847_check : direct01847.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨400, by decide⟩

def direct01852 : DirectRecord := (checkedDirect002.get ⟨401, by decide⟩).2
theorem direct01852_check : direct01852.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨401, by decide⟩

def direct01853 : DirectRecord := (checkedDirect002.get ⟨402, by decide⟩).2
theorem direct01853_check : direct01853.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨402, by decide⟩

def direct01854 : DirectRecord := (checkedDirect002.get ⟨403, by decide⟩).2
theorem direct01854_check : direct01854.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨403, by decide⟩

def direct01855 : DirectRecord := (checkedDirect002.get ⟨404, by decide⟩).2
theorem direct01855_check : direct01855.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨404, by decide⟩

def direct01856 : DirectRecord := (checkedDirect002.get ⟨405, by decide⟩).2
theorem direct01856_check : direct01856.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨405, by decide⟩

def direct01858 : DirectRecord := (checkedDirect002.get ⟨406, by decide⟩).2
theorem direct01858_check : direct01858.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨406, by decide⟩

def direct01859 : DirectRecord := (checkedDirect002.get ⟨407, by decide⟩).2
theorem direct01859_check : direct01859.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨407, by decide⟩

def direct01861 : DirectRecord := (checkedDirect002.get ⟨408, by decide⟩).2
theorem direct01861_check : direct01861.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨408, by decide⟩

def direct01862 : DirectRecord := (checkedDirect002.get ⟨409, by decide⟩).2
theorem direct01862_check : direct01862.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨409, by decide⟩

def direct01863 : DirectRecord := (checkedDirect002.get ⟨410, by decide⟩).2
theorem direct01863_check : direct01863.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨410, by decide⟩

def direct01865 : DirectRecord := (checkedDirect002.get ⟨411, by decide⟩).2
theorem direct01865_check : direct01865.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨411, by decide⟩

def direct01866 : DirectRecord := (checkedDirect002.get ⟨412, by decide⟩).2
theorem direct01866_check : direct01866.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨412, by decide⟩

def direct01867 : DirectRecord := (checkedDirect002.get ⟨413, by decide⟩).2
theorem direct01867_check : direct01867.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨413, by decide⟩

def direct01868 : DirectRecord := (checkedDirect002.get ⟨414, by decide⟩).2
theorem direct01868_check : direct01868.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨414, by decide⟩

def direct01871 : DirectRecord := (checkedDirect002.get ⟨415, by decide⟩).2
theorem direct01871_check : direct01871.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨415, by decide⟩

def direct01872 : DirectRecord := (checkedDirect002.get ⟨416, by decide⟩).2
theorem direct01872_check : direct01872.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨416, by decide⟩

def direct01874 : DirectRecord := (checkedDirect002.get ⟨417, by decide⟩).2
theorem direct01874_check : direct01874.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨417, by decide⟩

def direct01876 : DirectRecord := (checkedDirect002.get ⟨418, by decide⟩).2
theorem direct01876_check : direct01876.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨418, by decide⟩

def direct01877 : DirectRecord := (checkedDirect002.get ⟨419, by decide⟩).2
theorem direct01877_check : direct01877.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨419, by decide⟩

def direct01878 : DirectRecord := (checkedDirect002.get ⟨420, by decide⟩).2
theorem direct01878_check : direct01878.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨420, by decide⟩

def direct01879 : DirectRecord := (checkedDirect002.get ⟨421, by decide⟩).2
theorem direct01879_check : direct01879.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨421, by decide⟩

def direct01881 : DirectRecord := (checkedDirect002.get ⟨422, by decide⟩).2
theorem direct01881_check : direct01881.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨422, by decide⟩

def direct01882 : DirectRecord := (checkedDirect002.get ⟨423, by decide⟩).2
theorem direct01882_check : direct01882.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨423, by decide⟩

def direct01883 : DirectRecord := (checkedDirect002.get ⟨424, by decide⟩).2
theorem direct01883_check : direct01883.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨424, by decide⟩

def direct01884 : DirectRecord := (checkedDirect002.get ⟨425, by decide⟩).2
theorem direct01884_check : direct01884.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨425, by decide⟩

def direct01885 : DirectRecord := (checkedDirect002.get ⟨426, by decide⟩).2
theorem direct01885_check : direct01885.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨426, by decide⟩

def direct01886 : DirectRecord := (checkedDirect002.get ⟨427, by decide⟩).2
theorem direct01886_check : direct01886.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨427, by decide⟩

def direct01887 : DirectRecord := (checkedDirect002.get ⟨428, by decide⟩).2
theorem direct01887_check : direct01887.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨428, by decide⟩

def direct01888 : DirectRecord := (checkedDirect002.get ⟨429, by decide⟩).2
theorem direct01888_check : direct01888.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨429, by decide⟩

def direct01889 : DirectRecord := (checkedDirect002.get ⟨430, by decide⟩).2
theorem direct01889_check : direct01889.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨430, by decide⟩

def direct01892 : DirectRecord := (checkedDirect002.get ⟨431, by decide⟩).2
theorem direct01892_check : direct01892.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨431, by decide⟩

def direct01894 : DirectRecord := (checkedDirect002.get ⟨432, by decide⟩).2
theorem direct01894_check : direct01894.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨432, by decide⟩

def direct01896 : DirectRecord := (checkedDirect002.get ⟨433, by decide⟩).2
theorem direct01896_check : direct01896.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨433, by decide⟩

def direct01900 : DirectRecord := (checkedDirect002.get ⟨434, by decide⟩).2
theorem direct01900_check : direct01900.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨434, by decide⟩

def direct01901 : DirectRecord := (checkedDirect002.get ⟨435, by decide⟩).2
theorem direct01901_check : direct01901.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨435, by decide⟩

def direct01902 : DirectRecord := (checkedDirect002.get ⟨436, by decide⟩).2
theorem direct01902_check : direct01902.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨436, by decide⟩

def direct01903 : DirectRecord := (checkedDirect002.get ⟨437, by decide⟩).2
theorem direct01903_check : direct01903.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨437, by decide⟩

def direct01906 : DirectRecord := (checkedDirect002.get ⟨438, by decide⟩).2
theorem direct01906_check : direct01906.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨438, by decide⟩

def direct01909 : DirectRecord := (checkedDirect002.get ⟨439, by decide⟩).2
theorem direct01909_check : direct01909.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨439, by decide⟩

def direct01911 : DirectRecord := (checkedDirect002.get ⟨440, by decide⟩).2
theorem direct01911_check : direct01911.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨440, by decide⟩

def direct01912 : DirectRecord := (checkedDirect002.get ⟨441, by decide⟩).2
theorem direct01912_check : direct01912.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨441, by decide⟩

def direct01913 : DirectRecord := (checkedDirect002.get ⟨442, by decide⟩).2
theorem direct01913_check : direct01913.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨442, by decide⟩

def direct01914 : DirectRecord := (checkedDirect002.get ⟨443, by decide⟩).2
theorem direct01914_check : direct01914.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨443, by decide⟩

def direct01915 : DirectRecord := (checkedDirect002.get ⟨444, by decide⟩).2
theorem direct01915_check : direct01915.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨444, by decide⟩

def direct01917 : DirectRecord := (checkedDirect002.get ⟨445, by decide⟩).2
theorem direct01917_check : direct01917.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨445, by decide⟩

def direct01919 : DirectRecord := (checkedDirect002.get ⟨446, by decide⟩).2
theorem direct01919_check : direct01919.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨446, by decide⟩

def direct01920 : DirectRecord := (checkedDirect002.get ⟨447, by decide⟩).2
theorem direct01920_check : direct01920.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨447, by decide⟩

def direct01921 : DirectRecord := (checkedDirect002.get ⟨448, by decide⟩).2
theorem direct01921_check : direct01921.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨448, by decide⟩

def direct01922 : DirectRecord := (checkedDirect002.get ⟨449, by decide⟩).2
theorem direct01922_check : direct01922.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨449, by decide⟩

def direct01923 : DirectRecord := (checkedDirect002.get ⟨450, by decide⟩).2
theorem direct01923_check : direct01923.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨450, by decide⟩

def direct01924 : DirectRecord := (checkedDirect002.get ⟨451, by decide⟩).2
theorem direct01924_check : direct01924.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨451, by decide⟩

def direct01926 : DirectRecord := (checkedDirect002.get ⟨452, by decide⟩).2
theorem direct01926_check : direct01926.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨452, by decide⟩

def direct01928 : DirectRecord := (checkedDirect002.get ⟨453, by decide⟩).2
theorem direct01928_check : direct01928.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨453, by decide⟩

def direct01929 : DirectRecord := (checkedDirect002.get ⟨454, by decide⟩).2
theorem direct01929_check : direct01929.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨454, by decide⟩

def direct01930 : DirectRecord := (checkedDirect002.get ⟨455, by decide⟩).2
theorem direct01930_check : direct01930.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨455, by decide⟩

def direct01931 : DirectRecord := (checkedDirect002.get ⟨456, by decide⟩).2
theorem direct01931_check : direct01931.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨456, by decide⟩

def direct01933 : DirectRecord := (checkedDirect002.get ⟨457, by decide⟩).2
theorem direct01933_check : direct01933.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨457, by decide⟩

def direct01934 : DirectRecord := (checkedDirect002.get ⟨458, by decide⟩).2
theorem direct01934_check : direct01934.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨458, by decide⟩

def direct01935 : DirectRecord := (checkedDirect002.get ⟨459, by decide⟩).2
theorem direct01935_check : direct01935.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨459, by decide⟩

def direct01936 : DirectRecord := (checkedDirect002.get ⟨460, by decide⟩).2
theorem direct01936_check : direct01936.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨460, by decide⟩

def direct01937 : DirectRecord := (checkedDirect002.get ⟨461, by decide⟩).2
theorem direct01937_check : direct01937.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨461, by decide⟩

def direct01938 : DirectRecord := (checkedDirect002.get ⟨462, by decide⟩).2
theorem direct01938_check : direct01938.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨462, by decide⟩

def direct01939 : DirectRecord := (checkedDirect002.get ⟨463, by decide⟩).2
theorem direct01939_check : direct01939.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨463, by decide⟩

def direct01940 : DirectRecord := (checkedDirect002.get ⟨464, by decide⟩).2
theorem direct01940_check : direct01940.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨464, by decide⟩

def direct01941 : DirectRecord := (checkedDirect002.get ⟨465, by decide⟩).2
theorem direct01941_check : direct01941.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨465, by decide⟩

def direct01942 : DirectRecord := (checkedDirect002.get ⟨466, by decide⟩).2
theorem direct01942_check : direct01942.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨466, by decide⟩

def direct01943 : DirectRecord := (checkedDirect002.get ⟨467, by decide⟩).2
theorem direct01943_check : direct01943.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨467, by decide⟩

def direct01945 : DirectRecord := (checkedDirect002.get ⟨468, by decide⟩).2
theorem direct01945_check : direct01945.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨468, by decide⟩

def direct01946 : DirectRecord := (checkedDirect002.get ⟨469, by decide⟩).2
theorem direct01946_check : direct01946.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨469, by decide⟩

def direct01947 : DirectRecord := (checkedDirect002.get ⟨470, by decide⟩).2
theorem direct01947_check : direct01947.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨470, by decide⟩

def direct01948 : DirectRecord := (checkedDirect002.get ⟨471, by decide⟩).2
theorem direct01948_check : direct01948.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨471, by decide⟩

def direct01949 : DirectRecord := (checkedDirect002.get ⟨472, by decide⟩).2
theorem direct01949_check : direct01949.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨472, by decide⟩

def direct01951 : DirectRecord := (checkedDirect002.get ⟨473, by decide⟩).2
theorem direct01951_check : direct01951.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨473, by decide⟩

def direct01952 : DirectRecord := (checkedDirect002.get ⟨474, by decide⟩).2
theorem direct01952_check : direct01952.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨474, by decide⟩

def direct01953 : DirectRecord := (checkedDirect002.get ⟨475, by decide⟩).2
theorem direct01953_check : direct01953.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨475, by decide⟩

def direct01954 : DirectRecord := (checkedDirect002.get ⟨476, by decide⟩).2
theorem direct01954_check : direct01954.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨476, by decide⟩

def direct01955 : DirectRecord := (checkedDirect002.get ⟨477, by decide⟩).2
theorem direct01955_check : direct01955.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨477, by decide⟩

def direct01956 : DirectRecord := (checkedDirect002.get ⟨478, by decide⟩).2
theorem direct01956_check : direct01956.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨478, by decide⟩

def direct01957 : DirectRecord := (checkedDirect002.get ⟨479, by decide⟩).2
theorem direct01957_check : direct01957.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect002 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
