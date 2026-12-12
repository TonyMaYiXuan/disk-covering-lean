module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block003
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6276, r"4FOX@2k0;[)~J9Blz.1hfCJp;0q(WRzTSv]n&p52uY[bi*TR5b&9cBRiL[(@lIVaF/GmYo1@A&b9U2S:M;@R02Xa;bOnwPM9~lGVN&xvA-~-+7Kp)-;2iJ)HkgLkbe0cWDvHJ1A=x.U%oIri_F]D5s.R)0kB#cP~7ylPrjB_)bpsd.NTO4.UH/I1DO)Xm,S?yj#rLTNXU[4HtqmC/b7D:X:/EbW;al(J(&&@&@PyC54N&paGC,r#gfLQKpX?tXFIF&KPg2xr6i#6kl.BPehnBp;W$uJH!1i$gbBLoLQus]e9bO43_KkLWB0:?V%$Ur6(RdFOhj!$@FkO4udLjVOFD1Jj1VI-T!Ksawv8j.#l2*]:6[(8N25.o6A0)hbn04OAYFam,2I;]jyn#ufL?6_%l9PVo-)/%S)Q0b4].CHJ_fC7by1)v+Nc=0r/5?0W48V,-FAPD~ufdC*7v~~tSBhjO[[e38F&WTJX$iaE0Xp)$Eww#!4ED$wl/ULHSXprn,EL?)vB&#e^H=FZr*G$$7N[~NoZ6FDaWfU^ItdI%PfV$W[2M57oii1,~HB%B6h6(S]PQ,Y+Mv8/7nL~[z1[_=nk!yTR0P!bgfFajXU-!2DrMk0()Bh(N,hhWd!)jF9A_G(ZunWn&gCTNai9@c^]z=6=x&[0/P900=+Nvp9bAqE:HMruz7XdGSKllD(9*W7zci:cnFY6Tg!O2TXR!Xk2001~1R/5,[J@kVQ9/r.qSB9Va=h*ENO9btGIV+1!t#47(N*m2MG(f4@51xg8002fQuTTOnDM4E6OS!ofgN,5]t,C4orS$/.&5KgY]I,clXk?PUiq#Cg-oK;G^KGDlGchRtz~%f30[I]EVSn,6ACAP%uB#s=5AUackig7dC0aN3$)8Hu1_Jb(mKW#m#Wbw=F4i3NClWC@WIaNl9ys&WpFz#t-;c).,sKF3AkF](,9P[Zy9k!0Z02!_11=LGaO#[xly6_tBr!_ZrBOe4nz(wOnfU!]zNEfW,2RQaq5uG~),c=c#GAg6RjDjsv&orBsD^uvZeGGg[Tn3I!vmN9B3~CqR,7jwf,Jm28o9V=+6g6=N4ISL5T;?CQ&?DYTfUkp)@UIVNj=^hKr),pPw+T=Auwh4rURFcM4k;.tr%[#Bw1L36;1U+lrn1)uTI(hG@8hM@c)N]/kGhb.!7?#D]aR.n8GFLYDz:gs1VaYbW)F~%8d?McUkRlS8z#onIVdr+?l=hF#W$q[J&0VC,sJ&+=XuEnCCqa1vhzs85?uXy~u!L^3J-Dxu),4PL7Xlef-c=%2)HPU@?A]Y6fPP&BKr3gqsJj(%/W2Mw~7jG5!vD2Hh*?8C^ax0TI9eqs3vmSHs*k0Bw;N:hAObJtf/&:0sZQSu5K=@ya.;6!NVTmeQgnES^LqIU]BfH&//lCET7Sa!AbxZb=^Dh6t%Kx!)uKW+At(.qecall,I?Nna$l1D+f0-(?-+W#U_PvyN/ijp3w+7X~;M)YU%ZSh4XkTkEW[r-I:gK:]dii@cX7uD~o9]hSCg1RlM80s,~P#px?n,@tV!RmwW0VF]uyEu=A]ARhR:cEA7tlMM7[-=P[EANSnw@aY~7y,lcgNod@+W?4fp[W!$.fr*:(nw*P)c/[ptt#nxcZuQ:MTIEF(l0Lv7._geIN4?RKd8r+sM5h,lIl&^7x/K-P#/mVQ-(E~:0ojh#0gB@SXyXwoyWzaDAYKP?Pvs,?3MJP!a[PvJ$:_EG!Y%mH+3zJa4[sa#YAk:b07@7]+%9OSvlXL+.X)x2T=Wq7FIk;o9lOfQCa~9S6UJh6*k05FzB*V$E:vh:2~4[]FEUWF*MJjzMF&OPkJ%$gtT;sN?1r/u=&.B,tud8/1Rg76paHBpNyiWuTikEK=J[B&D%(JOQG),B0VjfXZyZ2i*,uty3nXnO30gDRv[5g^=5~L-0Ilh0WwZyr0B8i[*x~@=d^-JQ!rA~E7km*,rZ.j&Vrbo:OUcd6R(5YD.iY4~s,LaZ0SK6FJ%Mu_9%8nxayXOZgaUB-RPPN7O+E5+cE;GhqhvrX&RQC%0aV?8+^rP?i+yFkC2iiG&s75Ed;*z%Dn%?N]VWTBGG(z~3mbzO$b:E[ur*aiskl:^fRMNX(e1UT(2@&$RmQ)n+N:_YXb]yEkgZBX;I]3B]1jvlF&dxo.#%!BgJ;$~@$z$cikxCd0hu()?CSQ)BH0c.ioq6.OJn@EY)v2d6MOqWUbe:+#_Vd(-JzfbkA^T8[)gcnSG4IaB?wD(FT9E_aexp7+ok2e$eJ6W)/(Pp0sw*Babi$y4mhVQifPXPa.nz$!DEYT-L$O~2$BRg4bUJo/k7P61b*,:.E.zFxvZci3g!U/9PVo.kkyxu9C+mSdG8?sfCL9jxBw[GcQu681bhHcv#E^dL:d49Bmg)PDnJ4P!6X1gKr9dld?j9[00e%3B#t37g,C?%,$8*6ym7@tEc]/P9wY!PBOt+uoD5U?vE&36U@9w[&kVN$8Mej;#;bG4qP-Nw@yI%ZCR@9,bSJeNj^t?d)_/Z~a]t?^CC0.Z!V,aL1*l/D*wcDrpo;jM16+P!Dx~mHx^EB8Dze~Or*$DfTq2h50M*o@lml0lM*^g:[dM]%+9m,0o)j=u)T?kWTCM^M+x2[1lH,are%T_t)zU6)2XIz7DWm^Q).rr3wyNJN.4FjP/A&3?yNN)%lVzyDV0&:&;jXU.i&@YR8:V?eKp/V~NFaGBkb0IyWyKYhp$0-ROQOASCDrL*pFlaR%6sNaymojv78$o/7WI+tMPmCOWB[~@:p*OED,^gS0CdqXm~iW.0(s_wSW2!^WvY4vhXBLt=.!9Xju8h60waiSQ28,rolLM*zSv]ukcjb5!]pkCP.ZMl-abw0V?)O_c_OcSNr1uGKGPY$xS=wdAa0Yn%?u7?](f5FVUEsgM]Fa0FfO~sX^&izmmsVyWs?xmVQ4W!9#.,64c2#F-K]*g14C5dgg@BoFZA@QEo4,~1*P!YmobQGad^mr;d0@WJD6/_[-7+~st&j5e%9FkMeJAVE/Xw;gVtJ/!wi8TZ??:VRB_F?fpH--Bk@V+nSUS#-!=r!b:6XPmtX6)$]^^2-%#^]0]qh!=meR1$!,sdyRZOB]IM@r7/iUV1W.qA+n[?PJAHmEA__e-J4]&)rz-/7L3znQIycs?Ew$/!EEAO4&Z=#EhR3+6h2RJYw*)kc-mZwb!G/JvH]]@)iWxs^Sy,?,C4wP(5@[i4eBYYoD)HtO.0!b/^MxVmi:4(X&80d)#vIL8H)yIDcR@lnRlrh96aS)y45^FB9Ogsn!Ogj@7?S?@;69bDA1.u9%WPRgaEUrNyIoUlw&t%;hBiCl9Ay?=&k1S4dZ9?UECw_,?^R@4f~X7Y2q#4_By_mnBSoEV&z@*q7K!iw2vSU9W2_f]SDG1bm%(yq)JZrXg:-Kw(k/7FT1dT5WF&X)X;1D2M];zd63KLkh$)5cHZSo*p1R9)S$xiM2mJajs4)Bv[~RNo2lO%_U+O+IxJ8^mh2%9FOb[ui],f_cmsxXrz2P87ap-u~ESuylLwOh2jVtR01zR0@y-#=npR5;z$VWO%G6m?(7rNn/?i(K^007qJi7*Ko1v^b0A3=),HZT;/x:@yhF*he62/7P]OgS[dDqmQjssQa#52&Dm/wHzVYdE.UQY&vNXr0i*N6*3HCk6jt7uk:zcmYPD2GJa;Jfm+huN-v*=M6nCb,=dP@.]mkeo4G86K[A#Ve(LnFUUkHcV$nIn[$:rjZItyPI,Ai?Y;e.id%1H^Nnbo4HBABZ3:K3nHRnutWb8L@oSt@BUo+F14M&#2FmD;l3m]*y#r!Wz&-lzsB2V$1Rh6]tq6;QAAGRt5$#biJ(ZhdNB-f#=T9saP^Eb0a~(8/&Ljg)q(x:XgE;nRBL?6y@DC$JI:=zjpMxmx@,vL@vU-]77XTLN7ujM2KlT?!j5D^KeofjX15[2UmEP(i!qVclU^X~:aLbe=4dzy_B6m6yUwGcyvES%]Fi_[p6@TL?YP-+vO~DytcyKzGPtQ,6m7:s/aM+r.b^1~]nB)[[4;w9x$B)uDx?a85ztiBfmT~(&U9+6=IrWp1P)ibx[ZlODUDP3W-rEXdF;Mk&RsN~QE%RgrNoYv(uDy31kzVd/ygIBqYQZQ[TW@tCl5?k0777pV!c*zxk[-$6a#OZ8@n0XS]5pHxMZ_LSc:+BR6y9XjVY^BKrv1gJu9:!$rO8~zdjS4jR4ilD,^Nf8Is,&fEmZzS4bpA8PFpolw5+h&4?Nxd:0Y#~L2ib/Ivo,MWoLTA-1=V,vcn:wKi#jkpl^J/FVDmtqe^9jv&t93iSSUC$X!v3jZ(@P)Vq0mOmJhB[UpoSmZxIM;zo5h1Qu2[i9fD1fdoK3--jv*5p5ce&KKfn0AYyVz(KWkCEIXB0o?jsU-qLUumUkjd$r9MhiA$uO;,tY*NjG*0C)@fGqwN#gS:zwa/gW$NeBI[(/2)lLq[+9[;*f3//#@K9WkCrjWb]XK6~6WstKf4F-ILVE%/p7rqUF+)T[gscCn(XhW@Q%NeojpmAWW1=h$J1AbBMb*V1!.Qe/#?*OOMLjV5/50b/)28e9MXsV9e64bay9JVTly#PV(.qFGDExlyvd0KQ&iIKg7#chS?FI19OiuUE!P[%V5&JR4p[wp+y:/~e8E34;/#qO=QcP?iTKskhP;SfnK-6W^MmcJ,6gPsq[m&V)p?DbjLX[f99EKyn8,KBhkS;lrrHc6tml&L0.+poJX.t5O^fH;scJZhTp0/b%^T@R^Fx5sbh]2&ElhhppTwXes3QN=u+rfVX4KIYjOW-mGSmB6G^7k[Vq4tj%!K/Z$sE[*9-YbJ9*o5_,eMBh+#sohkh)BbD$5p5vkqN(C%u]HEH+E+~[@i87o3,&ZvmbPW:.JB+,!;OUZfyPa_&w4$%$]JAWGq1AgaLvQL&f@w!d]7V!%s?Y_c33%v2LfskRd+!F+b9;OKra0@_0=fV-wbBlq4I-Ii0V:gPcT*^ivTA2IkyU!og,pn.eWCD1C5PEZHv*t7Htxu1#!h70v]z~0P1TscEM]l%mWSuEu^1[/JC7lVOmyWd?JfXcgW7~Zu;^WAMq[,:2rUV3E_-&P8SI6U?K3wEg1kFs*,4/e:M=/PS_&(CN9FH/hS(v]M]gOi0SJhP(;2*xA[wk6B~wfUNi=.(l.*LUM6K+JWG)Z~8;d:?ff_(Fu(%l_4hyp_n-Kp@0?k7Nv7-4_G]H1f3xu_#W2*v)c^3A,E&xG^jv3+XD*jCByC=,aF8t/ed1&l7,~&ob!5xW$m3drvi,qOmyU1k/u=)J#7$kujov5ng2!z4j0PF%Ab0J!kKmx!3qac52Cb*LzAgOvW6&JL~-z(~3T(Ar3T4X!=7lFr[L.55)ft=8wiwMAj030LcA%ue3Gg.?R1Qspb77BS.*~S1ClI*Zk]Zo5R.0441i6CJaoCO#F1cJ!_e%GQG1P.o1k^W:]laphM.mS~^3[,qWf[otvU.4V)qAm#Vte=rMDg_eNte=+RlT35Di7S8w#_&FnZbd5*45R/cgCD:GE(sli01W-h0$]+T!f*hCIRQ/J00.V4$8QazcNiQ^#~+dG7/VcsN$(,5/1.53ij[eZbO,Gz,vbW6Ww+/CXwPbDVo@YR&OF7[NY7&).GZ3(Q,p~3C=1$CStiMJ-M9[rM@6&71%pz#Vlpj72t~AjD2#2W5pdpbf9$_46bz67psci=9,lQsgT1&g..DHFVV~tYa6G2L:Bl0]L4m7rs^!^eL2D8m+,NerAP^wd.PsB2&+QdMP2_K[XV$0;/ERUMhFnMjTzuhxlUMCnPa_dG+-a]Wj!J770l[edf]e;GSP9N^9]jLgObzXHK6H@SK0I?0Y?;&u5GouqOwjTST80^Hc/C0)+2;V%i:7=*7g7N=o8mwsO6J@4f:Bb@M=Rf=zXb;SDNmUandEurT)]+Y(qh.W5@EteH%wj&aAi?hhhP8xD5yXJTCB0]K)MZP((//L9G8J325%Kvit&yIag,p_OC95.pD/r3*c8p1k4#7An5n3Zl]uJW2t:GK6RfLu4?K/D1s6SXzOxeH(_Lqo*k,[N,upGWWgy1]2Vei~[uIQy5QddU!mg*X5@0)*18[,7nK~:V.rZx7&p2aCHG@g[@x!yN6]L([w_.rE-8%ZCew%LD*1arL;N.VR(*m1DY0AY!,-/97/qGE8dej_WWp40Jg2sdF0nNbGP$83mdylH,6F:/xT~PX,Eg#L2dkjBq5[RbHF5zQeZmY.tA:5[dg&7XP1/wLx6OxNAmsnu~=ov,[A+..cUZ-wG@]R:D2myHb6tat85Qc]%Y69&hIVQIbTBwkQh(dQ5^KxkJmP^=NR_yD]U1#M2*K(G#l1~.Vv2ywwvmucrjQ6J!]9Mt)Joh]Gs;TbB1rPb@TS?XDLW6&sxeMJoHE%rL)V=MCL4hxq!I5]NM5onT:/4!LL&*?&45!?~jn0bE/GC)@$Gs(nVoC+6lIwYwvuy7E.Iq&EH,GN$)K4D7.2n.8ow0N314C]RsIA?2hYVi)3v:yT1ObiHa!At~fh$4m#5LNoHENRDJw8tf=56DQ:JT=7r3-?X?Fl(Y+ZeGwi5sJkH!oD00X;rSpw7zN/4#0U.+Q&lTjJs1W=]Q)bu]1v*TvBEHE6(.!O^L=.7(:n/*xfU0wGD@TZ^NRZThR!fNu:pUcnYvP/CLobSQ%WL8ZR0]lMeumG:$76TRm9B&HuwuP62N$nhd;(IL1gAUr5+&:-%y#Tgks-xD4;V[B:xCx.VlfmI*13ni+I76%~F)rG-e[AMKieKWqZOvT*5N]k[*wayGfG,%5M=Ishmd7k:qh9RTYH3::&AJ.i*jaw5nCQYk-(j@TQDF46iusVND4:Pf;PWrI9q/)edP$aJmU+qxGT%jC52k@3K5BIXh1E~jptR3[[R4fHC[SCXbOfaVEiJ0XFzROi?H58,&e[Uzx##~7B=SesUe63PCAg0f-,1NN$C81j8=mgI4M)^?Ntpz;s3YXOw5.Acy.*4G_HCmB3sy5+bVFCWZ%,HrtDAz89tj@~PNI=kmiSC&daJ([V4B~Yj:N]omxz+-6S.pjrZFt?BwqBF_5a*tCJ:Qf;SHwCY]VxVCfU/[UK.CX51F.dgH8[djjpjHS6EWCW53iAErHV^_6/0&dpc]27(vO(m)Cz%R,vJAk;/p$C,X^E9Rm]nwo4%Y&u?:lk@&+Q0rzfu?c!Yo&h^mR-fr-c[r35s&u@4PU#siXGEr3q94PRitLpt0/%Ptgp[Kt=qvfs]cvJCgiGppj9#?i=s.E7_;?a=-LSOD;0Bz[HrRXm]Aejd,dlv]7tgK8U9Y9a!WQ[Yu*e?pAIe:^]m+IK_hi_,[TL8AAi?(WQFKmPx_sZzNn%hX5.B(6C$44MS8e9MuJnG:p*DR/pLPwe#^xo;&Kl)*v2UlA*9pQJ.Z=.u0O;TZ%.Db):d$Bj0ef0KpIT?iG0DEMYM;h].G9P;+[sb-FeHM?~.0J*3W;#6iC%IHP,JnUH_%%lUsBos]xzzh*.JMjbE)ph[NIk5?sAPxd^2Lnr5Nnii~K-j59BAPDit(*q5ZC62N9?(&c0Xa8HlePc/3Wz^1Pfu/wGwk4-Af-jYEuy_j[Su)?1ph^Am!BZOF*]F#K2WOgule764oz*m9DJ7iLf!ZHRyA5v99YVq7@A-r9GJ(j6VlS_sv^kFN]PtN,KAr@V1HLfg.C*s#!To2)DrmOIni;y$1s,5+2l2X%kmWOm[#UsI+n8?bq&OupxDLvL09B.Z,8o4z+X#Zq,yjF0IVokfmD9*5%vH85#8pg;7BWRHAnbPg;j~T=-NaE#?:M$F(Fu^Io#y(3jh?wdCmX;RdDUA,M)8i!/oj=/R$zc:IyyZK*9J5;#q)H8~;9k.eMF62_N@VxH1?WADs=y[xri4nQn%-z3=U^tZ%WJ?/PqIZ-YadBNPohu&X7x0m7xeeM);nTU6,iG6O=1o#K6c*4yV]Brw+r03eIRU-x5/P,Gr:fYqID)[o@W%Vk2/Wr_SX[/%Ydz^zs+:]jSH;u$GWZVMcrC.y+,JrhusNRC6:ug5fam,fqQp!;Yg4SDvwxW!#TbqHr5SYWDE.f2@&PPCqHE^g=Ssox!iD3yG)TRz_64Mj6%S1@4nMsAOA7*n_DhW1ehfFZpGXnSO3?eH6N)sdh]:CirCpaE/jcEh6hI7;!BfE_J],Z+4!pp30fRM^[yB&m#@0RKl96)*:YiJQj^#kY)FuOZ*mhv&L&OL,W;g$29A#0De*5&*)Hb@@TJNf/0B9yQ5;$itd-yR(_GrQ=*R01as^3+O[*W8g5ML69FQfFOjcGUO[qvAW@,7-u.]3@-4%3q+ajl/PUqH%KdESagQ)zsqQV7yyYD5,,SOt@$^ZUTuyi1HAz9Cv:o@ZY/;dX/:BD+rGAqwV(ncHuxW.7KuMV)qrk~lOqTKpO7X3=FMB_jx9)w[0FB9VSow=I6b)N0Zya.02C=f29!AfMSu@]5e0Po.4F(#5CXzL5[O;@QVW.8,5:y:2pyI.vJqDRfCLWaf&$_[fxm+AbRZW1AV:Uw078I4V*jx/03bSCz,Wu4J:)X/2qI&N1p/fMtU-~:O~+owOb44*i:Uu5;,zhhbv3OK2,+LmT0Q?6Es8nCog6MYQko.eGK1:3CD).e2m_pDa@dga!(bRSNC2k7mw.!YSLTlBa0Cwp6ugG(Ak=-a.o]Pd4ueTVQ@awhkUhkJLDXd!Ar&jvV[Z*DBo8/lN/O=ZJVjKm&J~^ZY/HqB]!m$H1X1jbJ/Z7r7bYmTM4B2zot?L(UH^[=/D&U5Y,PH7FE&obm[WEo0m1/1]+hZUq=1JwLX~e2)&#^KlkKNT6G0f!0*6^HI:O;x:+_1?05NX&YVB)et)YoW.i1v%gdhm4;E5WMdke(7Q5f#U-ED#N---e)sX~50&%HzD&UUJ$!woK3(kYqsK&:paYvy$zsQQW~9HUqag%C)7]~sIN#KfZCoA-o^.4^?VrPsW=s&jIAVy+g9C]LIwgbU*rItMFhs#9Vz;7jhP=nqA&keO*_#OSJ=NORyQ[kGF.H86/c]an+aejvsg^NYxP(goue9TSD5RXMQ.W;vAdXrg)X*j%)/#W1B$49oBcuXpzg/y@(Ib4Z[z9Tm5W1BFQxBXhEdJig+fGDNS$I6QDgS=*933*tu;;zx^ajo.(7eH#prhkJ3(i?SrRYmkBGCKbECvZSyoLX&pd7ZHPW:pw+^FtRo6oG48U3?XgdSH-5.-aF;)wg8S+,r@C@PtD0;a)R.cH/#Na&;D],Xs-8Ibkfln2su&%zmI__YYQ]G/kK,a!Gf=b=ia^+JM?ZL)]xOkNaj*wyt?2FEGNx$7fa6*o1(zqB%)pd(45fQaJX3:#3g7$U/kMb[a%CE&1yAlmSb#AsO@uiHxW!-v$u~x(~B8~l!b~AGb%c$Yjyl%hqowPdSw#&9.3_wonsb!D?pJ5BtrmT&gI4em:ux^Iq:Ce=CL4nkjp7O;r*CWz@~aZ9VSJS0uxiqusX!b6NJnkr9ea0l~q:RDfPEkhI/RwE]caDqT=HZ,=dpLst!$mPi3Ks:a^IP$;Y7ark]=hLTXgTvI4XpLs&mXW+6)Ll)M4KFx.07gsR~@KzkbU!:F,0tFQ(_xcCDMLR1DM000CIfm#~;LNmGfzSy.6)!w]IEVzc-00F~[0vVmK6oO:Nq&,b2wrH9INbBbz%.Y]R0D3L(QDMnzHxX_QzF1917_k];hR+p69@68WAzSVy2w((;LC;BDl5?^3%NcKW[gCn!OoUu:ESe8@27d-Niaey%76KxVz5HW-,zNs/(Pn!++x:A)X0=;9,X)]0H$Xy=01oqQL.Crx9o$*T,+V*02)B-2r^Y#/yN,eQq%aUTkB_9AfNaaXn^Npjw[Jf[$@/jExc[mo!Fd,6FI*:aur+,%aqBB^0Rl/T22fjI0Z,(HK#HIM4k_h6],rx7H_F0]J)x2t-~;NF+0lR60/hIPO5_sg3S@6gyeqHi#*i$QT(0mao,grD38[zIu+gfiCL,St4P05ISjeuMW/S5CL#Z1O?A^-BjF13~o-$ou[:4lxj0ef=iwO_5to*T2QcTqdW!ZY@[qN)z1^cIZ?:ALrc6mI8.)AY@Cin)g3lQ5t4AE@_d^)(yHsAd.%#&dgH[bW.gbMWkD(GCwuv3GBD5g-Ch+%iMBUMyPo241cf_sEkPh;!]A(9/tR3L@MX+Q!(Fry%UTtlFbU+Pm?445HUl0~m5+F;N$2mwsOja2*qp$OpkgLGg3+Z-@8IKX3.#IIzwI.y2xY-pL*Bk@fe!WZ@PBN,Ab#_wZVo7Ru.gC?Ac5f2/%n(=b_#oX3Q4N-Xb)W/VGSRjC)pNlPm074*&hQ;@w]_~!?Ond9WYk&ok5@S3sUn_d!RL2zkiAVrg015~T,~gb~5Rh$$x^U0Tupl_MlZ;2WPw]s(0.]4G-8Gz64o;TKsk#g1):eSn=]D2JS[*OvN3MbC,^Zr@8tJrq&U8B.2VVe/r8,RF))@8c7LsUv8xLO[a1dx@4MR7R5eK%AD6hw=z#g8ltjH,8(i8!eT;Ffdf3GYNK]p;_ipxp;[4.~@OjMEh&+ag_[j&gcYrmCEEjlfKmo6ScGAR&D5V8MXvY78W01)f&C@yyRmia5f#=sl%qI(I1H]!MIUBrNH[UQvxkL#YyQ;Xbvua68N0f$rtl%NL&%g^6nQ+6RF@rY*&Batdg1,Z,q%($QoL~ZJjk(^+k1Dp@enAYnHrB&.ZH*OuI7]fKqH]sGqp/RO2a8qS]tiAQ~Y?r%PAO]gbh5]dTn7zk+IF;:R5w.8@V0e6tm~~sfF5Frn9nGybAtouIkTMv82qA;f9U0WtW29G(1Ps[PO/GnZgLZo=KiwELJufbXHH9Lc/:nOZ*J%5%?XL:WF,aYM&D=h(=!_682/t?wl%PkAItTEbb@JkQSj58@m-T6.YL+mi,0Z8~9XKc/ZMMP-Innup7f&1yfOY=/tJ,RC,zay#uX?%HF()Y!w(qzKJ@qQ,G9KfuT$5&^z)^!!TRJJ-K@Ixr^FF0$U9@b@*_sVjtE)5w1HfC-O)w~,FIlV#Uqa,)26iWZBH&5l)lnKFsf]E,l,!QrafLx4#[4K&Ni+Zf0+&4)2!]Ks[jq_897P;t$%_sBfp#Sblrq+cNB2/@DAfU7FF7ey)vrK8HY0VC]%X$Vys4)G+iisa!~g,.1EPQsyL&7UvCxtiF,ZKyV#O.g7J^W~0x;S]#c&-R/XtnF.Y?N(;gaGS+K_37qyPUO0I6)m/ZX~K@zhs0+mMpfWOmW./~x-KN+--Z=+iv&t1zxH[.yk/PkkSFv%$QhK_c8yBZj-zcwq3RWA@rMR?hi~#YwkyNuxsB;U4KLl3Ns_wGdDoMcU8)]OG9C8:?%+D8X;+zayD4QH(!djRlOo2Xo-o/mzz/6S;jQpbG#*3B$t~XNzc1ejLVp[ApxuA!Q_Ao*lb/&?2?d=cl5lua9/4OYkh(+$3DC9n$XcPV[@MjUTI/HLF@QvW=wNNFu1So^c$jeW.W%FkMNvXZp_zPnLQol1!K+-8KE~SU*fo:F%hE1!2)3r~]d1fj)(-f$*z6#a4)rg1#g*tc9BmBESF=GAQ?Uc.3;PjOkABOU5Kn7kpJhy^t+w#Qea%.HGQ?y%PbUaH20=)IZsHF.+YAX?!TwD?nAX%2%tr3]Ke3L~XvhNVG!1UtktR78+B.i6IO4[!&3Ri)vHn@%yzU8bE!rW6JsQez#wGYSpX_hmix&^8gJa()%7T*xaWK+xk[~ERDpu=BMSxq0:q~x8zF#BTa).x5mB:R/UbRO(MIjjS4N(zlrf6i7Jg~#,6m&)&^2k6-/^qEf+m-jj=vUbK4&X[QR,UT.vi1i+]hDSIwdZvNnY!d),^MT-gMV$g,-+OR=.y?0Rot30mw89GX01M:Hvc*5UWTgcr,5:uq8RRo5_7YuS,?$6Srp#R?KLrBO/670~JBsyb&@*yj*pUizmVHV6-HnjZ/&jpWpx4gVnb+/fbrtGZFSx:qvQ#U!$p]JZzP,@hfLnz^xQ%BsqL5iCk?iHwxd%9U([X$9:4N&Z~r8;)^-VW!0#G#i-+s[n1bU;*brE2dVW.8;U1SX~D,be5bZPy9m:o#=5_Hyz/1g(0#!GoRvY45s)HEB=8*rBjOym:XejY0wF:k)f&trs6o+N!D:^.UNhPH+Jq#+ZmkomgT?UW-]Og:Bu)5tHf^(3bfX&ny(xC9joZOPQ0J6nCSi,VC7=uPbiEecFY2wJPzoghPFI#N91Zi(3pnlcrLzE2nZN:paPg9MANAbbM@9qxd61R8*I@Cwf_@.0QmvDvgb5ATPGPf4xvZXu=o1.ZwK0;av/$XI,nAK!/j7ozjLOqHvlUhps0KS;.5xYxRCMFdaZ=;k3~1c;52+3jX]^u4UBz@n6H+e-7KVGLFhBN(0-kkute8.?SXuedm].+1sMq][:Zm$fbdUH3jIz3gh10TGTCtefO#1Fi/cH~QF#S%jJ;X2000KT3XD/%4q-MCU,DwoFnLK2lG[U%XlaT?;SKFPya2%jdpQ$+9jrP,.Ul-2?Hw]HqeY%,&z(4s2eWmVqfFQYX?9:I!fF#IAPi&?4I90T!mmwWYG3@VG#IS*1oc(171[Ds+BZ^B:CfJo@muj2E1-SpH0K%j*b8/)ua@-lKrXEcY;Xijr(1wpVp#u+Us9t:lk@^iexn#kNk+,_!Ss/:9x-mKK~^t!j8ZSq!aoP;J1.2Nr#Yy9?.]#v[rO/]k)EV%CPZnr+!d2E.pZy#LP?jA=qI?h)b)7OCF2)v;*ImXV*ZrXei^JlkY2a42KcY@v7FJ!v!p#V&#]rHQWN3PB;2/w.~JN?ml;/CdJmfKaDG-(L4JNWL8UJw]DLUMFu1MyOS3a7FZ[vn@oH7TrjIS0%E9QhHV(fI3NePiiE%bo/RD@CG2p3WE3V!(tNp/0/O.M]H-V4,D2Nq#aru,#Bc;i[t$0_Pr$k?6gxLs02#pwAnKuhE9?IZfUrco!5q$yC.x2G&Gg/C]64Nc]Ln98oRrjT,$5&:;%%UXElwR@82wcd&0Ee_gE-j5t6^U-qiNR,jay?hEv^P&p;hv3tU/d]E/(CfQs~H(bRTG.-9Wrh6&eq3-dCoW.X6RUY#AkEEE3dv1U(w73fHP4C5y-b%[wiyA2/;_N&W;FH;gsL)aEJExfc]s18VlC*Gav-9(@dm_*IEPmbQjhoWJ+ix^GG??J*C]9$$4%4C0k*2=Fp[Mpfez)e$=uO*ddt%WB^F0:m=X+BSksW#Lb6mkyO)l$Aa5_=B/OYfB=ko];dR2C7DJ*U%cgU-FMUp8P%XL)H;VC#McsV$O+O:T2U4dS?/DRyW!dfS@x[SE+Lr/mfqR[S?x;v3RM~:8P]3:.)/v1LwN.vM-s#_7y#)Ygn^?syee)Za2J4ur;$//niv2mri5!nB~gJ84ipFllm:7R-]XvUDLv#ef]tJSKtL/2ASwV5#dw0Ql5.YDJsfdufE3Y;d/+qoXjlT:yA3d&BLVD&,e0~Djr;NJ)a0v1hPy^!w=1C:L$H$l2em1_;ZYgH)RL&R0Q]g_gI2$#b#uf5MYO.OlN;Y8kzji$XCQ$Q4JfVvthAsR6j#YeAC?!m-R%NT-2L0YE)g6Bf_+.]%t9G^RBQFj?*Wq&Br)e57+)]2,Vse8YtH2CMMPlcfhIuc1KNaF5]2AKHyQmDB@.y.78iMPsvd4I6W;FzONsz!a!Z&DAPZE!g2,w@y(*OF:pJA!q/c=rp6oGRS10R4NB8SJ[+ar=uu8*qs.3J&@fi1!uSC4ziz%v,%t&;WTgCh3b!,O+QK!mn&VPhv1J.CCfwE%I6i)hgj8]Z6[]*zG=&Sim8CD-$]j0MDl~T1Q-DgfgH((_R7A^Y,nC/4KmW;jxnk%IA]UGITO-36uI^q+N%b;I7PU+:S#QK:W&Yg-qL6KrhoP]&0gf.5v03p+YP2Cg@SnYXf?WX^j5?]=w/Op0c:ka,0tI#Rsy166@a(ok%=8G?YSO.(:RB5R97WeYsOrvh0BY~ml@~@wU(*mnKP!d5T+$JRhi#AJPP=@_!@C_8C4_x1fd3QVlsye:c8&Eo^lSmD]oyUm/E?jVyudQNsM!OzSI~oQVZzy&3UiFxJ%i=uZ82ASz6Ox,M58*(ACh--RLPaP4uc8]XJ5s))5DksV2?Wk&eLZ?RL+03;X6ei1YlP&uYC5D36taOiC_;4$[?/aCkVX[K-qf4]m^h+?^Kev5a_tq%N:KqtoqRFBJ]++zm8:qgwCFZWgNQH5(X^s[F_l@(aTnCG;ql^,$WafY+-Sk53Ui/dFBG4Ns*=F3ZG7[Gp9y%zNM%pxy&BW]0sw&Z1/m:dzaS03!Gm+6N*&-Dp4O_/3Ccf(tJ5v9L2PL@//kj&p$*?jOs.QpSl.C7*-P!.;a)rJvls[i5^=*Lbi%7]b^PY.O,o_IwL&9.vZ-ZPwV]c]9uS_eKmYd_g[m#LRkqgW5Z@,~]Jg?L#,!I24sl8PtkOz..X;s#:xlqyq_./2pE,OYvft_j!W(msxVd3khxo^fK?]2606-51ZR9$GCf=Ei?Ae-u1recG#7OgFVRIl$z+TU~Lb-yZkdS?YKR~k&Dog&v3R#$JYi30H4zuLgWv?Q~XK9~n(F$#A#ES!.oeqp:tt?me!(Aenl+@FQpqS8rwvP/%yJU]GfMCj18M+)vfm[k_!miU0q$cU%p2u#.DBh)Yj[lWM5[%yLq[c4eH)yu;-T%y0r??6aw8EAdMLx?XHJ+5pD[aZvk*.U/]y_RMh$Ihh7XMfr@nadla%fuTi@anCCC+wu2cOeQTkS=^)D_SBa7%_oJgjcw2-~5!X;HTVm8v1vj)%NcV!+^T2T-AVmcVl~TGOTVQprK!T1-a~/]7OZMJWIO=K?;omMt@wHN?rIUFTQ1O68nd,B;;S7c/gioXAs+?S[qxfq&=g)SdE7N[6cliA7nb/rqK5/Fy*DXL*P2c?k9oHJ**8]x%pI5pAqEt2fz_cm6%axcLVyo5lPr6N[NR$15IOvEeo=elSbIeYqp6CI^3!siEy]h$k;tIE:1mA$W/OSqk*+PApcyl0E]BF5rsYY7T;X!NS7fce@ABaIcdjy^k-hJz==8=z4;YJ!^,N*?)!=;0tg6#=v?hMR5O2ysBVeHm9nhlTQ;]GynjhQW6LXUCfLSK4P0UC-YkZm8e(0Gw)OhTieuC:R_AYJ=90@)Vjm&e3J]~vISLqjpI)tg15biYTQGOvn@z3%K,lQPbqRjQmO/%m6wk7SaaLYym%G35#I!)%EPI2R7VeHe+:5o]EPMHtKulvlDj8b98H6(V.#-6]_kSzEbbsPcm-%0FzhP&-5pVcRsa6ph=p5Q4vZ+ccHRHhu8m8Lu?z6S$EICGv$9aa.S?)r)Nobc8;m7&XV[.[6F-Z4CcJZ7GCB*,!_RnX@z?EZE&rv?jFlYPdcKzV58^^UG]xZXNxQHVbOHoYF_(%.bzOiMhT)KqlJ2J4gu7#7(pUfo=Dc%xRsW9;mjjZhDBG?hb:8hE077t!.n4d_:K!-3CO~ej.;xr:.S8e569X]8&0(:@2H.RZ0HI9SpPCcy/_FY:qWpS.c/6@)3X7%76?:6zVsoomq.;;$B(ZbNtp8D;S+&D5ExM(tKAjaxBszW.=aZ~b004Q8azvGYcj)P9@+HQ[%wfJ_!Br*CLQi]ZgBy[-Oy+6XqbW?)p(QWf6cJ]@*tKK#9;yu,lHFum20_vHgu^3W4phkUGuXg;SOA7=lz?tknwl0IVn:bsS$=;-E@B:SLEw@:MT/mX8HBJgPFTH0Z~3[tjkImuHUzTEY*P-Q;?q=~GmVzu6hedh%]Jw[DsMpWaqIrkod6gnnFCwoW=Pmg!5WNC[!G2kq;z)b(wegr24t.:nA]^kZA+:HbnR?mWotTa?n?yP&P3^bo~JKpV]iM9*y6HjLebbyZ*iqX$].85(v2M(E^HLdi]VBg/Ej~ZT7-93R$VqU6ldlS]A4M]zmj=Ph27n7P_;.LQ;5UqGtI0At#Ao+ecgd7.yz%&uZg7^&MO:vFeU^U^5A5/2O+[h@#h#[yk@a6Z86=rH)bn0Blt,ce~hY[3kyTEj1cm.!6Wzr0HpvZNL@,E,LhEN9;)Jo!FTk&pB:qNO[RtNqzDLa2ts=iAO~Ooc0ZJ=7779J1NO/Z1bZbJ/Q[qA3xO6%NWfCT#3Q@m]x;Pi!T?FtV9Q8SLUO:_=VH;s(R*WzK@oyJ!knfX$ZJ4SKvKy883D+.EpLr!U.AY%5Mb.VkFc:wNI;K0z!J&;L6hJFk:JF+0%mtLfDIo;@yAb6E[Wur!GUM[&-bkw4h0+kfC0FWMID4lqyQ]RXuttQ26r[)1Q5yr0HL&ifCK^b8UdsKa6o@]0Z-N]0Tc&fwf:aYv./jOB#M%8:~&lM030.N:G,5=T&u7#fb~Yv;BRKiN=mj)M-LagqZBFMqD.J@c,x4DkV@XtF2y86Gjie/1[SC$d$n1.U;4S[0V9BC1B6:hPiGL05oIh#]e^FM0YRjw.iOO=,Cu*P7]ZJ9C+oIEjatGkRypa/BngH.Gu6w304&*plAznE=+21h7o+SwZbl@MTG~y+Zwo+*Ta]h#xiMa@zs!(8AW)BX=APv=A:V@,N:DWPO=Vbha4=-S@J2c(^I?=.WaS@EWH[lz*i##GfK-?DH.9M_1qbCv1r~q+E1x+h!vsm),FDA(nPRfAL7*R[1!pBPSOFtADMd6HZ..Jv(9Pdw05mTc7NwLxcF@6(R2cWR+jB8cONQ~RCq7[tVp0G9%ya~1)sm_t+mT&LhzhTmR[;Bd%=u6nL7NY)WL:FXN!;Zyy(xW_Oq_=-U:,3j;mc_9cw%&38X:BXXxq@Kb^#&yXL,N7g[.*0i~W3v7f+6%bu2@/^7&&YNaB&)Kn!p=V$!(.2x6F7jc!+ff0wS6._dIj7ODs_COjTBL-wOnP*J(r7VR?*k_A(T-B;//+/o5yqH63b@SV+fVg~Q^!nt:!hG-v~([YXxvyK.WYP._-EfTj5x*/eJqu]^23#KVlGu9&S%Ll/y$?(pnk199H.~n*c5_(UPX:pblx@1]%oma6Ugetql/bAYFb(N%WDdD.lv5/=mne6?,*5J6PT.K%*zzEe^[s1M&Ku0OOtLGkOI5WP,@ziIrDu,0Lv_Qh/I3+88DPe.0s,QwDp/mMQg0cAeoQgqG6fM[RFfiy@BPOc5B:w56ul/R4:7YRfMu)p7;s1QPqdDEQ2N8hL5&zyEREnv~?uPTdaaWO3pnwu8#P$1jfMI(g%@q~t:jb(?;vRQE%7.s~NsN&AU-qc~dv3Xif2XJAWFq_3,5]83Y(Ybr?/b1gd0m1oDsb~ZT6s~OnylcWgAb.lL)GhP)4vc$ljk+4!fs1)59%+9(!eqM]Wv?y1PO2TFUyr6V]fGJ[4ShD5LCCrWA=O5RF=iC?a,19qM@5$#iPv&.ju:7(ePL&EMf~Ktucgx5EUW_doBxrz.F^)4_8?qkOVTKE-veE!$&^Qsq6p(T4M/C1mGYyMSYz*#.GfOEdmk0cEA7t9V9Sj&FUasHKZ3N.RG!AUk-$RKEvcVB.uoEDwc,FDoNn/0u3GD=nP$!rMN=.tjkvT3x/X6@/,Njowns2F)jdC,uiXn1uxFFZ].8y@7=zjgo~IbLf=nVCo)(8L*#VWozqaH?Uvus9CPuu,mncv)HrS*[yl@qJbOaGDXy0EFXu)^Vt+q[nRWGICo0@^c*]_K.($il7RY)x%KbYC8,y;F01g1F-RPyy9S/3TH6qjT.IkjO0QvXmsb!Qgm9.n6M*tQnZ_6-c?OY;pu6/!w0bB&OrP#U(o$0xQYQ-+LCj9Y7h@BRAfchYWq3nc4b(7kvyEP!KJfuO5F0cb&yaDMlTP+:tS~J!J&Eqa_dIflPvAl5s4@mkEDabV#bI8fHTsN3ao&8d$-0,V:B4wmrWB@OaxG]hLAejOR]F@X:l5W^OhRnZLK/?zf#@+&-EL0$PE6*6%0FJ=q4X4HGaA3GVCI&=A!qCoNLBi@cqZ0hFl5crq5(^JXA_#%-ha^7qm=W!d[R4C*!pZY0P[Cn#QU9jE0MIEa!slUKiGFy1H/L323xGFio.xoTfu%zaE/,A+*~CZ)x[*#6T.X&1ma%:@!3[k^KeVJZNCH8SpQkBujsXRPxLQAMFdDE!go2i4VU~r#K=05c!2p8^yvWFE03sPWHZ?Nnp4tL10xAzL06FSL1~34Di3ETr@F2(=v:wbypx;dVtaOY9U-$-,E-GLDF)6pR#?rI3c-cHuQz:Bya,miN%woa.9B/?^%^WEEXg~[W$?BdaKoC2c@(%vWd)#xm,aeQz+;iwA:lk*L-_aWyw$oW/TQ5Nv/-:V)yB9kYQjj26q=L-xF)tPd8rcDLZ=4II;W6*I6fF%wm9x&cFD3#A,Lt%8#bu/ch2~KAA~0g1pF..*FKj~3tS9V~v2YfTuIqoGxUppXHY@sB1S^4f04mmPOYoX$f#et@ZRtv8cqSS[LnNB4F5*Bi:3K]zQfQ7Tx/V%3-Bb&oUW/VlP!C%D)Cg)?-YXkzmmwcM-R/L#93Vh]#zk4n@g+==Vt[Sp4Hyh!2(tcR2^ul0[Q*g2:Q_-:kOU!W)C::03&^IO6:=G2@mdTeVEjJL[V!E%IHHwOZ7nU54wDuO81=DcA(F/a/cIIJWIF%9tXIEWtyEJ@LEfWg9+#GhQTT,ft?G=?Mu^FVAG.66AgYOQC@f;szB.G?AbL]zo_(!s^JD1THC/^V4A;pYgT%#_S4Afmw?xJI4xAQpJPf/D+H:_sqy?M(lw1G*ofQ^8j;6U#1+(TQce4dwRh2W;f4!CmOw3-Y+#YH1t#c8iV+?-07(,5T1]8)=C72dVB:L.jv9$_):mfJSTZb^2sU4IPK+dC!MsKwj@OrzGaBW?lOw?X_q99t&F@acc&DAoruy@fPcaJ&$Aa-#mC)slj$nh;,mPo7h=dOu~HJ5_O/Zi(LH3BrSr0O&xut+,NrIcF$,^]3Exzz;Ttg*Iq#LJR5B6!_8^DSDi9I9eb5J&52V;l$yQ1IlpFi!Sv[_]Yt.my]_VaQas@1@#oQzt/?*dukyFcP:J35Ce8hBo.:tj5PjT=CH7eMIAIeZUr;rr=H,DcKi;@F)FJf#gGjYIIUXMgqBvGx30+@a3w:].CyEt9:kipqY(t5xf8WAn%(nTpcDarrXYt?-8]FEm%%5H~avam^L&9!88.V4T:IYlhd8I!qoPB6M~O:rai$9tN-Hl8+-)@sj_)h$~!XmHJvL-Nexh=$if/5c2y/4$y[kW[rbGS]#G$rO^%E+ZK0/yb1N2q.qmjM-uJ@:)m:0vSiMZWecM:D1.KpTO+3e&$ZIdQY9@:#0@USrR1?pT6.^LU,/zUW0R]r=lc4xkzj/gpi^He[r]Zi^d+4B6M0dA&V63Q?M#j-_oflIdjz8@kugYRDbff~ih+HjBVvwBzNxR3#8/QaY9P5W!7k[Q&+z0b69sf&S%?lKWp&z3;/Vh.B.,yQTaJox$Mxq+!u04~SH1e@s]?/@?:S-&(-3JYlCQV+ysFYkJAyj)f]q~g[$[]SJ7W?kbXO(g,-BaOtJ_~@+h3Sn/QFi8ognOxg4QtsV,~x%Zr62qH[E[+Kuu8P6iFT5#e5E2=+%9tv9tOIr:QV2nCFe/jK+Y;;k8%vPMR3@HFH;r.?frQ(%&ZJ;WUGnAIdosC!%k[CMW.t65@Mqppws.xW9k!?TH0&cjp4RsOg^=PpDCD@zI-8^+cG+goTYW,s-y#ggaM+0!8OFO0)g!(?O&QMUkO_Y6!s1C(P@mhY0a+kdqMH+nlQY7bFg1BIEAQ8TGQqownEZkvr].SDRh~3xsZw([A.u;wOLpBF:G^?C%h4uLg3_c/*(,506j7DN~e=S,3G=8EuEi=JiOoWB+1c$bK]28VMhD/T0S4]HF?[ac0s/S+wKtfB*u0MGI4TR+I4&&0~NYkS6,71Aa5XdI1^[jJmSS)F)IHb1XKI4sdj!Ja:(P[?F?iy5OF9q+m3S9@/&Boy9Mv5y7,&oSSz8P2q*2!An;D/VNwOInX$u+poDDzF(nUSz;4lA0un.FkRV%l]?^[.U-+?Up?a4y$V609#lgl.*aG8r)l7#~G,TQVBpe2TfB,,zSO~/:Ad]3[vJcl@/1xAb!EaUGMeNI-&e#A2BYB05(?0B8ng7i*:@.azv&wV*LsbxnfEq~Aa1sp7=G!B$=f%SfffdDr1ymwf=zW0NFw8%?O7a017q6s3@!a=BF,:+nCq6qaAr#4)9.vYwzr8lxk;t_=SO5eD-tV87oY.3hH218z53/Y9]Ra1=h!:SL-XzH/+54HO%uwim:zyvpbvDNU0)Qs@&av]w%!p:sD@/:o+u]4pkrew6G9YDIY-_M,:XMim0q4zPe.vm)qB8zk:7]0sJfS4Mq?a4OzG:,b4zm@7Sb@:!p17)4Z(vNqFK5KWPdtJ[elB;2L;fpDkG3b(NzjLMa2le9fGN,e%Z%[IT[Sc[?&w(.B6MQK:k2XzfLUhB!qJg$0NOy4k^Nl:w1P7d1dlVox5pK6?fbE8WD4]QPqotG[3!6hZ7g2QpPG%FKt*#IHnXT*h~S^if=e%+NgsAfb3aGBnyF8vX+SwVd5(fbP:-q&([/nzC+N)0AkbAdc)1I&fQ4gSjg)bItSG;Uh*H[x1e4%Lj6zY7=(+*]f*1fzN?%V*y=jDY4#9oW$52B7jP,#QDTRObG8u5jcG(ca2W/Cr0SJgg@HH+RB7wj(-Y/@H3jpHO#$XVNNCG]+bS=A8no67)lpjnv-JaJkCt%o7Vm/RE!r%%_t?I[6MP5q[3!u83QbU/TuVBq;E&w;p8rMw:7d~dLy7&Ta(V(NyY!19$,~?!5U9L$&iU2zGvVn2Jo*HxuOgorKSmT!*9R15zga]4f^9_vnEC2=xa+f3kJ#i+1V8;i_P3:ujxD~+]BE!Ts4zNfl$=&h?N,)AL4DZmJ+WSBSK(4^8NlA;B9@v5:KuAEK%AUXrU%NmBz)1i$6N=^-p~ed-vBnoNS*#pIG^,2N0!k3z-MRc%fd,H0iShcY$p8Wa]6Iu10aps7Wc=E4FbEyZb6G!Ew2+?Nw.rKuWU5][02Uq1hzbnKL:[?7ov[D@5=W.3!K45z1HZ%q1V^hV6aCXb0t68rff+yoC4F!JfGF-3jv=hI0YGGEDHZC02dzI4ZUVJ+tuP,PMkXCVzM3&vlSX[CUgH+o;V?52MR[LJutz=k;J2=X-VjW^z@gP+Fowu2R$~Iiw15F#m9:yP7jf/GFF+v?79RxOw6vfSPT&^I9W-17EOH#!hAtU4qW@LnLeevLZ8pJpSrk%*-*&R2HXB4A3&l_s6HOor)uHSRD)p7)a2QP@um)$iOaj;29RP,0/1BPHgsxy^A]Q4ez=eqBZVpazONs!vHmZP):bc+F0EjoiERkqTG(ZK1*ysdAHBRTZU32&Z*SvgxyU-&hjz-w^3OlXvb;8_1@fi3veqyL0jBSj$fkTPaN/kV?(Y*l(=)j^gFGbx12nnnQp^WC=%T55[/dcb([]=nF,w1_?nVU*.DZzGO?7%;gYr-d)uX3#7Gf)vSP=I~J7yvfFaN*60y~;7BK*$xVnSYs&])Vrq8^z!3*-Wi]MkKPOZPu/(;q5%&g1CLO1:#^^3Nz~o7_iu0hTre(US1v/Vx[T^Us(M?-_UY~3;2R8vxNTHy.Wggx.B3$v!=**U-qAN4Wxw()dZaE:8fIp(r9ch7QEDxf3H08.kJFy6~&X@(Nl6PEZ1^r7.^.,9!VnlW!!Yat*oVF-IdQLa3eX+g%d~$gkQ7d8mowor?PuQs3[vw)8~*e/uB(#;w]R^vy=545O5y:BNLK/7];EQD(/PZFx2HE#0_9u;#/t:U-q]m-_o)s*[6DK;jF&63xM+W0%+W)h*P*^KmYCIh;Y!Bfv$Zcdak4p47qA+WScn@fjl1Wf-rnc9Jao?0ngWiGg$?Rk;*6#S$7!Bdae#[.Mr@dvvexK$!,5[-A)Ojbm5d!.njN+XFF3XO[CcMO;nMNfVGW0!wpW0x9YX][,qwc,oXn8Uh&UXJ_A]JkEK.Lq69a8%Rcf~,;PFq]bVIxf!u.azOLr~4NyOHjnfJZ9%l*w@hR(-oO[1f17DaddUBT),~0&-DF6S^f,ZwQ/jtzpCHw0f$tvyWY+jp$e(Vx76P4E!Obe5JvG#(.1U7h_edlg]jDGN!TLlC1DF#3T&HV82;8OEQ3-/.NF+Dl*c0/VhfUU/MP!k!X)h;wk*94yzqkGd$[VH4LiT_E~SaRezyg%uXq?yC2DE]3C7NwFqlg;4.-/D9SgG4M.WsCp_*0*](/j:oGtha1kztQvlM^.#D=n_[~;eooO5h@kUIF4bf9z_.u[OuR~j3H&cs[ZX?o$GS8]^8C!m@iNz(dL;WN9f1GEXbf7%_Y/QtaOfd)d.l5(?2&j@dNXACwA=sjK~NUGp1*Bwr.abqquQS!j1:eQsaWxEi?!8NLqhQSU[iqds5AJno9O!aW:Yb1fw2vXW771eyt!l0]OjcS3nL/9].Vhk6PKhL.C%ek-kxhrkBau]=SE#MJTub[.M/ms9=B30$bN7-1P&kuouwh$sfyOd-oC6:1rR$e?PZ7tw:n:e(pC5F;d_!&zx[wqqz+sss&!z,qckGYiy[^G[rMrERpz1pociP/$@gG0tFGqq25~%%00_sktV2S@UIlFEMS.ZHnOKc:Q&wzTs(Y[E]eQaB%nXa$PKj/JMwO]um#hjPA.l(FU^suSMzjtWChTZ[vWwIPHq*1@cG+5l(lbZdtSyq?m:9z&Y!T&!(a,v2BkU^u2[?70UE!CrBd0Pk8JDdL)j[IGy#Cd4.dLH;kCDDz9F!H1c5;#u62-WvW--sVo9nWKfDEi4-myYiKwg4K9@ZcR_C8?kEX8]4/M_tGzDov%KV$FtO0iHPb--k=HRG-M$=^BcL6%s9uBdOOp@0&wQ[6[SQ~Gu+)475:-#maLQa?O,:Sw,u;P$S/uMKcq/~xd.1Rgz%50Z3m$f!D/v2oiRsa5p+B-Et^7MiC&fU_x%rplQw3E2LzB6ika5Dp,B*LOw;cogJ,sDOTj/O4im=DJ2v@LdW;jDQvYilJz:owS)I#^=Z;VnN&n!Ir5Pba)3;m$5hC2ac3l7vFaB.Dr^U4RH5M*kRXV$8Jd1Nt_GQdj?6X=XV?EWu%&nme5.+-fxb/aO~]004Ll=Z9Zy6oNH4coNe:N~,@PEdjtk$6H0JE:/W6N!SAnaS#Ea[AnB(X(xu_Q94(3&Dj8l=S;2QYx4)No?7[4Hbr?1RU8@l&Sw8lBoy~%x/=-(um-o7ILOCZ8QeejeSiP_[nj=1o%]zqjbA6AM8!tC-i;?$MTF=(ui$:E0E.pxy5^@QV&hzdo~3AB:]I71$w,!!m=.tk&AvMj]$$*AJf2(iK4.9UCdXI-d([TN$I~V!KEh8Y:3HxE!$V:HKR:2?7D?%1-=0DS:.MIWHd6Ikg7L-F/zF/5TPqMb]ForZIwX-hE!Pm]HdbTYnNNGgcsEKS;i8N=q$1]Ie_Fi90lBEuvldhrLm7USwm5!OoW0PnF*&,e?e*r[[FhizC(pcXv@.2*#3W[%aUx!Q$0gP+M-Ba+-?.O:8F6%ZLZ~d0kP;,wM2oN@vV*60#5YQ:R@yT)W5eH/7:sQ@F.#+5aVOVpQYp.:H5Vf9K;@dL0Ncy0im3@u!hWz*v-em[9YtbR2!e5$lE2Hib:b632Sj]GHsp(7y$hCQr3S)af:U1E02s~Y-sVwPdD;S$jW8be4d,Q4::&nSRG]rH4Co]2*dR0=fHWY+nipWtJUNBNfT!s8jQLF0(F8J~(g;x/0MVIB@R0Vje[Og1v^=8)nIC:n]EUeqRpAH7kp*O6ydkSAFUz!wv-aguur(YdV63zXv-Y(uaZ.g$4IKk)IeOURZCXYe4l!P~v[/jSa0+HUW5FIq1%d=25F#)r0~?4AJwJ,NEODwv#$GtUIJGr=GNh9Z23cc?Y7j0z2SKE-.06m5n#uxS1Q),%Fn?FH=L1$F1OrH8.WPiw?q:Hsp15OS6eqlam&^+s!xDf3D3qW90*Xig/s7q51&2t0ejxw/0SXyDQ+Y%PYl+z*]voI!x#JRDc-d?/)bVa%eju3QIsOR=[UY5e:)K:#=/m)jb_EU0CYUce!;uI6q4*St1vtZKvxpDAd2O4mF[8FGQ$&:TU_ELkX(gh]?bmDH0S2dTOB*gn0DEZw9xGw)f*^0Dx&qt)Kn5v)XiOTKxF?S;Fc1)X0g)uX90.6a,c;DCCh:MIOarh4@@lf,!)~Mi]/7@NW4RrKj7Wv1]Lu_JBRY_B-,6[;#ejVi4S:Sr!kUxE)9$yk!wn0+!d;jhkxvf*!si9X(h89P]pVo$lz-f!jR+KzvDfAp@XxET%QfPNqz7N_WL5wG:AA&9chmg%1RWZuF&;vn+Rd&T1Qnc=uas:&swn*RwpOEjp=RFx002u~)0^XRCT;pOxMS:z(?,-CKPdz&rI%=l!(Rv$QF:#:GOKbaxmCGoe_&%eVp0G9PQ5H*jqB%c2gat@YI2wyqqiy-!H,fM5D_PV+O2TI0%FapLmQuTqbVK#5ytMoUg@;/jFe(==@):.e9FEtJ2~q_]OD:~#vqxyVMqV_#L&TdJ3OIC=+jO9BMvT$6Y;F101ZM)#-0WvBgN,wxX~%80EDWl]iX.faVWjw,4muL5*xqYnK:v;qnbX/&[[.55;V(:=%+N%,*g~d/!JGW+e^S/%[JQfBlFpQNf3y~gnr9pGdg/YjeRqT,~a*~a;(s=hUw^pKgZSt1rgfKFJ[J!fNIE$hUul~Nza=zveg0:%XjHeYcOb[mfc0theW)4luAwC?Z@EGurE@;B=QIliTMeNbLCy;e-w3w]di1tsno[nBSfZaGspyr8GSReU=1r2pHAE$oAwUMktQHkCXnXarJ:nB73fukD*@?;(m(%AoccQ+7ml2]JmmSWlD!r@?r6pYas.;D000$kB$_R4d6KR5#zmIreUi?we(HRBdoTDBH+0]ry_jl-?5:0Hbo.@=2SRHGEY)wk%&p)ggjeU5AaB1.z6s?1h5__gO=f6uRmkj%.BJe_ET#rANEQY9@~9,s:-nLc4qih(3#+gW;tj,?7kT%YS?xl8Q]OBE]@;pgOYUQP5]VRF4o#O@-cJL()]8Ts)HV3yL_GTxuY-%,00-(q8KAHLTUyx:Y($:e;;?3/:%+~xh*hGy4*qwl-s9-]aMDa.h3M+qKE&1q1[*rOE=!DxfN0B(0D-KrL~u-rqYijsKF8#_XpmfoGU#y.B*p_xlDG$vAT$0V@JUKnzRUdRVbj0B*[cQ%h%YhV+UEPmhauKmngCSIdo5&K7^b,MFk$ecFZGepd[N3MhPk5];y3bE3OXrxBn5^lQkWZJ-P*CwqV*(jVsY74;/ZXUiOLocja#[&E1GqJH~=e;A-iEf4uK7)bAU;Vjj3ghAOV0FTQD?C#Na+m:pLX7Ixt:Ip&v8(E)=^.Z7?Z4xGGBE1Zgdjc:7.v&wNvKss=**..?n2#TD7asr?%q1feYZZcK8hxKNSfI%!aS.N)dQFgrk/]b]eR1MKYq[o.&Dl9AS$##@e[A+r!Ip)CZ#t_Es$4!_OwvEUcE/SgIZh4N;FlWyJfcb%t!1.aTrd%-^R-iv#i7f_+KB:Cb3,*QLC2:]%rQ:wTo[dC=J63@OPa+f4Dt+5[lVSpg81&cvqL-!!00AAx7v56v6;6-D^)FE&Zv-uZs#_4MQI7ZfyNwff5Y-lrc0n3*a1Jf7*Kmr5h?W@7ZLfUkQ1Sl*!iGsC8vd]p61UzTwenim;=PZ(m]v+TB0_UAEFC1~ZT;Tl,iVu;.Ac_rQzn_yXAP58wB]2aUqg2c:%$JThjw]kf5zoizY09SH2oNj/$*x:?2-jS#910@ZfN*]wXgcccGoZfB!+c3[66.[G?%%f-AsDgEZ4_Q$Q?O$yfUNzx(wroR*a#LbB/ML7OM[)@@jNj.Yl8%L9=/H*2q.5$iYO0XSSFA@3iTa&P*z$]aD9RF5MVFCRIUPx.Y?$HtFxMwj!/PVXBD~610q?~j_7;&n*l=@kOMpYMKcMeRBZnPCc-ed)YS,FXcG~^LhdF3,?-fS=DX(R3#+_$JCtY:KzURK#lYeMw+BXLFu2TK*i^;16^3vA4ifr;i!ZWd8IDg.oe4/!T+(d7B#59Cx$)Fl#iOq@Pt7j+fcvR]xg1G+8zbjhP#n0uL;h(A#]Q52EdsQ6itOfPVmFA2NU+&4&4_+k1Pxw#ukrC(gT]bEDMUT@iy%x1d0MICuXIt@S$G7Lvt3NA-I9^r2;9=yA9v$2Z_M@$$7wDc:yPLm8R]~nM%;J?NK5oza[_Ec&?ug[i1?eYVA-V[EoKxZM2e_*=$hbJi8)2Tu:OF,Gs:d(hc-;8rR@)Zjd-%~@x5/Pm50VJ2.y(r3JYLB/_m8jieqfu#zg2cS%FNpxVnh)eJZDGStO*YtqW&ZJr0]n!2Lg:2bJM;B93BC].Z84?~qolQX]VI*,5S-eD8bsSYcQM[9.KUsR]9UqnGeO)1,d%U!~vY-30^0ZqHi[!KrtPYSUU+R4iaL%]Ga*MX(49v2lu7Q^Ew6#%!-bh[(7=/y~C$JV&x&B@IFwUd9UM*Y=aT:gUgk*$Y*vl(RWS5aixFQE9i^CbbbFcnat16rgc.rz+Sv([hTdXcqrd)O_d?*]sreaNlPGwPwee8Yv.1+P:z;7TcVUjiK@9;kvWd#?*)ir#Lr=Y~%5-8(8AsiAqOc(*[Hm=~.YI8?7Q2/KU4i1kN7LzG[n]a-OT&#cG:5Q,3E0g_VRK1rA2(oC_&z*E6;Qzsilq+jWfD)~2+H^G?TBK%JC,QplE&de1lMhr?7Myd3yKV=~1q=6?/]JGtL^p,Xk@&9tq?Mx2i00sNSqBeQZo7W?uFJ1^$a-K*?~0HA8k[xFHRf6w6[vS.2F4cN:Ty1*9*tw_Q:meG0+FW/iFbqlNB/^G/Ce[_FLjz+a2fE-?Xe7.0el3lw5O.P5Fq8E5dc?v?k*+EvygC?%27OQy(*)/s5vnaNVAx.%OPU:%P9,!V*c+=^7Ue]R8TydZSJ/ZQt2![ZZuPOVqG^SMRno.8hA4#nGA/gTg:9f*D2^S]_:W)(u&wF(mWl^1*SJ]bE/&hXckSd%#:jBUM(CWAXlXH4@bp;zuv2RxT3-ll#j3r5QsAQ!Yuo6Q$!~h*D;$SvLqO+W4d4R*rH7%NY,w2kvVXxt!@SmmK^0uHvCL2^CPPO_?43llrpko&/.ra!m-0hDdS5Vf1$g#N!vdj:?hvLQx-0i,^f!mth,/VChAcH!4E:TWRrC/y4;Fw7v7lO6-&*JPc]oxvT[Wq^9L/J1==$eLCY+K1cxc]dqL?~@25a,V]2MY8a;!DOYsdO40;;soC)CfUt&,~5%vL?[xd@?8O3l-%#B_4-NN7F8!(NoWuSmeFXtKk,$x(-*P(0D%7tCnoEE[zgq/j[P58Y.:W@CHe[HfgiVy@?GJe4E#,gz^NXBi4/zY(kbVLSR)eNR7x9*mQ0yL-[]h&@t;v,@VeCXvDURMWwZ[u2YJ=E01;2?g~yo$%.jL0z+J8jM9%[(aaVgGiUVSGQM+3%I8w=dNHMF&+YNj8HYr?E$K#@[LSJh6=k*P1zDl3l5F#,9-7RpEjHAbVe1Qz/bd?(tt5wz;~G^cE&-M~s^s*xb(g;[)hIr#4qO$5k.Yi_iI9/(4gg6Q]e;YE#DfICyrbVZ!Jvqj&#VhzLTzHy?!?wCEFqF~7&=,NSc9JsyK,nk0Rj%,MrkYn;SBt^(GA)+Hevq6V#w*LuJNVS000]d9CCKRmH#a)#dZ*XanV)^&C&Ti2-_SkB$EnLYyr;GV8oDSn.+~HFfaWyml#J,WX;.3=~QN&R+1cyQjL1;uy4NXo=Ubu8p~e7SY;CH)tJJ1I8N;sh=IPaE(=N-O27aRvT$J]&$9%XJhk2*OP:yvdpx(7PJ1B:*d!^mZu)rzLH@I9q.;JODUKl6a-lEWtJ&6H4SE2XBakOX1O8gqJQL0g=u~h%Q)8;FJ!U+:U-zl%Ih-[WdkMShoCxRXmZ(4sv]e^AB4?G*N~qY+J!?_EO(fdKb9/%Kd]1Eg*j~Y83_,Y$mc/f:[/.llg@(4l4&wd]]!&h$6nylw8hWYybk)C]5v6n:x+jRq!t4nKT+UN7B6IDY&QP9M:6zhtvKexgxwoAvBlCksI3wXawzkoFA[5c//TA9WUHvze1~_L](RfitkvIW8MhcqvT2qQ9VSD4=+dcMR[S,?Dta6E.zE~,j]6bG)aAcUT$p/@$UcC+dP+A_Y*5.0ch-OrDP:*JX![ULFHRcw;HN;t=8xR998$nrwS%lQ4(;PKXAJ&=sLjh7SA;-c*8xV(&?6ci/=q,%?Y(xu~7]3DeGU5/oTu&JKD5jJD4R~W:w4euI0brleOO&_FgsX[w-]qDG;E_LFW.M+,D,l,(2ww.+m)c[i185l#EHzEWV$d0pvBpv#W/l,.z1(0m00-^^!;dvN/NZyVSi(dSZBaPESdKWx&SYlyl2]cswoW3h*DoAS]7)Aapra#g0wMrFc-cv];rSFjS[l]w0*K2Znj,cHIJnX_w_A#-/4v3ib#(zBABBouk*R6WcIx51(Cm=qKT=(XDhM?9-ix^NCk=V#7fp0q:]=gfY5+lEl0*UUz5oOoX/Kujj_agswvY[(YEc3Rt-/(@KpZ0aqcn+xmXrX(5efkoP3nUL;lW]=U1dC*0~ce+T4tLiQ:alWh[-~?]3KKZyZW1c2VUk/X[_-!IthwGQYGZx5eclj%6FmwfJu,0fDp=x*%TKP(Et5z!tG$zb^?:T4d%R_aX.*IY9Vo%&Yj,.rJN?:RL,[+O@r/TCC:KP#&1*nubv#wdp4vmTK?fLW.&Sk+[jsX6+1sC+&/0+d[-TW[UrSNOExP=AqiNZjW&m]9T0,61V4:3UIl5X.RCUomb]rB1Z-s;+y4HZl@dfY;VG)2FqDf%dR^?=x0Q%6NT/JR/n(?C94^d76C/r4xrI;z/6p760qCi&FuCZGea7o_pAB,75zx(Ad&KR=U(:M0U%2~4HgI19w6)kUxkC%(jxTq-PEl^EAC]C_AKm#qsZPBqY5.@i&;u(/^NXu!azGJ@uf)6Mg3^NLBQNwh.+uj.f8Yo[mSA6C:gjlZG]8Cwk];UxNXd!p@3c/O+-V5#)b[iap1B1+T&h3l!m;Wc&pNd%%#QGp0oq^T3_@0YYrww4w]!Ba6!XT^5D?x%U9Y=fynJ4AXyO+N]4FJ:.UZ[5cVAMq0O35%mQid22OtPyMi$4PV+9T,w[#-)nx%av]N93[&=qeuZZn]Eh_%N%f84x;I27x7peUKKVqPJCtYjpvVOgGSDN2qNIw=6Vn9!*B?@[LOi!~c#p?BhX7a=1g5nrxa=LNO^67o]H:PHBUpoW;7yeK!m7!j(*N,@)JqcdQ?MyQ;K6Cw^W7czMxZyd]u1a5R(J0F0EI2_=^NSPuBF/G$[56(jf&WFXdQM:&Aa/(8dcZHQ=dfSq/MC3Oz(rGeI=$25+m];[C7yJZnp_qXND;6e0c]_$@G#$c/Q+HLD^NVX%lo]Da)0Ui^&RoY]U4)X[vvG8~46.+XLzN6KoC]oI*!WtF4TXE@]&?q+YkO,V)lWGtg+roJNjv$n*iIx)4+n&vqehTm;(6n2@!cCnq)BtF5::V09)O8uuxZ,TW+n]8COx6,M^[5fNgJAD7_#zGp1O*%[[vU^)x)69ru$M*Ax4YTO~DizB9_rkM8eKNmu:hEipL1H[?:0~-WE#i3RZNgz0$B:G:HI]%/#VJMS_9Kw_+cT.KvzW)/4Ko;IgG@r62$Ok%bTG$cxWNS:E$(*kmo$?tm9+PDT@B8nz,wnYw2Jc8oO]c~K.bWe,r?-fpD;?,qW$z!w@Fk3JJ7^K=*[MxvB^E5R,fy1iMc-j_%]Y-T#-hW+Ve#7pe!AgyHUH9*3dtJ4lx)QSHrFvMi^$2%*65PEs(E@.QjuRWPy-N]*IPw6u$K?hSs375mn03f5vZfjJb,&xtI*]!iOX~[5FOt4,eF(X/qoFo=y32%cR-E@BO;DA:)#l.cEiDlL+P#?dPU,Z3ZSlr^,MyC][RndwA#jaB.q?*-G)qz=A&^*F~a^~k1nE2Yq2+uML#t@Qdzzu8IGo8QjxxworgCko^+o!uAO]N#djug)1w!QQL5gGvSfM=XVKng1HS(wx)Hr97)bZKu+nR7,5Q!EyW4oTOb.p~7X09)h5yCqHs[aYO??K(mlp-~o[mIeL+SN$wo)i*l]OQ)7A0h]UpUgix4mQkI%vfiA/!6DFPNl@[lWXbDoZoE.V=.wZaYb[xtqrcgRM$JD]!k#Hv2]x=SL)X5AoJ,!_5s^,s56%[tF8=E=x$Sffl+oWtL_inJrcB2h$e&(;o4~pteGvatTcG2,woAcui?lmo$$=Kqaqe^Sa)Cu55FR;Mol&XWS;&PuH,~+k)0fl/j]CQ=dZ(K]nhgks$q17h6e4av[#OIs:-VClR%e51Dllq91.~$PhQI(e^47tgC]0MTlFp2iT),Jc/)y)m0080R2Ip)5RDT2!)VfCwPp]YkEMj![B6SyyJDZ?AX21s#4M+tFQip&&p6%7=Z,PX~&K#e4*a,nBHn:+@x*bmK9IM&IG-9?-G]LfrzYkkTeE,hwL19:[&azV)UURz%:-M1)2p19~1TXDgJxHWbw.mB6dGjOws$2dFt/U#Xp/scJW:-%vMPJ0MqvwAQx!Q-qEK&7s(?P7C4J[i[mz^N@+GkWNTm4r7Hafru9^04sLK)/4/lqr=/$4GNYY&db]XQpZ!*XGDCoA,?4dXSCasfz*W~yihlt(?w/X:8wT,de8p/ZkY5C8orc38?i6pxe:LG[%Kmn8TB;qk[sHgQSv=jzA$7XQ/SmJI~T?=IE:E%K?v+![%#eM%jFK0l.ZFbbQ6kPae0IYHLTw6MrJA&N?6hpZ7c%)q7SeY+rECq$1KM,,!A+??C:@%-N8[l9$z*R5zgYa5bqk.4yyK^^44P6]/O=q7FR$F1/#lU0JpCNrMS6!+e,eDm!p#S,~zeX@CX?1Q9J/SJ?Ztl+Oz2?B3rw.%2k=97P*mNgRrg)tss0g^?#5FjUj0o%tAN4HM$(HOHwbna?;ZyrMFR;_4&HYavUE;6$X+RKaLPJS8AN1(VHc)hbxL8!.L2u*+q1kfQY0m7A#WdK0]B8,9ioaLfSi]beL9=.2NlTDzcL;ksBt3XKxZLoxUv@LF6sC9wX+#s^BLPy?NuSslwXaI0CK^t2;E7/$TQO6QKkt5/c7N8i[Xtp=L2j2[gyF]Ed4)7r![%@!8i/r9p93wIF$WX/r=QXrw/mjYwTWQiFQ(,;u!33]?KF3!bmyRgzCHQlr?FbL1Y9VHcN&pccE($~tq4s@t:x^rhM][**L~])u2DN~In9pNQ?OXop9RluxrfnhOtro?a1N1~rh%n*W/HzroG)S)t)k$fk!9mwF3rQu(!^l2Zm]/]#OavShbi4!GDDiNbCIS%!c/-**w9)]aM3[(Kf&)s(dIUsH5JkkmHD2UVH7L%th9tm2No4HM8Fe5V2u8wESOlZVj8SF6g*muoAdtk*]mvfe6DBF9tH?cYo,bwPSRhsZ+_UZR(slXF0u;weOW+VX^3)B~q=1JwAGA-ilD6L??7jRboN[n:1OQmuF34h#s#,&6,.Yk]T+5QH*iH@Zq~x+l*bMks-xZ$MeDPCt6$MqW00RXMB9yX,)qplb3YTL8oDObwx_J40KmY4o9*fLMo8LnBOQ#gFVae.t4u0).5uq%kv=cY%+YfC~8U^Co5v*HuxN/_pVv9aE&WgF]cb?9fZ=#.NZ6~E.sIr=jDX9vnfB(GKwy4=KDc=]]ExQc?FenMuo*UdbUG*@V0SnU#tfs]^vl%RV&qD[r.5fe!C0l5sJ1Br4/uR]:X4CtL87eNDt=ov7,~z)MSXmy!,T(i[ur:$~k7ChNB,TJiyZ#q&Z$s+lgf~KjDU(prBmy=;2Y~n#+BCDCDe5svc.S*%v?M0Aw@nEZ,87/7;BLJ]l#(g9m-G(QQ8eDW=C~A/z_HE.jUE^0V+1r(jhyTh]2jHPw[;F8YLWnp2a3,ONHLFX,S5i2$:i~iJM^0=uCNds3^dm,)iJ%2oV4oKs%s)Se;wQzJM[?NG~&%(LkNK+Z#MDksaL$T:a2lkpMQ3uWWDPU0cfoP4hPiS1Q5UgFkX^V#vu/oKQOMyP8~,(V7-@F$M0iKBpOv~;-k$/ASBfC/mB?6r2&uOV1AG8wg3bTg(F!0:m;sS6H]AZ9eb*+qDmK+;tv3Z-Ap7%ucO+f4[GhwCAXAq8;I-lEYEgP6o:x&CSyjq]YTElfnXoah]zp-#^j9vTiVR~s/ELTVTLjw3)e-=r;3DDz2X5Cz6ZE1Ky=8!ck0,A0J2dViQ51G@+6lJTs*HDy-$JQcV]E6)9cSC39K6+G8:t&BN!Ozc4TAG&SaBZ*i/c)jR0.zD4zGvDJuY&rd!a$IkO;zs)083j6z?QJNRQTR)_bk[mMx~-DLNcj.5j/f8(qul.q4dQ68v8A9BB_d)XDl6A$42u39[#DtEoFtH_~py5sCBh:WTLysp2,fE*5z7@AU=XkAD@#FXHp:)M[YPX%aqVR)Y/P63xssw3M~^4;$+!SVvZI_bmc0)(;mY.?BG9K1oT0w$@kw,Iv?%y3UX,F~,N/,.j#r~nAg:dg(viVE8)j6*Sm-_^bFs0X6iV+aQf9!-K^WiY,mHmiqx4YC]Igrh7Bz,Y1mq+l)_8@*O1BsQXMA2%M]kSrK#Az?bOM)E^bNUfD_qz7R]mw~PbeWouP0FaSL#mZcet+m9KC-n[AhQcI~6xR^$SrQqQ#$[YV5Rb4:VII%]&;+&/Qc^ZTv+6JaZH?_nxCLf:z$mQ?Y0=*sUO$^1+z7~#031&)JgjL(44bSmL,Z58hA_%Zjw=~dc/Co9fgji]Fc1iLh)RG2BK9b?a.~j/6eqlfM-D^30EjSdc^0*eovt7v5e@/qMJ,nV*Wf3~s@+A$y#5*;TTy$Vm-TX.e,6/4jiEm?L4P:4^FO?OSaZ&RD~Vl/V-k=EwkUvs8j;ydXMcPs0Bc5?tK6rN2)2+1,~x3827xTpn%F!dqqJ#t6@%6$BGyYWMTe+~Zx&3PY?lqc8iGvhU]G2PPDOX_Z1+?I&Ug7HDi/sV0m/o5lEP[E(Jv&/nt.B+D25*iay?Be%ZY$F1DjxweM3*NBIE=D[=n,Q4ICuptTE(iiE%&)TO[n,Ouvc/lSDAvl:XMpL!^]:m=OU_c87)~S-$KvHYlDMCg8[eYGpSv0=ae7KI&j1S;5zwjs+NWpTP/A3p0%LQfDB6=_Wtuoc*JdA[_ZyG&)RG,Pk*n%?MyO]uU0L!Z7RnA[[ooTEiVFC(yHqTzXzqy;=PQ98/0izv;_7(^UI5%3r[!.0?N?]QWz+lELYSUcpEtMw*0ewCHS1vdynXAw3@?*ca!Ap*R(6G&*oua8178y!gAE^B*ApPEl^DiMteHu~VoYRYn?gg+[9fwzwpY^A)h#=G+bJzYeo9x^;x2.mVjE?Njgj(y7VeR4Xv5?zfQsOS=PrCb@I^tBS#$H2B4^WW5^E9jBvPOE.FBI[jOM0y1P#^JCAXYw$?Y[o@dKIrclI@b;47z^c;*Dc)Pmsr]F;0FnYqTQBIGh?%6A;O=6%!ljl^YU=u@,kCxeLo-jXQEUJM7d&E;LdT7S+Bf?4)PQVGO+w$Nl?!Tf5u5,051X*;*&t(-r=5c#,t!cpIGy$TX%IN_2(n?P:^r^m=FT~6r#oOftI%f9b3Z~]z(w=?qM*m;zasGKR6,;]@8hrO$=[HtSf256g@z$#K0?lIUwV5,Bp:AraQ4nbKFpM!]mTSxy1TbJ09^urNLLNY2y%2:dtHQFo_TaVLk(6H3WWY,O@($Kh,KJ2%l,V-8mS.W-+*!L@Ppmlr7xB[5ESlYhFv_Ory(%j1ag:KG22@n;l(]NCjE]7GOnIqK(tB/earL:NB]go2*erLq-S*/k^+L~uAJg0V27ZZ[t-Vpp!J/2M?P!=(xUL:,D14u+Y+:v)?.uyrvhGOi5.cmu(N7/Rg!Slpa2IQooc]PiLEvF;F~TA1;^^QbVPoMhQ.(NB=NMb+v7Y;;bUJz)W%$oKFDFple@vz#4@00.5WxEG.k@-Mh-v0A#cB36M!=,]HKS]&-Tkf&6Ac3MAFl6iCq8nD;pRd(hl6Av*VhyQTe!aZ~Yf*BF[uOT-anp=DX*:A)d*Z*Q6?Luk,o$7(jtgoQEOjhiF1-kx5D[,3=!2l+rNluPL+R([j[ui9l9YzEah%yjf*n[txsCOjt@KYCR)gU2Pn6Qfkv~X,:XaJdiXB$N!v_Q%S/MdsM0M;xYFkIfjG926bBPnH.(Qt1o_&WQTEU$gBjHb4c;V1pkg&QE7[EN18ru[gjZ!sHGqGCK3J,0BZ$*C3q.K,OCd/y:7C^,;*^V(DJ4MQ,!+z=5S$#h#twEIz5tV=95%T%LJFzV^OZydDY,6B^9iD2wI@bN1uOh5#1vJLP26,vTY/1RABBVl%P&0AU0Yba&cgs=Czj1R$PF(m=gf9G__#[7Mc[)hZ/cYF!D5B:-XI+6$$+czbt$S#d2s+!#^O!;x[SZGbLTI95.?EL_eZwc9$La3:,61@YK;yk,.tt&n8Gdm*]D4Uo29^qFS4T5]1kbds_kaQ2e?+*~@eeKmand5KE@&Dmg0OnGnL0@B%avAtQ0XMwfbOrnuej6jXptXhqG:Bos/Wh3]&-LC@F/=)wlK9oh/a[%@!fkiUZV[2IzfJ%4fJ+yr3$aW4P/rgA6r/v2$SO_*KA&.bAIY]_)G0bTwP[_FvM/i]HF:aoQIPotNf^Hi;/Qfs_SFsYFjH7351w)AWn@/4o9ajrZv[MD=MMPFE!7t~uA1A&l-gAhmJfI;#8k,yK*zz8A6dz3n?LVI^HghTe/00RPIM+RvuE/1_l:*R$ljjq+V?B*0q4~%/&zyJU_nRs$[!oRn@XmDJ(O-eL:9hn7Cjoh[lO!$@0rK^ud7u$[HCH?vM3q=m:rFoi*VDyoDvDVhWhx*lC7GYs;0Nb0d/-&4et2$y@L=TruaLc,LK9U9i!I%cBEx+L)Mt_eyb+AccA]J_Q4CZ,Z4ICi)wT3ks,U.:PpnK5D//uW-(-RfwG:Ezhe,TM.9.qqB%GU@f2=s^cSou^H0^x]D#Xn:z9VRAtUs--uML41+*)WDl3@Ne9PJ4*PhnpHkBejQT2?muQR%g+^ov?ZI&PVr4AwU-JK%+2oujWB!?=7*C&sataIirzL12Ea%LDQqG!n2Kf;LKBiR&VBM,$cddB8CmIrfN3wsH^7l@=9Xy!DKTdjA*DuEz]gC/=,nyt:&/@col;cE!v,ak2XYBFXbl=(Xo181[-0hpwLf%;aY3E+pSO&T=S;abS0!Tuz#flVQ/=Q??oW.F5])KB#!-7phP07HoEguU5u9L(@TZKZ_zZTbPFO0j8?O61yIr7u5wS=:Z%4fD9K8$lcwoGRhA@4%q#q?3&e&:r$KV?SP9Ms7P@%wf?QiDr$q8OALS$b8a@(~DHD#yq:EQxf;zqHsD:O/f=3wKA_0A*hG,;$)0zwx0!y87)if0l5#,tFNRS]c05z;2i8zK^VJjjE.dk3pM-apzSAd;0+z[m)z*GOn*dQtY!Xa_Noh5[jKHjN!2Zi6(INie[L5TQ01$ICwO8Fbc0Z4TH1v~*q0m45Z$p8xgNnTu~zI6*+1!+IBH*En;0Z_Z$F_54mq6l9Jr3+eOMgn+L#alt5KWa6x#i1)814c-(=6-ur,s=wH3ZwMD6kn^YjEUaFVo4JM?Q:S2zValIqQNAoNZ4h,.:QJ43AAIz:WfF,uZ0j#b4oS9paBE9Kmjqq5S]/ih)ZRTB4#0A&1B=RLXi+%5CSCqj8g?IEYkt]n&N[8M4z5I]*x_d-J,G66KxUX9VYi(JO~?-5LmkrMg;rp1O_v,iG0?R+7RDi+HN8^0w@cxDk,MFLr]qdg%RG]T2KK=0oWi[)V.;jaC/[jJP&YkX?TjjA!zvYITLG8s@rU8EC~RhH^A*e:.Q%w38t70w/b)Gc4Z?70K6u~x:lD7Cj!ma)[0?qNPnJs31M*I0Stn=OR_TFE~(=7#Q;?@v@ZyY!&o&kNYTz4l4.UgxQd35Zg,xz8HPbqs*./CYD3L/U(JlHryiL^U?xqWT3gf;Aq%O%zF@gt0of^FN$7w,FQz&[G0e%tpqCt0SQ%FOBfMcVpxH54x/FB/f~Sk]?#4B9Lx6*;/)rtSwK9hvPrMz)wPD$LN-3?V&,vyz!f%o!byx]&vgDbAXQD&$Z]VjsvVZ:v2uur~5B#25M4pHoCvHV50!~_X;?GYA*_-9He8k*.DDlN5)+1%SIYqzyW;,;2G~oH9HcCUUB$qEJ#$Tb_?zG?Y#)dEdH@DJ13$IA0cx4b7/!Io/i]5]yfq0JI[Y-k]r.~aK29JzrJ]Pm),+o6b53S[_RhYMp1P]/5ZJyCspa$ftQHVf?k[bUS76LS+l:-*uI2DL;=SH^-pbRBJ33:mBfBIdc$$FuC5nv&S;/wHJ.y,d1SZEkF-jM1b24p0aSw*k]pOImTy/4YC#Wr52W@mrzdLoI3?1iIz.^QBh+#SM7yc3pME[ItQR;g?4L~3gZq1vWP9+chyM2mrGaFyEa%tNH-le5xEz?FGXxVG9db~~4s2(qZmQ2JxA$]vC_M604M/$[fLf3e4]/:1dBC=Pwa!A9pren+B[?/ccb&m9!FRX?iuFaU[?]At-^92:vsDQ8Xa/4@a/mjMW#??Rs5U!)xfUV,;I:4idsrAvZFbgDUP2V+)/*Dg%wob)deIBd@Df8Wkp1VEjX9?c/j*H+rMdvJi2N4,w0h4!5cx.u)@Y3~WWXd0j@ls+%k7zJ[5r[31b1RWlM(kh]1uOt3hXnJ!/0syF?rhgzUBBII-F9x?!to~xgPgL#JnY%J#5A5q4*fL&1&@Tvp3V(f-B&AedG7Ams-0,ul8lbo%cy+gAXu06f2tcA2QP,z70r#6(u;N0_kWTJWG_*rmo@B&~qRwRu2rm+$(@(fmL70#+UsGW%Ty0:);]d4N8#StqoBC69QU4Ek:;Hb]qK9g94CSAr;GmWpZ=VJgWV^Q^v]56;%*XKHQKpV#bi_*v&G?WHup*(qq4Ze)Q#/S:&rzC=]~j(7WLhalSYHZ2nJW6o]Va4MG:F2^5%TlS!HKf%;MklPyihqlLw1-2c$3:JfeZm4ddf1W&.)%?i7M+S9c0h@W6i5AbU6T?h/LJpc/qG!#=9D.xV-:ZExvYRA*M&-O_&lJSOuwpUq%lCPIOAdA^EF^aulzD#/S.)N++wm:M1jE01rP:%M8#8aap4E3(#a*ppnG;55iSBIuf?~mU&N=HehqFkJeC7IwyJ6p^PJTjzq79.!.bR@31F%+X:88z05XB,Kpd[N$rn,vv_]E.q!ytD_d5zJ@Xc]iRL-lOv@]4gO_%/Y&-lQ:G9f2BxC6g6zANr85c2&-2mW;2QP)zwib5CnyKS[/2IX*zD/&Lfgil@rTD@wNx#$SM^QaeiM~ZRnElRI4k+%FPuhVjeOCx~F7S9#Iy^)@A/5K.=tCW[,=rz#GCg*W9,997,K1jPx/zAfP4gkiQNfi-JOnJ7N1IndA[RulZ[gP^I#])iO+8;V0t9zk4y&*QOk.b[prPiL%nDN$no9rx5Q:lyy#q%Afx,r/e9JC31MHj6006,N9G$QLu5gI~7ghcIa_v7j9iJo,jd93UveszO02R&Sd9(;eptb+p2Jk,CLz@G~,E9GDHQ_HtijLql@?W_so_67/;u3@q5eImSffli6A8X$fMt97jR~!ra4SlvUlCS?-5Qw8kI=(4qdl~GnKo6mtK_Hc@);C%V4R]M3!NMiW3P/5Rtq#krmhLDMkcd:N(GIDe@5-W9X[QM@*Xk%ua$0AM0QA$m5ERJkbt&6!KxLt%bkjV,xqugs0F$$7LY,wqBuWu2P(5;D-#IaTjFIXjMaY~bWj2mZOpl%l0jFbMA33gY+OFvAi0I.(kB]XK(@jO_XWKPP(X+O:gn#GQ%?+k$T9/6C1!lnhb0zM~,SmM+$Q@C~iQS8ckxz^PUmu]p9vX6im(:F?@lD,k6)HkZ]oJ-~2q98GtUz0]stZu9i8QrB:K=XTTFuF2(RkIcML#hNdP1BH#Xea]K9D%od^*!+XV?gi&K*=Y-Ki^HrNudU1y5.w3o$uk-rRdCVTVsil,jva0ERR6qu7A:1u]Q;vt,[o-qafXfRGR/BB;SzV+G@px8(@xo)M_*nm[v^F^[1&4YSuAP]3UbCqY^@A-Nv01Sfz55%3V1bM$sT0Urf&!~p-LOR^YE2aObB=Bt(XKAen1-3t8C@NwQ4PXP.y@kMd!TSGBHPtW8kNQjF,Yd_jv#~4.Mj0CtA)wY7Bw5ed35svNJRmK]&6Ou9HPw*I.51:E=b.wuLi=B@g-y1@RDgb7fNIUcL!~lb,2+zm[H6vU!UO1yRm_Hcn9^a,6Ko@5gpu;6*Y80cZn;PQ^M,*)FtFJxw1MG2e6p^n&(lTJZqKr.RqS_XJc,W*_wKK~[C61KvM2mLKy5,taCk-~3&x(O*1%[FnVt5KY0DEa*%@p1g!YFB=z_jfQKo$jB)@=k8YI#8ku$^#:xRe3_n=(v6z_sl(K#V5sCbNR3qyRvg(5*vmpKI4NGa9Q94V-GH[*kFuAd$&mX$C=?LZrojs)~=n-&zIp1PZ?~nfN.eYA)ML!e.3m)Zgu-&fJWH6@b:IS%NbQ&,eo5Gflxj?FC:DfT6HBF.=2zHv[K?E!a?UGu%S)9w08/mdUlV84VSj^4edDqMnuOQgkT!wLvvLQ2.~wJa^=;9vO]_zBSVO#$/2UTUrO*NB]iXQBjGBVU#Iqpx%7T,p+M1dv2o45WuA@#xC9i.*JR8t/Z&9y%2]mgg&!jkzg~ONS(WPFp,JT+Em0RODQIb[t_0H9zP141&;Ojg&X!]P(j8ik[~7R/!n#w*.%l20&jc?FNj3#os:X45laahm=1(*ZtZ=(aOxrh3Eic[xftn!^5O2b!28f]zBm(0mrG^D9~o4C,U5n0&fF36:3eh7RvV%hvgp-iSos31JqH_/H-SOwZ.~V_GOEBrno&7Qn?^OTk.jN7O]:e^cxFC5N7.p#68.9^uk@8!LMkao@=6(59YC8.#)226S)8yhjoTP2;.^onFR-F-e&wL[2;(#WLO0U1qA^O$jwW@Z+5ndc5s9:2aNpeD3[IMRzWhShvMO.G7l3x6fP&u9cG8pzZyYDvrUt^_VP+$O$GrFA&!):q:E#dt7x6(!wi!l@a@6Ig,Zi)H=aK-8+ix6:(Nj7gETV2uQA5aBfz@5;9$*M3txEQ34v!.D1cT,sRN(4^WO7D;L@SLLYlRnE6YYf8CPYURfp4#yw_Xrcy%q;jMO]=-s/EMY1x$eui8MuTr;3D3mtO%ES5SN)k&/HPUoiF8a1?QC3jhEBX#gRbO;~5#hf(F+t38%+tH7G?OC!I?nYaYw?sfmV[WG$kBM&]K!GCwm22Ege[@CH0YSkir(m5*t$-orjB9[e!0XMc-Q28XT;*1PQDZ.7KAVdyO,^6kbj.5:P.o*FFU9Xl=KYzk3@Bb0f/n^,hp#Rf+r9u,;w;yAs$&2!Nkt,oat?m9rFTjyxr0gzaw0L:Qrzys)7%aNig?[EVQs2M[d;YFa*]Xr(;,]=U:KM7V#8vS!cl_(I-~SQs7[$O.oT&#(ezb&zzzky-?Qr:O0PsvnH2%Gh,k#1z@rL]!DqaoB6zba*MR5G%1b[Id4MK6m#uMqvZcl&Ro,!sgk^Pc0V7A_;/4GKs0513wAPZxS3fJ%-wS0DnS[#Jdao&D^!(C)+HK6i#*8+fGfP@]sY32;c5m[fCCcX]/04U]QM-[?kwQDvvXRaN[ypk6$.9b+D/((Q?UD#Xz]2DS]aJ7^bz#)*+d-0p#!IVb!g_;_zhz/&NZK;p~9kDHuI-k*RE@ko)?Om~x0D9wIgKo[c0P5"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0057Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0057Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0057Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0057 : Input :=
  mkInput 19 0 .bound
    (712845804355904021923198684963797591107083529619221 / 3472222194444444510416666625000000000000000000000000)
    half0057Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0058Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0058Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0058Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0058 : Input :=
  mkInput 19 1 .bound
    (4599352086542199046064815717890141358015570911896010686567702755177919115850930216499 /
      28838485174307033254088702527223972036587581080256665898697560000000000000000000000000)
    half0058Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0059Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0059Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0059Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0059 : Input :=
  mkInput 19 2 .bound
    (44742388142470075344578410885059650728321469122629470845553382456171053528013472221589 /
      270360794453716485345152380185114706763686966225640243668597500000000000000000000000000)
    half0059Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0060Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0060Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0060Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0060 : Input :=
  mkInput 20 0 .bound
    (3179089763065555915083107685875856248291941 / 15624999906250000125000000000000000000000000)
    half0060Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0061Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0061Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0061Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0061 : Input :=
  mkInput 20 1 .bound
    (57636521549592206060949813307945362670293294688725551982307758812908118634971234705777 /
      360481058911140920467619073134781567880686930340812987337195000000000000000000000000000)
    half0061Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0062Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0062Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0062Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0062 : Input :=
  mkInput 20 2 .bound
    (89906302473813801194389715616335294381003278908878162761175558599203894824611 /
      540721591070319336053025289967298801657524403798841500000000000000000000000000)
    half0062Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0063Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0063Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0063Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0063 : Input :=
  mkInput 21 0 .bound
    (1659516290516961998370481826840659 / 7812499968750000000000000000000000)
    half0063Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0064Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0064Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0064Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0064 : Input :=
  mkInput 21 1 .bound
    (244637800090511193988299165945376977483277623964423721696275738189511627000911 /
      1701652527217400236781409925323780918046555765929200625000000000000000000000000)
    half0064Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0065Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0065Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0065Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0065 : Input :=
  mkInput 21 2 .bound
    (22124114620789337493453047677648637848820317205229798695948178774880549064999057493471 /
      141804375991877293112466310673073589636622322406154405641598750000000000000000000000000)
    half0065Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0066Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0066Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0066Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0066 : Input :=
  mkInput 22 0 .bound
    (1775472201287888880524514070794944061115489814543167 / 8333333366666666674999999950000000000000000000000000)
    half0066Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0067Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0067Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0067Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0067 : Input :=
  mkInput 22 1 .bound
    (50420506849283754554440147152833665345883469475340834564666711261082379471357 /
      340330503741827519458220738757708190792174555143800937500000000000000000000000)
    half0067Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0068Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0068Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0068Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0068 : Input :=
  mkInput 22 2 .bound
    (4224109006017143355280208386282058197716439140738089104292565982647303 / 27226440435478403734049677770865044117699185000000000000000000000000000)
    half0068Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0069Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0069Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0069Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0069 : Input :=
  mkInput 23 0 .bound
    (8783144171057071766463465844109272693079797591707097 / 41666666333333334124999999500000000000000000000000000)
    half0069Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0070Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0070Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0070Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0070 : Input :=
  mkInput 23 1 .bound
    (40509380270321619504572861918825192518512526878197859830528406449447357976917 /
      272264402721197611756321364008824280635546275486721000000000000000000000000000)
    half0070Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0071Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0071Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0071Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0071 : Input :=
  mkInput 23 2 .bound
    (16355487719679839366701809605217632431396490332948177566540515159143129652063 /
      104717078179125546123600241671793588593226955881551000000000000000000000000000)
    half0071Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0072Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0072Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0072Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0072 : Input :=
  mkInput 24 0 .bound
    (626303565449149334703675861232431722589259 / 3333333303333333400000000000000000000000000)
    half0072Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0057, half0057Geometry⟩,
  ⟨half0058, half0058Geometry⟩,
  ⟨half0059, half0059Geometry⟩,
  ⟨half0060, half0060Geometry⟩,
  ⟨half0061, half0061Geometry⟩,
  ⟨half0062, half0062Geometry⟩,
  ⟨half0063, half0063Geometry⟩,
  ⟨half0064, half0064Geometry⟩,
  ⟨half0065, half0065Geometry⟩,
  ⟨half0066, half0066Geometry⟩,
  ⟨half0067, half0067Geometry⟩,
  ⟨half0068, half0068Geometry⟩,
  ⟨half0069, half0069Geometry⟩,
  ⟨half0070, half0070Geometry⟩,
  ⟨half0071, half0071Geometry⟩,
  ⟨half0072, half0072Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0057_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0057, half0057Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0057_check : half0057.check = true := half0057_accepted.1
theorem half0057_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0057Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0057Rows = true := half0057_accepted.2.1
theorem half0057_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0057Geometry half0057 = true := half0057_accepted.2.2.1
theorem half0057_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0057Geometry = true := half0057_accepted.2.2.2.1
theorem half0057_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0057 = true := half0057_accepted.2.2.2.2
theorem half0057_source_rows : half0057Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0057Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0057_source_check

private theorem half0058_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0058, half0058Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0058_check : half0058.check = true := half0058_accepted.1
theorem half0058_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0058Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0058Rows = true := half0058_accepted.2.1
theorem half0058_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0058Geometry half0058 = true := half0058_accepted.2.2.1
theorem half0058_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0058Geometry = true := half0058_accepted.2.2.2.1
theorem half0058_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0058 = true := half0058_accepted.2.2.2.2
theorem half0058_source_rows : half0058Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0058Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0058_source_check

private theorem half0059_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0059, half0059Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0059_check : half0059.check = true := half0059_accepted.1
theorem half0059_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0059Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0059Rows = true := half0059_accepted.2.1
theorem half0059_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0059Geometry half0059 = true := half0059_accepted.2.2.1
theorem half0059_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0059Geometry = true := half0059_accepted.2.2.2.1
theorem half0059_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0059 = true := half0059_accepted.2.2.2.2
theorem half0059_source_rows : half0059Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0059Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0059_source_check

private theorem half0060_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0060, half0060Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0060_check : half0060.check = true := half0060_accepted.1
theorem half0060_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0060Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0060Rows = true := half0060_accepted.2.1
theorem half0060_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0060Geometry half0060 = true := half0060_accepted.2.2.1
theorem half0060_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0060Geometry = true := half0060_accepted.2.2.2.1
theorem half0060_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0060 = true := half0060_accepted.2.2.2.2
theorem half0060_source_rows : half0060Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0060Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0060_source_check

private theorem half0061_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0061, half0061Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0061_check : half0061.check = true := half0061_accepted.1
theorem half0061_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0061Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0061Rows = true := half0061_accepted.2.1
theorem half0061_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0061Geometry half0061 = true := half0061_accepted.2.2.1
theorem half0061_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0061Geometry = true := half0061_accepted.2.2.2.1
theorem half0061_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0061 = true := half0061_accepted.2.2.2.2
theorem half0061_source_rows : half0061Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0061Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0061_source_check

private theorem half0062_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0062, half0062Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0062_check : half0062.check = true := half0062_accepted.1
theorem half0062_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0062Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0062Rows = true := half0062_accepted.2.1
theorem half0062_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0062Geometry half0062 = true := half0062_accepted.2.2.1
theorem half0062_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0062Geometry = true := half0062_accepted.2.2.2.1
theorem half0062_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0062 = true := half0062_accepted.2.2.2.2
theorem half0062_source_rows : half0062Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0062Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0062_source_check

private theorem half0063_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0063, half0063Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0063_check : half0063.check = true := half0063_accepted.1
theorem half0063_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0063Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0063Rows = true := half0063_accepted.2.1
theorem half0063_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0063Geometry half0063 = true := half0063_accepted.2.2.1
theorem half0063_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0063Geometry = true := half0063_accepted.2.2.2.1
theorem half0063_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0063 = true := half0063_accepted.2.2.2.2
theorem half0063_source_rows : half0063Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0063Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0063_source_check

private theorem half0064_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0064, half0064Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0064_check : half0064.check = true := half0064_accepted.1
theorem half0064_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0064Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0064Rows = true := half0064_accepted.2.1
theorem half0064_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0064Geometry half0064 = true := half0064_accepted.2.2.1
theorem half0064_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0064Geometry = true := half0064_accepted.2.2.2.1
theorem half0064_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0064 = true := half0064_accepted.2.2.2.2
theorem half0064_source_rows : half0064Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0064Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0064_source_check

private theorem half0065_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0065, half0065Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0065_check : half0065.check = true := half0065_accepted.1
theorem half0065_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0065Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0065Rows = true := half0065_accepted.2.1
theorem half0065_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0065Geometry half0065 = true := half0065_accepted.2.2.1
theorem half0065_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0065Geometry = true := half0065_accepted.2.2.2.1
theorem half0065_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0065 = true := half0065_accepted.2.2.2.2
theorem half0065_source_rows : half0065Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0065Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0065_source_check

private theorem half0066_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0066, half0066Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0066_check : half0066.check = true := half0066_accepted.1
theorem half0066_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0066Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0066Rows = true := half0066_accepted.2.1
theorem half0066_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0066Geometry half0066 = true := half0066_accepted.2.2.1
theorem half0066_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0066Geometry = true := half0066_accepted.2.2.2.1
theorem half0066_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0066 = true := half0066_accepted.2.2.2.2
theorem half0066_source_rows : half0066Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0066Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0066_source_check

private theorem half0067_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0067, half0067Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0067_check : half0067.check = true := half0067_accepted.1
theorem half0067_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0067Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0067Rows = true := half0067_accepted.2.1
theorem half0067_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0067Geometry half0067 = true := half0067_accepted.2.2.1
theorem half0067_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0067Geometry = true := half0067_accepted.2.2.2.1
theorem half0067_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0067 = true := half0067_accepted.2.2.2.2
theorem half0067_source_rows : half0067Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0067Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0067_source_check

private theorem half0068_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0068, half0068Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0068_check : half0068.check = true := half0068_accepted.1
theorem half0068_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0068Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0068Rows = true := half0068_accepted.2.1
theorem half0068_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0068Geometry half0068 = true := half0068_accepted.2.2.1
theorem half0068_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0068Geometry = true := half0068_accepted.2.2.2.1
theorem half0068_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0068 = true := half0068_accepted.2.2.2.2
theorem half0068_source_rows : half0068Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0068Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0068_source_check

private theorem half0069_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0069, half0069Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0069_check : half0069.check = true := half0069_accepted.1
theorem half0069_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0069Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0069Rows = true := half0069_accepted.2.1
theorem half0069_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0069Geometry half0069 = true := half0069_accepted.2.2.1
theorem half0069_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0069Geometry = true := half0069_accepted.2.2.2.1
theorem half0069_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0069 = true := half0069_accepted.2.2.2.2
theorem half0069_source_rows : half0069Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0069Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0069_source_check

private theorem half0070_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0070, half0070Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0070_check : half0070.check = true := half0070_accepted.1
theorem half0070_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0070Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0070Rows = true := half0070_accepted.2.1
theorem half0070_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0070Geometry half0070 = true := half0070_accepted.2.2.1
theorem half0070_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0070Geometry = true := half0070_accepted.2.2.2.1
theorem half0070_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0070 = true := half0070_accepted.2.2.2.2
theorem half0070_source_rows : half0070Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0070Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0070_source_check

private theorem half0071_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0071, half0071Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0071_check : half0071.check = true := half0071_accepted.1
theorem half0071_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0071Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0071Rows = true := half0071_accepted.2.1
theorem half0071_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0071Geometry half0071 = true := half0071_accepted.2.2.1
theorem half0071_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0071Geometry = true := half0071_accepted.2.2.2.1
theorem half0071_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0071 = true := half0071_accepted.2.2.2.2
theorem half0071_source_rows : half0071Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0071Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0071_source_check

private theorem half0072_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0072, half0072Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0072_check : half0072.check = true := half0072_accepted.1
theorem half0072_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0072Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0072Rows = true := half0072_accepted.2.1
theorem half0072_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0072Geometry half0072 = true := half0072_accepted.2.2.1
theorem half0072_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0072Geometry = true := half0072_accepted.2.2.2.1
theorem half0072_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0072 = true := half0072_accepted.2.2.2.2
theorem half0072_source_rows : half0072Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0072Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0072_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0057_check, half0058_check, half0059_check, half0060_check, half0061_check, half0062_check, half0063_check, half0064_check, half0065_check,
    half0066_check, half0067_check, half0068_check, half0069_check, half0070_check, half0071_check, half0072_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block003
