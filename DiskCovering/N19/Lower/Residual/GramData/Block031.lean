module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block031
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨6642, r"4FOX@2k0~M)~J9Dlz.1hfCJp;0lwad;zPH*n&p52uY[bi&9cB:*TR51/GmYxfD7Us&;b[Tzz*_Q01Nf,3.w4TR3IH1SX4+v2^=-PAIe$&59GYakgZC]59DnB[1Jlz[%91y=rp7J7@Z9k/,^DdaRLA6-5]E6#^^jyKB;SlWQYZUjH?&ukpNIvzC(*h7]CR;C;$peScuvHwH!B)I3I%+y?D+hU-zPjORe@Q+G?9JNR(]Z4*qPb@&C4@5;#vk761dG5[Y8.llZzhM=M%xb6G!?3LPlt+B~iRT?vavsaF+a3JXd&YbWuDaDYVaz-*HgT?%7sJDSP-.Bp&fN-sJ)oc=k7!Y+.599@*~DMuWo!75S32j^EIAc6()2r!,iq(Fc[Ul&IfjxOf111L2L6pjW#u7Ctc&b9R=8:2cKq:Lxi!F)[hnASPiqo-9bPzSxDs;@d=r%3@n($&kfQcv*eCaVGi4H_mu/x%5X7SjP@Gj)K0RuEvKYK4SE3kI@!=.M.b%+uh2Fx/Bg$coEKtz8EY%1A(PNO-51ir6VgaXI3sXms]1$h2RH@[YPR72._[KjK6d(g9S&F]c4ExqQ/]1l,Wa:i[_HO;@L/I9.fRh;en7I_IrcVR6z[FDyjE;t&m^l%Niuy_i&:LXei*b*Ln!0XE/418KecpdL=@qIk=:GiH&^(iT(/t@[%En$l&jHhm=uQ-Uf5*MmSKRiJEF&NBvZVTxmZbx.zE4l.:Jbsz~*(+CnDS]4~=a[UhgJ$eab%Xg4]e#_v*ulNT?r@-%Zx*sMl,T7TFv?UlD]7y54IE74RW/n*aL-gy&T~EL^Ee5[Pauhu-LMou9Dc-x1Kue9!CB%upn%uK~gGxjW1hrJxvynLTJR~)Y7y:.vb[wq52lDHm,T$ukeYkV~DMx_GNuV1z6?Fi-3XvmSb?hKQJ5S&U-wytinkPz=Cn-4@ecrAw2Vuj@$bL-*9E.[H8?XB4jNLC*2T$O.5f~6LxN8TcB/LkZ(wffYqFHaLVoNYCZUJC~xPH+n#@E+a8?o@H5WxXXg/1J3@RAJ2(:/,s0Q/-LD$@^V9PmJxSJ(FT&kHHqT9ue$7YUj3lF*aEc.2M-n6^LrIVe+&CKLiM8/WpVKSh%h6D3p]DwfWc00FeR8c=i*fF5a@S*03WwN8(mE#9va5~7bRCNE1XkQSTBitxHZOEv.,[2vy*pPP4.#H0WJ;ZByQ6xQ$5KJ[w*L3MR1*9!w4nIi^S@AX?5iN/i%]f9WN8zDTR#!(0@.+MMHV0Zgu(t.G^Y^n1$GV!oI+aH:Lr%RyTV,3PNO#!461RDP[14,h3N&$1282sp:A!?GYb)*_P(cv=l,#=*^92~;u/CTM2OV%w6gY?bAHdI!FXI1JDEDR@kg_Pe4#&!l,ZR$#MdNMs@FuTs-&v+31tPSXtIp+(RhettqM)PnNIF$;iabY8r1^cp#av:w^@[0$YVxc$DbBY8ROw%lrZaep9A1rS_PoUFg8Z7Lo3Ny#:mo_tkvM0s6Q^xeQfWcj)-lQW;Y~O7u)4K]zxHb7:&]:jWV$BePA[-PlmpvA^1Q8/xl/iLMcw#Qm005H-Gyy2E?-Nk-RIr]PksQ&&Kh(BmG;1rezG+/2&J8bN(N_EY,j2.-LQSB-qH00WtaGlPa5)r%x/8dKQZ_fpNPQJ~5U=*hn&/WOpTUawClRD:7d*T7$tJG!0zS2W)~bbqusGNp5!f+89*2k@3U-~%yF0qMvPpHu-O)IyL=qc/E^hVzec;XhXt(;PJ.Fz[pKAPPMc~HeCv1hZH@X5M6m1+ZWi^g_WJ?S(gq:RwD&YT*75f$skBXKqrpxZernE2_@#[OJ9CHR7&T(Sjf*mxvXZP1^V-nj5,mbt?8u!Rq^BCBTmjBMnMSe%pr?Kf6n)Qh$uNL;.NjgPQK_B@Q.R*;ymg;1or]Wh!8r?UoqTm1ikRnwSsR^%a9q0]G-2bI1kNaC71X)CZ7+wF[aiMn&7Q+0_[8MNL34xxYb1JJ~v7.](ibO,~=o6HU+ComM:up,$HP2@XxwZ^(Utoz/OQ:BqZ52#!NkIUzI,5[zdOC0DmQh;GLm)R3u?3@i-;h1yqtXOeYt4T*IIBM.Yff#ddQro^-e9^Zb*vf7WJ$Sorrz]!up(7B)QU4ZLksZUV=^gs-zoCZ+bIBec$AvDfB!g.#B1t?r.Q4QgU.5bQF.g4JCu;QLi!ihrnNMdjM/fYJ;-N_Y_CIa092!U:D2O$+n787c7jW:;#1w@UP)B?71!BhGeD==mx9c)&Kdi2@B%jIIGFHv;Qx8;NOH?jRPBn7w8Yzfma/6yIEo4gh7Le@lAW]2kkLiq4yQ_zk%==?x^#rOrk:N9*EIqH&hC3)w%]Id0aek6,(KZX765rapL9FrMx_)5y7C)5S$#wjN6ynkdLyui=d9=TvV4=7GpsVQ1YZDB)upTD5di.-z7&oG?+chLNm1BEBYF;:2UXYrKrStX&[GXM5KKvA#U+3Mvx0yKtI6E+n-8(%H3rzFT3ZyF000C:0FX_D4na9qcO7![%!GqGDLAMyrBY&UD=a$yREUu5oqzyx9c5Z9%82aroOhVaV#NRv1FewIS9vLnp27ZrWu1Q^Y*:hxsLg&iOx3L)5$xxgd9,PiycM5ThfJFh,@/kW2SxgJNmu][xYQe@F&Dn,DG^.Ujcw5k0CB?[d]ASEMzg3Lr(jrSYNj(pZ,LvSdb$#W;-yvmih@:qI1puveY8K/tHiC-lrTtd45-9LS^[q%LX35Q,q?h-Z&BL:E,$z#JOV&)Qw_Ay;tsST-]FxNQJ,v:V@khg$*+X*Td2P~@X=iaU!jjcj&PY+ZN]+&aVTV/]yE+/EB4vng2vI!0xobX.iM(Q#9W4Jtl_[2=%T)h7/IcN*,vyGG?r+3)SeC0!Q[G2s1&)Bj#(;eM!mNZF6gI#4T]ws=#Vd_rC2Mq&g]SDo*4iU:#o~KA2k9HOl2WUoB*p-VX$^Vw-UI#1uS&Vo9.(d#9-7kF2gSO8)C%vgRlsCSjElJBK5UeC;YUk)&f,c4#tf-W/U_uuyo5;v7F)70!CI@96jPbeD[CjXk~do056qr/-8vJ(_PI1R(o_A[eH(43([gOyA@MZKvcnQ4?G[2CM~t##,Psalu(Ey5JF36*~A.E[~z3/xLZIc1?.F6vea:)05k$^Q7r(,1AoNbgUiQ2I$?xLGtBF!B^Cg:1R]3JO#I-#h($ERl_#[ZB,2SCQ=_zY61TD=khnk]Zo/mw1Zu/w!r)^=I4-b@Y,xDx3xET9#*9[:(*)5]E)v@^j-snG.nhVTxB&(/5lzIvosKN=/IgXuUD;fo((%_EfCjXf1a:A1RpoKxE*F/M;-(?f#8@s^V3GuC4RYgL3+QdD9e?-QWGhmD09XJH$Up5U(ZkIs;BrBBFqa&KC)Y8Djxo:&GDLh*D@E5+w22]?y9z@3ji!wspaOx=pvHP@yp5m(HI!%+;?/#[03vS/;+,9qQGKUKB13rUBjSRii5LKhhZ!C8h-l6]A1Y*GAZlD(idBpNaifWQqf3PGj,K)wAOQr=fFLv,f&l?yfCN~]]JKAqAa?yBWdB?iW22qTfnWd,isCW/#KpsZC7LzS?rMO]W0120ix:bd?Wp.Q5(i?^$wasTf)3#VXX_76QF438j!$@FAOQgqKp,3y9zdV~IPr)95dR_mMKtFSj0dnvdQIdkB_,dF;].Xwc86w-k836QFBIXf$Z1ZJHRRqxPj~/etbl[3a;Ou.0ICEH(f_Sk7a$/P*2ydI0fazAl[AYgLf_QX6d/IzJLAUo(wl=)3]$Z_veJNFjCKHmPjq%Ny2t=jd+Gs*uf7[=fr~~@;%bJA8#rDc(BfThb&=uidh0G5=I?G(=FBc=6BqfQI-)5Q2lb[Z1Q~H4V31xsr@%?pTrKdqj9&a02rm(:C.Q[5&Mp=vQV.k*k?FE-dI()ojMm04r6d3sGcG6sb8u@^+t$k!1*9wBGeXmf20mg~Y2-z~P$101,2%Nj5OxJB!.p=d6~1!2PJAs0Oof]_A%utBk2!5BKaREE3YM=qHufJU61k)S2mKd8;~7e#hsldjf(Sc@4m&]3iPSL3DF0cWrVu+XpGO^f261#pdUN^*O;@bKr6[Z1U/sn:;LcCIoNe&P-oDkma@W~F&[ZP(#(FNVx56MIN&AwQ88^3agY6jVXpom*]]Hg7fJg]!E-rtzTA$K.CoL4FCNd&14Y:o^?-C52BE4J7)E=A3[^7,**,*sLPtddjQuK;Eogmf;6yEAE[jevRFfEpT5k3_8eZ(,P-FI5[fDCyBfTFR/#r&VFJq/?C&iqb-aE?cjGyy/=JToB~@IV)AAi,UxauV0FjwNyd9x*W8JCC]ilTJu9wf%n@IVzBjlVSofS0UX*vKiw5;1ti;Eb^A*010C$ODMJg/8[rs:=Yk?xM&+W+0V9K79O]K]$Ea-bi^^ouK?o=%iit]ic7WcvNwl*2NPHJHykr4(rF2w&4vB3Xu(u2GCWXX/3QnQ1/Id!xuR6_SL#H$+R:J^)*Nj#E3h$JlT1ZJTAXB1H%veL:d*Z*y@!Q~eS;7z1n9lPP!kv,?yjnq#GIjwApiRx1).mPKw8np%:.9/-slh&s)d9Qz@NgWFziyNn0EdT.w#/A3HZJpCOhHy+;k=~1u(Y9)vgGE/d~WK.:d,]JEy7ewWZep*^eE(WE%wS1&RscDATfvJZ:dHKD&qL/H%?V[Lk,dddHE+F.$Zie_B!L0tyDn2q@W38k+=mE(L(=d!!TqOIli+=pF8+/Xg%pCZn(V2aHo@3;o1QErcJ!*]~_x)j0JqC-kbwI@~T^?2HDf2&ajH[(l@/dNM~7(qV^_Cxf-yogA/KaZeT/jLclvtWr5-),Qz)7Lq6mDAYpzT^wz$WIYH#F1_ic,=[?_R50Sttmx?-gIL6U.A~pxEuO4r%oljBDU:J%+-c&Q-I,~J:a~8W,Jcf1SdeRe=&3SdQ%XPo7sC=GD*!b]@?Im;m,-5+AK=0G7We7c%[@uGh$X3E+&8NE],t5~vF=BQ51_LLx/kjG/?qe60uWMveW,Zq&ymfpmqjT5C%dlRvJ^6^Cr$2u7fv32JF4vpLOFoTO=NJ,&=veF::cl]#lNgXZblS6ecSqp))Aquh!j[WdO8dpm%L8@NvBfU7#PdmT#vqyj5&NN[f.37[cVSct(~kGhLHX+LR36&kmtS_ni5M+oe+cE3.mpYA^c44QxQo5.Dbt*&_uwcTC0Mb8AqQdSI!#a*wtkJE3_Cltn[-ok_BoDeQ9iT7g=RpMn%SZP_E=mHgf^M.XQ)+j)HEBq-D3NSfye7K#6B;Vw#d,IhZ]j%4[*o6T!i5H7)id*d(Jkn*2m/g*:8xs4:uTUwW]0).(JX+nPj9hg*S;CWOc1a_&VPndK:xcZeA*QBf09pb!._vaB4d*spIRGWC-03R1-)p1r,U7VdK=3?sAOi0e_:[N?~Xaib~^Es8kbbNVcXoS]&PjYKY2fxoylwKd4o;qTz83;IWVKV.CU[CzMqQwodXHWo*s/b-5HalBj54zFR8Rh2-^fT%KFh.]o&iOV&aFdFbhKtH;y84ZAhNq^8Kq&5+87?h/_wRQl#.nO=Y7y.l!02@IUGf7^o#S,8Gg3F&k!zWWIz7vW-!s&MY006+sL?HMkp=-=R*(oy4tETJZo[(p4@/ufDd*U:t#0*l_1QFuj0*?Cb7Y$JwonZqL,X=^WH1v:-:inp/0Ciy)t[Ol_u2-Kj(/uX,7psFLLaAmR2LCW^I-?nB?PP,NhPbl]nyh#=ffjPa(pCTg1/OI)Z:16fSgV=(Q#q1_5luKEc6DVOA$bo)!_(o:F%w%y-aPaa$Q2$W=F%c1-vf(wJ&f[TdlUm(tTSnVolXug($NhP*p]:.9bgt5q-L+WxcC7K-HVyTT_!P?XgAvP=c+2mOY3:7sQqz4vmU46)L,82%VZkyc+)Bg=oO%&s0iI1sCVDnL633kf#%E$s:*/o1bzW,KO@0k0g)nz@Z]M,X.*Js7#Hh@2V1eyWa4$2Wmx*WBaz.iuoYqNQZ#_BFDE;ZrONEK%c(%2Y8ksy?qI-Zc$kx9o8BYnQlmJb8@5I1FC+SKUs7;p#(]V;g?Kjnzi5#P89aOfAq_G.weL_f=UjWB!+RA-BOQ)Q);WuSj~6$3uf+y~]Pi5hE[mFISwv0Fu@Kk5?#uGp6^q3uiZ,XCMO:mXJbb*@;m^z/&H5GHfUy7-cX*mOiH!3+d+SYoJfg*QOH~+eXal;JNi/Z*mu2gzli&AA,t:%n[mu?DKu/R]fX=Ik05d]3gE#/slF1,lDU)UbFxR6O5Y7SK4FE$Veq_33.4pblHp(&&zCJn%lB:gjUczr2FQYj;4TMrK=LLWi10Wg4/ST~v*J%.c445Xf))$/?dq82rmhcV@ylobv)@;:94voR_-QKa!wP@9J4.H_xY!7NVH~;9j%NXijm(X-[o8l/00$sp;0IP@tM-CKhM,vKvA!7%r0dPz@U=!ymN2S0BL_Ebc5h4P:-T%D=5^nTW-VA$G6n0Pmvp.Xg=uQ1N(9]iy8WfZcN-yvuM~Dp#J=Nt2f&yRw0^&$y2m_U*Cx8e*@7E%tNZElQj[8tQn#ayu6Z$y2L]^8lSRacLdt$u+m/8X:?YLJkzA(vxJ&Zd^)[~GW4duaez,7~^U+21GO%gq#G)tFhq;y=HT)Y7W^M=V[ge[O*J[Zg@+#JFr7(Hw=w$8O~Q%nS(jt~d~4[&BzLMa3S6M,3o5P-zqgnU.o0EE:vVQik_-6Cx(AgFEBP]m[J6SM(sva&Zo,FHPHfqLdq9~w+UT$rwp7,m2)PL83ZcmDp&M/(Z#0a3~:q[;l/pdeh_L0FATK5Kc00wH(#Sh?RmuaTg8q=1i(ZP$]h!05u8*=x/kta,VF]r:N)41nUd13=&,Ps:8r=KZCS7oZ_y.fKBkE]F)M?~jgIHc6/]drQxy13bN]vWNhOasdLg$,62y7Hu%xO5ZCZ2lmku3g7GF[6!l)p@C]MY%]$FpPs~KACw$^0_~RnjByxZIuv/&08#)X)KVIM?eQZWN-+$JYAYcOS:3-+U+f0Ic:W4LBTm%[G%RLi!xN(6bc1!E?r_DS5Iz;G[hu7/H96JRKkxixfecd$WQKGiI_,&~0Nisl2T]R/q-WMaDF5HaFn~2XWqJ!;xr@h/cR$?~gg:VYL2a_Z]ys=X6.A2!vP[jpVYA_M%=xln@4X=qX0nxNH*.179ydfTkb4mNJ*Io5PA4XEgsG=S$bRJ](zE+_Fx.l:&JaaugDS_)G@]@[wcjj9U8~o;*zJniO(=0Ph7ce(RAs;gt5GI$Op-I:;LNmteGR,i[qA#X2?AEgiIzxk7^!@BrrQMjex#^&#m[Msi^*KJ(i5wr/f[)y-3QM~SiT~oFx:n*6h(kMe&xaYqj^N[GBM%zWtS]Y*Pw.AQ4Kh#*bJfh,[#h31_S:3oWKo_?u5JyF7Swyx)pV81b]4KKxHH@);ZO1q/Xq!*E*+ntW==(AVX/RLD/GlfWfYVJfTB,4xkA&+r7r#:Sd[canr=Kd$A5yI2P[.Q4ssVg&tIrUW:DK)%q1eo=O9q;ywXoZ,S.[vJ6YiXD!7S(*SEk,+5jF+aMc21qBbhbbdp~6W=d@d^TKoAriM@k^qo(U.wZRFajA=GE-%j-Q@L+v?D;$M.*OYq%V:==-zZ$TJ5NY2n/umGeKYgOSDo78RIdvkl$O@:jM4=juhj(@]7iIqjNR=PFU8Mqjri1Lgj:NCR4FTuMNB*+vFIOC140UIA07!g)0flDwwW*C70l7!]=S?1Dur!8o1_k3]W4:)&QB7W^,v:zN/!jKS&HJl3j.?2xaS+evGha.i!_oBNVJsE^jAe8?/NegcZO5606U2K~^99&D58PhA/221vO2D(QdvD@f@!5Y?mu6NwN;zffn-g1YJWrkTftTC,8tSLF[?pc%W[s]dmoyWVX6O*NqZIIuQyQaX.]F-QW8*VG0d6xf=?sc*UrlD:_Fj.uM?Lt^b^_NLA*$19Bd4UT&dNlL@W9J0lJ2xOP&MM.DM-(l-R+5(Gb5Thh=U&:#E(PNSmH)9@6DRgRAuf*.pd!]GKBh6B.Ep##P=c*enEb[Kd^J_*!N1-PMrGAbK[hI08Z7gr7zm*t8Md&;adTmf]GZ^x^MC4RvXa8k56H+!VPPnlQGz!Xjv9)_DC+_JaTJ5i5#$rc@LmO3*p0O/.6Byb2?Dj0n7WK6sbB0xcMKY32hR+lx=Sb^#TbVu!Xr6Jo0BpC.&a+f54J6-^EJP~/hXd5shULjn+ze+f9kOUA+!3e,)&%K_lpa7,XB4VA=gN2^cpeDgGcqoq5i1?XW02UblvH:63J89BIks?prM^(gq]EP(fpQLw!005O5xQKWnM-:;:H%WAH.?o@YkRmV-&!aDhFcmaztck[3=BmY_07N9[G-uO-?WH-Luc;!W$QcF$IstjagkS@=9BFmzgA#F#/:P/5.a@Ulu80LE?cU!?:yNqv0*tqV!F/+^w.[M:5,LV5+bcw.E]O5OcLj:d$aQgwM95b(4M]0&i.cY%5H!jOc/X^=gWE@4]J_,&5lsYA[mU_70I(Y_&2?~;V4)HJi:vR?w4fCL.~R@nyVFCAij*+3MIsn@n]_G#Lb0&T=:56K(QXX*FjSLA(QJZ]3t^h14iilvT%_uDRA5zu-Aj^31QYge+(,fPaZZK:+JuVbcVN;5,;Ru9$m+Eb0T68^0E9@OTd1FV7by0-[Vpv*UdhmziUIIrtc8rrJ6)fa2Y[V9;@uwttW+cyqvt?pGd@!M5x1m12x5.%3EuqB^Is%jAzJCZq[C%q!S@,DOg[/58j78Z+Hj=b2h!f$IJdv:Od&ab#b24JVxloFf.58#3]v2dqlidKuMxYqu:uHH@Z*hKP5h/E/~:/?((.Zxdo3V;146#wk,fBHqnyWfQ4yB.TmofagAud@k66/Mm3lt~MLdEM:UulyYnIAW+(kr71lF2I#CtAhvx2D#LJh/$lf&#z@T%4?uLj=$E3l#zhpFtb?*bQLLSqtg,yJ2:nu(4@nc^5?3MCS,Le7rX3[smRlZ:L7E1&2yLG[mJZT]CIh[68zl~Xl?U_Vz*pwe-iPacaU%1YoA=5eR:-SHv-t)IT0V.jJ[-rw6x9,7si.pL8x6n?vdF_J;LkR:r+Ki~_W()LgbK*:rxpFL?Ws1LQ2,z.aPxB~N%c(]/*vi5f6?XFkwsFf0+5D/T?g$zIdS88a6;mO(Rx+bx3PJA,N/d^&Lve83^=F4:fi/5ffyUzI~;:_56&R@u9.Le#d%t_B1F;B5#CIt*35EV])#dop(xM):68VX!k-u+Gn9:4*%F[$!zp#HOLDVSmc1YI0&wrQM:pEUZxAzb;=^5ddeFv88RA=+,vU39kdKQfBNPGWD&;:oE=l5?sy56+9t@)zBtyYJ/K0;CK34No7nsfT0~.Z~+U[]pi+KR;)$xPzL67ake;SjhA!eBGf[=sy-O**yr48NWON3j]DQtBH=(;mr5.#dawD,tEVU;3!KIU9VU*jT9b7.ikp*i#sTmVj@kTE.CLruY$vN8Q?N2DZaU++DJT:/Mu.YUN_7B9NOAdTEUmiLYwgwU#_y)T_5;kQ#4U5zY3D:c_Rx10L%IW5W*^~I.7bDUTTr,#w)H$HzgxMcmcreWlM:3)]Y*u,c^$fb[7TLEwS8+qCg6gXN2JlSS$KQSwL&T2L18a[9ZXhDiXY/rXY(%Ry)Tt/zoq!9p&qr*NL-$,Xs]GlPGHg-lv$4vcD*I1in/oA&x4m6joac!0$g.ZKU/4yxg!~nf*m8dP@(7qyPUaaFQJ~:ANiFbFNwBET^kvTkb)JXJ[(G!Gct*a~OZk5mfk)=gde=8-eU(qa;ug:[c~Vhb$Ye&^FQ)66A%^[VBXQR8o)s-g)3yx+@4F1s.:rnQst8MJ7x&!55R%ZqU@[T4*wq2Nd.*gFTJ/x!(6rHf=Sw+b-A=Px@Z+%*Nej%45*LTSVOqw.W,BrB:l?/]1,b1YRTEFRYRGT-6FS8Lxb])-(vGh**g0Qo9@Xl-q0(Z5J2lej1ZxyR8?;F/0;w#n~4?a!4P1/F=L)@qu%Y&.+xGRN_)Rw@v3y#RrDj);u!-aLLzRA5KfRxtuE?wu57-8LAREbp]7^nheW_-=zVrb@0$v0:Iy*1&G#Zj$xF6F@Qd)yZXvFroLV($_k-DsRF0dOvW;x&d~l(q*if),VcT*(yWaoQm7SH]YdbU+bR88&1BJ?%J,:K+Q-ZG6A1)4:y2FAo*AP*Dh&8]Gc.E]cYMM5%vw=F(_to/J[$gQ,F?/RoC65lk5D@T-]gX.!&p)im^/cqz+m;&T3Hwp+ld]eloUpep3fxco6]v$KLUxVbsv4-pQ9h@+,_XnDAD(HM[n930:l8j:;5zuJQK=Lhgk[r7ZmTjg_tCb70Ms$0v%UiUT^BEjO$oH005ovLll+(6Rd$!MR.oS:h@t_n+%Xg9nlB7U-qFZrUpSfSWW]rt+SB@m8+D(mGJWlu(?_Uw?tgxYK^7@(:4L/=W+5CC&e3A,diI!,Q$*h0pXvD.X!^muj=uGS=R&t#KZ/C:m##dCc2R&HTfz9?hliyMBGC0lg:HNxxw$G6#O2+C13y-0r&/+-;7b14G74Xh7p&[FP2;UzRaQ6n6fP9K:Ko$[sx$NQI79yLR6X?.6kbiD_)5R&szqbxnLRkhvG4c0G#c9pEo/lvrJWBQPu#MR8:GqomhGPVTNBk;amui?3.bI%gleL-/oPPstZ6QsG9$XjryN[AqnkBRc~9bdrtViJj_kLH9y8,sjr1MDXhv_uzLnj2DK$CAT;&ODZl~).j#.hK~c(aHsup;I)]tkb:,WW:S-FXuLzhSTlD;s&F?y&e+Zqz3d#M5*;bs+2$Gp.D:^Vd$,BtoiZ;prY0=i-xqq#!C6&U4YfqnRtv6rBNr12rWc$H698rdLKN2I.Mp,@F.RYB3VqT!+trRt(Wp)5OP!l?XI&M#VfGKoqWWAL_:w5=ww.?JOx6Akqo0^aoLa1x0b-b7W32SGujY(my3#b7;$%OKn#wmvNm=h/svops$H$im-WF^#t+ZN7[1h&g!)D[&~brHmcAO:S0:iPE#5DTaR#@zx(I0l~0h5,an99o.y0ue!AN4MC@!T.:XQ,cnL:4!5(YkU%e8wxxZ!Ry5A0ZI%.u$s7B$zheh7gLC.b29-S8Li4l2P8G=J0_IeyF([@7/1e/6nYmU*NfUTlp2kJ$tYX?2VSeSE-vy=PJwn%a^tuUa?s1I#oFr_0+NsO/m1*5!KQyiDRM+/HR08l[B?Uw3os/jpb@V2[n);f5OXBX(/?~i=Fo^c8on;pfV79.GOb4z]uD,zn?DBpT2A8p#o1[UY0@Pto@FMP4w%T003u3z%8agB[WGNaQ5-h_A)ql7f?G=#-0R%KsxkzO2v(wEA*+azM,!i;r([!*-U,WgSctMPJ.hm*ba6Wqctor]1Q~&X8yT)ZrUU,r#QvG6*&-2dM$C*C-.1UKw0klD(e1P+[~dw8-W%nHAhC9oh6G]2+zUw^3N~;g@N@oH+e[pI[4BCGFI?xO+imU,0Pu&sfQw5;zz?-]JTf-yB7$1&F8H$xHN:nl*9I+JW3IvLkXPS4S/]YPBiKcx0pWGUz[,/q4jh^)*VdQr!1VzHVBpX0UBsXdm6W/e7x_AGaM!:0$NA%7:;-3Jpb/by/3vaYhnx;6kF;u5aRS48c:)RSt]:Y.R0t%[iAdl:Zbrzm$/q2lgCBYwd&Njf&8]9ubs!lR*Yb29v[&Rm+^V-[v[B!FWylbOPx-Tc,cexZZ3d@@8zwFV;muJ,XODJN;^I$ISdeZ1(GcC5b8ht9FEpI8/w:=FvY+aO0nQ:tsmO^_#WRZ,L2[dph+~Wz:[jvw(3dlC58xJO,3T&/g7&^Cs^tWIjS-g=VPQsB8#pcjd?%hXfNbFYE;8+fCn&f6wQPVd!WIA,Vkkiqvd;&=BfwJ^^Nd#)*xvBHc=Vyi52xS=DGg)Dr3:W87K$o9JWDVy[cftZ5*0CUO8zXPBt%2I9u*=3LaSynjR7gwS:U6Sfi9d3k9R:V:!32~ABEQcb4!Iy$6yE9?LF3R:r.m.*=JsDGPP~:IWH3wI_92x=(s*5I*b6tz,O%R234Nt00BS1FH0!40REF-rL-c2yLbybEN/m=O@4lJqyPWDtFc@fDiQfc(Uu-=B;R@FIod_tm(:VVYMhmO1-bxUi&%^KuRNASdAmloKxLD+3A&,R5rgz@f#S338d*-Wg8&4qeN]SV2SdtUV.55.QoDKH$z@)J/(roEnPHIB;/n[Tv3RhX*SPHekII_zR4m;ESN;ek?P@$P#0#u_%KdYVMig10N$3[,J.==rFsj=MxlzE;L^1UYWBPmil~s!qKs?Vn=MMHHkN?DON(d9OLV#?JH#6sS7E!_4eRVeFhy:[_oE6QRN5)KmrP;,H/PNKRvGUiNks#MVG50rN8kly:WN~*wF^p91AV36w9:X.s0oK33sMzpzAL]Q[.G@]TR#kieolxhnmcUJU(-N(gwV[aIn;dyLHs^4~B_DRSa~4i/&G#_+*,F!Rb0[!,*N:!psuJQ=tuIF1HWMxUSKQ0kkx*%4*4VvJeXF%E]IGhCUY)xxC51xW;8M10eDE!QiHV#OYYP62N.Z)PVOSqimv+t&f02nc?Y)MgSI(J+jkjANbpljENixm5&X+1xpeoYVj8l9BciydExGcP14k:4m3BT(G^Nqi!28%=~2YUz/D8CtW(Y**p;~ukXmWBWhPdXyB0E$LFwr5BQ(X5HQOAWo4%!@bd[J0NH?blH~p7loKK^!oB%MBnzZ:u1?Y3$l9?yeKcs5a%.2ey]U7ogpS6F[7eBv1NeePS[))v)d_e]W33Jsz:Z*eVr@kk#?y&oCce,G4+vTf1V8r6@u6PA^~2Q(*]-6VNM_J~x~WYWa#&,OAcQkgd]tUrX!v2,.P%a97i13l(x(uT9,wFV+@YKZJ[5E*1i?5ADnwnTh,?Xsdk*JfZ.W&KN:fr65if7-8qd^63^G@;%^Abbul)+]N7;GBBGqtQl.QK3KzZ[u%b@.9mCT-@A=ysm^2yk*^a3?33QqJHBRRHD*MKSNnNUNUXu:$o;jUv4~lVpoYiXh+R/MSJ25qa3#?WxfNZX*:FMXRa*0yIL&!U%z28(5vLgLoN(Ytg%n*trgO6Gr.,Ael:ZUmoOHxBEA^HoO-8^23AD/,r=.CbE$psbS6~kWAwt+2r??D3A$KUq6qW!0jZUE:vgV~Pr]Ki!BSc[-:iQQy000-O6gN9y!mE6)DbiI3]d]Ah0NYq,AV1cm29iFPGd2K-;]z?)PBb2pmzpWfN-^CKw3GbR-Xg)jfQ9eOd(sUzSLW13xhAd0tv~frEtkVTE!*XiO&dU*AeUf)00MvAktJXN$k#F$%.qjQj!vzr1WsWEo%RH8;p)-9jtygPD)kH(M$Z[2p8/.fP,wMYiS!RxJ/iC1d9EuI*cs(Wrkr;kLKH2*0AYOvpoy]8dQE0V?2%#;2%I?o-q*BJ!&[%t$?1NgNqHqT*W^fU9:1j6Jvi7df]Y;srYv^jy;kk^4X]+v7.*b7O3Sk#7(yUF0c1oQzym:#@gjFc/ZijuWA$LO#iI36;_F1OGTQ;Xgjn_YYFz=4*K;nkjDLvXn0@alBi(U;5;n4l*(9g*LT@bw9l](Wc*^60c]DR~i!H1gTWDtd]j_7h9^)ZzmNiR6-;#LaOU2Eka-DkpOX)T4@rEazyb^HX8+,RxuXs8]VKo#)[MLLGegN*PEo;*2k6Tk%GA_8#Fd#IM:^o-(oOf]:Bd[GtUI6r&gGr3=/x.V,A92Vo#8/VKfPw)$+,15rm=hE[zO:iYUUg]6quCg)d.(NyON4PGzyUG.IWW5fwx0-v]o/Iq9)j)W-[Yr&2BRP~Aus;X5;_zN0]_~a5RwQ0f3]ErL2yx!8)3li.hkqVC,W&$2Xw-F^3EkVtgk(/9iZ^-As[YI@JE&)lZ9UYSe#LSv-:4LaXDQIcC&iahR[dp6%gu+I,pk27Of*Z1R5iYryP,hO!l9G03-]tkv0Id1S*kfoVCRtPm8&%2$O@M3kxDVLOd[8u@%eilP.bA+3^NZfdH@ba3B!*1ul@CKtMzgr*UyFXyVS+UzC6(RRRSt*AN02:IXsV=l]g+43c93XN*z:mWmwDS__Bahk-jvQsaVja@mpYf.YM_qky!N!nFn^3YL!oJ+#1k2gFGr5%OAL83W)U6pGh]0u4.dh)HG)aJV$2h0qQ3fP[F0.7ty?5fGd8cSlpe0HzO9pdq(Y@RFIoP?@s0):E~&XM%wSd6q)&q!7l&QewbdU*I4;-raa^1y_gAD!Z,.47CPpQ,a+S16QCSMp/Z$1xM^]4nE^A1ZP)Ha&n(Bp5%r;-A5XW#2yYmiyb,_U,kY:=eGCvxV@Z[Ws[UpqBt)/8LlbZLX(o)]:d1;Ww#8-;Up&lyXxVrAOah%f(lZ~u]:v0AiN)5e^cM*&J3HrDF6S_zA!H@XgNJX+LO0W-^c,=)JSW*5^w6q=_RwU(^Vfvp1?:uv[D~QfuXBsoD$fhFFGu-=JqG/2tPIzbCb?NciMr6kifN.z5dn@Rc82rgzQ:PjM],,x.QSuDZd+rDD%7mG;Xn&[vBudM-AK=6,mubB-U-Q]vPjI2,NJOpsu([P6lCq-6)W^134O,o.umMSUOiygyUEG40WwFXga,Z?H(*)z+^Z/F)Rf/+%@+G2,Ogyx~%;Vc~vD=/Fr6NYLe]2j=6:bQRPc4UBgwXs)7$e(BJURbE@j1g8SCV2S^Ssh]b%,2,P&USwsyf0sGh#?m2)_ecqw[idUV*!G_fm3FA[kILlgV=Ksv+#*S-Ifay^ALU._$m[r_~Aq?C#NjwW!bQl39-AR4xLw6OpBZPp@*ryE;z*CT1;Pw8v*+7IeR^9;TO!VOib0v&eh?gi:EN244S*he,[4-^$IJ*+-+0Y3Mr6)b7IMZl8?*_0%Vt+O8[WhJ((#4trYu5hTBrpUY*K@7TFhX6_a~:Ndd5nb7z?M8vX&/K8x2c^T+=n542]k-vm(@k4fSo)v@(NgES_;)Vku+ps)8)?_y)+%_%i^goJ7Uqsz+~5$vWUy%zLl%=T]$$%gs/!jYj&vu(T&t4d92jVv9XjeN$Mt_NFyX.uq+$!a9#!?oy#E*0(*B+6.1&g.*8)aizg97l/cAuO34la%h&OKZl2:,a@Iov000]m0x:&aC).f&3@Qa1Rurz8#dyT5@A!pM)B%Z#LFg-E]u$9wU_Byde%&r]3+7N-tC_R~BXZRkwG28zFHYisu6Jstz/CxZch#qy3mxKIA7BN-MN1MxY=%06%wpPjHFUTt2(/WHs5oP[lSw,YSGH:J5!L~I.gWPTS,f]~J9w3f+PZYxHw4cBn@xiST6rF&zY!_Z*ks840t/h8J%E+K3zLse=&RIUc%v9Bs@-+f4-8xbEzp;^$EciZ2vNqrQ1zC3Bbxg,+OAt^Q1iN?VV!#3UNsJ(1(RWw#&~3D-tb%.]:~0:;($k&p+dv9Gx-gH,~bS37aW,r(TwwwFMT()30dE0;XbGyGbg~fdKBS#VNw:uz,/+)t[qMy6LZK~1r!tVJG)+t00D*B$F2gVF3ZzW?~N(D,Og=9$PU*K0KmDATYswr[R(_8=&mUorAt/:2o#t_04PNC1cZJ,E:h%xXlui-NJ[38qyanxEnXZCWHhrnXdjRvaNQdJ,cM.O7yv0Z6nTP?s1+;oqXAk2KwV%m:[Q0:7yu^y!!tK6#fw0nB1N%eA,ilNEf=e.+k!)FsgXzlJAo8]ULwfEF1k3iL22F#QAub~1OmYTDB_;=/-F?2sS*VG.RBUaI_n!yTtGw=yPC-^),).Oq5z-S,#Y5)puM=CkA9BRz1eJWMMZwm&LyG0D;oo#gz/]5,~)ILq~rmgdga.vC%deftU.x4]ZFDgp+*S5BHC_rN0j@5:0Wc]Jpr(YW^Cf&9!O9D[pU#Kh[7OUMD!N$1&T:pj8a,qtxw_;Jl,mzkPG!bUb2WqTkDVNJ5_X=.0o?Jxp[%Ha@6pp$Yys.38s()ox?p3XX,$]oWLeJehHQ!Bms8zBmjdh33m*lNj%w@.qMpusn0:4S,/^M.fQ-)+!n.G]99a)p,i=kJj($L!c(7v$g+Snh9$)S(3sjAMHfmB8!~:6OIc0bW*dA~m0#ln#cTl;kGCg*p$c;r.qUvnqJ.@By8D[&3#kCamFX_MZ;SC?2o&pM;fnzZRGvg7/QXSG#!LKefl+.w2]BwRuex9]vIsL6D)Q8J+fpyhRR=G1sr@2)agzTF&~$%V*;DIhU/OlE0Iq2f3O@(7aVMyi%DyO~q9?,E93ZxjSO-Zey43#])wr9w(NRAl)IM1]#kiD2([7xVUNbm&01)ZHDhQr=6bu-J?Y9+bPeB8(HlGY7*W$;TP?MeL[(cSW!stn[91((SfdcVN5sC/CVD]NdMr74!n9?[T[F=0peH-?mYCe#~VqxmNwebwtVrhYFNVzINrP4n&ESU=c:gJ9C4.Uj=!Or[N$D3ibaQSG9-SHeb0!g3-o9Ug2#YgF_M[!3=Iya(j%h.:heF?ft].K%u6~QQ8q$G-?L5ay&sPMQ?l#(c)qO&#5F/KLCm)MTLumBA#QJPsrLtSD(6-sC#?bP_ua)WO9XP/?*^M~xji)JMs,Avq2Ze~%=YDf]UoX1;of6ak2?YGYvRCYDogt.VDQ;Nfr/CTE(-Q_l*5Cbljr.anhZGp%41qG7hjgTfK]irU(qG/IeJ0OvC90P*yh0(t$7,36GZc#ZA&B!N3by~[4C%WXBxE20/[a_SalX;T7y(UHYa6Ay-A*-tv4D#&(utR3RkwOiwgcECHdwT+6hg8:DS3~#568)aG2q_f0W_nZD[8qrW65JPrSOMdpu2irnt0FJvyuKZQfBy^s0!5vaiHoEA73xZ%sXW[lOZMnq#,2fFA!:MJKL:ShHiAE(-fPWP5qCEX^I2VN]JL-,5^E#bR^ypWk+6^wpa8VX0D$*Ses~/gPQ4%S4!$cTB_Mwom$In;+^k92@k0R1D/RpR2U,ac3rZ,%KB_N;m#&1;Rg0[z&*&iLT9aAvV[pmUV_R$jq87[MC07MS)i.40vLedLJ-tU2W3(!]C.*Vd!(=hw3slZ8QQsw2!~$$,a/ia?pd&nhL.p#Qbgi&P[58yiILm4[CRqc~no.8hKDbQ^pA[$QS,[B3ZlHP0RNt?kZ-%vcOG^i;)at_:b_c!WQy)fGC5fw4Fu]Z,xnmGIOx6iw?_i6S5Qk]&]]Eci]h;%Au,$(_u,XOBzgMB43]VUuY1J~LdC,a$.:tn@I7p1$XKD!),~W];]4QDw=@ZytuJNk7PRKW9sL2Basv6vUicxCdyjT$;Z7ymsbQF#_2UPrE)5RW#k&IQy,Szi%$66~H*k]h:MNT?eDam6wr05a1N[6klwE#&*1MGcw%Y]oc/awArb!!_1RG1@JDZ7v$5x6@XIGCet*j@jR-2dY$Hj9Z^+@dfDm(.#a;=oNs]fe$t6/5&Hst@_OB$m=f%Tlj5Nx+wz@fTotS8#alryX]EEh;N:uN-L8Keb?d(YR.pgBTF1dg-Cqu/EeuoCssHQe^]#60QR#8z.NO8(2-Aim,6,KQnj)B&oy8mJvg,NeC.gta&_y4RP#Hz^?S2(=3:fJ;+)Y,rcOB^0S+R4c=39l!Xsa8qpOfIC$TKi!@4PSUmCuU,h/obUaZ53gRKG5)U@4seSAu)^NTo$WfFlrk#hS1vZ]l#~vHa3y07CZ]/#Q6:,qItDJZ/eMawjGcdAw)59)YRfGt=EX)SfTJBZjynmn.X&hwkoh7(q3[f)tl#o;e,h:#*9d5=AJ^#+[yXU0Y%xXr(SRTDxokE.k:nvdj/K]!6KwO9&B=H6#v?B;.VvsRb8dl_wW@H*HRGmyr4cjVsI)iJAKhs(^vO:[9R24cM66/-CjdCSdo;nqd@JG15%F1[lHwdzyO46sGIsh!vM*iS1sG:pIIEZ$MVCx$#]a&#oG=UDV2ns_h8KkfPAwD)zO&w7vr00h2v%YknR-0wn007[7f*IQY:AA)6]7~%qVWW=Ku$3&Ljm#H2HU+A-9cIeL00t0w0Y-Os4q[$@UkYcIj/_be+UM0lr:V#o1boc))0YJ.pZ72(u)xg)cYt5wX)Ay]X_me6676[D^0=vP3TrIwi5[/60D%326xjO!n8cuf.:f8;ek04/j~VR@AH_e/wcF=najk$,wx.0imo;YUAof9Iq1-doo%+c^G2XuL*@1~ov,Ui?Z.%mv6jdk[J$*B@38g@kB2bR7PF_IZ1RFkm*ug[*]$nAI))^8#v0kmxT9k6LzXm.4?55?0$&f@c1(fX=gbq#0mjpOvcB/]jw~A@-2NO,xanicH.;fC7W3*GrP5@#2KI9v9ldbC^Q!WbVk=.[A2b$UUh(eyThvrj1QIxZ53).M#SQh;kbl^F[KM@a;fjgT+cE91S9B*9ldxyV8/1!bruU5$7Ls*5FA/wk3Xy_PTTRW3gA$QfI7]r7UV(s+L7.eY!0#.0)s-kNE%+SLRx-KJ;Y_!l0!YP[&;S]w$0T~xU@%P~2Do$TEHAGka9bP?Eu[w4!ej;*8[ZT]rhH%GnQ9uZTFsTPnX~~%K7!P?bf,82(6i[J&ruMlpkuHyKc86g.A7loO-Q~U6#sZ27Qd]zqn507#daI!ekyp7Wx]n(;qg+ZvQYon!U.ueD5#ay-OOikiuMXh3Ch9@z/2u_wDhHxBS?^m,96z$k??)3PS?x=Kcp79iDNfn~MgR&)#KdYoDwb%[?J+MpOIO0Gf^jMHd^*~bnh6p4F3]rwpi$tF94MA3HLfBI2nzn:pf48yfCL1y[H0w*0T@TD3yVf$t_OxxP-PE8;Q&flKmeM(1bC~33!?;DTs_Y^Sv!l1fQ%P&y;j@O,f)s!mXtZrUc6wx#k6qhXiue*w+QoXH,uqmvCimr*r=/nBC*2d!Ko+B]V[X83kJJIcxw#dAd6[L5EUmtDCe:dg/&F99502h&_kt+c/Ln-0:UmO3ttM/X+St1a-KqL]_i_,Dbu~T3M7J[aHe1)MXBckFaNAd[zcX7/7Myt(zROTD4q,cCYnGn6q97A),OjHp#Ynjq*CckkO.uMG8hZE29V2cu-oFFBp=zQIpgtUt0gR*3zC!r(+3U&h7i-YE+L=/at(Dr)*v:^6abTtSUee*)E0I6Z+=o@yZ$8^wdhIYLXpl8W&uuAI+gnfMCtM*,e92xEq4K/vV?o*V^A.S1MZ]%OtH.zJKwe%6,U?+5Rtv+lXRK~:]25RRyRL3Ai^K;fkY(5$=Ega73v[[Qmk,;5Rh,c,$n![ou05pvJ?ZIpvu!az]jQKmHc].HKupMftRm$vrvZ067Gi7:?5IFiCZppss^pQ!Dpq&OVoKAJ_VB]i3ulX=)9GP^FFcE(3nh~QUhlN*4fNi.=[wPzwgq_conJ*H!/(~O2+dwB-^(Ovekk]+=NTO#qaL8x,,oENMW=fS6g2SBW)Op(3c&6EY@3[5b-!E5Lc!b@0O*mrUmX!+6=3neSxapb!z/Nx_]NcAgsKbqYCo&Wc%D53p?W_nYH^YCa?q/HORsN^7?WwC^uHYhq_Mk+3Fk_rd+oq50owW35ai:i?@!1/Ou2656Di1n+U4rQDo&-pz]ZQL*!+mfB*v#/F/4z0+3N[6FiaX(VUj5HUq1N,2IP.hACy1jE&_mxgqwM(sYejNC-ci+8KipfB)zHD/nCmM1lDB!XJTWQBZc0.NB2Y#6DoY,23USDF42q;iI4@=!?wLv@@I]=d62m@M8N^Dcb=_teZ8ub*zI!THtfo:g/Tib5$d_hE(18cnaRvjQnFy+#I6,74frZ!9O3JI@WsTL)&U5Zf.gT](!;BzHavssuK42BoCyIFbIOLX,yWG%gHvwwoT;ZtaRzEbNqnOe2de0l5!jYrWLtzma[)tJb3WpXYdP_[LFSH@:uJ99NptW.B-&y9^hk_ITm(NL%UBDW_gqBz_4@?P4i4-Sp+opr4$Iu5K3K5)=Q&&Mm2a@4kQ;ZzRWovO!t.G(Ran17R-yT?5c&lz-i3B00RvbT9R~F1g4].(X4lzNinZEvG*Ab*XrvZh3Kf38u9M-$t_;sJ2ziaD@U]KZ$SyYf?Z61AV~a-.fUwbe,ML_Ri+wnh*zhcVGwN/gGCbfqgw/4;I+T;h!i(V;W(L&y?MNS2o-rx(jpuhm8!Rg5MWb+m_VjD:Z2~Qi&q.77IzZ#]NmI&+PolbX,ED15h4US#)K^u&ZlYd!u)$D!1W)/Tn)2(dZL~[N~tMxol&fdTe_jh@dOxftc/.Z+9b$..0tc,x*s6-8,YCV?YkI0(x]~$JO!,)n_^HDOnK&9eRg$a+ttcFm*sP4]lcZYqKEh#j(PeSFynT-$=:AQasQ*X;[UGh=XYy[?~=9pwdE][1lJG5lZ&wp1WLVGm!:R$Ga3k5!)/Sa]L!sn]%T]LmiFi9fBSy*@Ezd7evD%RdyHRz/Ygmx&(kl)vEja9x3+Jikt:~luyk).If%A_e$xXh5?2S7c5l(fu)]iZoks-@+gnG[39-D-q*hV-#QE:Ws[9SDPyYi#f0bXr]gAO;co]%(*H7IW0:b$sY.s4fZGTGdK9P,^o2flO%?XR*bCr.l/=$,X]d:ORBDW0kY+puvR]8caxh:-gs9E@An..0i*R34/TFa$r3-eOmN!JQ2]V!fI]5ySzB+%+&6QMMa.=T:jV8c@XU)jSZdN,5VFjgx:8f:KOeA!i2cnyb$d@:n-5m!DX.,^~0Qwu25v@w~~k,j#k!@Q%Q&[fltod+z^-Pq(w&Qv7z6d_0:ljO2]K)D!B;_gkjvZ]tuc-vxR/^9!?7cZ-*6HL95L0#lo]EQp/u%8U#j&TVvB#13t!m;Vdq_CEQ8Wg&?B]&_.=!#roDRSj7&WtZb.A!w,ALfx*!odO^S4,^+I0&Df.80ZaIsjmBp#%5;mROQ-flF;N!0Jj=,sD6uOJo5p1Pbqf8KkfPJj(^Ga9^jTU1Q_70:?py.j4[d002P4atYf2m8P,5&gHRdBRaX3U;r*%@UKLS%Wnhtlw&??unY?15dub-L8ruwtvCxQAOKY]bWUXsU?Hj5&,k_bavGyWV$Veh)V%xTjUlLAH-rT~wRZvw:&7%dCz+.vB~Bcy?E:k%0000.]iRtZ)oTLAqV*i8Tjk8^(VUc.VGw&wd/Imdu&ySgtLQVZ,%au+=)#vsj6sXU5QorJQ*IQ3TjD%wqt;yd!L[ExjOUJaWXp&=@~kATJO7Sf=95hUE8lQ!M!x:]v;$w-QH?p2(Y2.T*4V+~2mf/3SbX9)PqV,cJ,oMO1oJUdJ-NbR4gK(au,Y.~NRB@Ts1F=z&^vqI8f^bb(Eu+#5CSxJ&QIU+H7UV5YpW?Blu?OTxcxoy3_-+;fPa,N(z0ez?wJCiGNS5x[t2g5RDMPb9/Fg*oWR6xkG$&JQLTt+%%OEYGNC[7FhM?So~g-Jcbo(z[Yr;q]VX^^7X9wQ%!GW,i=V=]N)-HJm_$1S;fi4jPcbpM#?E:h/mPG03+/VCucw_$iFaO8-8HL?=fk[02?DZ?z3Th@?RMKv?%aI4?;lT^poV2-r-RP6#DST$%L*HLS.Xb0VO~jrO#P~5Uw8C9dp:?X@gtth6PYdS.7oLU.9$-^N5qh/y1BzC!f@Q=e8HTI?IPz.%(9OyO(PMsj[30eV/Ps&]%*w*QxXcoX_1tnPLAbkKRD4$07q8)oE#WNCb;ZDw3U5SOAonCC,l3T;Ys-akrU3Q0I^pcR6q=N,6QV?6WM?PKjSvW[==GJ?m1!RmUYXtf!RtWN8SLd0N=JP7htY]5RS+[=,1V;Tzu52TZ:S=eV!*lpadbp5UGSKO43&=.N&alkTJ;o,lDj_1r(C-(j-;~Jk=+sy*04ngr$YB#1=i~fC!0nHLg:!/@1r^&_lFNAsqn9H*(My&_r~!uR*(Z;ikjSYB.G7K=~z,ISxPo(5ylsj)h1vYbF7Lq!h63F~N@/p5GQ[MTR?P0uWdQU@[([1W.t!b]84^jwzX1ny/ul0*Sy%ac/_(03!v+wb9~~W4WxK2oZ@@DM_?u=Ows%-Qx-L7fL.#8/rs*VgN!y?eXC]=A=ViDqub(3&:cR6di#?-)c,eKg&hzCrPn9N3soOa@uRi?H8CEfWXv_xEcl^@yU7ifFt.ZS?zz;=ePyEpg^L[ol:M)O&_lHni;n#Jp88JS!%!#NCZI$lIa87i?HIBxB;SaG(0)/QUT#RkboiA%!~)(dYazwPh7x*K0X15-F)*zVIRK-V(M3+hQon!p:_73^LtPHI]/1X$]rOfwAg:DbAsto3W[iYwGaSVKmX_zpbE*#ot&~!%G-]].4$7t2C:6tf1mN~W*QDHsZwupSXmJ0n$UT4.gF7POXP-1Y/DbSxG;Zm]Cmtraxdm8mqAP6fM8y41T9M@2Q,?*u7BF[N?[O2xLMl!^HKeV%*3PqzZp-.yLX;Vkdo$UZSpd_+ya4Mz)/.;-lneCAIIFcm?7(OP-ZO$Df5EINeMTDyB)#a*pS5N[+!rhh6LalQxf4Rf]]5$[oK(-gBSffi!RxB$uSxbnrrjbO++v&l^X!Jx61/TSTMyf8VNp6W@ifL$UtVzbx~cFWW0XjvXB0HD(K?L[&uP@-?vabD6CMRY6#~cHdQte:*yEh1qO~?^0X[w6TD%3=rHTCWXxc-r:k]yx)9nZltO@:RjpzJT-h;NIWJIp]Y~m4^Ge8a$/LjW;#LX)kCTo~]&PG3J2WHq)e~&ZF6AO5@JLp8uCfk#l+uG)-rOBhvfmvqMWu,jf*Sy_t-6q5iV^IE;+L5e5m8Dhvdpsvcc8f.*n_=f(#/KXeq#]*l-1hd4OKC?kix[Q8bu$Zbc2(Q:Zd#]W$vrH:XgiT(g0^N+K0e+8PGHfB:/GtkyDE[@p#oFsVFW_1)GNqpCS/69d%c^TI_yK6Hy2we)SDzPbh!=8zb&b3ZI)/9,-g+lA?yaN-8WZ4#iIwL_i68iv5SoRZI8hJwG:,H,.n7+I(e9!#Ib[Z4QQD$/0,U?L]bW]5Lod([oKh=D*:2,81KD7#0Ei$vw-fxS%kK*alO!46C:U;Y+@lVmTA~0001Jgt2OSV.wyVEbTySAN1i=dz:x]000hK6&andXWZ)pwD!*~T%u~t9NIR,lWtQb0NJRu=G-qIjedeg-ccF@,D/]KmuopUcVw,h-Ca]Qum/WX2nHjPd24xb1*qZbs0Ao&DJLX$).gL8VXimn&:a0+s5S9yBADv]$7@q]E9XN:Fhv*b=N_q!sw8HqC6^ia,ckQR=m$lY$Nu933eK_1QH4t2H45p$sPtqWr;.v_/r_3P/KFn55fRjxW;pC+Qje&z5+/TEg&257?aL)H*k/;&pol;s($3$F6?gF6SEPr)v!@@^&)X??Qm1bPY%Z~H]9gc-00hBYX??fU2SEn@g!MDzqSJadLEP3+folX=T$oQWzMiHr!z,U]53-/M?[k3=p%FhS;Vznd$a]l(t2-NX9%?RU-3L(QprLah55-OmsP~KPfrZ9F&q93,L5xSw2si+84ZJ+Ag_AQD+EN#Qfbd]c0T2iB#;]2MsDWQ-PlB[ndDWyE-l@A4f3r&n-M!%la7X~CA0?n=2_S=GQN*DD2]jXoHfX;M8aS3y67qk[P]5,]Hk~3~5-?b3O~FqYdq8Ib]r.fxco,2SixB$?w8]k%tdEtzAOT~!cmN7TqvuGe-sW89*7*SQA%GA;07vj%x-zr#cQup=03d/$HIxl;qK$_mh^~hFI*aS8qytA13*&zv8~aH(4F?a804S7zAONN~4gd,jX7~Up[2%nu0y!XFNAdw+ITJ@#HIxLpS4T&8hjUp#A&L+;:!Xa)a(l/rPk9YlCp7+!s~QrH7s:A,09,0a00%:)2p/U69];8w1GmTt3j@?E00KX7H&R[AJ.uPXVZOWx+t$R~X/@:w[LuVHXs-5/o,9@a=w9o+%dtA(3]9OifP+#[po](LW&]m(06v4Tz(E$$GTl=e1X0*ng,?f*fM!CnpdivhRR&CZH$wy43)YV.BGS=-5~fZdE8zlDqjnmJ$LFuR#,f$u#EVNx.[pDXB7Pd5XU:*u!Nw[lI_xP5FikXoZUE)DwdMC-Ex.uFZD!6@aUd3+ORfSLO&4z=vM7~A.!D]B5:jQygY+)n6(uMG4I(rGq6I?)2wgkLxle&WRnjlJE+@:==r6V)O03o=Z$]B%G_K#Xvz8q5!V&]m2,K/aLb*-r[9#n==KQRh1*a)Cr)ijs!a=Ewhuug3wSYVspsA4ZhbvIkAs29vtD0sG%8ZNb/B&%nup&w?:IX=RVgxD]S~mT;m[*^Ozz!caPs:gk)~qCDt[JeY4=/58]qZLQY;pkKqKHpDm?B#rShKI:dxf@gsARwRBt17cqh2$@-uafkvw1Vr!p8Z;1DSpLia)h5GMldZ2F;n&DO*er)GtKL^A~%;s+t:rv(qzJPrPu0$_I+IKY.KM89),X+k~noQTV4l3UHxwF4Lb@7%=J,sjmn!!+R#eVBy0&WL/ZZ^9zi33T1G@4_@CU:IzES@KVDRO&#ea$Q@91/XDd!&(^V7voc~zxu)b]0842(.6sy~c@+gTh9@S[3)h!@JkdHl@REU*Z+0#PTF&.Ju?r0GN=U_2hB%AP9nokP+40zYzhl;%:TEKf09crHQpzoWGGGM?fD]zMW]CngF5zgUIX_MT^FNk&TQMmAxTGe[FGCzZ5E1R!G7o~u!jI_s3lluytY6QkwE]HgKaVzzgUBIJTBl(E$cc0qHo=c^Y*YCBRun6n$ZfKGsuAD~Z59*@+J4mNN,j9)AX8ej?n];lvZrBk3O@n5[5-,&ISo2JPD:m2nl@@rW3d989&T=ND*4%I2:f4/;QH[g9r?[aBmdAy=r.::-M?iVId]1=mMUp(OfGXz8-A_+ioglEHh2@F8)h1oRpN2a7IgRX2dA1me[XSnf,LN#$&yDvfEN3LU5k=8tsS)Pf:XxreFigQTe*V8f2[1k]16.kvs0V@8E8BSWo,1742t!=p1S8-.#vJSle1Ek00pNj,]lCfPJFS%SD(K==HIT^.*DGVe_Asst]LBZI2Ptg1^9JLVC4%+$z)r5od=-V+1(]VJ2W%TPrKK[kVNviPBFIW5U0^(*DAs,Su#JWj(ct4#OK$mVj0y(Jwz@hS.2/F*)T-Od$@E12ol90$Pl6weI=W!#&yT:,YG0Py-HJPU;3xM2!e~mNVog=6?;(eJ@HLkmd*yhq3p1qESb;gesX;)?B;LBvp^Rh0p2nh(lTQ2-Z2,uum@hHyKilGXNIwS*X!:y1l,WhSLo[sY8?DUGOwdkyD3C+ses@[078bV&YY*u:3Ml;:2hOf?[^A)ZIasJ/Za;l]N7.[Jkb#+CMvA=]n28JaKg-)HN^[*Qjh/n9bsuy]zfiuu~qW;q7Srv&0-=-4&fXVNs#Ur$mh@H&+-oi3ccLUGL;Nf+^[h#q[RU]kTgjlM6yD!#1yJMx@@4UiF?ERR6immLhXko5@rL0G4EiT[ah:mWTJjhlHL.4/CHU.$mar[@o4M/+xSfzvN@2Co2f)$ycGA2p:j=X;xd(@l[nT!l!6aU2(?9$-+!3EfuLzrq_4&$7NT,MxAJQ9svMJw*z_/Irm$#&g;hH]4m7iP4VA]q4X_UPo[2EWOJj0UHFQhdFg1z+CgKo(fy)J:A60S~O&JPM=Y;~Uq_~uW%sbcye$R:XnFzm:gx7;sIgBndQaRwK]m6Ye7T$AaY^e6E#)=$mFJ(RB2psd8yNN1VMN9p)1wiA^LJdEm?2bL!p,xHENr.y?c,x!/wA=S=J!%d_ruiYMcna-LxfH;&ZFT(5b3H-z3FyG%%G1NjOonZWeV3&Q)(=Z/Amd*r+Db7j&p(.cCk6#&TkB-)M3L.$bNXd7X2]$.;/s&(8(EUFoX9FL?f.6vd9Z&F),-&&0mc%6)hi~Z?jmuwm@DcORC^Kw!jPfD6h&w[nujWd3KVxxzQeS8Yt.mW]urA&qjV1d#6h_u0BA*QKlWxZRoDUlJhcFaEO?fq3OQBJC4c^[Yfae2+JAw%nx40-bHqZO,,26b00*bH5Kh.tYj#J0hK8e,j_12h#Wh.0/P3f:vew[=V4Yx7fFM2eP&zcVogKxq1Y8cF*DswqWhQc.yHQg6pk$r/t#,_S8+z:ZSWdicLw&U9fX$hjao2/3-cVMj+sr_(PYyrkYTvlD000G8Bc;~#.B/DSiywLhoW!YYF./Z81_V1=wR%0mxg^mKU1!GFZr0ZsUL3Pnqes6nxKzV#/Zk#OAJr7RFQy5OQPOMg7o42ZsPynTb$_v)zS,)G)Lg#GfOm[x5T)4V,:7L];rwA(X%yov^0b!7.6yG^:R3jS#,H3rdyj*Yy5Aixekl)%:zGLLOSrbl2gwP1o96rF+;XX+P9%a;3UCL4+-V23j4~XDZCVPg#[(GE#34Z.7vaEgL80W$4rJOA-aE&zHH9[Y)GX?S&zckDIHk&Ahgqw);/mvdD0EXBcM2C/v/&9g43)/pD.,GBt6RaKpbU6]Eg#h~xsEboo0va]K%Hk3U-&+icZ$g~0DIR_@DoH@X.Ki&dW?HFwYC,K5PS%]LgzZEfr;3ruH2qj$vn%iV01FAL-P~rng[eI7-bP=glYf[BIrhVF&~5:25OjkN*EsBf&oi9M(.p/=LiZ@U[C?D=~UDK-E2:NMMCB_!w:]:QF(Yw4,2ukal3]:gAwq04!D3)aZRp@5fz5rMtDbHxgY?y=bt=+Pq7^K+-UIRz)p;6z:k3.N0~ABVNeGk9et)q5eIl4#I%VJ2xufC46eqsW3(RF0CbYBjmc4r/TW1H)Nwtp?V.E!0NT(].03]NkVS4a(sdXSzzK,0ffR=FM.QU1/CXg+(hvj/A*!xMBZmp?bBxLDeB&~k07Q~hKmx*~5Cz]lAcp[54iNkRNk9S-RRtt,@y7n60tO?a7ZugO(W8kcakalT01iHs$.4..J.0;E]QwY]DPx*3QGyqj)JD_~Swo_]Lvv5krEvfuUZ(Lbw.kd[3)cbV+9qesSEn~J=]w;~JQTEBe(6sHjd1h50D]HXoIFgpSP(TNOV89m=8E#eAQkfac~_o?wO@*wkO)P*Kn?tkBq#wm^NJ%$M1y~$VhJb?0&sv71_!ZpBKaFE:KycF?VeT4W,E*Jp3z[74+yngtmBr5JGB&#[ZDa]Z^PPL1HjY!r,ai-oG$,+3k!0rbhbzn-tz-TcN2lr?w00%z9&.^+^P!Y)+;2T@Ac~u-A-WS)L~LmCAEwsC$y&vs^ba^lE=UIceCtBLsH@vfc/:Of.587vas99TmMFYH?G9eA2!Cr1C3rW3K.p+6OUE%FT@lUI#owDs/h_IM@;o#D1Fp[ex*gY:PjrDGyB-LA[.qBjH7fQ4.I9x(Eg]%tqk]cnZSIQZfKcb],9&++?+k.pdu6OZ-+Mg0L&(wP@3AgyrdT@ZE!gB&gXgvqN;uvW-T8DAHDBPrGUBrnZ#,w(ACkj$)ds^8Qq.b5NIlP5&ZB#lxqjk@vq!1i+Q%Q-GzOR45NT,Xw5Id#S3OPA/m$VIW1to;+/Hy09a(*yqvJYG!VGh70Y--DSy1qk#SqQg.G,C5,L.N0l6R_-9j*+0Rn4];YS3oV]:J77Dn@.Ni4vtZPeM~xM4XdT)v!8$;?a?s1p~v/7@m#Qhk~csSH3Iz%Xj0dXD6;*@eq[uiX-MaRmJbZx!@CV_1hzKL2)U)(7_?&eY(I.g&u[U?oc8I!]BE.EKb+*r!ZeCV=6@1?_klNNz&#XcwhS*g%=^V_3/%Slro7,I2W-*u5-W)/F[LO(?&][Qn)4P&gZ(K4t?x5^8_)n82m85Y2~6Tw2#AjLb;VRFL:dNzkdF=KlJV+z-(Ri=l=1T)9@[=AD=[me-Z-Emw@~E6FE4I!VH/&j-J&r7oD&Z~ng]p.dN_PoeynC.BW#95jwDQ#;jzL([(V=jZV-#d@VZ&ZuYf,bXHA5u%e;m7q4/mBqI/a*s:)#&&G_r%PTXI^htcNVV7,g6LnR!):/$Gvsw3!@:m12]c*3Jvs_UI!JQN:9zghtYbW]E0I._0a,TWPRcKS5RDBYjllH;Xg3+-Fwrk/*hcJ#?o5=dM[50FcW1[Jy~VJV%E=kFITI:5Rbk~LH9Py8tx_$k15myT-NK(qKw9Iyl8lJ_;eyuV#ru)BZ^ya9K2U^R=jp4]XgsyZ+Rt_r*LF4RJ5oTp9P6G.7*J8~i-E!GDGMw*mRDPx9bOI[=p#SZ(F?=,bSeO%d(9R;fBVt*[TFFS%:;YugIF&7KZs1Q9eJry0mym,#9#7]]D@LGCH+t*%hsnR6CP&7gJgssienov)_,Mg0*im&WswQq[~[uyctdB_pVAF_kyE_g;0lTKKjPu0cXR[&$rs)~SRR:2GlkG;:+Y-DJD.kMc_*imYQ!2_pK8&P.N%safT7b%-s78erySk13nCH3#sv+c,/sk(GM4$+GfCN:Z9()F9(nkHlQpllr;et(-#?KhqH~~-W?[~T7TRIYs&^qlMJWG?)/EN;sqeBG?It)j97;48-2*wcqg/wG/ika[Qk[-rFkF3iDO67H0wjo9hTh@FRF:*?1#g1*ATRhIUJ#E[W/e*HXr]voLQNalQRL.+j:#X,/7GTp.9D#_KqsTv;Wu^YPLq]Bio)g4fV3*bf@$d-c;2H582(qu%(m$jrFinur5NQ=Iq]*VO-IqgWIHi]Ad?lgv*n:6(m4%5A0n@pqGL6A.;)K]WU@a6+u=yhdbhQ+A.cXdUljhS9S94xwD!-=[Oe%BVZ+0eL2LG=7e9F)7X;.3Dc0G8a_c6Ui]q&F.b/m$*m(0q(dcoz!2lo?&YyPBcIYEb6/K0*Q+vc(3tvGxFW^g_bdHFBeQ4%ea-]Ri(AUz4oLCt6oWLTePb=MSI&/b?w-4Ca4HHe98]nVnhtuXDo!6XWi6r2pr$S0cXtjL$#w5Qi=KH=.a,Oj:qsPQU2jSn?eKZ-IJf4n:h;Y&ao9;)[6YM6/bQ;=SCOTLW(TqO_&g(Dp.t1=+uX2_iv*%@O:zitF:/xts9~#xzM]!sx7we3uCKw.C1_0nft:QvQKXuv~g9?AUrfeH$b@A1i84D:F4!w7HFI*-GG(lkyXXQXoRfJF9Qs6z(U4SqQgy/AJry&,Qqb-viSO5iQH3AG$GSHDpxc/rRB4[+CE%EqrAZz_R]Oy1Mu-9pGbF#_i9)4YX$;?Hl(GvGtXB[0ED[9IjSO*8iMGT@L?4lQ4$TuyDy5ixbL+Ap[NeS@!j]6TUz6Lr[skTRbV!%GFFMGptYa6Fgj~0^i#2[)ij1K!xG,k4t3/keyeSiQ!k5~$1k#s^8&&Twbs&F9W,d4xxv.P:Uc?yWG#Cp:r;FKGQlF)jD@;Y&kY(3@!N8Gg^4[.*U0RY!JV&PmV=,Qtti@w;!P#rpYV9C%1w1vvtKW,9^ahY/l8A9EmsSr7z9bitlulEZn21@u~Vfi&8xC1#*zy#k4Z-7d4TNDY*d4J_c!XCM1Xu2ez32Utp;D.GnS:bGDcYvtDQQXN4FkCbos@Ph,k$e$$B*WQVT^:WTroSK&FpSCz96X2.x&.6FK?^DU;#uul+h79u3Wm@l9ATw#G+K(Y0=vE8%8/%.1_-:^r2uz6x(~Dz2vr;Ck^MPLsWx4IHLk]$f9x?RT]8csJI8(#6efYdlhlk:6X1fwlG6Fn=8NA3WqN_tnbgM=3I:a0h[0cE=ti,,=t,seBW,ot60Iag.PHru+@y?8Tts5-X+,&ILYJZlSvR!)Ba4b3w9;i=Mr_;&FAgt:djI8u5[:zvf4J%;IrL4DrWG[w,wR-!dxU8S?-mZZ7uq!ioL0Ge0p~TehUBZDJ(Trkv(u@zkftNa(Co5(y$7cn8.eJkwYz=1ffmO]gb^MQj5_x?V/nuL7U%-14S)k!h1fN~nl5;J1ZhO@b?~cNAPsOW0MY-jEdB#n-Hs.TQ6/C9-#[GZb-eUcVe+V6Bb1-r9@u!dF=OXdAjkl%O9He2wB.A/AW!:vVZXEhv.75h3;UQ0F:AC3v?N^D6p8dE/vj-apsS%1$Lq_PmZV;,5!fHDD;,$93mUMQ5C](m*T4Xb8~~m4ba42w;rRPO)A#=/fB+T_96tD*!0d32u4nJAf&eKAtBd2i91-Q[I6#6J5g7Oa04a[+fC!C9,~k1agyPm_6:tDhC~1gHGL1+80HP9sz?oJCSgYbY@KXd^?al=,07HYL0FuM=5hw%!DB:itN&p-1kS:lk2p!F2umCs?jx/!qDD6JiVLP9dd~N[w6V=89y?;/AmgICt!)R_[(Oz%;:~EbebC1?0UOS+;V;P5%%SmoVIMRf5A@CG%9EAdO$,uA+@R^4l43onkz^q3H;BOZ]fO])UxA,kI)wD~:q@5&2aX1oSMX0.H(QzgINN7!S3BXCnNCU-2Z/r@Wd!$/uwCsTZ8!ur^KfiF?pXun?BIl(*g,MFx74Ogkrf!jZ;iGK(-DPDtN[2#!1x?bsmA21~j8Bw+Cn*2F(qI%TB/#X*Da_rIWES^Fp[s],AhZAhPDA,%ddT4ypu59:nQq%Mn1;(nD:*F]WQb0nHGhWys7u86?RYjn0AVSaAPBSovTVUqC=Yvv5aR3UxY&A0w1@Hh0xe4?:)opaCX0zDp#;h(]]laO^9+mAF(^kHRW._OvQY3H5w_&g/gEj/F?MqQ/t%LPIL!l(I[wBL)W#^tpSq/,-VBt];IjuIcII#J!ZA847E5h8H#xjmZLP5yP5_+z2]it%qyPUxzzD=Kf@18ln!?Q)xZTl5h^d5D0qPa[Ll6K5iA,$mNpL!kr&Km=0X+Q3JkTfIvq5w8P(a,5I6~)wQs)I?N:jTKX5FY]2][2![wth7U;Z3R62jzd/F&OcH]AuVuSZ*ikYLfc4swMx5U1Lbb0pB+t,Nva:xQj(%g#0B8;xag@fbvQ@(s1bLzL2qffVmy9Es@eC*&T1;~Zrd@=rvG!;8sxS3bxXst$^_Te?bC202esPoK~@E]@xO-WuA53]O?VWHeHb8$;AB9vL-vK.(ZUyEOkbZZa(!glOhyVeaJI=bxHatWOZ%6+4luhqZLJ[135FGjgaBGuigG2hP5gh-X!]-]OsdQ=~@Y+!gB-Jjk=;6WQW[ls+H;Erc$LC@ze9i1rjuKmY&_q[,lZ&HQ9[0IceX0J(mSqBP^cPW&M:t7qf*1JeOV=_)jWGpS@MA(pBXirt~@W:k13PVo%2NznTfREv=!.(WK$r[L[UU-E%29Kl7C*@09JLW^X*PH]c4[wLobU[JA9dzDxJW*;1u0UP4(&9wr=!(g_9P_EdEherqm27Y,z5M5n:hf9D+08%D.P_l$lq$Cdu^Mmf*[H2Cx$FJhHU=ufj1%Lnm9zVd%6&qSiBisY./MnPkuJfy:jGinF$/C*/TI&FgN(NdF/PyBpC4bJt]%C1gB4LhP4Ki6W6qSHx,$F?*BRTUB(R*^-8Cd&IC3^]gEz83)(zcSH!bvW(1keBiXFA4#tJ^+lQMZd~VVjbQ:ijVuj^Dk^HieZ82[Ld?1i%:QffU(K,&ZdZxsc(iF_&RA8*xeeo+_~C,iP@=/8iKXe=#,Vhq^0v001XMN.0EtA*m[w/S-u~g;8KA1$QBU5Z$yG6$tpsD(;rM$:Xw9zOLFPhmGA9LIHH,iw11ssd2#qE]zjoFA2V(cTCDe/(dNzWO3?bkfhTQ%2s8~6W7xY0Cg7OQe.;X8__RVPk,G-#F?FZ7fVK01Qho?Xnr@E,pE,ab~!fD3p[:zpexd^+922uhm^T#L9idd5[piGPo%.oZq1OH$-=kCyqG),wNv%FAR!YC$FMGBgUnXdZbuS)aDYx9YMtSsX]WwU&e,WR6l]nEIm.&-04kfs[.hZ0(QmA[#I3v2S;Zu%4__7z1xTfu5)L774gkjKLu3w)G9iV_ER9uBDsGf#=DdjQ+C8;kS[tWoZn)R/-LOX2ljOW,D?iIMN.b21iZT!TfvWKN5W#~T4KBm+cU(:EYAc..XfD7ZP*k2bpg$mqfUD7M4sD.(pee!$.G~[-Q#GIhVHaTR3+2ibeC+=Q/]nO1chnEGnv5dU140zGsN=x((E*SqEa#8eQUDMw+TZ~PQQX!@XW8%o%Rw:@Lv?:rKr9RgghMJnNWxqI?Hky#r5qIjGet_T?m[WA02DE&,a,jnQVMtzK%_FM5sOFwej_-;$LNZpLX$A5h#,l6xGA/uGFy.I1wC^eXX1&pe10lAhy^0M(ds2_;;~uR$_!$g0rh3O#;2M2pD9]XVzfty/+6VT=Y6hcg2mXL3^JF=P%R^7Y?y)x[PTrkZ7:M^#Ky7=oX^=D8TEiY0g;n-0uLl8ARMR2h(sl/&A@:?C.hWGJOnK*;.d&JyW/!fO$ys%wr-Dx+#,w/IPeI(KB$xyA&=Vn&hrPDtMHDs0Y!4[0R+/X0W9p^aR5[o5fz]jZptOOA(s+:n&]U6f0Hh0%_Q*L2E-lA4J2-@fHwu*X8_=DLMI1?IpC08KLCZs9u+A&c,yOh!!qK4n,$P-,s0:YhIN,^;L$;z&(q&LBI$CYA%KlU,mv,3/g!8Y,fuiJD:bcC)/cy%fC5oLNEm(8rAG^002SE+W_csPz+x5cw:m/aS=kk1g^)z2n5YKUp-#z.*q-%s*7=]miJD.Fkh^gXOp3MMa30QW0j-rhIPAQ#vsm+afW-v7qsa,Mk.=&2y1T*xsn:FPmu)xe.gbIbp4KE16F([#K&vn?R#3A+(!6F0O~C!4-H(#lVCzt1u4^Yp[I+?5J?[2g^E/;2PmejmoViK])l0a%31-D*p%nxmBQ=A$&XlQa#3GQbc-JH.3sAqz:[z3c$KKk(;BoUiW0)[MEWo.ZNOU!s;1f*of0D5C[)S2]s-DJym*6&:dCdxTn5]T/R&y$8U;kQ8Jl6NB66HE5-#&4?68,@]w+If)1Sy4.q^K^OhfN-wP%05W7[)[N=nJ:ybJ-*R+XMz^WngKCJkYzjqTm1jNC;F&BIw+r(icGf2;k[af:D6H^41$nBNzYqKlyUt!Iv2jURC4^Ouyoar9,))zD0JDpb:n-h;e=AQ5o?VVVZQgqDbCOxTgy@Z6uvNZ(qw2b4x8eW?u%yC0R^Yauc,d-KlOG&gzi?EM&C=G,]k?HDCphoGP7eYBSq]X/EdV+$zAph[ulJUw8tT=Q7zV1n9K^ChwRLPR%QEX;nuq[WLkXY#xVj/cOtz!0AP[[V:H,!fV745?w($Kw6O#9_xzGePTNs/lSZda_w%DZr;FP1u(c(CT5?nJbz-RDIt7r]$*oQv/cGQkcqWZ?]KT)0~!kq/+m,=oy4@Bj.%-QF$EVwnmH4V)+v*jvjTX]68_m9g/U=r-z%5*J/44s$e+xgX2Ljz1)9dshdR-cM=~;F7b2F;7m/PSSR+6H/#d:9RZDdK1Ernn(4*J@lNs(BumZ.Wxuh,XRf(wPrTmt1J7.U2Nqgqqc#!;6kq3$Ogr!d@s1-GWuPXFgEp.aQNYp~,F2r[QuA6D.pdKY#Z5/_)fc]FVqd!gxN4S/l]Vp4?MN*x1[KdgV)0X~+WpuqcS@t.WM3i-.G;$h$m/oY!:mPDl(=H/83k86pW&r45d@;LE?eTo#wDVoWG&4BWc=H#aRB%~uGiCPj@JN%d1Q$3ZVwoasY_G38S5?)E?=qIIqQHk-w4v-tMJWIO-TT;*guN-+p8$x?B3b*_Ewv-De&*#Bvp*s5=oJ_:Q[_krWvSg^(%C*~44_[T565mL=g8,*?BPnJ%t~o~(JC(3p_%ZD;np@P7Wv9tsU2n%ATJ$J[f*pHI:-shdd0O!I?V2!!rdyZ4x)k9BwNpi]t,oyZurZq&5jIatE+Qusj8ajh^8:HuVCmytXO#tHQt]DW^vMY/4@%Q,rOR=L)y5yLhD=/&PSHzs?pV]4oKxhp2k_QA~_G02E3,#ZOCjyDdtJlN5w8BvnV=0s9?quqv,MoxRnTW+up_TJfZ**(pAcRZ//lBdE5e9OpZ5!]_N;/6xGh3(Lei.XY5F)ByHV+UA[jYapIXh;d6KDUo*-ZpF.HY1(lUidRKwx0,6B#SpZF8)EuQ:[l?iM%wQ=PAa^Axd)QnC)53+MIN+/9K[-fs(U$.9d3g;JFE-b,R8kuu;gB~c0B?EqNO_-~joa$q5P/;L/-kEd0W671mxs0hVhcxwTm.j;FzWn3Kt4_k^MUTba[=b;VG.E*PnC&#wRQj;xB;),m=-]F0tjntF+*SgG6rNQ4.svn^1;K*II%V-bH^9/0004jAmlT)mc_jZH%0IKhzWD1[K[H%d?&IPfsq:I(&B1VU.d~:UK)/xozGi:,equz:jTB8i_aesai&T7WB#Z&z^un8wU&*%s^_lj-W^5F4=$Tpm&w6,432BwWDl4K[FNx56S#~O0028qP;_r,w0B$rzp/wT(0Aan;PpN.;2*N2?*MbgoM7Z/h_HL#%k3/(TM?i1Ri2CgEUwJT/6laai-JS-o]4uja]Xy7&3&(mOy8,F-3;4-5P!EJXjcgQV2&/Imp4wHADDZY7%q4w7Ha/s7@(&?J4u~bclR*D7Iv:@%e#A?5aN?Z[PK$5Beb/gN?q]TOMEs&DbQ?f3KDSo$fX=%2K%7Mh4=Kp(&OPOiuNiCnrwP/CXwZdTC:x,Zt+*T4$#9$,1VZ&CTeN?jcKod?Tn8,y]^j2qXZOsA8_vK,Lea)e^UG-M;UT[KN8mriQ/RIJugLXJWq&=&o3MKCid-$-L#cpl,E!3y611XjhJfT%_HYd8mjFy8GnRA-ZoZ(/[f:w05#mY4TYiL5p0X,j1(RzZbgW3Bd-oI$Qi^J%JNl.L(a_&N3fKDkq@FJyD5sts7O0y%JJN*,ZBp8[-A$BkpN@ohjH4qkjSrvM/&+^YV&Ql&H%:M^EA2He#!tdfI=)Rg*yVdBLpYIbt5KCQ;ea9?MDv-g@16yiW42^Yc~tvA4T!C&(L^nX?aGG:xoj~!X(lU0p^tq/LV*M:8)1*&L3oBBVK+(G*Sh@)@eu]dlsUmoY)sx9ft+qX,SVQBVK+0sfe232cG[l6anu5xq&Y)c!SWQ?s&Q&4#YE?3^kqLZ@4fCO&B@GM-C:p2LpU9PcR2v24ixxmb3sw4;IY_IL=QA60[?K)NzbNfXXsbaE]ObttC7tkN0bKAvS?S3Xd6#:)HpNtBei;5/@0nNX+-qElQ3rvJx(i01gi3M,d2rOap^aqyQ[-A-1Cx9Pj[IATTn100]j+S4UD-;&h+90)U%a:Ig9wV4K([3,E$+$BrPl9a@q0XT%x(6L:HJu8uuKR(xMU0:&jAz_VryKuj4JfC3]DCrStobpU_dpSjhD7=^SgGB9Bb1&azZSsrVEKmrGI[j?IeXX*a_fSK~CBl!donj/gAFy6wS=2oo+aoU]$fZ8L[v/]q2PZ2c70v1nb-iw[0jd8dR#$Af%CItGAm-ixk1+io46-81N5Q_L5Q,VK0DCoBh@W]C!2s&KeC:EMP8&f*;6I]SpxR;tr#2F3.[e*tW-0Pu;JQ*hYqyj.r2mu3bq:QUI,[NA(4T@5wN_AjUd~&A]u:Wb-f=H.O3yjnV@u!W990Cfzp#T9v4w^6R.U(f!3spTtf9KX30TYvyXgpd0L5yv94r^k]0%[z.1X2Ll(?&]qQcV!:2l/3LF,_vpmPt9G=HZ2j@,lxUS.AU_K-y)Ph,4y!PL=#s?5PYwHg*rKhKPoNl=h23NB]gj7=/v25r~&o!@5e$3HAk(,bakvFyjFqq[*bs/TFy;72hbur&@YtbBK48hfLWkF/?3IUTs*TbA0fMN1I!KE#JB@bFMZjsf82pnsoq$eyH(6B!UCb(J*k~rTpFQlt3U0xfvOqscs?N*hY/Pd8NLPR;Q-p(:(FzYJb[%esCNRi/H+^;)[PXH5J^Qx1bSVE?)4qq81u5=3]dQJZ0g~JVX.L92RNd9[;7NqcW6KQHe;(AOvcfqB1NmNpH=?F_T;dbH((WnP#*CU(C72f(j[]R/YVvWfymVaswN54k+W%6$hel[bdVLSuw^oB~=hG#f(qLIK90_:3YfH=qzXiw0*9K:Hy*p*S1mi6a3Iz5(-s27)=#LmY@v)a:RS[)F?w?mdf_kTlwPj=@wFKEC[0;n[Hn.emty_,+#b23@w5bB&#@v(u~9cf.MJ4g/x5Oa$0#zY:-E1%dY2dSR#=v*q%a7VJOlUtr/0;#YGTP$6s^N?/qSzAwx,H:UJ0gXZf9mm,zKTf8i^,p.qh~M=,uspsPurw5ccy/JmM,0AR3hSy0-Myzqd8TV0Z;SXEts*(c8s0td0?3RBnsi#S~bX.6rOT&:FC9&@C$fB*mkasa&rtrEy&S7!n-SMg-/,VYe~rkS_djZD_9*M4%Y;GkH*QHJ,?7jE+uy;dW$WfDhk1bu)CE[OzwKM=&:V7yDO]xCXX[$T4YmlwM^P^)Lc1a!FS0hC8vcb0oLmLlGX.QU=%vtgnjdCPOHS[xG/Beq5/ycQtIW~?:_QveVxr;GZs+k7&f3O!e;1D,hL9_MD0NBt(z,n2qBvfbQ&*$x2d:1Oyi&].]FI=BmF4DP%qteot+Qp7wx1Y+Dr8Nno+-YBQ($uNcmz)hV2c_)X2eB/ismWGl99qR%u%-JG9j.H4q[Nr**qX)(a@N6%nLdbO(lJSD_-E!W/=kC?N9V#@XN3-)^nQuodysdGrEfX!#Px%60sl]CdI#x9o6;06c;HwT2!//)gU049gsRqipaC!)7%kl(1l([~Hv~cQ+)hbruj28;MAsH5Uc9^tD=&L4m+9UV;:=):kU[56QYf-4;dW2nFWHy+.+5iw0e_STvYCq5iNTY+f30r6[&1D([RK[S^0O1VR&B=9zT6YKVBB2SGYbUzmA/;D*5b%UZS9n%Zb#T(rK,i:w)nym_(RD(&41)mY-vE4=/0,47u8t:7Tlwp0*L&K0=ep[n3l;1gZ$:l8Fz;=!.?^:?3ES,jhgw6yIvtKdH-nsVF4CPOh]yyMX(rLa0a;YtCI!E6fEG;vU/WLGu?6z6!XqsFrFG-$KnAKr-(%!(s;k[;j/+K?DoXE3Noi0lg7ZTW9$2SvPj6*Jih!R;;CvdrIs*k_RgD5JG_qm~qvNJL2&SFkno:BH#Y6_udl!sV(25x1R.L(2oCf3)Bnb.+Kpjlztd#IQpbRb/gkSFLGy;3-3X+rnVrUeM161G,G%h@_A*kC(fk@GGmluHG:tF-J%?dkT(vG-oOisGQxGfssXO;pYuq.MkM.qsiQ*1f1@tIudlQc(DnGN(;uB4D0ecHss=926E2~RyT52L,kYyuh[cPB~hA+;7N#aL~pOkcyKribZJ,=]E3tZpsPfJO%oNm4tT;V,cnR=,SvfQMz_nV7&*Bp+pK+c^JN%9NUf6V?FU=UEpjs4d52)]@Pu]V!T,i&5oK7!p[11(wqfs:KEMKdlOpCj_n&gb^=bIF9!;+5M^yH~^g6V-tUjEI4gM.rezsiUdVumb$ogKY!;u(i,;N&_mJ:7OiC/N~u8ug=6Hm/Rqo#;;aZvOU1g1CIvz%WiY=/4hqm.&b?z]0omhO/e90lHdEs2k4Gc?gyl&e0_%q#=d6_(X?X$G:j5C+[-K4nY@^c!bKbB@%eUuZ#8b,&QMEZPXC.0jvq8Xx[n,=Pvk=7!GA_qpq88CfWfs67Er5loh/XjcLx)g^;H~sV(Y@EFfA!eh1T2[8xqk0^jfD-oSuqbWoRfaTE*1Wg9$Lz?Dk?b#Rq$:[4T?,!CH+)SvNuW:1r);o-wS!i,.4x*5mehwobos@/6kapt8nUVVdg]*QI~K:(l(=-yHH[-4IZ5oqEqGA1F647x.xPV9mu[A.L*]0o7U]kFR?[6(bResAe%mH19$~TCTseXMB+S~iF7.CStc)I[KCUx10JRn,!-9tPmK~96UOtFFHL/AU9ze,LmSQnE-r^13U*PKw$0g.Bu,@m/vmNcA!u!^PM/8#8qr5ZY#N570wtUnZ!]mw)-.!sMz]myC]J4+Yz)p@?5t)(d1zK[?@dbggeU;_-UG$1,kVK/CZ!6.iJJs?v+c[X97%iZf7g:@Lt(F13FKZnD$s5NW$4z(]?qvhdaY2W=ca+K84Fs6:tZU.3W!#yenbk](RaP+eFW1B=-&C&7GD4FNpT]_--G_!xa2Ip)o.4YGpK!MsgtwVZe;;V1@8_]EFm+6ZkP[bfyO@9X,EHZsGNifBGfb_r#o*,:B/XYlZn5QJfykLI-43J,UQ3.VPXrLpRZ~j]_j9V5;D2Fe&*;2HQ.-RB)T=o&kBuN/%pX~5sFmN!CH.4jgD+k=b~0-Cn^7=v$9L=]G;!-w*Po8myV.:Z@@OvPBAJ(rtt6uLV)GHk!]m;cb)qX4qd(r=E~%IlgxxqdGKgQy+Gy3hVsGajt5g69^/./RUqz4jHB/2*n$hQTjHmG)li57.ex)[9@FvO+#~U$*1]wa@g@A+l,b#eTgU#$T0UNu6%pyhQ=-Yatd?o]$;%DqWdw0sgiaOqZoUl~YT71h!?@#U+iRH^Q@19?G[pLnQy%PtMK7fz:vibs@H,LZP/4xQqtzi-r.7t9cp3?!F3x7t#:?b[qF#,O0b/0NzKdzR0w)d0#eN[=jw)E7P%6kWNw)IJ4heXIj#%IX.mE2%8do]SDS45%-r=1d*t6%NWBsqFv[sQUE5ky/Qa-0[RpBWm8^W:xerB+fO8&u~$O?UwZk,+EFL6gU&NLxf*7u-#ga.u#6)C5]Av;VVW.VOo/itzubxOZdZ5UbB1dZ7Tf[6)ZkZT7B3o2PVCO9H;v#Bb,YU_@(M*2a6XipIh90vpnT9Uv3JKcz&F:.-bUcBeZW$@^B!/&fK/WGB0Z6QL31tXswZoV+u4J.@XgLCH@/BJ9ODy9:kz%(_UWIYaMv0s3]VOB:~2NDJyqNy$g/t)XP]$zl]y0lM4PYmOz0QJ2+dpmkl395nejb%F?rQ:4I:8X8QCC[7^16q(BpcIGz@14[JTceyRm3b^6mdc=Tt@9J*:QELOA)0Qicj%acfT0;HsfZ6L=~Z9pKDE0b.2gpXu;R$l+74m+#jEJZtT82TlA!Cch0(o65oRuHfjs+Ocl,v(Y3x=u=c5~p4X2EyeUTe/vbY)^)(Q-PDwida+D1nVdHbyVKo8z&]e-34Em?SkJP7^.5PhOKK03f0[A)zU%gdxGk[AS+:gV7EnTj]e!n877z3MPAtgcVygUUO*DBN*#mm7M~/~!UYVLLq%L)[fl1dz&[hHvdI2lGsaZ/u&,Za=_#2m[^^0lmo89IZA)]hlERMwOx:x96v%vTmpAOcK4=&)X9SL7Hz=yF[q?l5A@6dF;,O%yn@:cY(S(DUgb-Xo,/4^7n=@Yk#.P-rkdlt]DJ1WQdgLsAzG)%bg?019sNdqPgKS8FZy!sjY592[UrAwXhN4=b(^Y4VMiG!@S1L*@vnQOg-QTUsiP54%hZ$DIdPNLK27fj?3@uNo[~THF0iPU@mn/MQKbq8$o(&1+*FeBj[ahoLSDa%aV+]jfdP2+-cX.!%=HBkD!Fi1Qx:PjEgqXjBNSf6y8tCR5Ddu5^Ag702"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0520Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0520Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0520Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0520 : Input :=
  mkInput 173 1 .bound
    (37141778122215881788301724548864406217819800623930322132173249828015915045487 /
      225300662945966390022093870819707834023968501582850625000000000000000000000000)
    half0520Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0521Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0521Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0521Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0521 : Input :=
  mkInput 173 2 .bound
    (146557326692586466361162434230088462997711114830753474782760471111055169331177 /
      901202652685068214575849006829627390027093504220935000000000000000000000000000)
    half0521Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0522Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0522Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0522Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0522 : Input :=
  mkInput 174 0 .bound
    (1675378992524116313620564323235823 / 7812499976562500000000000000000000)
    half0522Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0523Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0523Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0523Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0523 : Input :=
  mkInput 174 1 .bound
    (178475756175022620051943109271932893995225029361397551098594010312353819822003 /
      1134435013607193416339002618111097209759958688716802500000000000000000000000000)
    half0523Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0524Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0524Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0524Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0524 : Input :=
  mkInput 174 2 .bound
    (8723151371033005196338406969483502136931739752537620060300161593574589561691 /
      56721750680359670816950130905554860487997934435840125000000000000000000000000)
    half0524Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0525Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0525Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0525Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0525 : Input :=
  mkInput 175 0 .bound
    (5320774536827308314271008494374577 / 24999999925000000000000000000000000)
    half0525Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0526Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0526Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0526Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0526 : Input :=
  mkInput 175 1 .bound
    (8228841570678475419383037457490458248067841858810623273932539545231682334971 /
      52358539194279851659793981351472478030709801470387750000000000000000000000000)
    half0526Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0527Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0527Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0527Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0527 : Input :=
  mkInput 175 2 .bound
    (16304511187137327512678414882085796195927215910957661359889912055781376287299 /
      104717078388559703319587962702944956061419602940775500000000000000000000000000)
    half0527Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0528Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0528Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0528Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0528 : Input :=
  mkInput 176 0 .bound
    (1324090843526847402783779858192217038706829124957627 / 6249999925000000293749999625000000000000000000000000)
    half0528Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0529Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0529Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0529Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0529 : Input :=
  mkInput 176 1 .bound
    (180993474206524106405951732553125002698944820647762761977307960038721897728751862536953 /
      1134435028354848678315143442437718883780200359904878872566395000000000000000000000000000)
    half0529Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0530Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0530Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0530Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0530 : Input :=
  mkInput 176 2 .bound
    (14724205534282565362183162724685054262632482528232970795012343827632057492590558170447 /
      94536251133932784883989387677674512041746227430165420071288750000000000000000000000000)
    half0530Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0531Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0531Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0531Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0531 : Input :=
  mkInput 177 0 .bound
    (50966209094091522070760403663782591 / 249999999750000000000000000000000000)
    half0531Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0532Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0532Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0532Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0532 : Input :=
  mkInput 177 1 .bound
    (76139570183788736004025265165793362915744925355578507294861399160080798082720886916173 /
      450601326793135431828053301727791151326768339261575256331402500000000000000000000000000)
    half0532Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0533Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0533Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0533Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0533 : Input :=
  mkInput 177 2 .bound
    (76139570183788736004025265165793362915744925355578507294861399160080798082720886916173 /
      450601326793135431828053301727791151326768339261575256331402500000000000000000000000000)
    half0533Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0534Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0534Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0534Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0534 : Input :=
  mkInput 178 0 .bound
    (234463532240252458304930618123357862451939 / 1116071427455357140625000000000000000000000)
    half0534Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0535Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0535Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0535Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0535 : Input :=
  mkInput 178 1 .bound
    (22709255873411446079832415976865922933059243998620533368575603208875533599951381941327 /
      141804376417290423640576973179136496692220533649610640320799375000000000000000000000000)
    half0535Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0520, half0520Geometry⟩,
  ⟨half0521, half0521Geometry⟩,
  ⟨half0522, half0522Geometry⟩,
  ⟨half0523, half0523Geometry⟩,
  ⟨half0524, half0524Geometry⟩,
  ⟨half0525, half0525Geometry⟩,
  ⟨half0526, half0526Geometry⟩,
  ⟨half0527, half0527Geometry⟩,
  ⟨half0528, half0528Geometry⟩,
  ⟨half0529, half0529Geometry⟩,
  ⟨half0530, half0530Geometry⟩,
  ⟨half0531, half0531Geometry⟩,
  ⟨half0532, half0532Geometry⟩,
  ⟨half0533, half0533Geometry⟩,
  ⟨half0534, half0534Geometry⟩,
  ⟨half0535, half0535Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0520_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0520, half0520Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0520_check : half0520.check = true := half0520_accepted.1
theorem half0520_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0520Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0520Rows = true := half0520_accepted.2.1
theorem half0520_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0520Geometry half0520 = true := half0520_accepted.2.2.1
theorem half0520_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0520Geometry = true := half0520_accepted.2.2.2.1
theorem half0520_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0520 = true := half0520_accepted.2.2.2.2
theorem half0520_source_rows : half0520Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0520Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0520_source_check

private theorem half0521_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0521, half0521Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0521_check : half0521.check = true := half0521_accepted.1
theorem half0521_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0521Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0521Rows = true := half0521_accepted.2.1
theorem half0521_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0521Geometry half0521 = true := half0521_accepted.2.2.1
theorem half0521_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0521Geometry = true := half0521_accepted.2.2.2.1
theorem half0521_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0521 = true := half0521_accepted.2.2.2.2
theorem half0521_source_rows : half0521Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0521Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0521_source_check

private theorem half0522_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0522, half0522Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0522_check : half0522.check = true := half0522_accepted.1
theorem half0522_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0522Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0522Rows = true := half0522_accepted.2.1
theorem half0522_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0522Geometry half0522 = true := half0522_accepted.2.2.1
theorem half0522_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0522Geometry = true := half0522_accepted.2.2.2.1
theorem half0522_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0522 = true := half0522_accepted.2.2.2.2
theorem half0522_source_rows : half0522Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0522Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0522_source_check

private theorem half0523_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0523, half0523Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0523_check : half0523.check = true := half0523_accepted.1
theorem half0523_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0523Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0523Rows = true := half0523_accepted.2.1
theorem half0523_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0523Geometry half0523 = true := half0523_accepted.2.2.1
theorem half0523_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0523Geometry = true := half0523_accepted.2.2.2.1
theorem half0523_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0523 = true := half0523_accepted.2.2.2.2
theorem half0523_source_rows : half0523Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0523Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0523_source_check

private theorem half0524_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0524, half0524Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0524_check : half0524.check = true := half0524_accepted.1
theorem half0524_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0524Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0524Rows = true := half0524_accepted.2.1
theorem half0524_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0524Geometry half0524 = true := half0524_accepted.2.2.1
theorem half0524_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0524Geometry = true := half0524_accepted.2.2.2.1
theorem half0524_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0524 = true := half0524_accepted.2.2.2.2
theorem half0524_source_rows : half0524Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0524Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0524_source_check

private theorem half0525_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0525, half0525Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0525_check : half0525.check = true := half0525_accepted.1
theorem half0525_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0525Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0525Rows = true := half0525_accepted.2.1
theorem half0525_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0525Geometry half0525 = true := half0525_accepted.2.2.1
theorem half0525_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0525Geometry = true := half0525_accepted.2.2.2.1
theorem half0525_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0525 = true := half0525_accepted.2.2.2.2
theorem half0525_source_rows : half0525Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0525Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0525_source_check

private theorem half0526_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0526, half0526Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0526_check : half0526.check = true := half0526_accepted.1
theorem half0526_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0526Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0526Rows = true := half0526_accepted.2.1
theorem half0526_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0526Geometry half0526 = true := half0526_accepted.2.2.1
theorem half0526_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0526Geometry = true := half0526_accepted.2.2.2.1
theorem half0526_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0526 = true := half0526_accepted.2.2.2.2
theorem half0526_source_rows : half0526Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0526Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0526_source_check

private theorem half0527_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0527, half0527Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0527_check : half0527.check = true := half0527_accepted.1
theorem half0527_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0527Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0527Rows = true := half0527_accepted.2.1
theorem half0527_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0527Geometry half0527 = true := half0527_accepted.2.2.1
theorem half0527_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0527Geometry = true := half0527_accepted.2.2.2.1
theorem half0527_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0527 = true := half0527_accepted.2.2.2.2
theorem half0527_source_rows : half0527Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0527Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0527_source_check

private theorem half0528_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0528, half0528Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0528_check : half0528.check = true := half0528_accepted.1
theorem half0528_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0528Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0528Rows = true := half0528_accepted.2.1
theorem half0528_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0528Geometry half0528 = true := half0528_accepted.2.2.1
theorem half0528_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0528Geometry = true := half0528_accepted.2.2.2.1
theorem half0528_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0528 = true := half0528_accepted.2.2.2.2
theorem half0528_source_rows : half0528Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0528Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0528_source_check

private theorem half0529_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0529, half0529Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0529_check : half0529.check = true := half0529_accepted.1
theorem half0529_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0529Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0529Rows = true := half0529_accepted.2.1
theorem half0529_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0529Geometry half0529 = true := half0529_accepted.2.2.1
theorem half0529_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0529Geometry = true := half0529_accepted.2.2.2.1
theorem half0529_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0529 = true := half0529_accepted.2.2.2.2
theorem half0529_source_rows : half0529Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0529Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0529_source_check

private theorem half0530_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0530, half0530Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0530_check : half0530.check = true := half0530_accepted.1
theorem half0530_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0530Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0530Rows = true := half0530_accepted.2.1
theorem half0530_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0530Geometry half0530 = true := half0530_accepted.2.2.1
theorem half0530_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0530Geometry = true := half0530_accepted.2.2.2.1
theorem half0530_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0530 = true := half0530_accepted.2.2.2.2
theorem half0530_source_rows : half0530Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0530Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0530_source_check

private theorem half0531_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0531, half0531Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0531_check : half0531.check = true := half0531_accepted.1
theorem half0531_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0531Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0531Rows = true := half0531_accepted.2.1
theorem half0531_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0531Geometry half0531 = true := half0531_accepted.2.2.1
theorem half0531_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0531Geometry = true := half0531_accepted.2.2.2.1
theorem half0531_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0531 = true := half0531_accepted.2.2.2.2
theorem half0531_source_rows : half0531Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0531Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0531_source_check

private theorem half0532_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0532, half0532Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0532_check : half0532.check = true := half0532_accepted.1
theorem half0532_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0532Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0532Rows = true := half0532_accepted.2.1
theorem half0532_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0532Geometry half0532 = true := half0532_accepted.2.2.1
theorem half0532_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0532Geometry = true := half0532_accepted.2.2.2.1
theorem half0532_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0532 = true := half0532_accepted.2.2.2.2
theorem half0532_source_rows : half0532Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0532Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0532_source_check

private theorem half0533_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0533, half0533Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0533_check : half0533.check = true := half0533_accepted.1
theorem half0533_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0533Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0533Rows = true := half0533_accepted.2.1
theorem half0533_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0533Geometry half0533 = true := half0533_accepted.2.2.1
theorem half0533_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0533Geometry = true := half0533_accepted.2.2.2.1
theorem half0533_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0533 = true := half0533_accepted.2.2.2.2
theorem half0533_source_rows : half0533Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0533Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0533_source_check

private theorem half0534_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0534, half0534Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0534_check : half0534.check = true := half0534_accepted.1
theorem half0534_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0534Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0534Rows = true := half0534_accepted.2.1
theorem half0534_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0534Geometry half0534 = true := half0534_accepted.2.2.1
theorem half0534_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0534Geometry = true := half0534_accepted.2.2.2.1
theorem half0534_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0534 = true := half0534_accepted.2.2.2.2
theorem half0534_source_rows : half0534Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0534Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0534_source_check

private theorem half0535_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0535, half0535Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0535_check : half0535.check = true := half0535_accepted.1
theorem half0535_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0535Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0535Rows = true := half0535_accepted.2.1
theorem half0535_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0535Geometry half0535 = true := half0535_accepted.2.2.1
theorem half0535_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0535Geometry = true := half0535_accepted.2.2.2.1
theorem half0535_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0535 = true := half0535_accepted.2.2.2.2
theorem half0535_source_rows : half0535Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0535Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0535_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0520_check, half0521_check, half0522_check, half0523_check, half0524_check, half0525_check, half0526_check, half0527_check, half0528_check,
    half0529_check, half0530_check, half0531_check, half0532_check, half0533_check, half0534_check, half0535_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block031
