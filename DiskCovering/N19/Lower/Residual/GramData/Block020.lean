module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block020
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨7512, r"4FOX@2k1K3)~J9Alz.1hfCJp;fOneZ0q(WRU$2CKzTSv]@3*#_iL[(V*TR4k&9cBR1@A&(9U2S:Ml;hq24hxKdOih0Bk_.JJ&+Gx%z*KhWDgo+&OiY8J&0rv9*_QMvR@p]0r%5L1;i=7B8UQhhD+wg^HlzTkLZ%/n5S5PkOzJ-mGRm@i~tvNiHXV@$[k#xa=s;.4!jBHuC^^[04[b8&ae:_EjdoI7Q^E[@XV@tTS!,(YX(t[fv%(gDO3Qke=TJf0FMwPhy~/7nZyD&01MPgeRwxx(MpkT8D#(q7c8Iw4&#&nxBxo]AXdTy^Ii7)upr^CmB0Xx$?#ykfFnDaWe_YFq)1vsU^K~5?owGoj7#+xDY$w:Eh4BzU9-3.L9kj%1=lS(5MeP)SU]T)5HG;26f/Mp,~dPP]*Ot=Wu47rQ3R^&G/rpSJtE;1X%7F^(kP0NAjQJMSo#9yH/Ak!)H;Uy;wUt%a~6$opoQWmN,$f7lC(S1eldhD0@GIa$G?%QsV.5QI.ZgHQ:Ww]AP]0j*!4Kj/zu^uKqDOy;Mxim2#.r5Ef8^M06J]nNu(eOAR+S#qBqc(0K%~_n+l6anUNID.wJ@251qJ-RT[n6FCamf))4G0fU;37oq#f4NpxVThE3_j$?qbp2g=M=Ao?KQg#,[DeIFOn!hj[yKoa0tle3uM6f;I7,9aH]VPlja5(@TL1RzR4v$a5kvsPEN*][q/O_VgMAO#1Gyi@nQ6E@gp5Gqz6c(qxp2/-4tg2(BE*ud%;rf%6er4K:vgd4=6Zo=&Cbd8v-C.8=70PhDKi;471-r%!C6C6_eWH.?Qrq,^_L^S(J*&wYvMFYgd[k_cVPm%0Sh!q9nC/V4t!-+BY+3_lRwDJ?bqViyaMq%KC(43*~s[(:++y(Vb@bsf.tM)IHJktikg$]+:3(v@Z)0uA2Im)R=GW;nRK2!7HcbUgYbWN,U=@=m;PAWf+ix8S#Ll5[)2Eno$@i~JYy?yP2Xb[_hDEQDZ9^48PStrV_gbh5zTGV8ug9L6c#pnlMc)_Jc+~95(KG0NEXtiP^ScJ.Z(+reg&93H(Rz9Q=6-[?Bsa)4C;efINnKOuMZ&-8WageCaU-[;qQ.Q)bhm7nE%k[xfo~~wNC)-o1Q~Rib5pIf-&$&b;0%E+fIVd7vIy[(Xl);YfQ&^8HhS1pa23zB~00H400O%0FLd96U4Z[aj3XZ:+tU%,1on)-R7$uVweanXdEh!i&KqzNUb2m5CMVQ5M^Noyy6kIVONOMR*yJ%s-XOD$Zlw+Ui@I4I7NQW]oGr?5vbB9l6kK%y2+wOvTlM;TJND+B3+7OOB9KT]^fLdRY?QMG,VC%DZlu?aHIT8=AyYqLk%.^TUvv)SLQB)C2ARQIAm)gxQk9)6Lm~#j/bgYlx$Ag-2D1YCj]tO:2&y#sUEz4MdrE)_WPW!TFg9l;mr2O&+C:bHdw3#T=Dk5uXkP]1dqn*y58vmCx:GE,6WM@,bJ0In4X0fbpvt;Qzzu5?i0Y)8/#aDwY*eR+@tt%mkJXja]*.hHU7[VgOAapqM?6%]K9JzU)ICIeC&5Ge?Q,Q;pnwhfS]9!()jN@;Tck^bx0B&y:U/0[mHB.+luz@RhBJk~Ta-^BbhTgrD3Nx.Lnu@jQqu7WoIDMplh.m+%*~_?)srMa&Fx.3iqyq%P$,Act66q~J[4E=*6r&Le;pRl)N,4#5X/VfmPhNJGxhYM85dU;%=TLVJ5U.hU2J8G.]827w,0$-LjU.%f1_NMiTuFNK3X=TfxT?,bukaHwPI[/g+gvQJWKXp^9SiP0#JG!~[fFE#*s(^ljgaaE)XJrMXgT&Olo7(cxo2bVmau,:pI[xciWj1IF1,QbsI(4.Js^VIz:!I%c.Ff#2K0XOBgZkK:c4x9yH#-)D2QRKbaPsH:l0.3p6@%@!cFBHlk%jfWFm-pdXVF~b+Tb~]pW3lBX+W~fB(rTge8$kOD5ypeAkGU4Q)Z%otX?8k.I6a:!qbU4JX3d83Y$cu+X6K,[U*YP5wH.Ynh]K&Mw(0$n$_%tG1C2hSxAsV8&;Xl0-/#5^)3H3esfa:j+d]aGH)tL1^?1(]bi)Bweu]N~x*QJAlv@.7?BnYmqHqKjWxz))odlitjaU2x3K$1w:kq/!o_,wfTbUIXb_F$-EZ0#eV[)et$XWhkB2Mz1n1$qmi/EAV]+T33@bD)U#Tno16@*uUE$u=z[KjYkBDnUelfEMj0GjJs-t+awzXR8Tw)iR]N:PKo%ZviYODv%_Hx:!sz7HeZHL?Al-:yOj$B29WOwdTCEbLjv@N(tF=9~9]Zasl,&#cKLKP48[t+(xydde!fmaYk^Z@SZh24:UcER0juXnRpns3iH297_1avZo@VtLkf@@9F%P8_bMM8$C)vl7heC*L~VEyA7j15ON-z$+,#*TBNRZ^3[TUYUpv#MxaU,x,tqChdZ)utyH0gY.Uod*Obbo@&l5I7ae?N:jhAmSJQhN@AmS6~UmL?1]%4~DQL0sHqU1eO2*E@TCX;00Bi:2=[sWRN*RN6k^Q000-n5JEd(o/[b_#fclv4+qB-uQ4sgHn_*J^6B@dxCpdB002_fAZX&&5LY]&bUt^1v#/Tv/;@hvXy8lOsSWf9IY$HxAyb[Oeb!?JKO?KT$_pZ^-x]hQK,?c+-5MWs?gF#lwVulb7!#Y&nk8TWY!~b:WgoEsx$&A-Y_@=%v-/:ur;bCDgWwZO/Gp&yq^SPx.,6ha9zHM]p3:72=LnCivBWsmfo!IKe4C*AL)*0xy6fvQ065J,3Srg&95dEoY#[9q63470rwU%l.L$JJ98&KK=v.4-QwhZQG6C:uqNuOkRhbB(;Q(kmyrm~zghu3w*EX!gcul)bO8.W8RdLWA-S,jnry[CHDgXhM/UB%,aMEDd8mPh(gc)-_Z.c__UGm72edO?h/J0=m3g.PS8Ik8$cJcyINLv/o9RTtLmz*Zq$:pz#R7tyrToa_z,vGgjVL$VVYqzg-A3_R)?_0B&8x&3+UMn9+XFxyWjjg_f&Jx;lJknhRAgR~Z8.Ie;#UO*+5WK6nN2rOU@9&Drqgri$iI5,-/I@N?)g7lC:,5IU8(s3NLEYnp.d-sTfJ=fX/=1/Vw$xY2N~FNM/IE=,s$#EocuO*plhPnObA73UBzO*k;Xbo*Hq,3jq_^K!c$/yv!rA~E3%n6c:1[uG1Kt3wk$;m0+dZ%mB7g)-j%mcZ0o!~0y8r,$*bd:.90Cw1Lj:z32tcJ?O-E]*2m)gpLLw:@+A5*Fj7/29d6:9aEslR#0ch(PribBR2tE?BPLss:^G9-VI)@d7aLD)FI=_fj:_i*84kVfgV&GZ*A=zO!qoic6B*9.:Q87Q-nv!.FDg_vEpghB)lto&rT%(Lljk#EIAzVZoJXeVDjDYcqh&BKZ7l8/09]Y50QXpJ]ENII_jv^e4kG/T;VcKLJL%+Dam6njC00q[bvU)si5n2Ep02eIKKeqI/;,&kF0?*TB6b5mC[%Y0Qg%Co2h%5k%B-B,(Aw-]N1&ojX4=pXZoy_zbe~w=gT2AJ&JOB_f5t308/=p~?+_20&kw]dDKx@Jz%pwB#hz]ZtXX*q$*blLR3a^i2WdRROz!#m(/CXi_Rvwy8w3FULlmI&vGJpc%ARqu-0UQ837bbcznD,n2OGuR.X+Q(E9B/;$(jYH]p7I*8fi=9oU(?fns03yMmH+?cBMAcH!W8&GMP(854=j]pUCm?jw2XqJic3h$3&aDTw_JMeK+*I7z[pV+$H3_j-%Atcwef:-j9W[=i9tGoZE4GP6/=EOOQMTuU~uKyi5J0@CWQdO8]vF$0*lRphXflgfI~c*5FH;u!qfOR02yA.)B%KqMH895P$dXDl#48lg3.sGUUPtAR?]Lpka#HOBZ[kpT(l-o?ezg58cF5-eCieu20/u$f@O]MGJq&iUzi^C(yirU!2;ySz,:vSunJSys4f.8*$/^oc&u?z9k5V*lubt602ARs6$/uO$:5OMNwok$2rOO6iMl?%!iOM^3y1(CbH#%U[S.FpK?@:44d?yMq2aekz61zaHV!acSmyE$M!-GUmEWUQ/0idcUm0)7/Sl%lzm32lC?-B/GAK7^j~&3tlTCq#yA~tJS8=3_QDOHHgkbS8y:#S-Uy.1!JH%;e:qErimJd$FBA,o@u@Gz0-JlbCA?j*/]7CCBp):_5!?e,jF4R7d+HB^mH=hT2wGrclbr*[;!kEs2i5NIREoG#Jr-,A]3?JKqG-mZ9eDll*$JY46].a8OFp$&!T!eD*%S^aLBjT,J#zZbB%)nbj9aWCMvfs?fGP9;wxltMjx-VL&iWESMp^])%$Wk1[PRDR^SyozzBN!906lOxsa;&PQ1^m6a=Z2%*ri(=dMDHnSj(M/kAQiEhkkG~?h[Wd?-qTKEn,o,IWpfxnYOAS&jFLOK+N*a8xHPI*$-PIPhKr6!RAWt)exi4[[lyU=ZfWq&NJX3qWG#RIy~2gb.7uC6FG.LPU9u#qHsKoA^HI8*,4@/:B?KBPd_sdEoddx#t=5O/V[J]cMWYhZi.ko71Tcn@XBey%utMpjN7j4s$c[v4h8UK;)iQZg1fF5Y[_j3zu.1C1Vt^%@:7J!p4/S4e28LTD5&luMXVDECZB^sO(9a@9OEdaECmMg$Q@]zf(SJve1T.0cOS:LwTSWbSVomt0iiE*,,Ao,JDJOG11XSDDjqQiT)Y*JxgcSwDOM#/dPw%]7Rpeo=5[G9sxz5T0$oVjlu5;+n:*K?e5YvH+k&[qKW.xY1%$Xq1J!lz+*$4rJQ!,:R]L29Z!^$$kzm~1drth?8AI^;p94#gQaJYf]4h.[o.O7oq.$lNPtgWf=o=kVQh7BE_o[IGBO=isd01k1WV-fMwh0ACl22zsKk$oJu@icD^lGKg-!fCnbJnG~i+Wr&:C6FJrlrSmo8-oQpm%GC2&p*x@](whO*/_SHu?drFav2b+/4H=Iu_ZYC:9.eZ/WG@@Dt,y5kO^UK)?[;AYQF~*Vq%Mh9u_/7&yNkcIG9EGOR5M7YluZTZSo+QD+P%WX%GMWzLj($fhSIInJImpz%bTot(E8%[l#P9b.qLtav)(hfUbwjar^GFCxevHQ)/3#IV&Oc$%U8IG39U;JFJ:HAOHG~4rwG(LcE%:+#MC-a!:Z9e0D(],mG+2xx86(-=?a-W=^0!Qw~F^bmI+vPD~5AF+bfmmcnkcQcw2u)H0++-5rmWNfj?wf;?.*5^BY8ebCWZEzD!.5!OFy,hleYjI[qRv$f~h9VXGiR,V.a&uHtXGPpe6GeIkx8rUadSNp&RDshCYqslWT$69C8JE/&Tl5snCKqJs_jodtr6(gO~cswn)&4;CfQz^zdNWJg?)d:rj$EFs==!?=k4&Ye1Ok9QMjX1Q$OX3=a)TR_LDB#lLvgDD5&Hp6(L6SfSNY-?dc(_4)Y6c&LWcxXmE=&~RC+,m/rz$2$NZ*R]aquyHoQ326QOebe,):m[=W3V6#:AGIUxaX7bwVF%9Pi))oRElI&;.2_QP_fYQ;P8;(,Nmit:vsR6k=RkN%8H-Kny$#s63@a?XONwgYAglt4hX]xPcHbS7]sc88)^=C$Sr?J%-xHia!V%r0o:v@&ni4S0M;.p0L3~!H%/!PZ?M6(u~oal-aFLKF]~HHMhLr;%zo[1(*-P4@7j?zotV:,xXowfg+F(H)X$%]h6O*VJq-J]zG#rhP;/qbJI3%$(?ix05CW[Ayyvg2H?(K+BjN&S6~ARgLrNl,MyUAfH^//.Td~ROVFAEBY;!3Ll%.Tge*yxhs9u,U-qFWUM=g8%C0NdRzQbg5mmr?oM/?]&Q/;22v/^*[Kbr$gEjyF#3TVIlgVG8@~_,GM1]tziiUz5EMtE)hl;W%C5UWSGpwACZuizKqVo69f3/wql?E9H7v5j3X:&3)s91=B000u^B9.j!!av8LEhZ;&tUA#k])Tyhk_lPrXzy750mRG[dpYzBUh5+f#yz?XYiB)&msT,KF~ssWZZ^d?bX)k-ARju.$z1*)7eM3vA/Us.erq5~IugUwnj~gI#jFehQ.CRPpFl$@hKrC/Cs(HH5n@JNg~zyd1an9w!tEZi#*).k0zL*AJ5wqf.A23;[ZYz5,5EWB+qUI;8GM4tfhm9ujzo%%8,L#a6e)l[al/)tI!a%QLSVxVQG+S?k0#L.b=zAWza1X.YziQa]n2Ina;.UE+W/)1?H,B0EX#J#)8G2h4*~7J+HSwR]x@9[=~Rh3ItK.EIK+c1*9XH;XJTL&M[HGoT@M85%x?nsedWb@-5T,&8)UMpx:36y9C1-cGIXUGL7ov5knTvDw7/OY;zzUohcM?$X=9tJf:LZ#0r_qO/=1-ex8mH1ofbg5w01pzS2qMGNyvn7+kmD*HNre)i:tIt:ll^D2X(U:5Nrq!$0b&6*bp8rGdM-dGI4G9V(o=~?uLN~%rqQ6DlovhL11&mr@9c&#6iy_/sIA05U=ZB;s:AH+JKNNLe6Ic7$1_XdIXRD3ji,ux6?+E@#6g0EV5F#k/]rcC3x:/umZ*s2VWpyYiBf6!l3ir]!l;eQvWz006h(-Z5?8mpp,D=YxI2+iUqHXL,&cg7Lp)bj_Qdmh@/WOJl,Xv@L%!.i+(g8)L4!pA&H(ma;l[L0oe1~fqxaI+du(z0@=Jc*zVSWZdTGIX%gd4YCD]_-5L8+.qG8-2A:eL.YXwf5t0WF2eifj0@E-O.I,Z$XLDIUYNMEpmXdqOa)1P5CQltBvFRUWio-qoQt.S&0HzU002IV1!YF]&0Utmk3)(7xvI0JEETE8LJ0LIv01L@+o(ARPr[qwx0y6TYfWC/9n_7l?fsH;)=OoTV((Y:~YbWsZ[01qXH1]//@mI?c-RZgGlH,5]1:;D@st%HXlZo#k1=THltN--&2oqufDf~b$,yCW13+.?*YWgco4LNR%H0:JTS^!h6JE*ql8*56m3e4zN(Hv_v96_#2@N:*:/rA!NEd*5I62V_]pbb1clr^7,UWLWdxIr8%wn1tc5C*3TO:+hk4xm8kZW*]BqYkz~iHk=A*]0M#jC7ofu%Us:IP9(lDp;+QpraZBK8tY;$XPKhHHWGzQFK%_p#-hSI:?Gc2EyL8#-%5hPM1*vFj:ODiPW+LOl^^VA!hOj0VqD9tjy$2N.bD5g/8o!$uUJxv@z3BE_.~7.W2!71[oW.0xm8fw(PC2Hz!#&h%D25[5IT=g6!.O2)Kh5V//B!CQ8D./_cb$wahzcUutqiohS$8z:k54fyzFDr4:=qc[zoVgvGQTHr,RJf6a-wP:J&IM#IF#)lzLIdQRK;Oq2lKkq-.JaE:gO*-!_wP?EuFV)Ag.V5~PI9b*j*c&,dQr5C=d.Yjf.s*FTn9l&vjFa;1Q*%jJ_;(EvTJa-IYm,tw+4,^DT2;T=qK+(ZCRE2&~M]2Ww^MN+8?9w?yS/g9gck~hBoP=Ivbl5.?]$pTjgfLMAm9k71.U,@xhBB[qDB_VMi,wV.nh%&dGS;4sI5nicSN2(^U^gJw&IweIJ_pDMy6!2uQo:xRe46dzA@W])J8u7#YFb8ila#~Shw;%Ir):Hj/Cq_%z0;eU=rw]_w2$4grwI@),yY_%pSv6AIU@H)[qJnwE+v[#HaP*tvN74+h=Q~a007_nG=%&415tF/:QhDYlfqu%HAe/tm1@Ra7$uXFr!Ki3hqQL!QexP@)iju39@q4c^Nox/AXqUWDJYOwi:j%X[uT[)a3FKt3d@1_fA:N;@=I3cfUKi,luSygGmQ(nVHys;bB2r&OO[47yCVH_!;:x(-7f#v3To*k-^:6rU=WgxvfLpZ0wtTVW7$VLq8_X.%=nFipw)nqohZa/h%GeBrr+D1hL&%_/@mYy7/X]9Bx.BU$ENYBL-v;6lnadH(Z#X.=K8l+vd=xG2*@vNb21N-UYm?OLYv9/6=:+sAN(f14~[y83YbSGjSuaBK?:6yrRc!Q;xV&#0f4*hfA3&:SS5[?EZ/C9s$IX4At(FZ[S2i*3CeYE-_hFRU/ps(NalFsVGt?jl#lr:0F481@z4IAT7#jqyiiL1.@$z8L4spHj)c%/B-;.N1ky1ZD(ka@S9+7dTpfw-n;X!2s$:wA&yv9Rbuz@2Ma#u?Iq)+zfT0l!C.0H*0nYqGk~7g.AHHa)g;ai#O[d=_YYL*[(k_Y_[QJ$[3Xw.01ev(,:b.UC0ciVw2G+grZ9LLx^B,N&Kqip;VSfuU(vkE@L?X/lfKNn1daUjykdu8qQ,oJ#z@PX:5XF:-q?B)qGuYpVG1S_Y(m7PMv$snQzNNn~^KH9]1dv4[UsqVT+GGNk5H^cttcM928V?RW[WZR[W(nOkIA/toH#Zep5%Er!3pu,(Y;U?]orl#8cu3lx&,tY7jsb]33ns4$K%)Td%hezf6DE3xrqn8!AGTP[)t]/u68CNoiG=$=iB6y~O4+C*i[Y*0qXOLRS#(Xc)KZBJSb[(-?[+ZhFGd+n/K7YS)UN?h0!SwjqDiR2WWC6esSCkZOo&[W8TQV5G2hy=le94Eqlsbp@jmkYfk[OGTneE_qaPm&UPI@U$B^RwD45BIdcmYGW[fi+A&f-O.N_ya4Q#swHx[lq?hL9up7NmAOg/pQ1RsT%62SeP^34SMl1wscJUk/5$UnDnzH,NV2J7GLdP~a0dqzFzX,Mz@Mo_pvgy&c[8emtZv0_0KCQzQbqs;jgeSG0xPZr@iMeL=Tr7vAs.kr7=EYXdh1i#Kl]p#44JJj=a[i4AwP3nU3ZB88%%hhCJpi?^)/hf~FKN49_;OCg$Awb^419Qi/280jG3b^$IU4S~/.RA!f]bT]:Txg#-SO5S8r,2NT11;H-nT+6[D@zI#]-GqgAW*7lKmY&$pY~!Tc5Hz,[^[Cb5mQ/Ws*3$!cxD@rH(h-dESJg*s@o$cQApVX+WaPMrETb@]UJ?eLi#;B/z-e+1&dFWp$ympYOZgVKNfX!Q1vs94ARyV*?13U@O9L/k/~##Mx+6elsOWqO-iD6q4=i2e?uRZ/B.xUrK__?w@Kb/07KqoP;dlHS)s=pXI%FmjN[VpM!HSydpsX++=RvIw)6a#;/sIJS0ZG#21?v5cR5-y1UIZqje@nKi5A?Su-qWa9Xl8a@[1l~au,AM$$$hF/F4^tu+dyAs.+p@S&0TUh2d3Qg=QRGQ0@Kk2b]6O2a9~&1p05uh44=Wiz:X!W/;(9Wu~%^)GIE0Yc~4:DL@aHyCx_~g~DYF)(!(F,bOp;J]f1#DJ*1+)WWf3%@1ve:*f!@a=**^IqcpIu4QIqD5T~H6BP%-9?C:7834w0GDmSnHPyBQrK9R.uPAf8x&Z:k00k:hThzv&5gZ:yb7Tx4X6Q9i0U8GWBTEpCRRa?mYE+7=4OqDsR%_]1N(zyQgjrI$p1,0@q+OD.SwMY_LV/-RRC9f5*ngV~3Rkm#b(B9RK(d*f8*9vTDWan?fi0HG,f,#KVqujJi[.n3iTbn#!yn8#0]]Zr4jEWIcOf2OF5iQj3dfAa@NOfDGnbqZf@8^G=xIT6ag#xl,7[or![@Xp&~dN/mTQD[GVqX;P01_19Be(olS=XFql0$mvaGi3B14UZD=bv*hkdqx#/tn/cnBN-dx,PZpfGWU;6:S3K%(^3!SarpZ-XP0d6/P8J&9jsV_Updp=R6PC-(OaL(uAA,vZ2]5VMKJFDPN4f^%W-Lcj]10b^L4,tONl3Luv4n~nwI;S~5DU;:1o1jmzXy:$f=baAdp@diGv00$cRy=Y^yGl8*LD1aU,C9X@j9Bf6)dl,V!al~G3?GVIk^1n5&KplbNRBGQ?r;dbU0KODLR,6=RzR),9Iz]M/#S?!t!EFEwcK@&^VmH.:BL$qqtr&xwdP,Y3;rSInjA8(c*h[lQafqVYsfay0FaaFMY3Q9wRjj6r;X_d_BS0!d1Yr~a09;X/PYa%4jl@M?#h;+?vVljWgAeZJgOmfXA*+s]j+#mDP4(db05AFrlnSxZURh~B3)v@Dke3Gl00qSNl2ni41F!&&950iFh(6&#Qvz%v]vb@/2(*wF27CY[yAZVj!U8x?h87Sk5CzI8)Hoo%j$_/l]B0NjExs9Z01Lt;!h/~w0XAeNqY$L^bdR759m^!Ih?LVz:0oC:!%#x-QF=VM]_M26;E:Wwba#~qQB7tH47*8eDv3Gb$034_3QX$mNS&JeAqL6,.AV/D4=[J!j&g^vKm~e2d[%$$-Q.,uH0*Q2pacP~HeL!$FkS4DjB~&c94H1tz*@_[81S5/t?yKyl92F~qyPXif.S=.ba:?tbqEh?5)z)$r2s%i]3pQEJv6]e8]eFVgF[RJE?iH[9Z+cxGjr*5aA/sYn.vb8kuZ4=t^Nxvc$Z.IIk9~0dFYyIa7Gv;lNp34Y^My*v-Y3T=gD#%NhcR&E=/V(Xb37N[K9.y8M8b587EPqbd@1rs5y,ByauaaYMHE[I_3)TX4pFH?dq5Y6&#l]HqDd2RjF/]qEKd=N(GrW05si?#0XdblPJL/28![Uin*o9E8JEd8Rl][feRAIDsG6?0MrWez$/O!:vu;_^Ieu_CJ,!t*uN#PiOg&3&K7#Fzs[dzB,g7,1jmLXT0Mn3j~!B#h8Wqgi~9N8ws0.3=%@^G?Jy&bHBlZv0Rw,o]JTE86IvTyi+SGHj7@:^6ZwLg;y[Y[prga0m7u:zet*sb(V4SjUl_1dE_yZ#qKBWY-YEY4M~Q;lHQO~n+c,ht7*mQeOlX[Z6lgQtaYkt~Erp1Tj:td:1SbIyq-:SJv_&n~S#pJn@2:lr*LwKQvGb_b)-~sX1VTTWQhzz/*o(![!AzXIRX2c.6xd9/YxD02)Pg09)d/_/rie&^*pU9d5l2m^[a2vb@stmKI7L-Yp;=tL#gpd,DE%[x,G~7qx@!OW8b#2i+Mx977yr?hjvqvGQlabTEI[CI(!P#$(MDt:tQTmzRleS8T[d),i5:_7=r8VoTX0EhO-wX63v?=uaZ,XQrKy[*db*Y9%8frQvPvtF7Sba&artRH-CRj+$([uhlWfd33I-j04V2u5)LP+]F$4Q/6)]&SQyX;Sp1^gFeoY@oo]])ShDa5hfVYrP!QnYLs;/p2Z-cbMpnflDh,NW;86]gQNCmp06S0*:elB*avgrFgM.n0^@p**]Tgb43VsU_KlM$P/?7JJMRImp&6Bwg1!vP*@6k0e4w4Pa2U:CRu.31B]%nDp0bXtY;Ke)+&Jc2sq]2wd&2F37aol+P$=vY5_Cc7?L=IuhsRzU&&$CqMdTX3_Ic?h^qp@/gwV&:FP&O,IBrI0NBf8qb!A,?U/,tDa;UWqy4L2i?^.q[)!3iO2:aI%Ylu3w[73W$~6A+P[d@~bGceW~!odapSd2kW-Qz~MyJ3jhEB2tYCN?Wtw*ldySfz?Y0txnEqeFZAcYHi5n*00+hH5+W9[nU-Czc9Ct#4A#HT%EMQ9=aM[c6k,pR%UP[)%v-nva*,.lhSl+q-~x4QufraK5n;5_DcLl.Tf3!(&D,s[l:X;7$B7:03P8(U0Wc1*9koMKoJ(I]7tc[&nb[CAnjl)d%:bS&AsTTX9TK@iJ0_el[C[uc?i5f=$N/Q8Y7,b($~L^;EFKOsT@2#=0zH6#sKV&&XNQnC.5mR9WXmZXiK%_yv5zdpQ%+fRQ&O3kbU+bMCock=]PHF_25K/pHw7?X88rc-DL=zl^2Tl6GxJ=^m)ni&XHfY-Jnoc#4bE_1@YwGDBfzvCPUttOFz#f_$?YvL,r*C*l$BA7leBwTI9DxJFs/@GxoMw.F;KoefJ-dHH%++;k9mEMl2NOZ$@Ed&#p^k~1Rya1snYpifXD^Xu5n,x2E*I6Sr]x3BqXkxV4$/UMF6l!;Kib@KwY0P?uoXg$6$Pb9wEaP0Spb2YqeF8J-RzGEC56sWCRFoUDXQLvAWUh-ZYGlYs[O5zy-JF&uYnn[R9^4!i).(tRP1kbMVx)0&pKz$RC[D#_QqS$k&5^w1p;McR@iiYB/I3MLFG79X~au9fn=-I78Y1v-b2s)=)+@L@uf_&-cCHxgex!K$V~Xs3CYoi[BH=oTA#a$TH,%A*_);3x_NmmpgmfX~Y6I:~hf,8ID&[Wa5qr02iIjfC4cJ2:wbjNq~.SHc$x37tJYwgtsFAFaV9U)q$ywfldG]$ZCg3sureu(QQxiT06:)kwF9M7_U2Oh.k9G0t^%3Hi+zYanSB=p.W@oicMG5QYgdmgnJklBCQg%It^;y7l9MOx,X$3YQCnV8cn$J!HE?/#u%1B1qLW],!gLepo3)q)phIe0j/9&qw$4-95YLZFffpSL.grRVPOW7!tyBWT0j:Jb#G[;iJu~KjuTUTZ6/nTl+Vhr5p(D-qmb2*$u&&PIMBCSOn?pWY-=9[CQuIwgTe&~1nN:I=E^IjQ$SCe6#=&y(YeCTbsp[Hr4#CpB?(PDkc:g.s6.rlK^)dhS(Po~v3pbL0EL4vJzFKT8zMO!k#PV~SePO4;=YCsF@!~=7r:-D%nO5j]0+qV3Wh[(s!M-VmpT/iVWjFggBBjD,7$W;Ksht+Y,Bv;#rmS(kZyM7X&4xM5D=?FX6DPJ*Uv_[S)O2ACMpD/7HqH]1E)[Z.ToIGqK:PMaR:-21tS=B$5:9]PhI2]9v75:M%QHlSsB&r?y^!L?W4/W2@AB~E]BC4*U2,k40zUTw^84Obp/%ksL4V!rdD@Ii.?9OQ8XI~T^@#M295_T*XC)8jPsn3^BqF@G,Mio-]s~;7@Ycl.!n&e$,zbh;O;trLqj;F9z7;8?[h#+:_A;z4j4c9D_EK]a(PS,ec.z~kil~fIDX?=0.zmMeRPDQ4%dcWF1R;~O~U,)lg_(co$IX:b%)=H*nB%R&wEp@lNcQDh-aY@Bz8+MBzTSH#pQ$F&w4Vg;m594y@LE1C4Tbfn9?~ZamisuY#((&64;T+M3eHRfuxAqN)s3N000b)EPcTSMnP@MlzB8CNtU$^lPh+myzYdG7]M&L9jmXPO0&q$3RY]Eon4.6]l;^U5C8l7fMVf?AlmZJpyF==/=0!v8T,;#ktG5Wh^9t+4R%t]osVI9g5FKa?$awa-5T)Qp%+VoO&R.-k@LQo;gvB#V:E$n1-PnY)W6:PAoD-jzHcca9kCp[L9C@?lNoXr9KiVKW4mB]O%@9:mPwrnR]a[-,Em;;3bRn?^0yxzz+;sb9.XErnPL4G53xHu7#sFTzFaIeUMWwaH+*enm[21_W&YTFLD.@#@jzSTurX$)M$!AvV~k=*K:j*0^NQJ,[Y7y&6Wc=zi!W_aF!.Y9WsI+=Z7Au8NStl&=8v,42%!/GFIsbR84x2.sZ78_?Cx/h=ySFZ4?xMdMbT]VnSVvg00kcg!GI]h(kgK?ZE3d%(!&.tilw1c-lm73,xee;0&gbPPs&,OPGJXJ+U1DbY$J=)sphFj,Hc~Ub4=Ub((voM[ano^O2=t;w)GT.Td+r%kOh$3tsCd%qFBhwPSaeAMj~?,kCeLfC*-dbJjo0VeXBoVm]9b_fr]1[SbC=*wTuG0B=1@CRCwUuhyVYjh(aMWGOLnVvOdLgH17EX&h%PXloZ,9cbJIN=MPgxxhB@MrD.eAuJ^.!YtGz.D:wNn=LPNHo:[h4m%;P:nb4k@DG&etkzho!N.fllNFAlgswqG&pB,q&)32-Ca&^vsfEM3nqD^@dDRT/.9fp+dDrW7xPp#THwC]3R7=B2[jSgjVoB@jO]b.7xa^Jy6B*7BOS$(_muacw,pW(R]8LTTK*7~q/cO]9l6G;O~TH/Aq5H6a0wC5bu47N(7Q8-vJxxF&aLHH,ju1-A~wg-)sF~e(#o5im@B3U;+jM(*H6h7Qh?iS.,N+_.DHIK#TwRZHE*t!8)OP%43k_JwfbQ*2Pw!ZwC+ZrV+TQgj)Pr2PI]iHOLSGX3x@Iu?O#YVqkc;bXj4p@wUP(j;X?nAk]Yxj&SU8Yr37LJ]cu%~*OV6#,tz,Tz]7Ht9Q7g0&_Y5dC2NN3ql?K~HxRxNshj~PJ$B?0S(/ZbC;P#xij^MBp%*;SYu$+#K+?yPHPp]S/7Ww20C?MfgJ9!a)-*=!suod!kG$l6v[-qtDE1bu(cdLeiFCU1D5=BPRoQ?,uAW#s7]klU(o2@g8,q0FZ]G=EhO1@8U$8S~3~/o^@PB-f5haL=wtS@gdjSy*j2C!_&vQo#d)V5kG4u4:J.zyKgPtsr2M((Ou[@B7J#y;~*,/-PpC0]^7d2W$WU-CG2g3dfmPZx*K+*ZOIyZc(*jwud[:51V+j00GwpCIdzQv,+D0L+B]f!$~6Z0Eiy)D=Z1#:J;;hIcuXLeD[N!TN$pVhKACPBULiP;w]Vt#4E2a&?(Rn$Cen9b@mI80/Uzss$_UHH5RgzWu.)iv$49PwY7HR9Y5xUy9ry/,(#8rGv.5vx0y*&GnBC/xmp(_WDT_.j.cudiYop@]lPc4y_Mi.tN-K3WCN2#XT%(BD)vVXaNcR6Tpe^ch.IC+]P,?MJJ&5Z+5j8d3.*68ktMD;-]UhIG1Q=6:C^Z][bm32tuggnWk/rOGly%2G4e09I:00Z[SATnSb#ieH5_;4vo@kD,Cw%s2AJ&3.w)ch*jUSGWDDFasWj)2)7TZb$pn]DY:?#FDLc~IjR4n$&v#sR92Almlwn]R[,/aPw^vE8Kmo#A6~4,K;h,(!dM4[YWf&VKSCD7)LtdBFzlOQ!=%E)zXz8Qj8#oGvbxsLPTJuqLI0VT=uqg=U%5ib,w-i(9S6J3.ryw0xRid7:RO1d.X_*c7+/,RIcVsdHV3u(SNQ%ml)zvybn!5LNhMjX!+vD-oFk=S@sxD_we/v19Z,;d)ddiLKQr(0Hg0=rlqAr74n(MuvL35n#,;SQNW6jnS0x8szH$R(^OoGjTER8UdD@SL5Y~7q8gpy.yd$^JEcv[lfD!v_(,eeOTLd_h~!p4$J$Gqg,Mh2q1Nw2%LQmT$JEZ67j3/2:IAul2pG2v3XJaCYW-+7F+N^O(0MUFiqmXS9f7KS^L3(2h_W+W]Dr960j=d4U3IHiCBkv?Y_OaL8;A2_fb1Zb27$Wa:rQYDNj9snb%Oarki:cKY~-dY)m0?,8dt1]f_MA[sB07oUJ@Y+gJS,@5wJ+z4-^NMz*2^fN-Pxyd;jt~OOd1n~@fDL2//muss=d1[57~]kOnvem0]G.RKg]5:;n#yM$7:d6-!S~[.jD^CCLM(s6h:[S,i0mIoNSuN6w2Vt1hyYNf)D:9t?4dk*[a_RSkECyqkorYvlaHiLM#%a?L]yKYq(ngazEqDAJT![tNWdbb(5V+iq*xUqP*jS,c#T8xkwQWWD6SutnSMJdEhCbVEn;C*jz!_D=S^Wqb6HIzQJI=(X_,K6NB~AjC2%uG0op~SLI4HAQ9uE5CNKbw9w0%4zyk1.K9L-*!^4+acmR$PmeM8Q4!]DJmh(pd*3vHK(jWp30PJ4_7n_g@iXI*SNS876?obH5A4rWs(e#L[9@2[gEhC(%=&Fyu9DoOOQc#$~l$6?GQ2+]L44;v-$w&cz/mr1.-an#0lz0_A((Y;1=*BAHxn,oD5SYLKKmi%0=Bl[J9Am?06Zk%nk.$a^dDyoe-D./C0+]V)03*$yBftePbUu,0y;m(;NW:rj1F)MP0F0!702gH,QBpOC%0SVEfq(.F2.5~x0F2?*gAU%]qB1yjSO7bGM.k*Q1Z=,mSVQ]&5MshDpaIzB7yvs?5CX$*!Unj,fyMv_Y:qG_4a@s[+(@ppHez61ql^4AV%cB(PSum#I/T~#p/+bt(L%T^0CMdmi?jD;q~V~Xf[KLtKzHhlC@%D,LPSD%22(hhXtKdU02qvpx2-G(nFlbr^GXgnqS63:n]Y-:s3qKhJ?X=Fz8cbcq7FUJFL^8QM*1M-gAj^dRr+y]r.7W9G-!]S(k6nhWA1s?X^o[P*kplIfB.(tvLHb+Zv+fLp#^;c4z2dVune*x(ij$S=3kheG83elXb=Psdkog_V[?Eb2ojJ5z0/^f$#bWt4PZbh;-IO*iUD2nXpoSLxL@+FgabUbk=pAngw2r.$P]1$sE)?BWS4PyMrj^#5+@cUR$t!wP_K&Gk?c)L%6RA%dQ_gn?VQ2X;m&wbN&uuKxMYFnuGfbpoEjh#S@eRzBo@yXUy%~J0k*zl3BYfNAn[G9]M;?Vz*cQMAWYJY1IRw)v88K54gFyK3S[@Bysm)y5^Uvci)~;7]Y)w7vnQ5lgyDksrHCN*j:u9CHmNBToNd_JuLR*&z^&1$g$!3#sx$!C[)Z*-4Y=DWt/I?E$]u:/A;n4nf2l&7FmPW2KzX!0x8zJJ]]2XiGuObwvVA58$9tkPE+-SOTw0PI2mbQ^ZU(ekPuvJzb^^%.xW3bkYUcJ_pI?L;ocbOuRZS6smP[=V6gTi?MFuSxpg_6S^8AMq6bY0cLnxRhgUE[lwTGcF:Z_jLewOd7q%0-7D$*E0zyM0qVBPE@aXc^7x]2r+wv+A&ej6uE#+VTcmZ8o+4&*Ux5g%vPAL;TjH1gVQ/]~jx9E*,ii~XD9-ae!e2%sc@Ua&JP7AnUBWG#RIRuRR;wnDS!isTxJkC+OV)5DBP^IhFLoD4]Rx:N0.ZwjDvIpf~gH2YvAZMdp7l7lz3o$ub^(yvl9k?F/h1,sT/W?&H=]vB18z2o*cda5)%90&w*=uN)&*CL_UWswlEji^$#mS7H99stZHKrEbm[*&m3R5,PE!V6(]9;h~CQZV#R^G1/:$3y=Nr._+KNx4-A@&v8LmSdXrH.OaL??:DKP)Jv^9BZ#zi7f&k,8Y84UmOfRTf?df;vxE,Q+l7lbK5t_Pc-vb!?FbCyw:[V;]a3?/iepV,@^p//5W!bVxu5j[$!^e5f6s0vFuIk-P7d@mS/n7Y/~PL[-7J]zTuuyd59d@k/cGK]Xh$ax$%%#LL:v:w$REd#h^[89SGX%/9Y+C9_=fyC-(v&Ci@t-EEMS0PM:ygeKy@yn5/p12F!Lf,u39:(3P4gbZDe5tuDyZ0;AM&#[oAo=h+K6iB?yGOxbZ1mv-t0iI2XwNN9iO1Xi92#pLi#g%scKOGRi^q)t$1m,ATJ6S1j&hRJUr4zZ.)iV,d^-N=MULC$]PqEVf?aa]w$ascd_0X*mZ+U7_fhiOzg[q2/Izaw8ys9QktAPTrlrkti/=*b,rSnanYRj-HWoy~Y=:@rt$233;bt0Z0kZ#zz(Jk^O/XuXgC,m9DDrLu6swt2R_?]z6g9KvvYTOnbBJnuem]5:k[pi5[_Fj8cg:s;_*vyxGszP_lp@5IlHeM@duWlm.-QeKm/NV=*)/gkv2cImT2cs^j(w#FNvLG[99Lm9ik$8=jwhnW3x6,1$BNan#6VLRttOnF4hNI#CiXqrRCi1VlQULhJmm=L-VZ$jj*-c30x[a:jnfjEXbjtEq4%a3+DEP~k6.cV-~I4u*e-DURfXN[QQryNaMd_KtMdRAlJfeGFu%L%3B?f@Fl0oE]7H*U:h6o:!*Z;dxq1Q#W[x/GAy:YorN3.6?blf#=XE[W&8VG#n)1Te*x2$)0Y76tCIgba*EzWAI9$s0cILXYFf3mP(Y@2qD@YP]2H(?(glNB_r:iBWz#&?jxzn:g3%KVP4m::&CK@(r=+Jl/x7ts8Ay/7W0(EPTH1cf=VJ:.Hjs(W8m0-1fd$u9Ql/AtJfbz$xbj:kBB;BL@aH[Dzc@uX^I1,%oKgcP;w?xlowG*6,OTA7YS]5(_-cBns_h!H_Jp5rmvh0PAvm.*Q9,lb]7s9cv[PSQ(~kg9fup4]NHYy7AzjpWx8tFu/Q^yU=lwrsi4Wu@&nsgC)1p60$0FoJHkJ&~BK##v@RQuf1(VRk1PR:z&-Pc(80iTz.4kgU3yFa@~kHChKlRERI,Av13g@dZZ&aF%u31.]a~uSzK[noy5YwF1ShQMIknO-40kzvAo9Gi)m5I:jm)D/7~5u6_n;=(vbCD9z)(iU5CsLIg2D+D87[5P8VXg$.h*FPa).gy:ej86Rd3n4r,P9Av&+*/hK?9sNERQwoWt72TrWriV#0xs*K%R)I9Ig(&OKK0m_@j677f?W@Es/CrPyD#Jar&xns^46GhnEo/Ihj0TF&5p:A+3ICo^.NSfsmTb%AhFuuf;mXorJ2o:pjnfTb#$/Ks:=SSKDqYe7J8#.sjSA/lp3.+R(2P*TV4l34:7Yl0bywPSYc)XM!v*vs+?:Z,kD+OM7fktCiVgu]qZsyZ!!3-8&//c.Hniqzxf/L&k9ApA*QE%]MWg2m.6b:ED+ElafNI*P,d/0kqpa2C&R_O$7F0RB&%*E^;frg(]o9Na4ZKC1RfB-_FC=]e#77m6QxPW#Ca9FiN4Soj:1@8uuBj5l4J&CP;9vwHv,2Z$[fg58&VUE/8%rn^wF%z42kB[+)wamAt)#^TtC@LQ+j7,!mEi(sYpxWeqgKCo;wdfEp]@yhHOBtp~d0ZUMGFd[,v6qTIw;Hs?3fPtecFEc8ED,r)OdpQNyUbv7*@AI9t-/z:UyAKgF%hX(e$OeeFv6Ma$$dWOff-JFr2n~:=O+;e6$wa@0004jkTD5ZpxihwyLU8YRk)Ji&j03Q[/6F].U?w_iqw4!ufbY?5U&lv04JFPYLFo-Stwqd1ya:R4;M[AM1IqhPY(V]a35?F+#W7!21!vj)y^fn+oOMWKgQmG@;:wNU?_Q$lSp,dq?!Wu*2I#h8ceFwLVVpUI@h?.NLp$=21~Ysb/+s2-[S$AFkvtY06jv)Hua0WzZywUZH*E=T.UCsEjcx%91/;WANGjM+#^l/UpG_NG%$@sZ8iuqA.$J=B_.7FJxEgM1t68l,QaCtF=dtv8h7IrQBh~R)6v@gyT#BuoJqK?[-Se9[s;!T-edk;GUAu@Zta:;)3AZME*.Czn^8(Uk)A@Z978LhaD$TZcO2l~ffc!+6JApOWsOy[N.TC)l0@G$-F=ja-9WA&UPG?ljqx?~FB#_z:2Oj9MF5]Ed1g(kVWj&xh^I%~vZxLLdH2M[$0*gu-vry:n9iz]M[8.Px42Ji,RrBo*oKsz#S;FZXE1N4-znPCr8vj)8uX)0A-9LO]2:8q/xJ(fh+=pG=,o_hc%BT9rvP;oN*J7wj2oX#y3C_hahaz-l$9eKbJeU@:A^E=4*zL3QqZq;Gw$N~+3=trtzkP(L_Cq&F3Pp.g94i-7X;l*97fKSPz(mNg2o!)!Naf+C~M6-!N5Wb9IPbQ-IKdiX2$5@!;?aXLdER$OA6PLGvS.X3jiG#MoX)?vaLUZFdA+aUs.:Wh~CeC0TVbfEH!Yjt(BaXs^vaQCJO@,75%4G*IuR1jBDO.+/I?6ej:!sBTRZBsR+]?X^!1hpc57uR$riCGFH=8F97^eVkncoy!/BH0PG~/mK8QI=E[MQ4j:4?z?HL~mv64vC9PXXv-ZS-78r)WbPX65fD:au*mw2z?z8r$..[a:l6S(i?%yO76y$Pc-~!Rlu+(kf]g02g5uMFsR8[zSUJv,lGw_4?0ohMYi5V#1M16#ffCBJ_u*x7W1:e8_t?g7B:duXVN*fMrn#n~R8l@0P3Sp6H8Q;oCpaR$jgM;]6aeVxs;rSBie.9;-pBsnmcECG68[XyV%Kb2_qZa0gZnwgV!97MWz3l;(S^#*!P4-zc2b~/]LhNlv[ecCt7;EZYAYAw-uww-/!?C#*2sTg-V/v+Y4g]*eu;%b/W1(+&BdG[ifdBw,rG5nHKo6L@l%z-nmGatw$o8vnsE~w3nz,LJd1-X[Mg0BL.n(%+a7hle3b,3xSqUakR3i3^dga*5NnkuA5(@o8&J+XxcM;*.i75X=35cKI?DztyNEwPJ0OFr=B-evw,2Hq;gN2;#+k6^(!KCJ/VR0aKe_EuC:tGsVmMnnF-.02RVtJ&o#ekIMuZ_2zPp3$]T^%7KvGYN,J]p[LK.Q9FT?VQ;t4!W18ITl.(#cpinsCtq@c?N,Wk6Usxv$JLASNSbhe2!:V@HbJX*sq(W0se+KVVRSlHx[R[;0/zL)m~F8yA.vj#Y#QJzp4AP$JnaA#H6tGN?p?+Tl$qY;#[4RYG)Nd#&t?2S.@RqemOhK9f?NOawl:3t6D/ag7F!p:u4?SrJw88h[(#d#I4/4+o*a8.0$@h6LsP5y42Dz73D?BnMY+wGgQ-Tu3a+GHZ#ex;N/$4~,~yGI52^%n:j~bJH8,gfFKp#A5.PB[.1Ykc&0,nA0znf+KShHy#/^-=BfYoABX~@GHYQk$;q&kJ+y+1s[X^-/l&9kX+H9+liGT6Fi6mBvsW/f(Y?/$pJa7KTyGevigS=wR029gYbXW^4kGE1cGm3jD[RJr4ILNFuGyU1@.VELtMFn?yRL4EQqkB8UV.@!(XrF%_j5NCmzV7WkoPR]?;f(!HEz55A9HbpO$7%cBg$SM,#h)NH-U_pR1J^;J#oVQWL0SvvBgM!xU,C4u6e4F+:XpMs*x~q1L*^o[Wdm)2fIERYKp]L:=)[mQE#It+;y]@.-O?!.E_K0O*dW0NGPv]ppRtcrs6S8pF,78Mg?g19)lzMt8PCxvE1y[+y[NH/h8=Y/$si0WvE4@^(4%u@/c7Tszl_gU4Y=m]L@~4MQY/#LC~%4=%X4i)aePIByzqn=WF;p^T7?q4wLX2.(R)5^%(xz2,F+OSr9tHZG[2GbX5oF7d52$,0*&Wc-sflW-)hr*2S/fY+4H2S&]MadsC[z=A0ftAR:b1%fi#q/+B=.vSZRa*E68c5y&Zcmq~Eh/@e%JF?iIjuB9Xn[m+i*t&9/,d(wASPo$pklUdUL-qN4?[:PWt#y~KQ?6e@JrM+m$,N#0kh(//)TA_a!$l+#(OS,T++Y=)qkEQM??zJ?dz6pb]&9==CV9:=#%.@Y=k*KKX-GcgIwLm+6aW5Xh~E~_G4AKM0C/0w0Xng^o9r^tshix~@_NK(y8%=hyXILumOjMyv63x_fv98?.h.!Aw~b_~Q.iXvn~an&eoZZ*(+fW&b#=63el5%@q7k_G&=Pk*&=C%&S6)_jKaC[rTE[N1tb8i+ozM(aM=ye%nQzUsNG=PU?c&GoxBvf(V=4v74;fIgU~d(t0+RWZa+iyiC;lI7.DE10MyG_K8zA[-f5;8lv&xq%,-[791j31nJq-tL(7)_gP*&ohR@q7NH!:jkL6sPhwpZE,VgEscur[P%=DM+Am&XIrAG5LxbAHgAR8zIH7s!O.!-+eKL7RjP0WyzAR$].al@mV$6P$9O=nd/=tA*6-wWAY:fJ/wwuG$b$7r5Nq+x5svr!]8GYhRYdz26JW&8Bzw]b+/hUe)9(1)6RzT5g0k!Iv5]g1?(65HHwcQ~0.r8$sVFODB,pgm+OE!~F)oeBHDo,R_WgVWmq9rjKbggVDoAW^62sMKJ5F!v_O;!68MhAA;,%lG&m7*_-vAg5X8MDaY1KGSU??GD;P9EYT$lI9)h_DdSje1883F#S/EYK_A;S@-~w?O[-PS.*5-S$~$j?5Ln,;uhRQvDO:l%2~wT7ZpeahbVE;0r^nIx,eJFrkPv/q9(XmXoki6bFkpa,,m.kqLPl.k=F&CoJOyRz1URn1D0xRD/yuZS00M8UMoBCHRPA-?i@e(pFIcQAYSzK0-.;:O001u#G/z4*ZTGNbnxMWoJpmf_=D0]6NM%%JKqPH5QA,+S0)e^Ufe;kP5,X;p4]xsQ#tgCE5&cEqxs)/aF%@D;hb@H/-Zbh9PUr0zGp/+.78HGZY!fW#hB:b@lGT+@wlKCl001R61tdzqHCkWrOz#zdDgeUfXc^+kH~$S,SNj5owpe9:Rncf[u30If-)nVHNCZ^Zi$LzP*wm3%8(mNf&(P42B9GxtAA[M20+H^mLKB0mu*QN94zMaXAh79CTAzKRwZosvJp[XJ!tBbDY5eqpDZT:^=1Daq.JdtS[:5r@-v?H3aq?2GUG*wUR[8e_CA1I,L&j8wC$R.,p9fF;G=@2@Yq+t#bIIUOACf(9mV2*+D6o?93$@&vv*B)t?kI8Kk8i?(Roq86VIfLw.Wzs/&RZw/4-zu@nK]4#FCAEKWrm*aU;K8[1x!W&p&,vVL:@&@b5C::c%jYCzBMzWDD-Ui8F)bTvt_ZN8*~[?X.8@4KXuBeb2RA]u-(Sz-iFx4Xm8iHGV0^$J[rmNz9cCbv9D,TUK.;dICul[.U9MQc*jD$fC1:;XgGK~R%Inh9B]X?nZFp9$l:HiYBO(Ez&L,ia2Nr=o~wzZa,d+vCV#Tej6jm_C:TH^bfR1kgI,#=P=@w)Pq%-otOv]xLqdQH0@I+?u-[)j0vQS&#~0?Z0HVWh:5vpC3Z8bq;~6L0zCgl&Sik$kHkX+CQ7#DzuPt4:$E4T6(G-b9-olz~=HoH#7vsV2kZFA%vKa&L5a]A6I2nC]ZI+Ov3r?p5&Ie8,kMfc1UeXj%Yq+*TC,1GGi$DVM3*@7]Pb3zAtpEte5s%OHA+1IL):15.!vbV=TU?IT62bl$%Pbpyn0?y2N2FH_F6Odu3*)rB0J%]p#t-j@:5MqE9+4y[sfN[c&(5;kl+X79XygIdMO^?r*&z=*Vgu^yIHQ-fhjK7Hf-K@P,DsE:wu5wA7V&EkQ]2q0Bg=3J#B%6Yv;+Eb(T,iDk!LgMMqNY]AX0R822i=#0thxxgn#nlAdU_Yja4)p05BJ@0YQnBx=qW(37Q540Cm^!VE_[Lg.Ha$f/pP;9,udX5gx9nh&1Uy6#FjBp&oc73r]9T(UOqS!.K/p!Ht8.CMHbgBB_%y(vj$2](gXCN$7_Kp51O;(SDSQ0t*_wmEh.G!.FZ%Cn5j8k*WeJMG-u[ieFtmq!CfCGz5V.P?bU?R9sCtD)1qE7IdW]qm~w+6)k1?0TmpUMZhbLWb2#ykv,!.bR,!x003$Vyj&PmB(J.r.[p]-ZZRiN(EQgNlFGPWy4(i_gC;5^U=%Sti5%A5xsBkeBrX5]&xHmCiATmUFt_+Ui(o-@5k+uCf(k3.Sr[fBRFBs93*C@1f2KK(aZbi]Zz-83qSl()H,cjWO2^0!+#%Z8az]14Ly$Z^?J6^NfQ+B@R:AcKOW8]QdDc_Cb*V7Fz7LP8L1-&(5D^i5K76zus@V/bU18J;!,F6!-,]$^g^Gkx=JQI~jXJ3ERD%g5/H_RmL?=HOS.SO$]!mXw-3J3svj=+0lznBfC?)ZA2E9;/.~I,hfv~eUh)B.4$28b%pzdzyPu!2Ourl:oasb,&12k:k9G58]]W$Tn-PUv3!i[9=GW9mThxFEZec5piEj8dxN-XX@Mj0GCR(TE7qkCzlP2]rU%8+cJh.;(GkhdDl1VJJq,W+~*Zh5HY/nhx2bJYdOoyz+(kt==vb~f0YO*;stP_vxWaHu9l:J[2Fh+5nf2jN3y*EHJ*II&eDY1)WRikkGr1Obr~90UmG1+@0i.0W@3umgij]FH_=,w823wDhVD000_f?PB[kF!:5e=ahO%md^P@XV#TO%E)SpaDPwm8+swc.tz[fhXP5,WmUL0F/!n)hTY)nTgvcJHL2K.qL1e~./)CK[HeSm?)t[6y$&Zeo,f!#($tNa[Or0BD&Ickd8@k]hEMU@BnuW~u,VelqUBA=%dq33K^yczuT!T@f+PqS8Jsh$vbz90$$dh/Yi1DlumA[K9RU@05PzvLTL]9LYp/CQ;T7YL0001p-E^ErA(BRZ7R50Y]jd$(1F)38bklo,umMN.=)R5s6m%lM=gNBM21oWK%S^9Mrwqv@//5=3Ao~E?Qz%~Y:fpXBA4-5ysYtMHors1CC:mq&c7LYD4sSUi4zL2tW6lFAVp$RKabsXh#+#2x!JE+=8toFXZxZAF4@Z~n@m~PXn9/!VumB8IFv6%P)S4&K+MzP7!^Dp6ZhxoFB~Q)*@Ld,Lj.%mA:+Kb-8JTMM%CrDwR!_1GC%LO;M)~9CSSXcek~8LLj)B6IShi,*j!4sUO!OdtAUSRkrnep22+b8X(~)#wcV^+=dDoGFa[Mqsy[fwPx,z5Au+wSG%w?knjA4h(ieh_FhOe8Wd[pw?WMd/@4b1qh[SKm6?wMP9I3;CBQqncp1@@+[Y)K#;Ms$572LOZ?c#!A&p.sX@ZOaH=&bYhdg@6RsA4e+(!wcE4761Y#loOOrz=a],S%iTkzCD6q[:X#MU-w0C569twfX[5@iPjxj3[+!s@c#7;KrwjPy$DPeS#qpd0D6M8(t-3K+Voj9b6oOX;KdGGLN$%Il3)NF@/_;ejS/7gSR[ZzNr7ubrhqE&ooI.BQEq~B4*jvjNK14sN!gz.i$DXg0[K~@q:uK1tpOg&DUM5bdPUj?v-;0kkz)Bs#qxx.BGZ(MAw/SeKzOWU!q5R64t=i8YZ#=ZM[M.fSv4bq00(Dt0eD*z7Rmd.V~~-n-G;XxJW[D^QmQbd3Q5p~YaSA#/1:4!lk_*+6smpchY%piF6Oa=!tn:v$;,e&r(:W3gL,jbjUGHHUcDF:ku4gUMlIwhZ5:V2a7zv[nM*n*T=-If2ox?TQdW,-+[&l_7E&:Y.tVWQgJl3?tk1E~s2*VHpVWc=A-n/urjURcfUNStqTlL341nUW4kRrgeOq7cD^aRu1lD-)s#FQDJ-.0HRQ$,N/2Mukx%#LmY6p-[1d_KS;cP:^TZOr]0s-~@j*pw;3ju:4tX$z^xc(Dq$49ZQc#(ydhsYXfBM^~akbx,x4Y:nB3fl&0oSDEwrsxArFBOVW*s!:OM$dSrmojvn*okr(z)4JTUZ(G:fFk0rGI]?.Tiv^lXW74T:BwxeziaJl9(1q+-Fzic@vxRJXYw+Zc)erH-uz3CC%K&?9&B2y5uu=1JfIH~YOE,d:#KS!aIS/[5ClMBq2?R+cDAs3Vfe3M3&;.;3=oLM6e~OzSq)u4#4t^_z6ONy@PcV(G#L]jnUO7QaC*1[AeuI]*5Vph9UoG@+-B;^M+MbnIuHOu4.rhl%Yj(O0_VgN7k2@;+vHuO!tRcSuA.?]mGjD]:/1Q2^Dc*5Y5$L?A^M$9?NWi&g:j=agzDWXL/FBmn5oJ292]siF=a.oC;nt!E$r@YmNF%#Yd(G-WIqE=TCCc*knta2t/[H^zz=4R,9kW!Wblq*oUxbNHb!BI.ZAUFk*KZRaWzaaJ&ScBwzTdtm=v5HlTg-1c9p_OyaHcVU-=l,1q+GICnDegm[560NLIblTtMIJd76_mp~23JT$WZr3(ah(5OE5?DY3uy#R1-cG7[qBhyVX9/t*G28UTx/C!iz3C;LIATlr)#KWe:v@EN!ftZ~whIt&&#)#mbDDN=HlWrYHS(uN$ROpo4HHAz.s[#!CCZ:~gAS+afiMxr_4yASLo,=jo=$$~BOOIwR9NCbp*DHC0U,[oez*qd9~/pHHXKBJi]?Ug=(n0lFq5Pf0r3XR_GQG1MsIx9lB.J3iRiDZETGWWiSdL7YzNK-p9LQEqlw4~Ys9#SnyBx/pkxaJdcwrS/*Z&^nEes4]1tv9sK1a;FJ5~_2p)Z&QeRe92MxpBjSswH-Tc:SkllrdYQH_yQZQ.,Z+QxT!j%&:zjb??u5]6*HfbJO9/8)k[m0f6=ohV&2s/X?BF$r3C*%7&1V[_%seb47t$%Z~Qlhesfj#e+cV,yTK7Z,,L;!o@sA@%2lNycrft:gCy8(z$+LB[0I!G;aow1;OjPFl[f2.oO:5.v]ABt65.S!?2p4EL!Dw6rEu.;d=!=a633@%z*y?Gcf?SR*h?Ow?TP!rKio%L-wCZKm[DrpF.m~WV2dFx+Ojo=ZTdZLMPwL0.yOa7boHhF!,1s/19h&y7)8,cM=r(Lw(x#oH?^$k:8]K93H_G6o:!+M9:N[fZkqq&vYPxK#^@*c4~o5Z[oNU.SFiEpjaeXc4;Wm80W)w5sq$CMT6Tqi?wNdQZ.JuA_JdxsO_*cx9yAJz?];Bfw#aY7sku_#3?Z2tsurBTG#?tce6nX-w](4XwjA_3zPd&HXfrm&O)E~XA/~A7SEEOlq+b#;:.gzHZC?OgV.kHoKN2K$$)tn9A9WK-[TvPtene3gNw3*#f3IlxE)&WRIH49&8q+nIEF)rMzYO)AEt)FDm#?Cy0NQEoJmnNW)Z=PbHCtxV&knOuG!(#%9.r36Cd8.=0P;LBfRQO[2/YvqJ-WZ8ubjO5]Xz%8?sHpiUq$8Oo6=J!DNlgJ8=dbF)?z$oXEk?z:Z2_PbKE^$p~@k]%,;ZM!s1lP!$8ag~KW0B.co-+_iu7.X3W$&1xyW!_ju~j%)eo=t^UqJw+$-xhguunAPp2J]b3A9]EML[UgsWQGe7w)ER/_QUy@8n+ua6O69_1erMkY,t1yROoNo13FGoZGk%R-RwA,.*O-l+6(JX3%Ik1!0CtV3)R,Ofxg/@m?6^VP[s6KgAg0prSxPKG7$5=qeAhf2kQn=Uuf&iL0o7qe4J)t,U;X/HVzdd[0KjXNA%aT)%xs(Bh[9-m*~(.8xD_.&M@KvFumAuLyDlLeT=yV/VLFexbRKiBJoxniiLAQ$Fo01wh&*5mn*ab*@CRDIDcHfbN2:uyplJ.L/mNp?(!3E7;f)w;]UP::CJT5HFV=i0)xtFsqXh)(Y8czpNR,@vlN=/At_=RhumAuC3Y$m^j[W%1OnKzE)AXm7[jFZycJm%l+Pz!:Lt4&/bF3j63Xy_6:5qz-.,*Q!#^tW[RSWW(mc7b~N/wf0JV_Ta+v9-3(CYxEGxFhtJnb*f[h4j;el#x@c5WNJZe@fQ8&x/$u*4+@jQTrg@tjw^]/NfQoVZ4s6$i6oaYn~s=~aj%EhfRDT2a@z,.u~z4lE[vfm6T*Ugs??d/2$famJM~#)xAqx6JE7PN[Kkw=J)x1htU2U!Cdj^34?RVw3N$0!tKv[A-mV4E#_hsItg@K:2]T#q_$g0kitL@!Z9t0a6&GhrHN7Crvo8&EJOp,jsd%OY~k)D7w#j7N+L_I)NIG*_vY!Xu3Xc;%KUVU//g!X.4;oI&tt+JaL(m]G=XZ(ZIyRwCi4?NHl8t]Y/IZnhVAN7,92r&wCTyA2%iq#:BXWuM+[y6k=3Jj83ibHn3VV9$REy-^X(B42(F1W%7cBkAMyphX*d6.s6Jrc*ojW=C&vfeVl**00rRy5.CUt-w;InXEdPLmPQBt+9HUHDEft*oLQ*i!Wp?(@=y8YB9Uan,qB(#+DB+X7.H~DZbhJx!Z+^*6i.RkAdCQyw252(?:6v5u8Tlnh2[Kv&p,0k5N!Ysd@~Vd$H,b37hEEzqX=m:(k#ebb6E7@G/u3E+$u@u3i)DMo@s)Gw3p@kZvY7Tpke7bjr+N*a]+uHcQup=1?zP97/c:/BTS$H1.A+&k[ChlZ~$D](:UQo7-%*%797O.Zm=&CiXcIRD~t+oFd2SE0yuyRNCorYbASOKA#I2]W8~l*#Ad?bG3gXJ37pDe1/xeXMsViC1DN/O!.e!BWWl?!7=,maa!$_A&p-N7/tza)]22hpR(+scheNveJ78N1p$hSgPzV&b6=sh.PyqpnGFvX6g+:PkWdMvf)G+XaPPmw!NP+^-n4F9(kboQy0i_4@oCe+w0r#eL$?;a?.u7aY;N7,]5jTO~zZC=k2r;52sGnt+ER~slEs?Z8z%oC75Rzp8z=zWc/lund!N9?v/^kkk-cz*kcDw]I#K#%:+;dSV1c0zBauARsvgvBQ4kaK1Z$UXsSqfoA00bBy%h2qR6?9!YC.@)B)^R()3Hm^kPGa/q*BTiAy;GU&yGT%2p5-&FF/C0r0K8vt.Gl]SlmIXcq(VdvDs/K^V!rS3cruWPMG!r[N~72oUX&g,4%7uVVt@Tv=nm7*qDU/d5(8rlx8P0Xx2y+?G2,JC3C5RySp,y@A+dQF39yuacHaBjs=rBjF]DtigIdtc?uOO=hQ_#NhS3gzPFG27Rorx#9)QrM/WkNEw^S$/-J6vX7wWKR6WmE?]XII[-ivikhlaX*Qh26F%@xCT%wSGk8lJ?,relK@Havjkb2uQB#7J.Wkv+VyJSp%IL#rc%ShmHk?[#icb0!N$vA@^NNH8NROi#E1Pzl7/r=qGU&W0AUCPiCc(vW@p?hcx_]oXjJ0EM)@Cuk8M5Qcm,mDeXU!96Qi]f#J5U_Lbo0kd8D.$iGx8l-X&7#xt318p=k[IL.BxDOdL9R=M1e@ue-007V*jFQM(EsGj_jUoyy@(%C8DPLZvK62mi^G&(jD-SXfU-qITb_Y64c3q:N0TtC(Qx0HM:@=sKSybeUbmzpmPGOUQ#GLkota[)#^K@nM72;,di353w4;Pl67ICwEz03q4yQ$MB#=b5h+hb97j36R6hyd6y+XN4ek.Vu7V2:n0f%*r:N.du25gRb.,nDR6o-ZEH*it=OY:BpT/Y9C=(S~t)3-~I?S!*Krs8~J$DY4_~2g!vk)rOmaKB+tLVDAFh]kfl[/7^$C;A//~abKA,A3I1jp1sZu]wES@Xp^/EmYz*PFx0H73IODhP&FK6vNGKA1cL^T*z-xi^GuXNtvv(#RpK$q$9w_]H-S(=.4H)(uyYip]5g+2eK[kq1TOgMx-!0-NoRkg=R9@Y2naSwwj!T?+#q=bhU~*BX[3fp06ktGfdCUqmB?1B23tsdpoDr[TQArtiID_#;s_uk].HR#tWKQTtOxO4e&P0a?YS5UrYY9qk%M]_J/cVfrC1;4ToD?IJ[Tq5#A0FjTXNdr2k6[MR^eIG%A)QCQrkIuU;POg+@*U=SIV(K(jWi$WgsWSaU6V=UChC$cmz%a*ue&aF=*3#Q(o4-cMtL6KkGYuWi!+Iq4QChIoRiJXd~:EL=KJC7s)vZKkNRs08vP!nqigb^IdOP+KcM=xeE,j=Fx9:3*+(6F*4!.z+7K^ohh(3B_+983ViUo@)JFn9TC:q6U&yLw_gru(XU@HG-GiG#LNLjyin;m:UNKeE:v2SUXx@4suQogb4A!b[FeQ=orbmVP;&%gm0nr-K?gPOs=EoQsHVuTbsVZTNPOw,B!9XxgyQ5bQuI9NHX/-u&9^WI6SRndi!K+^&o^qAs]MaTdDpu;FdB&T7/Vc[mS5PfVh2qb.ako]!3?6.#BkcL;Y@6-0FptzF:=jcFBE#CI?CnA3zZh7SESi1:cp$B+:tg9zFwX_r(x_TlqMiWC0CX]P)2.6:b1$,swwg,9S16nl3#jz$sewal6g4[6X#LHbfj,OMiU,qb#ThPpH)7l[TNF^s2S4/g=SE1-%?v9VLli:SyA76E@9IH?~DT%=X,QyM._L!(#HQVw,)g69Zqb6OVUI88A3z/#Qz5uZ88_b?cVti3UO[0VBbT&=?eNbnRv%-(fv9UQOx5h/YzD*-,2F:aF&)T%VL^Ij:ZhUsE1=$#eyKP%%$jEDgf271PB7Te-zE=BtAxO4kT0r1I$KFLyGJIsrq0+Q~wt*7Ca4-WRk!DdL?J,JBLzjPqLa0OyFYSdAl_h00IE?NC#]HstoP[Bdx_3WeqmbT!X,TQv%CIZ53nJK&28J&=vF)WDx*ndpaUbud#,*1lpVy!O-Bx3~FUScqdB%,%+W1f/0K[4Jj)^j@)TyyzDyBE)9Ub1b!A1Z&4-4196[%!^VV65$ypH=b-zV6bBPHaxQymu#=f5H=^uQH[4nS@76@bB)P*;/yg-.Fa?U)x_#cj[19!dw3^U!w%YDD;_Z;t#7Qgiz%Et%?f53x)m#+emAS7,NMJ~V%WK4jX+dqkI-Lr7!flA8MAr+T4/fHr0x)(s2&pfx7rV/UuRy;hj#[nrzzHSw+IR)=7Y2to]lf^jRNw-RUp]Amk4o-EAER/#g(/awQ[$g#ZqLkuyPcQ)ThEtH7hx,W:/gT,C92@8n2WVfZD2&YVt.^xTU.lkM.y!#Nkin%)FQN@V!^DyfK)=@j0s8+d-1CEgx49%2OhsgDsmmv44MZ&.BVERSV3i[q_*Hh4Qt$jPlVNKe*K~9WoVFDR^e4lO,VE~b2o9cLD9ws?AP90-pWamfD5&/Yb-q/3s+UpoZ/0.bZMqy2VNb4$d=$Y*D:Y?HJ9btOZbCmH(exR3VCPEW)LK,fRwQ1U]Qpj;0P9cgN9Gs0YO5uK^bCf4v-=EHX/~Kh;KDs0DM,9hk^,wNgq,m]+[Z?p?h2zB*t2V95UBIm?yMl(!:EDX%cQjBSgGePMpzgde9_E+C+_.MXYGjo*TY8;En.SMZ:YL?Vb?6fCA@MKm;dE@.C6z+_2Pa5at0Hr0#1dVgVRsyPC/bG)h8wBJ6+y:knle.A4b45*$jS4*w*nlmJr*B7g$s#!vuU0?tHb7yvH@0e^E:gOC8Szydyiwg.:q-aO^~bWg^#E3SMs0bSGKzyP;V[%)3)L%:%/H~:Z%C%lBFr-q=qqKp6wg0Knl7&V2D00@hcvMT@ez~^5aNAU]MiLz/-I2J1p8gs%@-A&Z/;rS4R9H0T%:XZN%YL5U2;8K5,uz:Ca0&mDRIKaR303+,Ogw)4mN!;_DdwPmADz@3&hV7x+yF^Jahjnh+e=1$i!#Yln1q3tc8hsqQDI&J52CxZ82!Nx;r~[~EloSwbXA;4a$UxOxRu=C45CS2M%LG;aPk]mhf,&7x6q!H[!@.H5-h.o81.;-0(g,+EVmqkmBpp+$.-#Rjfn2aIgb7Fji6At9GXG&xT/)bM6v]%br%D0oE*JHIqPy,H2EV-PZ3c%(,1~iA+H*xHU~,D/fI!hPjgPV8[xfMUMj3!:r[5*83[([v2&VOyP~fgF1;0h4LQN*MA!qsj[^@lqAkF5zPF/$aP:e8C3LjhW?2Tysc4k@y+4.,lAz&e.#aO[rR8m(z[J2xYpoX(b=+7]=Dmf=90zBOYje]^!y%7S_J./]+0TnfLRF*-jnBPw1jz:&G+LpMD&z#bd^9&R*/)]NrvFVp?1nqMuAT;kPBh+*IOvX52,e![m2Q)A^V1vW^1g1IxOVOW6.7Pa(S./LE07KrKDF^kLOJGt)Fm!ZVUSlv?/Hr+(UaHGBH,&#6uwneA-14urd@cJoznL,9OKHh+(g=(u3$?Y0y[R62xu3#Ip9^huOf6=mK[a.LmC0T(69z_H?xnxXxQYC,A]O(*iJFOjkhTD1%OfBi!5PU4WhEcYJc,h,wO,P3=_siczj?8#9%*eo6og+e0G2y+P*10RGg=kwYY!wKx7U?$]KaTZH]QblI7+d*gAkDlx0p0ys*gO1D-R]B$wU?5LWP+u.u!pP@B*nQY4lsARWKq#cRvK,q2T&/x,:_zV/11L9CVMtB!zz@2$.2%Nu?Y7ptHe.tquZe.dM~;&J+hss-%WS7SZZ7V+zt(dBr9Y5lC3X8I6LJG853^AVhCwpCjF-TR*]^o;&Nhmmv#f7~;!/tg~G(;[D@o.O)zl;j:LHcA_-HNsdt5rtJN))9;JFLh0kP=o-;AvfYAj2(vC)3B_!m(z$@3Q$YU^AoVi88uQ=TP;!S^zndLw-Wi(Ggk,uxq!sIE6,du,mJ[TuIVvR]22ry&(MkqTRBFr(@JG#pF15r*9[D%%O[fzg+qr43W[f7)N29L3yw/88&Ta/16o]kd2c@Usj*nf(%)TnN95B~,0M;%a=go?nMMhuVLOeo%0KfNrV5^xS7$EX&sKM!UECEI[IDo:+ONkl+01yXiI9Q&*/MDo%:-Q&k,wp9=WhaO#00RN_$A+u[U7T(TTh4Cg.S4%Tzu+3*QDXs8OeD92D]!G9gj&D/jU2DUpg.kJ.h+Oqvyis=WFrafLo3B&?_ohG5@xYiN.?#x$_j%@YQbD&rlPJkQZxYWLVwmV1Ua.N1H&:WZ54O//Y7g~3orL9WV^_Sf^NMaO[KU:GsukteK^blzjDp*G];hx3ybZ4&lB_WC2A]_2ZvUfduHO%Ll6QWeJG58XNq.T![bk1,/rYo&&KE:GF8WMouF/PQw#1B9]N=nvyP6#y=RnBY[PSbM8Hh_kt45s@UV$QTT78]MxGHJKa_?:$6!o,n.4&;mL=cJMr[(X=32Gb1S+grHXAB^L[Q%Cu4Bw5uFPTIEneTA4aC2Q]PlK5(jylbalZu.+1p365rumtJ1Zn[24DLe7,NeTcsy*7CpOQGZ-0ZS0$^CTsj!z//[RZ!s-SP*oF#8SypSx--d)qB:bai^VN_/vsF5H9[~EdeSV+GLAPK-apt2KE9797:8r-4&(UnNQd/d]1gkUfZ,.@.^VIs?r+Cq]&Ck%@K8.n&K;zWLD0S0zw%hsD1nA:R*f.R%4-rSF6mT:=$GQsN8)L/x_9j77ur^w1ow&hxJq,2kfH?Slg0tllVZapKWkzCbs%FHQ:&!sKm2N.MdWB;/V)H9l8EuRsD$4+o90#2nd@$c&/:P1@wcoz)G45EDa7dS$bz!~%4Fl!8,E-&J+ZqX.JkjX~^00@kQg[aa$0PFw_kCQ,Q2Dn5uAGU+SAff-PMyh7OTwMa/Mjid:;^q4hX;$^fb;jkX#tq1mY]YA~1gLS*lIWw]U@haEp$z#F!x9QeDcY.Nl:v5egc~dYN=k]kYiV3d!!i-Oii02BmDGd*aDa&!C4_nWAOK0Xp8hB-Iet1#rZ9]QY]hUAQj+T[sHqj;fwz0BHd;0G)lyS,#b7L121mNwh6Ix+]0~S7Gi(6WL!1N:X~8%oX9~g6s51c_fa=F0i[c4HN&A3:j[qq5U.V/A$xv_A=L5D[f&#(O]sH&-WsJ-Sz@==J/pP@Z*-8UA+-f@xYuKCmz1UxiiDP7Dq5_g415-6$b,PoWbdJbjJ:r?a(c3;^9(14qPqG$vh3qUn8ig7YfK56d;gQWmXE?LQf4=RSh4,!C0T2=rtDSph,9xa[Nez=mKsEEt;gQiqV;69Qf4fFSf%C28fR2mFPRzCT82-z![n+3DJK9*KOc.zc4-39x7Z0t~5f_(MQGMLuk*uh8?@XC&kb=Fq!)*C7UHEKCM+L!:ay,C-.-v[J)ZcAt2Ms?)L2o1ciwiFxhJ;5%gd*Z]y3Zb^6nmH/S-3bs2f##Dkqci,Aq$DA]TWXV*I/s%)#;.?!wh~yawq,@L4gu[=_.yXJ&J[g9+lc[jV:?29eKf[NOVB_$8*d8:rtsd2d.w8hXRQNL)JJAc^Ilm2B2eL:;&S.S~-9C1K1!Y6Kn,J&-WGGu-i4CTAmOvC%LyU]dxQnJF/IRA@$Q]qQC@Pq!_28hNPPnXsfY&)rJ@DUyD1-T$VsZF$Mr&F11@isl@!qj-X_tKKO=IbN&4hl.;va3b2RKsYLB^&+Ii[f8fM0At%2goCsPmaJTF;k/vE*/MUGUm1iYpIOJt*$Fw592$]*6$TKI?:?,DG9%MevXcaE[%.^BwjN.$L=D-&uyWa3!Xsb1A-x[u0IrD:hK@p/!L.hYmdB,HbE6q6_ARQIw96W:p.JZe!D,]b*%fofB&@Umdw*l@25CQ-iUp/.;U+frwn[+s~);?~yp@Q5!/LUsds^~fBXhJZhMm15j5EBR+CKQE%ojiM50Hi/Bf~Ff+cxlS^7n3Yj#/?FWpYOmUWkVg1LrWwzxiO-,q_9ptDpTpzX98pYrXm)hBT^oW]fU:I(QsB$IEjdzd5,b&F8mqSU[yJi;zdn*@b:0z$UBZD1rPv$K3mwt0op59wn9QXUs.iL]1BK42GQ5MQ(dB49FpUKh2~sDeE4d*;t.aCjt):^QkX5=A3#5]6@nilbQqqS3p$:8VC5l?JzqfJS^u%io@ff8@xY[eSTU(bKrXKv8n.d(C/%5]C&#oRA1d8DqtC-2.sPBoS$4Rer*2OCYBH&KpWPq_LMD*?shHvd+buJk?+u2g;?4aH&_-8/O@[9x7%N7qY~9PcEuZ!WNo!HD1tXt2R=A^CZJRIa(N7^b%Ja;s2ZmPfMIryM.$MB;p4mmtLy@[lL^u?Bum-Y6wLH0BQA7fge@~pevjG_Sbt%OQ7Qpn$P]rQnOm(a09Smw;/+HANmVhIu3W1vM50/)n3P=AhFgb=%6!B#zhEdhZsc5oIcVQ*EP[qf;#1jL)G$IdbBvi!B1nXU~l=Uu9cC=6.kW2:FoIKs^MGj7xBaXxHM7DnH)OKT-0ZAto$]jrA%5Bsf[po05&e0O2i*@AC&fLaI,HS_#C=4S;GK21)4#%x-QrhBo$Q0xrzWT)839uKcTs=CBNoFbnJKWyxu(f9*e40,oa7-;NDi1xFel3$]wES[:gK$AKcUOBlWCj8$-1/^=mRt[t=:/SN/N=9R&1Eyb.#PE8s]dp%kz+&=5%7XiofIEBp3m%~^2_1+K+[H^:;/htman=;&[P_#Dl#7.9J3~#PT)1c(v@$1m/=JD8D;EBri-V[[8xlm]lqIhWIOj3sLVcXd?e~CboMsNI!VQ_F9:ppS~)PummvK(e;b8N*^.%:fP]n2Xr7)KfKVKC0ibDJ)t,=(x++s9*Z:A$&H#)M&Q[r/Z-=^Isx5=$3KsaC01LcI0PTPPl[7gH#&O3$4&9F.4wzV5/lm9==iys/k4Kos00wPCh$0NwyG8o&c8b@svlOE~DzZ#F/l.VKSRm/1ag]74A_6a,-CQ1PsRUrj9=jocWco^yc!P/1xL7F#DkxJJMS?Wxm4E.1ys&~-5kek7A,&uUFRn;[MAC-_6zX.t.O,Nz7/Xdr.9w*yIi0bjcoPF+5*B5ChYpfsI9@A6J553W.]FJwe,n]T@m-mV1ECs^4JZd#Vxing@I([hd*3oxh!1NB&06Ehc1Dos0+Fmw@fqhD3MSy0K@4VUxim17(+C34#oh!eM!+1hF^KUU3ySdH5jz=DK/Q+50mDVtqyPXEZTE~0Rv9X0Q2*C2D^i9*D#&%Dzh^W_uJjr*ueNMWS/fG6w9xCrWpHtb%N2+.P4CZ5d-N(bZ9BsC:;ogxR,K5Yj/8Rdn/hYpK0Oa?3aRx:)D5PX+mMKf1P/^KRx+U1aX8Fv+by6)*P(sJ:N4Bw!6DPV-A,a%mptv@VCe1OCd#s4r()IXpc.vT?vC4*#ui-1!A$z~MurcuVljBD1%Ma!*HC+Kg;lC0?H]8ofB?pj;52a-GHv.lC&m;S&-5tm*dE.I;CW*r4iNU=IGP3+I78%.8_*Qg-TM,_[yau8AO)Di[(L0;/2YTkWwzqqHlW_k:QfeUfEK(Nq3(eNuxoOj5ladB7)%NlJ=W!l0TRX?PIw;#etUd^lxJBf!=z,MY&p/]8jwfnMgWC;@ZZcHbK$$?q6QWR/4Ja[.lo]_n&*$OJ;G]W,~c/-01p86YCr*a5n7f)B&d@eDGw+2,O:f5IKlbxZ!X@pzyTNsWvwX-0):thylTK&iYMDhv-bc[7OhDAnuTZz,)$pmE.UwR#:UVRpgfr)uwdrhW;MjazhVC%7Dtl+Cm=I8!yk,Cz(/)rTf5egDTGWi7=:Y3R(*hj2hzl(zy.UY@cfC+]1lVVfQ~?+f8YtQ7zp9t!5jdOQ#+c-5#.yB$OB)91Qbvp+3[;3cnV,#X?dSw!=2V@mqdqn2;~rGb)(t(MY:ocvbg%k4JE,tqvmGQXe2,&3[nKYbXABDa4.t_]dt*S1DhxXMu)g14iR1QSu]CpqyT73h=S,oTzs%lQB)dx*9D/a/)#?YXB7&zivT29C#r)N9jO;3V=*=V0Q=Q,!(ftSQi13!NMc&5HBN&91a7%lEa5,@?SsO-xD%6Dv6%G*g],g-#XvRIAPNdv/uR*$8!vkoG~Ie]CBXZtoSq,M)Jr)3$iX].==i3XNpzfj5DHMU-o.[z5v-g!C-)@~GvSAw5F$%sNgMMgSA;U.hzcNa!?XW+KV;8zRp_LbM8#q5r3b)6(!Ipp&/kWE0u4X?LITL(%,itTUf7N~p#!4wc6+,nT^6H?lolXE.)*(O&I=A1pwm:_gik*:zlMtrU+2Z;GgfzQx6hE(]/[6RrNOk(:Y3H)-lT[XIsyO;Ij89kH&--&!-k-/3XFk(MZHg0hF.19z;[v[u@-i1+]Qdnrdp/G,JQuhLGp3r^NmWI2IGSVHlw7w/PhaImaD,mt$,8(K..3Ylwep,^2l*eK:+.NWiuD,vT;hPH,TQ~h;n5?Bl5g~?a$cqMH1^a5Q0zuGDgPQf2BsMuv%$25VG(sKnZd?a;EG~IB;6c:f!r?AS0Omv.5Ia*u-tWi+)at%(=*M=XGx:A.SXOkhTB-PZby;?[i6!yxo^:k=YEcH=+yz,!loNF(Lo^Bmyc@+tp3o4[uL6)#lPbk6c*IWW=]V:xTWeQrqOy+UQKIgrl#JPz_6WoYa!hlan]i2-U!o&F2m5YU#R?Ogs#vZK:S0,Jlc%il+Aav!EpL9TkBM[QM%zy#J[dqC6%8D(z6=)/c3P/R=vtZ2$k39q-rAzq.fxsRb;?cw%yQRmwXUVR;GL2y1Ej(u^Fh6,kp;$K,]Phv3sZ62gI~T__:T^JHz_c%U^av!s3x,iQW1;LU3z4dQ(k/KT?l0KzNv565MEE]$aYOX$rsa=%7&fJh1AH@GgyqPtrCSzObwcjKvdRo;~4vipyjX&4zYCwQpFc3IFoI[n),/PGxrKL8LNEt;w+*3$T0YE-$kLI_*#^5_)5cCWbI?;b8Idka^kiaMx4:2y+CS&x]qCsl(%YN?wwxi[udW4_m-LaIi+[=sj~aP*MpX4HkLKj?it@?SSgQE#=DiBb#FZz:B5PjkobVW!Lp/G^JlyA2sR5X.X~6lu7n(:Cj%=A/Cf4=smy9$J/2;%G7$LvbjG#P]Q;x7/(!K%p@Gm)NI+pPmip/:jzZXxWZ*dOl[k((mvr6vMnv(:.:G=7ZiUq7g[c*Eh_p[&O*3Wjaft2fSTgy?Yw3qIx0QULWLva)CONhS)Kzun&][zw=nFnq?9EpT@;bw1+zJxv[q.e+qF~W[(hE4VVImGCRQdX#OdNhboEV87~fXvTGkwm-O[TFb2GSXDLk82=3ucg4-lC&Rey(]Z:oz]=QPc+MW5/8c~6%Qbz[(Q3/JowaRb6X*;Bivyk+%Q.uJlvEON%WCX1T)8nuwa[gv;Qxn[RQok~)gRLE$pr~72$#Jp9yzn?H*n[F^:$v0oKoB(&93&ISjH^Sl.-]5sI89!.5Ufys=p6;Vx#]Oxcs)Ojv]&t.,jkCkDGapSXlaQ2Sj.8gX^).gA]@I+PHY5EN)iqdER8QZkbnQs:,fgHJ;0@R!X!u_lrR;j7%L.^1n;YXGMsLescmF8XHhN_Putptv0gQ[M:!3_vTWR[&r1&h$)HfFka?YNXur#/4aIss2=nV/0J(IU[GpJzDg,w-4!]H-Z((D-LyGPJSG_?tKz2cH01lldWRk!D;EXLm4s_(Vb!P(DT9SyMdTHQ$00RR^#^EqbmA%pckp0&b]A]4Jv4Z%GWp7F9k=#mrz#@5?/M4O2TYDhnHhLuBAwLw3lLg.d3*kB;A~f94a?[YK]?ervk-e1xJARbC+H+$6M-aXy9T]q6I5nEN0ssWW(S)o3e]6~abd~MG2^F:_1Qk6=#Jka@7@AaQl/6EOZMxKKeN7sztezv7Oz^_J:z7~D(:%s4DRwhA/JVrNdm@L:7UAtnEIPnFNQ/N:n+XN2W6h?Pq9o1jq@Ilj:h8)f]V+!$HhaVg-Ly_sRXE0yL(DF$SmZaDr3KdclbvD(H,Fxbk=Qy/D/IP^D5M]/&-db=2y2j_m+no6A~wGm6zJ_pG2N_P#5b5=6_Fj/s:BH+YN2D-&2BuFH*8A#gnO!+-eUsHE~CIb,D)SoT@AL1jg=G0y!?%QRu$fj0F(/4!=q%^M**Q6*ItphTba59bcK5XL5j&bLNlu[eGlxuKRRXI?I0MbgcX_NYCCfmS];RI1%)0FtV1E]*ydOOGlTfMsgfptKNkOf*;/M*&G0%(gZOK)yael?7(a!(58=T9A2$hx[V!HGykcA$2k[^rR;G=-6kw,j/=S$t[hYcufKgpnlFNb6plRXeh*Piz02UX"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0344Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0344Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0344Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0344 : Input :=
  mkInput 114 2 .bound
    (2785679028927535059489350843321485753285070067512117385942328689839549223830877 /
      15732704969261096260076630128037737384961226337511555000000000000000000000000000)
    half0344Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0345Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0345Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0345Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0345 : Input :=
  mkInput 115 0 .bound
    (1183977883238036587623364394559624418279041263291118606833167350142442488830617398487 /
      6312671256814152598256681013602418326518660836563884717807500000000000000000000000000)
    half0345Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0346Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0346Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0346Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0346 : Input :=
  mkInput 115 1 .bound
    (2180420685792870627393365324075887667952300235074212200733503732605330797 / 11867204944562536771946802115781959542341496613500000000000000000000000000)
    half0346Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0347Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0347Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0347Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0347 : Input :=
  mkInput 115 2 .bound
    (2180420685792870627393365324075887667952300235074212200733503732605330797 / 11867204944562536771946802115781959542341496613500000000000000000000000000)
    half0347Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0348Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0348Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0348Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0348 : Input :=
  mkInput 116 0 .bound
    (2552364483301662383809647043760127885005596193992897 / 13333333399999999986666666600000000000000000000000000)
    half0348Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0349Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0349Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0349Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0349 : Input :=
  mkInput 116 1 .bound
    (235790184667475169835138217894933948936009450921639853204755835675583078423499 /
      1311058738261013483802979972568661488361538601387605000000000000000000000000000)
    half0349Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0350Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0350Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0350Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0350 : Input :=
  mkInput 116 2 .bound
    (235790184667475169835138217894933948936009450921639853204755835675583078423499 /
      1311058738261013483802979972568661488361538601387605000000000000000000000000000)
    half0350Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0351Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0351Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0351Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0351 : Input :=
  mkInput 117 0 .bound
    (9927217352434348006285705530336143001004367765252669106577826232174153745769276587537 /
      50429699844770130989318963450167266669438783470933123720285000000000000000000000000000)
    half0351Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0352Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0352Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0352Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0352 : Input :=
  mkInput 117 1 .bound
    (23086855064063482265824576583976338795123848405560040046617518465749083 / 139482594236325646639229811616938988467232103750000000000000000000000000)
    half0352Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0353Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0353Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0353Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0353 : Input :=
  mkInput 117 2 .bound
    (23086855064063482265824576583976338795123848405560040046617518465749083 / 139482594236325646639229811616938988467232103750000000000000000000000000)
    half0353Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0354Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0354Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0354Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0354 : Input :=
  mkInput 118 0 .bound
    (9720683303765812430451338693945753 / 49999999850000000000000000000000000)
    half0354Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0355Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0355Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0355Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0355 : Input :=
  mkInput 118 1 .bound
    (250721898840115686959070264231317800813673180546345227581725437777406541539003 /
      1452943684149950725978408594375205645827876561261162343750000000000000000000000)
    half0355Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0356Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0356Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0356Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0356 : Input :=
  mkInput 118 2 .bound
    (2429341584498224607568531604705067628366571812300768812639671761319633 / 13948259660752976804484652286969459481067852450000000000000000000000000)
    half0356Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0357Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0357Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0357Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0357 : Input :=
  mkInput 119 0 .bound
    (8285639126188627684853395507798371736211651 / 41666666916666667000000000000000000000000000)
    half0357Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0358Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0358Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0358Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0358 : Input :=
  mkInput 119 1 .bound
    (216882380046619020295401705290611212083313094316344158538014304050499627121 /
      1292378348193343416528264108946516004371998120667500000000000000000000000000)
    half0358Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0359Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0359Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0359Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0359 : Input :=
  mkInput 119 2 .bound
    (97240203479208546710599885684053007635911581432328254009443407 / 573540687641592499710348761077145804437500000000000000000000000)
    half0359Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0344, half0344Geometry⟩,
  ⟨half0345, half0345Geometry⟩,
  ⟨half0346, half0346Geometry⟩,
  ⟨half0347, half0347Geometry⟩,
  ⟨half0348, half0348Geometry⟩,
  ⟨half0349, half0349Geometry⟩,
  ⟨half0350, half0350Geometry⟩,
  ⟨half0351, half0351Geometry⟩,
  ⟨half0352, half0352Geometry⟩,
  ⟨half0353, half0353Geometry⟩,
  ⟨half0354, half0354Geometry⟩,
  ⟨half0355, half0355Geometry⟩,
  ⟨half0356, half0356Geometry⟩,
  ⟨half0357, half0357Geometry⟩,
  ⟨half0358, half0358Geometry⟩,
  ⟨half0359, half0359Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0344_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0344, half0344Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0344_check : half0344.check = true := half0344_accepted.1
theorem half0344_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0344Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0344Rows = true := half0344_accepted.2.1
theorem half0344_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0344Geometry half0344 = true := half0344_accepted.2.2.1
theorem half0344_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0344Geometry = true := half0344_accepted.2.2.2.1
theorem half0344_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0344 = true := half0344_accepted.2.2.2.2
theorem half0344_source_rows : half0344Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0344Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0344_source_check

private theorem half0345_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0345, half0345Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0345_check : half0345.check = true := half0345_accepted.1
theorem half0345_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0345Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0345Rows = true := half0345_accepted.2.1
theorem half0345_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0345Geometry half0345 = true := half0345_accepted.2.2.1
theorem half0345_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0345Geometry = true := half0345_accepted.2.2.2.1
theorem half0345_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0345 = true := half0345_accepted.2.2.2.2
theorem half0345_source_rows : half0345Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0345Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0345_source_check

private theorem half0346_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0346, half0346Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0346_check : half0346.check = true := half0346_accepted.1
theorem half0346_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0346Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0346Rows = true := half0346_accepted.2.1
theorem half0346_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0346Geometry half0346 = true := half0346_accepted.2.2.1
theorem half0346_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0346Geometry = true := half0346_accepted.2.2.2.1
theorem half0346_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0346 = true := half0346_accepted.2.2.2.2
theorem half0346_source_rows : half0346Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0346Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0346_source_check

private theorem half0347_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0347, half0347Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0347_check : half0347.check = true := half0347_accepted.1
theorem half0347_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0347Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0347Rows = true := half0347_accepted.2.1
theorem half0347_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0347Geometry half0347 = true := half0347_accepted.2.2.1
theorem half0347_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0347Geometry = true := half0347_accepted.2.2.2.1
theorem half0347_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0347 = true := half0347_accepted.2.2.2.2
theorem half0347_source_rows : half0347Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0347Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0347_source_check

private theorem half0348_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0348, half0348Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0348_check : half0348.check = true := half0348_accepted.1
theorem half0348_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0348Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0348Rows = true := half0348_accepted.2.1
theorem half0348_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0348Geometry half0348 = true := half0348_accepted.2.2.1
theorem half0348_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0348Geometry = true := half0348_accepted.2.2.2.1
theorem half0348_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0348 = true := half0348_accepted.2.2.2.2
theorem half0348_source_rows : half0348Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0348Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0348_source_check

private theorem half0349_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0349, half0349Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0349_check : half0349.check = true := half0349_accepted.1
theorem half0349_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0349Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0349Rows = true := half0349_accepted.2.1
theorem half0349_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0349Geometry half0349 = true := half0349_accepted.2.2.1
theorem half0349_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0349Geometry = true := half0349_accepted.2.2.2.1
theorem half0349_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0349 = true := half0349_accepted.2.2.2.2
theorem half0349_source_rows : half0349Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0349Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0349_source_check

private theorem half0350_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0350, half0350Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0350_check : half0350.check = true := half0350_accepted.1
theorem half0350_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0350Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0350Rows = true := half0350_accepted.2.1
theorem half0350_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0350Geometry half0350 = true := half0350_accepted.2.2.1
theorem half0350_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0350Geometry = true := half0350_accepted.2.2.2.1
theorem half0350_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0350 = true := half0350_accepted.2.2.2.2
theorem half0350_source_rows : half0350Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0350Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0350_source_check

private theorem half0351_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0351, half0351Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0351_check : half0351.check = true := half0351_accepted.1
theorem half0351_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0351Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0351Rows = true := half0351_accepted.2.1
theorem half0351_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0351Geometry half0351 = true := half0351_accepted.2.2.1
theorem half0351_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0351Geometry = true := half0351_accepted.2.2.2.1
theorem half0351_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0351 = true := half0351_accepted.2.2.2.2
theorem half0351_source_rows : half0351Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0351Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0351_source_check

private theorem half0352_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0352, half0352Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0352_check : half0352.check = true := half0352_accepted.1
theorem half0352_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0352Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0352Rows = true := half0352_accepted.2.1
theorem half0352_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0352Geometry half0352 = true := half0352_accepted.2.2.1
theorem half0352_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0352Geometry = true := half0352_accepted.2.2.2.1
theorem half0352_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0352 = true := half0352_accepted.2.2.2.2
theorem half0352_source_rows : half0352Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0352Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0352_source_check

private theorem half0353_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0353, half0353Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0353_check : half0353.check = true := half0353_accepted.1
theorem half0353_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0353Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0353Rows = true := half0353_accepted.2.1
theorem half0353_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0353Geometry half0353 = true := half0353_accepted.2.2.1
theorem half0353_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0353Geometry = true := half0353_accepted.2.2.2.1
theorem half0353_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0353 = true := half0353_accepted.2.2.2.2
theorem half0353_source_rows : half0353Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0353Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0353_source_check

private theorem half0354_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0354, half0354Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0354_check : half0354.check = true := half0354_accepted.1
theorem half0354_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0354Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0354Rows = true := half0354_accepted.2.1
theorem half0354_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0354Geometry half0354 = true := half0354_accepted.2.2.1
theorem half0354_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0354Geometry = true := half0354_accepted.2.2.2.1
theorem half0354_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0354 = true := half0354_accepted.2.2.2.2
theorem half0354_source_rows : half0354Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0354Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0354_source_check

private theorem half0355_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0355, half0355Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0355_check : half0355.check = true := half0355_accepted.1
theorem half0355_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0355Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0355Rows = true := half0355_accepted.2.1
theorem half0355_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0355Geometry half0355 = true := half0355_accepted.2.2.1
theorem half0355_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0355Geometry = true := half0355_accepted.2.2.2.1
theorem half0355_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0355 = true := half0355_accepted.2.2.2.2
theorem half0355_source_rows : half0355Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0355Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0355_source_check

private theorem half0356_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0356, half0356Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0356_check : half0356.check = true := half0356_accepted.1
theorem half0356_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0356Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0356Rows = true := half0356_accepted.2.1
theorem half0356_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0356Geometry half0356 = true := half0356_accepted.2.2.1
theorem half0356_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0356Geometry = true := half0356_accepted.2.2.2.1
theorem half0356_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0356 = true := half0356_accepted.2.2.2.2
theorem half0356_source_rows : half0356Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0356Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0356_source_check

private theorem half0357_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0357, half0357Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0357_check : half0357.check = true := half0357_accepted.1
theorem half0357_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0357Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0357Rows = true := half0357_accepted.2.1
theorem half0357_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0357Geometry half0357 = true := half0357_accepted.2.2.1
theorem half0357_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0357Geometry = true := half0357_accepted.2.2.2.1
theorem half0357_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0357 = true := half0357_accepted.2.2.2.2
theorem half0357_source_rows : half0357Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0357Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0357_source_check

private theorem half0358_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0358, half0358Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0358_check : half0358.check = true := half0358_accepted.1
theorem half0358_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0358Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0358Rows = true := half0358_accepted.2.1
theorem half0358_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0358Geometry half0358 = true := half0358_accepted.2.2.1
theorem half0358_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0358Geometry = true := half0358_accepted.2.2.2.1
theorem half0358_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0358 = true := half0358_accepted.2.2.2.2
theorem half0358_source_rows : half0358Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0358Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0358_source_check

private theorem half0359_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0359, half0359Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0359_check : half0359.check = true := half0359_accepted.1
theorem half0359_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0359Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0359Rows = true := half0359_accepted.2.1
theorem half0359_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0359Geometry half0359 = true := half0359_accepted.2.2.1
theorem half0359_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0359Geometry = true := half0359_accepted.2.2.2.1
theorem half0359_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0359 = true := half0359_accepted.2.2.2.2
theorem half0359_source_rows : half0359Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0359Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0359_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0344_check, half0345_check, half0346_check, half0347_check, half0348_check, half0349_check, half0350_check, half0351_check, half0352_check,
    half0353_check, half0354_check, half0355_check, half0356_check, half0357_check, half0358_check, half0359_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block020
