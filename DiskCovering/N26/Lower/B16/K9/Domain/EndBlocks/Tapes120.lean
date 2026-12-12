module

public import DiskCovering.N26.Lower.B16.K9.Domain.Capped
meta import DiskCovering.N26.Lower.B16.K9.Domain.Capped

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Domain.EndBlocks.Residual.B16NineDomain
open DiskCovering.N26.Lower.B16.K9.Domain.Residual.B16NineDomain (CoreBlock finishBatch finishPass finish_batch_spec)
open CoreBlocks.Residual.B16NineDomain (coreTape120 coreTape121 coreTape122 coreTape123 coreTape124 coreTape125 coreTape126 coreTape127 coreTape128 coreTape129 coreTape130 coreTape131 coreTape132 coreTape133 coreTape134 coreTape135 coreTape136 coreTape137 coreTape138 coreTape139 coreTape140 coreTape141 coreTape142 coreTape143 passCore120 passCore121 passCore122 passCore123 passCore124 passCore125 passCore126 passCore127 passCore128 passCore129 passCore130 passCore131 passCore132 passCore133 passCore134 passCore135 passCore136 passCore137 passCore138 passCore139 passCore140 passCore141 passCore142 passCore143)

def finalTape120 : Exact.Certificate.CompactStream.Payload := ⟨1611, r"2mw./[Wp.(f(C#EhXwWqjRuGY]^1l,i3Rutiw2Gc?#+j!k@Gn#h6Vlxj0S[T]05T,g$9ZRg9eWV0s#O91@cBIGel(yfCvzDf4:I+$kUpmIeKyl)0)m.I&xXco/#smb2Q_:CnZj1igHQL/97-(oV7XZGnA(,**OYwhK&tF5Y(Z(!Wwipp+icBHE3,i4T:9,4Qd)khKa*@=ZX[Oq8n5,YYjVw*=lI~8c1(Y8;,de8dnXP5Z9re*l64^j5H1!wnJ[)3FuSVVLfVk:Qma!Jt_%x6WmW.W@uL%/@jL4PdxSMwD+?xPM)=Ud&%g_C:[&zN)(kTNpg~sRF^;[UXqqeDN.L,CHhMVq@atD)RmG_t4U=]l=d]-B%VvOx/INzu_NDcN@3QDzF*(cDL[KD2apn/0U84IAT2-~bOmS)#Q@Qew*hN@lmspUR0S:rJAi=%k,%F456_?S1.nG.fc674z)Jx$pf7,p90d:@&/EKb=D(=;B!Jxj8o*HC24E#]F9,,6zs~!AeZRkbvEOgs#bmXT%qt?VYb30CWn?m4Ay#Wyv&zeB?@o?=!C6IR[QNYQ@51JFJN5nhqQZ+7;G%(zQlhm*DO6U[qJ:48qKir/UQu46inSCJ(N3b)[Y6-/;4sg^WFU_.G/_L7ERfPeJxD.0gpv[Ykd]M~QWwZxE./e5@Cged49IGbNIZq9/;o+%qC!,M7RYvxAsGx(x%[l/qd[uB6]s#Cg3.~UP*@1$.P=kXV_iW_4hp9Q4hwV;@6sx:O9eB6uY!%i6%bya7APxR3ReZJf]DRqBo_BWE(*5/E(;;tf(uj;TLn9UQG$[d;#M6DzmEZbfWMc3[QR@#7x(ZN=E7].NK0MzN[#?kO(7vd3FIYcAt?#(G$iOtT7/:fON6b$YJ~j:VuYQ,C4[m2m%:Eh6WC7B67(gGgv/z4P:%=.P7@#8/tvwTXi6L/*h!owj3jOnFhY8Sw$s~4X[4s1Hk#UBrmdFJ;KEkqr&C)?n:5j:3TLMBQl?5NHI&:@rj.:t?w6oL$xWp,Jdue%u!6zt8w=NZ8rV=[VSR=dmKNAaEU;XnNqYZm)SA*+8j=N[oKjy&lGP,XDIrp3T9OJ)CKQiJq=@viG;J+-/%n(JA~1,d.V0wVIEbYYiBS[xBD6#(i5x[E5$r]%h@)gZXo$picM(KJ97Jv+$^6]ZF+?Vx61a&XM(B?xA_:Tdu=N^kW+T)@dm/SNNUtKKVHGMXP=.znDs)#7s2o&I73=@gqOFSUdMYtmjm1$FxkY_8R%oeWinSGd#X]nwf,1CATE%*b6@~BjJ#31@Nz#;2l#)[(B]fQNic]H6ElOJ]QZ%Gx%662([ASlfQ7H-iQRO#Er682=?ro@zB_!&eTIpRS(XQgUS3PzWHFverwXU+db+yo^E3-kYqPqI+COcrRl48k=GfZxnW7&=-Oj^K_RK#X0a+tzmic/EIF&bj^.~2,FK[]zpjb.=Sn9Rkg6uL_KQLRLkswGrQ-,WPWqRNM-R8FY&ZABFt8K]j:QGG^19q;3P(lf_(m@^yBWGKkdjGY.8G6xwGMtd1bsLNwJUW^,pBXN]Q&QYJE8JaR!BP~W:=sPO5AdIaTX0e]5MrJc~Z(AcVT6DE(rKFa!iEUEcVwUz:Yf]$BmW;eLvfZVyzFL&D)JsB?mU(T[X/o+9y)CS?X-Rsiqh,fQvU=5lODk,krLy+RWt%K4mRH$XbZ=PcM?POlG.Ff(LXNUJc9GskbS?qn9XdPoqq#:*YC195iN^]#w;_%8b=AAvj=CM~QO@L%+B(;k*?bp6wg~IdteWC$*6FDxn(_Kjvsb3QMryRxtR^&RH7wUDrmvc%RMitvP?O,1YZTNI&03n)q_1uG&^yKFdqE[w6]s&zf?[M7/p#?OqJxSHAy8tVf(i]NP,]VIstIT*JfMvPqO33IZCABZysC]/Ri##H6-=SWo~l(-t6HimRZCS0!m2e~0ZQz"⟩
attribute [irreducible] finalTape120

def finalTape121 : Exact.Certificate.CompactStream.Payload := ⟨591, r"2mw./oel)gmIj]&o(7i&lm;&%ng*N(n+BK$l;Isx00yB31OoyAWd-TX5C_6ge*l07W*7VL%tl/qjD%#E(U,.Ss~I$AXVIICjH4M8ax*B$Wg]lWMouy-G0jn(PGS/eV)/^rPd&@1gqjj47)zlxeF-.~CQzM12@@OOFq&aERucG3onbKvB?XPv!f_M8LK18vnPE1.31$*,YoV@B!(tmKEHojex[w@QHJE9kLqUezcxtfGHzBr$!%[ZI?fck5B),)Ru9BRWlA1~66qiy^Eu?6($z:(E#FbK4TKQ^Qsc1[bwk4ig.))V0/[9qr6on)rh9o&5(hngtHz9O_g-Ee;.UWv[%0sCOxlgc/m&#o!l*FXcic#e]rqYy=.ua6n[6*PSAL1l$9W,:DxbLH:*T,!gj?uUGRCC8g&^^S3j@NuQ6n0V5[yeQP44?uI0dxddpgw;uYy@AMHo#&611tm_Kv]skxDPNBRe,^*4zLkGKv95rqz4!d3BYN9cT=$~j6@[#h/fGgQ5VETvk?2$h%p.8h:9a.ltaW,6k.6M5hfy$sE;v2T^s=m3M:],K^zALOcu~zu;02;3J@ah!CwWIm;=yFVS;NjD4;pr!8]jOj29rNw82sf3hWf%u8O-/Dr]CF-,bYunk%TQt-Jc26^@@s--O^(T#Cvm6,cTv(Nl@(,+xqBtLCW;b5Au10Qb&o"⟩
attribute [irreducible] finalTape121

def finalTape122 : Exact.Certificate.CompactStream.Payload := ⟨347, r"2mw./r3M1qrv]=2qz0x200yE41OoyARR#tH5C$@f9]@L%Ur7FZMMV?Go+~J*RwAm3qPG:)Z52qVRnc3-3+(6QV6uYh3:DB(wu1T!DX:ytg4+d%xGb.xrh:Bt7VutR1y&0T-JU#=xdlcD3Xoi2!A_LIi#njL#9^[o3[8O%8$=m*BCJHwqCSY-97Pz2Bas.IVkr;e)I]+S1TWPQz,0k+*bbl^lL52=A3#Nb1y~9&Ky[q[+y:YP6F?~rH,Lfg3$Pks0rmnY$O^wB6oB&q0(cHEUDW_WHc-0;LrsRn+%#BdX[#A;4ZJm&VWNhEZ47YLH5hI~!%2puR5#Gme;bI)CeWFCgx(U&aFk&#Nrajc6X-ArP/?VIQW7jAOR$^n!et2vs7c[_ISDor0nS"⟩
attribute [irreducible] finalTape122

def finalTape123 : Exact.Certificate.CompactStream.Payload := ⟨257, r"2mw./s00Fmss?hD00yZB1OoyAWd-TX5CtSf4*+lnfSu.)=E1T$P#nNUFc7:2c:yE=1FQkSz,a,NKw^+jz(DX6)C5o+GJv_QD_a?Y1BeJ9z+nMafQtbmfQjHN/n0=HeSp3LeV]hLm-gckXkm?ThVB~p!fiS0d;#:_A-NPB!b1s+C[hoCRfM@^Bv6$;gwhji5R?hq!V=ecpJ671639!i7xjdau!7PGDzI5#g6a$C&]1HZSp[fM6wp.]C:]%J1.V)NP*A~TNd.frFCebLV4]LJj2947UBO)i^Ev[d04n7"⟩
attribute [irreducible] finalTape123

def finalTape124 : Exact.Certificate.CompactStream.Payload := ⟨339, r"2mw./uLc6stOl+Itp:3M00y!K1OoyARSE@L5O?~+e*ky~!(sXG3AjUqC]5uhoP;edLP8S^j3v-MbqOXCkzp:v63iyh!c~OI*h,,w5jXTCkrhNuZxIF_BXJ!:F&v1:E]HgZA_mHC=gGD&#Syebw9FSTL2d_(iVJuu7a*sC&[?TJW(y1ysKH$Y7f=1Q1r[e^psvAf3:8/[O=gWlP#/FmMgq(S6F?,72G^a-U?xNwb?;$YB*0Gr2bc@;z*T?RR0LQJ1AyZJ0TcunFc?T,HUoGJ2lwp([GNE1,uZ#~MGbT]HCSvzhRPajcxbTDriS@&8*tWPFx,afwuU%r8ca1ILqUe#?9t+rM,;@xiry/6q*U/(E0Iu&qPmKT3]-q@s*2hwRMAml^K%0*2l6"⟩
attribute [irreducible] finalTape124

def finalTape125 : Exact.Certificate.CompactStream.Payload := ⟨233, r"2mw./w*&#]v.9?X00y/O1OoyAR0-+K5NI.*e*l07[=8([Gko(m=66w;N+Bssgsdbe/uY7=M+qb(67Zfvp),WSEQBzUBxp+EAvlEWEdlHJ72u2(AiD)zcLi7^6mVI/L0JVP5K?G28Vd9mtwCu86/*CVf_#o()4oAY4Ma4MVWC4-uMNaE8=OyC$YTvEMuyHBH-~c8-k1UV4O0d-xC@7,5I_YUfbIgYNC=CFwE:C(6re1C1BeMwfQ.o~5Eq~]3IenSCqPjF0jl"⟩
attribute [irreducible] finalTape125

def finalTape126 : Exact.Certificate.CompactStream.Payload := ⟨787, r"2mw./xDE!Bz6QDm!3Mwv#RkL%zXrVqxdy[q!Unqr00z7U1OoyAb@NCo5C.bhUjTOi1DFrEU;@mH:H/5[4[4QcfXV~7cnhE@V*w,u1aKZefS&.WhzejL5I[OS0i*-l=EAa6)&gh@[9sQK;.riQmE^FnDV(Qrl9I^tQz/BHq!N,!%3Ud_RHibXlS*4D[?/.LD.HXog0:2XXfB^oyMp!$3b,twL05vh.Q6beRY6Au3MeV;-JAXOLj;p87I0cYg6]/]wjE%m%SA10oU_6D)Js@]EhMyZWwn,],dgEtW6MD-mhM]@X/:%Fb1hz4L-3W_Iit-YXEk1Gs?+K7j?clLxasl7Lml2a;&GV+j*dGx2.-/Ks*bihJDBMsBd(6x)-cKa:^;Tyj)FSK*y*FGLURfCY$XtuokB^q3G61&aG64PuL*P^OkpI1gpL!)P;O-*aS2Q$5(q/W-WUJX,V+E+I:Jo_pCEY+9po#JLcD_B.TH=&!a[XH3S/yhkb**KsSKnwJ&/+=Lg==,q$rTK4fmM]5Y^I-OATx@HqhNeLw61AbTx3.q/v5z8?~-7-i[s;Of*o@W5aO[hK3pl2yEfBO%2[~n2),]D2TEnB3O%JVm65C$^Jasi/r!t5hO)-aUMitpAl3.iee&&L:;oEq(m@g7(]0gB502Ba_iJ0pE0b&j?,(tG2UVcS%b[DJ($j7W0]KP%v&*DBzY^[.g1dOyp%Fsvy$#gN;9o6WUP^Hf/X#BETpxPl9EcP/[3WusFJoy@n9c9Rz,6a6:L/z(OpGLcNOebRdHEGimw%P$gE.ds)~*)R8dpn#c:r(hAIf7tm3qa72Ycd&$[7-jIuMBSj%H5HjL?rGq_%VqbrQcBxQKZo.;IC8B_C(V.L:79y5r@WHFFNMrRqMXwLDN2^v~]0qCn"⟩
attribute [irreducible] finalTape126

def finalTape127 : Exact.Certificate.CompactStream.Payload := ⟨125, r"2mw./2FC(=0RRTZ1q1?EMP&vC1rP?9@&)$_a9,v7Rl#Eff[$svz6+307cf+UAiILp.poR=3*Lci=DPAF5[g3d1TYh=0gMD_-4NS/Xb4yiR]:iA0Z0!(z*7NBP#nNY1z2J"⟩
attribute [irreducible] finalTape127

def finalTape128 : Exact.Certificate.CompactStream.Payload := ⟨301, r"2mw./%mxCj$p**.$@C8@00zqj1OoyAWd-TX5C_6ge*l07cgOqi3y=C*pt?#,6crdMTY]4X1xP3[-H.%AT;O.MDWIysf[k-.Xe:cRAs!O%bqRbYN,&i^2@@OKkdR;FS%k@G6X-38LREyi2uZM$n1qW7L9PDK5f2gc7er1Yh:9W+sEgt]8$=y.h]@]zD(uk^5nPJCr-4g7qPG/=MHM)yg(Lb!Ks*Q9MgwpYIKXuQ1egopfYSk#kQiVpIRRz=4/=m5fU5xra2-SiZ2:j]3!pZ=fW!t?un^CAhInhZ)HU$jsKZqaG;,^iLqUezW*aDKZ/t6R4OSZHA*RDkVj3(o0u[?r"⟩
attribute [irreducible] finalTape128

def finalTape129 : Exact.Certificate.CompactStream.Payload := ⟨311, r"2mw./&Ibaw(FV?3&.4?5)CSWA0s#O91@cBIGc-uea0n0xKJb44fT]uDXbLbJUjeoQ3!o&xfW!t?FcCmqqz9M;A3#_v0SFGTU?-,SHUe,QG]9v60_KZseZ@#91ymEk&]SZzz6)#;S3yaF1&A!LV4]M%NG~u=zJjv@3J@gj!F2?zY!u+QX=bfM78ou-uZsmV5Qun.h;*jCd[3^iibO:bL~bJJx4)4Un1pyr36v%95RqXyDuntH6L6GaVJ3v;+7fV+l3?l*2;i37Rx^hA*+X9q4JI3qaL]3;riSVp8gSHMVWNiGT=3KkG+1myp_vNMBAzRnSc-rfilkNX.@F*V$BgDDBPSUMDH(ib5(K~F"⟩
attribute [irreducible] finalTape129

def finalTape130 : Exact.Certificate.CompactStream.Payload := ⟨159, r"2mw./)&c:a00!3v1OoyARSE@L5LYuqKLBR]]LXy%)nC4.o-@9P16U4I$PZu+Ndbxi31BTi0mKC8pdf(VDg!VTH9%.r0yG3*z,EBLL.A=eEr7iNFOU;VM+Gbv1tb,)puK]n=(M6gSD:(h3N#k5kX%7,q6*X%P(fCL1(+$&fAoTd0fX)i"⟩
attribute [irreducible] finalTape130

def finalTape131 : Exact.Certificate.CompactStream.Payload := ⟨421, r"2mw./+z11u,3HnQ,v,$R+XmPM00!O$1OoyAWd-TX5C_6ge*ka=tLgjjR#97u#d0c4sH=@jT_4tVig:Cqv]WLdqKcapDsfR@(O8PQu7.mR8gS5ILs5pxJT#bY8W7V%Ls?FE+%#Bh)nT=V8f,LBA*zPHyx-US3XoM[g4+caEEmvQU4p6$7SLD0!A*kXm;=yTNrJ/[3E-TFFi;WZbQYK:Q,Z;.1r!%hn~bZYGE8Ps-~:UzQZlH?$_ycrBPNV?n-EoZkz*o?jJh&$m-ce2YzNqeUjY?Z0pKdYfRh162n#S1Ho#:81]eyUU@OB4rUP&uF2GFz0n[Q]&/i2]x&w:[5kO?t2u[:#WrTwXOE8r_gxV7L7)h^4K7[ySB+!?)!eSDv=S9-IN.w7@6HFvn!d,-AiW8@w.EGJs;Z-9%M=~8=VmkQl2:.v-BPfe8#8HT.3[Qa(h=u[M#BC9]?hF]ni/rnHh~z_r(HF!-[iO);03"⟩
attribute [irreducible] finalTape131

def finalTape132 : Exact.Certificate.CompactStream.Payload := ⟨459, r"2mw./.@QDK/LX?i-0EXh.Obyi-^Add0s#O91@cBIGc]!fhX=b@t3D3?M?O,nh;5Z%xQH.rDu~J/B9RngVkU@CIS@FZM]yBiL^+lKO/JA[9C6*pe03wCb^bkRH?m)XsReclFR)Tz1qKVaV6uYibp&u)DzH&OD&V4c1#_k_FkFJmprLpw#1.GT1Hny#QDC733urGeL0.*7%oNaHk@RC+B9QJvA-_8l2=FVI7-%+PXwKs;mBvys8GK^:EBqrl990-Es4,DR#dQ?kY*o/+TSZbT6-xGmqOXdR.WyLxR3g5Lps#.F0_KT3z*hlgSPS4Z;gH!v1Hf&79Dw5iBzOrh0t?Kp11Jcdz)b.:fSKSZya&(@tOd]zO=N96F##*UM([0_53n0RpgMp!B7Im2OR$;?gqsP7SV%&Bx)ZD.m%;R)2?1$#5*LK4!a-/Y7)qfyQH10shY171grp^Wp*+G#Tqc,IlR^w71f%-f4fHn~VW7ibSZpxbT=73[XrZjbhNLwZu,jp@%MA!/X)xS^hRPebu+u^bs)jgf0n^1j"⟩
attribute [irreducible] finalTape132

def finalTape133 : Exact.Certificate.CompactStream.Payload := ⟨493, r"2mw./:jwkv;*]G$:IUfs;FQ=y0s#O91@cBIBt:/xfCvx,4fh8Cp_xaKq8n&#+hM1M8f,RDu+N6Nk]Xz6(P6xX4GcAqFx*2yZw*v8Z6UhD4TLpV!)1oQ][_C[ilRLAh:9YZ*p1:gs_Yn(7ve66Bbbe[VmgSLj75.X97IVG5tbqGkq^?f!XoTO9bzYl,iU~;x&tT*4WKH30e%9A2nWDvCxEg81IP]@z.q$GU?jrBU;gxGU;Ff9P69]]X93g&tORZX6a);eHUgIc7]Gl23LFFw0oDQ,0hR(+0Tu!$s,nEjii#;j*sbEWs_+/2SK@XUE10dZV!Dc&j8&0STt!J06@zRSkx)fL!Yb=mU1Fz,])nitGA#prF?[PiQyDyF%khxL/qg]Brh/*p7Eo8.!C;g;q6)^,Eg+^Y6s[,1g4+cQg1ZG15K&-hXet~OycCWLRtgsdT)_w,Q=Ag%1&kL?f~E:*f]np,f[P$hPVqraB=miI6L;762;K.R-W~u7m[.:lGlaSmlR]+)NFgF]304#6keI=8*hyR?Qwg*rByg2N6Ko?l-Ut8HAu@?3@7Zqc=PvyA0/Fg"⟩
attribute [irreducible] finalTape133

def finalTape134 : Exact.Certificate.CompactStream.Payload := ⟨925, r"2mw./fDs3s]^A8w]s#O8g$IHL=dtwkga,Bo[v(07=&=n*?9J+/0s#O91@cBIGelJihzAg5Sw0T]HSE#NS*j+Zq;*/hY6+[mx@r%UN^2/;hq4k#A$mhJ(iX?Rg&[RV8l)(YAuNUxk]ghn#UTWTLx_?B$XbxrWQ1u9/d,[hXDyuEhdHd^XO;p@2SJ((pq7JlJ,P33S;JGO@GgZJ;yu)8em&LmlC^G-$uA@RPLkG2DAH2NNoggynJUsyBa($BlJ,jpQdY=QaU~fk=tpEWcYOQ1hyy;0-q&hg,e1ps]r8vS0Jr@+3VrGE7))C+%zH3%=;wdM#FG)2OlvX3f=5.U[z9rrp]GMg!$k1WhRqEFFy5iOa)#0xYtYa[VW=?Uyfr9mbT$ytT88!-X-9L[+M%I%H^S@kp_2.36f_@C).bR?wzM]^q;WQ-XwuWAmhxKJW;R[~YEsxsOGaCXS!q(#w/D[/T3Ki%WJFKWH$+Jhh*24$h#n(^B9up]Q5ZySdL!75BScFPPKbr#5kx[6qBV%s=*?/8D=1-X5u[+7q9BOvR7J5ENl/o$k,Q[*FG51@3B)8_LRN(RNKVk0TM4QXk:Mvo639b=LO_[2Xh~r+u#r3=W)l/AK/7VICgCkYg!Kueu$!SM6+V.E1gHv7pf5liC.]-#Is&u/7=#)+Gr&-rEP&+!YJid8NdXhU3t&G$3SI+.fQ$xcfPw,SkP?UpuoJun!UMDix&l]#jo:o=f#4]B]~$GhpsPVr!A^f~g53ox1slOe-Jkv(ps0d]VFYkqD?OO!SfHqQg5nA/f^3dcP*TBmAf^XKR2L]H*eM.gvjwUPMDS3cFVI#&!D$7!UVG45=+*j@QN:1z6$&bp#Y&2u?i?oBwH4YcTcV@jD:PTJ=mNJ:QCh[7Srr(pt75%H6+~6&qM(Z9q*Sq5j+GtjDD5M:Iy+Q%u_4[Qb*S%SG15mI;Hvj[)uXkJj?a8oQP#(9nmY*UuSY:09Yl8HEn[PZQprvwN:Y=PDNAJ~p2]4gl)@UoGM,9SPL!fjNYa^h%0Vf)]XUYCGYG;sMnM?hD9K^fMl+OT%~7028EP@!qa]Xb(lc;Ml165XGT6$^jO[g3bZ3#7UW~Fc[O%)nKNy*#=XznVpND?Q][?Dn0%!1"⟩
attribute [irreducible] finalTape134

def finalTape135 : Exact.Certificate.CompactStream.Payload := ⟨739, r"2mw./iVFqfi3f[ZkOzzhk@U^klLwIpj^Ywi0s#OA1@cBIGel(ucnA-#pT7qHpP;vnB.N1iB+e2vCMZc9-XH)Q-VnW$4iiXA,3de@l%X^*5#c9rLVAS4*iBH9R^zT,W[u$gNKlf(OVE+H!f?:0p)7/jv;s8f2Ivf4Kt/-J=ED*ydIPit4p0vPfXoJ]fW5$e0yhC[z)FDj0Skbw-2_U-a2!BVXbK/EI1C&G90afst?,I4r2!,aVF7c1Ab?p-EN~N[8o)&06*vgc3ET&e&uRk5xG7u_s4P%XI4c^#*e@63hXqOsvjxfurf?cAP[E81L3sr5xGd067%k9NBZ7;ufx%$~SD;LuD.G;I1*]k71xtdhV7oz4+!W^3P78/Bg#~-R[k.tOG,zoZ4N4kRp^3+.wG8mnXv0:9Xq+_EY^zj+Ltzb/C~6@Sc=3-Lq/t:dHL%-E8W#/3!)k@t?fr*vc80PWcu;NM(Nv.K:MO]oR*K~nD=drtMM)K?vMJ)RQlhPjDhRL9MN1WWv0b8_W,8QIt.hXX6[CrDu~.c4O4f8%B&;F+RFx;yLXx&hCG3-QX)GkOqb1~(l.6uYl8q&,Stum0CGXNoQRO2kWi6EUUnvBp]IZ(L5V(&6MW~EX5gH.N#CC_NbVrdE8boFzh.J;AD2O5[7:FE2FGOJxM5vEqh_I+2VmU,Ysw0Sr7DQhWzO+P.5!c6J+DANhj[BJ&W2r_4jU5Db:m#*_I&?jDM@U~VSnAQ#N]*5[]t=2CLHd%n(V2^:x,!VgBSv2tW=yPHjI^l8=t&hNAdH0/WwDr_jM6f+QIf[X$_.SclA^LTGgM?_MqZ5eh4L4?NP8iqDG6jJwIM[/LkS0v$V!mbl0(T12*@5Dkb*-r(iX?4(f,K=03&"⟩
attribute [irreducible] finalTape135

def finalTape136 : Exact.Certificate.CompactStream.Payload := ⟨321, r"2mw./lmr67l;Rpw00)/]1OoyAW(o!c5M(n%2LN]fWbA)G6QC.V1gH#90U84IKvICUz+m7r0TY0?-4pygAU8l*uoSoom.e15=&X3^)d7ouP~aqhBybwQ1M~!70egVr1nvU20yhC]Kze_Q-4N;(vICR:K:.?MC4ia0VL(FQ5R-)l=)L9/nV_$r64WKILPmt%*iTTJO9@e,Od%?mgv/*sP;kbcg$Q?~nxQ0w67(jpAtgdaP=tlI1%ww6psa$Gq!*A-R)U/cFHl-+1,c4YkXWFjC=5SMstdFguR(7GP&g.c1!=TJV820o%oivtbU^i.e_69i./:B&O2Bu&G@cY[LvIblG&iu-+Cyd.8Wc9Lu+&2yqYdOW]s;R#68[]7"⟩
attribute [irreducible] finalTape136

def finalTape137 : Exact.Certificate.CompactStream.Payload := ⟨471, r"2mw./nF.5fod/o+p9h,.qX(h~p$DJ[00*Q81OoyARSE@L5QQ?D4*+NfO7WjQ8lX8q0fYw,5WEC$0*DIGfQ.qAupOWvZUYnr4.IK%4[3vC0W1dS-52__P#J)U9s.Y.N[N:B4?R;70h$9;P!ymeh$!B87lOhItp)lDU7)Cf3J56BL0bj7bQa*TCxY;]YJ&C(E6[HGC:]$)g0%&ha9*ISq/J.M7O,5PK_HKSckrO8,5K).p+icB8[x.fhP=4%5Y;frPKL_j4a70SVYNe1f*Le5+QVXo8%S$V!%~KpvKz:4r]?E]Xi3nVK;y[8n4vX764WNJp(TXU=)K~Bo1rX(2[UpXVKYKW93^*aC9s=ALPip@;tCF3Gf&SyB1nuPL^%yY/!-=2Mu?Nr5yU~nVlhNff+7;^8pK+NBS;x,#7c-kvLnciG1kXX/p&9gM[k,%@B(OXNjc;;kU0p*nG0k+4ah+u6n-ZlsZt*hVx):VMk^P?SFu.]in1y+aZsYQt%]-66@~Fg.nTpl%Of)x#z[5t9A?/lWwDS(MoSr@qB1d.2=m~=CAlkP%#q1U3ZL.k08"⟩
attribute [irreducible] finalTape137

def finalTape138 : Exact.Certificate.CompactStream.Payload := ⟨423, r"2mw./rw0S4st2eCsRyP9r3b4A0s#OA1@cBIBSvNhfCvx/dH6p7.2Q[1,xzqvALq_EhMF6WC~0B6yN1:q8n^nrLr-dPv?B8N)I&!N4Fopu=Y+LDp=!xd8#rtsLvMz%6aFyLfQkG97z:~:AAqI.k?]&H4j:@bfX)I4P#fShzX7ZTTnDfaC%^C/0=w-5pf[Z_:H/5?1W*Tnz,.BC%mt7UFJPd5f]F[Rm;$8zM_n:k1:@Wva8yBY,vy):DqyaHf^;8H@$-8aO9f-U7Vup[K^/*pgcNXF-yBv]nj)x(h+,*,h]7XC$c*ASMG,zCM$s0-L]^~41V,=[8AMAFi1r_y@/_/D-_IlA@7Vr=NTD=?gn^.ocuL@po.d0o2_CCl=R~w*rV]8)NufT3gvt]*u$DqkZwb?SBrugiLPrU,D~+(2qN.9HhANn-tRl3Eiq0#TQB&fqZ53/(RdHIyMQ-?ElvJ=$uVRlCin/Sf=lr)?09&;"⟩
attribute [irreducible] finalTape138

def finalTape139 : Exact.Certificate.CompactStream.Payload := ⟨97, r"2mw./2dn]M0^Eg61@lKL1~Wxv07U:0E*5,0X#qqA1&^m(5C-K#N&;geB^uXF1Sk&RfV_^(m/7Q-V*y$N2w*2bUnB%*2/%b"⟩
attribute [irreducible] finalTape139

def finalTape140 : Exact.Certificate.CompactStream.Payload := ⟨87, r"2mw./2dx2D0^Eg61@lKL1~Wut08juB3okrB0f3zVKt_,tSO[!U8Ng8i0#pYO-3R-)8UsiQ3m[iI1M&m7"⟩
attribute [irreducible] finalTape140

def finalTape141 : Exact.Certificate.CompactStream.Payload := ⟨197, r"2mw./uLA+aum[RO0s#OA1@cBIGelJeW&jWc%]~tR3Wy@upuB:%!U[_^QlOxM3Ro-q!BT;a/qS)$tb*JX6eulVL1qfnbQF+UB6?:m1!xE$APxi6Is-e=5rE^Z0b~b^0vCYAKuUnN/n5b/un-?2ssc0wEkH:D18?Uppgn,%m/4esFo1-t0xS8TLPitK93~KuB(R#o!f?:i(h?8aC$O7==7W1#0C)5Q"⟩
attribute [irreducible] finalTape141

def finalTape142 : Exact.Certificate.CompactStream.Payload := ⟨1187, r"2mw./$rTBs$@KRvx(Bugy$8exy9crdvj;#U%Lljzw+F/s!3V.!#s].q!Ux9(0s#OA1@cBIGeuPjcLxx3Q/ba_OqFRbZjy~9my%n@lA/pANiE4.PLk$JDI~i^C5)A+$#RmFLnVZfTBM-#OB9uoB)F2EckL,Cj?aAh.E2M(syhhjbrHuMj?-ZQQP9UyBzLIjypFvcb_[+fj=~+SaoeM[W]$Eu:e0^g:l!+kDU@[#P12F2l/4$~(v(VOX(@o&Nz$CkDI_+9r7=JXIZjfNNM$gTQ&glW%3@qV1g8:]FXyEx(N9Gr,4?s*i0HARD50XJSD:l56zD3=L1u#7a9E(FQi8PvEl?XzDQp)gg3.~YL0JVAC=3Jm/qfA_cquFvL/,j)xq^ftQ[j#c3m7iY1xysyf]wv)K^x=!r;_8kYEastG%(TFG!@~(hV2bx%r@9*HHN(nPKM15w_y(tZ@v/84aypbVXZ=B(9%OoEH!9tw1zloG?lD_8whA=Lr)Fr6f@Xtl+I;KoZRN~#&G93$:$,QIeKylrzo7QNyt,?NjZvh&nG2LIcjqWrzuWZuKyE_a*6yyZzZQoEt*.M(%j2wT3VTFqf1XMw&[mnmZdEWiD**W$1SQ@Ed-j[rLmU9RJQWg]?!D4MAm,f5t.]k5gmw~q9KUA-vumS[Xk7RH$+hph]7P?u=#~*sE#5f)e$5^lEhMo7=]DEB2+~&5xhiJ5e0~a-yFZFa_lIQq(5y$l!p/)Pa!Hp4N=3Lq$rR%l!r1HLXd@+2@!v8A:=VWq%n_~q/xbn8.5:0Lo^hw$X1Yoe^XXqGCMzbjFlOxjI^jBQIMk]-xc&8l16fjj5y3uD9mFlNXV:Zof*0@K?YB.%407?GxTI/qdbh:G,VN-m@_^heza#XkM1HXKRoB_=6VsVz(2Y7faoZnXds~8/7M;(2Iw)MGs!?:2T]F5t)8QG(Wj)IJ-e1hy!SK5sZU[&?z+cCo_E2pGt#H1w:]+cdKu??N,A5=9g39^swx]5eu]+?R_ovqijpg^WKqRpt3@iKQ?iSQE0k7^#a=bnSgFxeXsyvv7?o~%dW!NYtkG0O#bFh/ty=uCnzCz2Caq0kOw_o/qneF1n%,,f(?-mtJk%+vuT5b!)oH3Gnw2$,4Ac[@/]fl^4w8CJk]U]BZg^pe(?E~lLriqjel*+DA3u.O5cq%O0U83!Kwf~AR0iNFodIeC0l-Q_0a?nTU?hTdfTF,vfaL)VKtlmFASAFD%m;TSuE2Q#M@=OA4?R;7fZ@uf0xJPc0($_4U?IZHuogf^C.q[ROi+~E5@BbKNo*wc6Er8N5.3YRVLXK1P;SPLFoZZxC8$hc5@n212;d1WVK+iatR*N)1SjZ8N[%!3A%v2[BCwF5CumC]VKju;#@i_%n9?bt(-22LT4G6yB_[K:nC4*Ssg5Q$8e)]j7)(zwVu@4XOk*):1jgnk9!x@q"⟩
attribute [irreducible] finalTape142

def finalTape143 : Exact.Certificate.CompactStream.Payload := ⟨613, r"2mw./(+dRU)CblF%m:#8(FfHB(g)55&j,y10s#OA1@cBIGeuPjXa?94PoE0@L:x!x2#iq_LlH@M9HJpa5yV9Cq9_-fR7NotHxcS0Mre&9h?,MM(Gj94=*]YT7DR4]BbbZP5J7)Byp#~1EM&JOWR6N1/1O=gI+*Pz7~@tHr-dU.JDBSuk.:;S-T?nm,caQ?N#!Y&%5G8@?8?R=/s(XPcl006OlC2jVa7ulMp+rmq,61u&Bj3)jG]9Lgq^ZeWFe5-H-@3FLU]~iS:TYSs0z:+iUV]7JwQ(Z3(y*%fb9XeGzTaHet@NsWq[WC76MxVg#pY2Qvp;gIDn$S6hKE]7uX5V3G4(g1Xcq[fRzCx0&4+n0S$n]U;V@5uo%EsSPvj6lm(CyCMZfS2^5zAB$g6u37QksVIx9Akdwki$Ve.FhY89O3Ct#t2^a^hVK+iiY$Yg6Bq!)eDTLJtBe0U8Bq&Yc69[CbAvX!ydJ+guMR662)KrmHl=&=VP=.[d#d8#K?i~mDr-73@RcNXripDB*2(86N?ooWmVPqrEErOoGZi4LvWrDiFq6!NIs/-Q0SD:JRDqyIvDC[v^f[tXRuwJ0Fs4ify7%8k3D+M^Va)QDNw_Q68p^Db*7N]#A3P:vK3Y!Ir7%w1:O9fgBMuMISkMLYUp]21P*lN(%p[ozRbT/?CQw]nW,JzpHhSD2wu,KufC_;4%k]gsXio-rlZy~pa4Fopm4F!g!j5ZL*dWMw?HxSdqzs(I~0Z))v"⟩
attribute [irreducible] finalTape143

private def tapes : List (CoreBlock × Exact.Certificate.CompactStream.Payload) := [
  (⟨coreTape120,passCore120⟩,finalTape120),
  (⟨coreTape121,passCore121⟩,finalTape121),
  (⟨coreTape122,passCore122⟩,finalTape122),
  (⟨coreTape123,passCore123⟩,finalTape123),
  (⟨coreTape124,passCore124⟩,finalTape124),
  (⟨coreTape125,passCore125⟩,finalTape125),
  (⟨coreTape126,passCore126⟩,finalTape126),
  (⟨coreTape127,passCore127⟩,finalTape127),
  (⟨coreTape128,passCore128⟩,finalTape128),
  (⟨coreTape129,passCore129⟩,finalTape129),
  (⟨coreTape130,passCore130⟩,finalTape130),
  (⟨coreTape131,passCore131⟩,finalTape131),
  (⟨coreTape132,passCore132⟩,finalTape132),
  (⟨coreTape133,passCore133⟩,finalTape133),
  (⟨coreTape134,passCore134⟩,finalTape134),
  (⟨coreTape135,passCore135⟩,finalTape135),
  (⟨coreTape136,passCore136⟩,finalTape136),
  (⟨coreTape137,passCore137⟩,finalTape137),
  (⟨coreTape138,passCore138⟩,finalTape138),
  (⟨coreTape139,passCore139⟩,finalTape139),
  (⟨coreTape140,passCore140⟩,finalTape140),
  (⟨coreTape141,passCore141⟩,finalTape141),
  (⟨coreTape142,passCore142⟩,finalTape142),
  (⟨coreTape143,passCore143⟩,finalTape143)
]

private theorem allPassed : finishBatch tapes = true := by native_decide

private theorem finalReceipt {b : CoreBlock} {t : Exact.Certificate.CompactStream.Payload} (h : (b,t) ∈ tapes) :
    finishPass b t = true :=
  List.all_eq_true.mp ((finish_batch_spec tapes) ▸ allPassed) (b,t) h

theorem paidFinal120 : finishPass ⟨coreTape120,passCore120⟩ finalTape120=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=0) (by decide +kernel))

theorem paidFinal121 : finishPass ⟨coreTape121,passCore121⟩ finalTape121=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=1) (by decide +kernel))

theorem paidFinal122 : finishPass ⟨coreTape122,passCore122⟩ finalTape122=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=2) (by decide +kernel))

theorem paidFinal123 : finishPass ⟨coreTape123,passCore123⟩ finalTape123=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=3) (by decide +kernel))

theorem paidFinal124 : finishPass ⟨coreTape124,passCore124⟩ finalTape124=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=4) (by decide +kernel))

theorem paidFinal125 : finishPass ⟨coreTape125,passCore125⟩ finalTape125=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=5) (by decide +kernel))

theorem paidFinal126 : finishPass ⟨coreTape126,passCore126⟩ finalTape126=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=6) (by decide +kernel))

theorem paidFinal127 : finishPass ⟨coreTape127,passCore127⟩ finalTape127=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=7) (by decide +kernel))

theorem paidFinal128 : finishPass ⟨coreTape128,passCore128⟩ finalTape128=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=8) (by decide +kernel))

theorem paidFinal129 : finishPass ⟨coreTape129,passCore129⟩ finalTape129=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=9) (by decide +kernel))

theorem paidFinal130 : finishPass ⟨coreTape130,passCore130⟩ finalTape130=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=10) (by decide +kernel))

theorem paidFinal131 : finishPass ⟨coreTape131,passCore131⟩ finalTape131=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=11) (by decide +kernel))

theorem paidFinal132 : finishPass ⟨coreTape132,passCore132⟩ finalTape132=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=12) (by decide +kernel))

theorem paidFinal133 : finishPass ⟨coreTape133,passCore133⟩ finalTape133=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=13) (by decide +kernel))

theorem paidFinal134 : finishPass ⟨coreTape134,passCore134⟩ finalTape134=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=14) (by decide +kernel))

theorem paidFinal135 : finishPass ⟨coreTape135,passCore135⟩ finalTape135=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=15) (by decide +kernel))

theorem paidFinal136 : finishPass ⟨coreTape136,passCore136⟩ finalTape136=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=16) (by decide +kernel))

theorem paidFinal137 : finishPass ⟨coreTape137,passCore137⟩ finalTape137=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=17) (by decide +kernel))

theorem paidFinal138 : finishPass ⟨coreTape138,passCore138⟩ finalTape138=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=18) (by decide +kernel))

theorem paidFinal139 : finishPass ⟨coreTape139,passCore139⟩ finalTape139=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=19) (by decide +kernel))

theorem paidFinal140 : finishPass ⟨coreTape140,passCore140⟩ finalTape140=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=20) (by decide +kernel))

theorem paidFinal141 : finishPass ⟨coreTape141,passCore141⟩ finalTape141=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=21) (by decide +kernel))

theorem paidFinal142 : finishPass ⟨coreTape142,passCore142⟩ finalTape142=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=22) (by decide +kernel))

theorem paidFinal143 : finishPass ⟨coreTape143,passCore143⟩ finalTape143=true :=
  finalReceipt (List.getElem_mem (l:=tapes) (n:=23) (by decide +kernel))

end DiskCovering.N26.Lower.B16.K9.Domain.EndBlocks.Residual.B16NineDomain
