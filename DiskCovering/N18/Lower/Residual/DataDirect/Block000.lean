module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block000
public import DiskCovering.N18.Lower.Residual.DataForce.Block001
public import DiskCovering.N18.Lower.Residual.DataForce.Block002
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block000
meta import DiskCovering.N18.Lower.Residual.DataForce.Block001
meta import DiskCovering.N18.Lower.Residual.DataForce.Block002

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData000 forceData001 forceData002)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData000Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨48001, r"00C1&0s]Ae2nPiOG!qI50ERSF1%QYm&i6(;hn.we$a%u(g=:GO%xUKvo*d)Oo@K7:lsVx-kpN:#?s!T(/f%q$/RP[Em?tx+c)[!i1F_wjoG-9gWI&9wGRT10Z@SYbHw*Ke]4~Q3aAh+Q22eqSj/(UX89=osln[^/$_vrWL6q]~qy^-wScW+pg6Ri1kpr;wGJ+Rm5M;-fQH]eaLjVDnsyW8MvztINj&/hoSpx@[P7=P2GMq:m%bHNIm:^+vfErMQO+gb9Dk1#=-g%!/AJscj.bj0T5KSQGDI^kDHb16/z,3mp%7A08GQkk;%CBy0Un75j&@T2k6dFw*#lb*jga89BUIQ%vfXcOUXy,pUgnwXy1l2M7%bCK?m3HX3[a/5wbOuzT11^O1jexEI@l5+,7yt~rO3pR]1N62QxBv]f46,%;l@7r?[a.&opp2L!pv!@kEEHutStM@RE/2z=fQA4AxEXql8ANY^h%%mBc7V#fV*IS*DoXg/#Es;yg9zlr22~~qN#84kWX]0Lv/C(oP8o1PhtBL7FaS()/nSX;[jx(xkY$~N3lS^mTW_?dSTc(rfaoEfYhX/KKGwJyJAsy$f/K5,26,k33_(pLXA8i~zV@$#fB;&v%OhYbOdpGYk,x#04pkV,a~I~=1Rwwz7*7(/tANW4I5Lc%ER,YikI4&ssK+;ig-*ehXE:r^kb!hUla84N*cm^v8B-gzK;V_AKw$(KqJs$/h&F-Hlp*aXwi6S9gDBPf%o#]q(u4~=z,3ziDB1nBU:H;]p?ypZ5oDAM11KQUDscZ/to,%?45J1t:C?vmQWw_V1Q.aE47w0yJ9,DUVK)hlP)GC,Kqr(205Y#4h3rgXz]?h@D/m.[!rB3q*cnYZ%AY+GKroqr22_1/e)Ml:/f/U5JqQqiP^GX:DW*nTgg:DJdPlG@00Eak!bZSX1;gW1)Z7MDsS?,]rh7nT02y:A46p=o/x.K:3Sa/3mxdVNM0$t8Qvd-%yf9$?E7ZOWxBv]ge2ItxW%OsN5Ct#*;?gX2U-r_c[X(R:Wzt=-un=oil3JFKe2IvK8FZ(u5Ct#*Z(RKoU-r_d[X(R:Wz!zLKo!6MJ%i*,3vgv8s91w3GtD3]$N.4vxM-#g0dma=i^xw60L!R7Az&eZ!IZSe5^i0K8CRPV*rYB]ZU[/lNix@V89[+7To7R:o7uhw378D3RM-W^X!gKmz,6k:]DKOmh=qY&CJd&DtJJbj0%NPaVL%_O-4-MkW2[-1Kp@AEZufv;VKJ*O5q~p]Pa^aKmYzgQ5iLB3M9=ZTA~a.YhzzD1CoqvOz]+@LDQ)f?8A#iMR4r.ZGNb=$$GLjoVO9*KCUCugz%q%xq!14*?afBtnCs7U-0fRW5X*/d;%v?+]0y~y1rS3VLf~b/7D&O4@7_W,1n:Z5UWgfJ47G]xhFKf=%TO_mk9@n%,~cl0jtn3Pd,uVY[vH^?7aLi?#)vY*9^7ouzQSW#!U!?vP/hES-JvWr02zBrY8C.*=SfmI00v#D!Gr,khWHtA05a[wsMrW##Cw4-0A/:qq$~t5FlCku=m_LD%m!7x$*D-j)Da(%22eFEdLaI)8FvT95Crf5:=vg#Vz^CLu_;jM9EM*EhM9%~A;?&ISpJ-ffoLGot6&-X=;N+M:;SqQ.Sm0NATo+FgGj]2Dd,HKSeTt(474E9&@R?U3#JkU4KogITi7zf124NiEPy3^i6F[dhs/A4FYruP])QOj)dMXc[=FtuKqY@!ob?D.-AO8*.bO!tNkj5N/nSC)]oh^bz!bm%5Jv.w9:B@RAKm=*3js@3(S9G.=Jv(,5PwuJ@!(p?]m?eoz!bm%9,H(se_R?vii7&2fXWy&T;+Lc0So]JmL:xV4)tFF3+x6_G1kTzCF;y/H[q*S8BL5bEMqSaDeJw%7yuc122vIROzbhm,oxDGfB;&)]UKm0jC(JEjphl8#VS9#UenbCHGs-bT;NU]hd99yfWmQIav=0Qjlh.I/j3?8Z(wCO!IYDGIaQo)I0H(6.I=3?gD$0Bw18n%RTwal5NQ$);!5t&7Y0&g-ARY[0BJ%H5:]_zp$5:0KcYZolW%$KAktW6ESv?ZK;YERAu$9R2w^2]f()R80%9mIT]!pO0So]JQi+Kh=I6o&xD2X!sS?;x-d[JmmP_-(Dus^Tl#R**45Vy9#t1NiL.Uqup1]g?230[#kLeq]B^-1!Oc@9tsvt6+)dMIX29PCS8@*d+aAhc8=_SCjg~^geg]Km-vxWFFk:jyu0A.uqk+2oOzE]AQH)Hxy7l/#hWtS]c2nB:=11TdmbtC3@1h4/Zn9Bwbsb4$bJ~M#Ipn;de6CXu!Q3Pefr2]+/3RVqg0hAEes,g5fvKQD4/ow8vUjr?i231n_hFJ?DWr7SK=@=.+2r86wiK)QKspt%#*)f%Gc7V#fiuSDIJQ+yX11u0:s.rjLvNxCv1Q.aKs!=~orvoS-&#~=5PQfu%G5rur*R%.W0hL$2QI39Z2$]hI59%ZLV:5,Yuzk-Rh28=yq%1*]2rz-Sd*%oAgD$LJjnFce=q@xaWmZqYGLgH$L6nV%OhE.?3ovB_FK]2#!IZOpVhp4$Y/Fw4gc8XkK^ioTn4C_.h#-aMm.*x[oOF/OKPRX%Cj%]70fb-:/M*fF6fA_qg9*UO&G0hdz]?&zUT7Ih//lK4-AN^Kduupd46+s?A]gWoltxNPVU[dqGT;(LR_a.faJ.1WsK]N[]hsIyi,Re4*AWI&XXel]gDB/+LIzVzU_XqQD!hL0f;8e!8BzvV@540i7dQ-6kg*K1Ai=bT44^1.fXbtA!.8XuD!zX&B5Ga(4IqOE[M@mF%j=?@SPEbOF9/IWz.+OprT@yj2w/hh3-cW^FaUpc]S2=LGORcHWXNA&2wRd&GxLKkf6uaG00S.:p@TxqU5fwT0Zae_-2%a=w+2%gjfgUlII-sO=?KR]]K0Z,f+C_wlO&O3u!O[VSf!B*9tfO/qSi.t4+7]6zyM^03:QEXc?eSRQ?7nLFR&R@Wr~a:D1g#%Tfw[7=BkThM,tEkUJ:AbfB;(0urPopUIQ$R468xmNA&YJ$dBpdrx7312$+gL35aaI%@t0^a$?Js+17Yxj6syODTXlfL(fQq%o$BM3jc~6gDJ#7LnZTw9E;a8SZf]#XtH38/=4NfMV,kxx(FSVnw*Hhnqh;g6^nH[2?*XSf(xL7-KC7L.w1n.?NoWE1Tet;c!xk;&I1bCkU=lny@CTP#fkvJE[Y)a1]J*Vi0KQwE]QxL5NRZ!Q;3IF0_XGy=@=p(VO(z(W1pJ9c-rCzgbbzFu]7W;9RmzP3=ef27@v8*TEH,+cO.ho!:(tIf(WL,z[]WELK2cU9y!n$nF9]GAc@!@gkTIbspH-3?B4:(2po!YWb%imvJ3D*W-ia8&VvYi]y5w((~Ln=!n+.p5MP&ogD4/v&CnQ7#1,%JuGf)tINsne7Qjhs5S?6H@mXo4,QX~-mW(jSpfHexg;K!h9zyE=1/1HL3ZRmwG$E#iE6L:=h8egF5pYRR&=jUW!o1#9N~3vzk1X?8zyM+1.S=V#!o6Nyha+[:ZZ5nraiB2NhnRF2TwpM,Sp;ijkWIu83#XJG$3!(oUS,fQd4R&cgc7kM-D)F]%]l[Juozd.DkLOso:Ul5VLYfX.bias&ASXaFc;;kCM2Y8OhgSuFrd%=:&[tO(r@481Y*hs0_2pr7%&nv?Uk?klCVivlo&w-JoAInz+qqSIA4*w3?f44,Nqb1Jt@fbqy[n3I)PdT0^s6U/s@fdv=ZBC%p^n~#zqDj1hh@#]Jab[s+m#(3;d+5P+Lam7E8hDbRtIthFK-,9dIzvNooygd.GS[%[l(y&FAn@oIpPfmE%$vO!/[6!c^avqu=2In=-Ggy~0&cg~%^FL$DI60_VqhkxqVREz1!DA!2+a0_RoXV1_8epvZz4g+pyiI!5yWSOyfP=vdhJ9S*fl0Zae_f6T)Sw]i0VvBZ4JfYzb*RyQMecnsAWYh4G,SW2oV3!w~Y,3TCp@POU9FMz@L;*sym;:w-)W8QfYNLnt4lS,TyhMSct#jkYS,rz8(qaiA&pfH9cg+]G^N/EMi(1PfK1[*I.sNJ!2I9*?cPkC8u1]EB(s6!0gGG?c-9ky-_OaKNQ7^9y_Xygncz+qAAfrnAN)zBD70K/p9VSp)sNG,F,M(Y8EJv3v^k/u8yh0X&C1[.[2JiwBn7.7[]Yy~g;a@_Uiz+qBb0VPqpsYSYbh+E(/5g[Nu5:QfHNF/9_yLp89-4rC81bax[1]x4y/wQM&s=?&+Zg3b:Pb+:TFrHKxP+:fX[C!6%f,vC)E$g5#,vNb7NFWqOLJOdYFrb:jw%.MA(l8iQ1Y*hs0_3(e7%/KMy5G76QgBIB2pB]jXB$9WDmN9DxDLQQ%mx)N1W,c?[]5-@qL]#q@zJE+5Wr!nknmj$V]n~JIe0#5f*GKLUc8@+RL;7dAHbi)hw_~Ishz_eC#7J[9H[5J4B8M+uRzv1Gl(?q38hUglYy;UZabr~D+4u66kLGGXuu39/nNo+2UBa11QtrdL4.KD2-fa9,sHLia@^?b6feOH1]#22V8cA13Y/W0%#GFq7z[-#[GG&=8)xx^4M0B*Td^=WW4W:(21QP-seVG^CE*E_g?)FbA_#_3x;p%CeAMpd8Kf;,NWfuA(:drf;ay%xrr?z~P)RT*:w[9gn?Wtc-4rPhqUfb#!7o$$l3+?B1ic6,CqQ8l0_7yB2!k3]=EB4S(]vJ1V3Mj0Y9Y@eg^Si~29ZfrDGV7wrv#K;b)bP+)GMg(6u.ys!1R%=g-4IR5/QR.Yz#Fgb)5zr01P?bh8O~vuILOQz+qHdqcmX1X%^Eg(l)Rd&[Clb!l;IQ%-R,]5J3(O!Z,-kx&^0v7*!@h3;waZ0I%a:Aj(F:bBKdT80QiUL:EpXhwxT=Cz1vbkE^]XgbbiAuG6@z7XgJ*L4*)pSVjfVaR9/SS!_G~FoF!AQtsQJx_yPw%-9MOhC.-$Ad,3E+qmcqyTD-ox(G0kR6R5x1[))Rs&(CV80KIw$@OfgKn4]6cb&rwcs(kgKAyAl!1S*ozUWC~!Rb]CTfi[=MIMtlH,XR;m4ZsDB1%v$?Kc%NF$H[4Dy4W[:KB*]0^?i;RZj6bWG/862rhycg9t=ph$O4YGl~NUrQ:!CreH9tK$3@Hk/X%,fWoS[JwPs,LFp9;3aegM%:3R1AjcCm3=L$:Adg6Zd(7wznZRLHVeXZmHYNiKSiJ6&3(N)-hoB@20_8C(2[Yu&R@]yLLgxX6g6JYjl!n~k=;nMuwdFyCUZ,FrW&-YYD%60w,3A.V3=W:NAcPpWqI[l3FxY&B7,tj/5ExD(0_2pHZWM*CYQ1^M!WQ=#VNtOLCUCkypfHM[g-+0ZfL$K_3=I=rVZG02beski3#2ZAa9tr]hAJMKV!iHx4BQ44ryh@)6G]Lu9q=Jr&S3Pb=gOwM0Q8];xs@:~dR3D6&.rauN2Jac=?l6fVDzgs,jEnpFzU~ITLS5LW5C0xo9O5myTD-qx(G0k.D]4%0!u-^)zBD4fWoa-f(T/oR0Aj/3?4#0t6lbY&&_Z@hB!uQlJXXzt7Z3f7**jVd7Lfay8J!KD)5rkzb^MEtQd80)GdK=3eG=bSJRG~e%ut$SPg39!3MGy5Xl4;.IXf%0fk(zWI$ars0/C$Inf4a&c9qmJN)3O&A=9]hDM+n[/I[c0fk*J2UdP::tGhLe%K5ulxQYFbMmDKRF64[ZU[/niVz4aClLk]7)~k,lXiY&FaS?xy=1pVqTn#A2w]Q;Di-94(l-m!T-W3)O0PBrATE!B1]9Be3TF$5:x;)=FxB$Fkp+:kE[kiA5h)a;65a@a1^46lynw/?OIP~?$QMY$G(VZbDIx)d)dZ9gB)bD(76NzxCzBqMD+jC$N5I2aafbvMgbXzc*o46g5ny?q0_rs4VSp!qVQePoPXGoVRnWr#0_jL3x&WR4/Hg~xm58vq84G+Kk-vGL($!3CV!*;oxRQuTEn-jkfWoH.*vk#N6Tkq&-PjBN4[XaP08an^Sbfl8wgU:s5CXrAT823rLexn_bMm4:N(h*cM3nM?XwW2XqTU*zOIZ65HW0VM0_73ZtuuwvP/S-pg?1Id,~ce_hzp.zfWio26@K$j[5Sx&P*tIYiQ7QK05I&8$k++sb_4W$ae%@IN?rj-0_TkftwHG]0_9Gm7Qnhzkg)~QBQ,cKwLoDN0_9I6$RUPqNDQEYCX=hSYZt5x?_u0S7(p.LDh3]ef+*)d4=4y(#f(;OTi][/M#LKk]PF:Xk)[k@#nDOqhA[9*hZ(SNn-Nootin_UI9ot9joUY~VJfWM=,P=y.&IPmrQrFj/Amp0:m9NKOTb_S5T?uW3,E!2t6?KF7*:AAK=4*+fMo-~h9Cn9qp^wozgz^tL4*:p/z(Ntf?Xo0VK^@aV8U=wR?WyCQ5ZW!VXZZghzq0O0fix5wDv/BUy*=?6q7a_Ir(=7o.-ObWm*VGHK;*G0]nao7eEXu5Q=akRgu#Mq+s,^BNm7YNo=gz0!y[)BVZ;hpYvhqOI-7ZlTkzR05$DxNZ1NsfNKzBL:kFGH;[JLfG2.hLAD?v%4v+)02p;=1.(ZWVGK=0*jZH^rT@yD3j~dT[(tHx0(byRef)@iR9euCqSmF9+bb/g6Tkp#FAy2P+1Yh*h0YTC/)_yVQ2bDVm():m-K-45GVmBwwU^?4Tws!^!kqg?%-9nX7Gqr$k$_Rt(]eyAl!OKpcV.,tcmOc@9+EZ!5nGY5vpRsn02qC^1cU)RpoTfc:ole$zyM*_$QM8pTL$(.9,Y6l3-]d.fo9i3cmNDLA@C^FD:trgzyeF$95BEW*~LNW00R!-V7dUF3;T*:Tw6J)kh-O;MI5.:Iv$!3v#OEStQd91QcMF1:5Mpn7.V4dFa.CG3I8(-@Gnie$aBgh$+Oz#3!E7hOVy#,R2dQw$nI62*a@eOVFY~0?#(*RCHt3W2m*KjjES3r*EY~85)&]mM1!A@loC)x@mU*1qg,?Lb)eB;,~cf0h6^txfWi=sRnN341]%x~n39:shjc9t08an[0fcbFE2C(Y(l-0ksH-J4R*[]*buAX5o=WLfAi7Qh3;P@TLGG;F)JLGw3=fW:E_4GV7~q6:jgT-iT22EB:H[QRNmp9YvIWvGg,$b&aKj)0F6[Px0G.E^dE$c(lSO[^0K:ahE[TS12t.^[Zqlj)=Bm=/K;TqRafbvLKJHpw0G.F0w9BGO00tf2!E?yUrq~it-4rTJl7b]6QbP@1]Eoa=LRKRjGdV)71*cOz.KQr@2rhyc1]6Tb=Y-RMh0YRM)Ga_T3?HKDuNA0NB@v;Og*cLecB5;p;SR6(GK5uEHo(F#$uK0UlGLgv(l9XB1WHB)1]x4;I)K7T9+l-@FhP[Tgh=jTGJ&bO+yR9k2*p_Pp4BP;=BotcK;TqROrAs,oPj=xvK:~udM#SHPXGy5Aw)vJ6Z!?,y&VtqC=6ob8uzBwa0KuG4c0?k%FTdlR.%SLafA,NRE3tIt./ERYm[B(01bQB12@VBUAh^L*QkS8uo~C0=QnKXYmv4F2D*);=.7%-:XYdUGgr3Pwgu8K0MJ%&iOHNUV5kft0Ab$y7eEuhgdr~s-cPVl2)GO=W=sRZ98-eml;(7gXF;;,jj:t8++Z,T!jzZDf1Y)Kj-0]50fl@6AQVR5Js?V!%D[bpcF9uGkAn[rV8RG8u;7+rg]Ux)+CBpcY6A!(dRNlfB&04dI:2E]vr[gN-U%xFq.TnPC6R!@eXX9MPXGxoWm,bOm1zs^@ukqn1n:Zo^2GB=HPHMCRTMuh60ZDP)&QOW:JOOUm3QXaEClcXBVrQ,0fZoByZ3FC0(byQshfic@S.Qa=Bo!_#^97t@T5l;cZ90HL2^PrN)#u[0sDP;RpBbAwNh]xfS.Tjh29A&)Gk4U;lu740!yGbAz&wf[.26c0Fvkt3;K:M&Y+Tx7*q/Vg9+tuK)BC]r-!FwK+htq3rL9#G2n;wN(mW)5:hsTLIviRr!ZX/,75we0f#[(M!,[5@gex/z+q53=y:C)h%vzncCUek1^0,H3-^34m+tmMbAZC2h:5J:l5k.rpS)Ba00Rz!VTJ&v,f9B~0fj+t1^3H8O+HNGIt+gG0+-]]3;YUX2ETi#8=vV-sM=]Bd]e+,/kJtBfB;gw!y]lRwE/[6!l3u:4k2,X$:^Fahe8,+QMkwfIuL&S0+-]]3;YUX2)_/*8=vV-1+W,(Fz8AAU.zOWpu:h3R3[og8vSq:!v+v?6.Y*gIpqc%7.0&shK^X?m;LWeRbi^U!l6g,!6SEoXhDP(@&Ya~z+q6UR*)~q2rz~#1]Cj3l=QcS!l7sIN~3vz6aH_m[@R((,mtVwzlNaSyau%kuoCqfsAc:-h_:W:W/6yV67n[8GY_X.pu%^_vcZJ%V3k1.DjR.h5-nLD1Q$gHMpQpz7(oV50fj/)gdU$C$MH1*bAn2t8@,/Lw0Ivi*YQ-wd4R&9kpt$V]w^-_a2QlRY9yp;gfPP+5:=2?%tjns5:*0!CM2K9VTPdmc*]qK@_gd5!ShiA.lr=]KaQw-ydO0Yh~),E(0tH?%:sYTGfaJOBYz/8H#iMyaIq6oYgyLjP,e!!sw96SgDF=)BW4UB34AbJ*nkWws0.*C)e?sw0_9L?I*DpVkx;[GP)JO]l;Wt^Kw%jKsGa.!7*/4z)DluK3W?[fGmW+b@8__;%0U.+r.p!-Cq60*3;PE31Om(~5hPt9qL/d3DS!aOg$*NMsHyzD7vtbCrUeN^._09K0f$9zM!,[5[I[ZT0VUC6FTfMPgdyz/*Yi~YfB;gy7%qS(p+ZGk$xRA*]5yo7SYmMiVdm[?Kb*E:00zAmc?d&t=8=g=00u[zkuLyGe[JF+K&8t%tQlAgvS(rEy%-~A0XzT(6Oh52K_a)1CF(MNVioCF!ogUrLs5=K3@3G?HUgLc7(y8mG/D[.HCQC7]PU~~buk5d!/qR9fGL0gfWjDIQM39/k+]HNM1@hXI2dVK:1r!?0f$EKM!,[5[fCmD0qN1hk,!tcq$05lm,O[qfB;gz7%qS(0^,VQM]nvXPXGs_?Kioe:o/gES,om#JbzU^cmNH0n_%ot5Nj0YDT7]W(Latg)B*V4),.s2aMr[s4SMTY(d+u!6u.y/A!U)U#56&^8qIYQK7U@CcmPg%V~S[3zp$uI00tc&!E?yU7(x?.L4RXV7kDM/K^;uGi,$6z]:r4a02p+HBy0sRpfH3oREGY_7-5lIDhVk#he(g=08-.~0faEaq*wN_Cx8M/+8DurstG7Vhe+=308an[IU68d5AEy:00fswaKivk@Z0+[0K/rGE[TS11]]r$r5E/$KQVy95D6wbfND^za#ijEU-+.*hvw:lDZjg,3%mxk8q(VtRFCoS3YDMUGljkbK/izY*f#QL1]2IXdtO*iN~%^Xhz1o]L*]1,3;PFjEx*2~M2HMEgxG]Z5rb1u3:QiU0fZt^rPufMT~[81U[a?-s$hSC1]H85js6X^++Z,NgAhkZk~teOk[S%YpW#$7RtYMZ)^7#MXhv)fMCj-AOz,gO!m9+8%-9kWC-ZfsexZA;A=L_Z5Akc800FN_aLoWuIM#uz]yh+D-LWL_uhTeOWPod=Kgg&vh#9pvGB7~YATp4+1]7oZ6B!#w$*419AJsTNKmzK:]Hp[]fss:,c;2/Z&ITGqHy_?:tI5l+PH*!lnz9G/*[9I%Z2rttg,w;qA2z^Yoa;6c^2~L1Ac55EIUo+J5A,S!F9Tgq]JKD0R3feh84FwnFZ61?uLBKF-co!KrEIdy3@5y$7y=@zs0.?9l^H_ILmbQ^#i1DSs3fBxbw9t.0@xZpTLTU@B~%0b1X#*_1]!7WYJy5ahg1]&0Aa0x*Qg961]FcSAi]B6#6g7OlZd5h7w3?a4Es+aL4,pK7eNG&n5k4qWdx7Fq/AGWEs9QQQ?kg!DujQr5-wRE3nY?U!Z0#^YR(q[fWiXpR4e@Oki5WQ0_Uv@H1lp,]i:d9z+qG~hJ,QBpfHR9RS?GfWN$DSAs.E.E1)o-g-7uUu0rnt1/1F)+JIrByI=I33=VF%7,~1TWBuzOzyM*;WH7)KDvf[;=)tM?1V_+JLkzb4lA#e07w3vV=Kgp80_7*[N3=OZlA#6/vJ4@%6,U3_XB)f*o.xLgVLYfX-KF%OB%p%mNWbE+8/M9eDj^s_+CX7R3Z$R$K)O_~NnngwMF3$&K*I$,s!jhTJf+~0r4TTPf6HSBm.%eE7vP3DhCncigADV5saO2fVOxXJ,_Bi(W(+!^G;N1c*f8ipRKxy;VXeYTsKevnHB7(h0]qMjFvw4mRX^_p?r~t9f(s?K9Q=j/!$KKl,_ThMb[n~qhZ@NfasOpOUtsjALgW_ok4a#]Q_6q0erp2@ki/QmU=*!ON(g6~1ODpby_)5rg(+B(nZnWm^Gv9G02p-b3=[-S-ZPVuNot~h(1lsh5:b&QsUP?%x=-0!jA#=fs+s;lGt6Kx1bIQ?DO4I+dO[)!-JQM]!9.x9da%:gRPX%iM*9JU/=khrl:vk;!m5_4!y^csIucqi^5^]-z+qKWtTm9kya@6W*lF(M$Ntqloq)os1eFM3(J)~Xe6-iBp0xc+3?fPf;^AmZ#q-YAHLA7$m#E(0v.+jxsDoMgtyS-,az?g~BA?svaxMc_i~qWUy1,#onuM!R[wc(cWdHJ~Z*Uk=]s2qV67Yns[qTc=t0(e&=X7xPf9nfC^7=Xn4!W~]HUgLc9Yi4#V9L?n:S&?RKLGb9,WU?zI061BFUHb5!IjNGt4H7[qj[Yp8_tKSVO6v6IFPu&(Zq#]2x8NyLRz4M&lG]L/r!aoRlD#balOD]=zG6I$QAl6-Ah0QfYz&r65_IzCFnt]-e%MX=H?-Rz+qL(t:BTm%ur!Gg9+q:M+OthgnI,RuHS+mjm85C6ez^,bOscq4qt"⟩

def directData000Forces : Array RawForce := forceData000 ++ forceData001 ++ forceData002

def directData000Force (i : Nat) : Option RawForce :=
  if i < 0 then none else directData000Forces[i - 0]?

def directData000 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData000Force (decodeDirects directData000Payload)

theorem directData000_check : directBlockCheck directData000 480 = true := by native_decide

opaque checkedDirect000 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData000 directData000_check

def records000 : List (Nat × DirectRecord) := checkedDirect000.rows.toList

theorem records000_check : records000.all (fun p => p.2.check) = true :=
  by simpa only [records000, Array.all_toList] using checkedDirect000.checked

theorem records000_length : records000.length = 480 :=
  by simpa only [records000, Array.length_toList] using checkedDirect000.count

def direct00002 : DirectRecord := (checkedDirect000.get ⟨0, by decide⟩).2
theorem direct00002_check : direct00002.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨0, by decide⟩

def direct00003 : DirectRecord := (checkedDirect000.get ⟨1, by decide⟩).2
theorem direct00003_check : direct00003.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨1, by decide⟩

def direct00006 : DirectRecord := (checkedDirect000.get ⟨2, by decide⟩).2
theorem direct00006_check : direct00006.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨2, by decide⟩

def direct00010 : DirectRecord := (checkedDirect000.get ⟨3, by decide⟩).2
theorem direct00010_check : direct00010.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨3, by decide⟩

def direct00011 : DirectRecord := (checkedDirect000.get ⟨4, by decide⟩).2
theorem direct00011_check : direct00011.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨4, by decide⟩

def direct00013 : DirectRecord := (checkedDirect000.get ⟨5, by decide⟩).2
theorem direct00013_check : direct00013.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨5, by decide⟩

def direct00019 : DirectRecord := (checkedDirect000.get ⟨6, by decide⟩).2
theorem direct00019_check : direct00019.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨6, by decide⟩

def direct00022 : DirectRecord := (checkedDirect000.get ⟨7, by decide⟩).2
theorem direct00022_check : direct00022.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨7, by decide⟩

def direct00023 : DirectRecord := (checkedDirect000.get ⟨8, by decide⟩).2
theorem direct00023_check : direct00023.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨8, by decide⟩

def direct00024 : DirectRecord := (checkedDirect000.get ⟨9, by decide⟩).2
theorem direct00024_check : direct00024.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨9, by decide⟩

def direct00026 : DirectRecord := (checkedDirect000.get ⟨10, by decide⟩).2
theorem direct00026_check : direct00026.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨10, by decide⟩

def direct00029 : DirectRecord := (checkedDirect000.get ⟨11, by decide⟩).2
theorem direct00029_check : direct00029.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨11, by decide⟩

def direct00030 : DirectRecord := (checkedDirect000.get ⟨12, by decide⟩).2
theorem direct00030_check : direct00030.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨12, by decide⟩

def direct00031 : DirectRecord := (checkedDirect000.get ⟨13, by decide⟩).2
theorem direct00031_check : direct00031.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨13, by decide⟩

def direct00032 : DirectRecord := (checkedDirect000.get ⟨14, by decide⟩).2
theorem direct00032_check : direct00032.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨14, by decide⟩

def direct00033 : DirectRecord := (checkedDirect000.get ⟨15, by decide⟩).2
theorem direct00033_check : direct00033.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨15, by decide⟩

def direct00034 : DirectRecord := (checkedDirect000.get ⟨16, by decide⟩).2
theorem direct00034_check : direct00034.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨16, by decide⟩

def direct00035 : DirectRecord := (checkedDirect000.get ⟨17, by decide⟩).2
theorem direct00035_check : direct00035.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨17, by decide⟩

def direct00037 : DirectRecord := (checkedDirect000.get ⟨18, by decide⟩).2
theorem direct00037_check : direct00037.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨18, by decide⟩

def direct00039 : DirectRecord := (checkedDirect000.get ⟨19, by decide⟩).2
theorem direct00039_check : direct00039.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨19, by decide⟩

def direct00040 : DirectRecord := (checkedDirect000.get ⟨20, by decide⟩).2
theorem direct00040_check : direct00040.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨20, by decide⟩

def direct00043 : DirectRecord := (checkedDirect000.get ⟨21, by decide⟩).2
theorem direct00043_check : direct00043.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨21, by decide⟩

def direct00044 : DirectRecord := (checkedDirect000.get ⟨22, by decide⟩).2
theorem direct00044_check : direct00044.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨22, by decide⟩

def direct00046 : DirectRecord := (checkedDirect000.get ⟨23, by decide⟩).2
theorem direct00046_check : direct00046.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨23, by decide⟩

def direct00047 : DirectRecord := (checkedDirect000.get ⟨24, by decide⟩).2
theorem direct00047_check : direct00047.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨24, by decide⟩

def direct00048 : DirectRecord := (checkedDirect000.get ⟨25, by decide⟩).2
theorem direct00048_check : direct00048.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨25, by decide⟩

def direct00049 : DirectRecord := (checkedDirect000.get ⟨26, by decide⟩).2
theorem direct00049_check : direct00049.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨26, by decide⟩

def direct00050 : DirectRecord := (checkedDirect000.get ⟨27, by decide⟩).2
theorem direct00050_check : direct00050.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨27, by decide⟩

def direct00051 : DirectRecord := (checkedDirect000.get ⟨28, by decide⟩).2
theorem direct00051_check : direct00051.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨28, by decide⟩

def direct00053 : DirectRecord := (checkedDirect000.get ⟨29, by decide⟩).2
theorem direct00053_check : direct00053.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨29, by decide⟩

def direct00054 : DirectRecord := (checkedDirect000.get ⟨30, by decide⟩).2
theorem direct00054_check : direct00054.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨30, by decide⟩

def direct00056 : DirectRecord := (checkedDirect000.get ⟨31, by decide⟩).2
theorem direct00056_check : direct00056.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨31, by decide⟩

def direct00058 : DirectRecord := (checkedDirect000.get ⟨32, by decide⟩).2
theorem direct00058_check : direct00058.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨32, by decide⟩

def direct00059 : DirectRecord := (checkedDirect000.get ⟨33, by decide⟩).2
theorem direct00059_check : direct00059.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨33, by decide⟩

def direct00060 : DirectRecord := (checkedDirect000.get ⟨34, by decide⟩).2
theorem direct00060_check : direct00060.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨34, by decide⟩

def direct00062 : DirectRecord := (checkedDirect000.get ⟨35, by decide⟩).2
theorem direct00062_check : direct00062.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨35, by decide⟩

def direct00063 : DirectRecord := (checkedDirect000.get ⟨36, by decide⟩).2
theorem direct00063_check : direct00063.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨36, by decide⟩

def direct00064 : DirectRecord := (checkedDirect000.get ⟨37, by decide⟩).2
theorem direct00064_check : direct00064.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨37, by decide⟩

def direct00065 : DirectRecord := (checkedDirect000.get ⟨38, by decide⟩).2
theorem direct00065_check : direct00065.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨38, by decide⟩

def direct00066 : DirectRecord := (checkedDirect000.get ⟨39, by decide⟩).2
theorem direct00066_check : direct00066.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨39, by decide⟩

def direct00067 : DirectRecord := (checkedDirect000.get ⟨40, by decide⟩).2
theorem direct00067_check : direct00067.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨40, by decide⟩

def direct00068 : DirectRecord := (checkedDirect000.get ⟨41, by decide⟩).2
theorem direct00068_check : direct00068.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨41, by decide⟩

def direct00069 : DirectRecord := (checkedDirect000.get ⟨42, by decide⟩).2
theorem direct00069_check : direct00069.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨42, by decide⟩

def direct00070 : DirectRecord := (checkedDirect000.get ⟨43, by decide⟩).2
theorem direct00070_check : direct00070.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨43, by decide⟩

def direct00071 : DirectRecord := (checkedDirect000.get ⟨44, by decide⟩).2
theorem direct00071_check : direct00071.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨44, by decide⟩

def direct00073 : DirectRecord := (checkedDirect000.get ⟨45, by decide⟩).2
theorem direct00073_check : direct00073.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨45, by decide⟩

def direct00074 : DirectRecord := (checkedDirect000.get ⟨46, by decide⟩).2
theorem direct00074_check : direct00074.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨46, by decide⟩

def direct00075 : DirectRecord := (checkedDirect000.get ⟨47, by decide⟩).2
theorem direct00075_check : direct00075.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨47, by decide⟩

def direct00076 : DirectRecord := (checkedDirect000.get ⟨48, by decide⟩).2
theorem direct00076_check : direct00076.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨48, by decide⟩

def direct00078 : DirectRecord := (checkedDirect000.get ⟨49, by decide⟩).2
theorem direct00078_check : direct00078.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨49, by decide⟩

def direct00080 : DirectRecord := (checkedDirect000.get ⟨50, by decide⟩).2
theorem direct00080_check : direct00080.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨50, by decide⟩

def direct00082 : DirectRecord := (checkedDirect000.get ⟨51, by decide⟩).2
theorem direct00082_check : direct00082.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨51, by decide⟩

def direct00083 : DirectRecord := (checkedDirect000.get ⟨52, by decide⟩).2
theorem direct00083_check : direct00083.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨52, by decide⟩

def direct00086 : DirectRecord := (checkedDirect000.get ⟨53, by decide⟩).2
theorem direct00086_check : direct00086.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨53, by decide⟩

def direct00087 : DirectRecord := (checkedDirect000.get ⟨54, by decide⟩).2
theorem direct00087_check : direct00087.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨54, by decide⟩

def direct00088 : DirectRecord := (checkedDirect000.get ⟨55, by decide⟩).2
theorem direct00088_check : direct00088.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨55, by decide⟩

def direct00089 : DirectRecord := (checkedDirect000.get ⟨56, by decide⟩).2
theorem direct00089_check : direct00089.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨56, by decide⟩

def direct00091 : DirectRecord := (checkedDirect000.get ⟨57, by decide⟩).2
theorem direct00091_check : direct00091.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨57, by decide⟩

def direct00092 : DirectRecord := (checkedDirect000.get ⟨58, by decide⟩).2
theorem direct00092_check : direct00092.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨58, by decide⟩

def direct00094 : DirectRecord := (checkedDirect000.get ⟨59, by decide⟩).2
theorem direct00094_check : direct00094.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨59, by decide⟩

def direct00095 : DirectRecord := (checkedDirect000.get ⟨60, by decide⟩).2
theorem direct00095_check : direct00095.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨60, by decide⟩

def direct00097 : DirectRecord := (checkedDirect000.get ⟨61, by decide⟩).2
theorem direct00097_check : direct00097.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨61, by decide⟩

def direct00098 : DirectRecord := (checkedDirect000.get ⟨62, by decide⟩).2
theorem direct00098_check : direct00098.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨62, by decide⟩

def direct00100 : DirectRecord := (checkedDirect000.get ⟨63, by decide⟩).2
theorem direct00100_check : direct00100.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨63, by decide⟩

def direct00102 : DirectRecord := (checkedDirect000.get ⟨64, by decide⟩).2
theorem direct00102_check : direct00102.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨64, by decide⟩

def direct00104 : DirectRecord := (checkedDirect000.get ⟨65, by decide⟩).2
theorem direct00104_check : direct00104.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨65, by decide⟩

def direct00105 : DirectRecord := (checkedDirect000.get ⟨66, by decide⟩).2
theorem direct00105_check : direct00105.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨66, by decide⟩

def direct00106 : DirectRecord := (checkedDirect000.get ⟨67, by decide⟩).2
theorem direct00106_check : direct00106.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨67, by decide⟩

def direct00107 : DirectRecord := (checkedDirect000.get ⟨68, by decide⟩).2
theorem direct00107_check : direct00107.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨68, by decide⟩

def direct00109 : DirectRecord := (checkedDirect000.get ⟨69, by decide⟩).2
theorem direct00109_check : direct00109.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨69, by decide⟩

def direct00111 : DirectRecord := (checkedDirect000.get ⟨70, by decide⟩).2
theorem direct00111_check : direct00111.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨70, by decide⟩

def direct00112 : DirectRecord := (checkedDirect000.get ⟨71, by decide⟩).2
theorem direct00112_check : direct00112.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨71, by decide⟩

def direct00113 : DirectRecord := (checkedDirect000.get ⟨72, by decide⟩).2
theorem direct00113_check : direct00113.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨72, by decide⟩

def direct00115 : DirectRecord := (checkedDirect000.get ⟨73, by decide⟩).2
theorem direct00115_check : direct00115.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨73, by decide⟩

def direct00116 : DirectRecord := (checkedDirect000.get ⟨74, by decide⟩).2
theorem direct00116_check : direct00116.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨74, by decide⟩

def direct00117 : DirectRecord := (checkedDirect000.get ⟨75, by decide⟩).2
theorem direct00117_check : direct00117.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨75, by decide⟩

def direct00118 : DirectRecord := (checkedDirect000.get ⟨76, by decide⟩).2
theorem direct00118_check : direct00118.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨76, by decide⟩

def direct00120 : DirectRecord := (checkedDirect000.get ⟨77, by decide⟩).2
theorem direct00120_check : direct00120.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨77, by decide⟩

def direct00121 : DirectRecord := (checkedDirect000.get ⟨78, by decide⟩).2
theorem direct00121_check : direct00121.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨78, by decide⟩

def direct00122 : DirectRecord := (checkedDirect000.get ⟨79, by decide⟩).2
theorem direct00122_check : direct00122.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨79, by decide⟩

def direct00125 : DirectRecord := (checkedDirect000.get ⟨80, by decide⟩).2
theorem direct00125_check : direct00125.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨80, by decide⟩

def direct00127 : DirectRecord := (checkedDirect000.get ⟨81, by decide⟩).2
theorem direct00127_check : direct00127.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨81, by decide⟩

def direct00129 : DirectRecord := (checkedDirect000.get ⟨82, by decide⟩).2
theorem direct00129_check : direct00129.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨82, by decide⟩

def direct00131 : DirectRecord := (checkedDirect000.get ⟨83, by decide⟩).2
theorem direct00131_check : direct00131.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨83, by decide⟩

def direct00132 : DirectRecord := (checkedDirect000.get ⟨84, by decide⟩).2
theorem direct00132_check : direct00132.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨84, by decide⟩

def direct00133 : DirectRecord := (checkedDirect000.get ⟨85, by decide⟩).2
theorem direct00133_check : direct00133.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨85, by decide⟩

def direct00135 : DirectRecord := (checkedDirect000.get ⟨86, by decide⟩).2
theorem direct00135_check : direct00135.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨86, by decide⟩

def direct00137 : DirectRecord := (checkedDirect000.get ⟨87, by decide⟩).2
theorem direct00137_check : direct00137.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨87, by decide⟩

def direct00138 : DirectRecord := (checkedDirect000.get ⟨88, by decide⟩).2
theorem direct00138_check : direct00138.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨88, by decide⟩

def direct00139 : DirectRecord := (checkedDirect000.get ⟨89, by decide⟩).2
theorem direct00139_check : direct00139.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨89, by decide⟩

def direct00140 : DirectRecord := (checkedDirect000.get ⟨90, by decide⟩).2
theorem direct00140_check : direct00140.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨90, by decide⟩

def direct00145 : DirectRecord := (checkedDirect000.get ⟨91, by decide⟩).2
theorem direct00145_check : direct00145.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨91, by decide⟩

def direct00147 : DirectRecord := (checkedDirect000.get ⟨92, by decide⟩).2
theorem direct00147_check : direct00147.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨92, by decide⟩

def direct00149 : DirectRecord := (checkedDirect000.get ⟨93, by decide⟩).2
theorem direct00149_check : direct00149.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨93, by decide⟩

def direct00153 : DirectRecord := (checkedDirect000.get ⟨94, by decide⟩).2
theorem direct00153_check : direct00153.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨94, by decide⟩

def direct00155 : DirectRecord := (checkedDirect000.get ⟨95, by decide⟩).2
theorem direct00155_check : direct00155.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨95, by decide⟩

def direct00156 : DirectRecord := (checkedDirect000.get ⟨96, by decide⟩).2
theorem direct00156_check : direct00156.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨96, by decide⟩

def direct00158 : DirectRecord := (checkedDirect000.get ⟨97, by decide⟩).2
theorem direct00158_check : direct00158.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨97, by decide⟩

def direct00159 : DirectRecord := (checkedDirect000.get ⟨98, by decide⟩).2
theorem direct00159_check : direct00159.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨98, by decide⟩

def direct00160 : DirectRecord := (checkedDirect000.get ⟨99, by decide⟩).2
theorem direct00160_check : direct00160.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨99, by decide⟩

def direct00161 : DirectRecord := (checkedDirect000.get ⟨100, by decide⟩).2
theorem direct00161_check : direct00161.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨100, by decide⟩

def direct00162 : DirectRecord := (checkedDirect000.get ⟨101, by decide⟩).2
theorem direct00162_check : direct00162.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨101, by decide⟩

def direct00163 : DirectRecord := (checkedDirect000.get ⟨102, by decide⟩).2
theorem direct00163_check : direct00163.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨102, by decide⟩

def direct00164 : DirectRecord := (checkedDirect000.get ⟨103, by decide⟩).2
theorem direct00164_check : direct00164.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨103, by decide⟩

def direct00165 : DirectRecord := (checkedDirect000.get ⟨104, by decide⟩).2
theorem direct00165_check : direct00165.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨104, by decide⟩

def direct00168 : DirectRecord := (checkedDirect000.get ⟨105, by decide⟩).2
theorem direct00168_check : direct00168.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨105, by decide⟩

def direct00169 : DirectRecord := (checkedDirect000.get ⟨106, by decide⟩).2
theorem direct00169_check : direct00169.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨106, by decide⟩

def direct00171 : DirectRecord := (checkedDirect000.get ⟨107, by decide⟩).2
theorem direct00171_check : direct00171.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨107, by decide⟩

def direct00173 : DirectRecord := (checkedDirect000.get ⟨108, by decide⟩).2
theorem direct00173_check : direct00173.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨108, by decide⟩

def direct00174 : DirectRecord := (checkedDirect000.get ⟨109, by decide⟩).2
theorem direct00174_check : direct00174.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨109, by decide⟩

def direct00175 : DirectRecord := (checkedDirect000.get ⟨110, by decide⟩).2
theorem direct00175_check : direct00175.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨110, by decide⟩

def direct00176 : DirectRecord := (checkedDirect000.get ⟨111, by decide⟩).2
theorem direct00176_check : direct00176.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨111, by decide⟩

def direct00177 : DirectRecord := (checkedDirect000.get ⟨112, by decide⟩).2
theorem direct00177_check : direct00177.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨112, by decide⟩

def direct00178 : DirectRecord := (checkedDirect000.get ⟨113, by decide⟩).2
theorem direct00178_check : direct00178.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨113, by decide⟩

def direct00179 : DirectRecord := (checkedDirect000.get ⟨114, by decide⟩).2
theorem direct00179_check : direct00179.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨114, by decide⟩

def direct00180 : DirectRecord := (checkedDirect000.get ⟨115, by decide⟩).2
theorem direct00180_check : direct00180.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨115, by decide⟩

def direct00181 : DirectRecord := (checkedDirect000.get ⟨116, by decide⟩).2
theorem direct00181_check : direct00181.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨116, by decide⟩

def direct00183 : DirectRecord := (checkedDirect000.get ⟨117, by decide⟩).2
theorem direct00183_check : direct00183.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨117, by decide⟩

def direct00184 : DirectRecord := (checkedDirect000.get ⟨118, by decide⟩).2
theorem direct00184_check : direct00184.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨118, by decide⟩

def direct00187 : DirectRecord := (checkedDirect000.get ⟨119, by decide⟩).2
theorem direct00187_check : direct00187.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨119, by decide⟩

def direct00188 : DirectRecord := (checkedDirect000.get ⟨120, by decide⟩).2
theorem direct00188_check : direct00188.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨120, by decide⟩

def direct00189 : DirectRecord := (checkedDirect000.get ⟨121, by decide⟩).2
theorem direct00189_check : direct00189.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨121, by decide⟩

def direct00190 : DirectRecord := (checkedDirect000.get ⟨122, by decide⟩).2
theorem direct00190_check : direct00190.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨122, by decide⟩

def direct00191 : DirectRecord := (checkedDirect000.get ⟨123, by decide⟩).2
theorem direct00191_check : direct00191.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨123, by decide⟩

def direct00192 : DirectRecord := (checkedDirect000.get ⟨124, by decide⟩).2
theorem direct00192_check : direct00192.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨124, by decide⟩

def direct00193 : DirectRecord := (checkedDirect000.get ⟨125, by decide⟩).2
theorem direct00193_check : direct00193.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨125, by decide⟩

def direct00195 : DirectRecord := (checkedDirect000.get ⟨126, by decide⟩).2
theorem direct00195_check : direct00195.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨126, by decide⟩

def direct00196 : DirectRecord := (checkedDirect000.get ⟨127, by decide⟩).2
theorem direct00196_check : direct00196.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨127, by decide⟩

def direct00197 : DirectRecord := (checkedDirect000.get ⟨128, by decide⟩).2
theorem direct00197_check : direct00197.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨128, by decide⟩

def direct00198 : DirectRecord := (checkedDirect000.get ⟨129, by decide⟩).2
theorem direct00198_check : direct00198.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨129, by decide⟩

def direct00200 : DirectRecord := (checkedDirect000.get ⟨130, by decide⟩).2
theorem direct00200_check : direct00200.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨130, by decide⟩

def direct00202 : DirectRecord := (checkedDirect000.get ⟨131, by decide⟩).2
theorem direct00202_check : direct00202.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨131, by decide⟩

def direct00203 : DirectRecord := (checkedDirect000.get ⟨132, by decide⟩).2
theorem direct00203_check : direct00203.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨132, by decide⟩

def direct00205 : DirectRecord := (checkedDirect000.get ⟨133, by decide⟩).2
theorem direct00205_check : direct00205.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨133, by decide⟩

def direct00208 : DirectRecord := (checkedDirect000.get ⟨134, by decide⟩).2
theorem direct00208_check : direct00208.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨134, by decide⟩

def direct00214 : DirectRecord := (checkedDirect000.get ⟨135, by decide⟩).2
theorem direct00214_check : direct00214.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨135, by decide⟩

def direct00216 : DirectRecord := (checkedDirect000.get ⟨136, by decide⟩).2
theorem direct00216_check : direct00216.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨136, by decide⟩

def direct00218 : DirectRecord := (checkedDirect000.get ⟨137, by decide⟩).2
theorem direct00218_check : direct00218.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨137, by decide⟩

def direct00222 : DirectRecord := (checkedDirect000.get ⟨138, by decide⟩).2
theorem direct00222_check : direct00222.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨138, by decide⟩

def direct00223 : DirectRecord := (checkedDirect000.get ⟨139, by decide⟩).2
theorem direct00223_check : direct00223.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨139, by decide⟩

def direct00227 : DirectRecord := (checkedDirect000.get ⟨140, by decide⟩).2
theorem direct00227_check : direct00227.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨140, by decide⟩

def direct00228 : DirectRecord := (checkedDirect000.get ⟨141, by decide⟩).2
theorem direct00228_check : direct00228.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨141, by decide⟩

def direct00230 : DirectRecord := (checkedDirect000.get ⟨142, by decide⟩).2
theorem direct00230_check : direct00230.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨142, by decide⟩

def direct00232 : DirectRecord := (checkedDirect000.get ⟨143, by decide⟩).2
theorem direct00232_check : direct00232.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨143, by decide⟩

def direct00234 : DirectRecord := (checkedDirect000.get ⟨144, by decide⟩).2
theorem direct00234_check : direct00234.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨144, by decide⟩

def direct00236 : DirectRecord := (checkedDirect000.get ⟨145, by decide⟩).2
theorem direct00236_check : direct00236.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨145, by decide⟩

def direct00237 : DirectRecord := (checkedDirect000.get ⟨146, by decide⟩).2
theorem direct00237_check : direct00237.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨146, by decide⟩

def direct00239 : DirectRecord := (checkedDirect000.get ⟨147, by decide⟩).2
theorem direct00239_check : direct00239.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨147, by decide⟩

def direct00240 : DirectRecord := (checkedDirect000.get ⟨148, by decide⟩).2
theorem direct00240_check : direct00240.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨148, by decide⟩

def direct00242 : DirectRecord := (checkedDirect000.get ⟨149, by decide⟩).2
theorem direct00242_check : direct00242.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨149, by decide⟩

def direct00243 : DirectRecord := (checkedDirect000.get ⟨150, by decide⟩).2
theorem direct00243_check : direct00243.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨150, by decide⟩

def direct00244 : DirectRecord := (checkedDirect000.get ⟨151, by decide⟩).2
theorem direct00244_check : direct00244.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨151, by decide⟩

def direct00245 : DirectRecord := (checkedDirect000.get ⟨152, by decide⟩).2
theorem direct00245_check : direct00245.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨152, by decide⟩

def direct00248 : DirectRecord := (checkedDirect000.get ⟨153, by decide⟩).2
theorem direct00248_check : direct00248.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨153, by decide⟩

def direct00249 : DirectRecord := (checkedDirect000.get ⟨154, by decide⟩).2
theorem direct00249_check : direct00249.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨154, by decide⟩

def direct00250 : DirectRecord := (checkedDirect000.get ⟨155, by decide⟩).2
theorem direct00250_check : direct00250.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨155, by decide⟩

def direct00252 : DirectRecord := (checkedDirect000.get ⟨156, by decide⟩).2
theorem direct00252_check : direct00252.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨156, by decide⟩

def direct00253 : DirectRecord := (checkedDirect000.get ⟨157, by decide⟩).2
theorem direct00253_check : direct00253.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨157, by decide⟩

def direct00254 : DirectRecord := (checkedDirect000.get ⟨158, by decide⟩).2
theorem direct00254_check : direct00254.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨158, by decide⟩

def direct00255 : DirectRecord := (checkedDirect000.get ⟨159, by decide⟩).2
theorem direct00255_check : direct00255.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨159, by decide⟩

def direct00256 : DirectRecord := (checkedDirect000.get ⟨160, by decide⟩).2
theorem direct00256_check : direct00256.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨160, by decide⟩

def direct00258 : DirectRecord := (checkedDirect000.get ⟨161, by decide⟩).2
theorem direct00258_check : direct00258.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨161, by decide⟩

def direct00259 : DirectRecord := (checkedDirect000.get ⟨162, by decide⟩).2
theorem direct00259_check : direct00259.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨162, by decide⟩

def direct00260 : DirectRecord := (checkedDirect000.get ⟨163, by decide⟩).2
theorem direct00260_check : direct00260.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨163, by decide⟩

def direct00261 : DirectRecord := (checkedDirect000.get ⟨164, by decide⟩).2
theorem direct00261_check : direct00261.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨164, by decide⟩

def direct00262 : DirectRecord := (checkedDirect000.get ⟨165, by decide⟩).2
theorem direct00262_check : direct00262.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨165, by decide⟩

def direct00263 : DirectRecord := (checkedDirect000.get ⟨166, by decide⟩).2
theorem direct00263_check : direct00263.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨166, by decide⟩

def direct00265 : DirectRecord := (checkedDirect000.get ⟨167, by decide⟩).2
theorem direct00265_check : direct00265.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨167, by decide⟩

def direct00268 : DirectRecord := (checkedDirect000.get ⟨168, by decide⟩).2
theorem direct00268_check : direct00268.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨168, by decide⟩

def direct00269 : DirectRecord := (checkedDirect000.get ⟨169, by decide⟩).2
theorem direct00269_check : direct00269.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨169, by decide⟩

def direct00270 : DirectRecord := (checkedDirect000.get ⟨170, by decide⟩).2
theorem direct00270_check : direct00270.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨170, by decide⟩

def direct00271 : DirectRecord := (checkedDirect000.get ⟨171, by decide⟩).2
theorem direct00271_check : direct00271.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨171, by decide⟩

def direct00275 : DirectRecord := (checkedDirect000.get ⟨172, by decide⟩).2
theorem direct00275_check : direct00275.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨172, by decide⟩

def direct00279 : DirectRecord := (checkedDirect000.get ⟨173, by decide⟩).2
theorem direct00279_check : direct00279.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨173, by decide⟩

def direct00280 : DirectRecord := (checkedDirect000.get ⟨174, by decide⟩).2
theorem direct00280_check : direct00280.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨174, by decide⟩

def direct00282 : DirectRecord := (checkedDirect000.get ⟨175, by decide⟩).2
theorem direct00282_check : direct00282.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨175, by decide⟩

def direct00283 : DirectRecord := (checkedDirect000.get ⟨176, by decide⟩).2
theorem direct00283_check : direct00283.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨176, by decide⟩

def direct00284 : DirectRecord := (checkedDirect000.get ⟨177, by decide⟩).2
theorem direct00284_check : direct00284.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨177, by decide⟩

def direct00285 : DirectRecord := (checkedDirect000.get ⟨178, by decide⟩).2
theorem direct00285_check : direct00285.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨178, by decide⟩

def direct00286 : DirectRecord := (checkedDirect000.get ⟨179, by decide⟩).2
theorem direct00286_check : direct00286.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨179, by decide⟩

def direct00287 : DirectRecord := (checkedDirect000.get ⟨180, by decide⟩).2
theorem direct00287_check : direct00287.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨180, by decide⟩

def direct00288 : DirectRecord := (checkedDirect000.get ⟨181, by decide⟩).2
theorem direct00288_check : direct00288.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨181, by decide⟩

def direct00291 : DirectRecord := (checkedDirect000.get ⟨182, by decide⟩).2
theorem direct00291_check : direct00291.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨182, by decide⟩

def direct00292 : DirectRecord := (checkedDirect000.get ⟨183, by decide⟩).2
theorem direct00292_check : direct00292.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨183, by decide⟩

def direct00293 : DirectRecord := (checkedDirect000.get ⟨184, by decide⟩).2
theorem direct00293_check : direct00293.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨184, by decide⟩

def direct00296 : DirectRecord := (checkedDirect000.get ⟨185, by decide⟩).2
theorem direct00296_check : direct00296.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨185, by decide⟩

def direct00297 : DirectRecord := (checkedDirect000.get ⟨186, by decide⟩).2
theorem direct00297_check : direct00297.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨186, by decide⟩

def direct00298 : DirectRecord := (checkedDirect000.get ⟨187, by decide⟩).2
theorem direct00298_check : direct00298.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨187, by decide⟩

def direct00300 : DirectRecord := (checkedDirect000.get ⟨188, by decide⟩).2
theorem direct00300_check : direct00300.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨188, by decide⟩

def direct00301 : DirectRecord := (checkedDirect000.get ⟨189, by decide⟩).2
theorem direct00301_check : direct00301.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨189, by decide⟩

def direct00302 : DirectRecord := (checkedDirect000.get ⟨190, by decide⟩).2
theorem direct00302_check : direct00302.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨190, by decide⟩

def direct00303 : DirectRecord := (checkedDirect000.get ⟨191, by decide⟩).2
theorem direct00303_check : direct00303.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨191, by decide⟩

def direct00305 : DirectRecord := (checkedDirect000.get ⟨192, by decide⟩).2
theorem direct00305_check : direct00305.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨192, by decide⟩

def direct00307 : DirectRecord := (checkedDirect000.get ⟨193, by decide⟩).2
theorem direct00307_check : direct00307.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨193, by decide⟩

def direct00308 : DirectRecord := (checkedDirect000.get ⟨194, by decide⟩).2
theorem direct00308_check : direct00308.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨194, by decide⟩

def direct00309 : DirectRecord := (checkedDirect000.get ⟨195, by decide⟩).2
theorem direct00309_check : direct00309.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨195, by decide⟩

def direct00310 : DirectRecord := (checkedDirect000.get ⟨196, by decide⟩).2
theorem direct00310_check : direct00310.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨196, by decide⟩

def direct00311 : DirectRecord := (checkedDirect000.get ⟨197, by decide⟩).2
theorem direct00311_check : direct00311.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨197, by decide⟩

def direct00312 : DirectRecord := (checkedDirect000.get ⟨198, by decide⟩).2
theorem direct00312_check : direct00312.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨198, by decide⟩

def direct00314 : DirectRecord := (checkedDirect000.get ⟨199, by decide⟩).2
theorem direct00314_check : direct00314.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨199, by decide⟩

def direct00315 : DirectRecord := (checkedDirect000.get ⟨200, by decide⟩).2
theorem direct00315_check : direct00315.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨200, by decide⟩

def direct00317 : DirectRecord := (checkedDirect000.get ⟨201, by decide⟩).2
theorem direct00317_check : direct00317.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨201, by decide⟩

def direct00318 : DirectRecord := (checkedDirect000.get ⟨202, by decide⟩).2
theorem direct00318_check : direct00318.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨202, by decide⟩

def direct00319 : DirectRecord := (checkedDirect000.get ⟨203, by decide⟩).2
theorem direct00319_check : direct00319.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨203, by decide⟩

def direct00320 : DirectRecord := (checkedDirect000.get ⟨204, by decide⟩).2
theorem direct00320_check : direct00320.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨204, by decide⟩

def direct00321 : DirectRecord := (checkedDirect000.get ⟨205, by decide⟩).2
theorem direct00321_check : direct00321.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨205, by decide⟩

def direct00322 : DirectRecord := (checkedDirect000.get ⟨206, by decide⟩).2
theorem direct00322_check : direct00322.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨206, by decide⟩

def direct00323 : DirectRecord := (checkedDirect000.get ⟨207, by decide⟩).2
theorem direct00323_check : direct00323.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨207, by decide⟩

def direct00324 : DirectRecord := (checkedDirect000.get ⟨208, by decide⟩).2
theorem direct00324_check : direct00324.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨208, by decide⟩

def direct00325 : DirectRecord := (checkedDirect000.get ⟨209, by decide⟩).2
theorem direct00325_check : direct00325.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨209, by decide⟩

def direct00327 : DirectRecord := (checkedDirect000.get ⟨210, by decide⟩).2
theorem direct00327_check : direct00327.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨210, by decide⟩

def direct00329 : DirectRecord := (checkedDirect000.get ⟨211, by decide⟩).2
theorem direct00329_check : direct00329.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨211, by decide⟩

def direct00330 : DirectRecord := (checkedDirect000.get ⟨212, by decide⟩).2
theorem direct00330_check : direct00330.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨212, by decide⟩

def direct00331 : DirectRecord := (checkedDirect000.get ⟨213, by decide⟩).2
theorem direct00331_check : direct00331.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨213, by decide⟩

def direct00333 : DirectRecord := (checkedDirect000.get ⟨214, by decide⟩).2
theorem direct00333_check : direct00333.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨214, by decide⟩

def direct00334 : DirectRecord := (checkedDirect000.get ⟨215, by decide⟩).2
theorem direct00334_check : direct00334.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨215, by decide⟩

def direct00335 : DirectRecord := (checkedDirect000.get ⟨216, by decide⟩).2
theorem direct00335_check : direct00335.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨216, by decide⟩

def direct00336 : DirectRecord := (checkedDirect000.get ⟨217, by decide⟩).2
theorem direct00336_check : direct00336.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨217, by decide⟩

def direct00337 : DirectRecord := (checkedDirect000.get ⟨218, by decide⟩).2
theorem direct00337_check : direct00337.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨218, by decide⟩

def direct00338 : DirectRecord := (checkedDirect000.get ⟨219, by decide⟩).2
theorem direct00338_check : direct00338.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨219, by decide⟩

def direct00339 : DirectRecord := (checkedDirect000.get ⟨220, by decide⟩).2
theorem direct00339_check : direct00339.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨220, by decide⟩

def direct00340 : DirectRecord := (checkedDirect000.get ⟨221, by decide⟩).2
theorem direct00340_check : direct00340.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨221, by decide⟩

def direct00341 : DirectRecord := (checkedDirect000.get ⟨222, by decide⟩).2
theorem direct00341_check : direct00341.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨222, by decide⟩

def direct00342 : DirectRecord := (checkedDirect000.get ⟨223, by decide⟩).2
theorem direct00342_check : direct00342.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨223, by decide⟩

def direct00343 : DirectRecord := (checkedDirect000.get ⟨224, by decide⟩).2
theorem direct00343_check : direct00343.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨224, by decide⟩

def direct00344 : DirectRecord := (checkedDirect000.get ⟨225, by decide⟩).2
theorem direct00344_check : direct00344.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨225, by decide⟩

def direct00345 : DirectRecord := (checkedDirect000.get ⟨226, by decide⟩).2
theorem direct00345_check : direct00345.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨226, by decide⟩

def direct00347 : DirectRecord := (checkedDirect000.get ⟨227, by decide⟩).2
theorem direct00347_check : direct00347.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨227, by decide⟩

def direct00348 : DirectRecord := (checkedDirect000.get ⟨228, by decide⟩).2
theorem direct00348_check : direct00348.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨228, by decide⟩

def direct00349 : DirectRecord := (checkedDirect000.get ⟨229, by decide⟩).2
theorem direct00349_check : direct00349.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨229, by decide⟩

def direct00350 : DirectRecord := (checkedDirect000.get ⟨230, by decide⟩).2
theorem direct00350_check : direct00350.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨230, by decide⟩

def direct00352 : DirectRecord := (checkedDirect000.get ⟨231, by decide⟩).2
theorem direct00352_check : direct00352.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨231, by decide⟩

def direct00353 : DirectRecord := (checkedDirect000.get ⟨232, by decide⟩).2
theorem direct00353_check : direct00353.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨232, by decide⟩

def direct00354 : DirectRecord := (checkedDirect000.get ⟨233, by decide⟩).2
theorem direct00354_check : direct00354.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨233, by decide⟩

def direct00355 : DirectRecord := (checkedDirect000.get ⟨234, by decide⟩).2
theorem direct00355_check : direct00355.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨234, by decide⟩

def direct00356 : DirectRecord := (checkedDirect000.get ⟨235, by decide⟩).2
theorem direct00356_check : direct00356.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨235, by decide⟩

def direct00358 : DirectRecord := (checkedDirect000.get ⟨236, by decide⟩).2
theorem direct00358_check : direct00358.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨236, by decide⟩

def direct00359 : DirectRecord := (checkedDirect000.get ⟨237, by decide⟩).2
theorem direct00359_check : direct00359.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨237, by decide⟩

def direct00361 : DirectRecord := (checkedDirect000.get ⟨238, by decide⟩).2
theorem direct00361_check : direct00361.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨238, by decide⟩

def direct00362 : DirectRecord := (checkedDirect000.get ⟨239, by decide⟩).2
theorem direct00362_check : direct00362.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨239, by decide⟩

def direct00363 : DirectRecord := (checkedDirect000.get ⟨240, by decide⟩).2
theorem direct00363_check : direct00363.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨240, by decide⟩

def direct00364 : DirectRecord := (checkedDirect000.get ⟨241, by decide⟩).2
theorem direct00364_check : direct00364.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨241, by decide⟩

def direct00366 : DirectRecord := (checkedDirect000.get ⟨242, by decide⟩).2
theorem direct00366_check : direct00366.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨242, by decide⟩

def direct00368 : DirectRecord := (checkedDirect000.get ⟨243, by decide⟩).2
theorem direct00368_check : direct00368.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨243, by decide⟩

def direct00369 : DirectRecord := (checkedDirect000.get ⟨244, by decide⟩).2
theorem direct00369_check : direct00369.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨244, by decide⟩

def direct00370 : DirectRecord := (checkedDirect000.get ⟨245, by decide⟩).2
theorem direct00370_check : direct00370.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨245, by decide⟩

def direct00371 : DirectRecord := (checkedDirect000.get ⟨246, by decide⟩).2
theorem direct00371_check : direct00371.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨246, by decide⟩

def direct00372 : DirectRecord := (checkedDirect000.get ⟨247, by decide⟩).2
theorem direct00372_check : direct00372.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨247, by decide⟩

def direct00373 : DirectRecord := (checkedDirect000.get ⟨248, by decide⟩).2
theorem direct00373_check : direct00373.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨248, by decide⟩

def direct00375 : DirectRecord := (checkedDirect000.get ⟨249, by decide⟩).2
theorem direct00375_check : direct00375.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨249, by decide⟩

def direct00377 : DirectRecord := (checkedDirect000.get ⟨250, by decide⟩).2
theorem direct00377_check : direct00377.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨250, by decide⟩

def direct00380 : DirectRecord := (checkedDirect000.get ⟨251, by decide⟩).2
theorem direct00380_check : direct00380.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨251, by decide⟩

def direct00382 : DirectRecord := (checkedDirect000.get ⟨252, by decide⟩).2
theorem direct00382_check : direct00382.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨252, by decide⟩

def direct00383 : DirectRecord := (checkedDirect000.get ⟨253, by decide⟩).2
theorem direct00383_check : direct00383.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨253, by decide⟩

def direct00385 : DirectRecord := (checkedDirect000.get ⟨254, by decide⟩).2
theorem direct00385_check : direct00385.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨254, by decide⟩

def direct00386 : DirectRecord := (checkedDirect000.get ⟨255, by decide⟩).2
theorem direct00386_check : direct00386.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨255, by decide⟩

def direct00388 : DirectRecord := (checkedDirect000.get ⟨256, by decide⟩).2
theorem direct00388_check : direct00388.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨256, by decide⟩

def direct00389 : DirectRecord := (checkedDirect000.get ⟨257, by decide⟩).2
theorem direct00389_check : direct00389.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨257, by decide⟩

def direct00391 : DirectRecord := (checkedDirect000.get ⟨258, by decide⟩).2
theorem direct00391_check : direct00391.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨258, by decide⟩

def direct00392 : DirectRecord := (checkedDirect000.get ⟨259, by decide⟩).2
theorem direct00392_check : direct00392.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨259, by decide⟩

def direct00393 : DirectRecord := (checkedDirect000.get ⟨260, by decide⟩).2
theorem direct00393_check : direct00393.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨260, by decide⟩

def direct00396 : DirectRecord := (checkedDirect000.get ⟨261, by decide⟩).2
theorem direct00396_check : direct00396.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨261, by decide⟩

def direct00397 : DirectRecord := (checkedDirect000.get ⟨262, by decide⟩).2
theorem direct00397_check : direct00397.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨262, by decide⟩

def direct00398 : DirectRecord := (checkedDirect000.get ⟨263, by decide⟩).2
theorem direct00398_check : direct00398.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨263, by decide⟩

def direct00399 : DirectRecord := (checkedDirect000.get ⟨264, by decide⟩).2
theorem direct00399_check : direct00399.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨264, by decide⟩

def direct00400 : DirectRecord := (checkedDirect000.get ⟨265, by decide⟩).2
theorem direct00400_check : direct00400.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨265, by decide⟩

def direct00401 : DirectRecord := (checkedDirect000.get ⟨266, by decide⟩).2
theorem direct00401_check : direct00401.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨266, by decide⟩

def direct00402 : DirectRecord := (checkedDirect000.get ⟨267, by decide⟩).2
theorem direct00402_check : direct00402.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨267, by decide⟩

def direct00403 : DirectRecord := (checkedDirect000.get ⟨268, by decide⟩).2
theorem direct00403_check : direct00403.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨268, by decide⟩

def direct00404 : DirectRecord := (checkedDirect000.get ⟨269, by decide⟩).2
theorem direct00404_check : direct00404.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨269, by decide⟩

def direct00405 : DirectRecord := (checkedDirect000.get ⟨270, by decide⟩).2
theorem direct00405_check : direct00405.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨270, by decide⟩

def direct00406 : DirectRecord := (checkedDirect000.get ⟨271, by decide⟩).2
theorem direct00406_check : direct00406.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨271, by decide⟩

def direct00408 : DirectRecord := (checkedDirect000.get ⟨272, by decide⟩).2
theorem direct00408_check : direct00408.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨272, by decide⟩

def direct00409 : DirectRecord := (checkedDirect000.get ⟨273, by decide⟩).2
theorem direct00409_check : direct00409.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨273, by decide⟩

def direct00411 : DirectRecord := (checkedDirect000.get ⟨274, by decide⟩).2
theorem direct00411_check : direct00411.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨274, by decide⟩

def direct00412 : DirectRecord := (checkedDirect000.get ⟨275, by decide⟩).2
theorem direct00412_check : direct00412.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨275, by decide⟩

def direct00414 : DirectRecord := (checkedDirect000.get ⟨276, by decide⟩).2
theorem direct00414_check : direct00414.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨276, by decide⟩

def direct00415 : DirectRecord := (checkedDirect000.get ⟨277, by decide⟩).2
theorem direct00415_check : direct00415.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨277, by decide⟩

def direct00419 : DirectRecord := (checkedDirect000.get ⟨278, by decide⟩).2
theorem direct00419_check : direct00419.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨278, by decide⟩

def direct00422 : DirectRecord := (checkedDirect000.get ⟨279, by decide⟩).2
theorem direct00422_check : direct00422.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨279, by decide⟩

def direct00423 : DirectRecord := (checkedDirect000.get ⟨280, by decide⟩).2
theorem direct00423_check : direct00423.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨280, by decide⟩

def direct00424 : DirectRecord := (checkedDirect000.get ⟨281, by decide⟩).2
theorem direct00424_check : direct00424.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨281, by decide⟩

def direct00426 : DirectRecord := (checkedDirect000.get ⟨282, by decide⟩).2
theorem direct00426_check : direct00426.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨282, by decide⟩

def direct00428 : DirectRecord := (checkedDirect000.get ⟨283, by decide⟩).2
theorem direct00428_check : direct00428.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨283, by decide⟩

def direct00429 : DirectRecord := (checkedDirect000.get ⟨284, by decide⟩).2
theorem direct00429_check : direct00429.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨284, by decide⟩

def direct00430 : DirectRecord := (checkedDirect000.get ⟨285, by decide⟩).2
theorem direct00430_check : direct00430.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨285, by decide⟩

def direct00431 : DirectRecord := (checkedDirect000.get ⟨286, by decide⟩).2
theorem direct00431_check : direct00431.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨286, by decide⟩

def direct00432 : DirectRecord := (checkedDirect000.get ⟨287, by decide⟩).2
theorem direct00432_check : direct00432.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨287, by decide⟩

def direct00433 : DirectRecord := (checkedDirect000.get ⟨288, by decide⟩).2
theorem direct00433_check : direct00433.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨288, by decide⟩

def direct00434 : DirectRecord := (checkedDirect000.get ⟨289, by decide⟩).2
theorem direct00434_check : direct00434.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨289, by decide⟩

def direct00435 : DirectRecord := (checkedDirect000.get ⟨290, by decide⟩).2
theorem direct00435_check : direct00435.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨290, by decide⟩

def direct00437 : DirectRecord := (checkedDirect000.get ⟨291, by decide⟩).2
theorem direct00437_check : direct00437.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨291, by decide⟩

def direct00438 : DirectRecord := (checkedDirect000.get ⟨292, by decide⟩).2
theorem direct00438_check : direct00438.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨292, by decide⟩

def direct00440 : DirectRecord := (checkedDirect000.get ⟨293, by decide⟩).2
theorem direct00440_check : direct00440.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨293, by decide⟩

def direct00443 : DirectRecord := (checkedDirect000.get ⟨294, by decide⟩).2
theorem direct00443_check : direct00443.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨294, by decide⟩

def direct00444 : DirectRecord := (checkedDirect000.get ⟨295, by decide⟩).2
theorem direct00444_check : direct00444.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨295, by decide⟩

def direct00446 : DirectRecord := (checkedDirect000.get ⟨296, by decide⟩).2
theorem direct00446_check : direct00446.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨296, by decide⟩

def direct00447 : DirectRecord := (checkedDirect000.get ⟨297, by decide⟩).2
theorem direct00447_check : direct00447.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨297, by decide⟩

def direct00448 : DirectRecord := (checkedDirect000.get ⟨298, by decide⟩).2
theorem direct00448_check : direct00448.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨298, by decide⟩

def direct00450 : DirectRecord := (checkedDirect000.get ⟨299, by decide⟩).2
theorem direct00450_check : direct00450.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨299, by decide⟩

def direct00451 : DirectRecord := (checkedDirect000.get ⟨300, by decide⟩).2
theorem direct00451_check : direct00451.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨300, by decide⟩

def direct00453 : DirectRecord := (checkedDirect000.get ⟨301, by decide⟩).2
theorem direct00453_check : direct00453.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨301, by decide⟩

def direct00454 : DirectRecord := (checkedDirect000.get ⟨302, by decide⟩).2
theorem direct00454_check : direct00454.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨302, by decide⟩

def direct00455 : DirectRecord := (checkedDirect000.get ⟨303, by decide⟩).2
theorem direct00455_check : direct00455.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨303, by decide⟩

def direct00457 : DirectRecord := (checkedDirect000.get ⟨304, by decide⟩).2
theorem direct00457_check : direct00457.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨304, by decide⟩

def direct00458 : DirectRecord := (checkedDirect000.get ⟨305, by decide⟩).2
theorem direct00458_check : direct00458.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨305, by decide⟩

def direct00459 : DirectRecord := (checkedDirect000.get ⟨306, by decide⟩).2
theorem direct00459_check : direct00459.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨306, by decide⟩

def direct00461 : DirectRecord := (checkedDirect000.get ⟨307, by decide⟩).2
theorem direct00461_check : direct00461.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨307, by decide⟩

def direct00462 : DirectRecord := (checkedDirect000.get ⟨308, by decide⟩).2
theorem direct00462_check : direct00462.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨308, by decide⟩

def direct00463 : DirectRecord := (checkedDirect000.get ⟨309, by decide⟩).2
theorem direct00463_check : direct00463.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨309, by decide⟩

def direct00464 : DirectRecord := (checkedDirect000.get ⟨310, by decide⟩).2
theorem direct00464_check : direct00464.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨310, by decide⟩

def direct00465 : DirectRecord := (checkedDirect000.get ⟨311, by decide⟩).2
theorem direct00465_check : direct00465.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨311, by decide⟩

def direct00468 : DirectRecord := (checkedDirect000.get ⟨312, by decide⟩).2
theorem direct00468_check : direct00468.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨312, by decide⟩

def direct00469 : DirectRecord := (checkedDirect000.get ⟨313, by decide⟩).2
theorem direct00469_check : direct00469.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨313, by decide⟩

def direct00470 : DirectRecord := (checkedDirect000.get ⟨314, by decide⟩).2
theorem direct00470_check : direct00470.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨314, by decide⟩

def direct00473 : DirectRecord := (checkedDirect000.get ⟨315, by decide⟩).2
theorem direct00473_check : direct00473.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨315, by decide⟩

def direct00474 : DirectRecord := (checkedDirect000.get ⟨316, by decide⟩).2
theorem direct00474_check : direct00474.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨316, by decide⟩

def direct00475 : DirectRecord := (checkedDirect000.get ⟨317, by decide⟩).2
theorem direct00475_check : direct00475.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨317, by decide⟩

def direct00476 : DirectRecord := (checkedDirect000.get ⟨318, by decide⟩).2
theorem direct00476_check : direct00476.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨318, by decide⟩

def direct00478 : DirectRecord := (checkedDirect000.get ⟨319, by decide⟩).2
theorem direct00478_check : direct00478.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨319, by decide⟩

def direct00479 : DirectRecord := (checkedDirect000.get ⟨320, by decide⟩).2
theorem direct00479_check : direct00479.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨320, by decide⟩

def direct00480 : DirectRecord := (checkedDirect000.get ⟨321, by decide⟩).2
theorem direct00480_check : direct00480.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨321, by decide⟩

def direct00481 : DirectRecord := (checkedDirect000.get ⟨322, by decide⟩).2
theorem direct00481_check : direct00481.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨322, by decide⟩

def direct00482 : DirectRecord := (checkedDirect000.get ⟨323, by decide⟩).2
theorem direct00482_check : direct00482.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨323, by decide⟩

def direct00483 : DirectRecord := (checkedDirect000.get ⟨324, by decide⟩).2
theorem direct00483_check : direct00483.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨324, by decide⟩

def direct00484 : DirectRecord := (checkedDirect000.get ⟨325, by decide⟩).2
theorem direct00484_check : direct00484.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨325, by decide⟩

def direct00485 : DirectRecord := (checkedDirect000.get ⟨326, by decide⟩).2
theorem direct00485_check : direct00485.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨326, by decide⟩

def direct00487 : DirectRecord := (checkedDirect000.get ⟨327, by decide⟩).2
theorem direct00487_check : direct00487.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨327, by decide⟩

def direct00488 : DirectRecord := (checkedDirect000.get ⟨328, by decide⟩).2
theorem direct00488_check : direct00488.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨328, by decide⟩

def direct00489 : DirectRecord := (checkedDirect000.get ⟨329, by decide⟩).2
theorem direct00489_check : direct00489.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨329, by decide⟩

def direct00490 : DirectRecord := (checkedDirect000.get ⟨330, by decide⟩).2
theorem direct00490_check : direct00490.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨330, by decide⟩

def direct00491 : DirectRecord := (checkedDirect000.get ⟨331, by decide⟩).2
theorem direct00491_check : direct00491.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨331, by decide⟩

def direct00492 : DirectRecord := (checkedDirect000.get ⟨332, by decide⟩).2
theorem direct00492_check : direct00492.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨332, by decide⟩

def direct00493 : DirectRecord := (checkedDirect000.get ⟨333, by decide⟩).2
theorem direct00493_check : direct00493.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨333, by decide⟩

def direct00495 : DirectRecord := (checkedDirect000.get ⟨334, by decide⟩).2
theorem direct00495_check : direct00495.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨334, by decide⟩

def direct00496 : DirectRecord := (checkedDirect000.get ⟨335, by decide⟩).2
theorem direct00496_check : direct00496.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨335, by decide⟩

def direct00497 : DirectRecord := (checkedDirect000.get ⟨336, by decide⟩).2
theorem direct00497_check : direct00497.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨336, by decide⟩

def direct00498 : DirectRecord := (checkedDirect000.get ⟨337, by decide⟩).2
theorem direct00498_check : direct00498.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨337, by decide⟩

def direct00499 : DirectRecord := (checkedDirect000.get ⟨338, by decide⟩).2
theorem direct00499_check : direct00499.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨338, by decide⟩

def direct00500 : DirectRecord := (checkedDirect000.get ⟨339, by decide⟩).2
theorem direct00500_check : direct00500.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨339, by decide⟩

def direct00501 : DirectRecord := (checkedDirect000.get ⟨340, by decide⟩).2
theorem direct00501_check : direct00501.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨340, by decide⟩

def direct00502 : DirectRecord := (checkedDirect000.get ⟨341, by decide⟩).2
theorem direct00502_check : direct00502.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨341, by decide⟩

def direct00503 : DirectRecord := (checkedDirect000.get ⟨342, by decide⟩).2
theorem direct00503_check : direct00503.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨342, by decide⟩

def direct00504 : DirectRecord := (checkedDirect000.get ⟨343, by decide⟩).2
theorem direct00504_check : direct00504.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨343, by decide⟩

def direct00505 : DirectRecord := (checkedDirect000.get ⟨344, by decide⟩).2
theorem direct00505_check : direct00505.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨344, by decide⟩

def direct00507 : DirectRecord := (checkedDirect000.get ⟨345, by decide⟩).2
theorem direct00507_check : direct00507.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨345, by decide⟩

def direct00509 : DirectRecord := (checkedDirect000.get ⟨346, by decide⟩).2
theorem direct00509_check : direct00509.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨346, by decide⟩

def direct00511 : DirectRecord := (checkedDirect000.get ⟨347, by decide⟩).2
theorem direct00511_check : direct00511.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨347, by decide⟩

def direct00512 : DirectRecord := (checkedDirect000.get ⟨348, by decide⟩).2
theorem direct00512_check : direct00512.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨348, by decide⟩

def direct00514 : DirectRecord := (checkedDirect000.get ⟨349, by decide⟩).2
theorem direct00514_check : direct00514.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨349, by decide⟩

def direct00515 : DirectRecord := (checkedDirect000.get ⟨350, by decide⟩).2
theorem direct00515_check : direct00515.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨350, by decide⟩

def direct00516 : DirectRecord := (checkedDirect000.get ⟨351, by decide⟩).2
theorem direct00516_check : direct00516.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨351, by decide⟩

def direct00517 : DirectRecord := (checkedDirect000.get ⟨352, by decide⟩).2
theorem direct00517_check : direct00517.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨352, by decide⟩

def direct00518 : DirectRecord := (checkedDirect000.get ⟨353, by decide⟩).2
theorem direct00518_check : direct00518.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨353, by decide⟩

def direct00519 : DirectRecord := (checkedDirect000.get ⟨354, by decide⟩).2
theorem direct00519_check : direct00519.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨354, by decide⟩

def direct00520 : DirectRecord := (checkedDirect000.get ⟨355, by decide⟩).2
theorem direct00520_check : direct00520.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨355, by decide⟩

def direct00521 : DirectRecord := (checkedDirect000.get ⟨356, by decide⟩).2
theorem direct00521_check : direct00521.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨356, by decide⟩

def direct00522 : DirectRecord := (checkedDirect000.get ⟨357, by decide⟩).2
theorem direct00522_check : direct00522.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨357, by decide⟩

def direct00523 : DirectRecord := (checkedDirect000.get ⟨358, by decide⟩).2
theorem direct00523_check : direct00523.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨358, by decide⟩

def direct00524 : DirectRecord := (checkedDirect000.get ⟨359, by decide⟩).2
theorem direct00524_check : direct00524.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨359, by decide⟩

def direct00525 : DirectRecord := (checkedDirect000.get ⟨360, by decide⟩).2
theorem direct00525_check : direct00525.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨360, by decide⟩

def direct00526 : DirectRecord := (checkedDirect000.get ⟨361, by decide⟩).2
theorem direct00526_check : direct00526.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨361, by decide⟩

def direct00527 : DirectRecord := (checkedDirect000.get ⟨362, by decide⟩).2
theorem direct00527_check : direct00527.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨362, by decide⟩

def direct00528 : DirectRecord := (checkedDirect000.get ⟨363, by decide⟩).2
theorem direct00528_check : direct00528.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨363, by decide⟩

def direct00529 : DirectRecord := (checkedDirect000.get ⟨364, by decide⟩).2
theorem direct00529_check : direct00529.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨364, by decide⟩

def direct00530 : DirectRecord := (checkedDirect000.get ⟨365, by decide⟩).2
theorem direct00530_check : direct00530.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨365, by decide⟩

def direct00531 : DirectRecord := (checkedDirect000.get ⟨366, by decide⟩).2
theorem direct00531_check : direct00531.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨366, by decide⟩

def direct00532 : DirectRecord := (checkedDirect000.get ⟨367, by decide⟩).2
theorem direct00532_check : direct00532.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨367, by decide⟩

def direct00533 : DirectRecord := (checkedDirect000.get ⟨368, by decide⟩).2
theorem direct00533_check : direct00533.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨368, by decide⟩

def direct00534 : DirectRecord := (checkedDirect000.get ⟨369, by decide⟩).2
theorem direct00534_check : direct00534.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨369, by decide⟩

def direct00535 : DirectRecord := (checkedDirect000.get ⟨370, by decide⟩).2
theorem direct00535_check : direct00535.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨370, by decide⟩

def direct00537 : DirectRecord := (checkedDirect000.get ⟨371, by decide⟩).2
theorem direct00537_check : direct00537.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨371, by decide⟩

def direct00539 : DirectRecord := (checkedDirect000.get ⟨372, by decide⟩).2
theorem direct00539_check : direct00539.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨372, by decide⟩

def direct00540 : DirectRecord := (checkedDirect000.get ⟨373, by decide⟩).2
theorem direct00540_check : direct00540.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨373, by decide⟩

def direct00541 : DirectRecord := (checkedDirect000.get ⟨374, by decide⟩).2
theorem direct00541_check : direct00541.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨374, by decide⟩

def direct00543 : DirectRecord := (checkedDirect000.get ⟨375, by decide⟩).2
theorem direct00543_check : direct00543.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨375, by decide⟩

def direct00544 : DirectRecord := (checkedDirect000.get ⟨376, by decide⟩).2
theorem direct00544_check : direct00544.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨376, by decide⟩

def direct00546 : DirectRecord := (checkedDirect000.get ⟨377, by decide⟩).2
theorem direct00546_check : direct00546.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨377, by decide⟩

def direct00547 : DirectRecord := (checkedDirect000.get ⟨378, by decide⟩).2
theorem direct00547_check : direct00547.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨378, by decide⟩

def direct00548 : DirectRecord := (checkedDirect000.get ⟨379, by decide⟩).2
theorem direct00548_check : direct00548.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨379, by decide⟩

def direct00549 : DirectRecord := (checkedDirect000.get ⟨380, by decide⟩).2
theorem direct00549_check : direct00549.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨380, by decide⟩

def direct00550 : DirectRecord := (checkedDirect000.get ⟨381, by decide⟩).2
theorem direct00550_check : direct00550.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨381, by decide⟩

def direct00551 : DirectRecord := (checkedDirect000.get ⟨382, by decide⟩).2
theorem direct00551_check : direct00551.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨382, by decide⟩

def direct00552 : DirectRecord := (checkedDirect000.get ⟨383, by decide⟩).2
theorem direct00552_check : direct00552.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨383, by decide⟩

def direct00553 : DirectRecord := (checkedDirect000.get ⟨384, by decide⟩).2
theorem direct00553_check : direct00553.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨384, by decide⟩

def direct00554 : DirectRecord := (checkedDirect000.get ⟨385, by decide⟩).2
theorem direct00554_check : direct00554.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨385, by decide⟩

def direct00555 : DirectRecord := (checkedDirect000.get ⟨386, by decide⟩).2
theorem direct00555_check : direct00555.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨386, by decide⟩

def direct00556 : DirectRecord := (checkedDirect000.get ⟨387, by decide⟩).2
theorem direct00556_check : direct00556.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨387, by decide⟩

def direct00557 : DirectRecord := (checkedDirect000.get ⟨388, by decide⟩).2
theorem direct00557_check : direct00557.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨388, by decide⟩

def direct00558 : DirectRecord := (checkedDirect000.get ⟨389, by decide⟩).2
theorem direct00558_check : direct00558.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨389, by decide⟩

def direct00559 : DirectRecord := (checkedDirect000.get ⟨390, by decide⟩).2
theorem direct00559_check : direct00559.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨390, by decide⟩

def direct00560 : DirectRecord := (checkedDirect000.get ⟨391, by decide⟩).2
theorem direct00560_check : direct00560.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨391, by decide⟩

def direct00562 : DirectRecord := (checkedDirect000.get ⟨392, by decide⟩).2
theorem direct00562_check : direct00562.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨392, by decide⟩

def direct00563 : DirectRecord := (checkedDirect000.get ⟨393, by decide⟩).2
theorem direct00563_check : direct00563.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨393, by decide⟩

def direct00564 : DirectRecord := (checkedDirect000.get ⟨394, by decide⟩).2
theorem direct00564_check : direct00564.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨394, by decide⟩

def direct00565 : DirectRecord := (checkedDirect000.get ⟨395, by decide⟩).2
theorem direct00565_check : direct00565.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨395, by decide⟩

def direct00566 : DirectRecord := (checkedDirect000.get ⟨396, by decide⟩).2
theorem direct00566_check : direct00566.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨396, by decide⟩

def direct00567 : DirectRecord := (checkedDirect000.get ⟨397, by decide⟩).2
theorem direct00567_check : direct00567.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨397, by decide⟩

def direct00568 : DirectRecord := (checkedDirect000.get ⟨398, by decide⟩).2
theorem direct00568_check : direct00568.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨398, by decide⟩

def direct00569 : DirectRecord := (checkedDirect000.get ⟨399, by decide⟩).2
theorem direct00569_check : direct00569.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨399, by decide⟩

def direct00571 : DirectRecord := (checkedDirect000.get ⟨400, by decide⟩).2
theorem direct00571_check : direct00571.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨400, by decide⟩

def direct00572 : DirectRecord := (checkedDirect000.get ⟨401, by decide⟩).2
theorem direct00572_check : direct00572.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨401, by decide⟩

def direct00573 : DirectRecord := (checkedDirect000.get ⟨402, by decide⟩).2
theorem direct00573_check : direct00573.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨402, by decide⟩

def direct00574 : DirectRecord := (checkedDirect000.get ⟨403, by decide⟩).2
theorem direct00574_check : direct00574.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨403, by decide⟩

def direct00575 : DirectRecord := (checkedDirect000.get ⟨404, by decide⟩).2
theorem direct00575_check : direct00575.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨404, by decide⟩

def direct00577 : DirectRecord := (checkedDirect000.get ⟨405, by decide⟩).2
theorem direct00577_check : direct00577.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨405, by decide⟩

def direct00578 : DirectRecord := (checkedDirect000.get ⟨406, by decide⟩).2
theorem direct00578_check : direct00578.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨406, by decide⟩

def direct00579 : DirectRecord := (checkedDirect000.get ⟨407, by decide⟩).2
theorem direct00579_check : direct00579.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨407, by decide⟩

def direct00580 : DirectRecord := (checkedDirect000.get ⟨408, by decide⟩).2
theorem direct00580_check : direct00580.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨408, by decide⟩

def direct00581 : DirectRecord := (checkedDirect000.get ⟨409, by decide⟩).2
theorem direct00581_check : direct00581.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨409, by decide⟩

def direct00583 : DirectRecord := (checkedDirect000.get ⟨410, by decide⟩).2
theorem direct00583_check : direct00583.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨410, by decide⟩

def direct00584 : DirectRecord := (checkedDirect000.get ⟨411, by decide⟩).2
theorem direct00584_check : direct00584.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨411, by decide⟩

def direct00586 : DirectRecord := (checkedDirect000.get ⟨412, by decide⟩).2
theorem direct00586_check : direct00586.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨412, by decide⟩

def direct00593 : DirectRecord := (checkedDirect000.get ⟨413, by decide⟩).2
theorem direct00593_check : direct00593.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨413, by decide⟩

def direct00595 : DirectRecord := (checkedDirect000.get ⟨414, by decide⟩).2
theorem direct00595_check : direct00595.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨414, by decide⟩

def direct00598 : DirectRecord := (checkedDirect000.get ⟨415, by decide⟩).2
theorem direct00598_check : direct00598.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨415, by decide⟩

def direct00599 : DirectRecord := (checkedDirect000.get ⟨416, by decide⟩).2
theorem direct00599_check : direct00599.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨416, by decide⟩

def direct00603 : DirectRecord := (checkedDirect000.get ⟨417, by decide⟩).2
theorem direct00603_check : direct00603.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨417, by decide⟩

def direct00605 : DirectRecord := (checkedDirect000.get ⟨418, by decide⟩).2
theorem direct00605_check : direct00605.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨418, by decide⟩

def direct00608 : DirectRecord := (checkedDirect000.get ⟨419, by decide⟩).2
theorem direct00608_check : direct00608.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨419, by decide⟩

def direct00611 : DirectRecord := (checkedDirect000.get ⟨420, by decide⟩).2
theorem direct00611_check : direct00611.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨420, by decide⟩

def direct00614 : DirectRecord := (checkedDirect000.get ⟨421, by decide⟩).2
theorem direct00614_check : direct00614.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨421, by decide⟩

def direct00615 : DirectRecord := (checkedDirect000.get ⟨422, by decide⟩).2
theorem direct00615_check : direct00615.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨422, by decide⟩

def direct00616 : DirectRecord := (checkedDirect000.get ⟨423, by decide⟩).2
theorem direct00616_check : direct00616.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨423, by decide⟩

def direct00617 : DirectRecord := (checkedDirect000.get ⟨424, by decide⟩).2
theorem direct00617_check : direct00617.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨424, by decide⟩

def direct00622 : DirectRecord := (checkedDirect000.get ⟨425, by decide⟩).2
theorem direct00622_check : direct00622.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨425, by decide⟩

def direct00624 : DirectRecord := (checkedDirect000.get ⟨426, by decide⟩).2
theorem direct00624_check : direct00624.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨426, by decide⟩

def direct00625 : DirectRecord := (checkedDirect000.get ⟨427, by decide⟩).2
theorem direct00625_check : direct00625.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨427, by decide⟩

def direct00627 : DirectRecord := (checkedDirect000.get ⟨428, by decide⟩).2
theorem direct00627_check : direct00627.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨428, by decide⟩

def direct00630 : DirectRecord := (checkedDirect000.get ⟨429, by decide⟩).2
theorem direct00630_check : direct00630.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨429, by decide⟩

def direct00632 : DirectRecord := (checkedDirect000.get ⟨430, by decide⟩).2
theorem direct00632_check : direct00632.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨430, by decide⟩

def direct00633 : DirectRecord := (checkedDirect000.get ⟨431, by decide⟩).2
theorem direct00633_check : direct00633.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨431, by decide⟩

def direct00634 : DirectRecord := (checkedDirect000.get ⟨432, by decide⟩).2
theorem direct00634_check : direct00634.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨432, by decide⟩

def direct00637 : DirectRecord := (checkedDirect000.get ⟨433, by decide⟩).2
theorem direct00637_check : direct00637.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨433, by decide⟩

def direct00639 : DirectRecord := (checkedDirect000.get ⟨434, by decide⟩).2
theorem direct00639_check : direct00639.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨434, by decide⟩

def direct00640 : DirectRecord := (checkedDirect000.get ⟨435, by decide⟩).2
theorem direct00640_check : direct00640.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨435, by decide⟩

def direct00642 : DirectRecord := (checkedDirect000.get ⟨436, by decide⟩).2
theorem direct00642_check : direct00642.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨436, by decide⟩

def direct00643 : DirectRecord := (checkedDirect000.get ⟨437, by decide⟩).2
theorem direct00643_check : direct00643.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨437, by decide⟩

def direct00644 : DirectRecord := (checkedDirect000.get ⟨438, by decide⟩).2
theorem direct00644_check : direct00644.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨438, by decide⟩

def direct00645 : DirectRecord := (checkedDirect000.get ⟨439, by decide⟩).2
theorem direct00645_check : direct00645.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨439, by decide⟩

def direct00646 : DirectRecord := (checkedDirect000.get ⟨440, by decide⟩).2
theorem direct00646_check : direct00646.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨440, by decide⟩

def direct00648 : DirectRecord := (checkedDirect000.get ⟨441, by decide⟩).2
theorem direct00648_check : direct00648.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨441, by decide⟩

def direct00650 : DirectRecord := (checkedDirect000.get ⟨442, by decide⟩).2
theorem direct00650_check : direct00650.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨442, by decide⟩

def direct00651 : DirectRecord := (checkedDirect000.get ⟨443, by decide⟩).2
theorem direct00651_check : direct00651.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨443, by decide⟩

def direct00652 : DirectRecord := (checkedDirect000.get ⟨444, by decide⟩).2
theorem direct00652_check : direct00652.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨444, by decide⟩

def direct00653 : DirectRecord := (checkedDirect000.get ⟨445, by decide⟩).2
theorem direct00653_check : direct00653.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨445, by decide⟩

def direct00654 : DirectRecord := (checkedDirect000.get ⟨446, by decide⟩).2
theorem direct00654_check : direct00654.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨446, by decide⟩

def direct00655 : DirectRecord := (checkedDirect000.get ⟨447, by decide⟩).2
theorem direct00655_check : direct00655.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨447, by decide⟩

def direct00657 : DirectRecord := (checkedDirect000.get ⟨448, by decide⟩).2
theorem direct00657_check : direct00657.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨448, by decide⟩

def direct00658 : DirectRecord := (checkedDirect000.get ⟨449, by decide⟩).2
theorem direct00658_check : direct00658.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨449, by decide⟩

def direct00659 : DirectRecord := (checkedDirect000.get ⟨450, by decide⟩).2
theorem direct00659_check : direct00659.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨450, by decide⟩

def direct00660 : DirectRecord := (checkedDirect000.get ⟨451, by decide⟩).2
theorem direct00660_check : direct00660.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨451, by decide⟩

def direct00661 : DirectRecord := (checkedDirect000.get ⟨452, by decide⟩).2
theorem direct00661_check : direct00661.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨452, by decide⟩

def direct00663 : DirectRecord := (checkedDirect000.get ⟨453, by decide⟩).2
theorem direct00663_check : direct00663.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨453, by decide⟩

def direct00664 : DirectRecord := (checkedDirect000.get ⟨454, by decide⟩).2
theorem direct00664_check : direct00664.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨454, by decide⟩

def direct00665 : DirectRecord := (checkedDirect000.get ⟨455, by decide⟩).2
theorem direct00665_check : direct00665.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨455, by decide⟩

def direct00666 : DirectRecord := (checkedDirect000.get ⟨456, by decide⟩).2
theorem direct00666_check : direct00666.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨456, by decide⟩

def direct00667 : DirectRecord := (checkedDirect000.get ⟨457, by decide⟩).2
theorem direct00667_check : direct00667.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨457, by decide⟩

def direct00668 : DirectRecord := (checkedDirect000.get ⟨458, by decide⟩).2
theorem direct00668_check : direct00668.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨458, by decide⟩

def direct00671 : DirectRecord := (checkedDirect000.get ⟨459, by decide⟩).2
theorem direct00671_check : direct00671.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨459, by decide⟩

def direct00672 : DirectRecord := (checkedDirect000.get ⟨460, by decide⟩).2
theorem direct00672_check : direct00672.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨460, by decide⟩

def direct00673 : DirectRecord := (checkedDirect000.get ⟨461, by decide⟩).2
theorem direct00673_check : direct00673.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨461, by decide⟩

def direct00674 : DirectRecord := (checkedDirect000.get ⟨462, by decide⟩).2
theorem direct00674_check : direct00674.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨462, by decide⟩

def direct00676 : DirectRecord := (checkedDirect000.get ⟨463, by decide⟩).2
theorem direct00676_check : direct00676.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨463, by decide⟩

def direct00678 : DirectRecord := (checkedDirect000.get ⟨464, by decide⟩).2
theorem direct00678_check : direct00678.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨464, by decide⟩

def direct00679 : DirectRecord := (checkedDirect000.get ⟨465, by decide⟩).2
theorem direct00679_check : direct00679.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨465, by decide⟩

def direct00681 : DirectRecord := (checkedDirect000.get ⟨466, by decide⟩).2
theorem direct00681_check : direct00681.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨466, by decide⟩

def direct00682 : DirectRecord := (checkedDirect000.get ⟨467, by decide⟩).2
theorem direct00682_check : direct00682.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨467, by decide⟩

def direct00684 : DirectRecord := (checkedDirect000.get ⟨468, by decide⟩).2
theorem direct00684_check : direct00684.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨468, by decide⟩

def direct00685 : DirectRecord := (checkedDirect000.get ⟨469, by decide⟩).2
theorem direct00685_check : direct00685.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨469, by decide⟩

def direct00687 : DirectRecord := (checkedDirect000.get ⟨470, by decide⟩).2
theorem direct00687_check : direct00687.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨470, by decide⟩

def direct00689 : DirectRecord := (checkedDirect000.get ⟨471, by decide⟩).2
theorem direct00689_check : direct00689.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨471, by decide⟩

def direct00690 : DirectRecord := (checkedDirect000.get ⟨472, by decide⟩).2
theorem direct00690_check : direct00690.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨472, by decide⟩

def direct00691 : DirectRecord := (checkedDirect000.get ⟨473, by decide⟩).2
theorem direct00691_check : direct00691.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨473, by decide⟩

def direct00692 : DirectRecord := (checkedDirect000.get ⟨474, by decide⟩).2
theorem direct00692_check : direct00692.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨474, by decide⟩

def direct00694 : DirectRecord := (checkedDirect000.get ⟨475, by decide⟩).2
theorem direct00694_check : direct00694.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨475, by decide⟩

def direct00695 : DirectRecord := (checkedDirect000.get ⟨476, by decide⟩).2
theorem direct00695_check : direct00695.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨476, by decide⟩

def direct00696 : DirectRecord := (checkedDirect000.get ⟨477, by decide⟩).2
theorem direct00696_check : direct00696.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨477, by decide⟩

def direct00697 : DirectRecord := (checkedDirect000.get ⟨478, by decide⟩).2
theorem direct00697_check : direct00697.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨478, by decide⟩

def direct00699 : DirectRecord := (checkedDirect000.get ⟨479, by decide⟩).2
theorem direct00699_check : direct00699.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect000 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
