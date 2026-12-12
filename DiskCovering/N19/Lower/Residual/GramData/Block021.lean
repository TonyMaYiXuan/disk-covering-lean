module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N19.Lower.Residual.GramData.Codec
public import DiskCovering.N19.Lower.Residual.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N19.Lower.Residual.GramData.Codec
meta import DiskCovering.N19.Lower.Residual.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block021
open DiskCovering.N19.Lower.Residual.Hexagon.HalfInput DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec

private def payload : Exact.Certificate.CompactStream.Payload :=
  ⟨7155, r"4FOX@2k1BR:y&?BsDK09fCstOfOneZ0q(WRU$2CKzTSv]lIVZ^*TR4%&9cBRiL[(@2Lk]T9~&46MMFd)24hxa=f[v_WCMT#81!%e10W6nAU*j&03HAXxdqcGOL0Yn8jx.K#C6-[@o,49jV5scKWvZyBHWnKNDeYNVgcXG34SpbID]:b;*MBK[&7-%0@,dsPRHY?[Vv0yFUlKK;EntWNXFgEM%]b02+JVuj6z^:hI,Hd5Qw/6rAPqQVn71IvVR7om-[R,+_2OwPvcUhrAge=@mI?GQYDg.:f@@1puhxjyhw*s2n1jNkO1r]6o3LW0x*FF],8&IfbSR,Nq@[:P#Dy#0KMGSi~zKifrs%BxIziINVXM7&14OYI-B!QN/C9$5]XEpB@cT~Bm]UxvVndbAfb/^CO[r^C,iDY07mX:eS]0~iwOiEW3&u[.5DOtjc33=l98a4-swkm0Q+bx;0NuO7k.XT:UjX=b:g(gByetA(eE9g,QxPDY;=7:=[/f[B(V#!BH[uPBuMr1U@#gm04Td&13mC3goF*34j:K&5OsG/?[T%O08K?aPrf]a1[]FW.Ts55z!-8b.zv]?LPrb0CRWS9Mp#/XK?h4gQEh+dQUK-7]@wzpRrT!O-nEo1:d,J;5zf+!z*mux1B0%#,7i1@1el~Af&4KwG;-)ojP;)2=PTj^)x6!3DBy/QdDD/jn/,v?5V8Eot9ylToU~4ICnBvCEMFQF]%T:Tld2_auAXBEBh-]=U^3l7a&wJuwba&K:wBfDe=kg)$z3470fml8]lForEw3pF@%DI(yrVzqARg!nEG3jcQd?b^Q$a[a=rGJoa@wZp]+8inVnhG@fi=I8iukU2FbP(:D-BuP4iG+5FSP*CV,o+8=&CWN$dwU=6Ln)l02/S?IM&a6beHkRVL$ZEgp[::9TQZ%B6NWd9W^K-NLB.B0KN:ZZ8Oo-F]5Wp;u1PWD6h6ha3F9=PP4edivmp%-q2?iRszOI$pUHv6hBAY0ptH0*VVYONo=G+@yuQ0,*AsK,a[tjCzdb$cwN1/AUiDRTWEXpr_@FJRw5W:qUX$-Jjo1(T=0Lp1lp.H^5+,W=%Z3[fqg?&dv0],gp?jxyWWPb=p#Yb2[Z)q7^I[gA]GixJP5EtY)W#Z9rw&PYk$%7+m/ZfZES/r(4v5dU)mD^2;/^35AUDfzf/R@rbE+vJ#-j(Z$-kpC?wVN.M3HcLU7hlScFX^dn&u#vIKjo]XRM87+cFUkoh+A@N#QGsj$f=gg~h.g#sx:%W-RmX~~o#Tk,tp)efQeyeJXSK!#FFSt7vdp=r7min)EJAN+::oK/DpUe#/s4&q?+j:yYqbA0RUGGRT7,rf4sX8~;:WJzz=SxnS73IyWSjr_]pX/ccT5=j8fRDMdi&bq0H3KsM[8(Yk6bgtA^D7yR.U;Emk1X;GQ-,k]6j^=1.-N^qni1ah9cAym~2$tRU]32[m1OESSBBSzGL6t5yvK0.A#?=Po*WVr-0AC]oYY=)b4qsBE2a;4hg/Tbqvc%d)z&mpX?Zn3n+:]~8TzSz[xgNe[jNt@VAntI$UJe/*0Ki6f0K&:FBdB7]H0VjjSf0Qjv)&=K4$R:HNxkwcBSy7z0t3q*$SeQ/aQMJSi1rqA$2toLUtX#lJ.25%gf+oCQ/C+?zyK*)j0lKkzWC~26[^OInl,MqcFPYBLtE)&gfD-kh3_EW0jEBj07?ux!N~z)&EgoYGTFf0]AcL#$MZ0Qm,^5HJm.~E/&gaDZ5Kkbz%~rL3.SVBK12kt481/tNQQBsS5-7^D#aWW;zcidSus2n8.OU&Muaf#?s%MMC*y[z(+~o_3G:2kLgjpJ$/J0JmQkP7N3E*f;aS/ak7ZTkA(NN.:ZFz)lP@j_z$!u1ZG;!NY0XUpW6ZqC80IE8gSUo-3:,4).BgpSOx,TNDY^v),tv~26l[ErL4GXTV$?V[0iHj.19N~alrc3Tj0;V+V$7te0rL*8QdG2b0l&j$9$/c0$1dG,ZQ*L@]i^mXF[H^vY=;9,BAbM9N1z4XZRxtAJfvs.x1;^Y+5@GK,h5WFpCQ^&(=Bwkf;Qa$EhAlnV42UA#F7FKXGhXTa0o$!i4K3T76.^,+?~ik:x-fNSu86I?m4FxFuj[rU-rX~K],U:3KQySm[D-#.Jcwzy1((8018FVEo#UXTapk1MI/g:LK6joT&osu9,ysOpoA7cy%tS$*F2ZDO~?-w(~YtFQXf1+6S4_.0rW~hi6]UWj7NJZ)?kb;4mJVUBt&[fdWD;ZEYy6FFmVA+q(B]ni~uY6kp.xZTS5,=Yl)7eM?Z)I[(:u&Pl8KSEdV3bNY;*^t?YK&h~tv:LtH^xKl0XyjsP8xJ?cVdgeo8W5/;@#&j[_tsT]~exvY9^4It[A(n:=CDHI7vAQ!;(cOcOpsT[-WxvZdJUJyqAWdj+2]VH9_3fKTIG5[p~PCx+_JB$Dq1-b[Y#^k3/8B~s$k#v,c2Ye=zq=fLB2drRIS,[]b01;Ch2:bwELDQxHWMK.z$VuM@GhwM1YDOI5XEK.Ki4b;-Mu6tR1DN/OhcRRPCI!g15eSeQ$/U:M?Z?[Op&_Qo=MHsTR(+t~6Nhs51#xUDuNfrK1IvmKr9c^C01y~RC9:)DRA6vpAPB:FLk^cW:xqf&h#*2liO9ml2m!$P8dr:Ya2t3y2i_;1lnEA)%3jy)+Mkk=B5wn~ekuw65M(A5Q9jEsSt~OATO,+GfMkCDAtGb_fk)q:&,x1?gMoyT(uc]7-b3z[;RW=aiH.Y$xiOi!2;1bN.RKtNWzyAp4oW_/Z$UXsSqfoA00bBy%h2qR6?9!Y6a^YHYfD;Yg#94&r!jhQYmE$lUc8FX,J~ciPjaX77@mg*fL.=Sao&euqyQKO(jg)Pl]$GfF.*E1yctMDB8VQ^B~k1PuSyRahiU;wF+dvSJXsidD3S^VM1a[CZTJ&-E$ac_%y@uPLUE.v7C]v!1U6nqVKx$w4%?:*6.ch[hBS&6aBEr@UYGmqFxcfOu,YNe3Cig$%Daw_BhVTYT.z*tcJDNKoEHN)p;.3dp*@Tw^I?d0&KiH8h.IzK1t*GR+^q~=o;[?%xYYJ5Ei)V#p^Ru#6PdvTh9X0SjEU]#A:mJeavfP5I:ojvH;1hfo0%^LRgM6R2@b.QSusA~!9XVy%AWfhe:xain3)xAcS/F_qtPCa^Mz&_fC3iM(4C+_&@WsTURPY4M+Ee(@x3cQ:4A:IKnBfsE0y[gOlp!jW,xL:,UixgY4a%/S#TaQraBB[KK]Oewg3U31Y_DnX:3?39BB^yKf*uBflB)I0rQss^NZ[DM6ASz0e_Dmeb_.tUD.YyPy^.1l_tH,FR:oz.z,Wn1/F7r5jloV[x0~7qOt1@U-moKBv*=FN+b:D?gQ%QfLX=Pp7$?irtYUq+Z$-s,))UW!Z3h]Iv=jJ)3yj7gCm~Jj/:&Civ#oz*pz?^tRgmHdA(_jvpjJ7-jpB9+_RUs@0Ie8Z/($2=E8LV0.zXceNeD[T2o[n2tFnjj-u7;!SzYs8wYq6pY6:3cQi.umuBkOtBU,^X!+VfWcBWFSMfNL3q+weRJ8JHiH4.RAW#P+l7Xn:ospL3.Pr/Y8)MCv=BaFnDzx+ueOHLb#~ttuG~Oz@myIPO?1-kf+wkT*sr2L:BoMpflIZYuX(gThC&EY)03aaQ4%mu*r*MJjavQS=eWq,kC--@%b@4)T@E#c2Y#D7Krh*aaC2YT7E+#_5SGnqsYx:XHda*il,mo9Vt?0=BFFz3rnqr,9[4~5$quqE&N:zdr6~Pg+li/)c97ZM^MYk/kaDI)yRd8)sys9qX)h)A?mI5eD4a.X)g;y@Nno.A%8Au86Tt?/!7jrOb,T=PV@Ao)9%waqbl,ISd9mD*1kNVEvSxof)sC;9BPIfulS@u0kQ3^T3h4M~9kNW;u08vCznqigb^IdOP+KcM=xeE,j=Fx9:3*+(6F*4!.z+7K^ohh(3B_+983ViUo@)JFn9TC:q6U&yLw_gru(XU@HG-GiG#LNLjyin;m:UNKeE:v2SUXx@4suQogb4A!b[FeQ=orbmVP;&%gm0nr-K?gPOs=EoQsHVuTbsVZTNPOw,B!9Xx3B_^tOVIP8*oiZtHr^7*PSPR/EVy4,Jl_2dtM&aW/U(joz,lAWVge+%S$^==h#fR$k:N^(1T$;b5yNV~w));X0!aq=#mtB(yiw^m:voQeE:v2SUXx@3s_iogazxla[FeQ?orksVP;&)hm0no,K?gPNs=ErRsHe!UbR4QSNqy.-B!0Rw6UyW,K6M-PN/EacVKL=+R_8Dv?-7C+pS):Vft=g~SSHhICh:%r6XApIl?yrC/SdCKTu]f74G.=Pa*Ai)EN_A!ac:VD)aJ,Ly(B,elq5g^Pw-VZ(-..3L4YSFrxx5F4fH$UCp2O.myCArAJd?p9L@SGcsoq:Deg1A329/kwkf&S:^o2xh-~J2SRxAw%3g)sPzJ4x5FiTa]CKlqkog(CIFV2g4:1[y4lA$,r^E$OPyAfMSnxJYl1l&p/$3(T;j1;BKFVk~Gl7eR/Iq(200-xwARVv(s57@$j.*=Elr,B!at]IVObaa-v]jE;0+dK;K*&RFkVFBS;C6O#zQ!8K6KZf-2SfA#F]zaU-GHZ4eMY722?!x&G?DK:JG[9)?RVkixHba%5%?e4y+oLF4aR)653m3LN3-Y,![hdaP#jF,$hqyL!cVtJ,u:tL,%IRR*gZQylIIOqq190Yz!wcK:Wyj8.Ikh+(rpD@+iSSqz7&Fn5hSn60J&H5(8R#&Rd7::R@47UA%P+eEw2(8r3JSG:Y1gT3AQ4T6I;EXJg@+h2*KFkBBZ]&UhggZy#oR0Ici4g03;?zY2X*rTpAqX@Y5d7Q,BMPeEFUMJuA9tevQh~6sJbyPiX._yFW4s;si_GZ$4c*U4*Uiuv6_QmaBzZVlLG=wSf_qiT,#&ZE+8E9GI)^B=dH5P:RxxiwJg-0Z^WyFeNBP=9Zav6I?F49D4m0smOOwGH4w9jxlLKVFi^(lW_k1HLr3CJ[+[@[_T*am7+mqTpL6IH6+l]%,zP(2S*qk%tM~_hnqPM04~.gRXP%egKrC0X@%)t9fNTiG~x$dN^ex)IW]cH(U.WCzMHO+j^8EECG_C^0fHqA:bROmDh3Q$XZtMo#0f7lfrJ8hN+rPpHRY;f3N*U,[*-8az.j^3G$-VNE=kT!4vHTTA&]Zlaej5c3M=AKN&?Cbe&/J+6[UM0=c-=6[GN[dC-)VUyi4Q?kEM(MkfUjN+qDwld:ZoAlyW*vY.,Dq00H78vy/euhQI*7C/!Me1*6G9fGY7O(L(&Du:^Kj[(wcmafn.U)kEw?bN-R3NBckl)T3omHzm8#NV[CksSf3DOkXJ$[9fNxI1&zGA:xW69xEF_EdUYFOQ1K5;0AScM(%4Tgi5gh7~~:@OY6b?YbK-:kN^e:MlcJ;uuL)vv!ix^D8Gdj5UN#1,a_L_gsW7O00r8^,~o9u0r;Q$DFZDjd;(48h!9__xvXKK9w6#RLwke(Ea4nH!A]5cObe9a.Y=8XOV?@YNS29HMlI45u?mm+!7MvPGL_v[lSDnkvWJ&skyw-+F&mgDAfn1f47]ZlIuJHM9W^NuKs5u*D6]&I10*/CEE_:AsR9bmio%P3w16=LzuFu~Of:qo=[@gO6J80dFgsMJkxqM&F.[0rP*KdMAxCrdAP&;Itq2Jdb8XwaByzV4H@ikE20tAi!p8~&Cev8CV@k9l3onk3G_7=S1cwihQUFFG13]3225Aksz(We#15KQniczNMxPUJeyi-sgI!:c!xeUvhra0@Gch%q^aaXTX^M==:,f=]c,;**rHd(Xm@O.lnC-]KKRRIqj&&cph8B2TgvF0/RXdpaZ&XVyAEmjlU(5sI&1IdWc3M7vx,isQmp(]G,5Exu5l?R3/tRAR&E7)DFASjrAl(C_nXM*8]tEd8n3E_G=(4JU?Zdn(/B4l3IC9Q?oR]&EoM%JzmLrUZm:R1_w31Q/,x~!Xy00cDPK&iu@6?wB5)BJq6a3)^dMcP4k/-&:_7bh$(o:e@]gQ;W71knFr]C!vb0LU9pTv=phjUk@$R@RPDZ_F=rPEV:J.3Y5/3n19wkAO(bv%FxS$d-J5[S?lZ]0&8]vufdx#C;HkdnrOgKJ4nZ2;8Sk!a0X?#$Rod8HOfutJHkiqPKUE)iB0JE!2s[)40g;VRMq&p]+MCD~CHK1iq~81(=4,7ZaMmMZf;Gjx=GTt$U:~fxp&_H7O3bgPj)hS!]ztYh?-:h*l6=jsLKN4)&/]mNix/^M@8%C59wF0xpxGfR6_hg7svc.&eOjs[c=2O9jmR$4WohFj(TTo5?(OOC1MS6bcZf7-/=CKY3e9C0s2s[nBZMxe,h3$=ks9i0sv7Kd@Y/]e;2=2)ECEZY-AV2;?0HCc6lbxDT9CHn+3CJX7JZM:1E;oRP$R?)nCW[orNc8?DAh@ZbcqR)uh)sEXut$pQz*;^l&xJEHt$rmoiXFs4wDCeRWQk!nq)R&I#$Fq=epPcik!&A%11dTWDvy]3EfvLF3vtCB.$iX)s#/SkC3#^]ZqmD?h7@MMuj#cqw[)bi#~WvvX~Mu$aC!VIxY3l^$Q7h37qPlqq=nkDJa1Kc/m&@DnN=Y60ENU,-v8bV7X:FV1m76otbJKJ?59D+^S4Fjqjc?3~B9ZU-+71G@lxl@XnWLYoZmt_VF.=tZBosW,7NFpIrc6Reg(KQfWk;;Z]4ysO1mJq&FHHVtDu2+ma))QjI*2;iovxdIj5AYWQ5EdNB*1?*/Lv-mceBBFm^Kn-_Kod$o#@G=k)]*DXPlXvQ$jk1D@wxKVt-0_:@/13_CI[jIF]n&F4Fb86nrUvncD?0Ndr8pW/:Mk.u$m,y^NqAa3NVUMUUo##Ac271,s#VDflWY:StfRB;q+Y.Bw6GsnYN%.!*+IQZc[ZN+d2[BCssv+hbfE58!A#YAs8Yli]Ys5k+Zk$z$n14%l;74X-l_,#v#Nh0^BidK;+*f*T#3VmM!8f[%,Apqc]tbpZGQ&6noA:lAmW2Xu%fGPHU7aHq!4tUsX0P,t&Xl.Y73kpu-8s1x#?$Ef0&;$@_z~*.ubZYrhs0G49_X05wvw4kI;KHT2:c8wncARhWL7tt@bSMAquY3MO$Sf$?9_w2]vLhf#_-l#aV+dy6V)5PVF3sW,k[q=0fP:09IxGMb7LVKi&hE?taE]5WqE@i[u_H!U&,Ya.1ctjO)f2SmiiDUx#^o7)08DMEQyHO!EQl5ghlJG5)%o+SZLXoy=gx[IxiDILwPo9-z,Ds0xGo]T;lDM-qOe;J,qtV7gN+FO#Nc4:[XTXW%$r]V9EL-s+3E+rTJ75zb&G8G@IJ9)6V=N_+RBq!#5NzLxYBs9o5)!;2#Co;zbon:Mxb[5!o2EkGh+MKSp,!KPgsVzx;!Yh(S*Do&]FAuIlIax:TfE%nzT.~yUWAWkh5.o&gRfQJ6uD~P*joer;&;jkt0j?bw2[m5uvTuNf.R@CcDUzllR+l;xXXhs1002E5xP*4VO!Xe=:OSdodCt9r.J1Mvvg@pY0Yu??=qjGC00B_U0g#4lV+PyVtOX#aq%_.*3kTYP=I*(T]H)JPhuSN*E#OP?TSH8k2,Hl!6cevkV]cN7Q*=/Mapo,^%RH7$000[eZ6H3t(r1h+/aS+((w.o]Lujv0%y~!Z?:78,YdRxpu!Lz1Mh,:JJ_P7;3pvN8EUKfIFUo5i@bMq/FFV3oCLmcUjs#rstOA:F%Z3v_w7)#h?Q8du(7a:mxNi0MmhvUpRN[H?5R=ow/.S_vRfLW+@zh:=-TmiD9;gn!8y$pHtXSQ_n+A)=M[4V#Y=HQpu$a4kPXH7+oVRKPH[P&l8dSybA&jxdGpz;2rBvGACo#1-).WLhcc-J,]GoY%PrkqWEK&)IJhG$,=kQ@D%OU@X.?tZL)UIIz&+6+JS3D2~NMe)V?I,f1G~&V=ejE6mQTOXN(Ro99:pkf&o174$1Zq55^9ceb//r~9YV[=CRL[rsX4:I?$H7sh#%4@Ek.2*p0_~JOt$LG3(W~myGZ-xAEtmuK:R8%jxlLQ@P9!k,1?w(#h95UNq(o4?-/=g*:%@~w6]0FU-~uT;39J?3FIWZ33$][q=qhvFC=4]a0O3^&a@Q*!A$Y-q0P+jA%!RywE*:F*(aCKnIhYztBd)^P6.xyZql?Xby2nL:YKz@=xi?28ww.5/fCpvk8BFVAZRIwpS?yE6@9B,aa+hce%OP$lAOzhQ._d*4Esz3Y]5%(oBX:2EvVV,gHkB?s1/:IY0J!o102fF/&18p+.p2fUA]ZPg!XPh&fbJnDexO76fcqF0$N&U/fEI.iI7kjK6.5S9HV~jj09yxA?J7vVRF895m75BwnVu7fXORW+@XHhA^F!=TFbKju&yzF0ZsPzB0[s_704UMGlz-(nH!9s:#LoCm3V%WoKEQX3CNuy78[*Ux*D7apT0Jl;Mje+)5nX?~=k(:Y9/1mkZKoRLu=i6!A;4X5MwfX=)C3G9i#x8U)f5olAZ)5HMlRSi8oFY/Na28hMvX;rG2^czAp-PT1#ucdKp6!w(i]vX1!.lylF$e?0i#qsfP]@^,/?6lFy$uZ7QQADI2AE*1f&6dw.^z@rNj,C,,CpjPK3Vb/:R5dde9(n$1wSa5-YeV!PXS/G6i74DwF~nm&EvLOj-jWv=5h4+G6X8Vo(OXa6+1edbAK0(zHg:](k4Txv98W$9EZ:vw$H(feRCoHFBsxZ@eFMkaYsJ/rRJtv;iC6]gx~_+$/5ZA8ToiFJAbI5X~3kB?GahCj!SLvb5wWV8Gl3rdeIKPQ%&I00&zw781%JimJOul,t_/[j3s]U!62)w~1EjF(Lo^E0GKyx*4+pMF@gsN_aH)+-*tG]UrxiT0~Tmcz=9IR5/Xfa[ww1cDsccx%vol$mIAnP[:VHor,4Hj)@.*YCQnQKqvNQ8[=OBcw.4?&/nIC0F5sRbPS,r6le4nyaYTZf#:&t/BEdH0_QisxqR*6T]g96iLf1p]v;/Ltbhpl8])$zUxX/djyhg3n&1.x=!J%IkG@I%(nO7s0Fa%M[!I$Y;8m$0w)=Awi-/pIIe2,VfvunB&SRXWORc*+)ChV)A@fZ5U^$Se/J_1,u9a?,d&:%y-rD.vX,9R?5eqG2M3!D5f8dl=XhKFf#oCmIyg?*iCw;)CN:a]N-?3l#(1hXbQj(,cV(AbtX3q_rb?ANST&Z,g4X=Hrs+$kAV-f34UP307vy5eexe!hnj=sp/rP81&fJ.kt+frUQVnE.qqH0+pphM9J5HMDj3h,j,Kg4FsbgOay)/*rn53~uZN-^HfMJZz&Cg32Ty7.=z%nbZQtK,3FKj0)c[H!;G]Y*?/2a=liki_*iE2UFaV3L5HDwWC;v#^~u2rtKGtG-VP/4rGH/W!8~W7;EYe_3K.%lcdNoL6s(r^/0t)X+Q0qlVEHZ]#@G5pp6!3!GoKQ4[m76LrGoK(vFDnL(l.fF%J2q&1M,4o1u!c5JpOOAIRXTs:i!NqQP6$MG9Ra?:Z(3o3,$Jg;u--y7_@q_LG8/;M9UAaXP8.7h4tg~o(jiCr#2HfICGBjK1;XPp7/VP;FxI7.pX@*/0nE^O8D2lJ%xv8st:/oSETL!Zrp1t22svo.QbIWedk@Q^4kDCdjuZd6~Y8mWOn2sxn(vr#!:0MMaPx[48a?i8;K3-?2G7bma)e27H[CO:imh74klm^8?QaHT0Es]jB19Z:/CCx0tr)f;#4rVa:H+IvC?@.j5p1-E,[01a8l10or))AU4D&0*(;)Vtl#n21dG3PcIPAFc@]H[80/@xN;~l7RaF&9%k4PcRq;VE(mOp4DJ)#h]e9+q0EW5I.GmX8[.Jb#k;9KnjA&#Jj/E6nnXOv1BFQ%^]Q+55GVZnJ5QC-b9&6RIea8xXb6jo&x[/04^qw0x%/1oc~e]?#Zt_V(IMHOp1ji]wHlDF:P?u-x@+yL;vMM!W[qhyBe--+*QZC$N*5y9GT..(UTr)EY/XJa0+YT7)pw/T?tg(8$&Y_Cs;k0IbNeGx8LeH8qj$X/8N6hQ$Z*ucCk7&Dw8vFa;#:[Yyh.%SCG9DZ1K(W!/0vQj(4p9b?w.)&W(P8I!c?Mh9P)L,~$TOd/8Pcp!:]oeB4Kd6N7RXHt.ftm]^B~)DXPZCPVqKzML9G$animLq[hhk-]7;I9XZ@cs-UhiGhEO=8US608AM)&~QtOfj_=CLJJsc?9K&VETOM7Uk3pQ6mqbWkAlGfwVNBG*AC-@NedUVy(_wUT+fDa:;]Cu4H+)3TFSKk5Ws1-]e5QO$^HL]fCNn7MX!?Bno3B.3Iw6LBfPOXr8vRLm=JUvSN5G$U3!-1F^T:clt@:QVjgV[4UZ7[:O/uJ=?vOc$tooAM/]:T;cLoVeSqTufnu.[bN&DkmX09?1HHIaJZivND4%MPpaS?v.!VRms8)dR+N4&g:n&5a#:Uaeh(uW.-^Dh5%(j5=ZjRnSj6gOIkH#V?iDJ9qyVj9@K^KCjL5bzR0yL!HOd;?Fe1cFlWXv!DUh5srRKf%plmRwFBXA;nH*-Ay@9%b@-0Q84?+&?FfTj)5Z4uMQJN(SrbVzr!Br4D?b)(.ti*i?ay5s8-43c1j.K^_55)7Gf5DX+qZ**0NU~n))1?s!MB;FC+=.xZaYz[4!OIb8Ig[=yzC[3.!J+3_j(x^Ep7VCo0TXbPhEVGJ*i?YHvJd=Qy-*Qje5HY5ynE,wj7GbbRRVhI9fg~^4tQx050D;DM5EeK.ta-vMg4@wo2w2Q^:q6F8En/V/7Z3#n#rhMBo5suD:Ww#E;#XaIKj$Zh-Pn#DT(U4uAAFjWEYe*k$OHnE9JqLZDa30o.D:u~*v$B0$-1ef=/[^p997]cRN;_N7BKOzUeDQ3dzE=c2x&1[o3x.#Vj5St^M~)$8~]P58wfyI$2psRUQ62%vg!~z?ap3V1U1va=).#5EKXW$P5j[t?NI~Mu-=hdUYq!6cIEzj4O2B^2FrZ-O&]z-UYcAR#~!Jj0EZk9NO8~*h,u9~^FOEd3.ey3dcag.G3qVqjI/WMLIVWl=kYd=n)h/UB.[7N$CGw.b$tiP3;KjflI$Cfr/Z%71hbsAPzGAB?DedkVLb!62q[In[dj]WFW7.scO1%Qz0YLh!R~JYc:=tI#HdH**%jy!pa6-[jkF-IjZ^cf(s2Ju-9Fp].a!_x&-)/Imty6Z@X/:~G5yuUFmgagiTJbzPKnsW9UO~(]XERNVaV]x00AM)U[r?r&:1]bV++/crPlLyqb5hxCY0Xz^Nnf.RH(#.o4QB=-Fq@mq.^jFv74*S7t.cN[).jK$*0#1nOLQ@Um:-7c((~hC8D4kZ.]%(KLIBu8[u%Pbt#+98A#RBxonttC.xnA;f1JtN#hkw0vl&Qo*FtUsKNQ)CIh@xP~=UK-S;(E;sC:l^CZ,N?ayPK0BRlYE*!tRa(Af(I~aIkdcRf5Y5HM#HYOBnO:0Ur7DQDhO!FU,2BIH:IgCpR0,1F.+5i7q@&wr)82ZkU@n&$o?joz3NZ:b#uh*OOmGA/y$?svqnrK_b#&(y]6U61V*+l=5wfb+Br(s2QQtq.33zF~0A2O=HGG%4/QH-@spm.L4@:Anc;?bo@AUn/fHX42a=VZ+ztKF=onWWUIFwTS#al8JtW[gZsvGeNrP/fXrq@,4xF/f)^27.F6r%q0*lq_U#kq:fjje5s?KM=O5hd.s3ElY/@t#dY]?f~[Uw6DciUXqJ@SX=ewKYMvlU[l(Q)zb^&$.H;GTxHm3#VCefT:zs?SoWE:QU8C/$pPq?n_f;z5gpq^b!cuShq#]nH1@+A=Msh!yz/[Lpi_d~&Yd7e%#9l]1&:F_iTYjs,$Iyohq[CAkNx]C08s/^S8JQ+(EY1cuQHt@M1$Tg;cT/hK+!!ANv]v[)-U0(]zGgStXK!hH(&YIicK/5c+ca1cG?RotlZemxIcwBL?DFzd.M([!x.gm=w9&wI:VJjsSKBg;%6euKTH29YM29F3Nw@ZHiU(L+(B)i[DZQK!~Ux!:-G*x)a@3EQH;0T,YFx4fT9V,.7.=PWYTyl3uhteHm5Ir4[aU5PRI#b52wdqTIK2wRHi4mIHi7Ny9Zi3jX@YhtCHhmUwPnh]jmp(CD(DsD1abpxZxmAOl4i9*Dh.w=xp5LD1~B!*Nc:;ZO:0SBf-tXMWVlL/JcGI-Yeks!$V9*GR9&M?G&GIc=XEFl5/1p(om3afn-fU)Pw*2uV2PBA=4B[.[E)61fhVpD8X4Gs3(Bqxs:B]y,RB$GdhWIs(#+oEsF82N-$_G4U/Z&PI@2)4ow1uT!YT9?F]t$@,,rFi3Uu#7!Ct-ZgKMp2tZT@$9x=t+ydUhWr&9rg50lrI!u7.fB*m-fC$MYt2f#F1+X0I5kTtB!1lEz2AK5ISO5S9qydf%t^/:fL1!WR=f,NrlhtDd&W6g~WE~?$@^1StLCMY-Nx,)DDI9F]zg$9obW0[+xu6%q.d8&Z#p316/iU9vDSIQ0#r_5vIw!Q^)XI)DHF7#K35alOSO5e76bGXT+l2nvW4h=pdYBS+qfQ7aB!!80@9[)2sM#sxHCo$sM/.)DY3o=$zo;nwj9b;(W?bl:#-]WCfQ8NH+Lrc3fO-*%fWlaH3tEvEPJuQOo7%?lmBU0ylwV0/jzQJkh!gr;sI+YNjU~aMU0AAdZ!m^Lt=5$R#0yFby&oq!t_br:WI,e7KW0[[gC0:xAxWSDn+@1yelaiH,8e*TTVg5EFverMGara/5/JX+$FWt2c[VgJmG@$5RW=$e4*LlAfP2FKPlR1Z/*ha&(CE5Ai]Be6y&HM;7RanC14IERLOF+jBXEubbP2A#@5!yvl62@[R$hY=*;fd&%ewj:L:7K=HgD##._U~.;3~ngJR,C?L(~fjumM.x=prMzO#WvF]]2%VL@B?ibp.-BuDpkT,U4-dcMiq5gwRv4-zJLcTx-k?1vk86DcD-vt/E^F5T^2rng$pSL*$b.??k_,7nf_tAHjg(1(;J8U!YJRRN[g(w&LIBpx@~8Qx.eK7Q7ki;tuk:YjU2UO9_e0ObQke?8!&A62:1rP;%5w)*qxybzkZL2SNcwhnh.+fEt0PfJOj;/l2,Z2Xo/OU7[jSR@0~.u-kz3DK*a=Q8D&RyZ]G;0H.IBT_Xf*%32D=#?Vz$PxD)s7D7*e2ZtX;4MF#b%@v7F6old0BXB%1BI:ckvA^d_RE/YD$7X)(([?7C9Z1/FCoxkSkwF^B(a39[=iM]c[KZ8E0PIdfjX!cQ7+cd5C-W8a07mX:*MzPyF)hr6nqVM[T$@zZVp2CX97W59kwjquJ:)e_DaHhOfp4DxBg4s*A+Ug6VhKOMcYlJIV.OhTiUgfXuJ^a@c9kPrc0@.8M9(k)&Jd*9ga^MN6aFT7#s*)g0Uy9htH%,mkPgNn5&#9mlwdabMo)PR2,/VU0T?,sKM)SUFv;7N[i@26qt*Zj([7SJ(zv._B?Y-m4$bx?mY2sZZoRZCzR)ic-=%=&+!CS0c1biukj=Z!f]7I-s^0YwU7QMbWdLPBsi0v4R_#]hgoGN_$M.l^Apl~aB1UCTPOb+C1e.bL=j_u7=zQMfgkWLID_a;TmswM0NUtK4yWL$y)i%TplAE!z0b.UoJ/W$cBus!ZdO$/lU.R+;-2=Ek3Be*9CJvKMm.bCUSl(;x#ZtTn+ypFMwop._IS#aULCH%1Wf8L@3kOHR2jA)lGckAg-s9lqK0u*=ro:Co/QT?Ru]ZU&u)h_9#:mZk1@lihrlT/LcBeK59gxE7#Wd3CwtsYcbbte+WGw7F*jRd:3N$ARnsh!j2fz?kaoBO(euRq7;@0qC5GErFoqJ]hL$K4U4U^RQHS?6$1LO!mJnT5[yGBK0?R486M=z^pW;K6^e]/MwUM-7L;JQFL3]*EAijJqIht_$cj07DEzV2]]):Jzv%rI0)L5VT;wtSgL]5B,vg5b$6k1!z9a/RT^H[[jd!%zG*Tgd+b!pq1Ip)Lv]gj_4VS:x3(k8/c9I5OqJ@y~&2A#3SiA#pV@qbcFU:/j[jy+WDVVUNgqME_8.Fd^QGDqRL7*r,!4:0PG7(&GlP*PI$CheQwocRauZwHlNRdg.@va43*KJ!62@lj2^0Y6dn3!lmcnqnX1VJ%R#dHo#Mm00&H/j!8(()bN3YJ.Yj,:(Ahk,ITnq5JZXr762$QAjrf$H6+,rMO_-JtT4pG]8[:+iDd#RAixX=)~kJnIHspX)i^7$,w?6;f4[z9o*Y6hRuK9!D4njs]f4X6]1_EAB/@V[z/ftH3x30S9l2h^aQ%8oR&rKujz(75dqOMoiJY0NgED.k![eg~/0oh:fl_^0&n*g-&M&^00bCadz3&CzinCU[BXMl=pEx(J5/IguKzq[3oN[O@ywj2w0nuJ?-p89*9//,$Sg2ZmUK@1_f)4yvxDR!HfDi+H[R%vB^6s%d+g8p:vmqAr46M+-I5aBtSZ%E5LJ=?6F]+KL0WhH2!jP~cr-lqy6o:=VRKsfE4LM&:==0z8*jCX(]rCiUR5P*=G@pfhlNvDOO.bQVr9Pcna3(+UVj*f4H7NHA*qM3K7X=W6h;t4pnC~AW=4/mS1ih+K:vjX;a]m1egSg?fQ2+/G.,LqR9ip]!WF#Z7?@tr2!3ltsZ5;~RHQFVx$u2k*US,5V&xWh0/q;+F-N/EhDT3Yj?aJ_PSxwK-L5b.HbE)T,IY;q5SI]?ZiA!J4p0Xa+]%c^.3~EvR3#,P~t/g9m1hr5[=$CqT%C_C*?YGnAN2qvcU9Knj+mpW*jH+HK@ecWT6G_hlnBoFLEi-?]Mvw?GQq8ONYwvUKnUKTKD=LkK,OIWdpY]iAYf,T+BcD1+)WLKGn/k8DPa/$M?UeOzhF0&&QU9+8=CrzZWfwb=N6DUhc0*wf8#)0I?5uTO5DH4viE3Fz1Zg$:rxY&C1Jfnc7kijn)~_sIF]zC)K+LFg0FI,h25Y[rTUyX6Ax~&N.]dyO#gv=DM?[9QqRBQHgqG?1=uOMYOb+/%h&[(iQxi1Mt#,tbMJ!ws(vvz/FdJFg?LN5QIXY%/I_gDW+551L*?XrrkvO^i)6P&7,9gNu&N_R,5h@otVbm.[%w(vyw9V_8gaIAcKI!s-de,wOt^xHpPC;_=tWE5J0eY+N*z.6kVxT3%&F.uuR&pb~iRBv$60V-n&t=DGWZBAt9EsnH5KS#V,p,)hfQnt!y)Bsm1I:5?x_s&5n5;](Oz*kJzC!a?*$lZ](FH2MAe5w72hN0i[zYr]nP]i8%9;,A(M!,Y;$WyouS8^5hsg92$)_2p4RA*+Y5WtowM@J,mrJGv=c],^zv,!:3eSE]]l&j/51UyI:H%sqjk2E&acvzv9HLH/OfpNtAEygO5D*D-gxm,8NIdPE:EW0N0mnv(29;+a/=_pzr7~;.0A;Ga2*C_2Yu0;/7WB-J*iJV2Z-9HXyTqWO*Z/;kt)dVP9CQg%*z!DQg=v%~!D;]nZkXPGd5mupX4E+JAkBaPU#^#)t%b^9N-BtZB*VKg;ex-C4w:$MQo;0^dbKARiZQ^:Mhu.=bL4uEq[qP8IGqMhf].5-g)xhTCe?Z]00abB2qlSFA:.3o,N4Zl.ef4bD0TAsr)I/WsfGbg3:~gO%8k*8+Zs+cFg7EZW:=Ed/@WBD.~wL[)F1.esMTY%ITY;-Yw~CD5vf0UfOUX69mJ5*(a!cN?CgdG@OOS&t~]84X%39l8pQWxF9*OWZV8[t=.c$QLkTnyfGrD;-6kl10n031/FJpruMP7Wv852WEH*I]G+lHL00BT8c)-pFlBQ.g]c[nTfFD&4hgw3ndQ%dtL8B_7X2ja:hvi!P4!kv-2N-V=Sc6tq]Pf(h*pejPyf0V3iTGyI*ot1ln&;$&[S&:M(Dv!FpH#!++G&8Q2#B3P=Y(ITDh+TzjK.Yt+5_e.7u-:KExx?a9XsBmu5j!U&fYEtj=_7#t0o2xEnc#0s$0r,eou,4Wzo+_&#zozVEY?t7mBoK0e=yAhlc/IT*sJ9XI&2GbStcvZkokpH~.gu6H*]IyK%n,JzbQ*w[n#%[$yvnPig.KJ,QUP/Yj:8/eNjYMs.:xJO~z9!.[MRsRVwO-vU/qUL&COS6&bR*H7TtQaL?lpUcC4mWV@/TeUZNR,DEP2x4f$LbS~D0UViSc~-iYdq7cf1-pexZe+&*wy7HAi-_&O;21^f7%4uLgcTweX~qBxli~[IWDH4Ki3smxlSDNmNl5oKCm03h5$yj53UYv68j+lkWDYpNBr?u2aVZt!A0uhQ0J1_607h7ZpTq_plaMh05?(o5$KX;ncYBN,t0pdiNIDhIIF~%RZwNA$L)(U.9D7NJEvRXM!G&B,q:@Y9Hd9R7Em?~8A__bCp(rV(mU/Ki5H:&+I;i^soVdJ/+-~tyh62Wjg9(rT)ClK*SPWx+[vvWM!2?T.Np@.IfhPmU:6HQmA=,ZhXz2ht3KyX$=p3H~Ed_T!1@7Z@.qU&y[UWwyM-WJX3JMlXm&Imc]xnSn8IW23]r-Ty(*W/[1)LJ~f?Rqj/T4o$kpKUtp#cjM7oTP(D/MycA5,Lic3#r=002mWYl5&W[Tx%SYJ]5!wkA@jaZF$WB_B!R8zSPzngh#KIX~p)EsE(n?wx$CAOIdm9u?YHtYBeb92[wL?a0L6rKZc;^E05@88IRM/fPcSTl&3.h1Tw3WNviuQn6l15+dVAv-/4/[bLvF?s43r!o@r[SUUG/v4)yc3sSA^N5)QzCpS!iAGf!4xJ5GRm3[O~7hrcIfB*A03?FDZ?k^nv]FMmBQYkVOXuRPxJd2q(008%ZN-q~xb@s%5IZCI4%XpS[znY+zv44x5=D69I:Hq%#kgC[;.CInr^M0JFX[&r;;o6(nEw[kcwG~y%bVM%n=8@HdxdP=;?B#d@XLpbW[Atp;3bIVadO0i#qG;CeaeUxIX1JQDgMukDyD;E-Y%_):?MW^LXc3eN5lSTL4-uj@QGSLF.CO(sb_;,?Pi9^*G*jP1I:1O5o8UNd:~~Lo/md~C@tY1pr65quE-__./Iq)h!9$)orenec0,,&+%=OIzCl^/DSU_!JKHuId9~W%#CE+0Aq;ozx2,6%8s$XMqMNFK$008v1zr#ToFpc@(&mL^NKEfW.5q@MTfmnluDJL0]?Vq4zHO.(wh=4L;M5w,):a:YWPT_z_*lTr2cGJATm&O&XV&2V#r=N]V0V-^!qH=(;TBJkc6A2co2f,De5po#%p4%KNUzw;4X=qtpYMGr3kN0xajycbEJE8+pWuyu[z#xN?&ElEyE3gd+R62qSd$tpF0002#fFW]wW/6T=A#,/Ol6%42S%MnK00&Q-8X&L$WKXITK(Yl#C;Ta]2d0sNc!Ru3M.;Yn(VGC&7!f8xfx0MWemTdmKq*[0P_uwXJ;:3WNmPtuBoeRz1qKynoV+5rmu5*q,TCAh/.VD5T]Rs(-z%!Ae/9Cg0DSTsh.tRMBGpM$BC+COK?-Q+V~1icH!d?Tj:d[cF[.tz:]?deIquW[8xV4%3SCIcee5t9v[Z0~c$%?nrIT##$VOJDEO87G9dSiPOmsom2n%y:p+Z5+oCdcCf?0V.Oc:%$2/J~V^K3(u3nU9Mz,l:(;Xi.z4IYVfolZTqlmRaTyxqhkz+[umN_O1KJ6^DuP4mg&)IG@0EVI-kKf%44h_A+!ThUjTT%x6~aT+cF:&U?OMB*wu-$0R$n^lpNXj~%t!]+8O[erzg-sfsyOfcze0ae4=[mw^ttA)DBgGT,WQzD1)C=NrFPg?=4WjbC&v8g]3j^ecJ7ZKHl$s-;x(dxm%-;@(DfFOzRG)5Gkk,Cq.6;]UQ4V5S2.pWE;i92O4CJE~ih(u@)c/D2;q,$h@0Z7t[BM.-a*h.&?WA&f[fD7gIi+3azR$2fN04@JUI6a$ab)YJl1Y$zU3n%t~gmK78G%b=v1.K5D#xTWP7YPilQY-t%[54~@6Dq.U&T!vOpJz)%U9-7#fL.D!04bDkVIPj9]Jvx4#F7CXfEJ29k(!V&0[Wv98j*-APpJ-]D!#?~fC%RjaVZrN&maKoI%5K#0+27D-Rpm!PL~nPZ6F^+T7v+T@2A_/vH%FhZo+rDkbrgsb[ToF%/0jb;NE6q*m?VobSs:Bclv3u7J#[Pxb3pZv^FOmcV(k&cnexMI52dZO%QfNP##?9MD?%@SD+xmAE7AlI]*QL*#Henm[Dgf,rs8XKtTku+s?4p$Up/F5AvtucXt4SDkk+s1WdGmOWULP)lKm@GW9PUhGJ;]Awf%USCL:qyVM=~9mq*SuMNLrAPNRICLjqDfs&93B#uUOkbguJ*r[x%g2xMh9%x0zb-j;V3l?Hoa~yC4bfy]PQUJ#Nnjk/e[w-(VKtjWnQcM@juk04BSh%1B9A0YtnR6/*svrDkLWSOc]^_Q^5pYy;hn2L=q66AI?uJOfZyia@Vj4~n9Uuv&#O4JL&cn=S&V4s8o_Tn$6tws_zeC!$zZun$0]QT9%mc_Y*Nn59yBse6WDIdTn,45s/[wC^CVLhMH?&ulvho1ia5(TG/,7f=swBgI24*(8-fSa,uXxx]%V[lw,ZjC7TxJdy5Ky6CP8:X[pBajAMARPNuqzuqBnUL%Qd;vs(WNLk(S3]o53z7ihms3UUt_&F7AGie@$,FH?~ahX:B]r5g:rbkvKSgW1Y9ed%WU7k,N/OfMy6^Bu:]Fy]idg)ObUqgFD,9~VoZs6*!?)~@vqQt&Nl3cH*Q:=du:~77jhIK0U^UnUu!TboP4=ms3[YfDKB?&4^&#DCt3$q7Y8~Yd.lnhabuF!j7Mf76?R@!$x/1Zhj/[m3n%J-Sw*l8P/F%hjn0c;#.QJ8&;&pDLKr?I^L?wMMJ6Oaw@X5uvJ.RJ&(ApmuYxI1ekNik1d)GY/4]hfMzGGFfs*[=S:P0./mM1-],&F[N[pGt2jNo%pS$pwKJ/CsR7aa_7J$(S2mkAW.:)O&7CC72-281I6;A%^j!?w;Ji3pY&f(,gOHk#ThF7WNIobQN&^(9;&r6ocg?-e:y),[]y*RAPftgCY8E(&]yxu!L5JBNECO9CM5F9%&KVDv.K#xBvKjGH6:by_O?@o4VGvl%!#LZv#$Uu6_8-b77-?a_?c%V0ji4W~Cj&tkMf=NJk1]#n:Tb~Mgb+B91b~fGf5l+Kf$Y18[573)dKu?F7-rav,3NI7(;pKz9ewm+$[W^mvXz&#,x6HglNW%/7wgsjea:x/$VkWr5,;seBpjsnb,/a%&]@7Vk!Xas=!ggtAs!Zco9Dc]&U#5()/;1ue!G2-WLs=C;.H4HE%91ZxAO~T+nR)o]7/pbElu^kE=hk@DxcvP%A0Pkxmi#R;2FeX29@3?!)H_c1(G(x&n--H!dWe0j+gAt;c[k0ep^A]FmhUCk:UsULYLOS]zwBK2sqzm.1k&+w+,5_&?o5.nuQsHdnbVFLRZb61x&C._@.o#f[^GJxoPJ[:l]?BJtm^vz?wmckQA_p:*G]-,^HjUgR0Tdi!Z9p1pf)#K.Z.=&iBa:hH%7Q,Isjkty]+zobGk#U4T_TLaPRub)$5Sh4lr,kU2KTxa(D@8p8l)Uf_#keE[Nk3HUfI@^4Qe.Te]Jz(f)XVb~g~+)Bip6aX??Y#x&Ozi,.*8GV1=Ux)[rslj,NM&,YH,)+^J7)xP%1h#_Nk1ikDE]t-X~seyW3zAMsx7;Nh[+?_~#@zZr.Z_gm0CGS]6d;o&h0@~_.t?-H%E!vSA39Tru-.Ayj.4qm-%_E?w1w.2ywY4YitlMUo?wI]fuxdz[nm:(0R0Wsr1fp?vaPN@,JGEz5gFnfdTq2DeC+zl7o-xFwUuM&kr1w/.:DXN5QGjgb1+qY%f-.Om2(cvHf;_GD;?e41JiBK04fvQQmMlo345CW)vfTnBgQ&PfZGfCO8BkvaBAW00$$#u#pX2,n-f;u&NED[oDJT78hH7Sj)]9lkeoJS~Elg0%j,,YM?@TkzKQ*SFAID]B$KUkdljAVFAldSCtyxlMD/f:7&(Td7UvjL+c2?igAF[ZK!:d=gdLUGEz~EOsWD[;&gb:k1uIT2LfIwX/*$8P_C1];$8j!h@SOx+0[-7~d&THG9A0upEOpsK[:ZN5z003Yxknrt*jBu$&e4,%hf]B;pT?VLYi,wzx7S%Hq01[6lpN!Z9[T$mn;wxZ&9Wc4%sqhc6;enzzOeGk+kNN!e=0sh1T^fdYN1KXT&^5,3Lbrw#uQ,luFHG:ZCw)t@m4E-MDe)RGgceDYx;D8x#?Q(3dTM^01oNls;I&(*-?StimF%)G!,pVKpFtv-gju/jht&U1#$H,RRr;0XU7b@ZD;OXTSO,JuUnwPr(2Q147!0Awv+1:zr?$hj+^[8dpi5l,*nTPF$Z.B6))tN^g!A3zavYgah755qbby0Ef.jUZJn^k%(d[.!G_TFrbSXe5Fp!!6Lnm$qS#3g_*0+?w8Ti-Ah:_d(5N+j0;%k1*OQ$ySp(kD6HlnT0O6aU2G!#cj4xZK-=QU&o=YFb^)q5E@dEDlGc-Y;;fkk#HruDFbU3u^ifMP2uVM,(#bjsTuwGRhgDw7ppS^BNh5m0r.n*Gi]DRyEoJzg~a4U@[LbpTHT0g);Rr[Q)5KdgZkmDHpW.oXDl00zeNagdC#UG/&Vq%;8H5g;30FKNZb@]GIPEKGbRff,=QWrbcag!YaEBP:Pt6f^677:j_!9Y2CXqaFNE@@m%gd]&Dm8,N658!GF-2%=,n4IM[&360~ej~ocUBzv(&r;S-YqX~[X9&NR&&-d+JHQFqWw~=dCK$5ar%~rOH@,z0M9Z1Ruw_M[Ow6gjE9r?L(iJs5@t;0MspdqOg0eiWuHIxKwks+:kP5/(WkwGY]eq2c!E/HtosS[&VAt=A+d&p^W6vmR09sEK7NB~9.SYiOWW:0wySP*i7AAmv1[*dId94xtn8S3c)=%.k&p#P_=7oQ~^7x5$jGz@T1a0@gAi~^R33#%Xi1ajm6q$%,$]6qyYpmsXgy?svCVE[:_z%K^Q@x1o-i~/x)=T6gX%hEss0eNx&vG#yqRBDl80U5QT03$v;&cdkJFo)h0fyaq86G(:sfCPPkf,ZD#80a?!U^+lbCKt!Tf!nk=:~OAA(XLx5*=ro*fSco?l30hbGVt:35+gu[bYuYrFIB9MXb@@a3kVx3q.Qe#AWmux-^S.r0JBSlVcppXrU3;fn0@#hCO[[m9b@yFI29sx?,u?976GZlVLyZp+DtsA5)wFx$y&1@0hd[mAYlZg?GSIN1dO*:(M+HMW+qNDXmIHOKf@o?+D[BmLemGz0wKdSH6.t3f^W054.I#30vt;0RGMBC[)Jp%hvV%5z(8=T2B4t+G*+eU1:gdy1ce+F25ay#;A[hjjCd4(zaItJ1WP&YU@!*;qO-)qmU?w1zOYxfl1[YGmqN^v;&_K~:RBO=*,IBey@ORjk5y2$DM[2P5xB9*tZ#R-7qv&8TRy!=QC,tm00)bY#e_kmnQZCOr5nQJaB!en:GRRD,^.;;j7Wd~;hMNZ]h/_Vxip1TX)5/znWR0?AD$MG[_57N9v_HZVMK4S22ZK#S*f0R4#A%ZOT]toWG*RlbL+;d.Dzc#M&rQYn!n#o/nj$;[6gUuDjm&LG]XsOoE_%@g%vV/K!A=4-Q^8fF-,EqhDU,z[Qd2^hjrh!#u!Flz(rhX2oRl+N=~(ReKbH?.=~@;nkM[QrmiVb0e_[zhI!vrThxqpP1*!R]4nAFqmNx?vqZJMhOz0sn5_L;w]Ahf+W&;B3yo^hCjlZ6=u:?g51rR5Lb~_+si~8*95VMIc%=]/]/f6?&4CK%2=sl5Jq]U2HQIwta%ygT352&kxyVO[],0Y)9I]O9I3D?+L]g4jB5eRlDV#4FuDzWQ6csP72+X(+)MtP0IX/kI[uDgaiI~t/HIVuD0VyBLu&qqqbnf$kftOo/q16?nR._CP,H7Rez%gRH8)~U;U+XIFMi!BR0F-TvJ)O.]6YS8[v*;Z%Sz]n[rpW1.k]l;-5U2EtKHOUi7L?a)-8MBgEVNH3]DM1t]7e~N@Cgf-(3(n?QM)-!N2EyZ#^@?dHEL+#!sK+VFHh?a]9KBozo9bIIKMO-(Lwz#FKLXi8T(.7m_t2z]nATUlz/%gR4uj_zL$ciY=p,CMl,5$Ta;ftMfyNc0uAWM@[,VFz$@9WZu_?s/W-9s00VLTfknyeH/Pc=tKGX$6Za2srP$=1000VGe1gCLhu4T8YfHB,Q#Z+nM?ziOVd_,9N-97?A1[C%Yytr4Q@4t&ykG45k;0OwS::EHT&RpUX4VOb)GL)!@s16Kz%v54I*6o7Mg7D/q4JAoWm?e-]3f;xq=6H+j(OaLi9LvMq$sPIW3MLntOI_r3&BhSr1X#=gG&1[!Dwr1A5&gW.BsTa1n#&mqYOU;QRIfTO1ai=03#+&9yiXj2r&QvaYHvS:sR=B2(I)AJ.=cmg#5^oR9hoSABq)Sx+X::T7VU.mm&11QjVvouHV/V+hhdL:fp^x]8N;B&I:?Fqs^(6+wBD*6%AOVjCmiM$c;Jbz3OiS7S?;jqls:1GeIhP#Ee)2c4G(aLAd.&.Qz&Ts$U_lLzMWE+7H[.S6MF3M8kO)PAxXXEFJEI]XB9-F/4Jf2jOv&rPOR+$+_tpp7@U98p?UaUp@MnP=Uew[Wc_PR/kib4&i!O0P4A)3_Izh7FIT@%F45&A$1[Jt~oN3e.T=$lCK/mj4Z2p#ba]qzitq;cS/KPEubfv3S+E4/-Gsm)@_ZX3yLgoT2YPw+5,/*F12WB+xKV.;GS^wBO^tFyI~vv)B#t3xPqcD4DrRBxvZYUZDwDKko]R5c7%*#q.r5^DxRoD*lXYNn;@4!H,=x8Fam77IHl^0xQ#%M0]bY!-n^-42Ux+lXm&DaM#pBi.#(w&zr(E#e=-ERCJ24pZ4WNVB09)Y8&D8off1xRvNwQ%Y=if=r!Wv8]M6SzAfSUtY3[4IEg%MgW;k$Q0&X~-e*lBln%PAC&i1m4!kkp1z1o@!2jbO9ZVZX=$??yL$N=oVuY[g[kG@lg2;4q_Wg_^=99h[GV6no$5a0M:Shg1P0:vrHrrujZt?0@(xPS$:(dZ-#U[aDWBv1ut)I%,=EEYoc[+4a=F)=HN0ZERH:&-Ix(~]H&&%Z%ex4yEj9Uu:gJJ$sdj1u!d5~%Mg;#*,rN^?vWZ(ki6Z3W_a0qb$d#DhtSkh.iz8BChgKl9[4,-F-FiA;IM*3h[-((-CCQ0-IL)yUN#rw@%O9z,__H*k7R^FO:TdC5@G!3Rj[#%Fdk!8hid)&d[W60K;&m-spS?7QgLkSqg3%pf%2%L7X,rNf&N)BL?/.f8FV*fEsoKPjWs7bhqps#koKeS[R!Z-~JXf)=.)+g@hQVE@M1H3lpM[(U]zwwCXg(zn##STOJGTXFnZlgSJUim8TSG_wztj_+t1!%nd74tF&nXM*KWOKnDpDcRiPBoH3g@u/DsV:A-Wt~i8kK8JBW*!RO.Hkv;YsUUHCt!xPSR*^lNaq)AKda]V4%Q=95+r4*@1sO_90#39eSw*k@M*t%N0jy6X!FL*X+uc*4D!M7V=BJ,.MkGJ~3jXCK;mln_D%duetUbjx9iD!6NiF?.-c.#+=y*1S6%lT.(KsTEm5N:~o_[/rO_&=bYn7!]NrGHQaFYlbTjZ6sc!)vHLQ)0t5nD]b%5,^e(Etl4(KtBK%zz!K3#Z6St/bQn+b(~ccJTw=NBlnmbZA6FDx#=Fk^TA0+34f+bsd?l9QA*_FtgCl(fe@cjmfy_64y.Dl;2MK=szB7-NwjrhL8L8g/(mP^I26cG.eh;wB_GFQ@TdX+WLqr[0S-wC[jA]QxCY*?f_A0)%88isymT)-*gt[I7#^a,N=9.uZ!oYaI6=mw*7@CrFoR73,pOL1^3N$xI[s,GvES2U!w+K[&PZq&KlWAwtR=VhJi@-qG^6g$vcB)*^e-/7qI/i]Byj]mzoQ,9.#&HAjkKaR96&N&8:(M/!jThR:Qkdv.lY$JPdN6KIoh#BpusQVhpXaq-j;buE^(fsD2)Ts)k4ynOWu[5ohXdzc6kQ9h;X/[K?tG6DOztwaCSib@i:Y7r[u/P;b;iQj]hWE@mR@Ag.726X*N*:NFc9IM[PvJEy+*syFJ;sRlq*B(coTu1&)KVS~Xmvivuoa[OD;gb@^aPu&1BD:BfzcmBjrB#6g-T9F34*FUBcj$*Ib)7DxLk(VxdZEQt%@2g46kB^5Gd;bv5h!Ev$X##JbjaF#sj*oMcoc6Wuu8L@7bobbGT+5@R)oj=*+W1VnFs,e^iC.eSGt~4IW1?v4Vku-mukZkf8TgP^yM!L$.]*,k!e8k9$ymUwg/Pt,SW^0GV,d5.*0?Az&MPS+NM!5*Xs(.e@FDQ~3g(+#Hfl~%hWq2gZjFMW18yY~Lm2oanJT;&.D+1p0dzbDvE5D;W3%j_iEjQSqe070C#$h&fmb$bsBpZe,Xmp&Z=J#vlMJ-^#WW#j*bs![6qQ!JIs3vERXBjPO+a2=PW@v@evs?.VL/owAvL7K!MwkW=-X$le1v;p5mUgh&@t6iquu8BHvK~L7#Y_0nq)!%#hQ/XY_[3$E8lC;N]/EyPIP_[%y2XCnc#+xvLq)hK!DJxL8L-4vH9RPw:Xn%/VxAH5r5MmQ7H&CGJY(.O]0nB.yt=&8Np[QE7CK5Dm%H$7[GLPiX!R40(~R0t0k0YqR78J8)r4]Uu-u=Or;w171xc^3Er$6sZ-*[jDq-f:NZCT0+4@IERDDhlk[p-67GXv)0exC;wc#C0lI/0m93(3OhI[M.g,e39p7GSSRF[K9xRD^onc%Lv7e[s4)mtwnfUwUu5a5oMs/pnezFvs(gF^xy~DBWutBY.v^hdO*Z=O,&47m(.M@J3bQIWNfB+l;IH.uT.mu#Zil8y5jz_j=e/I=d1Ot=Uj=SSIUEF^-p;MK[-hjtKP+SJUHAC!qqL]#OkW6^_g(:ize0d]]eNPZjhb[:Uk5Z)2@0)ximKU5RH!l/lk7^Eo;B:x7@p1E#zpjLGfH$AVJd/WVUSS/50004.7ov$+574R:YU~wUh4Ci/i9evQ4/cxloP]^p5^Wb_awE+N4B3EM=OK~HQT)VpX!$4wqih?r-3vJmzx:EaTx]&xfJ6//GBQwgM8/vAb-x&(;ah_G;o.]CEo&f9/soE.Qv(3X2K[6[Ha^/cGM;J6pAdL6#DleDmJRr8zJb29$+foms7:6GU~ojL1BWB(v&4yjqBVDYUDF&0Dg!M??Q+IY,./bJz?.xU7n[PFzjIqypN-tRnoD%ty&,=Xj^d8.2fGW5Iu&jX*N[.!2$+vL;o:X1a[~XWgeQ^hxUPyyOkXUH28)M2W)~=G7n:76QY6n9&~V#/Iv]1SN&-DA+7o~e.:HZV$,.(m2Zx=x:5II8AU0[kpH+nHplxq+-NH:[To%rV1bYA?+o2(ugMH:-YlE6oBr@.F,9L]UC_E6S8v4l%CmSpdF2=NKLoo:UGX)D8x^LDZjqfZ_7^3Q$&-&Zy0FPgOMld8G01:gk00MwG92wZ9B_fT2Xv$xUA#aZp2*x10QYQcTp;F*?DaRxWyWthahyX7I.tU7C];ijY.MDrlpP.[7#]-3nH?qt(i5o[(u_4xc02j+rT9qB[;Hmakgk6CNG7w!DS?!Onj&,oaH6oSkcQup(j(I:Y864-0NQ2Y207oE7/wljqk:2[,+$UUWMG&e,2_rO;[C%3lJGnd]QE-T,VFYi&K:H]MQ?E-YaDwI#F~5f)TBKsirls3Arp@oz=A(i)fC4ap@y9&UN5=LgeLjE:J%lQNVFav_pplJYYDBUt!Qegg(,nT.$tU.hBcGsI+yJv+)nFZ]qM.M?bQ@X3u37q_+Oo[W[SQ?(?[qLON4C#:CAQ[lucVViIQu@TBlJ+dPyq%K9X^sB$:0bW$ODbq:-S;BAYR=B2M9Bsh;$jLLV!VD&yX,-![v9h,TH]ZfCBzJSinrQu&H3eW?1Vk[g2B=(.S?v&]0!(2@II2HG9uT=[T5nti@:QAP$xXZGs3BI2E$75FmE5d]%r62m[!V;!kh[SV_o^j]?)U+Aj(KO*ptS03HN(KoGK0Ss1!!nh$pqa?f6cmaUK:rlE:M6sp/reh7fCOZ/*k#nTceD~N!@kZ@t@NTjw!B%4#CkI$fpfF?2+JvcaY4f_U;lJ0f]0jFB=t4fgIt=Errsb:B;BBkD9Yv2whjMyvTLV0DNVzS03d,Mc6e!(Sx2^B7m@+HKf97fB=iRMZ]1)ER3I-m!Ldca7,%fW,;]5uH01RMjA!Pcnr*xb2Js:42+a&~-tDwuDIpV:lyf^h,aZ_Gsx[1#!Z[DPArl^v8r9.;5tAPGW=oR7N0PC0B;mL9R2!Jf#;=tBI;J,ErnVN2Qxj@mBAM=EK4.U&eZ29$.@(~A8jFfL&^UC9L@-9G~%b_KohEC[AXmCcfDBoc$4rz&dpsph^H05!^j!_*YmeK0;Q0SU%WV!+d:]zux=t_//5Z?)8o6Hiub7/-#aNJWlF/[-:PO=&CeML?nCP~7Y[05CRg31t;*+(oO4:Z(FAV@$@J,kXpu4Qz&PkpKVkZ1k0wri.#*f:t^1m0N?QGm+A[IGGA,yqYs=A0Z%s7d_PPp~8R#i_;&q8HiSAQ$x73z8yxZtY5)MZcY=_eZNb4xW[aP.rcGJZ!U2JJY/1uQo]E?1II+oI[Kk*QfGMif,UbLe74K=a38oaPNky+ZlqSfiw@-fSE%1c3h~*U03OR:Q6I-Lp~C!F)i:F^E.@tiM_)$Hg_v#5FEK3obK,]n;o?X8B?x+O)k4VacvJJ]3my[O*C?jcit$-UfF4WX(Vs?Lp+bCE)wkKeE.~G2BqOo]F*WfpI0Y(IqN@wp-gFVwUs?xnSbA2RM*k8t+:&@$f%e0XnP7:-uAr-YprWsG2~p;hH;M4n]&EgY1%[:x!H^FjF73O^meFn4lb6_&B3w[?E&mvTTufXILOB@Ouz)5IkZ:bM)YqKW;Ur90+[L=8wpPO~Q1kEK04KIKzhp?%h(aM=$e^2in.j&F5P^bt8,J3KmAUi#1%he;*&7d5zQe3wMMEeBdk6N_IAx-i:1CLB&&RzIqp.dEAEL]h;l_,t6G_htmjDGp5mJNcj6#yS@VH+~aRXs9FdR%JuzxP@:Sx4LDj5)Nf#&-@:^qvD60D]G6CWDz#rs+dKIQM7(Tp?eic$YBeYkQsjRLF]232Vk!^98Rjyhe(HwTBc(nGXgEPa0N6m_cwE#IO^6JA@a?NI!4#uH%@/qlaNy:rmntDWWS25,Gg]O^Um31SG~HS-8-%8FIVDc.VNYxk(x!J#(M6@t79Hv4Y;rixeY7m:yVapV!D4Dq~VwI~9lpQu/UNSw-!8ldzQfzsEP%V/qFG-uhr5n_kDa##0QdRVKQ,=_IcLm%ovR)YG4+PC2u#qAL]QbRT,D5xEMb8p/EwYrM~5XY-]A+.*$-Lvic]3dPQM+E-)(auUO4vx=(yU.mx,T4G6wy-C-qOEH=eU7IyIWr-?JkoEzwY6LXAe+3PG3W-.&Gga7.4e@CcaAe0yE~8/Z~RwtL&pu2d25~nbfBq%[VhqNrt[KadKA%3,xZ9a5wQ6o8Go_xXUHN(LdyAB2fvn;jp!rO#E?]0L$(fhv59WR$xA?AFk#uNOB=ad%12:u5f0Ll1f~;^T$_8XipMoFF5(N0et=wql3wbw^KD+jN!Cmb&dAPXjqtTDt1TV.ga(=coDH9,:~JL,+JBQmq:%$y#o5WH.7hc-geuDR$EQhQpQ45Fun/$;f=bi?!,5Q81PsdVuD~GgomdDoBK[Up0o/@G$t(Z:J=3Iq+g0]pxl0xy7Rht2U#%fr0000W8t@gYbxq^R4Jpi-?)i6fWox,!?hIpaJ@FSTd/5h0]fkf_IHT#CdZgMr%8^J.02kG,r].pDW%&1nYy#;@U:_f%3dKac45ro)/=HH%&,9O;y&9CQz1f=QBGERBQrv5(mhV3[u6n(AiW0H]PW=?rHjJlKENzZuL7[dMzyKH.UCkgq$4jey(]tcZI^&Cz&yt5z56xxAIgQCf6zO?avjpG,R(L-.g+$7Z4nT&WMm[Zc]8z#&(a?rhRcH,i;oFK)FM[9,!:j=0wA(.Fzw%b/J-Ylt*0x$m*$c?JUqNiZzwgIt$x8kREXExRMh*Tn?/_~Ukgt),7$&k7c;sW.C(2=XptqArCi?Y9G?k*qt,cH!03Y!y]yhRwXbtjt!3)mI6&#sEKq-qX9Yj-Vq*v_P7zev4jWq[IQaz_sY+cXUe.j@FbXmv+h2-htv#QyUAYVVvh1Pb*r&=[7M2E&nC%GTq[Ap[SJUA~Yf^8leO&^sAHm$)M/0l~qfCKb(RgS&[tW?XS4#kWNZiQr!]~.FYk$a/jrU8mlU1c$_pWtpB=PoL2a)0gvYy1W4wE]M?e0CkTXjlPpX-(sIqGem)7RRsc[+[u%:0-grUrKl?q:lxpyYYu^GwfMzi(C0Va5Rh?4g_+5(ZI+6C?!vJV&3j+@[ub$E+91zV21rL9j1Nu32](cU1k~%-*_U+RG@dqlvCzsK4Ku_1#_%SPzYEc756-Zf$cy=03l~H]^pbxsl5V6frWq.9b4(YTzn1#3:H_@v&iox2=.;@FjxU&SahZkHc-w~p/HrF5Pv8j)G2;Qg#aFgbGDAniO=.I#x;prx,elH]6tHUI!clve/MW]lwhU/).+Q/4Q=G*ct&oF7@=g_Q,x=8K44k^5dbbFC2TFCmVp%GQ-Bsk%xaDV+5k0^kt0*WyQShfaySuwL=zGsamO!07W6&kB(FHbZ~-suKifNGh$7WQ*bIoh;-)x(IoQ-R0KBYGSQ]A7?;(6(S2#XC3rDVD1ZYVB.?unyp9OXEUl/HS3y$Wp-oMvR0Lus+HNpfMG[VuHaX9R5ry7xb7+ijP89XP*+f9x/cAPuCoNL[L3!aV0n(N%O$)RYrHK5+i9Ty@R-_*#LFG8F_R3zbwfkcYMTf7KDcoGFBvVfr5gHRxWFenLifdUV2AZ!~Ykbo:4a/Z*2w@zC4zT;n.haEKQ6fGbG=qmE:vYvY3?i/TtbluaPTA[IJg2*6L3=5+AR)fGWh]2~ospIJQ1jqwJlVD21lo7y0S@23L*m?VPvBE&#t)wDQhqd1]%Hi(bd!N99CpcE^fI1@TcnB.%**KFan1_!3=G!C!Ad,%2&1Z(K7cL+LNh*.wq&oH_]SHvgHdi&*,_AzhTyYz)w_UDeBl1B00GW59r4M+(J#QwYNCIJlB^t+*-sNE(HURa34l^DaC:#.4q@1$cv3NBd-$q~3qN6Nuh[Okf%Cd_y!?/@Bswrx~ysSj3(K=.HyrL.Kh@t9^kEqq%RR=58;C!X[UrrH)F;BvNTM)iVNcNGiC+=9r6AE0R+uPMLp7Q?bS-jzA2*%[&0Sq[KpgU1L=m]/CF#kumo[Qe~G;#Rs[IZx#vPDVD+BWma^E(niiVbj;=V!6%0RGLF8d5(NM671AM8~l_vbAQc%l$5_0@F~dQK+&bZPhL2oM7c@(a,d%Jp49Gl6w#zw4OOV1UVIlhzX*]vuHTThi6l2W;A@/)b90[l].7zNu]G?0J:fJBWkHf.cXWw4.uAnuR3_JnyeaXyZ)$E!(aD$QEUJJ*[TnNiZSx&L:a57&$:i.@n@eH^M:eed0~kU*d+Ek;=zuJxEa_GIJ43buZkVx4Sne=U77@y8cP[e3j&_%Pj6n!pwCrU^F~c!Y/z%7MGTgd$b9Nd+VQ*fxW$OcW1GAwj5p:M9rQ(Qy+Gf_ZPGP6K6FMLRqO1Wsf:81zOO#zV!NWSY6n+Qq:p@^!E%NA09URw]fQtM;,4I((+mqaPlbCe4[ZrAw$C&[iL+^6a=Gae6nso8aR746a%L^S?(jmfz(4]1+)@#-[o[~?kQB@A;1g@NYc8P#2FAS-)I.Z4ht5.!KWn*B!j0&/LXt]+1J%PS39VY^:xuCsDZa-=pQKu=D&FPi&Qn&_Ps,USJO9!P6d(d)0SUiQXV1*pRYBQeuw[to9oaYlD~Gc59.AbOM=(/Mop2=2HRj7rvUNZ3Z&,J0:05:+4[,z.d^Z:y$/DGW5QttUW,TB:Pf,GGs8ikgP)-tb:_?:1+!v.EjdI8Qa3*T[pvrWtC8mL67ax/amMM!1pVNX/QWZtQy-Lgc&0?vAh)4hWqI%5%;DB&WgF)ewdIS_M;//v9QUUNtZl&Jd$36D1RhNj/bpUyc3Ku@kqARmM0a7?GBWwXsoL]gWoTiwQ5j3bx@FWK?n#Atm,pn;(Nm)xRcb.X.-(oIO#3*X^OGAUelm+DKD[ps^kNJV].]?&ZM)xhd5JQ@!6?B3[@w=vW+t82wPi!HpCFu;KZn~k]Bi0GSpwRm$-)Ww6R!C?6HUXMh9z*D#c:9P8FLogI&gc.YU:AmdAAZ-uV7:byvxGM_$l=tf1Qg%E9/2P8Ljdf(@-Y-w?sg+84p!p1DbCS!mx~oqBj/qtA+I-=W4%iI.!e#V21rREh_rE2J~z#&)vkmg-kOENql56S!Q.Kk@a.79kkM&IB+*st3b2/rE%,gTSnzeaX4K1$(ydDn;Xwx~Zo=n3rYVOWtz/Cp]43Yz6obc!+Q(5%1BD7z-,!4F4+0UyIlKLXz@[;%thd-QRLo,/=IEnQU^eIggINpp,A,+~F1#@AcKuw4I@#n:*1hG@l[4-FR&R7JHAJqvFllc8FgcV+mM4?Ge!z=s8Pa575r**5Up5j,&CgQxwd:fJ0y3k6?z,kL3)N8j=-UksU!9EhRE=R,7U;t/EbtJ19U4.2v_Ggv0KQnS0?EYQSbxA?fK8IJBE5MF:P:4Gj!/pFuAaisEROwKiI^YSB~(]b/%OUMWNDD.tSP*(1D=+Go3:X,7X?;eOhswPnrEBMOE[7f@Z]?Fdy.X=3IC1M1qT4R#JE0Q7$7o?2qKS!:-NFA^HcCf?d+rS1SLsET#~:5X*Ey[v^2*#YS8$GwPHp,08_L4YybcO76(WNR^[iwaDn@7[wvo&+$wMJ4cLcPjevI*5SWvm3]Jo(Bs9./U4;#11H_&d.A,Nkj8v!][%H.C%h&D_*UghvbV*CsyETnjFR%7F59!^(GDOcq*1F2+HEEM#;:8kdtN-K51Oie,;#194irab11D9;)Q]J;O1ei$-E9Z2f[7paRtV;7.tTzY*9O+POd~s55C.[^gn)=C~3D8+mwZp*C=]C6[#%C*cOaLSsXQsIW#)xv!C~[f_uEVuq7E$NELz[j@H?_]WQuPx:-Ou[/4/h0dzG8HW=q/K;8;y=vpszC#,*kEyM^3;%a,Ip9$_]Nc/6?$yJNxxGQ#egYzn#KQ12D6fOhrJUX$cQN./b!&UG~wF];IxJ,pRQ^X#9#,GWi$I9/9eAuvMgfyDPmbNIKU;)@3o+ik-3W=pRL/00ApLlfui=l;Rv@;5LRU)h0ae/q1Srcs_$oCv+lKhB0W_v:FF_t%IjvyT^20@.df[NXt-vHZTW+QGtNq+x2v~%.XPYyJl?@F#$2L=BXiAQwo&87:bP19ykIBg$;kV(6j7Lx)tI2OUlfOG.&5V04X6RbJX:;P+0^d^2-1koi265SOXi:$rUcGa=_zRLgrK,y4H@k,BU,gvOOw)5dcUeI)d;lcPdEmI6.]&xV&)fykV^Zv.-?qZi4Lc%T=L.7mOXMFz%)jYS@SDyM8!i0A4VF?.Dx8VV:eV2Ph02ihC]lrjRJTpm2PnRU6^V*.NNS0*@):DVX3+e&_Gnm.j+DD3J6zad*J8Xap;cX$#62r/X=c-1I9?h?;0~Kwn:Ic!G--xTfQQ6+2.V+ZYM_ML]v,l5br:Pfv@%yBlNyz%JN=q?STq0K5PX=@=Wx54;PpT5%c!ns^_S#yLLOn:qtP-4c@l]89V30CpE&QOl_04[/[[F1YQ27+DzLpfPlO/sDem%$9%,TBK$)A(+z,AH[9_]f-3FQa$.&kqRo~6t5m^O!A2)qzkWv/)h5MjDW.Y3u,U[1oI0~hN.z$cmNjyfgkoM1(*$SMEhkxW#[CD=Bq9DX#$!#[S1W,z+r-K0T@h~.wX2o5CBH2P5/eX7sQZ=@/]#R7pF_qaQUPlCX0t+P*&1DAT/W%[1duEf]a7/&$.[k)s5iQ0]gZkoNq9llmeVfdbB%]Xm&ui,g?,Hh%YGM47zb^O%S##yMPmt[0J)HFffrPBfm00p.uvj6hS;.HV[&IKiLUxKwRUrVa~a=2S#j?1cMR~S]pO=f!q#1&Gi,Pf=P!u.VS*ya?,uIgTS#-S%yR/ii_=^!bm3o5L9J[1~*NCNC=%/Y)wAVAV[=2Wol+nlQ+IyZ-K%Z%-FB_7C1l-2Ub/No~wOiP;V.s)=j?uOr-1#l8?*LXW4OtCDhFy1Qc9?H^lE;50+OeBIU#Y&e~7@5318N!El8B&Tf!TTs(uci/H&9p[12/E+m/NkPlcQD?0(BL3.pU/:QC6zE_[/[Lj5b7cSz35YdgP*,HWCw)8]3,XIxC6d*T^5FSill:xHGD+6q*ODO+xV0eRBh-!R12Q4z*0[=z/7nkOMH+g[L1JK8mtS/HEh2gAdkE:%RXkG%!4Vy1tb@@TPkPfx:[cQS:q,a8&Dz;C1g!OKjMX;dCrv.Tv=nc~DPmM,k=+PBxi3XqlJ(&Z~??q@f8)lu1%D_lfHiYuEkN)#$&E$oGot@!i,:h:2z#]-Ry3:xv=J$dMs/0C*dG/f;!n0SUU]IN+1sDQIVEuicMCPI32Oa@b7qH5R/h:4ITq07xm*eUtsFv*[a1kKD2W0p[&o-6c2j?2u#/6oN1Hoqry]KTMsb_R!suYyDoRk&plhlHXvJvD45-d+BY&;9kurb#t06/OCoOd/ZX=Kn3%aG23v*A=#o4qQ_gv~Y-h!+ye8_6SH[GBwHgoWDiQ~9_!1qTCVF(LndkMvzDW@,e9Fwj!blz#[q[wl25,3n6*?DYNtPKCn@6MbC3Wj,Lz3&8?NFtjMJ[teS_i5P[7lSLe@2=VZ.PXoT.2#yUU%f-Cs8#AryhSC)nUUHxzht7#ep*X@8,6[8^*pAqCslbCZ&kf&^#aqaVvn@d!9~a[!5K$WtJygOWB$2~IFhYze=Aj6tcgd_nOH-mcg&NlDumg]Y?N.m=@AW1/F4ygZDnIxaE=&6Wm@UP/rZPPRqF@D[jLKo/m6vb$Nch/ih*:3#6OWzAbhga61&7D,$VX(IXni&SH.akF100wkwN/j8UU?/jS^wFr#@,m$p!rK.U8FMC3iYF0goJgz3pQw8vD+Sp:TazRb(qkN7t0esi6H.0h)wd0*H;e$eMCxXo*kX~mXKRZ%10P=HmB=ckoHgEE:pP$cPFG@[^O65)3E_?eN1h.C@FW/%@Ayc8O7MWP/rE_FrPz1Hx+?Lx.+De2p-ivySH#UWUJ!6DtrfSX7MafgZFXm9/wf/NwV2[Udi]df*TRRH^n~HF[UR.*]ezxCX^2Q+c*M([.xV1VCSzYDsk1f#Ww6Ou;22YWMhbnhoP#JoHw7_F([ckB+N*fD5%Wp:qDy($%BnW=Z^FEtG0^F6r/zCmgV$uRLt*ph,$$1RJEaE(^w$_gOZa%:jgmIuIhfv#FRXoQB,uD@.m.d)2x]dGJhFpeb51V6)2dsB&v:79oq09[o.I%b/wio2Zh@%ha+ZwWka_fU.q)!p1O*f74yWXXnNs7sU%Z#bNNlfcb$]7&DHXLBYo/s-0pN+2;BI,ais6h=GlH%y4mtH$l[HInBA!2Wqc;XpXQQ+ttOcwDI;8dWvDR$w26GM(.sroImmhHo.^KOZq@*DSUY=rXSQTXe+17sf)o+Zduq+Y/:_8Jql5tdi&o+aLjP$SFnXL0-C&98w:^SVwGdf,z~;)ZAubRXpETWDyGN9-[k3Pj#7ww^]T:cwuHg)~69#Gk1ghYu6nn-b?3h_prNC1Jt&pm$1(PK^W.^~HoRi2*JIK6f:_v)LTR*$ImL]ibp;y:HS!PLPxx$ikREgXPJ_wSnv;fL*wKPmIOb3,0fVrd9aE;8Q0!%-KsfF:jE,lO1(^Y)*bCB9QFMccXC3tQW#AdlOWLB!*;6!KiS3n8:PNYPQ317kZ,;c820qJL)enmi?,Kg(1c/Z%m;OuB!Bg!w#zkaMQlmiC.+cQE]oDd)[n%gZBO6&pqKn=?,JE=Fb0651[V3NQ9:[=:rNYjxrP^zB4%z4,G[Sb)G0002DpIHI$Z9=4St@Bi+KIc;X.mhW.QN:ou+W[^XsAQ@X8o[JTzNk=UNTT9k!5HzeT&i41EgpXh4+?[JIgpz-3_(O_Jw50Jgtkc2TniR4-S~jlnIm%SX@2/;!/oc33tFjU@Z?$2w(eLS/sH1ehZ8V+tYeufHrHleU7_F!1yf6-:-M1)hlWx?RR1[1ERnpTQlbdnTN=BCox)Re]dKDL!Pk$u:z878I]E8ED3hP:OCSdy#8y!.9I~LX]f.:UK~P$WrdqGG2@QiCI/~(p3qJ8U,GSbjjN+).CgOU[q1RhF;iKITykh_;Y:QgH0nr-:r2L~gdcq4N/p7ANhxF^DK0;D$78wqSnb:t0o1Fxp=xR]+]MHi5007)#&]Cik8jGf)CFB,CsGr+WcK4)D4SIp!kF5Lz3b:o55(DBpBilpblU2TXNLwfjDkewZKv3509^okJFYm#D)uH]IxU#BzHwZE)q5]n-dXUtDqf=x^WejsBZGa(;cRkAYHR(&E7yxjkXi?[VbyF9yQe+qZ2zDd0[YSv?%#3#q-Twi/a,[3)8RKM0Qzr.)5+eh[$cB98$zo~FfHAmNH6jBszTySJ%0oJ:B0.q!k7JFVdk250[f5Z5,Y.%sQ:NG#L,wWL1EGWmDG(h=I+zDTD8bUe@svpVvJ#GE5Tc0n6x;tpuVgS?5b0nFX;TYtoPC6(01LpZJ[gMp].r2iw8u+seQ~Z!u6]83xetpTt35a*.)W:H-p2b-h7=CiifbPBhgtv&4;aCauzm@Sk!TL~A#Gs$bKn=uZ~(kU4n_](pSzmMbMYlZS@T/QmcwV$1gjVh01/JD=KD/686+A(SwBNl%mO!a;rSIL0T=zJB=tb~BLE25i=B@W0A4hdAORal^A,B3U=y!9ZfE&^,!oAl?@pstQk#d(2:dhra]HLV:CcISjETgFG0D2#A$oH#OxF4mjs;[^CDpc/%o/%4q:]uHGnOy2DYMk*-0Q30FRiZF-UGZ5Knk3wwgeD1QUH9oAV4&V#Ga.m5Cld&lu#7%uZ^FK0_Oq!Jp~gW3cNyS45T0!2mpTo#zjHLVrLI?9t8*^z4-fff:HoVex?@$6;wE)a]$6i7P9:Dbbvb@!Vp9:T3e#]JWsv*Ako+&WrU3_ipz)wjDw0,R178^MCTmB#YH7hG,,;B6K=O*?TjiTY%GLgLe2/[Pshdp92~;e3qRk-%LmvC/f)Wja+-+j#R7p+@F@?976qL3[OsRQFgU^7g?bJPPaRLdaA(N_@U)9&Z2b,_;(38YROGj^fFJ-Hd$Oy^7u[4v3X76*04UhecQH=?W2VO-M_0MzbLFWb%8+GwTyKcG2]5RZU%b^^cG[mgvm*5~tW,^D5C8vvU.m1nPArzz-5)VEk/#P&Jzsr)-41qiVUVbzr&)td@ntt*9?uF3=5yp/MTM-:gBDA?f4L1:-~yD^I&=o8Vl*ZKwhZqHgv@n*+_%][O_As8!GhBcMN~_mC_[,T:+.u*u[!Q$)^7YTCEp?,j-%q9gw4OyEus039YAnQg1U!_@^UX3;s@=88^$Rj]uF0UFfSg4A#B5jUN-]*mTZTIEpR/~]!=$#!WK6)iJ3;AT.t~IcUO)_U;hOuOum]!3_m=5JX5/@*:7b.6Y+S3D)pcZxsN*6A]MY^E_9xZarMW~j[n@:-qMn;?EB#gv&Pq%]YAjdzNJR$sSyCj9U;E&YRwE*sy+;M;gPZ^bCzSEEXQzP3gVOEO)App&Db/6Gf~KZ=?w7W42)l7A,K0(,=CQ1iawZTo(DHg-weSGI#R$SpZdwB5&oc6Di6+M#myqy6-T9zw(tRl145@iutS(SkN%EfA7TKLeF2&i2FJD^[$8ru#Gu1ZpEM@-RBewrv1]Ej1Auk@r7Ab6z)8g7(FOat@OCIr&?ip@qp[x@&Vp[uKgjGYP^f*t]UkK.x;%q8CzMzmu#?Z?;G6~j3&n]3izpE_IF8(]z_r%sO?P#Qw)zMCxPO8ti8^G6e/J]aXqY)!tWB0h-E7~kdwQ&hQa)H-I/:m4i6^IV.,WwTb]HAlK~TSJvgk/RHhP?H(-hv/L7~lzp$~[%27,Nti,nX_+ZpQL0Aa:=u@b?2p%iEkWYCy9YAUTX2~B241B6_IjaUExBNV0%qV1%JhwjnyTOMDChQJZHf261g8re#a2(?G5[6TcOl_n8V:nP7&Fh0NSRW]sId0*pRKT[orA~vg46Ny*/:~7J,-A=X6qhmUX6S%~Rg=S_Vs#WO]PDV^:ehF2~uBkTZRsawXW2gSMBJctt!sonrGDlvlM9Dy.1or0@Q-Ez[^J.Yl6ouSj+)[Lta6NSMi3_jY)3O-r!w~f;U15^g2Sm/j3%)m!h@+0@q?Hq*c)maQ%w1z:41]UKh5!Xdq]Za]FH_B:-4-Rhy4fWIZW!W7]izwTLK=bOk0LTk#^d:boS$OgKKri!m@zGwy-p%5iP),C/pI;bmkaZwQ[SLQNG1)u=RR8x1l7QK]-sE!ck!cl*P&S8p_]Uw06Jo^olK0w7Ui0wr=Gf^V:q,6ZqRP$!rAx7N7ExPW8RNb6&[i$Q4O*&Ea=1G#%I@ra25Otw=MGZxX8:hHc9V.W9_,NXr:j%1HBkps,nsVF#*Nv[CtSf2PUb~U/V/F+qJH7ED#36u9-aFv/byGut-E@wRA,QpE2z:zz0BGe1P/A!xqP24U!%qRgnP.njdSmL:oQBxuh%r%1:k*F;xn9g23-(j;ZezKKbX98p4bVF*CB[1Ya2"⟩

@[no_expose] def decoded : Array DecodedHalf :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Codec.decodeBlock payload

@[no_expose] def half0360Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0360Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0360Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0360 : Input :=
  mkInput 120 0 .bound
    (16277298666254116966492844563595225186504015684291793 / 83333332999999999250000003000000000000000000000000000)
    half0360Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0361Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0361Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0361Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0361 : Input :=
  mkInput 120 1 .bound
    (2429341584498224607568531604705067628366571812300768812639671761319633 / 13948259660752976804484652286969459481067852450000000000000000000000000)
    half0361Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0362Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0362Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0362Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0362 : Input :=
  mkInput 120 2 .bound
    (250721898840115686959070264231317800813673180546345227581725437777406541539003 /
      1452943684149950725978408594375205645827876561261162343750000000000000000000000)
    half0362Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0363Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0363Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0363Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0363 : Input :=
  mkInput 121 0 .bound
    (1559738077523342364154288272763862350454028571518037 / 7812499976562499921875000187500000000000000000000000)
    half0363Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0364Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0364Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0364Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0364 : Input :=
  mkInput 121 1 .bound
    (97240203479208546710599885684053007635911581432328254009443407 / 573540687641592499710348761077145804437500000000000000000000000)
    half0364Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0365Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0365Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0365Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0365 : Input :=
  mkInput 121 2 .bound
    (216882380046619020295401705290611212083313094316344158538014304050499627121 /
      1292378348193343416528264108946516004371998120667500000000000000000000000000)
    half0365Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0366Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0366Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0366Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0366 : Input :=
  mkInput 122 0 .bound
    (48850563003447250681059338567160603 / 249999999250000000000000000000000000)
    half0366Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0367Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0367Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0367Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0367 : Input :=
  mkInput 122 1 .bound
    (245023357780008514436215433590788217594936717187586929329797576731545111 / 1394825966075297680448465228696945948106785245000000000000000000000000000)
    half0367Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0368Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0368Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0368Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0368 : Input :=
  mkInput 122 2 .bound
    (245023357780008514436215433590788217594936717187586929329797576731545111 / 1394825966075297680448465228696945948106785245000000000000000000000000000)
    half0368Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0369Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0369Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0369Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0369 : Input :=
  mkInput 123 0 .bound
    (3324962955738734220038767620316579 / 16666666700000000000000000000000000)
    half0369Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0370Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0370Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0370Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0370 : Input :=
  mkInput 123 1 .bound
    (55308621008990859081638666391013613132473266005688209718314921064840966143 /
      323094586725241266760635585733132532352874060333750000000000000000000000000)
    half0370Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0371Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0371Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0371Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0371 : Input :=
  mkInput 123 2 .bound
    (55308621008990859081638666391013613132473266005688209718314921064840966143 /
      323094586725241266760635585733132532352874060333750000000000000000000000000)
    half0371Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0372Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0372Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0372Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0372 : Input :=
  mkInput 124 0 .bound
    (2345702643461775023265543352911374246611732976040748399795007298785053221096193623011 /
      12625342564129675339403980610661901709012676809539172923288750000000000000000000000000)
    half0372Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0373Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0373Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0373Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0373 : Input :=
  mkInput 124 1 .bound
    (32368346431164446563451651173205781687281395850062162727327976583348851317 /
      178008073812421902886309779885433077810367347607500000000000000000000000000)
    half0373Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0374Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0374Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0374Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0374 : Input :=
  mkInput 124 2 .bound
    (8187872024123070642962259782799820735830421718448670293700130650561123253160947407 /
      44502018364101438815366493528203379509875297996691326196250000000000000000000000000)
    half0374Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0375Geometry : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0375Rows : Rows :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0375Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines
def half0375 : Input :=
  mkInput 125 0 .bound
    (3953109111007105587350944909990936741396912366408969 / 20833333062500001124999998500000000000000000000000000)
    half0375Rows (decoded.getD 15 defaultHalf)

def rows : List DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row := [
  ⟨half0360, half0360Geometry⟩,
  ⟨half0361, half0361Geometry⟩,
  ⟨half0362, half0362Geometry⟩,
  ⟨half0363, half0363Geometry⟩,
  ⟨half0364, half0364Geometry⟩,
  ⟨half0365, half0365Geometry⟩,
  ⟨half0366, half0366Geometry⟩,
  ⟨half0367, half0367Geometry⟩,
  ⟨half0368, half0368Geometry⟩,
  ⟨half0369, half0369Geometry⟩,
  ⟨half0370, half0370Geometry⟩,
  ⟨half0371, half0371Geometry⟩,
  ⟨half0372, half0372Geometry⟩,
  ⟨half0373, half0373Geometry⟩,
  ⟨half0374, half0374Geometry⟩,
  ⟨half0375, half0375Geometry⟩]

private theorem rows_checked : rows.all DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.checkBuilt = true := by
  native_decide

private theorem half0360_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0360, half0360Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0360_check : half0360.check = true := half0360_accepted.1
theorem half0360_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0360Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0360Rows = true := half0360_accepted.2.1
theorem half0360_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0360Geometry half0360 = true := half0360_accepted.2.2.1
theorem half0360_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0360Geometry = true := half0360_accepted.2.2.2.1
theorem half0360_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0360 = true := half0360_accepted.2.2.2.2
theorem half0360_source_rows : half0360Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0360Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0360_source_check

private theorem half0361_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0361, half0361Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0361_check : half0361.check = true := half0361_accepted.1
theorem half0361_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0361Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0361Rows = true := half0361_accepted.2.1
theorem half0361_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0361Geometry half0361 = true := half0361_accepted.2.2.1
theorem half0361_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0361Geometry = true := half0361_accepted.2.2.2.1
theorem half0361_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0361 = true := half0361_accepted.2.2.2.2
theorem half0361_source_rows : half0361Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0361Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0361_source_check

private theorem half0362_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0362, half0362Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0362_check : half0362.check = true := half0362_accepted.1
theorem half0362_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0362Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0362Rows = true := half0362_accepted.2.1
theorem half0362_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0362Geometry half0362 = true := half0362_accepted.2.2.1
theorem half0362_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0362Geometry = true := half0362_accepted.2.2.2.1
theorem half0362_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0362 = true := half0362_accepted.2.2.2.2
theorem half0362_source_rows : half0362Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0362Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0362_source_check

private theorem half0363_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0363, half0363Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0363_check : half0363.check = true := half0363_accepted.1
theorem half0363_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0363Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0363Rows = true := half0363_accepted.2.1
theorem half0363_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0363Geometry half0363 = true := half0363_accepted.2.2.1
theorem half0363_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0363Geometry = true := half0363_accepted.2.2.2.1
theorem half0363_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0363 = true := half0363_accepted.2.2.2.2
theorem half0363_source_rows : half0363Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0363Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0363_source_check

private theorem half0364_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0364, half0364Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0364_check : half0364.check = true := half0364_accepted.1
theorem half0364_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0364Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0364Rows = true := half0364_accepted.2.1
theorem half0364_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0364Geometry half0364 = true := half0364_accepted.2.2.1
theorem half0364_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0364Geometry = true := half0364_accepted.2.2.2.1
theorem half0364_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0364 = true := half0364_accepted.2.2.2.2
theorem half0364_source_rows : half0364Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0364Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0364_source_check

private theorem half0365_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0365, half0365Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0365_check : half0365.check = true := half0365_accepted.1
theorem half0365_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0365Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0365Rows = true := half0365_accepted.2.1
theorem half0365_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0365Geometry half0365 = true := half0365_accepted.2.2.1
theorem half0365_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0365Geometry = true := half0365_accepted.2.2.2.1
theorem half0365_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0365 = true := half0365_accepted.2.2.2.2
theorem half0365_source_rows : half0365Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0365Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0365_source_check

private theorem half0366_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0366, half0366Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0366_check : half0366.check = true := half0366_accepted.1
theorem half0366_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0366Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0366Rows = true := half0366_accepted.2.1
theorem half0366_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0366Geometry half0366 = true := half0366_accepted.2.2.1
theorem half0366_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0366Geometry = true := half0366_accepted.2.2.2.1
theorem half0366_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0366 = true := half0366_accepted.2.2.2.2
theorem half0366_source_rows : half0366Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0366Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0366_source_check

private theorem half0367_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0367, half0367Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0367_check : half0367.check = true := half0367_accepted.1
theorem half0367_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0367Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0367Rows = true := half0367_accepted.2.1
theorem half0367_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0367Geometry half0367 = true := half0367_accepted.2.2.1
theorem half0367_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0367Geometry = true := half0367_accepted.2.2.2.1
theorem half0367_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0367 = true := half0367_accepted.2.2.2.2
theorem half0367_source_rows : half0367Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0367Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0367_source_check

private theorem half0368_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0368, half0368Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0368_check : half0368.check = true := half0368_accepted.1
theorem half0368_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0368Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0368Rows = true := half0368_accepted.2.1
theorem half0368_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0368Geometry half0368 = true := half0368_accepted.2.2.1
theorem half0368_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0368Geometry = true := half0368_accepted.2.2.2.1
theorem half0368_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0368 = true := half0368_accepted.2.2.2.2
theorem half0368_source_rows : half0368Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0368Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0368_source_check

private theorem half0369_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0369, half0369Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0369_check : half0369.check = true := half0369_accepted.1
theorem half0369_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0369Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0369Rows = true := half0369_accepted.2.1
theorem half0369_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0369Geometry half0369 = true := half0369_accepted.2.2.1
theorem half0369_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0369Geometry = true := half0369_accepted.2.2.2.1
theorem half0369_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0369 = true := half0369_accepted.2.2.2.2
theorem half0369_source_rows : half0369Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0369Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0369_source_check

private theorem half0370_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0370, half0370Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0370_check : half0370.check = true := half0370_accepted.1
theorem half0370_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0370Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0370Rows = true := half0370_accepted.2.1
theorem half0370_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0370Geometry half0370 = true := half0370_accepted.2.2.1
theorem half0370_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0370Geometry = true := half0370_accepted.2.2.2.1
theorem half0370_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0370 = true := half0370_accepted.2.2.2.2
theorem half0370_source_rows : half0370Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0370Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0370_source_check

private theorem half0371_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0371, half0371Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0371_check : half0371.check = true := half0371_accepted.1
theorem half0371_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0371Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0371Rows = true := half0371_accepted.2.1
theorem half0371_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0371Geometry half0371 = true := half0371_accepted.2.2.1
theorem half0371_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0371Geometry = true := half0371_accepted.2.2.2.1
theorem half0371_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0371 = true := half0371_accepted.2.2.2.2
theorem half0371_source_rows : half0371Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0371Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0371_source_check

private theorem half0372_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0372, half0372Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0372_check : half0372.check = true := half0372_accepted.1
theorem half0372_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0372Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0372Rows = true := half0372_accepted.2.1
theorem half0372_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0372Geometry half0372 = true := half0372_accepted.2.2.1
theorem half0372_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0372Geometry = true := half0372_accepted.2.2.2.1
theorem half0372_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0372 = true := half0372_accepted.2.2.2.2
theorem half0372_source_rows : half0372Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0372Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0372_source_check

private theorem half0373_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0373, half0373Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0373_check : half0373.check = true := half0373_accepted.1
theorem half0373_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0373Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0373Rows = true := half0373_accepted.2.1
theorem half0373_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0373Geometry half0373 = true := half0373_accepted.2.2.1
theorem half0373_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0373Geometry = true := half0373_accepted.2.2.2.1
theorem half0373_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0373 = true := half0373_accepted.2.2.2.2
theorem half0373_source_rows : half0373Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0373Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0373_source_check

private theorem half0374_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0374, half0374Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0374_check : half0374.check = true := half0374_accepted.1
theorem half0374_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0374Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0374Rows = true := half0374_accepted.2.1
theorem half0374_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0374Geometry half0374 = true := half0374_accepted.2.2.1
theorem half0374_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0374Geometry = true := half0374_accepted.2.2.2.1
theorem half0374_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0374 = true := half0374_accepted.2.2.2.2
theorem half0374_source_rows : half0374Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0374Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0374_source_check

private theorem half0375_accepted : DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.Accepts ⟨half0375, half0375Geometry⟩ :=
  DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0375_check : half0375.check = true := half0375_accepted.1
theorem half0375_source_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.check half0375Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines half0375Rows = true := half0375_accepted.2.1
theorem half0375_box_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkBox half0375Geometry half0375 = true := half0375_accepted.2.2.1
theorem half0375_geometry_check : DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.checkGeometry half0375Geometry = true := half0375_accepted.2.2.2.1
theorem half0375_role_check : DiskCovering.N19.Lower.Residual.Hexagon.RoleBinding.checkInput DiskCovering.N19.Lower.Residual.Hexagon.PartitionData.boxes half0375 = true := half0375_accepted.2.2.2.2
theorem half0375_source_rows : half0375Rows = DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.build half0375Geometry DiskCovering.N19.Lower.Residual.Hexagon.HalfCapacityData.lines :=
  DiskCovering.N19.Lower.Residual.Hexagon.SourceModel.sound _ _ _ half0375_source_check

def actual : List Input := rows.map DiskCovering.N19.Lower.Residual.GramData.Hexagon.Row.input

theorem actual_check : actual.all DiskCovering.N19.Lower.Residual.Hexagon.HalfInput.Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0360_check, half0361_check, half0362_check, half0363_check, half0364_check, half0365_check, half0366_check, half0367_check, half0368_check,
    half0369_check, half0370_check, half0371_check, half0372_check, half0373_check, half0374_check, half0375_check]

end DiskCovering.N19.Lower.Residual.GramData.Hexagon.Block021
