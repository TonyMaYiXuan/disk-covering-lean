module

public import DiskCovering.N21.Lower.Classification.SixDisk.Compact
meta import DiskCovering.N21.Lower.Classification.SixDisk.Compact
public import DiskCovering.N21.Lower.Classification.SixDisk.Fast
meta import DiskCovering.N21.Lower.Classification.SixDisk.Fast
public import DiskCovering.N21.Lower.Residual.Network
meta import DiskCovering.N21.Lower.Residual.Network
public import DiskCovering.N21.Lower.Residual.AngleEnergy
meta import DiskCovering.N21.Lower.Residual.AngleEnergy

@[expose] public section

/-! Generated directly from the original six-disk certificate. The table
and DAG are parsed in Lean and success is required before any field exists.
The positive rod weights, physical labels and rounded lower responses retain
all three original models. -/

namespace DiskCovering.N21.Lower.Classification.SixDisk.Data
open scoped BigOperators
open Energy.Analytic.Exact.CosineBoxCertificate
def cap : ℚ := 59 / 50
def budget : ℚ := 4 / 5
def target : ℚ := 25 / 81
def pairs : Fin 15 → Fin 6 × Fin 6 := fun k =>
  (#[(⟨0,by decide⟩,⟨1,by decide⟩), (⟨0,by decide⟩,⟨2,by decide⟩), (⟨0,by decide⟩,⟨3,by decide⟩), (⟨0,by decide⟩,⟨4,by decide⟩), (⟨0,by decide⟩,⟨5,by decide⟩), (⟨1,by decide⟩,⟨2,by decide⟩), (⟨1,by decide⟩,⟨3,by decide⟩), (⟨1,by decide⟩,⟨4,by decide⟩), (⟨1,by decide⟩,⟨5,by decide⟩), (⟨2,by decide⟩,⟨3,by decide⟩), (⟨2,by decide⟩,⟨4,by decide⟩), (⟨2,by decide⟩,⟨5,by decide⟩), (⟨3,by decide⟩,⟨4,by decide⟩), (⟨3,by decide⟩,⟨5,by decide⟩), (⟨4,by decide⟩,⟨5,by decide⟩)]).getD k.val (0,0)
-- Original certificate SHA256: b902364230a4e569fdec0a0b382c04c88e37c910394585195b40bda378534ae5
def tablePayload : Exact.Certificate.CompactStream.Payload := ⟨754, r"0RdA(3kn7DCM69FQ$#2y001-*z#].wARx;u1PN6,tQ+WH;eu=D-2@K)$mJ,sI-#L[HNqE!1x^p2L7Qy?MLa640u1YDT^JE/20Vt$x!DK,0u06&3&-Zg20sUYhgT8,0t]:^IK+tX20%w)5C#@k0t@UQIs2UG20=2@aH$&s0t^x8HC&Y9213S^ctIcm0u1@HF*9!321EwA@]_5%0t@TPW5@Dh21Q1E!A:aw0t~X!D[v]f21bSyr?77)0t[R_5Lr&d21mw7dMq*l0t@rM!t1oW21y5i4v97a0t^RB6:a]s21,VxHrYA:0t^vy?eQf]21^wn#vDHZ0u17NZ+1YY22931l2bzg0t@PdsiHWZ22V!hG=45R0t~9sU*Fh@22h9DwW&[50t]^-hM9td22sa2$g5KU0t^5Vzkd*X22%!!Mxa*#0u0PVcIt+722=8K1czGz0t~^BCo^$^233ba++SY,0t[-#Mz1Df23E$crYd6r0u031OSn*423Q99JLhHr0t]yJq?o3523bZOb(LxX0u1c#x!@(%23m%,FEwrf0t?xx.F[US23y8-LdJ0c0t?ydYKjmx23,bii%4^/0t@fDgu2Eo23^)z.,2$R0t?J5PNild249D8E+BjX0t[G?$f=uc24KgWLUn%u0t~RF)hJ]T24hBiM)8FKrB$]LAM[wpBm?0f-_ghURzEG5W;X+XV(7pS5;90;[dRA%z(JY8xIhh~V5F%+Xh+^6Es@BS)u?H)RmYx.1R16upukd8c_SO@tbDbqxo]9:P^L86OhNMjL7M?aq%3BDS~*gYN4E8FodE[I/3c62p(q[N8M+:@:?6V^[4w:ldL*CZAP]E!;J]~Qz1N#poI&OGNvS^V:0zl/ja#4!0S0nM?QxJrk4z-b&K;Uf=_vYA7AlZCg4*qQ5NAwx@JrENb;sK9McZHd/zxPL?*h+62iFHL8AmQiw$DHWaepB$ec)/z-2@FjU8(u[d0v0#sFzFLL7V~%^0T.Nh)6uSAj+^Nq~#f)xSsD5%Yiwl%K,*f9#zR=::Z(3GP@*CD?5=dMZ6*S/.T9wKtYxQ2D-XA27hJgu~%MFagYKG;+twlsYkO!5M[9R;f?[1O=Vmp@2T;K-(&uJ[!ob!QcFP@8EP*=C7%!kHeGWVdzA;/Kp=Ly(:[CAEV7p7Tg&J3fWZL.H%492nWjbs2r_beJ+GDcnk2X~LjRj8uYf@9Ly+r~nqJDY47*nenL&60d?+9hxTWixpb%x[OOh;yU6UEmFLlTDgWQ0F/IBpgRm1C#1Q~uVw(x=73+yz_1#;~~7N8)?rjz8wYg0qz24Kse6dtny.K41jT[u;AhzK(a6y(qq08Mf2n1brlwQGPu&q@D5VPsjr0u04h+mA0-b1_P?G[nFGil7i;*kl:Bw2YR3gE95pF!WP?Urz9UF9PMTlmr/):*USeK[_sg%%yn1UbH^U[;AJ[%R-+o0S0BuU0!0KUs:H2GhTz*?ymmPYqoDyYT-&~L7Bq!x[L*@tN&0USGA?QFaiwE.bv]zA@YY]W[w/_HyKb6/hlRq=[MZ$0E0AjPuj*wn%UmmrZ1:dUOWUD?c$jf-^mG]Ak9U6QBqNWoPE1Z%k&aCi2(*[W)zxz61@Q]Gh1KCV#F]A@i9t0^9T(yz(Jb/t:]T00RV#)ijF]HfP*$wSZ#1W2LT2eahWET0S0YL%(#tw7y/9/7yg2_0u0-NEWB3oL.AW~t%ihT1R1(7,;rt]s0c7PS[emK2s3$Dd[ZiYpb%lR*%qe_5N7.drD~;&-2?+:woZYAAkGbQPa%z9z(Ik.UjXL@L7YPU1(+GY0D_Swo?%hCgE,aEsnW540R_P]we*)P269VtR=[3!0t~/*N%jU_4CU7Xj0(5]1Q?^P2RV$;8O^?LEP,GI2s2qZ8V$L~Goe@jVQQcV5NCj,vVY?yXH2:M64d^=Aj)T::c.E[SfoE?pV;EVu:l5Eb,]QCE7HZmGJ$)Vsb#1LFpnJdn5p.yz(JE,.jBcwc(IsYm1J=K8FB&)V=G=dCrL$(5M+MwW1btJtZ*JWl!d89UI2q4yTjem]M_/y83_-=(OUQf9*6xwGe2O=-2@WCbxK~:5@tY6d5xXdguwv=LA&rpC:ImR2s58%$;ygk9z/]ek.v&au:e7vb5u(j11R!14ADBs1BHqLl493:?!iK(a1drLJR1Of(ma;ME_o+q9pnIm/%_cc2mxW@1Q_i)iJ=~O&nSd6ImfVMc^ah@B6Ld)ST/c1222sN==LBd%E1Bqkn!nbU.fiYsF7,xww@ptkR$FxN?;L#*iYhr@BO_z1R2&.[ES28e/fw.fwerGvw%UGL,P-lkk^778F^mTi3:agF,P@)P)VzQz(JI?WFK=h7xO4.9SsbTFF*tt#vH:f+EPC/AkOKUaMqdt[KUfG4q;7^(E$cvdqS%Ufe+1*GDcvivUZ3FZwN;]x4g7^KtYUQ&50lM6Z4FJG/E!PJE8&%0-726[Z?z,5MVEMvO1j*]OuX[D0XCGXn/zXp5~cRv6ttN7@MRDiX%h:J-d~)$mGbsARx$F=J:sbJ?A/7S^Mm:9nk::5iy]pb/:dJ2s4WZA=*i~](_u=Ci;]/XaIvEwfLVjM!)D,GJi$NXO4IXhzkofB@g5zfP*c,kj1oTzv!sjIH8hYW?f2I4E+BFXQlp)gE:+CS&wG[//hC^d23kTXb3a$yg*9!Ro-:fkv6J*-.Erjq*CZQ@)OyT0t_Tkq]B-/*QLWx1%)O=+=KI-6O[v#?whmGgDVL*m(k:a:A:6mB!EOUAOsn2)*f-jAa74b%rAsX%J^;QgeNK3K4p7)0S0F)Zn+l5%hYj2X0gx[9v_!a3f/q[$!/bzL7bm9i[THg?+bPkJ.sH#f&vWiJL#Rxo7bwsXWPPS@1pjuTNv@Y7k]zs0D~aalMrEFe[?4:5zeUZQuG8FMa[ec5eu7HAjs!Up6a(;+SDuJ]!Mo9xd8=AISxRDw(i#PGG+PY]S~+fx(xqbMulxQKtYq/]yJ,^/e6WPq-Hb^Q)U7T!_4V1=Jg+(5M=sC@_MEEW,1g?5=hfYAj.ks0f^Up%w8aLr7B.[L7J/C$b[;pn9x)E2o/CVgB8ZYI@I4LG02wtge[!B22!NNF=H7zW8pnt.6Z#.4721Y0z@m2$YK($Uc:;n89M8KO60Tzk@AQ.xtIhQFx*s[k^9V4CW(lw?H2ygWZP,5+%iBAQWe?o@RtV!%UiswX5-[Mt^]x]P9Px6m%10KXNJH*a9Q&@od7^ZFU0!w]fhvD2#5YVJOG0-1i@akOcDVGVc~7ndjSS!p^xbPCK:@?V]#?S]sIimSGd#;I3NTW2R%Pq2m~3NR_gtd@!tN;jt[dCC.rq-Zo2eLo/$3QndpDXtfBxxH,5(g?o7Nk0u0aNcmbCdo1*$EgdbH=NZ/4/(wEX5F7Q1*gEUC?CuYcipk~75hplsGPy[vHF2$zWO(+pJ%@cm[k=Dam!KW-$-XcA40S0M,yzy6:#6TU#PLAOagy-w_Ybm)XzbG:HL7IqlG@B]rKjTDy.D-D)L-;)d=3p;2fuQjFW~:~?9a/yT=7T2C.E*-8fP*!NzE,7EUQ:q5t%nFpzN7:hbtK&Gn2yZGAkB6+*dSGaLwBS.0k:^5t?o#Y1?+2UiXMFpGh&U9.F$YYFlk7,Yb!VYfI*um?w4FjC+oL.+2c,wNoWELniA/Y9Qkxg5N6aGeHt5J)3)Az$j&Q_+yH^%]?//3VXTU#8MlU8(Vpl8U3F$KGAea]fFRArW9)@Z9I_b9Zh;!*.,Gw04KYp6F~@hw2s3t!V.c7hJR^5@$Y3bka6mzu).Q(bBN_kE4Bq4Hl].t2pf6)n9.3$~KoDm9Fqgp0/lDB%I0)~/G~$4R+oit=P~kWj1R24HR!Ywp-49y:7C9Tqc-Fz-=N*k^d[BMg25^ws/n/?Qakoc?jgXaBPzW/MX%%TMd(#EEoM:sNiSocf&DmFnHdPY50u1Bh-9=P9//1M[BpCY6EWi+Fax^Uq6v]*&gE:gTjb7$_,aqik4~h:Ga0oM(]nqoQdYaGpIl%1[)=Oi&^Hb$4UcS.E2s5S)!J+nuP,6XVBj.NZR00fu1@Q$:v%G9eARPOv8&m*-BHYPo05TZzAjk^q*@ia8Bp$CPPsLUu7zi:1kB2fn@Es:ffn)NeZ$JVJ3NC@q]TE.pgCK1Da^+J=v4YFGKU50_U;9jK;-s45iXMo$2~XN948RC7DX&c_(&ge941%Ng/bb77:WhX4]zfZi0D~aB*n)OR%En?mG(V,n5#S)mys$qXby$w]G7eAfXRKfd2Q2MB]M-QW0t^!W@5Z~ZKLN@W4F855LjZ#zm,-B+B=b5G$Vfl+QP5x=L5ubPWQl,)gwxrFnE(O^7?Bo/GvpWqQa!WYZ,5_kg#Unlu!6urbMHSu=&XKn!=Dmu]6GX4JRsW*z#zz6.RT;*g+M[):V)S?0t^)^;.H8^WCR!kS:/OhAjoDus3Yy*fI)+#uQy$X42HARfd.wB1Q:P_kCYsY$Z$V0n+)I_L4fo2Qe#QLhf~v/KF9(L7%JC=Xc(]rdOb=w3-,a/i;On+,3$Oh?VqyvxB;7?UuvBORL_$&Ke7iu03gVOB!ct]jzB;%#3;ok0t^=bIO^_b1OyoSs-sKLAjp@MKG8[4fI*O8jKM$:42mP?%3y#31R1mWgiLWr$gDr/bY^cnL7wyz0zj64i(^ty$Xo&p84@gclEH)oz&;ojgrFeEi~buP37SAbqxTYOI06ieJG5!6iNFLHJ~;lZKp=E8a&^%;Uw_c60jQe@"⟩
def treesPayload : Exact.Certificate.CompactStream.Payload := ⟨4841, r"2mw./k@08[paqBq0S21]2L%HHGYbj]P%^;@xBzzsKwrZpzrYFrNDc=B1XUG9AR@!x#JvFy:ZLqU82LoEobgox;,fpZF4yE8x$31NqrKvr$@NO*:buf8+2V8IY3lsT(l+vX2oLI0[_58ML!tPG=P]DOb;QZw/kvsmsE13rfT.2mxc5.@t5Ggfyq[jBOENuD?)1OXkm=b)FxPlPJSEWTnCh8jreC6GLtMLY=Pgy.=x(ffW2$qmdB%y:ICFtV/zY0FfvSI/q0hA]JOmbxq)dn87KphHsG?A4/%i=+JlvC=UTvu:)iZJ8l.:D(pc3;ReyWC]Y1%3_#S;m^PjaTSde0SIiFJL*H7sh]D2kHko0j*U:$,=0FKb#5/ZlCn9_eU@LSGi5]Z:7LblRCUPIo-;c(docPSLm;T7jo;Y_z&LL:l!rzjMzIXbu]I+p6QYdoGKXs,dEe2?y&DbH44OjaQA+h$i(!&Ch$*;:d^JziT/?:i;$d!@;1V6bXy2BVp/6hA6^-4Dkw3u/OE^3]V&PeNrT%yo)hIMif!!h^,5NcM]~gqs:0)62n43E$6&RxR)f)C_=Y%6#5dS.s=oLX~_mIgsDuL/#xc-0&wsl;Ho:-n:8nnrVL5)UH9UEN0kwx-YL@!NNQ85GM*Hr6e,P2c&I948Wkl%RhpP)Q]CgP7=/Bf55-j,+IJI$iC7wGmPLkzhA3H=uRQOTRYr;a.s4ybk*MmH&v^lUAMeYfuFV7p0WRY3o~^#AJisvnh-^9&]KptZsT45ECMjYXJnxvs28qJQdSN.QTpF1rPzEMZPjw,dqI0uN?Tu(vNQ,OiYW,CqCygQ;K+&dJ9m+KeOfy)*3]?GFm!n]!Xx,s1#0^4ko-L~.I-QDtc$.!PO[Hawslr%jzG8.FwcZ;MP&rLZ._n2wT!)TwOL)/HsI?Qwq91.aZ3%Z@:oq%0Axuu.J;_-Dc$b0X$a$n.Xq+!I]T@wnlsHK#xqBE&iXR52n!V=AA7&t8KMUyaHEz?2Kg:Y:G:8G=QxFpUP^*S_1TZsDK_):FC?2Rp2bOz!9*Lr1f2x/U$XO7oX$&x.dZDHg$aN.8h#R~.VyYr)wIW6y2!LDf&lNRA(Jn*rp=h6#GHQ$%(Tf.O8!.D-o$=5bH+Toy]Cw3OO+Y55G6N7uW-%HykjD)qNlZAzD@:q3F](~P5=M7YGNZ@OIXHOpEHblAj6myET~h$dfiN)#(qd)jOeajpLsZPmq]Rd;@XJH$F$CPyCygUG1o47rXGWTHIQvp^YGtRUpO_Jtj[_A#R1,ivhIk(I5YUYRQB3f~(TzbA1nH$51_LPM*z%NVgPKyzH/ZhCed))F%^8Eri$y=wbvu.3L8=k,LSQfI)l6M/YPscDJk^]?R!vaFm7[KMG)t++g,HWk%DiH85_jW:CzkS!U?Ka[HPaR&NYzzi?2%WGZdgs2XEf8UJq-FvwH~?q0sho#R:NyCo:bZNgUfNYx0)r-n=Nj,M#yTonXQ.v5A@2_i:YCt#,v%6mvZiInt[Sqv,#q=73^#HrmH+X.7bK)]%=z3U/8rnMg,oBBT]?y-KhSDx*lN,p?N+_2mCppMj)[zlTs^@oOy~kICn2*rx.Ap9B!sDsg[A.V#pkMzcMElK6s*Up?3P@l]qs?R#:pnc&#~eO&BLA(?h2T5R0;yF$QqeCz-cmzKc9sGn2=BCq8MQL~_+osO/f6%?_PfX]9+MXtc)+I)luVhf,,yoOAlCn51Vo)6HSku5KyX?R6@xusWj_D?Xk3i)3u3GtBzlYH74PiiU+,t+^n?iAq$a:fD]dy%dDa,5zeuYkDo/L+@6&8_q$1)xbMr?:9wa?-Iq05b(=XAoWuhR~Ye6/%(z[tMia-JabM,r8QN[bY1T7%]4jB?9);$8gExTRo(81F,YAb2c0v~hpVW18azx:C7NpM3FexlvU:(8c8??1j=jy(c.vrqAAVrUJafKiylU@jiM2c=0sqEh[G8*.$ZGPH=ff@vjl2Ij#SBwW9(s;YnlD,O;L3hhA7P;hfus2MSCse&G4VeGyG0G,KQmPgPsqjeJo@.y[/7Do$a+L#8fo8;d5@Wjx=!HO-TXS%4js;w[A8aNWev?G/4[]!X#rc/Sb*#U[XEaH0=^5m/?CJG5kzNS1l~#HYJaZrelbKB-A)[D32^O[skC7GI:Zo#8+i!W3bcf*OT0pMVhC2%9zxdqO-Ek.UG_7NS9of^HXw%WeTZ@y4@dD95K+xRcoX6Kw1]jwEJRiqdXXK4v[gjv)+Dt/@6M-.MgJZ^n0Mci6jfA4JD&7C@,PhgitI(Uvkeh,g?TS:MVmZPqbmqJJny~e;ITMHJW-KTGh#%W8]TJ3U:Ku^bEYW~*y]2[EOTic+Z$MqjwMYawNTOhu_Bs?F,SHsSDDhlJ4p@_y%dRHY9J8*M1AO@Bv_sfl5CG=q?ly:8*;SvwK:z%5Vn3z-j0pLf:5.7z=I4C6s2VQ-tBcF%9nr:Wjje$y!6Da5K9)TcoXHDyp;RVmhA#nWqT6kW$RSCvSo=wSqk!BY*T4471NlQP5Hf3,b^E7n$zzxC-E@SEK)aISCdVe*J+1MW@uX4cv0lpOU:4ZEdofqX8RnRX4@Qbyp2=l(#-kr,/^y2t$KE_s*$Zm&lV[7XRFEP:F&[u?3L[(sA==xr^Ul2r~5hB?S*PK#X#Bu,bjm@R*Azw8mbb^Ls+C~q3EZJzK6Vru+cVvF,-v)6ok:$.r!$ZT4~g66/5$&A!;)TqpF]+Hs,21leCqHH0o0F#FwRQ@nvxAn6yLE&84hz38t,7Zqha:h#,clIe8TApR_i~p/;W*nC(:s*NjySMp2=BQd*AjOgfx,RZVJJ7B0EZj~1_iwN2%o&i9I]/e/i&(yg?+u~%BIF-([bH/dJaWof=wYBetnPhC^VwzRQG]aapEyfwY1R~ECdS2nP.yz]8h%S5[nUvXk.Q,@Je+WOHr7QL_wKhjKC3fMNF4%b#I0e&6J(SkvLMPpkQZR9-u!1BnoWZFE,*!C/^45y1On]3NfHRa)=RGiuNb&4$u67tcuOSx%V[%d65t8Gh7koCP46U5s0x$Eo$*tE82wX9oKw/GuP0v%1cs=^=2cEuL[f@ZRTxUCa~FGERTmgBIUqUE(*kVA7/OP.?_Rncub?-7eG:akJHgfU%qw[J$7XnBh5y$sl==V9-Ec,y+t)k8VaYP^0:Sg7YXn6F!UYscB@!&UEZ/EWg7oJjrq[;uBSep_+wU$*kG+P7sqEMG%?4d73_1!$Z&lr$$!#TX?3*PeV92ed/rTn=rt+xpdn&r;N&P8/=trH2f(dFPQB@L@DbhS*Et4cajafPN!tF*_7/R=Fzk@AO!zUfvgwh&iULF+.qR.5z(qTw:5Scv]7dH]-iy;Ep9M+ZhGND??2s9f_BYDR~4rI%3H#Y:UWyxjm*$]5tZ#FO/E@%C1piNKRL3Acrimb%4k%;pt?n7bUdIjk-[RJpJ=pOF+!-1Mu)OTLGI^i&k%QIn9bQMs-~1%K=F*%G3k%ip8GXiMgLz3WHK6pw/2R0sRWq27tU&QRazKz%c?&x-?K,T?iEaH$_0e/SsC]yP;:&,zar7wA%JD]*k9z/Da5UwHv5d:@Mqomztf?P0dp2Sh^:WM.]u#e$nqCtleVMYgbpXq$gXo#sOd$(KvP6Ja!#/1*V+yU$C7!Vzq2HJFZxROZUw,wHvb7:@M^yOUVh=t)^g,Q1fZJK(vc48~$x~ev2rAw@Uc/ZTD/kpoeg?y!XB68k2[^;v?0w;bh%owcPDA)1D[rWEXg_Tg~0.HYnb$?G)vV,)w8$4f=olQO?HjI19dB6]-t;:j1.Y[,HsU=pxNJ5b]OlV@xCyYT@:qE;Nf=h&a0e?NhSzw1OTstZ~.YEnI!te&7$_c[HpjpWcah5d5X*gz4pNtCqZ,V#OT2nY?Q(59X~S:-)viY+U8$@nhtIp?kdz&]~*i:?Y:3fwe6VqrDY]Aw4Cl(%y!_%sGpx;m~/BqR_]Tr;J%DtF;7kI6-3SHSV@2(=y0t:j]3o8&@d?y/90y,kS5WdT#OA#2u_wyA%G_i[(8n&Fw8ai;U]&$q^R5]O:GHy^mMi;(BEh=GV]aP+!V9Plaj99F[g,SBZQ(4TwBj9*f4l=,G=je49s!FO?^.2bXHZfIrN!FE-r1edJPhFP&)~8]Js+AL&_Xr#tIF:R1G+:sq~A$o1;&(g/Nv;N^;H?z2YW9fqFWz1xpR:@P8Z3&.h&kA~7dz#s8gr?kKEW8_R39(/Z%&uE9x?E.=9FZ9^W[mfPpNKe-lAcyR+NeTOJ,(o)N&1&Z@Dm;rz]#J:=hP%YD#UG[r*PegYy[pgb?RS&i[L%x+]-WVh^GUaL5BX:VQMWZg[=sLK5CPIZY(xQY*q]?t9zZwv71K@I-&^*ZU?_86I1J%BU[wh5U]i[hFfH-3@!#LS[vY76/K&uwIn:%f(=wT-Amfllo2m&oV55p4Fjevhh%D&=fIbVjpu:UgE]Up[e5#cic;R4X9WQ3W?+DGMkdcp9gYG6N2wx!sI_YX=jlw5Pk,@H:j.ao0CUiB53*kHDb]J6TRUFOgsl?m;W8?Dv7P/wfaHYat!dFx,GBr=WZ#2_UIAY;nVN-43-hW^2Lbj,AHhZ%a7O%4uIB;zaa?b6@ALK;TcHv],4gZtK4@rKS51cx2P(w#mDccYnrkxO9yhEZBBcdM-5Zoo/KXpV[!Nn1r&lE:+cQ+(Qv1Q~*aVgWhGr#0Zrk#fih=9eUh=RqOP.2G7;;n@[6yGsxg])tb#aGD=aZ%7Wv0cPgV#BJ:-**L9#D~bTTsx6z99wDLCQG:&A./o#MfVq6!7N~PKITZgEBhFoxJ#u;:Wq#t-,i;#iZeLEA0K8OE_xScQ-*S&Zm7uPjgBadjPIF!7TqIjDA7jec-NXD4vsE_N@gbqfFB&)S5+e-M,;2$EfLwr1bB4/QOtR9k4[(j.ER^yW9x@[G5PXBxc2EsINstv@t_a,0zp0mjyWLRE30-p.THvS2=d!JTm*/8AYDNs?^45&g!rUJT#S74*&OL3ERS)A[5=_Ve35YgA0(du5Xm.]1Ts-;m2xe[9fuaArqPn@E+CT*)8G%2==:*2B2G8~N!KNxx=q5jfx/!,p:.Hw%%X7whEcvz0Vy3I?PoysJBdu:8E?yTxkV_*7(]-RC0n.mO2-ankb?SbrE[@8v?Udwv(-MGEF4nB%]5CW/1UZf%Qwkr?G#CK/1UV4Z?kKZ.,@DN%V$Y)%J&lKsZCPty.#^zk7e[ZL?v.zQvu8Onn/y]Zw7$x8HnnbxrE^??BMAD9LID89Kmrga[DwNtmj0=R&AR@6EV!UGa0ijIn/*C*A&lloKr!_i^4H]#wn!c)O@]2(]!:dBGENmb6wP*Gn+)rLpEJrr#2j4Ql&Lbvo]._:zi+n309h:,ka@zCbNO@-d6P=-&WNV3,g-qk._LMl*Hw8Io(?ghdG:4hIGD8!#bT45Pc0x=F&j4oe/Z2*5NNZ8:)A;PATB$4/0P6DDW4-dAcx6siK~a&u7FbP?K*&XT#.*bKTM6bJfK8&$m;iHbv$=8T#m)ouE8kI%oT)fI0l(2xtqc1n1+54bLaa6mO=L#k3XD:GUazyrAr89Uf.0oKTlSbx=~4T62vHj7!6D4t(:phq=-X/xdF7qAsc+p?hjaFi$9x[Y7qY6NEt#3DZTLR9(;mQWHiUz#m3jlxfj7DBGZprmMQ1mWn$0YO@+E(dQK(?G#HNv27TeH:7T,By=;zO6d#bIDIclI-lGx5DtEnXj&-tf^a@NQpW~ZrLL7eOPwZk:Qk[M-(]7rs+hTG(IGHhXzIJLx=O[Ebjk9XVVe~-PYXn^h$+jd.vVH9N@OeP6!Ft]RQ1yL[XIqA0rH/^pt=.*s7;~5r@QHoYBnkxUJTVki&3#rkeZI@q&ke?Qk_G7w,8jPlKBr*YVxK!n&~Rsi:jwOs)LFmZBcxOEmCxqZl_1HTBz!(brHqRV2c%1,1kHy5LJg$.cQUminQvxbu!S?U2z3mUVNu*TXdCeLwQ%,PS_HdK&(%J6?+&xRgu-QP(xW/ILld@R(DmOS.-I!-7?mR%GB#ibPf6gd0QQ8/~$epxK5hf:aFg!-(]9Bv6tH7T%Q9sv?rNejySH4[8/+!mEF+~oa*r7q$a$&Acnm,k[rFv:xi$8v#JPdcB/gA2N%%Z0]IVEV4XMX+nTv6u#PDS:k9ejy.wd+hjtCdzSxIV53w#R1ME_af*Tg,Kt9GeSl3@N-W_^=:XVxuBI1i6l6,.2hRM1[A+nAjRoLgqClBA28gk3J*=qlnW_Q_Lb7tI8A+wK?#97x!/:#=-iqE;&.Sk*d$g1rNq?o1QOGfPzIM/ZI:a;!X-(]AY[OaHT:6hD3ahKat96/4LF.Q51&j9~b]8qK3s,$zF9j^/1yIkpPQ%8!_M$!FMaWPEX[E6aairYJ8K3mfzbhi%Jac*6/#crLl[MWZ$a%nqwu8$L6:aFv)1Br=T1=qKyI[aCr!gNj;zj1Kg;bUG^F-&HO@Z[I]L$2:UoGEuM.vWt,/bqk*pdapI-bLxU(&syt2MK!q;x@CVIIfGi:bg$jsN%!9nri5qy3Q#XcUAJH5))O^;75P~3%6.V+jn8pvxg5/w[T6Rib7-+e21;4[FI[PbWR(.ad=5Kd3fF2bi/LnzAp]scTGA*?EgZ1$m+cg%Zl]7?_c!T,p5Tkb%~,:x!%@aAA8+bgS_257j)k*dtKgNlYHGRIp0SK#_+1+x^H^X:b~y!-*goj()@#dw+Vhq9ad%ETvT&?Pn2@ioiFph?.VdVql!XYC(HuvELVBp5%M0H8:QfQt_F[ht*RcjA-lpuf!]p%h2CJ7-HN-_-Aa:u,n3XT*9SgBhX/Z0(_RB(guW4UtR(P*Fq?=ysm]I5iU=G4tSs/OijH_ve21]Zbi/M0afDtP)oETE-sN+?e1aT0)rX!J#YZ.q[5[!gbb/g0afqHDxrp8XS48386F5uaCv[]n&M0w4hZMe16N-T69OAbUvEoNnsJ&YlDmlf=2f)Sdi/[anjAY.38N6EJh.q-d(@Y4^vxK?I4y.nRE+[;#r?q44+oXi!c-b$6G..:@^9OvIAG%0SImiwJ1:=&Rskm-LbFv$Rf*gqIkerI*K=LWIDCZ,(i3!OL43hE@wT:lA0v5Q"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_decodes : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable tablePayload).isSome = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trees_decodes : (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees treesPayload).isSome = true := by
  native_decide

def tableRows : Array TrigRow := (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTable tablePayload).get table_decodes
def lookup : DiskCovering.N21.Lower.Classification.SixDisk.Fast.Lookup := DiskCovering.N21.Lower.Classification.SixDisk.Fast.makeLookup tableRows 400 2401
def table : List TrigRow := lookup.rows.toList
def trees : DiskCovering.N21.Lower.Classification.SixDisk.Compact.Trees := (DiskCovering.N21.Lower.Classification.SixDisk.Compact.decodeTrees treesPayload).get trees_decodes

namespace Fan
def rods (k : Fin 18) : Fin 14 × Fin 14 :=
  (#[(⟨0,by decide⟩,⟨6,by decide⟩), (⟨1,by decide⟩,⟨7,by decide⟩), (⟨2,by decide⟩,⟨8,by decide⟩), (⟨3,by decide⟩,⟨9,by decide⟩), (⟨4,by decide⟩,⟨10,by decide⟩), (⟨5,by decide⟩,⟨11,by decide⟩), (⟨1,by decide⟩,⟨6,by decide⟩), (⟨2,by decide⟩,⟨7,by decide⟩), (⟨3,by decide⟩,⟨8,by decide⟩), (⟨4,by decide⟩,⟨9,by decide⟩), (⟨5,by decide⟩,⟨10,by decide⟩), (⟨0,by decide⟩,⟨11,by decide⟩), (⟨6,by decide⟩,⟨12,by decide⟩), (⟨8,by decide⟩,⟨12,by decide⟩), (⟨9,by decide⟩,⟨12,by decide⟩), (⟨6,by decide⟩,⟨13,by decide⟩), (⟨9,by decide⟩,⟨13,by decide⟩), (⟨10,by decide⟩,⟨13,by decide⟩)]).getD k.val (0,0)
def numerator (k : Fin 18) : ℕ := (#[910835, 391077, 508747, 768821, 540260, 391077, 910835, 391077, 540260, 768821, 508747, 391077, 680827, 333517, 474840, 680827, 474840, 333517]).getD k.val 0
def weightTotal : ℚ := ∑ h : Fin 18, (numerator h : ℚ)
def weights (k : Fin 18) : ℚ := (numerator k : ℚ) / weightTotal
def responseNumerators : Array ℕ := #[341682308536127, 25537020731223, 88198079649167, 88198079649167, 221075481623531, 221075481623531, 88198079649167, 88198079649167, 25537020731223, 232267459553987, 22105843035318, 2698261237605, 327565874532422, 22105843035318, 232267459553987]
def response (k : Fin 15) : ℚ := (responseNumerators.getD k.val 0 : ℚ) / 10000000000000000
def table : List TrigRow := DiskCovering.N21.Lower.Classification.SixDisk.Data.table
def tree : Tree 5 := trees.fan
def anchor (i : Fin 6) : Fin 14 := ⟨i.val,by omega⟩
def network : Residual.Network.Certificate 14 18 where
  edges := rods
  weight := weights
  order := (List.finRange 14).reverse.filter (fun i => 6 ≤ i.val)
  lower := Residual.Network.edgeMatrix (fun k => (anchor (pairs k).1,anchor (pairs k).2)) response
end Fan

namespace Path
def rods (k : Fin 18) : Fin 14 × Fin 14 :=
  (#[(⟨0,by decide⟩,⟨6,by decide⟩), (⟨1,by decide⟩,⟨7,by decide⟩), (⟨2,by decide⟩,⟨8,by decide⟩), (⟨3,by decide⟩,⟨9,by decide⟩), (⟨4,by decide⟩,⟨10,by decide⟩), (⟨5,by decide⟩,⟨11,by decide⟩), (⟨1,by decide⟩,⟨6,by decide⟩), (⟨2,by decide⟩,⟨7,by decide⟩), (⟨3,by decide⟩,⟨8,by decide⟩), (⟨4,by decide⟩,⟨9,by decide⟩), (⟨5,by decide⟩,⟨10,by decide⟩), (⟨0,by decide⟩,⟨11,by decide⟩), (⟨6,by decide⟩,⟨12,by decide⟩), (⟨8,by decide⟩,⟨12,by decide⟩), (⟨9,by decide⟩,⟨12,by decide⟩), (⟨6,by decide⟩,⟨13,by decide⟩), (⟨9,by decide⟩,⟨13,by decide⟩), (⟨11,by decide⟩,⟨13,by decide⟩)]).getD k.val (0,0)
def numerator (k : Fin 18) : ℕ := (#[869846, 383503, 510461, 869846, 383503, 510461, 788628, 383503, 563031, 788628, 383503, 563031, 692485, 367012, 441532, 441533, 692485, 367012]).getD k.val 0
def weightTotal : ℚ := ∑ h : Fin 18, (numerator h : ℚ)
def weights (k : Fin 18) : ℚ := (numerator k : ℚ) / weightTotal
def responseNumerators : Array ℕ := #[327968420664613, 31041091619112, 128714812305420, 85655579071502, 236688260268722, 217070138674850, 85655589679791, 52339209424081, 18663520480770, 236688249660418, 18663502515500, 2824074448034, 327968431272917, 31041081010812, 217070129057053]
def response (k : Fin 15) : ℚ := (responseNumerators.getD k.val 0 : ℚ) / 10000000000000000
def table : List TrigRow := DiskCovering.N21.Lower.Classification.SixDisk.Data.table
def tree : Tree 5 := trees.path
def anchor (i : Fin 6) : Fin 14 := ⟨i.val,by omega⟩
def network : Residual.Network.Certificate 14 18 where
  edges := rods
  weight := weights
  order := (List.finRange 14).reverse.filter (fun i => 6 ≤ i.val)
  lower := Residual.Network.edgeMatrix (fun k => (anchor (pairs k).1,anchor (pairs k).2)) response
end Path

namespace Ears
def rods (k : Fin 15) : Fin 13 × Fin 13 :=
  (#[(⟨0,by decide⟩,⟨6,by decide⟩), (⟨1,by decide⟩,⟨7,by decide⟩), (⟨2,by decide⟩,⟨8,by decide⟩), (⟨3,by decide⟩,⟨9,by decide⟩), (⟨4,by decide⟩,⟨10,by decide⟩), (⟨5,by decide⟩,⟨11,by decide⟩), (⟨1,by decide⟩,⟨6,by decide⟩), (⟨2,by decide⟩,⟨7,by decide⟩), (⟨3,by decide⟩,⟨8,by decide⟩), (⟨4,by decide⟩,⟨9,by decide⟩), (⟨5,by decide⟩,⟨10,by decide⟩), (⟨0,by decide⟩,⟨11,by decide⟩), (⟨6,by decide⟩,⟨12,by decide⟩), (⟨8,by decide⟩,⟨12,by decide⟩), (⟨10,by decide⟩,⟨12,by decide⟩)]).getD k.val (0,0)
def numerator (k : Fin 15) : ℕ := (#[778018, 412876, 778018, 412876, 778018, 412876, 778018, 412876, 778018, 412876, 778018, 412876, 951544, 951544, 951544]).getD k.val 0
def weightTotal : ℚ := ∑ h : Fin 15, (numerator h : ℚ)
def weights (k : Fin 15) : ℚ := (numerator k : ℚ) / weightTotal
def responseNumerators : Array ℕ := #[290598382943772, 49205386329945, 49205386329945, 49205386329945, 255643468905178, 255643468905178, 49205386329945, 49205386329945, 49205386329945, 290598382943772, 49205386329945, 49205386329945, 255643468905178, 49205386329945, 290598382943772]
def response (k : Fin 15) : ℚ := (responseNumerators.getD k.val 0 : ℚ) / 10000000000000000
def table : List TrigRow := DiskCovering.N21.Lower.Classification.SixDisk.Data.table
def tree : Tree 5 := trees.ears
def anchor (i : Fin 6) : Fin 13 := ⟨i.val,by omega⟩
def network : Residual.Network.Certificate 13 15 where
  edges := rods
  weight := weights
  order := (List.finRange 13).reverse.filter (fun i => 6 ≤ i.val)
  lower := Residual.Network.edgeMatrix (fun k => (anchor (pairs k).1,anchor (pairs k).2)) response
end Ears

def terms (response : Fin 15 → ℚ) (k : Fin 15) : Term where
  first := (pairs k).1.val
  last := (pairs k).2.val
  offset := ((pairs k).2.val - (pairs k).1.val : ℕ) * cap
  weight := 2 * response k
  curvature := -1
  domainLo := 0
  domainHi := 6
def initial : Exact.Interval.GapAngleBox 5 := ⟨fun _ => 0,fun _ => budget⟩
end DiskCovering.N21.Lower.Classification.SixDisk.Data
