module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N18.Lower.Residual.DirectData
public import DiskCovering.N18.Lower.Residual.DataDirectDomains
public import DiskCovering.N18.Lower.Residual.DataForce.Block009
public import DiskCovering.N18.Lower.Residual.DataForce.Block010
public import DiskCovering.N18.Lower.Residual.DataForce.Block011
public import DiskCovering.N18.Lower.Residual.DataForce.Block012
public import DiskCovering.N18.Lower.Residual.DataForce.Block013
public import DiskCovering.N18.Lower.Residual.DataForce.Block014
public import DiskCovering.N18.Lower.Residual.DataForce.Block015
meta import DiskCovering.N18.Lower.Residual.DataDirectDomains
meta import DiskCovering.N18.Lower.Residual.DataForce.Block009
meta import DiskCovering.N18.Lower.Residual.DataForce.Block010
meta import DiskCovering.N18.Lower.Residual.DataForce.Block011
meta import DiskCovering.N18.Lower.Residual.DataForce.Block012
meta import DiskCovering.N18.Lower.Residual.DataForce.Block013
meta import DiskCovering.N18.Lower.Residual.DataForce.Block014
meta import DiskCovering.N18.Lower.Residual.DataForce.Block015

@[expose] public section

namespace DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
open DiskCovering.N18.Lower.Residual.Forest (CheckedDirectBlock DirectRecord RawForce checkedDirectBlock decodeDirects directBlockCheck materializeDirects)
open DiskCovering.N18.Lower.Residual.Forest.Data (directDomains)
open DataForce.Forest.Data (forceData009 forceData010 forceData011 forceData012 forceData013 forceData014 forceData015)
open Geometry.Basic (length)
set_option maxRecDepth 1000000

def directData003Payload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨51531, r"2mw./0t1rEwF8FG1p)vV3/0VeL?DMa2r@@UO#TaqzdI$bDBqlEwJkq3&8dm[k2fsiEc0;/04w++sEaruGAhmpj*PQ]C!-Lh/;LpMdP+jg-*?rJIH#nnAp:zsi#VpGYR$:18nb$GdU6mG)50/:(]7#.0_A;gh*[yMK*^Utbf?p_c_eG#IBmZgpN615(~e_5*E&kit$jo3tm3BuG)Sl,FwG)@5J5aT8pos!aBCivddxwb+DeLo&YsiL3i@AR6h%e=kb;*yRbViwO!Un&Pp928Yz7te&@RTX1Y^)4gn~d_1[,HCz+qS/NT;;![hn0Gz+qojB=h/#oCXy?r1RQJWqnCK-29E_?$U:~iOP&K]a-x61RBc0LOKv](7~LF0Bckqj)Y[Ir.C-azP0rm!nuRydPq=#k.,$8FJD~xkV;$K?$.xA(n4es2^Xn9=(J~Q=ulDrG^c=.@3x:likt;u67a=cNWg1Unw]v&?+So4gEqdwB@NucCn@R(x*yo6tL$G;21&RXq6wl:Fp7bi&Gl2DNr1w:x(G0lgD6BGjz(pmUO5S68D]h%7FZyH.PuU5FffWG#9+cf44]E]E]]z@ZbZHc3j0UZ!a,I8GAjfi-]yoTpfG^MzSZ;(E_MYD3BpPs/p:^rueN.!o7CViAc4qLf/Z+%bD=!v!oJ/0DUex!HUkQ()$WS&0_A@xA%-OtshH?mB%;xFgP.?y!oKPC1rJexB%VD8qKPQ.0fwRsi/w/c!oKbG1rSkyYWhJ42_l=fA6YsBm.%iL8G]J~xtO6=gkj*G!Z]!;0^;^G!lD%79*^9d@4S*pO=W5KgDIYH6=W0PftbadFoF!A]q:[ujex;wjsid~uZRpP3j7Dw0@w&CiCMuc4=!u~OwTbY+0!%6VPAs!3pg#nOHl:U&/?KSUxxbK$Sc5M5M2Z;3~.V%9,J[2gmSQ9kFFho:-=J1kxBt]G#Eh!:z6@40fl_maa[WBzPfqCuoze4VfD=G?WsvZOvyeZ[j2ztN7;%A$bESJ7GO26BtT_YeR_AWU=))Bf*GV0G+Kx*6:%v=zLX)F)IKI8NQ)*g1ry)Rm~+MdS?D^p:,Q(jz-&mm9arVPR0k7qrKUn=:HR%Fugrado7CVi33$[%miZA&!5*Rp:;g[G8^fKm*1t9OO0ZdgeTeh_-4rVwLK&nKK;r7$ysBZEx)3/CEA!uC0@m6xBcTJTpqGhK5id3~euM0HZ@=#,5NidLvI,eQkTXM4auCfN1u+4vCBSP=vFa$OI&69AtMs2@oqpIE3=a2&x.u)):,67bh8XxI!m7!jW?hsfpfHNozg6~AZ&[v$Fp$coC_6s9*):rK,8M_0Rr:F-1]KT@9SKy7Rr;RK1]KT@5yX?ezRh$7a4??HFT=x!av@Hikto4*K*Lc6InugC!(X[jfMHp]s~j,N?X&ITw*w7+6$vd~gA6cT&~(7;FxT(CU:H^$c_EN_e__lynH1,O6/e2]=#L8ubHRqE+D.[[H_XQy*M9=-08an[gIq9i)OrU]/t2&rqu~(C$ob)hXYE%aeXRMUU?/hifjO(zkVr+WBP(^K:O-VpB4@P)iT1.!fB=IO7&Cw-:Xbpk16Ud!2D5Cs=xIz^2]0Phh(QLjln[qKBF*Utu&8^uHOD8!aw3Zq4KYJp,wZXu/vL$qb+~c~SMt8w22pS[(F7Mk.OUT$e:3gJT?^I!IWvMFpavC13=_D~?uFD6]jeBU22hP6DF9(uoQ![+/UQPNmw#LBfKLDf93WjFkGI^i01]pOLks~t]qMLRii]++(5S;OLFrK*h0$fo!(Zb2Q#dEUKSHJ+DF:xQ;k7ND0_p;rAb;K*0fb;P]-#-*f]Y_!f_]*J1[&oF[#$7!=BkQhGX:BD7(+wz;)#O.zyXKf?f15?U,0]xyY-^f1PVbIwTeJxLj0s8Da06X?820ACc)[nOAHrC$pLgitx*P0Nm)t4%Yst]&)p7W;w2_d1igRTP,[Hkupc#of8*^@$twdjLsU9^(a.wgzUy:7urSyDL#PY#4edk[$3S5n4S)0Q5M:tw3~.NHw8lsxLNHw(7*s(t3?FM^wbJlH!&m=2F:Cg~g,^iVOJ6YoU.B?xg/YknB@OH+,2sFlJ%D4o0XzT.C[=FE7(x.K2Rp&gzyQP83=?YF0fZxefRnskgq#dDR50,b$ftoNN_C8UU;_e/g/Yf^FvltZyxypkdOOi6?:Lz8HTD9^5Crf52u;!:;[J?Q0f%5TT:wu21mub!9hY?=%ewD(9CyQlfC7iGIA(w+,!DRj.mg2V3B*5nPgGZ)vMkTvU@9=)Ad:-rLv#:zI6((c)t4fW8&HPiL~lf,-SvVr9X0F@HGu/a1]K?C5JPNmj]S5702p/z1.(ZWVF*q[Q19nJlL3Wbau8u2#3RV@Nk?hA5hWgk2~nJaNFfqZEaHSoQiKvj-FEf@O2]Ux7CZgbtiWMd1.:m@g,97eM_ZjuU^jGAQvd-nA;YH3z+C_?1]HyWKp29ILlTk*0_W6~Cq_a)hhSvz08-.~0faEafuq3Pf/mV#BK.*xK@u[/%zFrWeUL*8rGUdzVF-4QZ16[wBLRhA8q7dl5.vzN83Bbv=K,[h0fk@20_W!cXF/&Ag.y2:T-itz$e^!BKw%6p/s^:fN2LZ45WgH4!QKfh1]HzhKp2XQQBejE&j=?:Fc;+[5Kz^r7)YZAT+HHxP+/gkYz7sAU5PAm6=ml80d$N8VN;/P&[C+aSRp(qNUXt!LQ4!698d,obR=7w)(DRa3,d5AL/r;KVHpDrjPS/m7XgJ_HG*JWvvPzOgb,O22~miFhZGn/nDEy=G698P1Ue8+AYs%+F~SBB?B[di-)$AMoXMXPbkU!~!8zgXh5!a[X[s#k2Z%iem.%fgG9Zj,0;@7SAj$^A(202TwT30*1VNG]oKS]IkcwE9wVYDYXn;G$Cy2T;01P@;sT2a3/nNqetQ8(4oD^;NYQX919ORf7O,DU7V65:sQvd-ngfPPZ!?Ir^Yz7sA2tkB[$RQYV7adGtir~W,5(q+IPZe^qu#(mbhrtF:d(_vUVtq/1G9X.61[t66gcnDo9Yn0)AeNMbJc1Bm!4i@mJXz3Tz+qS_(*!WeQVA:&j2J,%dJthA3?KulUC.aoVOTFb*Egxa)(M925:X&93/bG^3UC,!$RP$25M;Bi)#$-51[%K^438Of39uMe5^J~[5y/On7)K/rKw%t&7*s(de9j2~K;YE%JZaDv0AbiO7eEuh1r1Eh=wY%:0fk[D6+piy3?h=Z9S5XL6=yd9JbIi4K;YMyVH_J_L4.M-7(oTloDgXY!3I!3Jay180AbiTFu)VQVd)%=VC3/V-Fke~RuczYNG5:8BsB-Zo^]gxc:AW)7%,56/:$N!ADmEvZ4(exMl9nHuiAtcVH$)0L4-_$L:O@X1^38ZgdrId1[-U2E[)kR=&@=8aA6;~1[t7Xt$.xo!vrQp5k!./k0EphD,1FbtUzH]6VXdJ,k/ykVHb;dDDo#jzXJ@nf)HUK3?GB463,)jG0O%Lbr2l]frQu$7)2hDPdt&(&B5td5fKEF1yRt]zYrKf2#2IFR(fq)iR7,E.@RjoDxd/DfWjgP!kOgGh5!a0V,[UGo6,XalqyFnWEvmq$h*S6QJU~cY^rHGhm.)?@!+ATN_:Zf)(B]vtmQ92W6GRC]06m!NWrX%,M^]vID/WrdkY7a0(bx=V,PtM&RX-hJh]Xg0BhJ-$e.L!oW1yKd4q?Gf[+iPUI;F[VTt)-&?3e[5NkP$VQlj!PXGb03=~Q?S.K&sr.yo_@zi0du8[Rknz~;XHgN]C8uk~Da0KuG@%*[=h&7zuu)/x6a9x1bYmZ5$rXE@j5NkQhVTkjmLjVD.4SiyOHJt6.$a&+4U4YiGCKzjxmV-Q=,1OUaQ@o#C3BiPhSRn/y7fr!Av/C(w6OqV4[Op^d7)WP4w@M@?1Tf44fs^37KYIodWOf/42m~+yO+f2b2L*DqhheDn08an[e2O4lnb2Q_XQ4Qc01bN$YZL+)/x*;I(Hudn2EB&EoB/!lPK;aKgIUpE4kx2H1(*$MrJ/rwMmTGix-_]KI_S&q0vG=c=N+8?Lp13QhcnV#OaKPGh(wA3gIUs@4u@;.75EKnj?Kc+3d6DK!!~]cV-1/po^=/005I%3WKalTI53hk:CZx5)7(V72DOKSM7)ap#s-!0Jweb*oES)Xf)HUKdV~fQ5p=o-snERCQ3Mx63kxg^ZK4JeZQ1F!4~M9@D^i=djHr+d[I,zMPJqG)3d8y8Ai9177+[]k]unNhx&sJDI_it]0(bxni/l$(qo6Q?Fp&a!wz.Jr0#dRJ2o([Y0^.eJ:.lB(tU(?C3#Z?/NW+js:d&G^0_jL)x&Vd%yapNII_nGf0vG=c3;&8@!;;qU!m$c?u5ev^oDzh-d!U9]@fE3(hCOM,zyNF5Gf1Ei(*dnyh&7#Ukq&y_).HNm4Qm7,hPf4J9fAzt*_&Ea?bKH)#2U[J*oZxO5WoOygi~0cedrp*1Bf,9hOrcT*O6U.wla#Cu?4*[A%Fu*2)eL96VPUfHxSJ[uVOUz08an[i+nI/v1/.R&3QBi5)AbyZ?[yY:iLmYFdO_vhI^0f]guk^XDrS+PHf5c%R2hea/,(nNB=~@XFLEVGy6N2;G9g?xrTMmdlAR90vG=itdYqSwK[ybYjF;r8ula4a0KuG5I=5PcE?Bg;XDo!6)wby&H$bO(1TbYi9[)![*Y~E;p2%f:BWTYF~Gfi$2(vF=1NWpCvkHu9?~RImL8,=B030039u2WiV,6Vdz+zQg08V9hDxzrIA(B2qo6Q~!m%iOfV#hctH5E2!m%oQaABW,kl292;C1.2Fsw@SdgK/1$@Ox%ssjihySie:cyTAw8rCKcE!HdWquyP;3BiPkSRn/yNUA@#5M2Z@L/CT%O$?XOpv;qiA)0rm#M$p^h5!RzFN(zgj+W]qdc=)HA(DOx3;PK)OlELU:!2[,!;8MhfG2.eM7^g.zd8d53@BCY6ap9k7,Woz[@Raa2N97wuVQ=o08an[gETN@fqDk81mX:6HLOq]F05DJC&9ad01P[6g6INxFoYSQMtmcnK]zmxD+D0Is_)ELg6ODak3tL_JS*Ur@,7F:12tllJLe#-f)W(.6lg^uW8vK?ybRTfDM5saNTCK2L6Hm;1[t71F9b75ocM/9KLLeeMb$uET:_h66?eu641)Xy84;RaDbO&+VOXg;I55w?0_OCsilgG)&MLu#dT=P_7%)j:z+6XBaV.z.Kw%t&1[v!yo,tUXG0+%6OIWKu09]$aBrwINfs@(QjdTVO7*-D!1[-dqVJJyMxcKL/rvZgxwJ?gVgB%hvNeprbU^^Ru7@h,~J.u3JVOXy^7#B*wL8K8ash_8Ckah+UdR8nCO3n,L1Mq~DAgnOK[4:]H1^4F?q.~#JM+OoHo/NE@e4C0-0N1f*aX/w_Vj%gh&nWZ@K2?jT0BhK?8Nd@3Q$W[YS-1S)VOX@3PDrl65*mF:25b-zi*x1Og4@lbAYBl%X4F,=bc3,@b_kQ;1TX*;-AB/PjEUx57bnd)cmNH1A%i#q&o/x[K5=hvz,w5#G,k,J25fL?i;iol5(&YC1DR6:O#R2H4MJYUK+PEz/bbl%b3E~%Rxb~q8P=PKNFZ=QKx-H.Al7-Z#qsnmMScTXLMmX?Is-g?aR#%^),TVaQVZ_.2sgtt29(i5j1%b]bnFb(NE4C)va*~QS8&Y/o@NXnZ?TcbKhrs-PUg9=I@zN^PzYcEqJW]SPf+j.o~7I!eN%[!fa.Y[n01j^Tec*6Fp,LV(fPSp0A*1ST;nDc&^BOP3]pxIMKll,97xU79gJh?0So]J5ya$*53PR&OD8fig.yyn!y:5x&@Q$%xG/#9/U[zT4PzwwT-R6=FvOe3@eHfNhhr%EfI^QQk@44v&rdyar/GsS&tGEWud-AcQ0VD4Z~#Cj@HJ#SIlg+&6q]GtjI,=riu;&R2]Os@+0dU!xme9URmiQuED&7-Mg^jgva*D3]6O?%3GLii6Wl(BC%JJBA9Ugz06*+!tWXGGI?sbbXP.WH7GR-QkV]GAA.8KnC_x8Q.E1Bp!m*%zO0i#n+=5R$=e[3Y:zrr2(w%etSkXTDNUXsx%@4*^&@SFKkQ%[Zys&E?dIqpW-tglNtZ5&B4CmlAh/ew%ehZ+SfWon+3LBACXleFE8Kcq$ATW.Y0^+3hf&*hyfWine#,aF5!F~e=!ZNU#x*7;fD-lTa1?Ji?VTfoVD!IK7NHBv=@:P5w0_jTq!2pH-=+1i/.oK?m$;/[r/i^7y@ztTY-3q2uM#1;G2/w5:Fsssob(^C+b0Cs.C=@ym1t7vb1BIIB[7VIM0_jT;MF6G%0^.s%8%O0i[IrnVn7gV4fMKi98-9k):G&9Hm@MQdhDI1L#@9QvrT@yD2x3YA$L6]N@#~;v@@!Er/**&5$0.*o*xx=r6u.y$YYa0$)@n(]0s1Z/00Umf@CWxKVTQS.pQPx205I%u8K4Sao1id-Fp.Q5Ai@mB$P23!7R^Wyi%xsw:MaTl5e677V_bzV%Dp)dexr+U0K:7!kU$],PFeUatE~/=!m,MJrg2^=WsFSJ7[H+Q/j%KMm.%f%Tv_%Z;,~ZG4#z;I0EPeqBnCRg[wvUX@FdPM;KrO~4!a#Ehyr*3gc]+4fa)aw!PNV1vnTf*r2&SypELgJQTxtwYy.koikKt*[l1~ppsR;4vDkk5Apiiw[f%ESIs*uVD-:x1sTKGPRtzMK3-rCLCww@SZa8v&HUO3U080KxS3fI*#QtX+uL4bD)kR$3TLe.TMQnmcI4TKnbj2jo=-]x;On@ln0d+(*gdq7HGx]9;3BiPqSRn/yHzhz_Ap]VsCPyQqG;?TQdJ!5GhY.mU,k]vUAy~Iuz(dF0Pw8*~OAInS5Ge#171#z.],-a?1eIgho&j_ZgpnyAK=!mcKdsOhEJ-ZB3?fpCP(g&uj2J/%-$nRw90k)^&a:@S&)NU6.o;$;KLa&m21Gz,0:K9^G!SnDqx+o$00te8!E?yU;^ux:-Nlsl]@K69-0fRW2sMHXR6y1_+;oSepB^lO]]RF6^KjJFlb+_dHxP9]g/6sl5hA^:5/9KsXY@aupX%ZbRzqZeR)E&9XQEbd3Xwp90M-fNL9G7IkOTePy!-f?tp:6IIqAUeNBlZ)*e5F:5Q6CiutE!=?6UiqVeEmQ5DDM@VT;i~2!GR]%2:#f7z[:Pp]&?TVUI~JDF.2=3;xwrnDf3w@TT_4lB^NCfG(_zl$.@dj)1_l3dlMC!bN=qh;-6(].-GQi76omppdK-G/dDL!b&*?0+J5q8VdjlJpcUVfBTf?10%8$HGn68IGMo?13/aaBtfizy?x~,0Zae_07t[I0LX([G?,(IkU0hTnQ5FB1T+m^3Pc*nYuOAiz!Sg#-X=1/Al5)J$Z:#jMScTX8tbI[tbl=-?8qA500zB~!JGj+1s)A:3nC3.4XlV5oFo@Fsvv8Q5ZM$)Y3HBOH=.^PP9Q!v6RioJ?e%h[5ilA~&cN4Mf*T+iL:bQnyIZGRvS0!L=8(gVH4lQT[$Ol95uX9XoClNro^NdEfC2*N1p[HA9T%ShM2rZOFaRI+Qx32N2?0W,6Cw_fC^n/NRER&2^FR_vKp_tti3x(SZ/E1NH4leB7L3V?7AOzmL(#c72nFliQ8Y#X(b=1W/fJ?510=;r2mO&liUCXj(NGWdvLXIJg~R,TNQe0Ydm?R:0(byT(,yfDlUQ_1]-P@ReIb(sBZ=vmoDUR=oh0cj5.A]+rD-3:r8D4s&w:J%2ufy?5Bnm.@yU*!m7mdvYT$$TQKhnCrSSv!lY%07?[zY~yl@xAGlNG:d/ZrGNK?FIQ:OB8r!fR*&w?5835tfDF*@pWNCFrDhCrnl?n(zF05B7X6Ph59Q1otmi2smKvM?wzCx8I!]unrbt^AOV%A6fYf5Lj#QPbHm1e9MY&kQvm3W_DW)b$2V=V6!Wnuk0CEch!b-IOLdX.Jd[d/_$.CQKM/7tEFQ0Sg#AT2;hKS/8C?Q^G~PCk5qe/SbQ/^KRi+E$WP&mqc%?)j9S5XTgD71^=e=BV^]gj:yS@0Hy#1RE1(i$rFW%Fw_q0Cz[W7)wwt[*oy:SUov0S)&C1_Lcy!?9buD$V~8t8,gBlcWu6KCd:WQLY*]s)W!9PSj:*Bf-sWC~!DrUFqg!Xeh1mxsFPiz&m[))0tu5.(53VO~TxYP.p9e*A9hKd4T6NZZh+:d.vNT_yA%Fpk40f;VO5z~N2ggUWFd(0~YS($.QRl(//;Dd]?+tLGM3913Hem:efB@S,7(#$21W1GeLntZav(Qt:ghIcoOE!+r7YLFOA[v7b;2Z?m3Sa.4oRMTu-UJ(ylAEiuMba#U$fQ]b:m$Yz/LNVA;j,KYtYRH4MAkBSEqRFh;tCT[Fq%/d0BhMFSfCKVf5ip&[-eS;@aQvG:Oz4P)P)k@0_4b%00?Cu)QSO27g1:ircfeBf1)yQudy0P&xJzS6,#cv?dT4WQSgRE*cmXxJVLZKRwg.,w[;5vu(RP=359_l00f=NLlOXnQsIcnn#Li,WTvs6!;H$UfG2.e).qC5k62WL=JWTJ4~TKF6FwG,@**UeE)/D#9d/0!C.HJ7F+lxRWG.dw$X+76Fup~20Cm^V96%GmR1bwr3Gk4:Y+Ojz?WlWJh9cvr3_wlz83:bE5j!Nt6att45h4:/3L[d.&xTTh8H.*;D%y[eTp~zkh(wUkvQA-7kXL~c]92z).tNrGT6lG_lxQrP-VHZM+2rB@!%-riWdCF5Iu9oe0OCufp2)xfCq5es7-P;@06*,M.WLFV)#r:)8@yxQWTeA+,m3wvNIAnS:k;&cc]75rpV1Z).w?Y~HHu?#DmyCx;7aAJRAI!rfB=IBuCYKN&?3t(5NjdGB&==ktb%ZB8rBFw4RR]bI^LcQGl8rS&XHjhfCd8_vRGlzA%FnGc$^;y254Zy4ALD-OH4ZvFaS./Jk^&Vng+2UA[N6a;3WmL3E%)V2!-&cE9i;7Su@T*i_X;1$v)Yb%Vy[pFDDO05]Qnw/_y_@f8)4IUG]!=+8OZnr?DfRVf4J^0TZ%bkw77UA;irsj)X]ckqD9:f)OM;-sBsQ67]rm]:g!e0G.E;2uNV^p#$CeNP-LXkp?5HVi1Tr1h2AWIDjXB@]6RVA[YU9/v@#Kso!Vhvbvjm;[dGir/JkT.U?Ou$cQ2=F%m:yz/:HjhCIlviWDCr%vdxvVqmc)5k*H&j/NJQyH?wRTNFc&@/@*wFq:/)^FE-,$*G9ah5!Tp8w$k$s*:g-Y&-Z*eIhuV*u-4kw+F3cl@z~*6q;N7#DPdv0f%JVT:wu2IEgecR61D1wdPKtzAjS[=gh$)kzU&wGBCbGghPah]gZ.d0So]K=.%j?aS&$*Nb]CWP9-h^3lnvApf/7e!^qqgv&qB.iDLt]%EsHz[qMro)kv5r14U%gGv9p4xsw.Ci$%ySOqe~pVK(,B+xhV]$-8/([qB/I0r@,NklTYMaOa2)pA&]3PMD3wVs]:V**P&h5WoTnEdod&3$-=dc0~C/3PmU(wzf@vCLp07=j@y?5sTcprUlx;5W6CbA$CO_LhOoCh1nFx3$iK5PK-C$FaR$0C6Xuv,Bd2iBij%MQdD-~R?0jVBkn~_N8F0Cld~0sip&S~QYd3I#aN+!t*.77T3!/ExV&MJc?JbY*JSj;fKLDc3_E#j85Rbk#w.w27+WhR(7#yqU~9vxZjMP9k%l/4,KdI))00v[:pqCH]Kb(c00D.&J0gHXut9XQP#8ipSwJynI4!@oF,UG#Q6I+)*+DUA6Tkpr!weTdrj-_xh;AKXdniUN0vG=dkR^IB$0BA_j!3sC[;Yh;SiFmZlrtA3g3Je16fkb/M9a5PqH[P@B.4lYN+FA~Sp;wL3Js_)N:1a[8ksqd;l_n7)[MAOxH]*b9b)i~F;vB.z_HztRsd&O-lx54=l6d8X6VVq:BR8lhzG2013oXv@[osS1jp.w^FVo=fG2.egPIsUFpLBE9zh54a&d,G4!I$sLT#[yq.@SW??_7cwSwFS!TeM)(E(6Z[*mWV*Pj=~Bx964NXR0nF@J]H0Dsv=SfCKV1yusgP(Q$t(7%zCswRlZGRTO9gcL&7+XE*Vo.yE-W^.w;WVdd7h]/(hvX)~!kWqmq@CX0fkeLJ^pMpZ*szfFVnB*ijE1Qsr[s#F&3L$t5D/CIF0@k[R!l=!8T@ekY01O3pB]ar~go1EkK+x2^Fu;[Vb6nu8bXCB#q)LC;AiwUhtfv?$Gp*p?A)%?()HDrZsze&dYgte+8pyA_wSq4UMzKr/jdCE;3L46Z/srPy1+I!1Mm7kL*cq!ToU8)rKdDk+)-3A88$/kNHpqs#4!bI5hyr*3h(lq6BXICKM(GfBjp88c1FFiQ./#PNW0D70uTEZG,zCNBz(g9zYgtt:=JK7bp8:5=8eQr?5:j0%1um72;pj9;g@DjlTKiZ1$;oj%rE_wuv5r$IRs:4Qz@Yo*5_*bE)gsM,$1x/ZoPvVt*0Qi-Zm:~+HIGP%16sW(SSYF]vN]biiV8.mbe64mWp/K7ikp$tva(~WJ(qy~:jT0d4+yvq9uhkZR;K#h$0r7^g.OOh+~TPR0svs[u_e1~6ja3q9u*;P!bfpHgpTqf-:r+5%+/p@anyJvcxT6fpB?S#c?9o0B34&S7g8$lEkq$fAc+gk:cS*~WgsF^2!u%.od_XWA[v8dL;TG[Sza-jAx?,FBxM?Q#K@V=c-v;*6q/DA@C^bsIq~vk$I(pL0o7%E!(8CA2tdIx0n_i5bx^0Tq.xeCNc.uWG5SOuz-#(+B,O^&LF5p1)v$lm7f:fpE~I_NT_b~TL[5ZB4?=%;S:#!z$O)L..j(WS*7U]I*FHduIRi6$ta]OTRotmMduM[wpCE:Ff^/d#1^!vESgf%bldM);+6kP1v/TwfSj:bGDzF-X8Nm@KbrBr^tb!vo2C=l3YYc)*).]W!A&]aVW&:Kw3[l??GT/3-19)9Xx5goLS)q;7mb/Nwa7ZVski$Q^X$1t82Jgwp4k$8Z9$aL_T8PP#JL;32y!j9[.V4YLGLJ:%RrI78VX5#:q~Dn?;iueh=+4@=nWo:@pMU4bjOikVET%.B3Ah,mA:yhA7BsZuE/6g]YguM8F370BG[k]&5$OhW8poj%tPoca0x@$B=dO*eoXEjWw*iG?QDaQtL6,rAMojS,]PZz0Bxt+t$k[Ns0o7%o,b~/LR]@-wI8YEJbczI$=e~Op)n%l_K_jnC2T:LLM_X?5l0IV)MG?~osZpR7PDlzj1uA!b8C8[hI,*Gl18.Td[6D%2kk#nCCbHCIPLNT713X=vAvORIWKo-/Ns&Sl-U+~W.(PzcAt4+1LP-e&gpy1^);_QBlY$bm:O~MbsDp;g4y3]Q9Z4uWI+9XE*kq[PnSkoDANrs-C24UwQaCT@D?5zvpZu)QVXe:=c7Dmp2W85oFS51zHW~;GptkufZ.6B-FE%.21gy51K@nI7[j7#F6Z)@R^0KY!]z,[tag!n-.O8b9-xY=0pzf,mLDZ8ngQ+HjE(T3VIT#MBf/nQfK.Z;F5Fm=F4AY82Bsco4Q7/%(KT=61teX)eO~~:eRdp6l9:Q7$jx_twZ1f@+gxYd&(8*P%yeANU.l5*_Z40#INtN^0Wxqf1.mlVz&Blh;/ykqMon,Lb7YPB8F0;+/(F,6kr(ZI/+rU2-Pfg~Cz0oU9MC?c?rzghy[QPZJZH5C2-ApLYi(BOUPEZaGGs4k((Tf$GY03%1.XD.BKj93E#nG#L8=I^4e4(6eA--0ng7Qkr;S(R[9~$InWa#yUqxL^m6n!g^[In:;W]_xCD?5]Pfb[AM$2&-u?pf8wZSszDDF-JIbaa~EN$v8ICn,lu0GfJNYH3B2r8ZA0Z.MpEOgh;CUrOycEV2O8e5Rd?aoN(@MP.aw5z99PR8,3xWs/o!$!jU)m6ZYt%83OKNP:t-].7v_T#-9Rs6h59MmivlK;pyPk~v[hOSp(IIb+6%a:,LD:miQ:SM##c0Er7jq1w]:dSPkGjgZHi.y7uzj@#RT:7Bk++a+Awc!&%YfShsEDp%B)+*Gt*drd3;Z7~8feM?5$0Q]l9JQ]6pruO+*Z.Uk7T0B~D$EP-/Pm[6i$Wq0vxN):zlTNMjKPM_v15&)YR]35omGhgVECfb-SV)Zdu=M:aV:&bB$V6w!UrO!rmqRS4MC/h&5s?s*R6!L]vlIheXCiB)&@vfsby--X/twHSGhrZwg4BjASuH0_vRa6cWVMkX8Ehg!U@Y$8O9UiUu:/-eI,^KxS#2Y[w,8-O$*&Wv7b(@Tl.O[8xt9@PMg&UBB1KxogNPy-M2MUq9I3)!6XUN?A^K;rL@f)MS$Hz&97=1,dP55k2ayB(Wk7XN2Gp96mr];WF-HJj&8uDFPV7+B,!8^S;s=d[(X_#iU!&?j-G?z:$46x4J+cBYe7v5W(dyIdw(!Zze[EoqIeR?N3$suyvK#+:,9fMmD_25lOX/:?m*O%C0@^Y[1jS&tRYg*u=?b!DB8Z2&3s#_od!IgFQAvR.qLTzf?kxi*SAi0-i2,JCVG-/6(1b^zk3tb6xxq+8cA)t,NrWf?lL^x~W*CS%0PC]$kw7Vc)Q1t+Fyxj(VhDp,4Qnrk.Ob.=fx=VCA_WrntiG9v3#Q-Onh2qUs5z/2YPF=r^0YspbH1mUM9PU@?%mbTGIJJtzJz.AKt5#%H5%TW;eiFXF]j5,hk5%a/pB%H/O#GU@]=12s]&1BIzuerJVc!Y!4D8Z-PntB%CN.Rm1M]oznPIEuHfdZoD)DbNHB]Di33A*5/=ap$lADvS2yxx$[KP!l@P3oEJW4GiP;ZNKor0LK#2=J2/N;z]v?wkz)6=R$v_ez0,l/8BHk=J?E7MqX2()(HJB4KMf_Vm6ICY/lIK/IbF9u1MrTMVunlW4Vi1CPkwJnwk17,Ta%)OBt24tCksLVG#QRe0YGtQ0yhyHjOg;$-$knKJ],)Vmb,riJCV-qV%;T7&A5BlURSSI4!I[5ekxmk1xks2ulmcBvdYXS8P7ulb=k/.U7$m@E9J3IQFT?1KUx@q?R@F^xsy0goZ..r.ras!G2=;Lv5/_W1A)10FegsO)HH4YP?edqfF[AMhW&-Y$SS/bsrfuMdUQ2/23@puo73whZ*$0RXYKi8lP1Q;IRcwvy,!)~!SYNeTVn6D$DCe:/zN?@3#lCA#/D7T7?69d3CQLb+gqZ~4Aq%V$[+@iJna)B8)t_aokE(g5XiS(cHbf:Jn*x2SK6Pr,)w:^0EQm_*QPrzg:sM;ndfzrD?JISYXY*I:YXzq?Hb5drn;w7oKib7@T~S%JVhr05SgR8fHzq+XfE@1yOjZa07ZHhY5_Zsy#N4T^Qr^Y?b8u62YcH_gtacI+Z.~^./)f+;*%[$qC1xbeV1*^FTq,qs8;b?D#-q.XlXzUI;~yrE5D$&bZp&$:fxn$VzvYgDfEtDYU]@^h+3oXseBT%y.@UI,4)tj@k;PWLB3ESKq]W%SI.Qta1rA7oDk4S*Dr5~Q2?3!(6eLiELI@TRg$T4EM]AqYX^hZ#r)jsRvlwR#!mok-fsji8Ai@aN((3002qFdqrf~[b@zWvC(11^%u!cS32q4NJq6wn^kw?f,!G.8ROmUo22-^@xFsqP*0Yp+D2r!XC38l@Olo()xAi=w[U10*~7=#nUhO,[L9&Jg144]JPj$o36sDcO~o6~@5B@RwsUg9Of)pxGp$-T/:e^X1Tm[))56c+7v@.%0=U9#S.x6VO:l3=33i;::HK5zVReWt=udKm;~Fk84-+,*6?4SqOHup.z6T@Cq^6;Z!;(%(5^&S8b!VV8Bc,L3PQWak(~r0S?BvL#M]b)oiJ@L%ya[II*9K/;/scZ+zOr#a:u#_2#A@W%713@kBxyWPHY)14C#q/;._ciT)svH:zBq+)k^rQhxI7M$sr0i-&&#jgWo!CU80[PDIdVy&/t7lV@XOD(A*1oAU=BUgp8cxx=GvH~(Uu49*n;cy!,n^$mTJ0;ANkKQWZi;[0vv$kXx+#tjnU989%K$)sxU4k.tm;CaDCS%r#M9d;?iJ3d68Dt^M/Xl6(?]I[tvMa^~A7MX!/X_F&BzKUsc?e=^,#i9M36kDQos+lEBjoWL!9UKf1mpJBFWV@(.!w3R$U#XpOq1SPMdj:+i+u7KJf:55D!k37%~/3x[Q^da%(C,#975K4EGeE-KuJC4l3sSm/d6IV$Op+KL6+Wr*Pyr0+H/xn29o:GFufI!M]k~?/d8;cGb@;t?tSozvU?O.O!pBGutL?kp%Ahv2LwXMuvR1yLdT:KEFv/yvFXZ0mj6)=9Y[[jv))F:=_T36S=0q)NkDZQM,7XJUYf]:x6g?1.Yu;0iU=d.+VvJ+O_:20pF/mj6b5xQerl^~K0Rto9.[rR$.MI^N*BiN6NrC-IK5rGS#O@n/itt7lIf*$F,)1C#vzJT]PT@ZVIYO*Q8jVo$0Pv35Ty].3($iE1V2TpY,%JQLN+i!woQa]?^ti&hJK9d01LY?ITQjINDHB%gC(YLXY8OZ0K2m-U4S8g%f:_8e+mNV3%fH06ashve=qC-3%fHW6ap9kBBF=Nx)5K6(Vyag00QpJV6p&~f6NHT3%fIB6ashvfD8!93#&7Rx=QHrfta+:C)!3_:w0;YKqhs11:Kp[iUB+T1.,/*XN:@AEASUqFT+u;Mv%J*+tb(C12e1FF09ZRlp[nLL$VkwfeHoK3%fKX$O2dZghpY4XcV9:0K2n9kw7PaXc)k^fV#6rNV_0/3%KGkG/@o7SO5#VA%e&Ppe_;XvrK3pkXeAb5t]r#PG_?ifB;I*yOBUAqJX*(;#)4.0G0p(ptGXx0[AR8vH+F.3/6nmyER6G0(bxmObE#ot2JhWDD?lCIwRD]K^*4Ni0Lk@p2Es-onFG-X0Xt4LjVDHR0$%0Wm&-/V]cDmXgtoZfV#6.1tPIudn+r+b$cs%n)5-i(hI;KU05LnMo6eY:/0Q5!2:X_5qBsqLL~z11:KtiiUAA&1/7XbBv4(!8CkM41TD^OM2d0Mlm*d:c5KZF1TX*:B=vP+MKsemG$:F-0A1O%7C-ifbRfG7Q$nQy[~_sUNLUq$Ld6Ko1:KutWC1JyLJP3LG%ipV!ZTU76fVdwLhKN;N1@GLG%#2fz+G9m)esg:aY1xpO$;M502g*]5,0:P92Z3;(9uGX1:I)omYX26aK_V~otAAzy[8-1*[c#Kegf*vBqKV,:Fq4H8P)AAR&Nas&MUANut8):tQSN??!B!0OzQTw:o/x]$rYF[3#1b780;Tri=3nL9w,Z,F09[ghzloR-JQIbhsp=Z3#&Kgq5]eI2riU5q5?_e4yw)pm:]x#nVb[mgi=f3XoR3H0K2n,EPy3^/tvS6Mu:@6@zSBzWR!?&pu3J2vxaDlC4d0Cb]H&x3Igast2l-.c==^Tju&Q?Xq2Hy0K2n@EPy3^/s^WE/81]^7lP;HutE!=kxqcR,bE:.pn_PzjE@PKkZ7E+pMbiv#Udaq%QAxKW+$G[6uz@s0:Nug4DR-Uy_iDQNurZHUI[k[C5KtTgrbUwzcOA*E$Qwo6&cm-7glnOGuA7xvqfdWyb;8:C@;Ot&r/vu4Hg%~uoqTy&r_7IP)0-V+08Us62Jj:X#?NR&@^3A%=,5_0A2QT1.(YrUQk9yciGW2AQHd.T?OdwNYQ~n00rM;a9sdPMkNGf5tW=Y3bT5Qj?q)sNF+N=;-wQj$~1yfbwo9Ah7lbQ+tb^HGBc~(F6[.WPzm4wE[%3ks%XrhUx2!?$p//kdV8xehIM.Z,JN4b0XzT&(1PrW%?H*i=E2BfEy=:jWFgrMgGR*!00rHh!DIm_&]w3)O&gR202g+4QYZxQjT]&q=E2BgNgYxvL3bQRXKc~QO8?0PWH4C(6a~.Pc6SXO1n:YCm;JVMR(DMu)(Y;!M_~o:1:K$FiUB+TN2U:+1/XGNZ.UJdfYI=A00DPryCQ&3.pFdcot@g%0W1I!BXGjpfKWz4UD=I?KoY.JB9ROhNF=Pu1:K%AiUB+TNJa,#7k!:XWC1JyloxTtc6m)91h4/XMneUVAwXRScW0Q/fKLDcDS^U1b!VK;T-Qt#$Ra9*y.&vwc4d^e@jdI629b:F01LZ4*%ShJC.~zl;DU#P319#&y=nRxf[GaZ;$1%A0G0p(4ya(VNhk_UF6]N1Pzm4wN,!fN3#9j&2rP^W2mxQYg6JT!B95_C2vLGMh]aM-h&rHzEYBD&;/9);4JDb;uoqT*M@sZjF;%2vNreG)1:K($:-XIgBT1%0yam-t)=claNyX4E1:K)B:-XIgLrLaBoCVdNa7R:v1a(0R;0P[E!5mQnl@Ib%1p#y,)t@TZ0c5,dT~s46%@x?ZFc(&R5q!/o7eNd05M3UO1.*lc83YzV-L;$SuK]&uFGF17mq1,oR(;$:aw:2a1QtOT!E[Kl7eWz[=LeE;1.+6/evK*/lJFN+U[9j*s#yVbcUk*1C=svvM061uY#mXEy*/%kV:,R.s;X[AAhLE23!sI#JwRQErE.Y[2+Gg#w1O&jjHrT$29?q77z;XFYeMSvDH[Vl1ew7w%GB2i6H6pD00rHkWQqYi6a~.PR)CEy&MUANbW_[LGfQOw00rHkLhJ!Npi=hRg1iOQUDZ.*V+GM*y*:4t(:lHN:d,Nz%Efj9;B6U1,[aWa!v1rs,U0YB=t)rT*TJ]a2Q.ECzyN333?70xQvsl7rV/2^13J(@s6s@.jF/hfx2M9h#AjE+UD?pWKoh@KKwS(mXeiSe-Hv;3#f_49c5_2Y@-&R8W^.7;01LZ8h1ddkWhe[w0A"⟩

def directData003Forces : Array RawForce := forceData009 ++ forceData010 ++ forceData011 ++ forceData012 ++ forceData013 ++ forceData014 ++ forceData015

def directData003Force (i : Nat) : Option RawForce :=
  if i < 1575 then none else directData003Forces[i - 1575]?

def directData003 : Option (Array (Nat × DirectRecord)) :=
  materializeDirects directDomains directData003Force (decodeDirects directData003Payload)

theorem directData003_check : directBlockCheck directData003 480 = true := by native_decide

opaque checkedDirect003 : CheckedDirectBlock 480 :=
  checkedDirectBlock directData003 directData003_check

def records003 : List (Nat × DirectRecord) := checkedDirect003.rows.toList

theorem records003_check : records003.all (fun p => p.2.check) = true :=
  by simpa only [records003, Array.all_toList] using checkedDirect003.checked

theorem records003_length : records003.length = 480 :=
  by simpa only [records003, Array.length_toList] using checkedDirect003.count

def direct01958 : DirectRecord := (checkedDirect003.get ⟨0, by decide⟩).2
theorem direct01958_check : direct01958.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨0, by decide⟩

def direct01959 : DirectRecord := (checkedDirect003.get ⟨1, by decide⟩).2
theorem direct01959_check : direct01959.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨1, by decide⟩

def direct01960 : DirectRecord := (checkedDirect003.get ⟨2, by decide⟩).2
theorem direct01960_check : direct01960.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨2, by decide⟩

def direct01961 : DirectRecord := (checkedDirect003.get ⟨3, by decide⟩).2
theorem direct01961_check : direct01961.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨3, by decide⟩

def direct01962 : DirectRecord := (checkedDirect003.get ⟨4, by decide⟩).2
theorem direct01962_check : direct01962.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨4, by decide⟩

def direct01963 : DirectRecord := (checkedDirect003.get ⟨5, by decide⟩).2
theorem direct01963_check : direct01963.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨5, by decide⟩

def direct01964 : DirectRecord := (checkedDirect003.get ⟨6, by decide⟩).2
theorem direct01964_check : direct01964.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨6, by decide⟩

def direct01965 : DirectRecord := (checkedDirect003.get ⟨7, by decide⟩).2
theorem direct01965_check : direct01965.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨7, by decide⟩

def direct01966 : DirectRecord := (checkedDirect003.get ⟨8, by decide⟩).2
theorem direct01966_check : direct01966.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨8, by decide⟩

def direct01967 : DirectRecord := (checkedDirect003.get ⟨9, by decide⟩).2
theorem direct01967_check : direct01967.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨9, by decide⟩

def direct01968 : DirectRecord := (checkedDirect003.get ⟨10, by decide⟩).2
theorem direct01968_check : direct01968.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨10, by decide⟩

def direct01969 : DirectRecord := (checkedDirect003.get ⟨11, by decide⟩).2
theorem direct01969_check : direct01969.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨11, by decide⟩

def direct01971 : DirectRecord := (checkedDirect003.get ⟨12, by decide⟩).2
theorem direct01971_check : direct01971.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨12, by decide⟩

def direct01972 : DirectRecord := (checkedDirect003.get ⟨13, by decide⟩).2
theorem direct01972_check : direct01972.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨13, by decide⟩

def direct01973 : DirectRecord := (checkedDirect003.get ⟨14, by decide⟩).2
theorem direct01973_check : direct01973.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨14, by decide⟩

def direct01974 : DirectRecord := (checkedDirect003.get ⟨15, by decide⟩).2
theorem direct01974_check : direct01974.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨15, by decide⟩

def direct01975 : DirectRecord := (checkedDirect003.get ⟨16, by decide⟩).2
theorem direct01975_check : direct01975.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨16, by decide⟩

def direct01976 : DirectRecord := (checkedDirect003.get ⟨17, by decide⟩).2
theorem direct01976_check : direct01976.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨17, by decide⟩

def direct01978 : DirectRecord := (checkedDirect003.get ⟨18, by decide⟩).2
theorem direct01978_check : direct01978.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨18, by decide⟩

def direct01979 : DirectRecord := (checkedDirect003.get ⟨19, by decide⟩).2
theorem direct01979_check : direct01979.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨19, by decide⟩

def direct01980 : DirectRecord := (checkedDirect003.get ⟨20, by decide⟩).2
theorem direct01980_check : direct01980.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨20, by decide⟩

def direct01981 : DirectRecord := (checkedDirect003.get ⟨21, by decide⟩).2
theorem direct01981_check : direct01981.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨21, by decide⟩

def direct01983 : DirectRecord := (checkedDirect003.get ⟨22, by decide⟩).2
theorem direct01983_check : direct01983.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨22, by decide⟩

def direct01984 : DirectRecord := (checkedDirect003.get ⟨23, by decide⟩).2
theorem direct01984_check : direct01984.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨23, by decide⟩

def direct01985 : DirectRecord := (checkedDirect003.get ⟨24, by decide⟩).2
theorem direct01985_check : direct01985.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨24, by decide⟩

def direct01987 : DirectRecord := (checkedDirect003.get ⟨25, by decide⟩).2
theorem direct01987_check : direct01987.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨25, by decide⟩

def direct01988 : DirectRecord := (checkedDirect003.get ⟨26, by decide⟩).2
theorem direct01988_check : direct01988.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨26, by decide⟩

def direct01989 : DirectRecord := (checkedDirect003.get ⟨27, by decide⟩).2
theorem direct01989_check : direct01989.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨27, by decide⟩

def direct01991 : DirectRecord := (checkedDirect003.get ⟨28, by decide⟩).2
theorem direct01991_check : direct01991.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨28, by decide⟩

def direct01992 : DirectRecord := (checkedDirect003.get ⟨29, by decide⟩).2
theorem direct01992_check : direct01992.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨29, by decide⟩

def direct01994 : DirectRecord := (checkedDirect003.get ⟨30, by decide⟩).2
theorem direct01994_check : direct01994.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨30, by decide⟩

def direct01995 : DirectRecord := (checkedDirect003.get ⟨31, by decide⟩).2
theorem direct01995_check : direct01995.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨31, by decide⟩

def direct01996 : DirectRecord := (checkedDirect003.get ⟨32, by decide⟩).2
theorem direct01996_check : direct01996.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨32, by decide⟩

def direct01997 : DirectRecord := (checkedDirect003.get ⟨33, by decide⟩).2
theorem direct01997_check : direct01997.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨33, by decide⟩

def direct01998 : DirectRecord := (checkedDirect003.get ⟨34, by decide⟩).2
theorem direct01998_check : direct01998.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨34, by decide⟩

def direct01999 : DirectRecord := (checkedDirect003.get ⟨35, by decide⟩).2
theorem direct01999_check : direct01999.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨35, by decide⟩

def direct02000 : DirectRecord := (checkedDirect003.get ⟨36, by decide⟩).2
theorem direct02000_check : direct02000.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨36, by decide⟩

def direct02002 : DirectRecord := (checkedDirect003.get ⟨37, by decide⟩).2
theorem direct02002_check : direct02002.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨37, by decide⟩

def direct02003 : DirectRecord := (checkedDirect003.get ⟨38, by decide⟩).2
theorem direct02003_check : direct02003.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨38, by decide⟩

def direct02005 : DirectRecord := (checkedDirect003.get ⟨39, by decide⟩).2
theorem direct02005_check : direct02005.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨39, by decide⟩

def direct02007 : DirectRecord := (checkedDirect003.get ⟨40, by decide⟩).2
theorem direct02007_check : direct02007.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨40, by decide⟩

def direct02008 : DirectRecord := (checkedDirect003.get ⟨41, by decide⟩).2
theorem direct02008_check : direct02008.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨41, by decide⟩

def direct02011 : DirectRecord := (checkedDirect003.get ⟨42, by decide⟩).2
theorem direct02011_check : direct02011.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨42, by decide⟩

def direct02012 : DirectRecord := (checkedDirect003.get ⟨43, by decide⟩).2
theorem direct02012_check : direct02012.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨43, by decide⟩

def direct02014 : DirectRecord := (checkedDirect003.get ⟨44, by decide⟩).2
theorem direct02014_check : direct02014.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨44, by decide⟩

def direct02015 : DirectRecord := (checkedDirect003.get ⟨45, by decide⟩).2
theorem direct02015_check : direct02015.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨45, by decide⟩

def direct02016 : DirectRecord := (checkedDirect003.get ⟨46, by decide⟩).2
theorem direct02016_check : direct02016.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨46, by decide⟩

def direct02017 : DirectRecord := (checkedDirect003.get ⟨47, by decide⟩).2
theorem direct02017_check : direct02017.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨47, by decide⟩

def direct02018 : DirectRecord := (checkedDirect003.get ⟨48, by decide⟩).2
theorem direct02018_check : direct02018.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨48, by decide⟩

def direct02019 : DirectRecord := (checkedDirect003.get ⟨49, by decide⟩).2
theorem direct02019_check : direct02019.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨49, by decide⟩

def direct02021 : DirectRecord := (checkedDirect003.get ⟨50, by decide⟩).2
theorem direct02021_check : direct02021.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨50, by decide⟩

def direct02022 : DirectRecord := (checkedDirect003.get ⟨51, by decide⟩).2
theorem direct02022_check : direct02022.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨51, by decide⟩

def direct02025 : DirectRecord := (checkedDirect003.get ⟨52, by decide⟩).2
theorem direct02025_check : direct02025.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨52, by decide⟩

def direct02027 : DirectRecord := (checkedDirect003.get ⟨53, by decide⟩).2
theorem direct02027_check : direct02027.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨53, by decide⟩

def direct02028 : DirectRecord := (checkedDirect003.get ⟨54, by decide⟩).2
theorem direct02028_check : direct02028.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨54, by decide⟩

def direct02031 : DirectRecord := (checkedDirect003.get ⟨55, by decide⟩).2
theorem direct02031_check : direct02031.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨55, by decide⟩

def direct02033 : DirectRecord := (checkedDirect003.get ⟨56, by decide⟩).2
theorem direct02033_check : direct02033.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨56, by decide⟩

def direct02036 : DirectRecord := (checkedDirect003.get ⟨57, by decide⟩).2
theorem direct02036_check : direct02036.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨57, by decide⟩

def direct02037 : DirectRecord := (checkedDirect003.get ⟨58, by decide⟩).2
theorem direct02037_check : direct02037.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨58, by decide⟩

def direct02038 : DirectRecord := (checkedDirect003.get ⟨59, by decide⟩).2
theorem direct02038_check : direct02038.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨59, by decide⟩

def direct02039 : DirectRecord := (checkedDirect003.get ⟨60, by decide⟩).2
theorem direct02039_check : direct02039.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨60, by decide⟩

def direct02040 : DirectRecord := (checkedDirect003.get ⟨61, by decide⟩).2
theorem direct02040_check : direct02040.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨61, by decide⟩

def direct02041 : DirectRecord := (checkedDirect003.get ⟨62, by decide⟩).2
theorem direct02041_check : direct02041.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨62, by decide⟩

def direct02043 : DirectRecord := (checkedDirect003.get ⟨63, by decide⟩).2
theorem direct02043_check : direct02043.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨63, by decide⟩

def direct02044 : DirectRecord := (checkedDirect003.get ⟨64, by decide⟩).2
theorem direct02044_check : direct02044.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨64, by decide⟩

def direct02045 : DirectRecord := (checkedDirect003.get ⟨65, by decide⟩).2
theorem direct02045_check : direct02045.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨65, by decide⟩

def direct02046 : DirectRecord := (checkedDirect003.get ⟨66, by decide⟩).2
theorem direct02046_check : direct02046.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨66, by decide⟩

def direct02048 : DirectRecord := (checkedDirect003.get ⟨67, by decide⟩).2
theorem direct02048_check : direct02048.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨67, by decide⟩

def direct02049 : DirectRecord := (checkedDirect003.get ⟨68, by decide⟩).2
theorem direct02049_check : direct02049.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨68, by decide⟩

def direct02054 : DirectRecord := (checkedDirect003.get ⟨69, by decide⟩).2
theorem direct02054_check : direct02054.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨69, by decide⟩

def direct02055 : DirectRecord := (checkedDirect003.get ⟨70, by decide⟩).2
theorem direct02055_check : direct02055.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨70, by decide⟩

def direct02057 : DirectRecord := (checkedDirect003.get ⟨71, by decide⟩).2
theorem direct02057_check : direct02057.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨71, by decide⟩

def direct02058 : DirectRecord := (checkedDirect003.get ⟨72, by decide⟩).2
theorem direct02058_check : direct02058.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨72, by decide⟩

def direct02059 : DirectRecord := (checkedDirect003.get ⟨73, by decide⟩).2
theorem direct02059_check : direct02059.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨73, by decide⟩

def direct02061 : DirectRecord := (checkedDirect003.get ⟨74, by decide⟩).2
theorem direct02061_check : direct02061.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨74, by decide⟩

def direct02062 : DirectRecord := (checkedDirect003.get ⟨75, by decide⟩).2
theorem direct02062_check : direct02062.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨75, by decide⟩

def direct02063 : DirectRecord := (checkedDirect003.get ⟨76, by decide⟩).2
theorem direct02063_check : direct02063.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨76, by decide⟩

def direct02064 : DirectRecord := (checkedDirect003.get ⟨77, by decide⟩).2
theorem direct02064_check : direct02064.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨77, by decide⟩

def direct02066 : DirectRecord := (checkedDirect003.get ⟨78, by decide⟩).2
theorem direct02066_check : direct02066.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨78, by decide⟩

def direct02068 : DirectRecord := (checkedDirect003.get ⟨79, by decide⟩).2
theorem direct02068_check : direct02068.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨79, by decide⟩

def direct02070 : DirectRecord := (checkedDirect003.get ⟨80, by decide⟩).2
theorem direct02070_check : direct02070.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨80, by decide⟩

def direct02071 : DirectRecord := (checkedDirect003.get ⟨81, by decide⟩).2
theorem direct02071_check : direct02071.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨81, by decide⟩

def direct02072 : DirectRecord := (checkedDirect003.get ⟨82, by decide⟩).2
theorem direct02072_check : direct02072.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨82, by decide⟩

def direct02073 : DirectRecord := (checkedDirect003.get ⟨83, by decide⟩).2
theorem direct02073_check : direct02073.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨83, by decide⟩

def direct02074 : DirectRecord := (checkedDirect003.get ⟨84, by decide⟩).2
theorem direct02074_check : direct02074.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨84, by decide⟩

def direct02075 : DirectRecord := (checkedDirect003.get ⟨85, by decide⟩).2
theorem direct02075_check : direct02075.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨85, by decide⟩

def direct02076 : DirectRecord := (checkedDirect003.get ⟨86, by decide⟩).2
theorem direct02076_check : direct02076.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨86, by decide⟩

def direct02077 : DirectRecord := (checkedDirect003.get ⟨87, by decide⟩).2
theorem direct02077_check : direct02077.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨87, by decide⟩

def direct02078 : DirectRecord := (checkedDirect003.get ⟨88, by decide⟩).2
theorem direct02078_check : direct02078.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨88, by decide⟩

def direct02079 : DirectRecord := (checkedDirect003.get ⟨89, by decide⟩).2
theorem direct02079_check : direct02079.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨89, by decide⟩

def direct02080 : DirectRecord := (checkedDirect003.get ⟨90, by decide⟩).2
theorem direct02080_check : direct02080.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨90, by decide⟩

def direct02081 : DirectRecord := (checkedDirect003.get ⟨91, by decide⟩).2
theorem direct02081_check : direct02081.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨91, by decide⟩

def direct02082 : DirectRecord := (checkedDirect003.get ⟨92, by decide⟩).2
theorem direct02082_check : direct02082.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨92, by decide⟩

def direct02083 : DirectRecord := (checkedDirect003.get ⟨93, by decide⟩).2
theorem direct02083_check : direct02083.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨93, by decide⟩

def direct02086 : DirectRecord := (checkedDirect003.get ⟨94, by decide⟩).2
theorem direct02086_check : direct02086.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨94, by decide⟩

def direct02087 : DirectRecord := (checkedDirect003.get ⟨95, by decide⟩).2
theorem direct02087_check : direct02087.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨95, by decide⟩

def direct02088 : DirectRecord := (checkedDirect003.get ⟨96, by decide⟩).2
theorem direct02088_check : direct02088.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨96, by decide⟩

def direct02089 : DirectRecord := (checkedDirect003.get ⟨97, by decide⟩).2
theorem direct02089_check : direct02089.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨97, by decide⟩

def direct02090 : DirectRecord := (checkedDirect003.get ⟨98, by decide⟩).2
theorem direct02090_check : direct02090.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨98, by decide⟩

def direct02091 : DirectRecord := (checkedDirect003.get ⟨99, by decide⟩).2
theorem direct02091_check : direct02091.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨99, by decide⟩

def direct02092 : DirectRecord := (checkedDirect003.get ⟨100, by decide⟩).2
theorem direct02092_check : direct02092.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨100, by decide⟩

def direct02093 : DirectRecord := (checkedDirect003.get ⟨101, by decide⟩).2
theorem direct02093_check : direct02093.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨101, by decide⟩

def direct02094 : DirectRecord := (checkedDirect003.get ⟨102, by decide⟩).2
theorem direct02094_check : direct02094.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨102, by decide⟩

def direct02095 : DirectRecord := (checkedDirect003.get ⟨103, by decide⟩).2
theorem direct02095_check : direct02095.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨103, by decide⟩

def direct02096 : DirectRecord := (checkedDirect003.get ⟨104, by decide⟩).2
theorem direct02096_check : direct02096.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨104, by decide⟩

def direct02098 : DirectRecord := (checkedDirect003.get ⟨105, by decide⟩).2
theorem direct02098_check : direct02098.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨105, by decide⟩

def direct02099 : DirectRecord := (checkedDirect003.get ⟨106, by decide⟩).2
theorem direct02099_check : direct02099.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨106, by decide⟩

def direct02100 : DirectRecord := (checkedDirect003.get ⟨107, by decide⟩).2
theorem direct02100_check : direct02100.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨107, by decide⟩

def direct02101 : DirectRecord := (checkedDirect003.get ⟨108, by decide⟩).2
theorem direct02101_check : direct02101.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨108, by decide⟩

def direct02104 : DirectRecord := (checkedDirect003.get ⟨109, by decide⟩).2
theorem direct02104_check : direct02104.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨109, by decide⟩

def direct02105 : DirectRecord := (checkedDirect003.get ⟨110, by decide⟩).2
theorem direct02105_check : direct02105.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨110, by decide⟩

def direct02113 : DirectRecord := (checkedDirect003.get ⟨111, by decide⟩).2
theorem direct02113_check : direct02113.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨111, by decide⟩

def direct02115 : DirectRecord := (checkedDirect003.get ⟨112, by decide⟩).2
theorem direct02115_check : direct02115.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨112, by decide⟩

def direct02118 : DirectRecord := (checkedDirect003.get ⟨113, by decide⟩).2
theorem direct02118_check : direct02118.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨113, by decide⟩

def direct02122 : DirectRecord := (checkedDirect003.get ⟨114, by decide⟩).2
theorem direct02122_check : direct02122.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨114, by decide⟩

def direct02123 : DirectRecord := (checkedDirect003.get ⟨115, by decide⟩).2
theorem direct02123_check : direct02123.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨115, by decide⟩

def direct02127 : DirectRecord := (checkedDirect003.get ⟨116, by decide⟩).2
theorem direct02127_check : direct02127.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨116, by decide⟩

def direct02129 : DirectRecord := (checkedDirect003.get ⟨117, by decide⟩).2
theorem direct02129_check : direct02129.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨117, by decide⟩

def direct02131 : DirectRecord := (checkedDirect003.get ⟨118, by decide⟩).2
theorem direct02131_check : direct02131.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨118, by decide⟩

def direct02132 : DirectRecord := (checkedDirect003.get ⟨119, by decide⟩).2
theorem direct02132_check : direct02132.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨119, by decide⟩

def direct02134 : DirectRecord := (checkedDirect003.get ⟨120, by decide⟩).2
theorem direct02134_check : direct02134.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨120, by decide⟩

def direct02136 : DirectRecord := (checkedDirect003.get ⟨121, by decide⟩).2
theorem direct02136_check : direct02136.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨121, by decide⟩

def direct02137 : DirectRecord := (checkedDirect003.get ⟨122, by decide⟩).2
theorem direct02137_check : direct02137.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨122, by decide⟩

def direct02138 : DirectRecord := (checkedDirect003.get ⟨123, by decide⟩).2
theorem direct02138_check : direct02138.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨123, by decide⟩

def direct02139 : DirectRecord := (checkedDirect003.get ⟨124, by decide⟩).2
theorem direct02139_check : direct02139.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨124, by decide⟩

def direct02141 : DirectRecord := (checkedDirect003.get ⟨125, by decide⟩).2
theorem direct02141_check : direct02141.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨125, by decide⟩

def direct02142 : DirectRecord := (checkedDirect003.get ⟨126, by decide⟩).2
theorem direct02142_check : direct02142.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨126, by decide⟩

def direct02145 : DirectRecord := (checkedDirect003.get ⟨127, by decide⟩).2
theorem direct02145_check : direct02145.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨127, by decide⟩

def direct02146 : DirectRecord := (checkedDirect003.get ⟨128, by decide⟩).2
theorem direct02146_check : direct02146.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨128, by decide⟩

def direct02148 : DirectRecord := (checkedDirect003.get ⟨129, by decide⟩).2
theorem direct02148_check : direct02148.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨129, by decide⟩

def direct02149 : DirectRecord := (checkedDirect003.get ⟨130, by decide⟩).2
theorem direct02149_check : direct02149.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨130, by decide⟩

def direct02151 : DirectRecord := (checkedDirect003.get ⟨131, by decide⟩).2
theorem direct02151_check : direct02151.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨131, by decide⟩

def direct02152 : DirectRecord := (checkedDirect003.get ⟨132, by decide⟩).2
theorem direct02152_check : direct02152.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨132, by decide⟩

def direct02154 : DirectRecord := (checkedDirect003.get ⟨133, by decide⟩).2
theorem direct02154_check : direct02154.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨133, by decide⟩

def direct02155 : DirectRecord := (checkedDirect003.get ⟨134, by decide⟩).2
theorem direct02155_check : direct02155.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨134, by decide⟩

def direct02156 : DirectRecord := (checkedDirect003.get ⟨135, by decide⟩).2
theorem direct02156_check : direct02156.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨135, by decide⟩

def direct02161 : DirectRecord := (checkedDirect003.get ⟨136, by decide⟩).2
theorem direct02161_check : direct02161.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨136, by decide⟩

def direct02162 : DirectRecord := (checkedDirect003.get ⟨137, by decide⟩).2
theorem direct02162_check : direct02162.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨137, by decide⟩

def direct02163 : DirectRecord := (checkedDirect003.get ⟨138, by decide⟩).2
theorem direct02163_check : direct02163.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨138, by decide⟩

def direct02164 : DirectRecord := (checkedDirect003.get ⟨139, by decide⟩).2
theorem direct02164_check : direct02164.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨139, by decide⟩

def direct02166 : DirectRecord := (checkedDirect003.get ⟨140, by decide⟩).2
theorem direct02166_check : direct02166.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨140, by decide⟩

def direct02167 : DirectRecord := (checkedDirect003.get ⟨141, by decide⟩).2
theorem direct02167_check : direct02167.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨141, by decide⟩

def direct02168 : DirectRecord := (checkedDirect003.get ⟨142, by decide⟩).2
theorem direct02168_check : direct02168.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨142, by decide⟩

def direct02169 : DirectRecord := (checkedDirect003.get ⟨143, by decide⟩).2
theorem direct02169_check : direct02169.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨143, by decide⟩

def direct02172 : DirectRecord := (checkedDirect003.get ⟨144, by decide⟩).2
theorem direct02172_check : direct02172.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨144, by decide⟩

def direct02175 : DirectRecord := (checkedDirect003.get ⟨145, by decide⟩).2
theorem direct02175_check : direct02175.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨145, by decide⟩

def direct02176 : DirectRecord := (checkedDirect003.get ⟨146, by decide⟩).2
theorem direct02176_check : direct02176.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨146, by decide⟩

def direct02177 : DirectRecord := (checkedDirect003.get ⟨147, by decide⟩).2
theorem direct02177_check : direct02177.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨147, by decide⟩

def direct02178 : DirectRecord := (checkedDirect003.get ⟨148, by decide⟩).2
theorem direct02178_check : direct02178.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨148, by decide⟩

def direct02179 : DirectRecord := (checkedDirect003.get ⟨149, by decide⟩).2
theorem direct02179_check : direct02179.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨149, by decide⟩

def direct02180 : DirectRecord := (checkedDirect003.get ⟨150, by decide⟩).2
theorem direct02180_check : direct02180.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨150, by decide⟩

def direct02181 : DirectRecord := (checkedDirect003.get ⟨151, by decide⟩).2
theorem direct02181_check : direct02181.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨151, by decide⟩

def direct02182 : DirectRecord := (checkedDirect003.get ⟨152, by decide⟩).2
theorem direct02182_check : direct02182.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨152, by decide⟩

def direct02183 : DirectRecord := (checkedDirect003.get ⟨153, by decide⟩).2
theorem direct02183_check : direct02183.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨153, by decide⟩

def direct02184 : DirectRecord := (checkedDirect003.get ⟨154, by decide⟩).2
theorem direct02184_check : direct02184.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨154, by decide⟩

def direct02186 : DirectRecord := (checkedDirect003.get ⟨155, by decide⟩).2
theorem direct02186_check : direct02186.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨155, by decide⟩

def direct02188 : DirectRecord := (checkedDirect003.get ⟨156, by decide⟩).2
theorem direct02188_check : direct02188.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨156, by decide⟩

def direct02189 : DirectRecord := (checkedDirect003.get ⟨157, by decide⟩).2
theorem direct02189_check : direct02189.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨157, by decide⟩

def direct02190 : DirectRecord := (checkedDirect003.get ⟨158, by decide⟩).2
theorem direct02190_check : direct02190.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨158, by decide⟩

def direct02191 : DirectRecord := (checkedDirect003.get ⟨159, by decide⟩).2
theorem direct02191_check : direct02191.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨159, by decide⟩

def direct02193 : DirectRecord := (checkedDirect003.get ⟨160, by decide⟩).2
theorem direct02193_check : direct02193.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨160, by decide⟩

def direct02194 : DirectRecord := (checkedDirect003.get ⟨161, by decide⟩).2
theorem direct02194_check : direct02194.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨161, by decide⟩

def direct02195 : DirectRecord := (checkedDirect003.get ⟨162, by decide⟩).2
theorem direct02195_check : direct02195.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨162, by decide⟩

def direct02196 : DirectRecord := (checkedDirect003.get ⟨163, by decide⟩).2
theorem direct02196_check : direct02196.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨163, by decide⟩

def direct02197 : DirectRecord := (checkedDirect003.get ⟨164, by decide⟩).2
theorem direct02197_check : direct02197.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨164, by decide⟩

def direct02199 : DirectRecord := (checkedDirect003.get ⟨165, by decide⟩).2
theorem direct02199_check : direct02199.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨165, by decide⟩

def direct02200 : DirectRecord := (checkedDirect003.get ⟨166, by decide⟩).2
theorem direct02200_check : direct02200.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨166, by decide⟩

def direct02202 : DirectRecord := (checkedDirect003.get ⟨167, by decide⟩).2
theorem direct02202_check : direct02202.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨167, by decide⟩

def direct02203 : DirectRecord := (checkedDirect003.get ⟨168, by decide⟩).2
theorem direct02203_check : direct02203.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨168, by decide⟩

def direct02204 : DirectRecord := (checkedDirect003.get ⟨169, by decide⟩).2
theorem direct02204_check : direct02204.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨169, by decide⟩

def direct02205 : DirectRecord := (checkedDirect003.get ⟨170, by decide⟩).2
theorem direct02205_check : direct02205.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨170, by decide⟩

def direct02206 : DirectRecord := (checkedDirect003.get ⟨171, by decide⟩).2
theorem direct02206_check : direct02206.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨171, by decide⟩

def direct02207 : DirectRecord := (checkedDirect003.get ⟨172, by decide⟩).2
theorem direct02207_check : direct02207.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨172, by decide⟩

def direct02208 : DirectRecord := (checkedDirect003.get ⟨173, by decide⟩).2
theorem direct02208_check : direct02208.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨173, by decide⟩

def direct02209 : DirectRecord := (checkedDirect003.get ⟨174, by decide⟩).2
theorem direct02209_check : direct02209.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨174, by decide⟩

def direct02211 : DirectRecord := (checkedDirect003.get ⟨175, by decide⟩).2
theorem direct02211_check : direct02211.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨175, by decide⟩

def direct02213 : DirectRecord := (checkedDirect003.get ⟨176, by decide⟩).2
theorem direct02213_check : direct02213.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨176, by decide⟩

def direct02214 : DirectRecord := (checkedDirect003.get ⟨177, by decide⟩).2
theorem direct02214_check : direct02214.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨177, by decide⟩

def direct02215 : DirectRecord := (checkedDirect003.get ⟨178, by decide⟩).2
theorem direct02215_check : direct02215.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨178, by decide⟩

def direct02216 : DirectRecord := (checkedDirect003.get ⟨179, by decide⟩).2
theorem direct02216_check : direct02216.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨179, by decide⟩

def direct02217 : DirectRecord := (checkedDirect003.get ⟨180, by decide⟩).2
theorem direct02217_check : direct02217.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨180, by decide⟩

def direct02218 : DirectRecord := (checkedDirect003.get ⟨181, by decide⟩).2
theorem direct02218_check : direct02218.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨181, by decide⟩

def direct02219 : DirectRecord := (checkedDirect003.get ⟨182, by decide⟩).2
theorem direct02219_check : direct02219.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨182, by decide⟩

def direct02221 : DirectRecord := (checkedDirect003.get ⟨183, by decide⟩).2
theorem direct02221_check : direct02221.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨183, by decide⟩

def direct02222 : DirectRecord := (checkedDirect003.get ⟨184, by decide⟩).2
theorem direct02222_check : direct02222.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨184, by decide⟩

def direct02223 : DirectRecord := (checkedDirect003.get ⟨185, by decide⟩).2
theorem direct02223_check : direct02223.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨185, by decide⟩

def direct02224 : DirectRecord := (checkedDirect003.get ⟨186, by decide⟩).2
theorem direct02224_check : direct02224.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨186, by decide⟩

def direct02226 : DirectRecord := (checkedDirect003.get ⟨187, by decide⟩).2
theorem direct02226_check : direct02226.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨187, by decide⟩

def direct02227 : DirectRecord := (checkedDirect003.get ⟨188, by decide⟩).2
theorem direct02227_check : direct02227.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨188, by decide⟩

def direct02228 : DirectRecord := (checkedDirect003.get ⟨189, by decide⟩).2
theorem direct02228_check : direct02228.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨189, by decide⟩

def direct02229 : DirectRecord := (checkedDirect003.get ⟨190, by decide⟩).2
theorem direct02229_check : direct02229.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨190, by decide⟩

def direct02231 : DirectRecord := (checkedDirect003.get ⟨191, by decide⟩).2
theorem direct02231_check : direct02231.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨191, by decide⟩

def direct02232 : DirectRecord := (checkedDirect003.get ⟨192, by decide⟩).2
theorem direct02232_check : direct02232.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨192, by decide⟩

def direct02233 : DirectRecord := (checkedDirect003.get ⟨193, by decide⟩).2
theorem direct02233_check : direct02233.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨193, by decide⟩

def direct02234 : DirectRecord := (checkedDirect003.get ⟨194, by decide⟩).2
theorem direct02234_check : direct02234.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨194, by decide⟩

def direct02235 : DirectRecord := (checkedDirect003.get ⟨195, by decide⟩).2
theorem direct02235_check : direct02235.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨195, by decide⟩

def direct02236 : DirectRecord := (checkedDirect003.get ⟨196, by decide⟩).2
theorem direct02236_check : direct02236.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨196, by decide⟩

def direct02238 : DirectRecord := (checkedDirect003.get ⟨197, by decide⟩).2
theorem direct02238_check : direct02238.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨197, by decide⟩

def direct02239 : DirectRecord := (checkedDirect003.get ⟨198, by decide⟩).2
theorem direct02239_check : direct02239.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨198, by decide⟩

def direct02241 : DirectRecord := (checkedDirect003.get ⟨199, by decide⟩).2
theorem direct02241_check : direct02241.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨199, by decide⟩

def direct02242 : DirectRecord := (checkedDirect003.get ⟨200, by decide⟩).2
theorem direct02242_check : direct02242.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨200, by decide⟩

def direct02244 : DirectRecord := (checkedDirect003.get ⟨201, by decide⟩).2
theorem direct02244_check : direct02244.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨201, by decide⟩

def direct02245 : DirectRecord := (checkedDirect003.get ⟨202, by decide⟩).2
theorem direct02245_check : direct02245.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨202, by decide⟩

def direct02246 : DirectRecord := (checkedDirect003.get ⟨203, by decide⟩).2
theorem direct02246_check : direct02246.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨203, by decide⟩

def direct02248 : DirectRecord := (checkedDirect003.get ⟨204, by decide⟩).2
theorem direct02248_check : direct02248.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨204, by decide⟩

def direct02249 : DirectRecord := (checkedDirect003.get ⟨205, by decide⟩).2
theorem direct02249_check : direct02249.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨205, by decide⟩

def direct02250 : DirectRecord := (checkedDirect003.get ⟨206, by decide⟩).2
theorem direct02250_check : direct02250.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨206, by decide⟩

def direct02251 : DirectRecord := (checkedDirect003.get ⟨207, by decide⟩).2
theorem direct02251_check : direct02251.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨207, by decide⟩

def direct02253 : DirectRecord := (checkedDirect003.get ⟨208, by decide⟩).2
theorem direct02253_check : direct02253.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨208, by decide⟩

def direct02254 : DirectRecord := (checkedDirect003.get ⟨209, by decide⟩).2
theorem direct02254_check : direct02254.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨209, by decide⟩

def direct02255 : DirectRecord := (checkedDirect003.get ⟨210, by decide⟩).2
theorem direct02255_check : direct02255.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨210, by decide⟩

def direct02256 : DirectRecord := (checkedDirect003.get ⟨211, by decide⟩).2
theorem direct02256_check : direct02256.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨211, by decide⟩

def direct02257 : DirectRecord := (checkedDirect003.get ⟨212, by decide⟩).2
theorem direct02257_check : direct02257.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨212, by decide⟩

def direct02258 : DirectRecord := (checkedDirect003.get ⟨213, by decide⟩).2
theorem direct02258_check : direct02258.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨213, by decide⟩

def direct02259 : DirectRecord := (checkedDirect003.get ⟨214, by decide⟩).2
theorem direct02259_check : direct02259.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨214, by decide⟩

def direct02260 : DirectRecord := (checkedDirect003.get ⟨215, by decide⟩).2
theorem direct02260_check : direct02260.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨215, by decide⟩

def direct02261 : DirectRecord := (checkedDirect003.get ⟨216, by decide⟩).2
theorem direct02261_check : direct02261.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨216, by decide⟩

def direct02262 : DirectRecord := (checkedDirect003.get ⟨217, by decide⟩).2
theorem direct02262_check : direct02262.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨217, by decide⟩

def direct02263 : DirectRecord := (checkedDirect003.get ⟨218, by decide⟩).2
theorem direct02263_check : direct02263.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨218, by decide⟩

def direct02264 : DirectRecord := (checkedDirect003.get ⟨219, by decide⟩).2
theorem direct02264_check : direct02264.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨219, by decide⟩

def direct02265 : DirectRecord := (checkedDirect003.get ⟨220, by decide⟩).2
theorem direct02265_check : direct02265.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨220, by decide⟩

def direct02266 : DirectRecord := (checkedDirect003.get ⟨221, by decide⟩).2
theorem direct02266_check : direct02266.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨221, by decide⟩

def direct02268 : DirectRecord := (checkedDirect003.get ⟨222, by decide⟩).2
theorem direct02268_check : direct02268.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨222, by decide⟩

def direct02269 : DirectRecord := (checkedDirect003.get ⟨223, by decide⟩).2
theorem direct02269_check : direct02269.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨223, by decide⟩

def direct02270 : DirectRecord := (checkedDirect003.get ⟨224, by decide⟩).2
theorem direct02270_check : direct02270.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨224, by decide⟩

def direct02271 : DirectRecord := (checkedDirect003.get ⟨225, by decide⟩).2
theorem direct02271_check : direct02271.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨225, by decide⟩

def direct02272 : DirectRecord := (checkedDirect003.get ⟨226, by decide⟩).2
theorem direct02272_check : direct02272.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨226, by decide⟩

def direct02273 : DirectRecord := (checkedDirect003.get ⟨227, by decide⟩).2
theorem direct02273_check : direct02273.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨227, by decide⟩

def direct02274 : DirectRecord := (checkedDirect003.get ⟨228, by decide⟩).2
theorem direct02274_check : direct02274.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨228, by decide⟩

def direct02276 : DirectRecord := (checkedDirect003.get ⟨229, by decide⟩).2
theorem direct02276_check : direct02276.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨229, by decide⟩

def direct02277 : DirectRecord := (checkedDirect003.get ⟨230, by decide⟩).2
theorem direct02277_check : direct02277.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨230, by decide⟩

def direct02279 : DirectRecord := (checkedDirect003.get ⟨231, by decide⟩).2
theorem direct02279_check : direct02279.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨231, by decide⟩

def direct02280 : DirectRecord := (checkedDirect003.get ⟨232, by decide⟩).2
theorem direct02280_check : direct02280.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨232, by decide⟩

def direct02281 : DirectRecord := (checkedDirect003.get ⟨233, by decide⟩).2
theorem direct02281_check : direct02281.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨233, by decide⟩

def direct02282 : DirectRecord := (checkedDirect003.get ⟨234, by decide⟩).2
theorem direct02282_check : direct02282.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨234, by decide⟩

def direct02284 : DirectRecord := (checkedDirect003.get ⟨235, by decide⟩).2
theorem direct02284_check : direct02284.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨235, by decide⟩

def direct02286 : DirectRecord := (checkedDirect003.get ⟨236, by decide⟩).2
theorem direct02286_check : direct02286.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨236, by decide⟩

def direct02289 : DirectRecord := (checkedDirect003.get ⟨237, by decide⟩).2
theorem direct02289_check : direct02289.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨237, by decide⟩

def direct02290 : DirectRecord := (checkedDirect003.get ⟨238, by decide⟩).2
theorem direct02290_check : direct02290.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨238, by decide⟩

def direct02291 : DirectRecord := (checkedDirect003.get ⟨239, by decide⟩).2
theorem direct02291_check : direct02291.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨239, by decide⟩

def direct02293 : DirectRecord := (checkedDirect003.get ⟨240, by decide⟩).2
theorem direct02293_check : direct02293.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨240, by decide⟩

def direct02294 : DirectRecord := (checkedDirect003.get ⟨241, by decide⟩).2
theorem direct02294_check : direct02294.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨241, by decide⟩

def direct02295 : DirectRecord := (checkedDirect003.get ⟨242, by decide⟩).2
theorem direct02295_check : direct02295.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨242, by decide⟩

def direct02297 : DirectRecord := (checkedDirect003.get ⟨243, by decide⟩).2
theorem direct02297_check : direct02297.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨243, by decide⟩

def direct02298 : DirectRecord := (checkedDirect003.get ⟨244, by decide⟩).2
theorem direct02298_check : direct02298.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨244, by decide⟩

def direct02299 : DirectRecord := (checkedDirect003.get ⟨245, by decide⟩).2
theorem direct02299_check : direct02299.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨245, by decide⟩

def direct02300 : DirectRecord := (checkedDirect003.get ⟨246, by decide⟩).2
theorem direct02300_check : direct02300.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨246, by decide⟩

def direct02303 : DirectRecord := (checkedDirect003.get ⟨247, by decide⟩).2
theorem direct02303_check : direct02303.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨247, by decide⟩

def direct02304 : DirectRecord := (checkedDirect003.get ⟨248, by decide⟩).2
theorem direct02304_check : direct02304.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨248, by decide⟩

def direct02306 : DirectRecord := (checkedDirect003.get ⟨249, by decide⟩).2
theorem direct02306_check : direct02306.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨249, by decide⟩

def direct02307 : DirectRecord := (checkedDirect003.get ⟨250, by decide⟩).2
theorem direct02307_check : direct02307.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨250, by decide⟩

def direct02308 : DirectRecord := (checkedDirect003.get ⟨251, by decide⟩).2
theorem direct02308_check : direct02308.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨251, by decide⟩

def direct02309 : DirectRecord := (checkedDirect003.get ⟨252, by decide⟩).2
theorem direct02309_check : direct02309.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨252, by decide⟩

def direct02311 : DirectRecord := (checkedDirect003.get ⟨253, by decide⟩).2
theorem direct02311_check : direct02311.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨253, by decide⟩

def direct02312 : DirectRecord := (checkedDirect003.get ⟨254, by decide⟩).2
theorem direct02312_check : direct02312.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨254, by decide⟩

def direct02313 : DirectRecord := (checkedDirect003.get ⟨255, by decide⟩).2
theorem direct02313_check : direct02313.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨255, by decide⟩

def direct02314 : DirectRecord := (checkedDirect003.get ⟨256, by decide⟩).2
theorem direct02314_check : direct02314.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨256, by decide⟩

def direct02315 : DirectRecord := (checkedDirect003.get ⟨257, by decide⟩).2
theorem direct02315_check : direct02315.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨257, by decide⟩

def direct02316 : DirectRecord := (checkedDirect003.get ⟨258, by decide⟩).2
theorem direct02316_check : direct02316.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨258, by decide⟩

def direct02318 : DirectRecord := (checkedDirect003.get ⟨259, by decide⟩).2
theorem direct02318_check : direct02318.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨259, by decide⟩

def direct02319 : DirectRecord := (checkedDirect003.get ⟨260, by decide⟩).2
theorem direct02319_check : direct02319.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨260, by decide⟩

def direct02320 : DirectRecord := (checkedDirect003.get ⟨261, by decide⟩).2
theorem direct02320_check : direct02320.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨261, by decide⟩

def direct02321 : DirectRecord := (checkedDirect003.get ⟨262, by decide⟩).2
theorem direct02321_check : direct02321.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨262, by decide⟩

def direct02322 : DirectRecord := (checkedDirect003.get ⟨263, by decide⟩).2
theorem direct02322_check : direct02322.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨263, by decide⟩

def direct02323 : DirectRecord := (checkedDirect003.get ⟨264, by decide⟩).2
theorem direct02323_check : direct02323.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨264, by decide⟩

def direct02324 : DirectRecord := (checkedDirect003.get ⟨265, by decide⟩).2
theorem direct02324_check : direct02324.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨265, by decide⟩

def direct02325 : DirectRecord := (checkedDirect003.get ⟨266, by decide⟩).2
theorem direct02325_check : direct02325.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨266, by decide⟩

def direct02326 : DirectRecord := (checkedDirect003.get ⟨267, by decide⟩).2
theorem direct02326_check : direct02326.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨267, by decide⟩

def direct02327 : DirectRecord := (checkedDirect003.get ⟨268, by decide⟩).2
theorem direct02327_check : direct02327.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨268, by decide⟩

def direct02328 : DirectRecord := (checkedDirect003.get ⟨269, by decide⟩).2
theorem direct02328_check : direct02328.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨269, by decide⟩

def direct02329 : DirectRecord := (checkedDirect003.get ⟨270, by decide⟩).2
theorem direct02329_check : direct02329.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨270, by decide⟩

def direct02330 : DirectRecord := (checkedDirect003.get ⟨271, by decide⟩).2
theorem direct02330_check : direct02330.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨271, by decide⟩

def direct02331 : DirectRecord := (checkedDirect003.get ⟨272, by decide⟩).2
theorem direct02331_check : direct02331.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨272, by decide⟩

def direct02332 : DirectRecord := (checkedDirect003.get ⟨273, by decide⟩).2
theorem direct02332_check : direct02332.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨273, by decide⟩

def direct02334 : DirectRecord := (checkedDirect003.get ⟨274, by decide⟩).2
theorem direct02334_check : direct02334.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨274, by decide⟩

def direct02335 : DirectRecord := (checkedDirect003.get ⟨275, by decide⟩).2
theorem direct02335_check : direct02335.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨275, by decide⟩

def direct02336 : DirectRecord := (checkedDirect003.get ⟨276, by decide⟩).2
theorem direct02336_check : direct02336.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨276, by decide⟩

def direct02337 : DirectRecord := (checkedDirect003.get ⟨277, by decide⟩).2
theorem direct02337_check : direct02337.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨277, by decide⟩

def direct02339 : DirectRecord := (checkedDirect003.get ⟨278, by decide⟩).2
theorem direct02339_check : direct02339.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨278, by decide⟩

def direct02340 : DirectRecord := (checkedDirect003.get ⟨279, by decide⟩).2
theorem direct02340_check : direct02340.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨279, by decide⟩

def direct02341 : DirectRecord := (checkedDirect003.get ⟨280, by decide⟩).2
theorem direct02341_check : direct02341.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨280, by decide⟩

def direct02342 : DirectRecord := (checkedDirect003.get ⟨281, by decide⟩).2
theorem direct02342_check : direct02342.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨281, by decide⟩

def direct02343 : DirectRecord := (checkedDirect003.get ⟨282, by decide⟩).2
theorem direct02343_check : direct02343.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨282, by decide⟩

def direct02344 : DirectRecord := (checkedDirect003.get ⟨283, by decide⟩).2
theorem direct02344_check : direct02344.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨283, by decide⟩

def direct02345 : DirectRecord := (checkedDirect003.get ⟨284, by decide⟩).2
theorem direct02345_check : direct02345.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨284, by decide⟩

def direct02346 : DirectRecord := (checkedDirect003.get ⟨285, by decide⟩).2
theorem direct02346_check : direct02346.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨285, by decide⟩

def direct02347 : DirectRecord := (checkedDirect003.get ⟨286, by decide⟩).2
theorem direct02347_check : direct02347.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨286, by decide⟩

def direct02348 : DirectRecord := (checkedDirect003.get ⟨287, by decide⟩).2
theorem direct02348_check : direct02348.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨287, by decide⟩

def direct02349 : DirectRecord := (checkedDirect003.get ⟨288, by decide⟩).2
theorem direct02349_check : direct02349.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨288, by decide⟩

def direct02350 : DirectRecord := (checkedDirect003.get ⟨289, by decide⟩).2
theorem direct02350_check : direct02350.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨289, by decide⟩

def direct02351 : DirectRecord := (checkedDirect003.get ⟨290, by decide⟩).2
theorem direct02351_check : direct02351.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨290, by decide⟩

def direct02352 : DirectRecord := (checkedDirect003.get ⟨291, by decide⟩).2
theorem direct02352_check : direct02352.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨291, by decide⟩

def direct02354 : DirectRecord := (checkedDirect003.get ⟨292, by decide⟩).2
theorem direct02354_check : direct02354.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨292, by decide⟩

def direct02356 : DirectRecord := (checkedDirect003.get ⟨293, by decide⟩).2
theorem direct02356_check : direct02356.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨293, by decide⟩

def direct02357 : DirectRecord := (checkedDirect003.get ⟨294, by decide⟩).2
theorem direct02357_check : direct02357.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨294, by decide⟩

def direct02358 : DirectRecord := (checkedDirect003.get ⟨295, by decide⟩).2
theorem direct02358_check : direct02358.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨295, by decide⟩

def direct02359 : DirectRecord := (checkedDirect003.get ⟨296, by decide⟩).2
theorem direct02359_check : direct02359.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨296, by decide⟩

def direct02360 : DirectRecord := (checkedDirect003.get ⟨297, by decide⟩).2
theorem direct02360_check : direct02360.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨297, by decide⟩

def direct02361 : DirectRecord := (checkedDirect003.get ⟨298, by decide⟩).2
theorem direct02361_check : direct02361.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨298, by decide⟩

def direct02362 : DirectRecord := (checkedDirect003.get ⟨299, by decide⟩).2
theorem direct02362_check : direct02362.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨299, by decide⟩

def direct02363 : DirectRecord := (checkedDirect003.get ⟨300, by decide⟩).2
theorem direct02363_check : direct02363.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨300, by decide⟩

def direct02365 : DirectRecord := (checkedDirect003.get ⟨301, by decide⟩).2
theorem direct02365_check : direct02365.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨301, by decide⟩

def direct02366 : DirectRecord := (checkedDirect003.get ⟨302, by decide⟩).2
theorem direct02366_check : direct02366.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨302, by decide⟩

def direct02367 : DirectRecord := (checkedDirect003.get ⟨303, by decide⟩).2
theorem direct02367_check : direct02367.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨303, by decide⟩

def direct02368 : DirectRecord := (checkedDirect003.get ⟨304, by decide⟩).2
theorem direct02368_check : direct02368.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨304, by decide⟩

def direct02369 : DirectRecord := (checkedDirect003.get ⟨305, by decide⟩).2
theorem direct02369_check : direct02369.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨305, by decide⟩

def direct02370 : DirectRecord := (checkedDirect003.get ⟨306, by decide⟩).2
theorem direct02370_check : direct02370.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨306, by decide⟩

def direct02371 : DirectRecord := (checkedDirect003.get ⟨307, by decide⟩).2
theorem direct02371_check : direct02371.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨307, by decide⟩

def direct02372 : DirectRecord := (checkedDirect003.get ⟨308, by decide⟩).2
theorem direct02372_check : direct02372.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨308, by decide⟩

def direct02373 : DirectRecord := (checkedDirect003.get ⟨309, by decide⟩).2
theorem direct02373_check : direct02373.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨309, by decide⟩

def direct02374 : DirectRecord := (checkedDirect003.get ⟨310, by decide⟩).2
theorem direct02374_check : direct02374.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨310, by decide⟩

def direct02376 : DirectRecord := (checkedDirect003.get ⟨311, by decide⟩).2
theorem direct02376_check : direct02376.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨311, by decide⟩

def direct02377 : DirectRecord := (checkedDirect003.get ⟨312, by decide⟩).2
theorem direct02377_check : direct02377.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨312, by decide⟩

def direct02379 : DirectRecord := (checkedDirect003.get ⟨313, by decide⟩).2
theorem direct02379_check : direct02379.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨313, by decide⟩

def direct02380 : DirectRecord := (checkedDirect003.get ⟨314, by decide⟩).2
theorem direct02380_check : direct02380.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨314, by decide⟩

def direct02381 : DirectRecord := (checkedDirect003.get ⟨315, by decide⟩).2
theorem direct02381_check : direct02381.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨315, by decide⟩

def direct02382 : DirectRecord := (checkedDirect003.get ⟨316, by decide⟩).2
theorem direct02382_check : direct02382.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨316, by decide⟩

def direct02384 : DirectRecord := (checkedDirect003.get ⟨317, by decide⟩).2
theorem direct02384_check : direct02384.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨317, by decide⟩

def direct02385 : DirectRecord := (checkedDirect003.get ⟨318, by decide⟩).2
theorem direct02385_check : direct02385.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨318, by decide⟩

def direct02386 : DirectRecord := (checkedDirect003.get ⟨319, by decide⟩).2
theorem direct02386_check : direct02386.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨319, by decide⟩

def direct02387 : DirectRecord := (checkedDirect003.get ⟨320, by decide⟩).2
theorem direct02387_check : direct02387.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨320, by decide⟩

def direct02388 : DirectRecord := (checkedDirect003.get ⟨321, by decide⟩).2
theorem direct02388_check : direct02388.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨321, by decide⟩

def direct02389 : DirectRecord := (checkedDirect003.get ⟨322, by decide⟩).2
theorem direct02389_check : direct02389.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨322, by decide⟩

def direct02390 : DirectRecord := (checkedDirect003.get ⟨323, by decide⟩).2
theorem direct02390_check : direct02390.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨323, by decide⟩

def direct02392 : DirectRecord := (checkedDirect003.get ⟨324, by decide⟩).2
theorem direct02392_check : direct02392.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨324, by decide⟩

def direct02393 : DirectRecord := (checkedDirect003.get ⟨325, by decide⟩).2
theorem direct02393_check : direct02393.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨325, by decide⟩

def direct02395 : DirectRecord := (checkedDirect003.get ⟨326, by decide⟩).2
theorem direct02395_check : direct02395.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨326, by decide⟩

def direct02397 : DirectRecord := (checkedDirect003.get ⟨327, by decide⟩).2
theorem direct02397_check : direct02397.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨327, by decide⟩

def direct02398 : DirectRecord := (checkedDirect003.get ⟨328, by decide⟩).2
theorem direct02398_check : direct02398.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨328, by decide⟩

def direct02399 : DirectRecord := (checkedDirect003.get ⟨329, by decide⟩).2
theorem direct02399_check : direct02399.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨329, by decide⟩

def direct02401 : DirectRecord := (checkedDirect003.get ⟨330, by decide⟩).2
theorem direct02401_check : direct02401.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨330, by decide⟩

def direct02402 : DirectRecord := (checkedDirect003.get ⟨331, by decide⟩).2
theorem direct02402_check : direct02402.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨331, by decide⟩

def direct02403 : DirectRecord := (checkedDirect003.get ⟨332, by decide⟩).2
theorem direct02403_check : direct02403.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨332, by decide⟩

def direct02404 : DirectRecord := (checkedDirect003.get ⟨333, by decide⟩).2
theorem direct02404_check : direct02404.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨333, by decide⟩

def direct02405 : DirectRecord := (checkedDirect003.get ⟨334, by decide⟩).2
theorem direct02405_check : direct02405.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨334, by decide⟩

def direct02406 : DirectRecord := (checkedDirect003.get ⟨335, by decide⟩).2
theorem direct02406_check : direct02406.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨335, by decide⟩

def direct02407 : DirectRecord := (checkedDirect003.get ⟨336, by decide⟩).2
theorem direct02407_check : direct02407.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨336, by decide⟩

def direct02408 : DirectRecord := (checkedDirect003.get ⟨337, by decide⟩).2
theorem direct02408_check : direct02408.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨337, by decide⟩

def direct02409 : DirectRecord := (checkedDirect003.get ⟨338, by decide⟩).2
theorem direct02409_check : direct02409.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨338, by decide⟩

def direct02410 : DirectRecord := (checkedDirect003.get ⟨339, by decide⟩).2
theorem direct02410_check : direct02410.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨339, by decide⟩

def direct02411 : DirectRecord := (checkedDirect003.get ⟨340, by decide⟩).2
theorem direct02411_check : direct02411.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨340, by decide⟩

def direct02412 : DirectRecord := (checkedDirect003.get ⟨341, by decide⟩).2
theorem direct02412_check : direct02412.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨341, by decide⟩

def direct02413 : DirectRecord := (checkedDirect003.get ⟨342, by decide⟩).2
theorem direct02413_check : direct02413.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨342, by decide⟩

def direct02414 : DirectRecord := (checkedDirect003.get ⟨343, by decide⟩).2
theorem direct02414_check : direct02414.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨343, by decide⟩

def direct02416 : DirectRecord := (checkedDirect003.get ⟨344, by decide⟩).2
theorem direct02416_check : direct02416.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨344, by decide⟩

def direct02417 : DirectRecord := (checkedDirect003.get ⟨345, by decide⟩).2
theorem direct02417_check : direct02417.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨345, by decide⟩

def direct02419 : DirectRecord := (checkedDirect003.get ⟨346, by decide⟩).2
theorem direct02419_check : direct02419.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨346, by decide⟩

def direct02420 : DirectRecord := (checkedDirect003.get ⟨347, by decide⟩).2
theorem direct02420_check : direct02420.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨347, by decide⟩

def direct02421 : DirectRecord := (checkedDirect003.get ⟨348, by decide⟩).2
theorem direct02421_check : direct02421.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨348, by decide⟩

def direct02422 : DirectRecord := (checkedDirect003.get ⟨349, by decide⟩).2
theorem direct02422_check : direct02422.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨349, by decide⟩

def direct02423 : DirectRecord := (checkedDirect003.get ⟨350, by decide⟩).2
theorem direct02423_check : direct02423.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨350, by decide⟩

def direct02424 : DirectRecord := (checkedDirect003.get ⟨351, by decide⟩).2
theorem direct02424_check : direct02424.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨351, by decide⟩

def direct02425 : DirectRecord := (checkedDirect003.get ⟨352, by decide⟩).2
theorem direct02425_check : direct02425.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨352, by decide⟩

def direct02426 : DirectRecord := (checkedDirect003.get ⟨353, by decide⟩).2
theorem direct02426_check : direct02426.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨353, by decide⟩

def direct02427 : DirectRecord := (checkedDirect003.get ⟨354, by decide⟩).2
theorem direct02427_check : direct02427.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨354, by decide⟩

def direct02428 : DirectRecord := (checkedDirect003.get ⟨355, by decide⟩).2
theorem direct02428_check : direct02428.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨355, by decide⟩

def direct02429 : DirectRecord := (checkedDirect003.get ⟨356, by decide⟩).2
theorem direct02429_check : direct02429.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨356, by decide⟩

def direct02430 : DirectRecord := (checkedDirect003.get ⟨357, by decide⟩).2
theorem direct02430_check : direct02430.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨357, by decide⟩

def direct02431 : DirectRecord := (checkedDirect003.get ⟨358, by decide⟩).2
theorem direct02431_check : direct02431.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨358, by decide⟩

def direct02432 : DirectRecord := (checkedDirect003.get ⟨359, by decide⟩).2
theorem direct02432_check : direct02432.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨359, by decide⟩

def direct02433 : DirectRecord := (checkedDirect003.get ⟨360, by decide⟩).2
theorem direct02433_check : direct02433.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨360, by decide⟩

def direct02434 : DirectRecord := (checkedDirect003.get ⟨361, by decide⟩).2
theorem direct02434_check : direct02434.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨361, by decide⟩

def direct02435 : DirectRecord := (checkedDirect003.get ⟨362, by decide⟩).2
theorem direct02435_check : direct02435.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨362, by decide⟩

def direct02436 : DirectRecord := (checkedDirect003.get ⟨363, by decide⟩).2
theorem direct02436_check : direct02436.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨363, by decide⟩

def direct02438 : DirectRecord := (checkedDirect003.get ⟨364, by decide⟩).2
theorem direct02438_check : direct02438.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨364, by decide⟩

def direct02439 : DirectRecord := (checkedDirect003.get ⟨365, by decide⟩).2
theorem direct02439_check : direct02439.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨365, by decide⟩

def direct02440 : DirectRecord := (checkedDirect003.get ⟨366, by decide⟩).2
theorem direct02440_check : direct02440.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨366, by decide⟩

def direct02441 : DirectRecord := (checkedDirect003.get ⟨367, by decide⟩).2
theorem direct02441_check : direct02441.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨367, by decide⟩

def direct02443 : DirectRecord := (checkedDirect003.get ⟨368, by decide⟩).2
theorem direct02443_check : direct02443.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨368, by decide⟩

def direct02444 : DirectRecord := (checkedDirect003.get ⟨369, by decide⟩).2
theorem direct02444_check : direct02444.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨369, by decide⟩

def direct02445 : DirectRecord := (checkedDirect003.get ⟨370, by decide⟩).2
theorem direct02445_check : direct02445.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨370, by decide⟩

def direct02446 : DirectRecord := (checkedDirect003.get ⟨371, by decide⟩).2
theorem direct02446_check : direct02446.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨371, by decide⟩

def direct02447 : DirectRecord := (checkedDirect003.get ⟨372, by decide⟩).2
theorem direct02447_check : direct02447.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨372, by decide⟩

def direct02448 : DirectRecord := (checkedDirect003.get ⟨373, by decide⟩).2
theorem direct02448_check : direct02448.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨373, by decide⟩

def direct02449 : DirectRecord := (checkedDirect003.get ⟨374, by decide⟩).2
theorem direct02449_check : direct02449.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨374, by decide⟩

def direct02451 : DirectRecord := (checkedDirect003.get ⟨375, by decide⟩).2
theorem direct02451_check : direct02451.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨375, by decide⟩

def direct02452 : DirectRecord := (checkedDirect003.get ⟨376, by decide⟩).2
theorem direct02452_check : direct02452.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨376, by decide⟩

def direct02455 : DirectRecord := (checkedDirect003.get ⟨377, by decide⟩).2
theorem direct02455_check : direct02455.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨377, by decide⟩

def direct02456 : DirectRecord := (checkedDirect003.get ⟨378, by decide⟩).2
theorem direct02456_check : direct02456.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨378, by decide⟩

def direct02457 : DirectRecord := (checkedDirect003.get ⟨379, by decide⟩).2
theorem direct02457_check : direct02457.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨379, by decide⟩

def direct02458 : DirectRecord := (checkedDirect003.get ⟨380, by decide⟩).2
theorem direct02458_check : direct02458.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨380, by decide⟩

def direct02459 : DirectRecord := (checkedDirect003.get ⟨381, by decide⟩).2
theorem direct02459_check : direct02459.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨381, by decide⟩

def direct02460 : DirectRecord := (checkedDirect003.get ⟨382, by decide⟩).2
theorem direct02460_check : direct02460.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨382, by decide⟩

def direct02461 : DirectRecord := (checkedDirect003.get ⟨383, by decide⟩).2
theorem direct02461_check : direct02461.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨383, by decide⟩

def direct02462 : DirectRecord := (checkedDirect003.get ⟨384, by decide⟩).2
theorem direct02462_check : direct02462.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨384, by decide⟩

def direct02464 : DirectRecord := (checkedDirect003.get ⟨385, by decide⟩).2
theorem direct02464_check : direct02464.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨385, by decide⟩

def direct02465 : DirectRecord := (checkedDirect003.get ⟨386, by decide⟩).2
theorem direct02465_check : direct02465.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨386, by decide⟩

def direct02466 : DirectRecord := (checkedDirect003.get ⟨387, by decide⟩).2
theorem direct02466_check : direct02466.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨387, by decide⟩

def direct02467 : DirectRecord := (checkedDirect003.get ⟨388, by decide⟩).2
theorem direct02467_check : direct02467.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨388, by decide⟩

def direct02468 : DirectRecord := (checkedDirect003.get ⟨389, by decide⟩).2
theorem direct02468_check : direct02468.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨389, by decide⟩

def direct02470 : DirectRecord := (checkedDirect003.get ⟨390, by decide⟩).2
theorem direct02470_check : direct02470.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨390, by decide⟩

def direct02471 : DirectRecord := (checkedDirect003.get ⟨391, by decide⟩).2
theorem direct02471_check : direct02471.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨391, by decide⟩

def direct02472 : DirectRecord := (checkedDirect003.get ⟨392, by decide⟩).2
theorem direct02472_check : direct02472.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨392, by decide⟩

def direct02473 : DirectRecord := (checkedDirect003.get ⟨393, by decide⟩).2
theorem direct02473_check : direct02473.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨393, by decide⟩

def direct02474 : DirectRecord := (checkedDirect003.get ⟨394, by decide⟩).2
theorem direct02474_check : direct02474.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨394, by decide⟩

def direct02475 : DirectRecord := (checkedDirect003.get ⟨395, by decide⟩).2
theorem direct02475_check : direct02475.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨395, by decide⟩

def direct02476 : DirectRecord := (checkedDirect003.get ⟨396, by decide⟩).2
theorem direct02476_check : direct02476.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨396, by decide⟩

def direct02477 : DirectRecord := (checkedDirect003.get ⟨397, by decide⟩).2
theorem direct02477_check : direct02477.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨397, by decide⟩

def direct02479 : DirectRecord := (checkedDirect003.get ⟨398, by decide⟩).2
theorem direct02479_check : direct02479.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨398, by decide⟩

def direct02480 : DirectRecord := (checkedDirect003.get ⟨399, by decide⟩).2
theorem direct02480_check : direct02480.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨399, by decide⟩

def direct02482 : DirectRecord := (checkedDirect003.get ⟨400, by decide⟩).2
theorem direct02482_check : direct02482.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨400, by decide⟩

def direct02483 : DirectRecord := (checkedDirect003.get ⟨401, by decide⟩).2
theorem direct02483_check : direct02483.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨401, by decide⟩

def direct02484 : DirectRecord := (checkedDirect003.get ⟨402, by decide⟩).2
theorem direct02484_check : direct02484.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨402, by decide⟩

def direct02485 : DirectRecord := (checkedDirect003.get ⟨403, by decide⟩).2
theorem direct02485_check : direct02485.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨403, by decide⟩

def direct02486 : DirectRecord := (checkedDirect003.get ⟨404, by decide⟩).2
theorem direct02486_check : direct02486.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨404, by decide⟩

def direct02487 : DirectRecord := (checkedDirect003.get ⟨405, by decide⟩).2
theorem direct02487_check : direct02487.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨405, by decide⟩

def direct02488 : DirectRecord := (checkedDirect003.get ⟨406, by decide⟩).2
theorem direct02488_check : direct02488.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨406, by decide⟩

def direct02489 : DirectRecord := (checkedDirect003.get ⟨407, by decide⟩).2
theorem direct02489_check : direct02489.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨407, by decide⟩

def direct02490 : DirectRecord := (checkedDirect003.get ⟨408, by decide⟩).2
theorem direct02490_check : direct02490.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨408, by decide⟩

def direct02491 : DirectRecord := (checkedDirect003.get ⟨409, by decide⟩).2
theorem direct02491_check : direct02491.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨409, by decide⟩

def direct02492 : DirectRecord := (checkedDirect003.get ⟨410, by decide⟩).2
theorem direct02492_check : direct02492.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨410, by decide⟩

def direct02493 : DirectRecord := (checkedDirect003.get ⟨411, by decide⟩).2
theorem direct02493_check : direct02493.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨411, by decide⟩

def direct02494 : DirectRecord := (checkedDirect003.get ⟨412, by decide⟩).2
theorem direct02494_check : direct02494.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨412, by decide⟩

def direct02495 : DirectRecord := (checkedDirect003.get ⟨413, by decide⟩).2
theorem direct02495_check : direct02495.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨413, by decide⟩

def direct02496 : DirectRecord := (checkedDirect003.get ⟨414, by decide⟩).2
theorem direct02496_check : direct02496.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨414, by decide⟩

def direct02497 : DirectRecord := (checkedDirect003.get ⟨415, by decide⟩).2
theorem direct02497_check : direct02497.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨415, by decide⟩

def direct02498 : DirectRecord := (checkedDirect003.get ⟨416, by decide⟩).2
theorem direct02498_check : direct02498.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨416, by decide⟩

def direct02499 : DirectRecord := (checkedDirect003.get ⟨417, by decide⟩).2
theorem direct02499_check : direct02499.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨417, by decide⟩

def direct02500 : DirectRecord := (checkedDirect003.get ⟨418, by decide⟩).2
theorem direct02500_check : direct02500.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨418, by decide⟩

def direct02501 : DirectRecord := (checkedDirect003.get ⟨419, by decide⟩).2
theorem direct02501_check : direct02501.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨419, by decide⟩

def direct02503 : DirectRecord := (checkedDirect003.get ⟨420, by decide⟩).2
theorem direct02503_check : direct02503.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨420, by decide⟩

def direct02504 : DirectRecord := (checkedDirect003.get ⟨421, by decide⟩).2
theorem direct02504_check : direct02504.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨421, by decide⟩

def direct02505 : DirectRecord := (checkedDirect003.get ⟨422, by decide⟩).2
theorem direct02505_check : direct02505.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨422, by decide⟩

def direct02506 : DirectRecord := (checkedDirect003.get ⟨423, by decide⟩).2
theorem direct02506_check : direct02506.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨423, by decide⟩

def direct02507 : DirectRecord := (checkedDirect003.get ⟨424, by decide⟩).2
theorem direct02507_check : direct02507.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨424, by decide⟩

def direct02508 : DirectRecord := (checkedDirect003.get ⟨425, by decide⟩).2
theorem direct02508_check : direct02508.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨425, by decide⟩

def direct02509 : DirectRecord := (checkedDirect003.get ⟨426, by decide⟩).2
theorem direct02509_check : direct02509.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨426, by decide⟩

def direct02511 : DirectRecord := (checkedDirect003.get ⟨427, by decide⟩).2
theorem direct02511_check : direct02511.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨427, by decide⟩

def direct02513 : DirectRecord := (checkedDirect003.get ⟨428, by decide⟩).2
theorem direct02513_check : direct02513.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨428, by decide⟩

def direct02514 : DirectRecord := (checkedDirect003.get ⟨429, by decide⟩).2
theorem direct02514_check : direct02514.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨429, by decide⟩

def direct02515 : DirectRecord := (checkedDirect003.get ⟨430, by decide⟩).2
theorem direct02515_check : direct02515.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨430, by decide⟩

def direct02516 : DirectRecord := (checkedDirect003.get ⟨431, by decide⟩).2
theorem direct02516_check : direct02516.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨431, by decide⟩

def direct02517 : DirectRecord := (checkedDirect003.get ⟨432, by decide⟩).2
theorem direct02517_check : direct02517.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨432, by decide⟩

def direct02518 : DirectRecord := (checkedDirect003.get ⟨433, by decide⟩).2
theorem direct02518_check : direct02518.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨433, by decide⟩

def direct02519 : DirectRecord := (checkedDirect003.get ⟨434, by decide⟩).2
theorem direct02519_check : direct02519.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨434, by decide⟩

def direct02520 : DirectRecord := (checkedDirect003.get ⟨435, by decide⟩).2
theorem direct02520_check : direct02520.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨435, by decide⟩

def direct02521 : DirectRecord := (checkedDirect003.get ⟨436, by decide⟩).2
theorem direct02521_check : direct02521.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨436, by decide⟩

def direct02522 : DirectRecord := (checkedDirect003.get ⟨437, by decide⟩).2
theorem direct02522_check : direct02522.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨437, by decide⟩

def direct02523 : DirectRecord := (checkedDirect003.get ⟨438, by decide⟩).2
theorem direct02523_check : direct02523.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨438, by decide⟩

def direct02524 : DirectRecord := (checkedDirect003.get ⟨439, by decide⟩).2
theorem direct02524_check : direct02524.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨439, by decide⟩

def direct02525 : DirectRecord := (checkedDirect003.get ⟨440, by decide⟩).2
theorem direct02525_check : direct02525.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨440, by decide⟩

def direct02526 : DirectRecord := (checkedDirect003.get ⟨441, by decide⟩).2
theorem direct02526_check : direct02526.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨441, by decide⟩

def direct02527 : DirectRecord := (checkedDirect003.get ⟨442, by decide⟩).2
theorem direct02527_check : direct02527.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨442, by decide⟩

def direct02528 : DirectRecord := (checkedDirect003.get ⟨443, by decide⟩).2
theorem direct02528_check : direct02528.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨443, by decide⟩

def direct02529 : DirectRecord := (checkedDirect003.get ⟨444, by decide⟩).2
theorem direct02529_check : direct02529.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨444, by decide⟩

def direct02530 : DirectRecord := (checkedDirect003.get ⟨445, by decide⟩).2
theorem direct02530_check : direct02530.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨445, by decide⟩

def direct02531 : DirectRecord := (checkedDirect003.get ⟨446, by decide⟩).2
theorem direct02531_check : direct02531.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨446, by decide⟩

def direct02532 : DirectRecord := (checkedDirect003.get ⟨447, by decide⟩).2
theorem direct02532_check : direct02532.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨447, by decide⟩

def direct02533 : DirectRecord := (checkedDirect003.get ⟨448, by decide⟩).2
theorem direct02533_check : direct02533.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨448, by decide⟩

def direct02534 : DirectRecord := (checkedDirect003.get ⟨449, by decide⟩).2
theorem direct02534_check : direct02534.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨449, by decide⟩

def direct02535 : DirectRecord := (checkedDirect003.get ⟨450, by decide⟩).2
theorem direct02535_check : direct02535.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨450, by decide⟩

def direct02536 : DirectRecord := (checkedDirect003.get ⟨451, by decide⟩).2
theorem direct02536_check : direct02536.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨451, by decide⟩

def direct02537 : DirectRecord := (checkedDirect003.get ⟨452, by decide⟩).2
theorem direct02537_check : direct02537.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨452, by decide⟩

def direct02538 : DirectRecord := (checkedDirect003.get ⟨453, by decide⟩).2
theorem direct02538_check : direct02538.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨453, by decide⟩

def direct02539 : DirectRecord := (checkedDirect003.get ⟨454, by decide⟩).2
theorem direct02539_check : direct02539.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨454, by decide⟩

def direct02543 : DirectRecord := (checkedDirect003.get ⟨455, by decide⟩).2
theorem direct02543_check : direct02543.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨455, by decide⟩

def direct02544 : DirectRecord := (checkedDirect003.get ⟨456, by decide⟩).2
theorem direct02544_check : direct02544.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨456, by decide⟩

def direct02545 : DirectRecord := (checkedDirect003.get ⟨457, by decide⟩).2
theorem direct02545_check : direct02545.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨457, by decide⟩

def direct02546 : DirectRecord := (checkedDirect003.get ⟨458, by decide⟩).2
theorem direct02546_check : direct02546.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨458, by decide⟩

def direct02547 : DirectRecord := (checkedDirect003.get ⟨459, by decide⟩).2
theorem direct02547_check : direct02547.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨459, by decide⟩

def direct02548 : DirectRecord := (checkedDirect003.get ⟨460, by decide⟩).2
theorem direct02548_check : direct02548.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨460, by decide⟩

def direct02550 : DirectRecord := (checkedDirect003.get ⟨461, by decide⟩).2
theorem direct02550_check : direct02550.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨461, by decide⟩

def direct02551 : DirectRecord := (checkedDirect003.get ⟨462, by decide⟩).2
theorem direct02551_check : direct02551.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨462, by decide⟩

def direct02552 : DirectRecord := (checkedDirect003.get ⟨463, by decide⟩).2
theorem direct02552_check : direct02552.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨463, by decide⟩

def direct02553 : DirectRecord := (checkedDirect003.get ⟨464, by decide⟩).2
theorem direct02553_check : direct02553.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨464, by decide⟩

def direct02554 : DirectRecord := (checkedDirect003.get ⟨465, by decide⟩).2
theorem direct02554_check : direct02554.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨465, by decide⟩

def direct02555 : DirectRecord := (checkedDirect003.get ⟨466, by decide⟩).2
theorem direct02555_check : direct02555.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨466, by decide⟩

def direct02557 : DirectRecord := (checkedDirect003.get ⟨467, by decide⟩).2
theorem direct02557_check : direct02557.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨467, by decide⟩

def direct02558 : DirectRecord := (checkedDirect003.get ⟨468, by decide⟩).2
theorem direct02558_check : direct02558.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨468, by decide⟩

def direct02560 : DirectRecord := (checkedDirect003.get ⟨469, by decide⟩).2
theorem direct02560_check : direct02560.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨469, by decide⟩

def direct02561 : DirectRecord := (checkedDirect003.get ⟨470, by decide⟩).2
theorem direct02561_check : direct02561.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨470, by decide⟩

def direct02562 : DirectRecord := (checkedDirect003.get ⟨471, by decide⟩).2
theorem direct02562_check : direct02562.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨471, by decide⟩

def direct02563 : DirectRecord := (checkedDirect003.get ⟨472, by decide⟩).2
theorem direct02563_check : direct02563.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨472, by decide⟩

def direct02565 : DirectRecord := (checkedDirect003.get ⟨473, by decide⟩).2
theorem direct02565_check : direct02565.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨473, by decide⟩

def direct02566 : DirectRecord := (checkedDirect003.get ⟨474, by decide⟩).2
theorem direct02566_check : direct02566.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨474, by decide⟩

def direct02567 : DirectRecord := (checkedDirect003.get ⟨475, by decide⟩).2
theorem direct02567_check : direct02567.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨475, by decide⟩

def direct02568 : DirectRecord := (checkedDirect003.get ⟨476, by decide⟩).2
theorem direct02568_check : direct02568.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨476, by decide⟩

def direct02569 : DirectRecord := (checkedDirect003.get ⟨477, by decide⟩).2
theorem direct02569_check : direct02569.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨477, by decide⟩

def direct02570 : DirectRecord := (checkedDirect003.get ⟨478, by decide⟩).2
theorem direct02570_check : direct02570.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨478, by decide⟩

def direct02571 : DirectRecord := (checkedDirect003.get ⟨479, by decide⟩).2
theorem direct02571_check : direct02571.check = true := DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.get_check checkedDirect003 ⟨479, by decide⟩

end DiskCovering.N18.Lower.Residual.DataDirect.Forest.Data
