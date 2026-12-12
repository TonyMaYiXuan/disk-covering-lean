module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block001
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload:=⟨4801, String.intercalate "" [
    "2;0^:xdtV]viAXn0h]Lm4vJdm1p$hb4,O3qLl+hiV1q.6!%&EV3N,k[d$2lQoZLB#2;1Pmx*&~@NT9x,h/7%b-W#(UXV#zC5s(y%10VX02#O:4ibxCC0H)14",
    "-c~0qAsIIJW[;_kE+9KCBPn4Qv5^W!]*qd_6tIq00Q(Y:6c=Vh5)#xl@,qZ671x*#lNZU7ds8)&tBo$)3Cd*##I#z9T~vNmQ8[?w.?lWJxmK2;prwSotktNb",
    "9-VAf3X^~52nz?EZm^Tch/ie9A^M7d0s[VPrE6.J$q32rfh,6Mq[)4yAb[_6!n&]?QiRf~1@C2uLvmsuGQfa:PG#$j362TMN(g]70s-yS4lH[BFexZ,EC:iH",
    "Bb:Qb3?e%VJJ5n&oZL4JAwF2h]s^zyxJQZ$li:-Q3O2kPWCPiLbmAdCuI1rc&3#WT/Iq2L-IFrYe4Z(i$K*IdXs+D3K2akXRQqlroixju[8,hNqbAsd$@wvL",
    "3Gqt#BG(KN+PA3R5T88!-d2mq(77gVpq!hvK-v9&O-8@*h)fxe?8U=;%&?J_UdoCJ#.Z=]P;eYNS%mpKh7oMMFkwDN#uMNG*eJOu:oA[jwW@TZI;N_;8JlYv",
    "0fPzht1zDcLsc$GFeoR.EW&&Mn0B_.9yIvmf5x(2uQ^A2d@sJ]7uzyI-sy?C+KIvwZJIoMK3iqA8[/UPmydfC6X!!SpTsA?CE&w&g!vWuA&G[CqxAv%xP.wO",
    "WGP[%lh=hvl9Cixh4/sUb#r3bF)2lex+ERBe4xItoRpPY11!;)]-/8r[3lw8BgYtt89]yrB7Ryl&ezuN)&~.T6vSK&8e_NKpXE(^7GXY7Ib:PA3:Z(5v4r:l",
    "KH)B+gA6CftipT%PMW!~OE8_$S-8zx1[H;2fWmwL/qJDl8%x2815b[-y$B[Z&BJXcC*@ri3,/2o=Wx^[A6(%HcMLOZK3](2t/LQ.R&8;dC+4&.UOWuYv(yLc",
    "-uGd7Yo%3wh@7JvL;@AO=GnrFRu@jY-uGU+FPk1o#evtTa~Xsu&67_^]Of0u?!)=xYNp-^eo/Elzpl(eEy75ksuvMI*Qe(z&lJ6NWI-b)v!!2MHPBCv&=I/8",
    "0~9-t);q#Xq:Wmsf#]!+,S*b-/Hb~?3G!70+TUW4ZDs]4AwD~S#Vf!*MQE$pOAwzPY5k1AMq~1p!V_~K/k+VNoa//KF$wZFUy-u6mGJXWsr!ge0PaXMEC*7v",
    "MFtR[dH(M6O1.$5k.Q79P=hEpOjZ8($z^^P,B4d)P)tVTi_utsSpLJKM8z8Y5~wd@Ih6n+=P#p8y^l]hF.Rg?#KL=hiF:TTj7%rTgBP0p2r$BYd.,YREW&&M",
    "SCY4&Y%rfB0_1d2p+5ixp]=gq%qPhrm&/6-BTtS:yoF[s&BJBhC*?yQFN!B*!l?GP!YV]3QD2Y%PndmBCY)G?3m?IO3G-T^G2%;&BIQ_XLVS)vhXy0qS@**u",
    "+(LZ5u,vP-!OJ+QF$wZGZX:(,X*#v2DG-9],Ty~_l$Y1&W#SX#qC5Q@B.Sg?$r~spNw8)/Jj9RxYY0pbFUvC$%JTlGzwN^NW$)xl=x~Te#Sl,^X(p?9is(.r",
    "HvVf[9J2_XpXX_*i7di/A@my90BkUyTDlYPl#gQNc.9sP1g=AXqH_QR*o66N$bM*U=%pGQfK2bhnM~Tqb-Lq?5&J$5[Pa%do+HSF1qSwe-#[oG#;ZnO$AfS^",
    "[9g?$SIW4A,D!dr=[j_g.7#0E;KiV$e4#]Ic[8?!xK,=hn5p?:N&-w]s1N+RP6:1ja@lX]FUxXNCn@4n$iulP06Uq~BwQgaNE#@8:_3Kx@5(W1H;D$wBFHSX",
    "PW&*RBDnCaFrOs!Qm)gB%qPi&!0Ux#x*hULz4FimEW&(:,.Gm5M/+luqL[:CJT&-^tLTKD9Pl&_AwFM5PFqeA7WkmQ[w*WWvkKib?0jp1q9HyWYXkmi@WZ74",
    "hlD4_:CG_?5WsG%tl1EsX_bvbK!Zx=He5n]KEg$:5CKT1K#:rieWzK&%*l+cUq,^y4DNvw5gD4iH,,;O/#3:I=$$lIz&&vZQJVTzkOK&?,:9IRoiIPm!pE0Y",
    "(nP]2.x%GFg!tv@U^l$g7*CJdg!ljqC26QxVLnD430*B#m[];/7S*q~S%moZ*mZasd^?IJk*?Bqo,+yY.5F5x00xE/0BB)8$Ht!+5BAernFluv1d#8T[6w?h",
    "h)/?G;1W3Ne4^-)Ghi%2OR/Z$K7L6R/Rh(cZtL9rJ~g&!qHC,nu%PZkpDp(?EWsBLHU8u^=vn_]I,D?Hw5=E]pC)t?vxqJbn[;vV$-pa6LAB(D4Pv;6B5+[B",
    "Cjk)fn)C!B$Kt-r=rd@.%Jucc$R)eTziX=@pNNCLmJ_tZ6XYe/1*L6fg!vckPk-kq)+;o$6XY-5z5oV:Te_xSd~zZW1O*[)gtD0id@sH)FTrj;#3Z@;?&Uhg",
    "1-L1f=)lj^(n7Hb5fQ_5?Ru1nmO.eOY6JL~3Gt3UTN9RHDasr2aS8H)OH(8::NJpUrVyVcDLGy.C*uojG~o&Inv*%[A7c).caadER?JA#oE1Uc0J@5nn.&ry",
    "#3l.IyiD[mDBqu(69_J~Ji5O!4KF3pi]%9Q,FlEJVLm]i6W^3f=ok1CVLm.D9M/.K1]34zVLku~6W].aeRNPJVLm=fpBN9IZ4JnVG2kyB?I53p+b6LJC=.VB",
    "C&K_6WPK_y72Gh/g!zDKGVS_wnzWdl5T70#hHXNz3YLts!V~4;)hfug)zGJeR_h~aH7U(H=SS(;h9N#0+alLmWHDNm(3nDeS.^%4J~Kk)JsEr.0.)%Qf?t^r",
    "#[G4lrF2G&guw/j#kv(p7TG.-W8#!qIkH-fv2m_?pAB~It+I.SC&:LQd-kUvSJK$R6XUFP.fntiFrOK@U4.*IVTAb47*BvWg!ljqPk/iC@yAxSS~CfRd~Y^d",
    "=b51g9ilbaDjm*lzv&=Aa#B!V/Lk/S=t*ki0NSg+!]G@=y*1AkUX7@^3E4:jKWi_6VkE[BuVq99R$r4*YU.ZIQbIDZ@l%HVYgJVR14N[[MX;&DJD08F:Lw*G",
    "?)Hy#?-/~%EkxwRKN][+E.:Q8nDY:yg+ADs?29l,wqJ1*]v5/,3dYpysE*1;YYy21?29-wv1h]xr]R0[pkY2b1]2?4L%sk5s9Ko$Nme~=Se9Wvk=T5c[30Cy",
    "9F0R(tIS59j1Tu+n]X#I$Pb85,iNyP]6C2rEqnydC&^:oWJ)oFq?OVPgeT5O;~rlfW#biRzTy++PWa[kd9Yl_6o?lbYuID-=s,@5/OJMUm4z~k6XsQBgR3qg",
    ":eLt9A_8fj@oQnqEl-RVg~Z3rp7cwE]9;71?AM&S]nl1w[Bc^R=4?$~RD7U#K1(F/ThSI@Pm(M?@yG7AicjH$?%$xz[2?slfEYytO9hxu.g/WY00xE/&j!Q3",
    "4@/B*/-q.j!3pxU+H7$bQ6Iq2Pn%+zM,e]/meQ=z6XfejSxF+^E(T@TBPrTu%!#=r,g~svBmuK7!iFUzXqb;QWL4R4*pJ12h=X&LWx14)1sI;^lMt9AR?9Kq",
    "brK7JVQ~_kGVhGG:gZNdP]I=BSKm_*PVs$xllWmi(RhpEF)=YP*aZE5X/]L5vkCG=x;/jUtipVr+:W,Dd?Gsuf3tO7Upcs7d@sKB7wHB--g/fJG$F(j?Hp;&",
    "-vqgw&[qxy?H]VZaS)$Be,0xGWL(Wa:#iX@t:MC1E5Vitiy],@UE;_(DSa066XFx&SZ=[w5IaV)3=-F$@?uqI$aX4+@C.tGSmSpSpO_4phI-#myWv0xj3G/i",
    "zp=,/BTbl~3TY6ZQJ!XfPmqAs@y7!0Z#G:7K1iyCSu9pzPmuVVmaKjl*g-t1QW#H/!G!n#u%Cbcq;2=ExN.M^e5%hm;reC60iLy8]ve+e)te=(g!vPwjgP:v",
    "lv//V2v3^t;;)HAj=OCp-uGY1dRcUaFE7TYgeS/N]sXCPCQ.7nrin/k]VjKkT=mtv7-.7#iOEQXUNaT02:e(4gux8YSaGnhrFcN!B7R4[#gl6-%Q05?3GzSl",
    "VB+=SYU/f~!hDuQ/Cxid=2_%c7$=TZVLku=!d;(om[]?BomW=2W)tMOUsd9Lfv3kbUV;V;/Ha#96Y[;;UlF&$b5UOj2v3/G+:/Xdx+S&TFogM^yYY&;1**q/",
    "Tta,kzZ9!bt@8UsaD=3ge713IPVxm_@v^4)QJ!0DPnKqOCK,*0l7RdLV0/+wri~!Phwv31B[5=4q&a&k=4Kmz#P9%:DaXPTR43?L6XY*x$jbM?z=:=l1pR+6",
    "G+AE_N(t_)FrNS[b*wWh3=6A;g!_.bTCv_*H2C4Wya!&E+&8L/K4ZX~9U(p-@$mwU6DRQhz-w5dArPM=@=3A6m7+fpY#_~DewyPlVmhTjWv(GUt.zdq#c.Xq",
    "X~GlZZvA5=+tW*vGT]mF6^?-Jls6jT@M&1?yOTEOmX=rqxF-qnsRY&KwMM8fSViB%MsmgPyRrR9aUNnc%J$3C/w5#52v3hK,mJ[*@?s0W3=68lMEt^Q3b]8e",
    "FrOtA7OoL%%qPhy;+YvPvkCGcY0A~+V8VQj%qPGA3afO&HXZUq;%1B3JP+W@PnY-,w(:NHEO&cxC&sB5Hz#JqR~qVjPl?a#^DV8!t50gc3G$WnD^CL5FCiPj",
    "C&T3rTK:(%&)#rLd@4S-d:Ujz;My3$AwC++4MQAEMAyz*!V_~Z(ZkB;w9KpKsGOLT)!DW&8_;RoOo*Hg,6UJ8M$vc~E+f7oNgCJsWNWc~5ee_1YLqm8=7n!p",
    "EW&)gy0Ed]aWJ1D2!N~P+OrArhx%g4!q~!m.6p(pzH!DApBKAgHD4^-g!sz0c8Z@jVqrc57/-(:C1w,kH7RxE?zo.1]M~]+=aEyo!3px*-3#tUQ6K-4PoBde",
    "(e%d%RlXZ]g!wXHlUMk,lK/8/LVTGt0%p#*m2$V.AwD+nXKYz~uUPfBh).NEEXK,?RA*2h5e[gO4XXP9$(k2A3gRaOWmma.lUgoR[6wqT7n;sMlJ#TMOtqAg",
    "Z43wh?T[fMd+YNFT&=.GPm+?2Ry_o;JLEVOMb1TZg!wAVPk-fT@y7zTZ,,fg=yO5#x*b4iDwzfahkOaAlpB5g6XH6ltFL(;V!;21LVS-fDqV_jv23lPAwF*X",
    ";&Ah*1#v=ut^2~E,P&bW(%K=O;coXV1NJVN=rEM[WCr00nyC5iLVS.e1GZ?^GFs^N2v3y^.nZR((FNz-xP.w1$/RQUz_qylPvI0]Ae[Fe99/rUgDw$2uE^vf",
    "]t&VY/%Nn#[4I)ZW8sAOJ?)sV7P@Kg6XVx,R/oViFrOVdcx&.z6AAJQ&rZ7Sh%lcYBTtL~]A)idEcyQNx,G8c1SiciLVPPYC&IIUd=D=?EQ$O/B@Ogevj@Vo",
    "6/IC/piE$)hbAJj8%+X%G5ksxz@idU*k8maOPGej3GvC$m_Ben6W~~/3=ML:frR(~(4T,7YS%FpY)^B-p#-51xNVVle7S_:eb6L/8vL0,UicwC^68DlkWZIX",
    "Ho3A$?LA8gZ)o8O[l$RtLVT8s2QBE@1+qlq1o/FT6XWi*EM[cc4bc#vnC~8/GSTF)ws#PpbFt^wPZX(N+%h7Jp4:MkHBr%Z3U(vDg8c~Td]4BRhuT.2E[+tX",
    ":-E/0,uQ;U$#=gu30cL2pIL.YORC*.3YK9$km,zB01OyU1VM!OQyP3/yV_6]7r.g--%b~!V.]pNfXK:N[C,9=K/b&723bnT2v3hsRI5f~Xi~Z(fI=tJ1Si6Q",
    "LVPGKFdzy1#3#Uj5ds7sphA2I#3#alCISgx^1:5zk5+WR2%n8/g!oWs0_5l^qG3J&yIIyU[i2wZ7,2pGh7-gGVLk*1KjN79J?%v;7y#H^Alb&BZ[L/yzFj%E",
    "I*G*mMw[12iwdpKbBG[*MX*1=C.hYC!J:i!*G/t~ctKf6/te^a,1D0-u~Bhh(IF8K![6miNi6fLL;@LAhFsprgkMnKR^rp$8:MWp%kD0_)x--qnpX/EF-cg&",
    "77(8wk6?Y^%9E6/P)bB6RlTbR.MbHUaE9X,wao-==0,nBEf7!F)[GaPG%%ke!wK*JugcV)=;NW_00jdHtBWw7$#G:a01XT$w2g%P2mVr9?y8XFQbZ=uy?[y7",
    "OBfabmm(A6T-M.Dk#e0.3+.Rs-bO;vkzryJFV[%/3KRqQ;IaWA%R+AY3GmLW*Tmkj9WPzPB@uD[)E4+@n5q,=%83f6oWI3htWDdtDT5%l,.q^AQq%^A!V~0#",
    ";OECn[!xj@W]8CN!JP.dEvUe^@*W30zUi4S$q1@/II][xgSg7TRYbyk$Q19dLUPO_=+/E00L/-s35+nGpTi08%I?qNLVSPoBzL%v4dMprnHR=5ij9a*L428J",
    "J^P+r8zurFteJ$(C(c3I]_7JE+SE=0LVQ*Ine:IkNUcRN1Sib?LLwskO+K,*%Qj8;h:ORuFT,BS$$bA0Fzm%8PUCQe/A*gwe0E-S+QV2vD6PM7oS3hXc*rnl",
    "iBR9siQ?f14Ca$,!n!V,pq!nUT*z8zj8I:Ym[]yZsuqfs1]363VLku=6W^0GJ?%v,T,26fPm,lh@yU;xfD$2uAtjhk.SUI9fCB~,y~t@t!2evs)pT/6SlER5",
    "7ygf;-vBjZv!EgqevyzBK6JpnAK*SAd^4Jq2v3RcpeIS2bQO@kNQC*UyY1:Fb:hmU#6o-tZu$,ER+3xp3y4pjJ=c0alPPnb1R*]xLVosAK0$-b1mfHwKmk#n",
    "V2GcRFL8Fv3):]FWXpsm$Xx3HF:h6+dRVxvSM!*--=MCanPqf4[4WGXWm8#%K13;9)[;.aC*#dHegFd$*CB&K6XWe1egFoBPhG~xI9=BMUB4XM6M!K-0&xL&",
    "?-V)Hq,#nB&2$-8@$SDB9edZoLLw95A(DTgT]WeAUC^j4Z[C;h-Xtu0)R2sm#q,D:Of-ass~P@WWoBI7[XBhf5SSo@W2uW;egIh;+lfDrb~@a9M#Y/caD=2=",
    "+*:!qDRFi)JR[nIpYbhglUKA=$=@=!pqpA^AtTbT02rX3va.:Bg^K;Wf,J&(CZqhk02nZz2Ez&Pi!h%6ek,oV6bvWHvWI*CjXp37yve)0%@C8U6X$#R3,(DQ",
    "=W.[yI1OP5F3CnFPt5T.[oTI(LVQtNiA]AF63YbfVF~j9m.-UE1=6B82oRqo$w.hn/MKh3hxPCtBPbm)/-eDVG&]Mn!hq^SE:FS~fL8V~=v~TqZhT/0in]kG",
    "MEtKY5CwGj5VD5-+(i7T?WQy%phdy@0)2j.TKoV_!hC^kC%~&fd-uH[z=HGp0p/)A0RX4"
  ]⟩
def rows:=parse packet
set_option maxRecDepth 100000 in
theorem valid : rows.length=30 ∧ rows.all good=true:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block001
