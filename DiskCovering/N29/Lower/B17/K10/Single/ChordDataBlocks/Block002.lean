module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block002
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload:=⟨4801, String.intercalate "" [
    "2;0^:xeO)2viAXn:]]mmwx.Gt0h]LmsR5M6f$IUHhdlBEj[soN4GIMT6%h](Lo,Adc!E$w[$NrOB+mHMTb%=[UVg!v2a!aeuI6lLv-m&Ff_)W;B8wVL13ZVD",
    ".gidHX8[/yHS_wtYAh5B(PUq;J2B]5DU?!y*Qoz0BL@M3s8cF.@iA&LuCBSIQ!K4xW+.$xOZJWoS8[L&dD&:Dqk=-0M;&NJ%EeO8Vrciuggj,sa.NlA)Wnr#",
    "K5.=q1#+O4lt5a[dy(=Jf~**]InK*PUWf,be&[qbxKSt-Rp5a=RB61/0@jMiJS(CFkx,gd05Qcfe5g^;uE7F.sMa/~p$4f;)awC2OZ(!h3K44+xXZ8.SiRde",
    "K%pkN4:zEJu2fE0pirA&CESsKO9l83fTRjGD$p#HKGFbSKAFF=/Cis@?C~1_q6m/*EEnne6Xju&#aEO.[1Jl!LVRB0BnRNUGP1Z6-^NcS(T+0vSd..FO$bkq",
    "QIH;r@0$sP8j6K7C%F99tBEWexnikM]e$^uaq_gDHI.5m)s.~Yk%8.WEfos[oXT,KT,ExrC(N]@N4naC*S@rP3G*!_w.y3NRpWsEF$wW+7xc/XDzEQ,CKKjb",
    "(]scUg9,5pFrNScm!4%I7*B^krE9gL355CX5Ty0qV8VPyOeeqq,v]4#h7-mtVLkvzgguvnFrN^OPqY9S.nr)s8/ZuU&hufO5.A2vLC&Ap3G*Sbby5*wCH-ae",
    "LVVc1i1]vLKD4!^2v387YqFFV[Dtro5T7sCggTYEI6IOwFogN7X.QkV=kgTcs#GdLPhTIX:a$-&2%H7J?/y*$8qok_MN+xcy=?iC[3;1O.DsIiS=1#/@ix0$",
    "@=vx]K.t//a*5A+.9EWZ(28Oc8z6R#-rEM@&l!aHj8SJnDkc,+7KTI7BjXA2Ea2&Pi?(vb.n.~p00xE/0ES?cr9KJK+%bgspZd(bxk#8##Ku_rlITn)-vX_I",
    "+bAXzwI8LEe6X!gYtp3CF-K:C$S)9^mJ9Jj3Gq~y%U3aB?TiY-6Y,/^05m!C+G-EmYvs&X#:C.dP&b4pSP!]_C(5zTb8y9kC)o.1R4V~SR^~AFay.Q&gTiuG",
    "!J9D;h8?_~FM?aW+FYzvU*Fo3vr]0j#.ICoinwh*#0DRKy$DZ@nV-Wog2/BP(qa;mdv*zt3kO~]01PM3V8VO:sCU2sD$4dm0%1OM4,q_daWJ0_fHa-=3:Z&]",
    "3556n;0ER~w;zC&CQmEFcyAlBpEG.0:4eh^$H-ym5T7TZoYmzfxo~jb(jh(~cFoSuNktSU.%B26q31bEu55Hr?dUYb3(7sl)l031@CgckCH!zi[Hp%kn*VTw",
    "!,9H^[00WxW[3B2o~x,L!.RcOx%$E/jvrV3.3[h[X4=hs5NYS.D~:g..EXG#Pn#7:S5^dg3E60@vu+l5ZJN!D3_HSw3Edx&ahOktR/#w;bYVU#De-!WIHL*k",
    "m%C!WhX^NY#Fq@E#_SMteD5Qrd@ly*J^w^N,~iZR;EWSb=i0;!;VJ+]+K.]HlGui)W/4T@p9JxpJBWD=c4SU0pA])F[v0O34~rISC&jZuKZ^xmqU)[^AwEeO",
    "unM&76g@p:5T6*K^C*fY4Hu/(VF~jtQ/VG%v0V8l$U/Nqe3jV4pTyC?n3#n4eI-(6=#)K6qsSo%]4C/Rd@zQN)Eam~)u]R7MEvd4H8v3#$tM~3VkhFu5c+dA",
    "GiuXzNSIHVc),tQAWSF3XlCc)y2caYe!:Ful7wMC?P2=10HK2k!qzaK!~%QI01XT$0ARv/cuXh27;^ga0^pb~C8@p+oS8b7/*/x]Bs/FUSTD*&C&d8b$g2#5",
    "na(rLL;@04Q..x(mR.h3geS+dj:eb@$W!0#VF~eW?=Uk%W_T,Atf*5e-.a@:wpW&HS_B)c$-vi%URwJVs9k.8I9IV$qQHC!CQM9^UYji_E@f2RAwEHHEgeae",
    "aO(blR3d(Ne&#H^o0y5^4w#Af4y4j?V6=kBA[bcgg!lmXF!?T*!hA^sC%@)id-@/)zyct[tE?_z-x&o~%5)^ZwGe(IH1SPOzeGxb?Zgm6t0Y2vfcgfhe5OJ*",
    "spg16o[K1RPmElO90dLdUz0BA&cYMp1(.BO-t*rqcwq@g+wU@@#TZM=V#9.dBq[]diMK_]AZdtC=7)sUPVgGw#2i6BZ,T*oq9Hy(Y*=4p*VOhQI6]1W=IFmT",
    "xC.AH)nOCz&#GG1j,tcg:oF7Yy4sxM,ko0/gA6ChM8bRkV$yl5@+dUG=ga(nd@vBE=CkszjEEEG%WbayKZX.MvUs+?,HT,~e%y=GpdKMU.l~ekK3dg!G]8h5",
    "j)dg%C&k.,@Ei4@tn);S?va%vSqM*#&#(/76g@P=j&cy6aG%7MJ_/~Mp/M;w[BiZvn3gQ1sB~mU.ZGDbQs).1z[e=FtQYxDW8()iNM#bj56XszC&%cNM=bok",
    "%6eavAwDF]7oG:Ei^_@zg!wG&Eb;**!hA#dC%@4S!Bk%-cyyjd1]hC:MFjW(7*Bu%g!ljqeV@or%Oi^xEXdF-6X2hwk6tO@YrL:uIS5aR;A1.=r@NFFXh;+k",
    "HKYgjiw4HHkvRxY!LBt]=niJETkc?A/LzIZ6XIVySVsy%dF=Hng!q@kx_T+(#lGIE5QO-z[NC1A6i.@/R#qyN#+P0TO4^2.J^cc_CteIqRtz_#qx;sFzygo_",
    "AR+]JK;a9:CZqg*)U89l/ef,-00xE/cr0N)/l;FR0ZIlFnj/HL5##PX02nZzajj3Z,mI~Kdhd+pkscvFEEnYM6XI&+M5/1SXOp-i6XT1mKtC.wQ8]u6ju4+J",
    "rNR^9M^n:mhD0aCzf(=19oYSCHsTPUa$k[KJ^L=BpVKBGKM:;U3GzVAZK7l$KC^]Ch).U3M8]qBJ*jSpst_(qXZziE.yG?nR?&n@emYL_KRg(1PSP@Grqb5q",
    "FrOS43GfpDp8x=a=BkPvl.&g]$;DJ6bYVVbBVHEh0fPzi$_pb*d-v=G,U):HLv:*B0ARv/$+bSv%ua3=$Y$oJ=d=*AUl44Hj2X1BZdiy.gNLf?M1*X36Zj!M",
    "IKG-2!9c6^nn-1Newwu_0:Zga#m:t[Zl&)qatxQ%B9RJWiMJ^XzYZ?@6sS[wN=XKS7*#bDjx*pRs#oZVgS$~!a32buJ^mHk%?E_=nZ^zb6?gl0?,DV~9lG$m",
    "iRN8gk](1UXi1G4.-Gnv0Wp*(Pa.JH6Mnfr08lWW0fPzf3?1Png9,2lFrNSc@8(^b7*C0U6Zil&:(i8L&CLP*6X!TE;A?H]Hn3kNh)-/=Ipb4?aPn?qLVS!l",
    "1N)/ok6c)igeSz]@f=cb+^L#$#3#qR:T[dLV&Tr7AwDkf0sT%AAg;nSFcaeGeNV)o87c9[P@T*l0s4b!!t!)S+)iT1C(fX[7j=,v;Aj2fv0o^.Pnwz9abWcb",
    "emKwepq~,XDIV;7m[]liV$Ye76X*1(!n?pum[]KJ+7EPq3=5~eQ^$l,j~hI=b6Tus[I!(i)Sk$M77Ouh3Guwqrr7pjqvGAW3GxCa59pDRFu5gg2v3ln0w#bH",
    "3;4~sh).6yA;7=3a]HywAwFo)6%fjlUF@~ypHWbz4[ouFQD+c1zQt0Zo?Y$h-Vg=z8Y:kFPSK(W.R[+jLK6f3d.XMrw6@t^z;g~nd7C.Dlf.qd1Hu#LjwEN[",
    "pNL$$N$_85#9rag01XT$2=t_3piC#gE-&b^3I,G6BSL,v4OKnIAuyj3v.9Au3:Z&]mZ#bP7o)g&wT5@Tj_V@Z:_p7Og!z-.u[CHN7c++Z!3ptX!S8?de3](U",
    "IXMVIcs;^3J_B(~oFL]QWrar7LVU+N2/#mTzPCgy2v3Y8uY,9xCg-*_s#Gc^HBf7)xoqzF5#JiCgKbzw/$;$q2v3O6@8(SVB$uZSF$wbg*o?F:$(3OH$3he1",
    "Bh]Emk.IbyjfsT#PDq&jC,B02p8%M_tI_#Pg!zF@T2]^#qY3j-mmIn:ix?Ls[%DYdi7^xvo^6Q+1pXLL1p;,qA$6G/JVJaFiPT#qHM$gCxmFOLi,ws?Jppcd",
    "/Ds05xdtQ$PlUa?ao@6*c;L!=K0fU@X42*%OrDII3G)1Hl.hE~4(kE;/!E%ab*3d08qtpRafBzu3Gr6U-(D[3V&uX*ai50JzAti&X^kpxF_]Y*3StROapTA#",
    "BKTR+AwGENWYd3~n-%lJU6GhiDZ_h?o%mrsPk.z11,)Sy!hGKe0fjs87%,mz!wK*i05BBq0ARv/&ow?KrXl(3Gs9E)g!z&xx@24KJP:6ng!qLH3?CgXbgJ:u",
    "0.~fq3aX1GD/HynikFJH-=/2JWx6^AOt,EKg/^uxvtcI;8~C[_Mac^~h(d%+pjmFqC~4LOOrAJGOC9;siHSx.=n?_HEQCvB5+wki.*sDHr]C]MSSuT4!BT9p",
    "I.s:gS@rLOso7^.uvHcm3VP72LSa5oNvb]wK[=?Z24EiJ)EG~RfrR)I7*BvIg!lreR$2v73=6Oj!h8tg/05+JFrN;vUml%d7*B_CDMiUu15=qBs&)[.gEuv#",
    "2v3:UZ/$Du4jJRL:to?K@??cd:C;vOffw/fb-yMHkH+~q!/O%D,%:--fllPfeB_!v83KetxioU=BvLbHx:3R/i1fw76FfCnu(vT20%k5Ox(bH5AA,493-DI?",
    "6[PXQI=VY#vvj4hHEKuApF$Jl*YY]l/UbJm*;wXZd?)rV%;Zm~Qhy95C,F_F4u%FbC&eNcr]7de6XIpO1L8g/3GpU3p8y8K=BkPv00DyupH;uRxARRG;sQF0",
    "sMxc_/~fxJz[R0ytQY:H6XM)a156Gg5A[OEC&&z=^3cM,csLJ;5T6nxfu?%r!t~aeAwDr,t@q!qXVz:rk_,_P7gY#PO0;F/#J]BvUR1-.t.7vxBRz3,:wXbN",
    "2(n#eUJ#yM1dt%EE0kt.]czS.=kIy?e27r6zQs&JxLR@rPm!QH@y7!0[fG[Vd[nC[zyQ#~00s-vRm8%4BK)]^2*P1L(n/vd0w7PHYJH$WS#cMncx=s0pF1H2",
    "PX8GY.UcM^@##G2).Fn@.yhht7o-#cRU#0d.c$!n.Kw3-Y$w7KGWN0tpA[BBCt=xT:q1rx@#$&@X)LgWV8nJ5iac!]/q(6Op)]YF,isE8jWG%El75EHr)9_w",
    "s6u/w[$385Ia)sjNfF,;J;P5HZg!.&HARxaevJI8FEqOMPbMoqhO(4l&#qTSSHlVL$G?x]6XHk/y5;QRVLn@.M;YF3FrO2NftO,7GYRwAZcc_yj3:n;dh@sM",
    "0_1f_FrNT=3GgcH[#/GMC5KAXS&?V$C&4lYP^]PxxrKuLghG56AF(Ui^AFd.FogK,^FElC0]&Bk*?vqHFTJLB6Xx0wNfOKA-YHY-5ef4m,)L]3Xda_I2v3nn",
    "Ox+l*8tdVgn1uP^nZlD]R=(XbenJ!GOXe(8#Jo9/j~-^4tY@%=JLk(VkX7@Ti4HU8#81S:eAM+M*?3PQE&#%O9_FkJ=B~y,0L/pl08lWWGh+$xKq?rDF=VB+",
    "9_FkJ=BkQ7KmmgZCr-G+ngjgi&#:W_NnZ$ezHMXHDOBS:C@-RKe^).eW4M~d)Z[&P-6BHld@_N;zKxZ~Z[V:WW0@t%CuO3UuA*PtN6YGJ$b~S/#[!hmP;xT_",
    "S1T2k.l=6HQEk6G5[Pe_=[lVIVdtG1iTNkR;v?%;y:ssVF%$7jm==Z4TVC!_JLmR:qMi7N(C:f&T~DsS3=60A!h8S;f@zwnVLl^*6W^qq@J9KhTArn-H!+!a",
    "m//RK(5Dbj#8j^f3kXk)ts4f$hnAm0AqY:9[Hg/XtQ]W[9SBc^xyA/3UUe?oL4p(Kj3GV]8ED5RUjgTxn1uNdS_9@t,Yqc,q7&y+2juU7/awX@anHghZ&/TP",
    "V6I-?eFV(Og5rPGB:p+OIve2(mVZ@=B7Q(YAD4qB#hM*@K7Z:1=R%rp=iW0A03wPBSo^/b2E^$Np)j8SLUtYrfS6B+nOhHu)iplU.z9M&hZ*6nyh42912ZAx",
    "K4SnV;c4+*SmD2nLVQ^@8M#U5=fObSAqnxO,ruXvOTjIjE#ed9uwSnFPn4*t^0Zb&C$9pu6XJ448MW;W9p/=jLVWhDGb#E/)jnW35T6mQ]T0eCHF0geMS]6+",
    "u4PNb4Ho3ZF?hw&lx*r1K95^h1R])k1xvK0zXBHeG&2eE3q@8A9_FkO=D=Z_0bN5002nZzfny2qKLdq%05mY4C8G)OnIJ-9zI@,?e8:::&-tO%1/Y1aYcezn",
    "g!m,h+-U2I=et5oXvZN5;m93T=z_Fd=6n+N%K[8hg!zaZV?vI$mVv?2V1)RLh)-wA0b[./w)3^CF$wZ,0aE+NryWdJ/t6vV]S:6_Vr2@$%20&)q~J~=3gtp=",
    "E&8:V=nGqdU^J$LoAii6c]26bzAZEIszatDyAN-E3G#A5PB5Rt(87EI3=5+.08mnYpTi08CB/o5!hG(5+FY5KSntmQyZ?0Y-i3.aeCLB1o(5z:3:Wq)AwDVJ",
    "0scRtmmgxW2v3tSAIa+HAirxTh)-+88T3&J*shydA[]=,s43zd8v%&)-e-o^$0VT9A,U3?n1uMnNjZ7~C8CIqLVO.B9r-NJmR^-ygeS;P)Q+R]2?^(oHem@#",
    "Kr#7L@QKW96@!f]DjM[8W+J(o[H1h6Xh)]k+Od6Ip)j8Yn+~6W3:Z&^3556nBz*MSFv5IBOeerPGH1j*Mib&p+v$86&=i7blL@!8I3njCG+]na7B&^%trH3J",
    "pA4b:diJN.W./6)0M8BOf)nO-wi@$IaNpl1J_S*Fk5-,NEB1o#g!sohVRVQPDR&_kLYZXP?xV_&SJ8zbDi#1V/M(Hz$^6!hffI/V/O&*aj*.]ICInl^eA@F8",
    "U61qbkH:Or3kH.MZ9QJ,pB(fZZGE-7KAbw)pBT&lyQNtW#mN2kLVS24u(tM01/icr!hCbmA;$bXEa8oJ/(-eU[F)0q[9z6;d[dRNzyYwrvH(mc-yY8v1H%Rr",
    "0H9$$&qfpAZ)X91k7CsOx!rXUgWzX^l#vPZ12RMKC&+cT18bdxYB+D95T6%ugZ)n)7RzULP/xrr,E())+lQ?4LP8Vbu;PqM/lJKXx,H=pu6P-vjwGn$Q/-+1",
    "qx=lS+wl,]tm$.z=ZEoULKMfWqVmO5v2(?#-R*3c.x?czd[e3lc[%OoQ/^j:#A.bqVdTVj=$RWJ?PkLg=Rb=9@:!8zN:Aa0V;_L-AuyjZq?%x!=EA]sv4r:p",
    "+RnJjQW#I2QH1yfLS0/:lUSe3BS4?Cf/OPpr2Ys[56vqC!hOd?AwD_xA9[bqg(1Rx(1iGo4gvhDp2e5CnIQ=D$vRc~-+eUp5D=^s6fhw?Ljn[wFd-q:0u$jB",
    "B7PA/%9J*OY.f=hB7QCJ6X8K.3t:No^6U8,%i)Ci3=Ja0-e@_A00Rn7lnh_$/bqRuihqU?p@qGCcy2&=KQ@V!ZMOD,yy3o,LVR9_D7zTQ?I4yjL;@C!yKd(]",
    "yl7cZ8iXgulJ[SWg~N&!WR(;4q7p,uUGuG5x4BrVuwPenh;iW@uC*5qMXTG6R+#yrTQprvYpjaLg!p65qi6~+f#uQGg!sEF6YuZv&_$L!n1uO1]swYPqgRYo",
    "3HkiTwPi,4FrPH]meFr~zbH;=7cQ1l9rMH!oU/Zv0=&"
  ]⟩
def rows:=parse packet
set_option maxRecDepth 100000 in
theorem valid : rows.length=30 ∧ rows.all good=true:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block002
