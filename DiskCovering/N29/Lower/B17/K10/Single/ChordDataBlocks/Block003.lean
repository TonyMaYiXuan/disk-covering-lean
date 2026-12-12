module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block003
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload:=⟨2401, String.intercalate "" [
    "2;0^:hy=bi0gm;@TIW3S1psN[4,O3qG&U9yf?al6.ML-CmtEk~]3Bsgubk(B$s!UzrPp4*..E:n8X@aodra%-p~]zDqLMz0twS=$Wifuu(HRjZeG?J8IROCu",
    "+KC9tx:2uld:Lk5(J3J~d!53WopQlpvSLy=(dLxfiia0^iAac8x[STIiig=jVjvIdGMR#MKPJX^N2J@aayC#*O,gmrw=gc8,pWb~NyMN9cCALUDk&ld4(,2t",
    "Oz)5bM~~HMB6-]iH^DM_]URYL7QWFukrZ,pA0B=ZWNX5=&+.Yt,DX^0sUa:V@Icp_-;yh?A~q!=9AVEqDomX!JR~.J)wA;Z1mzx&3Fm~zK]mOSpyZ&XqhUPo",
    "lx6A[/Y:Xmy06)BjXpK$68iPucpO8*pFb~,,q^=2#^)uY6X#_E0Pgu:P?/F(K3+Ku?L9KTiq4$d3Ghz?d%t(#Jxu+#AwCYL;+uxZhb@pLgeS*X?Dm3b%txpP",
    "]/@H4e$P3nH7T,!$Xr5vZD*jq6keiU3Eh*EM?yoKiztHJOR^D-hXH/Uw:W~x0Hi]ER@]9bPlt[P7xK%9;#ZMB6XG!0g7L&A!hD).SzBcU7*CP.PI8&^;81C!",
    "IAdFoS]P4=3556oy0Ed]mN1@o.rvkth@QtD#^f#d02B,,XN.yp#;+RT-Jg8+xN1T[v=y:E3gi:!d@$!wg!qGC3-Kyz-,x]HLVUS_5x6L%r-N7s2v3Rpu,Eh,",
    "QWdJe$%H4u68aIg?0XDXcVwi5KM&5q%evp4vZ6vSKrNVey6umAVp1*V/i13~ZxxwRDGO*,ElAlprVhcEq%b$~L;@Q=T8Zk~eOe@ZQcy+bdqGAts8EmKR8UaG",
    "#is[LTn@H7PldeaYlwK53Gz%bsa1gL&[*rDiwk~u6AAK1o3U:eqG3Kr=X9Z:R7=wy7KTNloN.Kt#qQXzjJnJx#@rj*dHfNl57L.iBtm/&d2zfS7)7$~ScLdm",
    "Y%11@3DWZAEJA$M@7v,laG+[#7qJQQ3[iI46)04(a&Zu!a!,_MK4:0AmqGj;LaBTvLVS?;oz9M2T-$UUh).bBCiAGYKD[Fq5T6X[gc_*@,&jrt2v3]hjP3r9",
    "Q!Fc!#81VW]U,8S5f=r,%ZQ(t]FS-*Z6:(RF9gDTk:P^_gXow~=/6hFVi?+&K0:;ci-^3C3GvN:t!,$tVLm.7xi3N1Oee;;suk2+iG/wrG?((!h%lcag9,2e",
    "H2A-:g2q3Dzhz8/wjn+QIV9ds+S/1/EJA!px)5%r$N6$f79l/u]Ri_pCbG2*x7dXF.n/FfDglc?QxOUAuBF1^mWTD=]V-@2@j8I_t9c5/2i!t=Q#hT,5GjnR",
    "eGQ27E0cdcCBJ?GbeJb5IfvS81l!k-!opACxZg!@Y&.Iu,Vq7&W21wiRDeNz=,87h[,gUC=yuFAX^=vyK1L*cE:G5BC&%3H#i4Xeg!vXAH7?~p%qPc7u%(Og",
    "A%ytum[]KbKg,A.6AAKaWo:MAEMY!J)tPJKhBgWDFhR?$j(8tV5T83u@veL4;Xd5kYY;A184oWUDN%pmb^F4j(*pd578R*k[t~6]1Nh;H-YtgXZIHqf-uBA;",
    "e0M9lZ_Yf9W5u6(J^;lv,UlurY.~BuLVVcv?Vri?J1U5OvT^aUG^umq2v&BRA_8dd@s2zr&nq;j=g4CXAGX%?9]&[fqZbk1XGMlCJ^/5ht]wtmC&=1QMd4IT",
    "g!wblgUVy!7(6JrJYg[O.Tsqw:BVLfe16jcS/y^?Pmd*Ai#7n59r7k^AjF=@LH,]e&T_9C5T8Bs2PnYT1HjDIViV:GJJ8T/b1h(lL;@O!AYYy4:N:$i7(#p=",
    "x(#j#sxf0JHX%MZ]1NwvpGh;kcbJ6uKtFK2J^:MhpIUAq=e1x43G!a;=G^aUchtey!V_[r#oNW!hmf#p.[AD2HZHC%yNA[*cJPV#Sg!*4pNeXAXQoSt/Xw(E",
    "6XFl;:hLrs!hD&qN_~gu!hEMaXIRRt7*CGvg!lm:4a#HT8QsdJgHAA;@]V__F0pZhC&mJ?d-l8?SSZB8d~k*7vQNkw9Pl&!AwF+g,=jPWF4-Li#3#$H-9tB7",
    "+;4_:!V~4c,UDsRtR_Mg;2L$wGbyAV30m&vR76Ng#l=/j13LK3;2wGT/;J@~e^3ze#H58u1l-tJVpJ3HlM)g~CURNbF0ln(oS3I)7wu[NF^H7:DkdjxmfDqj",
    "HLUcO6cds)@@yzUk:r&Cb1-f9jwS-8@^~-[fMWrK)-O3;=?J!,YrGQ)K1UFx,~_*Y0nvsN?rB%t$fl&MaD$8^J_[r&,~@-7vBSm@pBT~h,DU$YY4Np5t2eJG",
    "!26M~[KkVM]/mqDL+w0j[BKJyTwAb&JZ$q7.fD+))vY2EiS02:pEXR6m$-4)67J_N-UDqUyu#uWw-~Fi9^^hPEG$BNDZ7blTz[RMylx@l:9W4j4J#LLOOq0j",
    "FQW8H[h6+oMC7EX8P/ywwM*$dqiGj%M[g]p!JBB@d:wvT;p16-Zb,E[J]6rwU0UKH.Q-sge4GPnUPLUyPmmM3%j?)C3G#c3:WO%B3G$cJL3a,tVLnV*z%G:n",
    "3=6EE!h8d[I$M$Km[]s1M$3;G-^cL%9QRyK%Nl%aDUfHMC%_vWIsR5eyDsO/5T7:uT(97ZZ~W9AlZVKFo.j&vLqE%nJ~[FdR?lunE]t~PC(BRa++YR7]11Da",
    "C&pBR4yjhe7Garj6XOqHt!IzI:MM8DL;@9?amnNk#6ZEn8XLs#UB?W7OdePT7pxNqys;(wDIBcZ@(FU=y.m9pK%YTko%mrs1i#A)FrO$omDSOf3559PLCCWW",
    "]4k#)z%hYNQy&Z[3Gfj@9]:i!lKG/!Qy^aqPk_RxlgJ#1P/kKBh/ln^,-sa01Ane4d]D4PdsfUs!iIkQLVRiP54m[@7+gqih).5/KWNmudH,?p!V~0!%f]Mb",
    "c#N,CUJ#!u[@m5aQihj)HIovP@k%OjlDDo&@$MYRCN8.wY4co0bWlt~6QIgf@?e%n#CeW)()BU=IdM75h9N#+Unxzi91SAB0n]*[0fPzfD/;n[:DgBjSjH3M",
    "8]r@Ye+w^5.N*+u0wo3$BO+lw$uVB804WS7/MO=Bo)HXXpakcE)]zPGN)CnaP!)SV+SVaHME9y+$XeA0f5H:x:E5S%3M0&]BKr[Z3H/u5=Yg,c-7f4]YTk:2",
    "Pl-~dVP~0$L]Sgqh).Ldo[*A~Gs]9.kqPpFna/7VkIh!?)J]xD%B6DF0iRHhtB6bw:LM3;(][0cX6!]6KWS:]hTiT^;gI!.ITsA&$GYt,+4M]&[7lqVxNC[o",
    "pCq-x=Cn2))W?dK5appV-e[0_0oaPiGZ0_uk7g6#UC;U7/Z%j19ADYbJlD:1**OrO2KYiI@*D.pTYE5s!V);LeBEK]]Q~Slg+V;AAwDKQ=~r,:7fQ3ITta+]",
    "e5X9up7FP=zo!UKSrFhaPm7b10]WMTon2Yed;7wTC-(^ACMCBl#)kVRjak!;K],YscF&i^xk;T4ib/;tgaG&cC?%U/[,t,#zzheP3=6U[So~8TC%?]bd.Me^",
    "zyQ#~01XT$0MNpGDGVpTV8VO/3=5+.)8hcU@(mRpa~_BFpFS5(=IineZ@nWgWbPeuK37P/zpgwXwZR@1g!sFfFLHEnVM,aDaS8D:OYHZ_N]#vrbg+c=pdSMI",
    "pBoaWTiTNl2o$^p-uGS=qcuh;Tfyp~)fhs2-ZOlUh=1?n[1cd7yM++]xP,urH9mZG%#ZwwT$n[s5a?w+?lfWd4G.?K(_.,FbYX._rx-IwXM^Fh4EVx).22^M",
    "015?Z3fN&jS@Tu~7GXXB&Gjw[:kU3Pz7alklyqRgQ3)SWq&4jG;VUnDvLP=*dP3e(B?Vnzv%N$@TE&3B5gWCE3IEX.WB=1t0f3,]0KeiBQ3wM76,G.hFc.Qc",
    "!V_;LfEXFHe1i];//E$uiUIuD3CPgNTFk!6R!xhKloV3?L.J;3J^Gbi-0:r=tzpI!pBXg(=BlP007[/i08pVn*SZPtE=sJO0N7zZ17+c"
  ]⟩
def rows:=parse packet
set_option maxRecDepth 100000 in
theorem valid : rows.length=15 ∧ rows.all good=true:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block003
