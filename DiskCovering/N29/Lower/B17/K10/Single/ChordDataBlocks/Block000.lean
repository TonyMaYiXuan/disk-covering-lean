module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordTable
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block000
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload:=⟨4801, String.intercalate "" [
    "2;0^:xd^n~viAXn@*(Y;0g9AbU4ka$iUFJF4G9H&77,5)L?D$tXmU[4=yCZyGi;xgdoL_oPn.2d8.7bC1=T181XU&Fl6+)Dnu&1lG6Kt?4qPUp)hJiwC;F~h",
    "576B;L^G6:P(Vmr1+JDfs:p.SLNfCA9?@u4kf[=uB@t;hjMefQz!d[gWW/R]?ka[tUy;P!H)TYnnkm$/2bQ(*telvvG4aJ?!3x[3vVwB26?.R&]K@hiyDBIu",
    "JDiy1%9iO-5RessyciG[M_[q:3~3Pw#AHN3l8gie$.2a[2n)#w$g@G3)R3ZbFd!iT(yGF[M[BWhVjvp;fP]x~%WZJL3CcgJfHV?x6dp.l4dVg/D6$JJU]r7?",
    "9(,~DY*?b(ZXVN9Pn2~FFZd*o!r:k$&yYwbDdN.N9O4t?=yz#glw&ekd.%$Ay/KRNAwDb)-6FX/xDzE7ABcqcr#+B)kgR$rgo~@]d]oyR3dVBl:F&yj?sYB3",
    "V@y_Kk+6j?(#e4M.&5K20)OHYIRFX(zh_[wrIX%q*yT#l1o[:?@yI65Z-Kg(K1k8wTT4b?Pm%6]@y8IhWcV3[K12c-,~kX_fCB~,+HmvZa3793UQn&Lz6T.H",
    "?FoPvxI%o_oW7;l+IeR8W+6UBE&/&-m3B4oA]d1D8%ykB*epNzK=guIFP3e:nwO$bw8IEb/ySs$%wiTS67Iw&Bb+hIBJAkAhDQ*ecJ$g[==%Y&cE-few_(t(",
    "KPITk;ONdxS-c19pO^-Xm830*h/z5oe,~-M5O0A#6ecB^,x,AYNP-.T!?UAgk^rHnabcKG.WEi3mq/z4[4Np_,~hpdrpP;@NE5%*;4[F40!Syy$&;q_A[][S",
    "$K9u?n3SqDfDsAu;a1ZWF.auJloJr2xdedy@,vFVYLAG7w-:dBjJT~T-!*67-BhvKGNB*p;0d4J^1B8GP;~vg%/]rt0V$GB.p_cE(!IhH&Z2D4#X]3n.n2V]",
    "tmk5bEN_g,%eyKjb1Uqw3kcU=Jt8Q=4g8y[]hmk)SWyCec_6PF9E[$zB#_J00%I@r$s!ysok+^l=:TH5wzLxo,yZ5#EtDgnC&/$L#]dQl%eGPH,t:1hZ/^,7",
    "U6@RV8]0,~-kEeGJ[BVs5*clz!XZ9fd2[xk+o%[8V8%P.8=WEWmj)1=y8c_5[Ir6Wi:t7N-+*;ILVUz$6s@xQOEX!t3G!k%R?uAsY]KC8I6]1rJjUCwB(2D!",
    "XE6~!R?QkyOc[lj(93=aSgEg:#COXYIZEHwF0(nCpr0lqTP/&j6Z81%=BnN;00Dyu08lWWcghLySGVEd-j-GshH^#yo^uIB8]B$q-jyq3rM)5(+.ae/e5[L-",
    "N66ShtMT=YC(eKavLb&BZDTyKkk8[ZDj+BcQn/5%E]!K[d5A[QBJZ)p0LqVlqEbSa],/p9Rzj.T#)*kad[Y$vWJAegR7=d0qdzNSKQnGfEZQ3p-VN:qn1pts",
    "?zx)faa(-*K^VrAFIy+am[]/3?i[Jl-e[0[C]K!GK7IiP+yL!;f;J$)ZCh~d=P~Y=?H3EriB~lut_ul8ntXu![J7T?2hw.iK84UEG&WE[YxziR3bxVw$Jm7V",
    "edQTeW~eIbx#0/&;MaID.jqjl+1SDpb#d!,iTQILXN/OY]R)A6Y)/=&#&oMvepSxCIE67YA2gh2k:U(hw9JT4$_[OeeEtt4Q9ls_vaQ-q3G;^6=BlPK00D]#",
    "02nZz.Hw&IqT4c,lG_%_gcIdq/:H).DA%yCC(H4MU#p*l64+Kzk?,HY4R^4.G*B*!NJdwG7l5LQlECZKbTtx=6kCA(CMNhY.KiwNpIN$Qh(#1vZ4AwG/yl2:",
    "*olc/XkJ,j#S0N:aS0N/vuqu(@g$?1Ybhuy&8~7I+xWK.;5L!x5ptGx=:]?k6X*5t3#1H)9r4dXp8x=htldK_C&,*4E0jpg3Gz^43fhb@!hDa5LbnqPVLv1m",
    "HRk3AhoNTL.zy.[i5_t-/_/$qke[PXFTO,OC(M7h?JLCM1XL=[!V~13?E/xI;E1w9#CU_GP+ut&PlW*D1[t7r.s%+Vkq0uL9*YQ/DrwCBB/yCYP4]9ZfzD@d",
    "C#U;dFV+yI?iw;!$;GF7-&H;$:pwF5f_V]k*hZp~P%lz(,.KLQb&zd^ElH%BC&_zwd-!V~zyM&v0IeubQ-vlEB@eRS?kXoe$&:i5tpLm;=;BcX#81i]Sr?HX",
    "lo$C16XABOA)DZ2UY(2N=9@!qg%[j=d?Axc=J3KVO1m0=MqomGzr,iP1VaH3L=+]p^HLQ4G*^%=#z&Mc]mYC=5fk!Qa)#Jsz9o]rV2SyaJLlw&-325M00RaS",
    "B8Xu/FNPD~*BGIy6Xcuv.&wZ/3Hc9)mp4]BZX5?SpO~quFSd,3#0$+Ra[0g9@%C!TeBz^aIAl0NxhBt]pCW*MO;Wd9dV@llQZhISLrjsf]e]Pl$]C9Tv+l_:",
    "x#Ntk=P.pvGvNwhzI4c#@;yMgO9+Jcfp^1+a:?9yuvVgiVEUNvaAtz3S=^^6s1NE?QHR186NW]Eg,e6%1pNM03tkZ43Gz6b:gV7y!hDs!C%@1xYX]iO3Gxy0",
    "p8yDhE/j]Me0f7-Cwr@O9iB6Cmc7evBZd&4R[7)QMmipk%0TMMbeKYX4/1b^%@R*jp-Lq:3ZweJ9r8O(0]Bpp@.oed^8WR_^Ai3&e2E31tp]vEogViL[5jDk",
    "f4lI6Ym=xO3GtXhcx#8=y5WmIMEsai#5Bl6K3]Cj2uv6prwGEU1]E!D@QZG0nUG4_#t?jN5KqtJfLE)Th7-qc04OOxfEk4NN,~XdF=^A2l35R2@RyG5[2^3Q",
    ",~h!0H+($!yS~zmZPwg8/?-NZ!BAg#h)-+AI8L:k2TOSI5ef2q$Tre.[/qA^-SirQE[wbxRM[Gd(sW2hrzdHrJ2+lC3[$5zF(D9PexFg%^0x*2V3c9V.-~ba",
    "c6?)%K1#;vSABLSRoB3P6XdG!n^6fam3Lj6Bfd&//#KgfcNbr2VmswA?Z9QBFf6lW6Z830=D:b2=zyg5e42O;zyM,[v*?qx=;f7!;z_Sze3.:py8Dd6,zDlm",
    "Zt+K9!+[t]?AZhh)fd7O@EIh#2v3-+,Xk;rDVkI(hr$!)v;c=hkN8Jju@%a7NK.N@%NDpTOXS2SpuTJ~kdN*f*92?s*oG&uBR8_BRk3aIn4YG)=G!O]]t%[g",
    "CtL_W@*PryxQI[W7nBCm%)u;F,;PL^X7Y?j:@q&^)3mc^@&!h]h$rXoLmH0wMr4s]Uq)d*k%FpP01OyUnHhxmNZ4I(1c+fikA=TAS8WlgK0L#@(=o.K4#O+C",
    "%T5Kis%?X]Y8Blj3G+9DNbR9vTG~A~LVT[Arnpxa9/Q_w5T7QZJi?HL8[8-D1VVg3ANvm~O3(R*#3#ss[pUfyKT%un2v3tu.vij~:RPVviG(M]T/6N6wDoHj",
    "/n)h00@Q[~[CANST^L,^v:hIK]%QV-NZ0~/P)@TSRx/6mhrfEs6^lm5A[B.M48nW:jHt18.Dj1*@HwPG&K[VtPb=@I@(48kj.)hAQjL1tLVUh[!kUFx2Q6+S",
    "L;@G=m[[ckYL-p#!V~4.bSc;CoaNq*M5KiOC:tGvYLK8[9GH_^a#AG;fQ$tgUVj$wCyYUv1lDnOR~:T*6XXArJ[ke.-R,MzC+Ff5ORdbP3GvW7dhbXx!hD%P",
    "C%@0Wd-kUvzyM&v0Y(fbQI3Lq-$W1suT**QRh]MW?ey0ZQXxKCzZIKf9+38+5^a;0SGF]r9,jSi[z#;ojYg6Ulu4&uFFOcNq5C9%d_gL1IYn4PRL.M:6XMTK",
    "Db)^cytDzzn3R&ZA+3d^C0!A!B5*$V/uZf-CAW%mllZ7PBUPB#EwFU=C&fQ658)U=&^Nr4h).djYQAY%7Nxuz*o63~(!*d*UaIqSOee)XWTNbBV8VQV%qPGA",
    "42wjl-^cOD:MK(?3m8v~aaPjM(D/f9.0D/bw~S?J[5,pcT]ww?PmkJQ*6;wd6Xc0YLa2SldGXn$s.H26q.K_1K4rZvju[kMX@#nc-V)B#@/r!M7ny#v%9I(X",
    "Y9oXvB[L!).B-B0vyLJY:7r?SQpDKG*KV;6y)!5V2]7HRBeuj&.4HgBQdp:5)$mSCu1]?wCMEx*Zm;=8R?4rPPo7fg-3d,ta[%b]1+fY8(w98Wmt5A./jIdS",
    "l*X82l80Sf(=2.4[2Co5b;O-_K1.GBBE^S&7*Bu&82AF.b$7TsZX5?V=0gA&;PUHCE2oa5./.5l:3AX&!l;A/LVUIFN4nhj(7Y;n5T7C9ZjG#g8(UB::j+Pp",
    "&&~+6%(h6VBF4lg$DH6xA/u2iH0cpW&;eKJQ0%)~T5;cMFZvFdB$CD[+B+#H7Mgg%T/IYV@8~q)3uM:=kk*%T4*C2%2BiKXJ%C-oh&$)//UdQ5m[]/[=785-",
    "1]35,VLku=J~#omtaa_X4w*B(%XB5Ye6~a.JGr,e.4nZXwoYObcXwnH!:x%c*)T*Wdm$JPK3ttibM!nR)y^&Dg!pY2#(p1gK$l)AlL$^TBVqese25yluw+7f",
    "6zb)iFvSb7?RWr::bZuob39xT$cRsglPn;3iwqVrI$_HKCz*,Io61=x)KXAMOauQ!1qAACkFh)Q]By:.OLe01,VDNgA,b=!?5HO@=(ZQQ+bA-$e2:z~b:keu",
    "g!t67Pk/iC7ho_%6Xd.4ontB]VLm&x6W^aK)TYzMFrOLAC8cx6[19kn$T$!d=F.;j+.^ck]irX3h.C*l!Ek6le34_$HE/]iB7pq_LVU&%Z~jAssnn.d0z=at",
    "TX+xGJ_YNMD)KHN5PIaFSVDZq&EkYm+,6xjorq7AH-I_M5b3=NTILX+stFVh=,62J;A+lAzao]b,yB4~t-!J*i@d+V6Y_Z26GzvvHbZBW1]2_:VLkwkJKz8;",
    "J?%)k-0kDAWbh?vK0Ff5msBEQ6XW-b;S4ikVLm_[p6kzy0_1iddGWvuvdizBq.7.uK5D^PwiEavZG4J~N$yjH42VyhXRnEpd$L@WXoydY7g0]ND.!8Wzw0F/",
    "N@52=MI/;gw[D^y(,K.2Ts5@1.iw/,n!D;s?[N?Y))U4R#@R=o(sZS(=CbzYgLjPS]Hp27jF5yx[mFooMEt~=]Ix#pt9)sm3GwiDOegd6v++WFgu5mcFrOdW",
    "3Ge[jp8#_2=BlP0:HISZ$CkZfHNJu8)HnA]UP89vkKly)CH;R%?G[_D?^)aPEAM#$3G)m:x8VU]Qs6r?LVTm8C&B./-CYXP).^j46Xf#a.!^3&sDO11C(1fm",
    "Q&q&o+MvFh5T6eK%#B;?7*;BO!V~9y:!&_5ue]6igAo()qd$n(V(9U8$~Gc;2VM$Pqod,8]QSavfbi1?=.?_C$qq9Ke21T6wOowCpCe5+=BkPvy3!g6pC8GD",
    "8~~&+9]Y!%V4vgJ3G)%95:Y;GYx=gJ.)56C#)85VzQNocpE5;MAK:l~8txx3LVS4lpmvRfb!7CJAwFG_3;nEEe-lA+8xWr^aKS9rziQ~#]70C7PY=HsI433[",
    "gXGQ~a5Shd-6(4l(XI&pDk%R4JVgA46YP3B?C-SDyKk[*k0.[_@xu.wQA7#z-gd=&:N5%PhyjAhG4R5Cp8,5Ytl]G=C&,:Qd-kUvzyYwrxPZ(j9%9YQKRd?t",
    "FQF09nccEc(1e(u[H$bF2-cvSPk.wU@(C[c35WQEPk.&M@(F?b3NQGCpMWU90I:gviTDD./j1Fv2?jb%4TcloF+zR,h7-fb!hQg)ysi2U4:a+#%Z*jHCKUuH",
    "(@_(;MZ2:!K2HA;BU.bsmDzix6Xvr.iJ%%]Tf*nkPl-OYZj(5Oiz]!f#3#xOHyL6fP#Ws1:@U8^xW@Jko:h_H=Pzp./0iBQ1bSZX)/o=QV&K/S(bdbINd)CD",
    "LL0zf9CT7nysZPE4SJu%O?mY/JJw~r?NPyP=WOnTvrZf@pB?/04N3ek#45V0gD]?Z(#J1%K+Gq_QyWW]0g4?+gD]=_65/i4?&WhAk94qm:uw#Mh).R4-a(w$",
    "lRWhW!;@9g]Y/ycrot2DIrucx[Kho4=t,h+twFvFAwE%iN;gUP:x)sJ:j+Pj7rRKp%m7uW+?)nYEbFvNlvCbTDH8_!Q[y4j.ktI?w=o4w:f6+Z3Gw1+]*N-8",
    "j=eWfrXru:lWv=Pr:]T$8xcPsx_@;4N7+pGMqxftuKHMp3:Z(4g$eio(C:f[6&6$B1]35$VLku~JKzAI.A4ejC10=f/!jeRxe]BzQcOa8-U$]THTjiv;&cvr",
    "XIfu4Q#ksTwOB%Ym/C!bBb5BM8*UJvbEob-J^bqpoj433(#/lVLVQ@_XPk-8i?p8.3GorZ2DS&WS,.O/Pl#xSk,HFxnp@@uh).Z2*k-hFU3CzhK]+An54n3$",
    "pDegA#7+jk3mWilnOwWANkJjESB.+,XO&l21]30:VLk&@B3LO#7*CLfg!l:;k-?tYGYRpic:;j+Ai]i@%qPGCJ![0l-^cOxT!&e2/NM0nWycz,Pw:Kg2n*bC",
    "mUUzt=ecSCW_BOdJ_V.pyDxGfRmB=YPvjL]9jOc;Vb)1:kgg#.by=U.g!rx-x9i4-;6$L&5T7SK=qwD/ot7z6ViV/P#pZ(x6l/y$ql72K+vc~7=zYYOY9rwZ",
    "YPRz!f?vhpjpWg;)*Mqr69v5%s,X@zZVQrqu[%,w$&)chg0[w:aAp(Z68Ht0z6_ofkHA=62+SByrHO;2j?))=05%v-+u;,x1!2Z2VLm%-6W^L,.A4o=qu-:u",
    "]NW2o!..[~!OTK=;rx]krbA@pTu6lYRAxczk#gKu9C3(GSqXrCK7G$YIhW/k.Y~i/-ypZ85CZ_eN9,X!/!^;!=tJYTyv;x*m.D[2i4MS77_p3,xzmyNpA^DQ",
    "wv.K;Wh##[geS(%JO^^ulRL(v)vTnT,E4Ej=xhVH%4xA3Se@/FPl*d+2CRM.Nt9XP$e2%&@gfXUM-V0pNITJPvG[#/Pk.z1@y8IhfB;aS@g5HCd^x5r00NN0"
  ]⟩
def rows:=parse packet
set_option maxRecDepth 100000 in
theorem valid : rows.length=30 ∧ rows.all good=true:=by native_decide
attribute [irreducible] rows
end DiskCovering.N29.Lower.B17.K10.Single.ChordDataBlocks.Block000
