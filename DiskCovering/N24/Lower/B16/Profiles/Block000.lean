module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block000
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0^E,i777IfG*lfMQUFC~!ar~%o[.jpTBQ%)VmJ)xumIg)mSOe*C/Eay0K?5o!&Lxi126:^Agaa&7C?ZG-s9s&6$dbaAPay2=PDYt1EU~)ac.(iSa]I=GeB@wAPy)Xpa].rOo7,9-Y0z%0j2/iIC7t.0YC@Vb:iSX0pJG.Bt*W2,!NUka]yA=g^_EiVfVlQ/eP@eLIP#L00kxFGy#D$f*7G0!5lnDfH)XklThSRSn]X_5CRb5K!7;m3IO8(K_LuJ4IaQI2ci,nl9&SmKnNHDRkF&IEtm/na0p$1n4nfIh!G)yKnN%Thy;bOKpY;g8/ISs0s-URkRS#a0l,jz0~Mh]00s7#P$U3:3J;Z]Sb!j4-2bap2~Gev!]&%1APfa^o0/seLKR~_LbZcK34o^24G30?!]g#F0RjLQ0e"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block000

namespace DiskCovering.N24.Lower.B16.Profiles.Block001
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm8WIWybTb@sLI6[%!ar~^:&%)1)~Q41V*:#a0ze2/41aNCIfMj2H~.i+])~bEjDhom:&3uAfZzuf2@j!Y&GP^p4qyr[2)648W*:Y2p-r)Ii9[g*HHNAHK/;2P%6@B/uqgm:z&HS/1kPeL19gQ&4eJ5G3Lqw23xE+Ut^(DJC.,760FiJrz?H(C[]Dp)hl1fCAVgdfA7EUH)B(w6fVZUuaV,EC8KAmgkOveH&-)A^Oo7,g!lVJjmH,JBGH45cObp*b1wifvxquuEy_h,yRe.=q0t5mc6+kc$oVo$QBTzm$PXGuu0ZnuTssYN;um.b-TAP]6!Wp2~2ql8FVy5O0Pi^1L9;*yZp[joGMiFtLVS!*Ew/P5kh6N[##v,?85r]xghl:#b0S-iSO3ZkO0X#rBTL4#(dguoN1CW8,/sIp.hasY%QP6Z82UpG"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block001

namespace DiskCovering.N24.Lower.B16.Profiles.Block002
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j8WIWzf+ZasVgO[kgnxiV:_x.js~8v$wMrj87C.pB!~oa#RR/JDfDZry!T+Nm!i.6Q6CidAVOaoky2Difpf-ES%6@B/AXxx&7Xj!BfE;Se68aPeFdKkN0IJ-I,C+Ud,+%!&h%cFk0&GyL6z@:*3.R(M,.XYX4bPYvZ&(iiu:m&V,~:m&6eyquG(ZzSRlv,kL.8Ic5Cd)nUJ;(#ni3+gFB,%M%muwD4U?~q0Hohc8#oNWR9FBwiwgtPiwld23hD?EKtYh8NFM?ABc9+[=((a=Kuf;f1Bd[#jR_bf!~mU*z^hbV0OWuXYRmyw!JvTMg98G:@-hq103sl!xE062xI8/tCEyjp0MP*kDv;Hng1C??B@fSNQYn.mfQh:2Q7F@X8lh04DwQflC5QnvDitb_tq1_%U5b=jArk9D2Nf*90JjRnAOORBI6NXzzB)QM4LkTm4,bxk=FHJ)z/_)Z#zn/)Vj:#Pkq+yaFK[41)zJ76A46b6WN2(-fM7Q4CDE~gbnG8O)T&g%wgd$k06B;Fu?^q1A:fFA7R:6!a0n=)3[i=r+?#_1:f_O@0z"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block002

namespace DiskCovering.N24.Lower.B16.Profiles.Block003
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77hppGDIC4VgOZl!ara(He&$c)hK,V2QYx=9108deMUh583X?pQ_rOd5[Y5ERg4T5fN_sy0PpTB7eEw*:2ADSp+S5Aa0!tww:QiO5FEf304Z(O6EOeqn2m5Q!lD9mFMtN)a?P/RL%?Z_KrY^_OnN9$WdYFua0#vkTndN:KKwuqI*tp,D1j9e!&L!s5,.gt0i!/cg5X*JK].:uYCH,,I68F!5qQ7/aR[9d84Q8pkP*P5Sy~PyjKP/+%m=kDINHxkfdJ_poK7.teSkm-VsIb_1i6a@&x;pq%z%#S&.wBYPBa5_T:zB8)I/fyY7QZ&qHrJ+0NM:kfk+aF6pcVuu,tAoZGhK,hVlpk?6vlvjD=2Mh2Aq6%v/wl0E2CKU.3gyfGQyadjVdCfTe^n27U~]8Cm:2-P@%bL0[rf=bn,D122Zx0r,9d#0_/GA%ZYOf+7a/kkmj9&.8:Z2K_H4b;5-x3_Flb0O%rTCeRf[1knUQtWk&]xY$Dzj5[Q_Ll^Sl7$eZ/F~%6gWQ:uJ%Nau)Q2-7f41ts)8Dk[5EKXp[8qFDlL/ddO0E%D]"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block003

namespace DiskCovering.N24.Lower.B16.Profiles.Block004
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!ay1.sQUFv_!ara&&p%)]g&70-;YhDZ?]P.*W*[0&-BQzC0f^F;2S2#7IfMov*Z:r$[iz1A(4a5;+yZEqmgf0=fQm2$C]aKRG(ZzxWx&j!q6XXohym9E0^?KJinu2JintU&roexI0TS?-3AX]jH,H?361XOqJU-w=*97$72O=^YdRd3q/^FV/Kn9:K)*7e,7!1G[07^PE0pKR$I,r2fM!1xK9f0isKpjNLz#CjDQ_rM-0Z0R[TnC?j0CjG:/:h(_P:h,Y+,e]v5.mcV05_=334n@.Vn~oC3!EkibRY#w&J%!uYn&nlCISGN)Ib)9JWdmU&/Z95cvf)YY?5L~fL6MIzyPDDAq+zi1VIpl1JXp1)R6/rSM(wPz-6/(VF)A9A4d[R2jTdA4MYI#cjF*OM[kDl1a-y,8ju0RXn@E3Hw8oi19oB]APT=3%2EJI09Tj?iWCED-H)r(ZiWyYVF+NtjK.Nt8u5f6(0&mL0X#x(KyC@%A%X]Z9L6DpVGtX&lm@g=Kx!a*!Vv&eT8?V2KnDm23Q#c"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block004

namespace DiskCovering.N24.Lower.B16.Profiles.Block005
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!awi/eQUGLE!e4Mk(I1!(g&70q+piY?:r^ohabyD$3@uNkB~Wt+1ORXVe+T?-FQGtZ0k]OQ3a!oa:j(~D[~V5IKzz(T6Jmv2pbSe809ROQtYBa:FGv9zKT,pLEPy%XHS[4#Tmys!KuzW&0Nrq[2K9jO3lI_,Hvl4Bc%elAfYAU/30DI$3Wx[Aejo.iU@2xr5i_%4P#!gi0hkMVObwOLOo7,Bg/7KDSO6Zo0Hp2$Z1=Tw!]7km6~Iu_VgPJJRG/EA6~jnepr^XL2x/OL1#T=H1[UKYpxACI2EG7SP#[G$0x/fjKvC2P1sz79L:2NB6/DEv-1h576xal,N#t;@(E-:9O)AI$pa#7F12sVvi4x,?vH:SRbPxbr)O8?Z6$L@249QYd0C%t-c!Z&$5DmW3Rs!*O#C$#wPs8Ep8,4,+fZO-Ggb0/ap.&:JTLJ=bKxt4L#86k=NAMsB3O.1WaNh^ihpLsRTn,KIu8J?k5Qd;p0TxHG3d~YbR8,f3Sb!5zB~4R82P6QED&P]p0LQn"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block005

namespace DiskCovering.N24.Lower.B16.Profiles.Block006
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!aaA20VgPkl!XI!(!]k?G%tp8utx^]2Ffd$W.N%FUU))&&gclG401~J.jDi3,f%Aj=7X[wMfE;SeCG-pS!FK;b0-@X-y21mP,v9z@ST8dV0XE/o1Vg^vQ9v%:fF;dD12Tf:2XF~j2HXmWBp.#Yhf%/%Ll7cju+:0ZLM8yNKT,;m41hW1,~[C.zyLI7hA:.QWDO5703T.739JT;rc;kN$bg4PVyUxq:y*mHqjk!]hU/O):j52eZn.0tTM!O)*AxStf&fn~Sfp1g0nAdl5r@#Q0BHddx4-Ib6r5_TN~K32tWqfzAcP_WQ!5n-LZL*W2msn-fXXq]1O*yEFe9*1DisSQKnb#0L.5lw068E80#N[qLofwU0x.#.EsL~Sv1@zj40j79/D_#Rv3EfL4pzIRg6VV+;,xsDQt5PPE^$w:Z.fX1[Ft/UzFReJ01PL95FlTC66t)l=d62ME*Ohq5I@XnxPbuYYs3gXK!Vfj?_(+EaF~b$LFEu4A6#XyfmGuRkjO6_]DuPo!3-nO%4IK=2ahp)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block006

namespace DiskCovering.N24.Lower.B16.Profiles.Block007
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "1p!k,0Avcs8WIW!CmkFc08~?~A8.56RgwkaG6(?7wMrja3Ni/Qt,8Vm!],130,?%U?N0c0zk=.S2%qi/;ks@E1-haF0-&#SG(cVenkDooe8G1Bi~(zNPz=j@0%M94Gbk:Ivw%%,ropBN0Elrz3AY8]1-7rj1g-6D4~O3%dW4F^f#VSa4M1DcHBcIWX=D)Pl~yn;z)3??6Cid6Fo?(lL8*W;2VAG:KvDpZ,FUb+q&xuXxPj:bASXo%04dBu-Ajb88Q(D)zyooZxEt0D7z990U_pd#1A#C2#uhn%0URR[#Nmiz(KurkkX#uAP8dcp0X9KwL6A)XAOUxVFpOY/3_YysKvtF~$^wt.G71AAjDsl1M!;;kV+07W1C-;l5TF9Y6deIe3lIq713;oAMj;nG2;#/0Sp~p/iU?2EfdL6XTL8c;!~r1y060Jb6odxhNI*VN2SpVDf[CC7Mi:B;K-IxYc))=51??%dg9rjy!~%AJKp[Lp9=v14@8/1&C.jIWd4hmdOtOOmsX*:92m)aO2!Qg+hy!H.L=?K+lrV?Z07obS00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block007

namespace DiskCovering.N24.Lower.B16.Profiles.Block008
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "1p!k,0Avcs77hvsI2]_t0E9.~zi:4]/THxXsYB-[WDlQKCSmjRa5E;j0f9rm0~BNs,C+TM0f+:a0ha/z=(-g/D0Lhkv8VuYtzoKwz[.q!$N;2t,[rUMFo47W005N,sRf7.AP#b$FF-TQa=_~i/uln&Hvp7NRk?,kWD5fT+]9~vbA;0%)(gM[ASSpQfDs%DP=-faBtR297]PiPL.pS500,NJ]tE%vAhNh7-9-B!Q0cH/?;)KggaN;QD~w]f6~Z[#fG^K5LyU3/BH,N^kZuToq5w:T1sDwia1H;wga99qAQT7z2QZF701[5/g94Dt17i]bIDl3V!ng#$0N]XA0!9L&#~7VZz!l0k2H8YF4G0Yg0LDQOhynpo4,$v~Wg=-7lrRK14s3%#l^k^H48aQW2B0g#5I[&toPZEO282L9#3Bfy!Q3F&G6-e&1ZSu=vH*&60m"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block008

namespace DiskCovering.N24.Lower.B16.Profiles.Block009
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "1p!k,0Avcs8WIW!CmkFc0CQAk4[4MyJV*oKZm=vywMrj53Ni/I1DS]K1Fi)[2;y?GxF*~O0ANuc0QDIJ0k]W10#?jnKf~vclu+&H07jq!0=_k:v4Mb;2OtEh4*ufE.[5h_pa3eM:Oe#akOy3+2S8E+b#A-^?e7GhcL16tYjb;SAYP0Ca_llqtSTTUSPlRi0XpDs0Eu8xLW%%f(Ev;xt@EcR!(MO+%wdcKu&99*I]*Otf?Xm-fkYN,0sIU#MMVyq91VX!LDkFvh+[PWG7KOqSU;)c1#$!cNQyuQ1hNDHR6q@uHl@j5T%#DqF@2?d2ozXG16BcukQfQf3%dYyNdO]n[tpGQ0gj]uA!_p+8Bqe1/:dBB-2C!S,~b.X!d##PAO]dAbO6]&fIOfXNn[//1rl"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block009

namespace DiskCovering.N24.Lower.B16.Profiles.Block010
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8WIi)WkwtuG5^A1aEDMfcgO1i,D-FS78GO-1Y324GY[H1+ziSE09X@^07*tca4H~LKX[x]1lxf~1:gr40v80+0ipAd3LM5V0^pX+KnPW1e]p04!UP_&00dMVxG-ej0OH+vOXyH+U[@!f0HwLUgAgGG6D^hz1VRN66i?J]L-*31]2M^=fe~-[z(o)!Q0cI5i~tb~m=-5_19IS/0Q(;Oz[#3zS]R^*a5VOSDcr*VAo2@VL5XsYOaTC]kbou~1@7f0KoS=RxS#_n3HH1K00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block010

namespace DiskCovering.N24.Lower.B16.Profiles.Block011
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨166, "0RdA(2LJ)477[8$R7D#aQUF3#2IWvNfMMSFL*:Azf&12_GY@7O-5i5PME$[w83X@T5C8!6fK@eQFa[n803~ouqz4b@1rN9.3FrYJ?)LmlKm%D:05y]]00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=55 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family00.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block011

namespace DiskCovering.N24.Lower.B16.Profiles.Block012
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0^E,i77hvqRx_+OGXOM3aE^~p/uUe2D1FGGfDFpj%s#,H%z!r1pp5@w0WcQy0L&%u8mI[+UjP!-iGU2kDy(2&WF@zc7C;Led-m_P9Y7fg6Hs#q0ODT&0F=a8MnL[8&@n/b11bm%CITxU,!uR,fSLdY*97(xE3HzBV*Dt[6Y:,0001]fQ;Y^[5BmTBIW%#A6fjgk2Tj5V2s-/6wiLh(8;t~yd.M%PfIw*,0W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block012

namespace DiskCovering.N24.Lower.B16.Profiles.Block013
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77hvqR#P1tGXO+Z=RtB1wGPVhN*?%*2mvy+v4MiZB0vVJ4KM+O8~w$Q17QyU4q*YPA:adQQIJ3eAANugfDNd~CP3?KiYNfufD9:s!&L!kA:adAa+m.Z12@N_%6@C4A^46VB[JUm-4XjxzX~!5]Dpa#J%njQsYLa[001/BN)ZEcCrCZUUInTERM[+b0cc@]5#UEuyx-]Q7y]$~GyvGtG++RdxkB;OUJOJL!~(ORKu.tXVK4:6nJ=-#5DC_."⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block013

namespace DiskCovering.N24.Lower.B16.Profiles.Block014
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0]]xg77@]sR7D*dG5^zX=RtBH+9eb583X=0Toyq+0AX&twMri_8z2J[JNt@u1@V9-9Kr)ohrkC?MnM1/G!@6kzJ&#,NdOo[m/Dkqfe~(R,bw()SU@oj5CMg?!^%Wp7Jv*)VuWPSun^N6g5dxdBS2fy0_zM6)j(T7@yFdxOaNjKs:TKj0v[YzV,8:ggjbNSf@n(ktx_8YC()2k02+d3V;nt9U.6i#A[=F0iXtWeh/^Y-)d3tR3BWKYSh++5415K4fJned1F%OZU?WbV01"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block014

namespace DiskCovering.N24.Lower.B16.Profiles.Block015
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h8Ws)-bvGRxG5_*$aEAah.Q2So?]P.&C.6pHRR/JG05O0AjDi4qe)a%102renG6!INQXm5n&-Y_L)*7e[5g&jJFl4^60Bu$.fD8!ye]p0DfggYk0_NCFr^LndD4+(MfD9%AH~.n-UM:s+AA)taCctPB-GV*H?]P/[e+n[Rc;k0]00T%w;hrR1+0p.FC]&;BN-(Nb7Y1kmcmk0S#Rxz?00r2"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block015

namespace DiskCovering.N24.Lower.B16.Profiles.Block016
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77@]uR5cwNLI6WmaF+ly[6J4EQit%wIe-jw:JDKB0Ahd!MnM2(^Lg#505L]DOXyH)DG&jKcnG7w+neSMF%N*XAjyDI0K(g:@uvW$Kn5mZ6e]8k2%,QnS?yY$wT7w#F%N(Z!Kr[=2Gv,/0KkX9@ZC3d5cmM!gpEKL[jBk?&-v&)3;:37^Adi%6YEr:nThmdQ7naUa8F=kAOHhRF/r4rfo=U&VHN,^0K@W*d0,Tl3cvuS1Q0L;34nw?g2)Dfc:oA9gunzrURnx.0G"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block016

namespace DiskCovering.N24.Lower.B16.Profiles.Block017
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77@]ubw;Z-G5^$o!hZlGB[Dk1L+/WIAO/:cT7WPlYx^2J1@ZnS9Ks7wmw*jajDi4o[_P1f05L]Dy76#YiYNfZr~;UrhyVjbzJ&#Vqyb381:OQETCL6V3Pel5)(^_~f&ejXn11*I0;+_8204h/hXE8o7%eaX05+/@,~$3)E6fP+$X~)]VLXl@Q9p1[G79yoKmZ1sAbv1zhsGcR9~poV-sC_T2g9O3F2n#L!UdoJ5C#Yr!=-0xhyZ~FWk4ZN2(S-Lv:0Op0NqeOUI,TJ698:+5ds3kfHE0Kppk&s1p!6=Ks+T72#5e0V3[h,mVn)o4YmdW6S?"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block017

namespace DiskCovering.N24.Lower.B16.Profiles.Block018
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77@]uR8.=rG5^DGaE^~q*oh%^TBQ$_5CM/+zyow,WDop-fgl4E1_)c%nLtoL$O$k305.-OPzD4(st#cSVGn/_P$a,-0K[k?UVw@og_J@9PzEdr155@;1_(b6@W)2p02rBva5t.82%,Qnr(gpZffN7,u#B$~lwY@fMnP;ACxpyf000_Li9tcRg7v=x2mmjx46z?vN/k;Z002C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block018

namespace DiskCovering.N24.Lower.B16.Profiles.Block019
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@TPn77[8$W:Xy,G5^wW-U54rjRU]qq5MSzU.=l%sK@7.AANugKn5tt7TsY608l?%F*6U_qJSCz5CMcxKp4P9s5yigB3_R,V99]O0L8h!Fo04hpv;gm0L8$_,hhfITHsVbfWlZ30_:DaA_ax)fdCkxKn5HJ7WAMvOW+Z34WI#p+gNI#7!vpZ6WCe6YLri0])~dX.R^800BI!/M+W2o.N%!NSbzf?@3!^[fd%5kIUseZ0kJ:.00$8"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block019

namespace DiskCovering.N24.Lower.B16.Profiles.Block020
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77hvpWk($wG5_Op-U54a:KifZD1OAB5CRI,#s&w4sQ;.Pw7:/sZ_%2J1@ZnS9Ks7wOTY%yqac7RKYIWgfDBQPOo7,QiYNfYfD9:shN/PSOTY%T.uCz+25.l]Df*B+iFhYhl%=bMfVuz#]3ysP$WP406@JEb71spz0MlBfh7HI78I%sCvq%6Yq%vR^S?:7en15V)-o*n~1#mzTU/d@-V1P(ea57c]M2boQB0*]x1t?FG39bZ1gjGVI5/I%5Bj[zl07Q;6%K/a#2yg%.[uG6S0ReG/"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block020

namespace DiskCovering.N24.Lower.B16.Profiles.Block021
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77@]tQ$,ycLI6Zn=RtBH+9Toi83X=0Tn0fs0AX&twMrk.).6bYclQ/R3.!JxIfNRZ4_cD+jDi5sXe.D7eF@6mS?zMKVBbJR1Vy:N?]4^D!VOFYfDA3VAASI!Gyq~^5kjsYfQldk4WI#+b69GiWr%zL1@Mk00352u,~$353-,1UE67&;dkaZIQj6.;(U4EAHo^5n19AWWFu[KM#l@^21V9AkMgU_#-1z?201T^,qyTgi0DPd!AX&v3j]v,31G2-fLjZO,155!x10XAu010Q7NI+bYBm)8#I7^RY!;cLe0Fnxn4GJ3_B7h1Q1T+D,8Nv@[003"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block021

namespace DiskCovering.N24.Lower.B16.Profiles.Block022
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uRyG@OG5^zX=P[01c.,;B]HN+cD16AH00wH+tYBcciI4$[SpwPs,~wOVwE$pCl^jrP0__WE0%*t_G6&yag3tkq1_)c%OaxXy8aY51ECfIRS^#),5m@J#Z.sFdz5:N/(*UJ_i*B%hz!VSx3]1oKMz^J$q5v@:fDG6O&*-O6@XPG4SFKWsW,HN.7xEFp$N&J]:t%!uipq+L01gqB6#%7((q%v!NCHOy1]%N[6~Od:0,@AVgkcZ[oHPST6k;JPgpia#5C)DA3P1/kjI0Dlk[MwUmPkQ@EffqOKtWW9gcgATK2ZZ.fPwKK6hx#40l6f/h6Y8Eph7=Q0Kx,!AnPcsCX63"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block022

namespace DiskCovering.N24.Lower.B16.Profiles.Block023
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uRyG@OG5^zX=P[01$w:tDq4OG#Fa-_AkS%~1044p!PzD6PR2-$!F)x4#CX9jrAbs[#EdUs!V%:PSz(r&Lqm%)Jz(fE6qF+LS6@Nm=[GW5O-4D@/FbY?pw(AHD0YLy5#LPc=dckM@AOjZz05O1yzyNx7RHAqZ?kfz5gm9UP5zoc?4c7$rK,@/-mbz3@bua/juMmJxJVIO_0]wsl-vh_]qZB]]7zmgKgRnqE+5/:e9_s~0fNWa06v@po?:89E1e5[^5fVfOL@lEpU[8$g-er?^=C@?m,vQ!9000e"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block023

namespace DiskCovering.N24.Lower.B16.Profiles.Block024
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77[8$Wi_lfLI6Wm=P[01N83R0q5KseAO.T[WdLAGCZOgJ0ffE)0F=a8jDh#qFk_E;0Ak$V(12333frt8P!ucz3]1oKD4+&@L-ztFPzEp&Z~zf^49W_x)@^s5Xs!;&6%aE(S?zM(fAqi[4FDLB#8B!u-4_yT184wc64n~10^H+FJj[F1J[o-5t@kcdUbRXm0k/j$h#Qaq049*vFcAu.SOIdCRZuuM1PcJL-Xn-AtO2F~Kga:~X.0c~APiAyl=Nd!78Mm17)d~@vf:~c03g5?6hd1e"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block024

namespace DiskCovering.N24.Lower.B16.Profiles.Block025
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77hvqXeS&RLI6f+-ST?Ll_8QZsYCC,28dtQ#s&jW9RL=q0Pq2#1:f9R0BA;RLChdE5%2+Zqac7Ee)^9y02,qpl:JBzinIW0,~&m3oB#.eUM:Rx9^Y&O007akp+I0M*c-I/1K0#rZd-q;h:86G+!NSOeQK0fe_x$ZauM;_xc~qgg$)z^-2EKUo)].y8,R@12ICO[U;PlAk6;f*D&-N#KnCF-905qA8,R^3MTZdpKpLT/CSd;LFcgMJ0BAv;kc0rD8;0zR$Uqh@FrIP;0SZF801U5z-e.h?z:jG0xk3[rfX1/@z@R2yMOgq[0SNX"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block025

namespace DiskCovering.N24.Lower.B16.Profiles.Block026
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uWHuZcG5^$Y-XeQ~VY6N9hu%dW02r,OMnM2QKYIWZfDBQPw(AHU0YLy5#LPZ;Yk@D0AOjr40L,8?j0@ggUjP$T1:ge$1i!el0Kk]PgP1]TCGY@%7MK-xF:btEU;Q:r(aHeAU;Knj(J!Gvipc-]e8G2s=D;j[P%!KzxF=imJ!+I!F&:P9M.IR@00VUV;~pej%ftX4Q~(o57y%Sc0wRD6EQkrlKu]1V50F;4WMB*k9ua?s0yvVf0AdvokQ^s.L%=i7hy_q2X%K[gf)8eZKp2PsIxrm.V8aX$h~hK/OG,g7D.K7/ki,$q00I3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block026

namespace DiskCovering.N24.Lower.B16.Profiles.Block027
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77@]uVn!SqLI6Z&-V%F*=b.Co:j8*EKnYw8Qit:+$N.Z&]?H06ggyW+!UIqS02fpo1OcKS*Z]p5)fof,p+IN/paW4a1M~z]id&oJwE$^sL8*Y/0M)lx=8AkZfDKH-6eyqu2(kb*y]H3N0k]ANTnx$sH;09q0MT3?[Z5Xh3h.eU!r1tUqW.8X05.DX$OCc!5kY@$K!80FSO?0QAQyr:A^U[82JSAFK=bw02DyMt!+-wwX#oT14QWgf1Y1hLgaGLS3Xl*jjV@cxoB(B+CME.Q&.3U-fEtL101iF"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block027

namespace DiskCovering.N24.Lower.B16.Profiles.Block028
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$W-GldLI5-X-U54q=fJ.v%)^FNsDNZsXaL2)#cGs3Abscnu:csOkbm@7j2QqJ05QyA8EOPVz[:dT=BuYgHUKasCH/*a1@ZtU4q*mRm%s$7MnM1/C.@1+:&3y8RiFbFKp0E_fB,aY?e8Y0KoqVeYrsWXirn8Ym5F/:!UIeKKn5+k7~/p;z_~QB4Tu26iAYbN6WB%)wMr,4e;~!G02?~L%z;Q8U@b$0ITDFcEm)9%z(CL#3cdn@fN3xZgaCz:7l07B1OUkt86prn0f8uhC14vM1H/IkC/de#lK;P)0Ax!g!T@M4OrWL!hGim^07bq40_2M.Kr_LtFx&uPQ4F8_09"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block028

namespace DiskCovering.N24.Lower.B16.Profiles.Block029
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$W-PreLI5-X-V)n@,rnK%?]P.$zy/7Rzqqmnz;Z,T%pl4D@yCnb$RGm_;@dIG0g5sQFQGw=RiFbA?9J+-U@:p/Z(4vctROVN1OQ?&F!_HW10Vwv1^o$NV*wOE0T-CZpujf(6ve:I!UKBH185Bu1_+6eIQIWQUf[a:2/%H@nTh%[w,S)A8-_42F(a%9%Mu?_3a$a90HH7th@ojYr4lmKTmXzpI3P$lLI+@1B=hE72q1tk5CbGc5&+p!00BYU"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block029

namespace DiskCovering.N24.Lower.B16.Profiles.Block030
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe:cG5^A0aF+l;eCQhaWDn=p?OypZ0L08c7;6GFP5c/E(f~1VVXab!vIb,TfC.02C.6jt)dw(xAuqrLCq@X4C@5GaB40v,1W[Z+&GQEIF.;Y3U?j^=w(AHI0YLy50hB(:0_(/sF=TC707c4xC=:Ac1u.^l*FbL+7wc4@nThmdOA?RexF=iX.NyF?-BLhR000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block030

namespace DiskCovering.N24.Lower.B16.Profiles.Block031
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RaG1sG5^AGaEAaiyiXeW)(]_5D1aGlTBQ%6ANl^:Kn5tt3]1oC1w-gZu^NhcgZE4UV8]T(0f;c~7*HY*IfNSkz5phu83X[;rdR,,o8_ClMF1FED~1pX8I&2IiU2UUdJmu;O_I25lmKCH7ytlha7]2E7B&dynTqIvE,lDM;g]KApIW6C0BNHjn+D@n007[?"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block031

namespace DiskCovering.N24.Lower.B16.Profiles.Block032
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77hvqQ)L^*G5^zY=RtBH@-p@KkxviYp(3&chs?*O0A]UHZ%PZekOGYX7SI69C9E_28HBz7fr8TjzyzwXcmTkcPwp&%U[yZv%pkP==Bt,3kU$0]zQ6;00~BNrkUIsSSpXP[0hurn05JJ5]749(a8F;z[qe0(UxgV2x.b6n8-_42wIi*FKn&P^RVWk)Bp;QC0h.t3LI5)eN~EA_5Csa9fQV2A3/9Bb0lNiQE1*(53.CgQQ~,&r*Z;yH00H%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block032

namespace DiskCovering.N24.Lower.B16.Profiles.Block033
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j8Ws[;RVE!AGXP?n=P[02[0&v2[j8;k&-hq88r3L#Fem?90ku]zngEDUZ^*FB*h_C8%pght=By@!kU$0]eSi(o4XDT-UM:WHiU2mZ0kU8s00E*=p+JB]08%k8SAdEswYk1vA^:z?ga()e02?C%e)s~JpaW=[C]=HCMaTf!XaHfr:kU)@!99d-:r^qBiu7a?M1*je00T%w;SMBRK^lb-VL=S0z$*b?Vgvy0fF0NcLqG!v0FA"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block033

namespace DiskCovering.N24.Lower.B16.Profiles.Block034
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl8Ws)-W+ojRG5_-%-V%F*T=+8hKXE900F[Q#02o4~v4Mcvm%s+.fOr7V18;pu0BB3#LChdECGY]Yqac7TK6;NgfDKWQ%6@B.B8mVtH~[XMGk?gl:&3ueOW:V$AOIR9?e7Ak8v_YJ1bIM3%uj@Gd@-wO-GV*~HL6h@+.*WL6c!Z#5fK&?AP0680fZ^MfL5V!R0sjxr7$2.3INdnMMwit0B9._3.#,%Za=a60^,^=0GMjv00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block034

namespace DiskCovering.N24.Lower.B16.Profiles.Block035
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uVrCo~G5^$o-U54rUrk,(ls^LN]EB?Q2B?p%o8^*RNdOvK)B&XdbYu@(flXio+pHkE1tb7!Q!x4Pt?uF_fDLmI0_cW#FfbZm@yFBj4*(hxZT,cN4GDYzIfMqFz5q6-(*n3et/Efy1W[Z+B^sWX1V8]9CG-o?MIZ[BVaD(gB0@#_PhnoZs!=M%dNK(014vB7fHxojKmaQ3!h*mnfK~#+MTLaLzy/VkYKjU41!f2e0Kz~U0Tob~APtQ_1G=mKfNrP^1tS1yAPogr00]M"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block035

namespace DiskCovering.N24.Lower.B16.Profiles.Block036
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$Wi_idG5^DH=P[02c%jPi]kK:?N*?*P?Z-VD3]j9inTPIxtQi0p05Nbk3=QU+7C?~:=Bz2;GJr58ZBTOv0f~G719W5%GJ^.wVkPt@Kt&V)+_^*70~Q2ArUQ7W12hMq1^o$NV*wOE0E;9XP+%K;3S![9;SS4W!99d;:r^qB7xZKm5^EEG$N&J,7S@ZKP?:](R%K$b5CgjqAxr:ag+gco016FC7zGNFD?f59hymS*q96obfG92j&/e*_5p/?~hz9Wh"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block036

namespace DiskCovering.N24.Lower.B16.Profiles.Block037
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RyG^PLI5-X-XeQ~=jTDtSU@V_.?ZL)TBQ%0A9;?WKn5tt3]1oK3Wx=P)@=FL51lXugCGME3[Gv3T7eLNKxjY)1QxK:0Lv2i#s&.SUjP!S17HIJ1fSel0Kk]PLChe?CGY@y(U3p_4HCcvDf*CQD$oIkfD9%AZ~!E;yj&Otz6r%]Pw-32g1u?#?D!QbgrZUxcLeqkxc~qgVwp?VE,i]:Fd[?Z0AMRJ-0A@S00ZF"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block037

namespace DiskCovering.N24.Lower.B16.Profiles.Block038
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RaG1sG5^DHaEAah;#+35D15=AL-%Xw1%M0*2~,=y05LCs049urqac6w6bS$r05KB!7oZ_tA#QJ&lmUwZfYSlJ0gG.1=4yrgfDBB,.^AAL1W?DOB)^r2O-#]43.,PyabyL6FMtVuVUz)Z#lWZoAO=D_3;:3A*bNMzgn5]+gmU8CqW!=/WE1ODfB+5D4YOd_00S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block038

namespace DiskCovering.N24.Lower.B16.Profiles.Block039
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uRaG1sG5^9~aGwA~eFrXiJsAV~[V.(8(f~0MVXab!VFpM5fC-J&f&fBaEC5c7?9E2wfDA3o1qcNqAnm%sRRKc40Agkzz_~QAB8ULR4S).@6Mu1J1@ZwVpbFtoC-$&h3Md8wqyu/xC&C0+3G5^atx_6@iD.^rOoi~7Hy]854hHOa00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block039

namespace DiskCovering.N24.Lower.B16.Profiles.Block040
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$RaG1sG5^AGaEAaiy!:;ekU#P$41f$#7+ag:sYB=i1z,$T1n9?hB;6MbF:Tfm@yU3e0g0G:ftf*&D4+uiQ2__aup~Qy58nZVgCGME204r^hXJ5K3:h#104G(9zy.[qzqqmnfiHjwm@d]Q,~wucFf:F.ZoFI:B8mVpDgeS=A?,r.m(ZZVgqR9QqW!=/WE1ODN12NB(/IK=4afih0l;cf00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family01.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block040
