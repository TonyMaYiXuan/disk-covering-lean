module

public import DiskCovering.N24.Lower.B14.Leaf.Terms
meta import DiskCovering.N24.Lower.B14.Leaf.Terms

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Leaf.P336
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porwA]!SEGeagLV*q3&1$I@o-xYgj7(fL_1o^-r06GQ#@(low]zd;^$N.*/02,J715m&D$pD6+z!rda0?j~v)c~HDKqaUI2.ibP.6)=K(in~gFF~LJ0c+p[UVs,&8_^SONX)z:^Ky=1000-N1OM[%JOBVx0RVse2#5d(tOR0!Ku8Do^KvbG6~F]bAORBq0Ae5k1^k3/fPe.z^Lze00Wco@^1kgofB/GDA?,9Tz5o9@03ZN4F%S~k00_M+^M:@20T2NJ?8gSa015y90F+1o35b4x])hko*Z:*,0WF9SBq0C-.]$t70E7eo]D24u2mt?8fDixx[$&p.fCxxG0DM3D!~g@=0^):7-_jqO/0E=a01!w201H7N^NsB?000015&!rv#6=rb&3HfryWjuwzybgR?AQmZK!5&V0t6x_KmYzh000C4A[w6Y]~[JSt?fc(2mla:A+Z8WydVH#KtKRv004k3d%yrp03,kbLI3^CAOHdY05u@"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G31.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P336

namespace DiskCovering.N24.Lower.B14.Leaf.P337
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn4+]hfA^DqKHdRz3Rs&E%1t1GUC]HCtW5fXS3S.DR0eI(,%&4=oMMV%F6UYGn17iU!(t$-oKr3::KEeSw08VAlbKC/QXi):)Ko/MUk(]c0fZyN!^LhC/kOvI/KpP0&ECazl20(BC0@*[/fOr5d2L1pIjX*CTgMa~P=BHx04ggpCKtnsAE[E;4]Noq@2Ee.&.N+JBSpYTxk4V]n=&)(xAlUEy,@^+*[$No+1mlmuz&s0(fmRSZ[p?+D/r%#i2n~/P3ycJJKVAwT-E,Yf;,wYd]]Vv&fpAT)d.X~@#ElAZzyIJM1^(b[K%oBt0Eiy^h]*;V5~ybgD*pfgEARjSFTU?rLEr!aAK)OyBfu0G!2baT3:?Sq8i(zWaDRY.7/Qo_egpIb01Nm00oXTuM8Up5&,efU1N-OSOZ)zYAM;Nf,+q9D82^sD?Z).^K*R%p6VxC-AOb)n003X0^I~y4^BvVg0N?nHkOKe!Q5~=W]]R3HP!InS0RQOG000dH06!n@fCo.i0#bf;0bPCo0RI30pB51S=Iep%6afGL5HJ6b0ssXefB?gYlc)f=0Rt6wa9z)U00.a;1q$$V1R;*:!T.gqA^LT!2n%]B^B(m)V*mjVL+]WK.v+/;*a$Ij?!oYtKfpnce_Cvu1Ox-OVgLYu1MmPK&@DC~?=s#~fDYn*qyPX9&(I(L2!H=+m-cBLpNN2nfJgp[0Du6H$N&lOf9R,x2lxmvj[Z3la6dpnAvb;uQT;D~Y)AJT000CG1?=s+JG/lx0_vj@00g!V5HY[i]S?QRcmS910R_hc]Xd=l01z;#00Hm,K!AaX$iSyC0006E0009IAO9Q(03pC)mtY0_a^rF200cyQ0D+9e00)2o2m_m3LdkuC0_%iCfJjBH001bz1PnnS0RRLDU;5=u6ha0d/m[jde_Dj&W+B)C02IO9MYrexsKdYrpTGhTe;SOCC*lAN?dSzw2t/^F01bZp]/g@AU/b4kd-S6phy9O)KmY(l:-xFd=?%FKAK)OzAEWq)-b8y(@uc:mOaMSb:-xFVa$Jz_?Sl5Het;4-;*5O=gY*O#$9ir4G#_s~20OoSf&v5r00W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P337

namespace DiskCovering.N24.Lower.B14.Leaf.P338
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~u!4R755sV*o,#kO=-(CCE%ff[h[s1#$p%Q(ZtAkk;/$17FMn^Hv4lVJiLu29SX^eihJ6P@U:5?).jP=&yDU](JwgNK*edBzO9c[S0@]=OvYLe-==Rzw!maFW!&[E&q_L00h23AwNhC6kp^l]*ZD40HOm)%79w!^MC.sI00%A1OG3~Yw!AifH6P;2%uyKyZ@Dr9Uu/60WyPRwC-d7eJ1n+tOzIo@xT/:EDi@=zytQ+EGr2H@y]G;Hvo!%KcD?r1pq@.1Q0*u0T/]8zW-0c&/74u1)2_vU!DHm^KK3nWAvN.i2vt=zyL%E=DQB803t8HAR/F&17-ooBd~Y;#/)LsefNL:]s0jnVGsZkyZ]E@2mlA~fP]b[@ep:F0B9hGNCAKVuy.jI[Tzg_=BjcEpdbJs0sryf1Pz[D0K5PMARuf2@5b7WAb.bQ2mk.ZKmXVQOaK5PA?#o(kiFo70T4j]5BtFxKmbH#e_D+T0Rw3Ve~*9w2nZX0]RV*i,*^wJ0s-ol]vCn.000m+C+O$?$N%)i]Qv*~C-^c=Ac7$v1:gb#0u7)dlm&hM=DOYO(fBM6U!UOJh;amfsvmoMKtS3mKtuol,2n!~^NkF-[Mv,nz9A9Y009zU5N$v31@%$(fP,QHfFM3=5dZy-L]^;Z+/Pe3Va?c^JG/yP000aB00IOa]~QPaJ,~t/Hpl~a*tf_q5QHE/2H(T*fI^NP2sZs62H*eq0D,UvP#,W!o&W*:^NruT1Pz[8^3idA=DOeN,_V^00RaPV001xn2nYxp5B&UrukZ)_z..C2EJ#.sM8H4([~Uz$06+jo1OMZNKma&Q0Nez-Vj&Mee:;yLC;Wt0m-dZQgJA%W=gDDh1RH-2?nLqm001NR0u7[9I^9Y@=DOeN^MnUWcmM#8/m.8C2M6!_zyN[-z(6OD]&#o)0]]:Z]Q(Bh]Fx*^7x)M?x9I#50001i0RR99K3~9K0s-ok003eF5D*YH2l=FB@()g40ssMbfBj%4Px8b22mlBh*ot@303ZNB2E,&7!2kUL-0*v-0u7[21Hb;J]/E190UVf%0[KquhLQjP@y7.#u:b[ED8E2K0%$@"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P338

namespace DiskCovering.N24.Lower.B14.Leaf.P339
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2LuFx9~Te]MN_pt0]_xrAQwVapCMY8paFUcdw@013ZK9T3knMgJJbU66N31Fa]z2$-enwj6URY8K#&XKnuLH-VH4s2!6AX+6tIAHLfWxd^2~is0FXZK^J)mL1)m=$,/q/%zxMzL!~yUh]DMpUks.(jkpRv9fL;Zh]EOc=P4oBrfR_&ikthN/asW*Kj]e0i55E7%0ztHFrUN?/D*??U]~!Sv-sYJufa4G%]ln5E]&=xafB;KZgV[?05.oA25Ejl5Tff](t*:YYQ+)T%kX+yQ03W]rn7k^)VJpSJ;h-=i0=5_~0snpA6A/*r2lxmvzyJdUR3G3V10Un-FaZJq1Pl/oMf_1DyZ].P001lVVif/^]OjG/hLL~&9snXE000Um1Pnj~K);h9Fc2?R3;Ty$K:hBSKmc#y]YXhf*a,/L,MwZZ;EoPbm.Rw4fB!K60E7S@!hk?#3*Z1ig8%:&kI]aB1Pp%v1V97-/0Fqx0tO_dAB3U,2nZPe0D*[IAOIj:kMZyTsK3BL1~-BaVxs:6VJqDo001B$-9vLh1PmZqSwa2+Gr!6N7+K()2LKQV^Ie4;IB?&Uf#4z_00-+U06.%I001krgl7RS5YR)+pXYdq6cGRdKtKPm]V=sz00FY=00MhJ^4.VF3IHH~zyuHg^NqbqXaE4U009FJe_Aum000CG75ctFpZ)w^002xxU-z=82nZNp2mk?INQ3^A00ay;LWOub1R;#=ga5pqh/0.,A^vRaU@:AQE+7yffq()iAvl1*0tN=s0$:0Fwqi3N5MWFr=%8Vp5dkmX2r&/.:iPG[pdiQNzw]?H009FZ001BWegFgv8~%SlC,ejW05AXm[@::8^9_fg000~P002^[0ssD:L-vXg?).W=pduyz^3uIPK@CCC3JK=/^6A^;00zH,AYc-y(jWi-@2)hX1@Z/[AAtP.AS3.%U@:AQ6Yr1?L66C_U]AilL-_A50BnB%1fRa_#00.uhu=$egBz0Q(I9@,fBkNbfrtPJAb?1Y0tNsGUm?km);yw10ugKdfB=gn[Va~LPyqt_]eWr$pWlEre*l93e++:D^Na6DR6j^,Y#-rAb=zaa9snRE5BiSgCvp7)0tkQs3LpQNasKQv1OyCE06@o*5D*YB2mAQ^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P339

namespace DiskCovering.N24.Lower.B14.Leaf.P340
open Exact.Certificate.CompactStream
def code : Payload := ⟨21, "0RdA(1OfmR7Y@:uGea~YKmY(k5,C&zyNnV,f5?rn@x0cZH5..Tpm_IWfv6[qfH(la5RJ%+03V780u6BAN5A^205^"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G32.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P340

namespace DiskCovering.N24.Lower.B14.Leaf.P341
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9~Te]L?LBJa]xj@kO=at0rv2ak(#Q^*ZxL$^4_dnDgZWj08hC91waPW7y^D^0lNT$paQ4tC,=k;kMLJ~hC(2aT%suu2F4/*0BnLlF(3wG0dfFl,GD)mC/q4/0NH=s4nQK*kO(q;0Bpb+zlZ^lqKg7SBnrFSZU6uR000Sy^NkHn03i;$0TF[$-I9AhzyJV)0dep8^M!eQ01@B;AqfxwjPL*e5)SYA;^1jj0003GJOrmP9^nKy@8.Tx^ELD]fB,+g2uOhdB4]88@xyx2h/:3H1b@Gtd53=i^Nn5zLGna;,yi=2E&w7s00=[:e8fv*0051HkNk)L^5yNsi3k84^NqDU004jo05^_EGvVL:NJM_31-7b_ArcV)VgLXCAOHXYfB*v~002UN1OFfZKmq?&0bl;A000nx00JN+^BeDc1b65E[#/ByLLwqRL-uJC00-mCKtKLK^NopsAOIil01]#%$esow.RT#q^MCDo17HRn;gEGalki].02qWs[G^,Bh/hOt^2P2uL@fd(WPkt!ybwf0#32zPL@h!p.NyE2KnMH(0DwdQ-UPVY2pZ,L18^6dxCBIu0wP8NNB]rifB*nML@lN&[4Mzb5byq.XovtcfB*mf00003Kmb3)002lx0E8p_=9w^/A^e71B2Zui1S9$Y.]$t9]D2bwc!2-100ICYA^MiA42Yfv^ELO301bct^K?MUA^gWnkc8kM=8_2!5D);X0^6ls"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P341

namespace DiskCovering.N24.Lower.B14.Leaf.P342
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~Te[L@-GYV*o,#&.RFn[+S54$z?B&],i#LQ~+%60B::tpaP=p4gQb]v.UTpzv^#E1waPCAOmN_0+~QpUHU+(pb6suz@6f=z=*?NfeA1M0Nj8LC.km60l5Ghk6-wa1F~Qd,C$XqSOaAM1sMSYP)IlAMog1Y0006Rr~m4Z^N4Lc007hfzyJIo004x)^M5gX03sj*ZXy6c7/Qo(KmY(&e_EK:009a8^KflE06+u:.N!c[KnMT,0Du4hPy@%Z=BlY7A?,#bAOJuB0001r000p&^NL@hh!8)&fJguU]D1%m*Z/@k6~o]EpaLQgtUy4ff93:_2!Q^mKi~h=fWSlm0000RfFc1Qf5Tnk]eS/n0O_+EA@5NJ4]88FeS.v2,_4#V001HX]y-.o1O$LTKu81tMFc.s:i?0MKmen?005s300[gk^Azno0SEX0]D6P_2mk-FfDib905eI)0E6=1=k9UsA@61,AR.5j1Ofl=Kp+4j000f(5CM.;=[CU^1bhBJNB]%;0Y5+hKo9:2Km;rufQS$PLH+-zKu81th!@EF^H#jf2y4I+5&r,HAOHXX0]-LR[~U]d2mlCofB/X9fB*YZ0000HL-!T~^KtDw06+u,6aYX#pS=xQfHGrV69E7HfPezv0A$b!0N8?b0x.vp"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P342

namespace DiskCovering.N24.Lower.B14.Leaf.P343
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~KV@MMEPZa]y8@AO_Tfz9m2hx]LsQcmLEx$OA=wFrxrdH~i=U$PF+BCQJcOlKypoHbIyI?8iu?15N:FKm^^O=I4;62+e:GMH10qm=1VDF/ChkYy%Ad08;NL5Dg^&14-lfV!$^Xs0Ne(1ZP0Ryd)X)yB.g^0ssIo000CY1OM?:KmZ?B9!dZJLHhpyA^L.&0w6#CA@M:eU;2Y/[~W%v004]gfDD*[1^Nz5-s4.nHyYq4fCLBt^A2r15C]N/fCajM0ER*y]zL!,1V8]kL-wT-K!88~=BjdG01yEW5dax5]+WLSXaF;,0l)wL]]-X5MS!4(5fT6R5g,5%0RQ-[5C9Mo0L1^yMSzHy1@%Zefkb+6KmY(h000O603QGBN&o-t4*&o50000(00aRdfPt.61b@e#xrhJ&zrYK%Kk#e*^6%^D0ssK,^NoHy009sm0FeR!OyEEeIsgCw2fyS26m7r&^MLI[oQi*c^1+)s007~;0tR_BAE4p?KofiX?xyyj^NaPX^M(H=00+1K&yWBBTtHwz4IpF;[~UM07T?XYa(-P-AOVe/0k8l6^Ns0z000OG^Mq~809yS2^8xKV2t,6jh/2J20Eqwq^Ns6d000ET^NBfp5Q/^)AOs:n06*jcAdmnK=BjdL07MCQ0O-"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P343

namespace DiskCovering.N24.Lower.B14.Leaf.P344
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9v2S@L?C5IV*pY@kOfvyyM:qnX@0?r]Tk;q%mGh,F~8~+en4sf0aAbr0jLTU0K?CBIbbR%c:rpFK^X*Ca0;Yc0AgR&82/#D!ULrMW,AefV6vGEF=OgmR0B!;0yBUND@9i~0m_fXbD$h:paUHM[58bo7+w+$09@a45C8ul001EY5D0)z^Nr*=A@716Kx9Aw6MPH/0EmzT^M:uj1ONkn-1B.r1qgrufR_&&]Xgm?=Bi7~00Chi08s:h1SB8g=*n?JAOZqE03aj)1ONZ:0067t0FnRzA=D&EkN?Mx0006207Jj0fB/YqfB*2(O8[@&^NrxVpa1^H]o61&^Kc@D06+vs.N!o~KnOqo0E7SlP(%PE000OyKmQa&00JNY2%,Q46A%CZF#rGo[~UyffBqn^00aO42^xe]=lX%[AN4;r1VDfOL.m3x01y4ZfC_Cc1Q37#XNmxbY5)B_A*4@M6Y&4/009CJ]6FgeH~=hE03W?o)Bu105c3cz^NrDN^J)iM0dN2h]y+dg1VDg4JO~5-fB*mh5JUiA!I0X#Ydr7%13&,%]t?HHx&ne9KmWKhKmr0H01?Ts0w5#+:H.Ij2#J6c5M(y6009vI0TBQB5fA@nVgt1Rh--wI]6toONB]%:KmI?O03,y&1Pk-0WW)pjd]9IH^Nr~Q00+C]0$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P344

namespace DiskCovering.N24.Lower.B14.Leaf.P345
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~Tb[L@]MZVgOP?kOfs:e~MrNFCzdSs9%W*=c/si4HxwjAL#~w^4ad3(SR,A.N:Mx0XV/G15gX5aeyuIs3BMa09*M6rU23N09Y=m0SB=(0SsUZVJwwN5/j)&Mw$R/fC~r%0#X2E8BhaC]eU%K29f^wB:)z%14IF@=Q[be;0F):]sbYS(gJ[VAOHX%^Np[u00aObKmY+C001HY0,Rt3@5ctt*g&ZUKmH&900abp1-7Xdzz@fcRpKa_cm8kf2:.]DfB(pU004*(07!ud)o37ywBP/_05&K90/NJG.,h-])c*hf0q?+!Apj5nt^I?dIDkNb?;wKG4^l(:NB]sN^Ns5K001HV5H-i/1P2fpz5S?f5D)+f^Nr:[000mW8sh-FfB*mp0tj$]J,[1j0Du4hU;6LZSRw/.^NI29^HuFzAOLIs06,uA1Ofm80008q0RRaA5&n+=zxx0Y2#^n,96.@z0YDG@0s/qM0B[qTkO2Y!0Wc5$69E7L0st5/5&n.;AQ1r&^Bw*=0RbQXFcJU&[:;:ah/~6~e~.[:Kma(15C8pwfB).f00D3BfDD8H3#W.*fYl4YPyheG^4,@[0_ufB5dV+:5CH%n&M*Q200.!f08~GF]_BLcJ@0_;0004Fe-AAe@yC9hA^rqI^NojK2mk/!2w$Az]VDSj19o~p001Kh1#.rY&p,eG00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P345

namespace DiskCovering.N24.Lower.B14.Leaf.P346
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?P@MKvQLa]xj#AQwkgZxWyvs;7i&6epb#AO:83cmGiy3i.#s29X~;^D*z@0yAI&[;w1o6#y9DfDB(C3KaoTkLd!apn?~VMFgaUgk(e^0Aj;X7?nvoDgmVcBR?mixCa!#0j9vPKfnemH_pV3mr,Cy04YU#^Ns9W00030^Nnsi02W_UAPE2f0TBQI8xQaD^KtP!07OgwBt*afI8XopL-wH-Km:o_0N;t+z(5E9fB*l(0001x^Nm(S0RkWIz$X9z2!H;t*Z/:J^DoUi06)9G?gsXv4@J7BhyVbA00LkWzsLka;*Hri,~j,S1VBe0hy-v4fRBm*1b@elSO5T+2ml,X0N4M40h!.cpJ2~2=BW^r^KxW706+[:1OUJQi^=PucK[2H]_2Ey1b~14i2r~9m-e9(]r~?/NJKz~B487M$OJ$nKm,JT]y+do1V8[(L-wH)e*gpq0soF%zxx0HNI(Qf1O7k+0CWI/fRFG11dsp#2LcF)fCz^z0wQ1&5CN6I^BwIz0RRvW&jJwupa1]:guDCs03Zp~]ts]f1O$J,z(=c9]vrc2f8dls06+vt:-OcF0H6Q/5isxolMw&@-6V=o0000G,~PLB5dZ)X03.K~0]]Q?0000W2m~o[^KtDw2S5k?2!8+oIDh~E!QF,:L@^b]L[XtJ4*#q~L@~x]F%b_)h/[665g7/W-!YG19],2@00961^F8f8^NcM!00e)(]73)*fP/sP!~g(91wa2&^NrCwAp^e"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P346

namespace DiskCovering.N24.Lower.B14.Leaf.P347
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?MMNVaa]xj#AP+ZSzAeBHGb]joGM[jKKp%Ji0NVe(Hu(T(cm/Wm0NB61HvT^plm~JE0lc6&fd5Ff1Dt:j0jLA!$N._rnl12Ws;/$-KBmK2v-(yO0BxWTAE*Z83bJ4W;4S*ZFbd=W0NVf[z:sg[PH[?M004-qfRKcM8]Ien06:5MU-qEyKfnL~KmY&$2m&H700JaFfBe/U[cwc01poj4Y5)KLJM/(A5fBj)AV2:W=Bi)q5C8xNf+KZ+0G47N][dd=]8Rw*2#Ej(c#r?q5da9W5fTp+f8P,RYZJfb]XhTzv44O6@uwKlfCz~l@.!FB5D?jY0TCbo5&!=BzyJSG0000Vn26pY=;!]yAOHX#000620ssH.0010dh_1v-]lD(eKmQ?l00IC2]~!Pah5$eR00006zyJP70E9z-^M^cGGtdAH]]b2h00fTf0g-3N=Bsn.1i(N3U;2c?Aq%VmiSQ8wkO%-f000mF00962AP=hL]r~j/L_W$#h_b);fB/vL@jv$@BmfJCCL#awVjut@A^f&(0wf$LKk?~~0H7cOjD!EkfB*l*0001x^Nkin0RkWIz%Kv*2!H;t2mk+&fB+DHfB*-l004jpfDn^3Bqn(M0K6gqA[k!*VgLR:fB*gr002_(0058hhzyv3haZXn00093qnCfD]vZJS$00uszvhqpzuo@]fPg:%4;+?U09q"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P347

namespace DiskCovering.N24.Lower.B14.Leaf.P348
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?MO7mrV*o)#AO__)]9E7$X:bAdL,nE,10MhCoBnm6m,DCt$Q1w:A3z2@/UTuIDgZGHfDC[+5)_ecML:+G^4QlvNq]K:fDBX!0v.pL*^trPHqEPO&x:?2EPVh0&.84j14-lf$N.OG0+Ry*MF23MkZ.Y&^1QGd0Dt0$=A^+1009sH5CDJB^KI(9000B~h/5W6L.n#o0Gt3s0ss*ckN?K5fC!L)0E9#W9smFIh/:T][_wel0t5iRAPNEi[:+5200cyP[T[.Cuo3@NKY#!OA?,pa5CISxU/tni5x?oO-1Loq06-o303ajyp&a5MNO@0-/s,k7zyw5p5)c9BfB(.]^NVdvPe1$L@#lXYKmY&-=2UShR]#NBfB*mg0000DU,*dj00IOz]qB4q009BsF8Ba_0zd!&1Q8jofDrK!f6#~kK!5,UEC2uq5C4z/L?_Z:A^v.!5uzXh5fARs/zstCzywG;5fAz2h/33iGS7IJ1Rwo;0RR62aE^_)]](-m0s/xG4gwJX5P$#xg#.tX^Ev8w03ZP!005T&00^HP]Mdj1?+JFj^BwieLI79)06,!C0s#-LApp&AfLj2F^ENFz5Fr5#fQSVE^Nqzt5dj~+1g8,YPlNxt0zLn]00AKYOhiBDA^L~R.u$,2?uhnzU;L(PfB?UX^L6#b06.Jb5&~i%!t3t/fB*:x00F)A^DXT@I]*+5C-R]eBme:eFz?8Z0058u03H8W[Tzhz5)c3XkbnRH@5dIq;)eX&01*KJ@lO7(0-m7"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P348

namespace DiskCovering.N24.Lower.B14.Leaf.P349
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~ut^L@]VcQvgCkPz6R]d]Q6,E06&D^Iq^P]*d@hrU1AvfG+s~)NlmxX=D+YU..#HieL:MFa?T-0eAe3XaW./Fa@6.zzIKMfj%$/Ni:*AlBq.R1-zl[vVdkl0W.6YeSkJd2F!poN&qgf7Z;WN2;qSY;Gmjn0009d0RbEU&-4J(fB+AF009U9^NrwC000?PAOH]m^MmiY5FP)B[~UR-U;2bkA+cTJ1Y#b7000C3^NcM%@.#dnZ~@1Se_Du6000OGec&QF00aJC4*%/[001BWA?,pKfB*d8000305C9SoKkEQN07QHK1V]h[003*isP6&*16/;9fB*o1^NqQa000N;$afF[K#TwML.B;xKtzB31V]h[#6SK,^NopoAOIiV0uo:%iCzdI2EYH%0tMOt0YDG]AV2:=L.j&1DS&@d1TYW)As@$%mI5Gx^N0S#YqsJ45dz,uARFCKL[VP%DTsgljxi7b^Lp*oA^xRo]6ZoCzyP2BhyTz,,T(6#000~LfC%6KfBOCRha3OY2#BnJ2tf#,]D/SvxCnsvA^PTS0EmXf000n)h/:6I8-F1iLLvwvG_r&s5Fy9@u=cY%k9X8Q0um:P03aqJjo=G)sDOY7j[!2RCLjxlf9yaafdG(*co2v8hyVzPf*-wq0wgA;ViEuVQQ!aq009Vy5C8wDKmWUyKVrNP!~@6L2t*bu0cll"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P349

namespace DiskCovering.N24.Lower.B14.Leaf.P350
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9u?P^R755sQvfnVkO=X*zCuU:s.Z%o.N$O^]Np^X.?Z^h0KI;@^40MK0qr0H]ICh=4qywfU.-oh2-:1Q=6rRH2Md=2Ap#Qkp=CsRG5]]YU.-4~2-/~~fCI~=6J[L+xd1On0mAeEfgs.+,Y!&ufFImR03-#gLJ^M~bzlGj0RRAR5C5nD+)=%CAc5cg0006e=A(L35fA@Y8vpMh0GL1k;-r30mOt.R004v[/ichTm.T)n58m(p=jnml0003X01?.91AC@s=BipPf4~BN06-/_L.Tbj?M3#Tsr~/^lrzjk)&I#1U-tMC?8f$-0_ucI0000XA^wA%cl__l5fTsr^Nr^CcmMy:^NkhE5)nY_6#xJMLL;$$A^(JO&O#(2NB]r,hv)!@0000G0095U00Aq2]~!PY&Hz9E&+q?LU:Jyi0TCfG5itlL06%a6Bme+_Km,Itz/T9ZF8/NtVEm@X]D5zN2nh%WfS8DY5b+==01zNEBL9&9FaZD&zi.H(]]R2?^BTvK[v3p]00cw7]y+pogg?iPL.^4@000C[2nmQ(fdByj^NVde03spX%ub#Jm5DpLKmY0j^N1_x.sl-gCLjO*^9_9x0RR9WPyhk^0w4eX,~a(4^NqEeG7MBZ=Z!V+mx/&;=c+sLARq((0suk)Bmf[sKmY(B0st^:Ku_mF^NVdcfB,ff,~azGULXD+03bplXZ~OS]]RWK0T2KY0mY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P350

namespace DiskCovering.N24.Lower.B14.Leaf.P351
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1Ofzs9~BP=G(-vMa]xj[kOMbhx8)Q7w5Na%(GQCfKnC6a0N5_30doFmF8)A@kOpyp0epZlf&P&60~_xr0U!fq-]aXA=&RBXlk)&wfYxLM8rqvF0tcI00K32&KR?q]5=Y_cnE)3MP!h,i12q6PJzx#2NH@cePL;rH1OS0kL-?$rKtuol0YCr%^Nr/aKm%^A^LcE%ns52viQn_9^Ns8+e_Dh_P(%OD]tGCC1O!BXKtxCY1b]#ONCW=[gun(o^C(:a^M$QK1ONB?uYUvl01$YP^HuFU0Du4wm-eC)f4~D_]r~HG^I%-SV;Y2-0sr6t0@kEVfB,Cj0LTddiGTnY5di/A5D)+m^Lju%0f%q*j!*y0gakxD1Vn$_0B[+3=BtD4NW;$:^L?0,5HSP_0Z-$]0DJxf2tY&t17g4c:wo^NkNyAu0096*rQhm+^NsBw06+Lc004u.NCHFz0bD:p01yB2=&F(_VkQCqz(4^41Oqb!^K30V5dZ)?FAx6~NB&C=fCK-l]y+cx3.Q6@9)bmX]uo9/i~s,!00-mH^Ns1e^NpoE^MkDWAjkdxKm.g95D.6$K+pjafPe4+5(GGj,~a+(2!L.)5dshZFcANc0T2NJApwvRE_H/mfCNau5hDRO01Uza,S_WzKj#7&AO!#YNB_;NfB*nM1OQ[%BBroR06"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P351

namespace DiskCovering.N24.Lower.B14.Leaf.P352
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p)+t9u?M=L]ugsasWa?Pzgt1Z?A4AEiC]a]Xqo@$q#_T$?bOKDS#^5Fa?Kl0JnejJs/OpY5;qj0:FRiG/Mu8xd1AFfKD(4fK&r1oL~!lstEP~z!v?M)bRnRkA=Fp29WbSxWE:m08]h-c)+Sylmw~+z%rl)11kV(p&-Mr*)l_MzyJTG]]R2?69E74009CK0zdNrL-wJQKmZ6p1b@qrNB_;t0K=[7K^Oo[L.9feKtKRM^NrC!002Ns]u])/H!uJ$0bcK]0RQ-@5C9MoPVoUC[:p]IAQ8kz00960^BwL?ClN6ZC$qc&uuw!md-YKN000q(00JNa^H1$u;qDbZU@1Zc]DA,i2nm3HfS3pX0D*[M00]p[^BwiP0T*_wA@8C@ASMC-^Nq7V0003Q]D1%u2nhfGfRF$H^NowQ5Cnuv1_Fdk000KS01Jo@h9(]W0058tW1Ih2L-wHw^Nopo^NVdO2t[A[Bme*azyJh*0ss&*0058x^M4II1aA_n]J-PJ00N5tBme*LKmY(D000r.5Db@m^9Joi0ssKlKi~iXmw*5+q5=G6f7KuQAMgK%0T2NJ2nTNx=Qj2#+#mvq^NsBg]]R34es@QX2#5fJh:!e$026os=&F/0,~s:tfB*QM2!RO+&8L6:fQXNOfQXoY34n+Mm-itXfQSTmKk?rd03ZS+@5dP8^HuFTGmrQGLEZXdA?,v+AOIvG5QvB#h/hm$^2T-N]yo3]Kz*P8A?,p)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P352

namespace DiskCovering.N24.Lower.B14.Leaf.P353
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M=G(-mJQvgy$kOMbozAYF4W*h*0LO!TjfD-A(W&FZ;!ug-B]z5PX?ris2&-hr9)kp#pk_w6/#sItj0X9G.NstM0bOJnp7ZK0sNCbGm0AKO^([dzHhO.;u0N9!:qyU,tT#x^ApatUq4B!B#7y]%20~&xYu#j)!jCmqr03QFM=&Eup,~s:t^9_7fiGX),004-y5C6r8@%VP05E1^X=gM*I2q1]/0TCep5dV.=zxMzT002M#]y-.o1O&hTJWK!p0U:vB4AB4p0Dt=d,~YG;/#JgLgqQ#S]DcHVr~rtULI4f@^K0#1W)U$EOaK5P000Ou1b[#_2pGTscmM$a0zd!$#DBm5NK60!002Y;^49GT[3M0W5E20o=gNZZ00bZy009CY03Znf=&OP401p4_0Dwpc2mpYX2*,(l5P$#b$bbL]fB*:p1?C^j01Lfh0UznW69515F%baXA?,vb4-^hneBuES0G]ut1U6ZKM2ENle?ayo^J/kt03YxF/OHiv00OZ8kN?MezyJTR0Ac;./YP$:$qWO(fS3RO2:.]9@wkU&0Dy:hh$CnK;f;J%00A%nf7AYP6rx/(d4Kn0004-r01$kD5Ca$h3jhEiK/1$W2tovhflL4ZfB+DPhyVZts0a56005A90SCx],uj3D00aO5KmY$C]r%z~ppeJ/J?um@sb&BG05CN"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P353

namespace DiskCovering.N24.Lower.B14.Leaf.P354
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Ws/:L@]MZV*o,#kO4$id2nb1RVV/aksi!W03vb#Q=]MN(gI8YKac@cG!y6qRsR(M=&Zf&5/H:2N&t#Lz!iRwQh-!LZccC$0RgU#I6xH@)zSc~Vn791lmwCh098N;6(9wpfN*^*YoHTSBEt_n9~BQ5[kn9001FNOfdgDX572P]00anr1i$0_5H,L6*bo2!fP,K7Az?.1fB*gffdg23kwH,a7J(p.@y6huZ~y/+KRm/r0003A01y0t[2Yw2011EpkN?L^fB*P?004/HKl2Cx074/n1VjJGKm.qtKmY&ZzyJJ95fTjpAOs:_06*j+V32;of&h1L004-x0%8+=5R.;FZ~y[k0Dwe7=BjbEfB*OogvN1x5CDjn^Nrt40Rj*JAQ1nM5fA^Y[;-@J1Vn@pNIpOW=5_%^]]Q_sFc1I]$V6uW00=Xf^Hyy.0DuSx$N+$lfDixwA?-I503-d+LJ^M~?.V%1h/2%p&1e7!lSTjiA/m%@2(^zO^NVdg00U$H*=;*jAY,U*]y+c%Bme+IzywGD0TU1r2#5sW=Ba[103a?k@^Xsm5dZ/I5C9+m0001u0003o5dstsA&&q6zyJsU00R&a03cDIC/fx[5C6md2mpYH*;0(n0Eh&Y]7iO&03ZK]0uTWJ[K,@Y0EGMh@[m/FAV2:P;^-;+5C8xN.](pm00;9u]Ioy,kN[-k0005YmvZg[cm7ZK^Nl](fB*qs3J8Dr08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P354

namespace DiskCovering.N24.Lower.B14.Leaf.P355
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~KV?G&Cb3V*pY[kPSs(f07&lsYd[G/,-amV*paWU.!Yb0Z)JYDGUFM&-[kWQV04$pbL[#Kp8+7Oqc;m$OVOfz!dy^SvUe=Kn)+TQiRD85g.cxlK=i50Z*U:Bm]*30AWA]3](V)8vw&V1kcz5;f_IgxWptG6v8LS0wO:GA^wDJKmY+C001Ha03F~Y0w56r=&Et-AOIpC00JTa0wMqMA^L/D*nrLe00Iy1^M;LC01yBX[2YbRa1#*!zdyhN0sw#n000370RQ_e5C8_O@*H,axC#J&06+l+1OOrc00AHX03rZDE#L$IpaBB@10Vm$0RQ,a5C9MoPvHR^0t)dI[49jA=c-lH00]5/$bbm^h!B7O[~Cmp-D9+7H8RcqzyJUN]]R2+^9^;5tN-w_AP?vDzrp$r00aLXC9!S*0zd!%Z~y.!1PB=L41xlPA?,qDAOrs(1AqDgfQSeH2!H;lhyVZx06=/xgX]nR009CY05ACf?TBWcAOqX~GvEXO0T3V%-=BG=005W.^MCG40uTWIhz9Tg01yEH2-d+QO#/ZC2#Ekh032(8?6If5unGWw1b?fScmF?H0Rj*JFcANc0T2NJApwvR1VsQ4hzNj;fQShI0007e7!/;n5Fmec^BwIy&j0[rfB/vG]D1(MI0*/UKfT_oK;H-XBmbjYKmZ5-004vp]]9,Q]u-qQ1OM;4VgMij^MCC-03ZYb,T*)#01!a^f(,^DfCxYT0-m8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P355

namespace DiskCovering.N24.Lower.B14.Leaf.P356
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M=HAEvKV*o,lAO_=o]#rZ%)QkXqi^1A%]~,.f^Dym;?k52m%mGMWFa.05/?6m(Fa-og0g3;WDdYf=SOm#]$OM37CQJcOB;NPTU.!Yb)BqYjX/osP0ZnXb0H=nT0AiZhFrWgGDgs3SfMK8pXY2uu0Ai2/UJ;y-T=z$j5&!=YM7#KK000C!^F_d11b@rTKma5F00ck;i1Yx24R[.b^Ns61z4Qh700-m:fB*hK^Nry?0u6s_0L4N60Uy]#8~-!d1VDfQL.9fiKtKRM0tUPU0AK(B]eNd10uTW20RNBx5CH%n8t;)D000OGKhTYk[k(:/fd~LM2!F=[hyZ^;]5T1KBmDwdf6f2?kbr/Phy-KDfQSJIn_86AOdtQgfB*msfB/vL@jv$@Bme[4CL#aw,~aw1001CgBmW]GfEoe,002My-/lk1NI(Do1Hb;P002Nm0Wb_~.N@c7uf6~O)&3wn001CE0GI~i=&OQl!Cw#mh:!pO]r~@D1OX5E7z8ow],?)^3IG?g0Y4A@[v1-b@kYdrAP=j/JqQP2]uum()Bpen5da5&;q2[?AK(7_Kfdn&0TB/&L[(y406@QvEC57/fB*mg694b!0Ra#p5E1~805P8cAO9dg00IJF10W?:LI5B@,~a$12!NOdKuiU2^NqDY5DtKkF&O:-5)l6E2:_2BP!SO!fB+la^MUbz^KN~+5ue[wA.#h)u:b%O01?N6.?UQfmJ^T)ga80U2oL^ofdBx2^NqDU004jwBe($oULqiZ5daYq094."⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P356

namespace DiskCovering.N24.Lower.B14.Leaf.P357
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw9TyJ;HAEvKV*o,lmB&@4ZY:_HX=&qQI9F2.aR4%3Q~x0azxq/E^40DGod6hxN&qpxP4!R+^KyAT3CVydQh,cQpb[[UYBd0ii(#zQY5*xFz5p=v0c5_wZ~#-2i?4&@iW+:2^NKAz^L6$+;r,1!B(V[L.RAb5KmbSo00e*lF%SRThyX4D(HQ[kO:z(ZNJIb#hyVcq^LzbL00]?HkbnQk@y7cmh/4%-2oPW(fJguU:VN.N1Rw$5[ITS*GsOTq^Ik15[M:~901f~D2nTQgfd~Xa1b~PLhyZ^)fB*Ra-sgK#KuiPwe*gdn[=2v?009D906+2&;^k3=^Hz&Q0DusGC-.on]sa:5f6f2=gaBZV2#5Rxh/2$IK3jkgeMBGt5$?biFaQt%^K^V?cmK#khzJkw50U,%^Nruc1ONyB,_A&!!XQ2W!XQ8Z!ayJYoxk7z=en_&cm03P^Kb1y06+),Bfx+Fzq@//h:!pBh:!p.n1_!H=elwQhyb9900Iz=67TsC#6=rsA,F@D1R@ErKnO$t"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G33.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P357

namespace DiskCovering.N24.Lower.B14.Leaf.P358
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4+8]&As!VGbwws3a]x0l5CcP2-CeVX4qys#l/A:n0fvAqe_=@Pj[RQ$pfeBvoP4SufBeh-0UkgHZa=KmAPa!,5g,ID41l,*^1bc.;7%4ZeE:o6fLSmPE+A0)0C:#EDj)zPiva-p-66kIAiW;i-eXA52=Gt42VgR2hykCFW-4u,AFl?sU[RCpF;oAAfB*gY7:ED.aR2^u0000k000RA0S2X:00650/m.3c=9+E]h/71+fB*e;002sF00b=o2E9/Ld-kCdr~m*0@y7P0+z.b)001Fh^NqD!^NcwA^JMkA0-c(gvhV,?rvCv3[~Uy^T[::--QoMv8vp.QfP;=DK,2&O@xB([005u/00ddy]w4qb0CWHU0Oxmr?e@MbEIVW$yZ[@J4Op[5^3mr$AZ!2s4ge4U0RvDVkaJyv003QpK,b@P1RX#i0S2G^]~yNx5D+#00000mfPjIhKmWkc$N&HTfB*msO%R7f004s*A_kO9)+OKo03bj:2B1J30K=;T5e=+WEhXPDN8kV/yPzP_yWfBGqul[p0NwllYu?9:9,t5)gHSKv5aWM.2!]aw7LxA:0;z-u,~a#xKmY+F000BjA.$nuq]Y_oyZ]JA00.hy00008U*I6rqu@uP0^EjDH6jAwHR&)A2(cL#$d::K-t:)LP#6$3sQ=7t=xQ/94S#q;01yNOAZh:r;j#T(0uP[O00s0B1EOF6MSHNoXaE2LfB*oo5fLbtA]F%kMZSO]2oJ.WkD&-U=9,9xAPn)&/t6/bL@~x;k4$(6L?@Llv.m-g7Jq..^NihOAR,Aa0w0]703FBzT1%clOFzIwfB$$S2nd1~fQRQG00D7-=2D4u0Uz/H3!op~K)/8M^KR[!01+0FVfhl!AX*;I?U4Ayxc~&i55PnKd4~7Y5it6YAOPP%])8wZbN~bY5B[?c^NjAK002,N^N005aD+hvDgDKO009zb^Nc+[00LeAh.CgIxhDC5Y5/rh]7:)=1yB1"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P358

namespace DiskCovering.N24.Lower.B14.Leaf.P359
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~%)5R8/M,0]_BcAR9teK1(8,qS.V,CIKWbfC*p*fYZ;UGsFQ1ve5hhS%G.lAU!m-Liqq06aHWbH!Lmyw15r,pnm[Q)Dw?ZG63cO=BX12[PV/P0Yx;cZ~%j70mbP6[yd7&V[K,v01?NO0,z0$A@Aw70xtj;0Jr~OH~.kj0TTTnfLs5z:@80sk7OLb3kU(R3LpeTo&Q#l!8c3~iGm4m[yjvx5Ap:s[H]#6*MK0IkOC3^GZp^R/0Grj1%zY=7yuu;q=ctsAYh/!Oe;Zr0TE&@0kJIb0(._fuTcO1bHD%rFaQ7oeSm[y0dNzYMfw5?Bmw]dCIA2+Nc#Z:7y#ZGfg_6[AYcRl001B$0D*uYKmd+@L-wDO005Ja1Q:z.c@jn%KmaHL0t@@7^Nle!01z;%5C8xW0f+!l[~(/6^Nr)nP#@:.fB+BRz.@](L%-vXL5HS=cmMzahya0!!2kdN2nZNRhzp1e(qJH9(l9QITmS$7cmMzk1PB.3hyV*HkMIy+f)D?Kf&hSl1@*$F1VSVN02U(xFA:lXF=JynItJJXAjkFTqv-!.0Rtbu000632m_lfLPQJ%Kp+q:!4VJuKtMo1^3oA_Vg:qNAb/nsfq(!2!N7ok$V0#X2El*sTF;Lhi=*egTc9As8]1$x.8FY10dDPp/og3pAoLOt03-&Q005#o^GW;ch-jq_XpeP~9Pa[V0ssI^1cW*Uh@r,3h/@=34fnu71~-.!^DoLh5E9,0gA)J][@TP:F;s)f5Fii[K);@XK!./p00E#N00MLb^4/XRVh8vikPrYML4Ym~0KUJ#0R]j,o(1~,JG.8csvr)(2r&iz/;X?ZKtRXuKmb61.?TUc=DO4,5CSZZ0tO:6]]sR7?aL3H0]9:6kI)ccec#Yu-7dEbAO6A+yZ[~Q00.Z_000OW001ChfB*1Mpi8?~Wf0lmAOHXb000AGAOa.L00Ufp^MchhLYzPU9XHGX^NsA=0008B^Nm0pgxTgFbp?mcf]1^$-Q#,r000^I007%O2mu=b0N1d97PsI2C@n%KRJ#ZScmMza]omc$=Bjwa001[6fddbK0s(ar0t5?J[~E^W,eN*s001?;i3oQ9*Ps9Z8UO$SpMVGp5D@kj^Me3O1:Axm]-&W5nLDh506"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P359

namespace DiskCovering.N24.Lower.B14.Leaf.P360
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9~%)5R8%G+0]_BLpa(,$r?#jGr~qDyR/-2wiXZ?;R8j%@SB3OiLbde(6@h~#z3K:/&IEY;C^@@s2zAvO^FQryX=C8]00p=KL2$qNfCD_=#-[sO1on?xasd250h#Fm0KNm@2fjdQKS(Yh0l9!zk#+p$^Iscz%b*MQpbZcnmcRhD^5yL@fY3g70qhN&a_Wk$,?eup/=%db8UQ1oUctCPzkl=m04DoEFP(ol0VnmwUtj@c3%CJav=!zlAPt_o06%?TaIlbKKq#[n?#K7AfFL3]#0X5jkd-VJ]F#TKPeBj/C;Ws/kN?C](;TIg001Dv00g[M1_-Dl]yF]u2r&Qv^NRc/0017_zyxUU00dKfBv$^cVm.%:kGcX3W4ZtT]9Vux06o9^2,V?MD3AF79RUCm[~U!P]2:vm0wPgQ1t3_g9DD!##Q*:R0RR9%1^R;c20]V;=DKqW01;ms]y=M0hyVxwAN(HxbNjpmKoI~02p^8Ds03-Ph;CR$2o[sM9]:LV)C2;lfPjBv5C8-u]sE9Lz(PUg00%$6]KNqOA&3wEQXSSr!#lu)Fc1I%1Q0^2iD&:M[N0~1A^)0-5+~pQNB]r-U/Rp_5C8m%000dz2$3ED2#AOPDbNrAJp/$m2mpwbfP)zdUX!qHd-_QpcYJ,L,]2s_KcnE?./p[WG2Gq#FW2Y=02l/TAjbUwI.NnL^No!p01:7k7]kB,00-mGK*Rt5-A21l^No!/K*i.(06=S%0tO%e]]sL3@z*Gw74c6H06:9/fB(pG5CjAaVgLXDU;3nM06+2Y03s!x0C)hXY[*XS1?=p!67K*S^MtKsfB/)z00))#]vQAU0B]HY4bSiZV_F1Eo*)n)0_w6(lyLxo5DkBi[gnI/AVCliU%&te00azR0engX^L@oEFa7[jy6+V-0s-b[zrVr)000ZW^NkEF00lS81~,5J0H*%^00000AjaST.M?N80tP;,0?lPAAP@Mk2o=FCcmMza00J#[00*dm0UYoER15$BF;I+4^Ns9%03azY0t]vVx,yaW,~u82z(I^BKsTrV1OyC7L.9f;pa39Z!Vn,M.PiV/fB*m_[T[7K]W@9;KtYce^NrQJ00azw1ONa800"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P360

namespace DiskCovering.N24.Lower.B14.Leaf.P361
open Exact.Certificate.CompactStream
def code : Payload := ⟨329, "0RdA(3IqblAsZ17RAeS10]_xrDIY:cYa!^%VgNY/z&9YN1NIfJBm/lW1!y!Z0GL2OKvM~D6$J,[=&,$4m-ampkUTH?Z~z]SkORN~2;D_)Kml_s04:M=8R,D.1cu,NA@BV5fFAh)O#L8um.Hwn;1!)Kzx-?t;p**sT0lwwNEUbg;gh;3j0$jozrFwy4]ziWnfgSKI6)u+1:bxZFaRiQH+fK4Ai*.f^G2-40RtcZ0Dl631OyBK^Nce.dT4^v0TCP+0_(F(009930t?5E^Nle&5D+o]5C-$#WPm[xWMEv?v,^[?0003%z(I+4zkqVT]]aR70saBVAP5K-U.d#RL;9p@0MHNs3OWJ+7]9-(odawH2#.Q~h;aN(D8Il#1@![?00aU8=CqUT0_.aa5Muy/1Pl*;L-w&75D+j#2=ntv6X6kQ5fKXU0RtaF5dj1O2m_lfLPQV*BCH^/hyVX_^9BT5A[O:+KfItION-~rK)gT%2bcH,004q]^Ev%Mcl81P]*QH!E,;=w0^5X4Ac7zDmVg0Z#hgW[e_A=b2niQ^L5Y9_Mp8dO^Nno#AjX)7^MWkg0RtcZ0RaL51OyBL0t5(nfPj:a^NVjgg8,j@e1QJ^0t?6e00s5@/m-.Z6!0(C]O^uL?,%~-00cNM1^V790HXZ;2p9nX2nY_ez(eSW0t[ny07a4h5D+i^5D*YRKtMpj1Ry^w](pdj0+C.;hj8Ek$N%yOr]n,YL_V.V#B-nzU-p&-@yJ%5m.6DgAY.#m51/prz(IfjK!HC$]]aR7-[u55KcD~QK1c)%076al"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G34.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P361

namespace DiskCovering.N24.Lower.B14.Leaf.P362
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8WRr+R7N5masVSm&.#gs2ixLPN2-K_[Nn+k?8i=C2Cx5^[2Yt%0BV2/VWa@cz#xnPRQ,T90~?!-74HfEDHKQiu~ev2l)x6Epr[/T05UKJ$N[g-fI%Pv1XBQQ4KN!=G65ApAP[Cf05rfEZ]h&5@Hw^G^I%Xe^M!43fB+YN0002b]KNrh061?^0c-/umw*5O^L@1B]$Kz.]D;dM0PlDI2:.]9arl6M000mC009695C]B#^Nl6MARqz#0skUE0XfD3[~UwjfB*mI000070001p00-c/0DuSp^NMXe00-n&0eA=j[2YX@bl)%knZNU-0TA#1kP#370RR905C8xH0000G?S_BpJOAO^002OQ^I7$P6Tkoe$N~TWcl:^#^9FT9000BO^NMx700=[^]E2]o*BA%;Z~-sI^1.yr^K.PxCtrL2yWju,;CSs(^NsAy1OP]G=!!,0jc9lNKkxtfJN?IvKmY-&Vjv&#?8gK-]~#Uz.]^z61Hb;ONI(DpcZ2[@=&E;i01p5E00FmX000mGxV9^t00JBTEx,Uo=Bjb!0000H0009Z0e^/4?AGP33LoA700002AN@iW0wNv%A^e0+^Ns2p06,LP][0?95+47LA?,sa^NoE;^ML.51ns~7fq(!2000O4A^3xY@jmuy000161HY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P362

namespace DiskCovering.N24.Lower.B14.Leaf.P363
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vTx5MN_gqasXmPpa(Z*@W39e%P24b$b1wL0BZmJZ-%0W1yAe%G/McgM@2&fyMVQzfDIS@16+VEq=XJxdO&J[1mgf$VOdd7q4]xX1DFFqHb4e_0PB=N4Uhq)]eV(X4wC;k+Q71KtO2C_fTBP?SP~8VOdej+00AHP)O,K100F)K[M:~#0B[?Q00aO47^Xx@00]T^^B!$P^M)R~01?NH@aFcOKL5Y_^LLXw001/KAP=if0RR9IzyKE#^8q_2z5o3-06GOU,~a#sc@017@y52E004,F00)SG01yBGXD5gN^NO)SfB(.,0057F0J#VN6_SEXz5nwN^Ns8q^DK[u=;G,_,~a$W1^]$PKmb4h2mk-6fB*ml0000$f5C]j0Dy::2mkqqfQbMA^Nr?HfDzH_J?w%RAOa#H0OB9y^FDn%Mt_eRkN?Mx0008B8vp+x(y2fI003Nt]Kq]2^1gO600IHM]~#bh;j!-K2Y:(nkcfZ)UH^^K^L?~t]eT(H7T?E:+yDRoKk)zmBwhawVgNn=0.-1o5dZ&z1E,;ozx&8Q!4Uuf0000d473aY6A%I5^NkHW17,pLL-wH)JFLV0,^@!F03skiN+JXRfB(P+zvpp)17Pp^I3Tcq"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P363

namespace DiskCovering.N24.Lower.B14.Leaf.P364
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u%1L[5bdf&fB9kO=d.Z,[I;x]UxIfBiue0HZ$f.?Zse:hu7~U.(5O3l2aEegK;cU.+UQ3nOF,z$^[Xsr[U9kOHUx:i[$#Akbh43k5/9I7^U(fMq_p0=eW4KsG;217rYb8ekl,WdPX#pd+*lDhUSvCXFn~cmMzZzv2Ix06+kP.NydjNB]r,fB*mhKtKQl]_24R0s-g5ARs?h1ONa3fB*l?0000F5C8cghz3qT^Ns9t0005MAOHdYr~Y7m:.9b*/KlZxGk;GTAOHXWgUkQ?00cke5AXWG009sHAQ1og^Ns7R2!H=P2mi;kpZRfsu?-dL.VXMk#DqWp5C8x(5C9SpKkEYkNBjN+ga8BtKmI?O00amGqr8Ab5itMw0F(bP^NsB$Lt;p(!H1=ZfBjGVH]JhGcL4wZfB*nA0En,*:i7TvHZ%YKNB]st009wP1VeEkCqS;Km-f]Y!T^sO5C]MOKfnM600JVr^Ks8S06+kLd-kal01N-+KR18;hddyd5e=(U5dZ)I0001Q-36A.0O^u@fdBu%,~au9@y7F/umY6t^No)?^Noo!8#UhlOTJ(tfPa8C2nhfD^B!$P5C8ywfB(n[004o2^Hv2!M[;h6cmK]E004l9@-;72@y7oo&R#c&fB*ppe8d0s0EmX~Q4tUT5e.MlR]@890000)04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P364

namespace DiskCovering.N24.Lower.B14.Leaf.P365
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9~u)6L]ugsa]w^#pbs_,x5-n?rbU1cGvJ@!0@*;!^L9Mc8h]OpAOmhd0+~QpVd(&BfU6(@0jdD[[T#bNTPgwxfAklC4L_CLkO8-IO9~)61Ru+bGNOWy0NMZ@Hc$/7gb4NkU5j8.U.2j:0Q*2YZa=aw8~rMPue[V.^IC-yfB**fkO%+#0Du4p000Mh002Ay1Ros#^Mma;;--QnKmZ2+kN?Mt,~a!30000RKmY[Q?Blmu^M]W4@y7LR]r~=e0000R0EkpT5h)M(kpKVz001BV00IC31VW84i9~z/k%#~YpdbJT5C6kUAp(Gj@#hD;=gWcYJOBUw2#5dx]r~[Z=F4z$AR-5*0wO]n^NsB)zyJUD0000v=Q6Z;jDpF32oHb!fd~Ky01i2T0C0c+Y_x.,00]T^^BwI(6bq4mBme+H004wa]@s3VKl^;gL-zGr^GWSQ0pI[t6#xJT17H9k9].@KH~-4VARqt:CIA2b000A~;*qs]Kk;81]=;%r2N($V0Rj-KKmY&tfB*yjKmb4lzyJV9^Iy3~9q-^U@y7NJ000Av5DJI=V/=mh&L=BM]?)/J3P/C]A=BhqAOb/q0zvXdkNezU5fL8$KmY-b^NkN)04gLQlmoy3kcfZ)fB*mpSikRq2#)]!i2wiyn1UvN^GfYIB17NwhyVye^KNl~06:5Li?u/~]V)KbA^g:A]NextKmc%e0Du3-0U,*BLL~s-=+1Hv++ZR:5C4z*09sJ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P365

namespace DiskCovering.N24.Lower.B14.Leaf.P366
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTx1L[5bda]w^#kPSCrZ-4.Ayo&%Ig!]n?2Y^o%^Drx10iXkGU.,%oE([zW)B&,81-HQyvjCnj$N.m@o,hT$)DX4+1-O$Fz#2a/E,(7=k7OBuA-ti:70SgROr%-Y7JwTm3xol(WB^-7fEy;Y2G#+ZfD/Ek7gz&i196oA]y+@gDJuyE;*;ZqfB*mffB*mh0Ehq(2!Fu:,_[@7AOIjg^MCI?]op@$0B[qysDJ.f0R#]K^HJ:H0Ehqw$bbNdi2w+H5CDh(0001Z;#M!*nF&FE3Xq715fLB_B0wS~07NPxh;GRcsELRG.Pj4f00u%)fBfPA@y7QJ001Hs07Ob8yaY%9Xv=F.06pLH.Nyc&NB]r,fB*mhe~AcG6Co&#^B;Uz0RaL3kPsjM0ssI1fB*mQfQP_40AX/_Z_0IC+ynpt(*OVeAOHXW-s5^7Kmf)C]y+bO1PA-7z.=vi?b!!K20~LH^0DncCIAE9fIt7?=BjP2zyUqqfB+Ex009sH0R$_gf&hR32nh%L^B!$PKmZGW2mk%x,~aa*^KDYwKlK6s2tWV;fB*/9^NnW&000~R#3~:F+()]^B=rF(^Nq27B47XkA?,m%07NP#h;E0:$dHJDafpEj2nmP$0l)t?z(9mR007ar00IyI[2zs_FaQz]=BjeXhy(xr,^zqXf*.jsKmQ-g0j2,^Kmb4h04zXn^NMz)00-./]D6r72oQ(/c;f@2[JVV-1R+L1M4$iwKmY&-01ya-AQ2LXEwc~+0Du4h*;0f^0RU.L"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P366

namespace DiskCovering.N24.Lower.B14.Leaf.P367
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vTu4L@]Vca]w^#Pzgs;,a,=sRt5k*CxC)21JVE#^EP_-zJLv]xJS;eqyee]JzxU)xC;Cp0NB6!Hsk/Plm&7CkQ$&VIRG0TI5av4f(l3:gF?zsWdLo%02;R/6v@d)z#~6kvp5H2$?p8,K^jC,NH@FAd0shSfB*q8^NcM#00e*k07w7-Q-,A%hyVeI00R*y0RNE;5CH%J^BwJ60TKZKksuHd-]gEwumr#I0BisM^Mmj@00-m700-m8.h%d;KmY(g000C40Du4F,~au.^Nr+801CUi@~h]c5C8xl000620RPy_[~PD9004LUKjee_S2+Mc00Eo-[+tD^E#Lp&$N&F-rg-DV001Eh,a-i2L=EE=lt2JH2!Q~I0Ra%H0wPiq^0E?;.-DU3nZNb@2N3W7[NTi~Ay5DRqCNlufB*zUzw-Z!^M2hn03sqCIwB$f000070.7c#0RR922mkzl^NpoUXC3;f]$K&woj60k5&!=HApigY1ORmJ^C^rRzxx0Ij]p9]0sjC0Fc1&]0RMn60PP@1[Jez$^DXT/PagmO0RRABzvKTs06+wT.N!!OM1(*8$V31D000U*.c^XXKtw~o2#A0I^Ns0D^NpoT000~R^MDOJLaF?:L@h!te^Hdx+yDKDaF751A?,pmfB,He2:-G?,~E692KWDCfB??q00Gtki=*Q;^J5J*AHV-m%mNSq006"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P367

namespace DiskCovering.N24.Lower.B14.Leaf.P368
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vTu4L@]VcasX39kPSCrx5-n=%)tN-DezE40OkMl7%%:69Doe~z$@pG7]B=pA0Q0;pgJG_17d*S!TLdJFdT:g00y8AXAl92g/IzX4dun92LPslb3izt5CM$.20u?=2nvM2KsZna0mcDQe-=[h@;QHP]*woosPF#Y1pwdw]op@V@YepF8?7QGhyVZp&+q?P00KY#?l$v&0iZqq)C34X](t_f(f^MdLI3~&cz?&N.^F?H?xyy30sr6s1rP[T4;zF?00aNh&wtJU^NcS%](t~2=gM*HH~-@s000030001a08Br+jqjWQG)H?:fQbMA9CEP*(SQH^UH@Z?^N1.v0nb1G[+xude-!_^@y~~i1W3dH;jQ?Z=4E~;f4_(u]#3w3=i7noH~ato2!H;s5dZ(@0zv%b;^$F@0uTUi^LzL@ZqNV!1OWg51TlmA6aYW~FaQ1!Bp/Wagc.+:1-79RAOFz+02%_W7[%W)y6l86[2XwEL@hz(V2_U(5fT6ZVgLXAKmY,v^JKY*];GrJ4ho,l001Y5fA%Hd^Fgg52mt5b@y7gqpZ$Q:^Nf8$000yR^L,Az?N)Z3bNm1V?Z*.]0H7WJ^I[Ek46%RzgdhL@3&a2c^6l:+^Nqzj000O60K61H5g@vb"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P368

namespace DiskCovering.N24.Lower.B14.Leaf.P369
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0G(]#NV*oNlkPSz0,,&nzng#$qL,&Fu3[PI+FaDl=^5O3U0zd]gKn5e?dcY4K02r737;0!$Dg:nfff,OFkdz3DOaV#$0Aip*LL:krP?MA.3gu#]Ir1$Q1&?QrIsoNRfN4MmSpXRN08(IJNT3E35)J)8PFLO,qyO]:00Vpe]y+eL+(,le4gUZCAOHXWpWpy303Y%LJN_:m00aO4^M:U74)Op05Ci_K]J-Us00.9%]D6S~xEKfj8U6qNAOHXWAV2=^^A+rz0RR9VZ~y[T,~a#qZU6uOKmY&%@gM%B00;_5J?wfWd-97l1WZ5x#6SP!002A00=4u:AUWOw000C3fRBI901p59/K%r]?S_T95C8xG0RR9Jf6(s(,~n,uz.=vhfAi0C(Ex%74_a1B08Rh-0t4m%0TSQ.009sANBjP81cU$pKmYzf^Nq.whaBzii2wEw]$T(5031iZ1g]bRJj6f%fB*mhcZmqF01bGK4gLNiA%K7Y00TJz2LJvM+kk)ofB*m%7ytZtkblSk2mpY905^]n1V#h?OMC!g07yUJyo3Ni000~RKmYa-^Nq#8hYaoRf[9(#001EtKmZ*O09qm.bVNjeiHHCI5C8#a0soN[fEwfx;C.~j0002z00Pk.03tvD0A2t5AOHYB00aO306+i&@5jvkZoj~P^NrU$001,"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P369

namespace DiskCovering.N24.Lower.B14.Leaf.P370
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc%4G(-vMV*pY?5CcbW@@Y8AxWEJL]U]MK$bO,Jz!cy7DGopga0JPK0ZD(&kof;N29KBmh5Xep.OskN[G6=8%~_A2i~&d&0+K&uG]BsgQKs5#V(n(DpaPQs0L4HsNC7kUX#IdOU.@FRB,8*;fGIEyz$6:@7[(:B00000@wWM5kRSr*WC#EM[2qj][#/BxE#LqDXaE2J4)6W^0DsYdKfnL^umA[H4/?wI00ICKAOHCP000mG^M:v^^8Ou50C)TU.b(hKxd1;a00Q6n^NhlM0jK__-D8?%^NRgEx&Q!20RR970so5w0j~i9KmY?)2mk-6^NsBo0000Dk%(UqMEH+&L-wHG$d3R2=+1HN@XvOgzk9#[5fTrH[+Mf&06/?H7zhx6;_G:zJKtCb1aJS+^NlS$007VbNIon8chm$Bo8R-g;YPeimS/++Bm3XT2:.]v!T.mK,v9soQ#/5!02jCb[XB%TPegmaKtzB5AOHb-02AT@0RABWk?lez-_H=6000mH0p0)5fPerp03JLp3;TpjGvFP,guUPN5&yh?^H1$RKmr0C06+i8Oaur3L-nO1zv/(l4gdZ_Bme*bAOG;I^Nh[Yyk~EB5C8%YBj5kh^NqoDfB,Zh:fnnA5BO9NHt+xd00-m60Du4l^Ns6#06+voANkM#AM[*25C]Q4"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P370

namespace DiskCovering.N24.Lower.B14.Leaf.P371
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!8x^7_L@]JVQvf7IPzg3/zCt7cRU80)kN~K)^52X,JirxS02i.Vc+vpbfbx(5]a6ImQvg(7z!h/-5l8^?4=eC@I9$LL1Q3@N28IQNNC2ycfGR);B9H:n01qypOqc=@qyV)b2Mf:w1cQGN7MH@=1Oxy90Dt4q2mn9-^KtDw06+kL.Nyc&z.=vh=Bjb:Kn4Hio&f*o0PX+(^NDRd5nKQNhJOG62zDZvfBUBZfB*nP0pPcYAPR_%@/Je0^2T*b00aI16_*5z63@4PAOHX&0006a^NomB0002_]vjS9Kk^9w]a@#.JOBE32oMMWfPjC.0001i0DsAV._QE$07N@g$Owo4fPer0,~a#nzyJUP2G9J=Bq87bLLdMF^Ns9Y^IRue@kZ+V?MC*v06,ug.H!UAG]8VVYIp!K^IGjZ^Mq^X2!nh78Hsp+0v+8V3p5%4fdGI2^Bv]D0)Ppq0DsL8^Nr:@000s1@H8[y0057F..I~UcmMzXK:z?^^C~cH2#paQ^K?C000V#jKtezO^H(hB0TS/]]~!Pm2mlWM2#5d40Du62A?%x-00evf0N;,YU-sh=03ZJV0s.mHh/ph15owrg^Nrg~^L+I;Kl23u9sm0mga85]^NcZk00c+@x-#KYGfV?jnUm7v00000KmY?41VTjo;(6?nJ?%3=AOIjB2O0hZ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P371

namespace DiskCovering.N24.Lower.B14.Leaf.P372
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8xs!,L]%mtasV.!Pz6@De6A/1l~=4#51a?/2Cx6/(SQ9w3-(D9AT+/hGZ+Hj=&Lqu[aoy[F?mCWH2=k/7y]A&KpTLIPs]-s0jZD]#oFm_7q6GATfiCw&-sKCNdN&)kO5):KuSOi11bP%POt]75)J.V+EJbu]y*vk1ONbgzyHVp]_2EH=&o@:1K.Dud-kCd001BIB47U;.RAhfAOIo%]vHA(L@h!k#J~Uqd-hTt2#.gKi3kXY00J9-009,ihyaA(000pGM2G+P2$6?Y^NsBEfB*mEJpcuRAOrsq2Y/2Y5g[x(5di-==BjG^0005sKl(iX0RMl)5P$%P^M+,,5di/HI_[x]2Y.kXh/@oJh)4(!h/G8BNEiqRfPx5!cmZGah)4juXP=-=^Nj6100ICb]~!WD0t6rbMc;260000)0Dy$V^MQ3d,~a)/^NsBt005AOU,gOj05o@107hPTh[a0jfB*mh0003AAOHCP000pX^M;LD^B)a6LLUGB2fyF~^F8hc09pax^Lp+)173gsiTHp3^I7e@fB*LX000Yrm-j8x-%^uuzyL=800#hs5C8yxfB(n-5AT5ho@~M^^MCA/03ZMZ9smGB0001i^B*ltp8x-/1K.C)K!5,O1ONU&003MJ]-R$L17H8?^Nr+02+L1=@y/]6M1TG;,~X6IyFdgbfC!8G5SR9MF&+Q[d-kC:NB[mC^M^c[0E"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P372

namespace DiskCovering.N24.Lower.B14.Leaf.P373
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9U2l1L]%mtasV.!5CvCY=m*jFlwbqxr#K-&kooWa02(j)0I*,xu:L[&zyGEH55=qn;0[KWf23*v1F;WC2B,r@7y[mT0hGWeEI9yb*aC5Y.OZlCH5dZJ;z/7?xvopXKn*JB0dasWumGp%2JwMZ4JZjz)qrI]&.0ij!$Lv7!8yx.xBvhAAOHXV6afGL*#G_d01dzY^N8*^02V+W^IC0u^A&GHp8x.K0Du4i^Ns1e000ON00V&l^KZ^X06-]8.OE1SK!ij82t+?t]/pF300=82aTtJr000Mf^NMxF5SWmEFdgs#dEMLu[H+EN0B]cf1M~y]0PXMq0U,bs^NpQ6^NP#6006)L5)Xs[gbM%zfcO8*-6MNa000InEzbeKoO8di1[yx:]e*x33n35xGD08#:HqtpAOJt]00aOaKmYOq001B&^MCJPL^^e6z[Ohe000.,05K7WA[/h*Mj!w]KmdS501*j1A^nC,CMVzkL-wK900D=M^NqE]004jh^HuFk0f+zpAW#qh^HuGj5eR@)5dr[J^NsAj03s6+L[Eavlutjv^No!;&j0]x5C8#@00U7!1PA~A]r~=*AOHXW.?TUL3@;U9h[-~.fB*lGSiRr.=DT^BA^nCcJ@n!R]P+H*5g3Pm(Gd]/00009Mtn:JKmW);@y8M35Fii#=&Nz.^9_7%5fA]^kq[h80ssI1fB*mYBAws?07yb$kch+p]D/Sl2#Ak/h/~XQkca:L;*I?(03t9QLST2?L@h#Y"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P373

namespace DiskCovering.N24.Lower.B14.Leaf.P374
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TpM^L@]VcQvfnV5CunP@=#gfGB5%5M0[,ofD:Q+7yUwfU)2B[gG:Q%m-&MaY%l,l0EF_aa2M24^07HRpBMt+$OPE]0VY5tIM4^4fG#9^15gO=fD7:-r4loYVJ;.R05&v^/:R5v7bE~N/mB[Z!#Dsb#sIkhfX1K-s305of~d2n5?sO?5da^p^NsAE0ssI%1cWLm^LjBn.RT:/01hGl^NpTF^NmqGKti^s]zL:2tN-K.,~ZnK03sj(^Ns9W00065cmm)+1O5n:^J(oo009yX]D6rF2pEU^frx+r019]j^Nj9f]sB+@]~!PV0wN:,A^gNlBp;6(z5oC6,T(jt^G,FBfK&tj*oXiJ00ZCu1YiI@2m$~A]]W$$^Bw&/&j11c]]RNCo&p8[0FVE]4e$zp00!]=KmXu:002OM09*(J0U-9L=DKm~hWG@u00V%4fB)[4003DC4gn$&^F94M;*EuW[v3*e0lnY.5C8!%000620U!VQ5&!=Y03Y/LAOJ!@0,izuLy$xafB+B)2mkztfB*-p^G^I&3Wxvy=4xUM003Yl0tC7u=&Et-AYfn/]D4Y8^Kvme06+kH.OB!/K)?sh%mf4g@K^:7]Ka?G00WPIKm)o$^NrJ800JN(Kq2w~0w5p)A=TquARs~j$?-++uKU2q08sz0zyJTD^NsAc00003zyP]n^NH.R04V;ef&:8p00061fIsFB1OPw)KjZ)i07QU5=Vo#3^NlS&1?=upKmY&#,~a#s0f"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P374

namespace DiskCovering.N24.Lower.B14.Leaf.P375
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9~u)6L@]MZV*o,#Pzg3:zCttsstf:q9]~nD5l8=0^I[G44KM])05?:w]Q!mX)j&,IFa.?b0aqXe6o4d*?nla:1Iz(X0W~NG8W.KAsRR(51zaKkD&fJ9kOL9[0A!#fEf=l,?Z/-.nv;?95)J(TT3$^G01yC7^NoEx^Mvg?^FlDY1D)UhAWskw000C3002M&^M[oc^NnpA-0t?I^IeS@02e;KxA+hM9sm9R?T,4K=A&[B^FIAd000BO^NMx70JxY3]NMlp?E:]p0OB40uo#E]KmY&#JOBUy]]R7%0wN*bA^fCFKmY&#fPjD/0][-=Kp*fR0stT&AMyeO]=[FB7Vr1_FF(Kl^M[Fh00E&6^NsBQfB*o9fPe:(^JjlFXb5,&]]R1wKtN9cAQynZF+;6fXaE!d,~a#q,T(jp/m,D-JN[fO00aO;]y+qT1V_?wJcK^1i~Ilp002MaL@7XK5CA*[^MCG5]=@3V0B[?Q%n;rji1+,(0l)v)z(jxmF%SRy0000X0zdLzZ~b5Z0DJ%X7yuA_]dn16&-VqQ540cvf[EVk@x)e@4R[.g0F?)hzy#MA2oHb!fPn_Apa1]!!~g&%^G,3#d-&lJKtuop[M:^j0e^oR7YGCZL:@[5000O603H9VHUIuVdfb2jKmY&&/GGfew;ucp0003x7$;9"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P375

namespace DiskCovering.N24.Lower.B14.Leaf.P376
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9TE/.L[5bdVgN!!kO=a]]Dg1.C=/x[]ook21+V-!x5x!Bzy78G^J1,1FBk&FAEX+90K8xe0IC4eIKUQ/PzxpjfGx,YEZ72ZAO;=v28IQNf&;drfGq-TQ^JM4fRaD_10(/g8c,6Ds]qP;0%z.2[+zi%yu2hE)SIlJfB&xk/Kug_%zyv;9]:OUpZ=:/F8^yA0b&6X2n0yPKjr[nf9Jal5g+gP5&!=Y^Nr:[^NoF60018U^0B/v0SAA:5P$%H^M:U,00IC1?CSTP^KI&T01yBG^M&nS]-v/(U*G*h^Hyy;0D%C9w~z:ceb-0m00=fSLvMfp#6(C05g,v207N$t00czD6?p-X5C8xX1ONXYKmY-&5ZmAYaUcKzJOBhmf;)i[zyJTR5e:ZTWdE/5fB)bB002NhkGup39smFT&+q?N00Iw@03iVY^NoEx00992^Bw(6uK=r5]6GK!.]&3X41a(B*#H0lAoBqb^N6_Fm,qklKp+3]0ssIYQ,9sW003[&J=5blfB*mf0RRA8Kn&s_.NyE2z(9Nd5C8cK000m$^M:F(KQ9m-01to20SJJAz!B&GcUcgIfAyz-8~?i.Apig(5C4!6^M:zD=DcC,[91&sZ~y/wL.D:OfCqp7?MHW_)F1!.n&UVC01fZ]4*&uH]]R1,f(U/j[k(oD00+76"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P376

namespace DiskCovering.N24.Lower.B14.Leaf.P377
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]]aMn4+]hbA^4tOL]vm3aAHtW0+0zu@WXo+tw@)TU*rTBfku7-semo~Fa=vw0I[4d0c,yz2S6Q+z!o3r0i*%gEg%6=OagI$kOH6;1mgf(1yDz=.?Z;I-XnbSu%LknAPZp7zy&[7hykV+05U)Y0i?*c8n6tg049FGzo,LA3d/%4]K2ux0B[?Q$cUE!fB*/80zcpV03-v)LI3~qfB*d8u!J]nLc9b2Bme*/0we$bB0vBF^MM2$,UGe/F2^kU@xOka0ssKlfB*mX^NsB^1ONee04.1+=BiTt^F8f603ZMV^AGJj[2Yg]5D*d%^NkKXz.:Z602]U~^Bw:j0RRCYum187m[DHtVi5oTH=pA,005XkkODw?0TKZJ5g,r&5CH#:=Bjf5lm8-[^NlAw3IG5(^NsA(0000V01x;30RRvH^M:s@01yBl[2Yd]=&EttC.p)o01x~S0RRX902Y7%KmZ=[^M&dh@xJ$sKm@6Es0aW5@x!*N00;*Y07#dB2!H;qNB]s3fB?siKfnL^1ONa6]$KzS00aLc00Ei-fPnyj7zhXa]r~;s]r~@w:VM:Upa4@9002(@=.0#_],6l~0k9wc2HXe)0^5a5z.=vd00Fmk]y+c(oCp8?4gdfD=f7d;yZ/xgu?s:ZoJarxVi5oTcf0=o?Sl5600e*F?xyix0D$,ZxCjt]^Ns2%AOHh*]NO%d^NQ9h]s/Kflmrkz002"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P377

namespace DiskCovering.N24.Lower.B14.Leaf.P378
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(3j@k)9vc/9G&Ck6V*o/#MQ_z;UP;d%(+B[60X!9o!~n?EpX3=7](@hSr~t.Q05LEB0Aqi[0,z9,Fa-re0Z-smVt[Iepc0e.1Z4n@9JsWoODZT3$Kg,[08-n:PoM:p2K~SRCND1u00buQ^Nrz5^Nr?Fv%m)5[3J-A01[jF^Nqp0^NrL)ruZ]?&,i!%^Nr-~AOHG;kN?tN02@!1t]@4H=dy9@;*IU2],5wXJOAkK5C8%^^Ns7w]r~;n0004.0Dr@x5C8rkP9OjT0000J@+S6^zyJV0J?%D-5C8)p^NrO+01W~E0U$sC5C2Pm^HuFUz5jt8NB]w$fB*CV^MP(ez!^-Y^3m,:XaE3*^Lze008Kp(^C#?*03ZMT82^s^^M[FyzzyF200*7@0ssG~K!5,V^NqRl[~Ww9%m5^,0D/Jj1O9]p0RSifz[ybU^M:s@-0VMYmv4er^Kq*/01KG!(0~8^000Uf002N5k9Yn+04m*"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G35.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P378

namespace DiskCovering.N24.Lower.B14.Leaf.P379
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4+I2(As,tNL@]MZ0]~/05D7w73JVAbP)2zR6PS2N!oq;e0PO/pKL[cl$Ra#^p=AR~3zPxB?b($61,ZZjf(8llqlgSL-sRV;z[Ga*.wdGJh5wKvpg+I,^K+3r7mxurFaIDs^1ih_fE0)O6hIp-0so~SE[$LfnUE*^1MvW?ZU8fgj#fY?PC!WjP#$-w1%DeLB*04-00P]AE6+#-wV(+Q7ydv10q:9!:E-rMWCF+*0]]eQ^5u!W-sXr7K$jROD8vD]NE9akxq$OO0].ok4bki+AFlxrxFi;/IK-jj0e_DXz5oCucmMzu-s60i000Sn06+(D[~bOx^NFDQ0?mRYxQ~Dcp^~Oe^3Cmre_F,Y05~?Ccm4qe5&-0.3eNBV*Z/;k8UO$Q,xS~g[~V0TU-~5nQXoJeL686Pe).2v0R_&_^NX/N2!J2[5x)U^Vq=yF2mnAJ^1cl[G2%i0BiIlS0ayqI/Pv*NyhH#0=5BHCz#srChyVQLfI!EP00aR*e_IDke*cg25C8,WHUIzs$vX%=01z-v=8~E10EmEBL-wC_5C8Yfd%PNUpa2a&n,B=z001Q_0R_Gs00OB0=Bjh-&/6wJ,~ap]1ONfQ0U(~31^I+b^HuCU1Q[DR^Nj?KARuG+01g09z.@~(fIv8hGrRx.,~a#(]-:cFKmdV+05[wZ!TkXS82#P.]15m95MTp)&]5Ce^NlS#5HaQd@xLyfz#zZ_^DYgWu*3s=0cAWp+zbRn00R*Jz_d$~00IUk0001B;*IT2upl5^un,PuUH^^9]Oxd@KNx=i0f7Sze_9kljs5_*ulxQ#utY_vz(I+R^9]^q00IU!0000$00--eEBt&ICjdY^9Pa=E1?xjBGXUQG3-RSOq.(-d[R)FY,^!#*o!Q@3V(FtH=Bjf4004k4Kq4EM07R*PAPckn1^#4A]]a932p9nV[~:I#KtK!s006gu5Ml,XvXk$yKtYY[e=Ie47:IoL003^J=DO7E:GFIpzraC]^98jn=F0Ku1Wx_S0007=002tRz(I;?zrb;8]]aR+]r:?R7zhX$U-qFJgdiXw0U!@n0?I,rxF84s0t5g5y2OMk;(q:PAN$qZ17HAx3SgFit&l!wmw*5OzwiJ0pWqN,5AXle"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P379

namespace DiskCovering.N24.Lower.B14.Leaf.P380
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9u?S~R8t_$0]_xs-0Hox]F5!gAOt9cfDBO*kt^kzbV3DX=[Xq&DnbCSJcI!Z0kJSK!9:ZGgaHYFkst#kR2fZzLVjQhXOJhJ09@9%]r~k]Za=No4cY)u0doK9U-yRm)Ib/A[2eARAh:[TvH:#v)5rlv7XEbrAOt@i]b%Tx^ERWiHXv4e9;L)_^Eb6Y7_*8gFZzH53NU~a[$z/.0,@)g?SB!kjC%@A^NX/W?Oy[3K=b,/LjS0M1JVFMrT&F.5GN[OUpjz?Qcvw3fjs?H0Dk=ma[2E~FhcV1m-;X-KfnN50009?[~(:I[_@wZZ_1RfZ]P47?8Ww-FYo]U]r~@!h/5K702Zh92eQua0RRF97y#h?6leel05^]qfrfwp00Dpi0tNs8]]a91Jpcy(^Nrk12pIGb00.xe03cuh^L]-C:$4E/,~bIi0EoAJ]@k&q;(X#ffsZf[KtX@j0tPp~]]/z.5C8uE0Rc[h$bf);2oL_K).PlJcmRuC00.aod-A0#ARr)PKk=K=0wur#^6u=j5dZ(=AOHjN^NG!zcmN(R;.WRn00.bm00Za*AJ7nBkN?Mr2Y,M-1?=s!-Z?.t01f~D^GS@d20Vm603,qe2p9kWe^Q7]-1FZ];cJ~+*kAqMR73,TXoP$400[K+0y+2qVn6==Pyiqx0B!%!4fFp1VZa~&&[.y%^2@_jVhQ*?kB]&WL67n9L4LnL00V!g2pAXWi&k@1zyMeU00@$aL5TPO^G=u%0R_&^+XEW=5C8uE00KWi08R)37/VEQr,%dy5MToE(jIT]0D+JFH?0F?0s-mA^NR93#IwK-2LIq7gCAME^G=r$1PpHf^NedifB+_K0t]CC[a+TVKtLzA5D~[!0kPl?3/8_K5AFT_2r.37@(!++U;9fm&%gh@D!KmKAOHPgfP),=]]PVa]sIhs]rWeRH~0uK$M5L/0Kh-%0]]R3fq(%40t^oudJpyfVjumzfC2xW00.Zs]fG4YcXxm]0ssKs01x)Y69+WFMs;T#N5B9-mHq+=TmAY2#]a,Tg8%;P]lFkVG3WvP5I@(RK);V1-9x)ifP)^ZU6kQ^[T[7Yx4J[(z+wOWOF#j;3TJx+z!T4a02lxK%YXp*)tKM]2/2SZiGSz,2S5OU1?=uK-Z*.v=CN@;^1![I0t6xd"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P380

namespace DiskCovering.N24.Lower.B14.Leaf.P381
open Exact.Certificate.CompactStream
def code : Payload := ⟨225, "0RdA(1Oox#77z?zL@]JS0]_K-M+HJfq!wM@!w04&P=##b4fQ/Z2v&qZfQ~~3!T:r8B#RIdZQ/tuiSev_XbodpAUD7J0iFM!yZ=cpAOkP]]a?ny/8y+_KivV2Kpz2O5P5&_2,o!hYyvv@S#N*,kRAS=)Id)?=AM-I0Iv[Y4Zs6fU[6#X!GHkU!OBcR0tOTeA:IK1@yidL1A_Y@#Pk3N0t5?]^Nam3&.GGQ7WBwf5C8xG000OWWB2;N,hc2AL67hM^9Jnv0tP:S0R9C4!Vn4ofP)ZE])78^@5uukxH43^o!^fk]Q(9A]r~?LtNa8QWBdGX9)J)afsfzv00IDj0tNs8]]aF3?aL3H0]9:E8UO(N^3E:8KhJ)=mHz.,5.0Bl6951JfB*pl41fQE[-Yzt2r:Qt^L!07^LDK(3]SxS5$*m02r:RXxl-$^-2@1_zoac+fB?#/0DpXd=%jP[G5[7lI2Z5-fL8+97;6Kpha3C?AY/FZ03cu:2hDH*KZ-%e3=iW%x?MUb!*Binc?]x44*%cd7x(_Hzd%8VfG:gm5I6t-]_/z%@yib#g@HDu#6SC_1OyB[z4[(S000m%#@#ATpdY]:gB#bR^NsAh4jS"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G36.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P381

namespace DiskCovering.N24.Lower.B14.Leaf.P382
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:fB?)73k3iKA^DzOGgL$)R&!8NYLEk0AOZJr:In5wg8%Cp[qaP@Kn5cJPl*5vKn64b6q,N@I0OX16+d7Nz]T^dg1g~gHj6~RYc*Ppc9-U17,^4905F&XPy,9K0s;:vh@D8nEC$6u0TG_EKvW1y768J4Kop.=ToMiZlww_a^Nr1j^N6i/SO5WU2nYZ806G0Q00aO306+i&^NWI.AG5prfCvx+06,u7L%-vxKmY(hfPgcE]]9#M-3U)U1Ogxb^MCC-],7W~00Z~[20(xShmZsWL-wH4r~nWF[2hg[(GTzc9smFTga8BpzyLsG0MFULBmw@Wgn&Q=.?l!U0nB[xq96bC)I.OP0)PMi];Gsb2wngGJOBUuA?,mXAOHdc^NkID00KY%2c!T17O(sOJpcdj0RaGz5D*an0RWHy5D?jp0g)g8vf_](^No!?^IXeJ0EqwpXOMsZAOHXW1Rwwd1TuckKmXfOAJc(/000O81ONZrfB*yn0^&prA^L.&/mG)(^9_9-?#Bn603YBV)&d][&kztE^Na6b,k/?I000065C8UwpaezGArJrf^NsBdL-wIiKmcUK0EEDV]sJ9jMFkK40N;,M^Nr![01X5Gf3hF^[epb3]VV[804M+l]:uOX7:ED-0LDB30)zkn"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P382

namespace DiskCovering.N24.Lower.B14.Leaf.P383
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u%4LqsDYV*pY#2m)4Sx5c17Srvc_WImvd0f=i-=gM,uDn7slqyTCFGhhRGI13#D05M.vVmSaBs0x$,APqoJ$$%+6Hj7XMYc*PpFa^W&lmKH5adxN%Pyvd70Yab_rU4lC1%.#kF-ERQP!J7(gML6zm&BI=2lXZh^L5/eumAzK^Ns9ATpzVAH,G+P$N:NVU-qFAfB*mkP!Ip%0091t$G@(RKmZ[y00AH%03s#/10rA[LB-^A-s5]O4gdIU000mW^Mvj@^NcM!00e*k0!TnWQ?*7WZvUWv^MS280LX[b[l28J)B*$zA?H9TkN?Mh0018U^Kbn.@rL#d^NsB=0000E0Rw+Akr4y_%m6fi^NQs/00.B7#eo0,ruhH:00=wD^9$VM00aYn]zO281V]uwM1Vv9j06Az;x@b-M_Pl)M1%kY1OOt$Km.$x^1[h/]fB=5[2YYB5fKsJ5dR.m0U,bZ^NaWFF^PFh^Lz.AfB/AZ^Huds0D*viXAlSgApigX.?li%^I~kJi1+[,5P$%HKmK;C0C,3QSWHAf7l-4&]$T#7JOAW+Kmb5M05kju7=+@FQ4b*iJO2aw04=Ro004Lp^L6FK0iOT/41fRtr.jNU[;BH/0?%G00I,Mv[IZ0x+6(]x]vZG!,~W&Q^Mvg;08sz[]bV3egGe=su7B@t^NsBU0001p^Nm%?FzMa=A^MbE0ssC6-vhl*cmMzXzyw4B08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P383

namespace DiskCovering.N24.Lower.B14.Leaf.P384
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:odE/a4Fv!QA^4wPL?MPrW?,Ud3J;WH@V_bgOQO&L7yr,?fCMw*guoXB],S?x1YirVz!wJ~:No--MgX^K0dX53:-lWo3ZJkBG/LI,k5~ZSkxeE5gtAp8XGwrAz%x(,1/axC0NjZ]Hy]IH%mbSMfNnqrN3-xb2;qZ@u[UZS^Np~KB0-gg@r9P20SEvC^L@rjhexOfh/2fzC-#_E^Mma;^K^XI02@b*0gwRzwDSP~;^lM6^Na:700aa7Xuv/KKJWkk^NTwC00zI[fb3uZ/;D3U5D).%^Nj#aKtKQ+7ytkK^Ns9u0000x03b3#Bpn[r@jUjPKo$u8[+!7*!eSr)F%SR+^9:/L+(T/B?#A_QO#lD;A@K4ifP4Zb01+[22#5aQ5daVn6N3Q_hhh4(L-wH0Kmb650#E/2^A34D+Ka!x01$v6fB(n-004jh^HuFc0FVFw$p8QV75]($000nl009Vy,~alE^Nry#000gj^NJ.B;~wcd=YjF-A^OBiA@M:cAOHXI^Ns2r00030fB-E^AP-!_L!AN.h/+gx2!H;p0ssOy,~ap^2!&ngXMg^!]]R2.fB*m]0003S0RRDzAHF2:^L@1C03bi##smTYZ.q)ceMCC42fO_v00CSC0B#WiR^x/sgn&Q*7zhXq^NnUp1,.ou8-F7c00001^Ns1A;x+X*h.E=?AOI@f00KfH07O6lDZ~H(YOnAB01k"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P384

namespace DiskCovering.N24.Lower.B14.Leaf.P385
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc!4GesjJa]xj@2m(i7@:;dN!q5TspLh]8QZN7E[U&#=WB@8n0Ae[+P?b!&o]$+p1w]ZD22ckqKn5Z_6+l5h^EKT?20#WPKn5e?R49Pyg1K0#$&?b)fDB*(0~G+$L@mz,Dp.A!8~_2@Kpf_;4JZJ^2L7c[D,kgX^Nbru0RRCG000R9^Nd^w00evg0Az#!Iy_HYL-wH;zyJJ%kq,a.0Nelpt[YzM35Wmy-s5*_2!Y,O](t_h^NpQ5007tfAX^I=A-ca)?#A^w1Rw+5^NkHW^IP#d01p5E.B$LVUBDmzi4S+fL;A1G01dz*3gIyj=R*1Ie_Dfqd#FLx^JVQ%1q/WG@(BB$=1tI!]~!PzArKJ%L.4aV0/P?:WF]gaxdcQ&]vi,EzyHtwAVMGm^Ns2r0EhgC2!IIyhy.8[4yTX+^GnKoga8M7013bV07n1,0,OK.8%qBH?n1UeTxV~8001j=AP@(R9A01^^Nr.v000mV?Irh~4wr_j5dZ)Z=BjZH,~ax+0009^2#IazfQJxz^I[2b0PpYSkPsmd69EAKfB*mIKtMnP1Ox&^,$y&pkAMGLNJIr,hzl45umA7ncXRv200L)?]~!QB0t5m7-6NY%0uce*-Df3GKtM,(1Hi,t#6SQ9PysBzq5XzJ=BV_Kh/V~O06(CR0s%Nc0wO!$A_~Mz@nu+?]]QSl032"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P385

namespace DiskCovering.N24.Lower.B14.Leaf.P386
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vcz~HAEvKVgO/9U.X!U[Dh3L!Y~2$PpA-f4h8;n]zQC0C-,q409gGXEHD3)Dge/d09Z%:E^:)4!-k;$fF~FNAPRyNyucP8&Z&SjB47(&Fa;q9w/]r-LWc++2CG^3KpKsp10(/g8c,6Ds]qP;0&DC6wSY8[2F.7den1Tn6@.pA[ItnP0MGybMyLP)XTSfu2lu*vzyN:%,~a#lumAu60_&FQ?ZlLx03aXV.OBo&K!5,L2mk-8uEYu~004zQ^NcM#00aa@]y-:41Pnv_K*T=*P(%O%^NqHrfIt8P^NsBm0000V^Nqt;]^vvsUH_9C^NsAu0003G00(gZAPXz_0RRA/AOHdq00JIB05U)T6JB5,0t5g5AV2?D=DMJb*cXTY^Nb:_00am7dcc4]gUkR1fA^3i4_b)S004*x00e,6^G1b40vrARGC_^VUVtC~00/+!^NB)404=Lj]^Ep8*Mb0l*Z2R(0RR7-0Du4v0ssMv]]SHY=Bfeg^K^V=0029[J6H$+LET~iAOHLS03*Nu2:.]Ngg?i[;*ISX0003E5fB(4=d6Jq^M:s?01yx!bpZkp^Na.($Ny&l2B!b~2qFUr2mfXO[_~9e0RR9SfWZbyvw!xO00KY%oB&8f4iEqTiwFP!WDlzZ2t-:J^I7dY&-S8][=8=R]W!b,001EY0H"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P386

namespace DiskCovering.N24.Lower.B14.Leaf.P387
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]Q(4l4+]hbA^4tOG(^)sR&!871ds@w2iwSKMXHlP1BCDp!~pbw*Z.BV0bf7]0Nf+!@^gDX0zF?;?SBFb&-hZ30NaoOrcf2gdO#^GLC65u3BjSzNI-~4aA-sy;4S*_AOmFp0+~QJm-[6+7H0tL*+4f~2q*Xe2;qX%F)PO^5C8y3^NqE.005W&2uXkd?cDYr2mk-NfB*pq0:A(D^NkHW00IO5As^2iA-tm%A^M~&000CcAV2=^5C8jM^NsBk^NsB#KmY(o1ONg?0YJNm]vBu#1VlUkKtuolfCvBqCx8EN^NjyvMzjGhukZi/9smFUAOHXXpa1]l03bin0t5gc^G_-R0D%907!U]m.?n_9^HOv7VFbhf*bo2z=&o@;B48i;CISEe^A2@=LJ5ceL@[1nL@h#Uw-hPYfB*lI2mk;p^C^5,4iOOl2#A0H^NsB@0000G,~u%e^A0$h^Cw9/0RaI2kPr^65&!=H,~a#:AOHX(0ssLf0U%xGA?,o@@J9Buga7~l0003%hyVD9N&T1;fB)40f4~3w5C8xHKq4~%&+Nn/03hD?HsSyR001Ma^NN!?=C&#DAR.A(0wf:+h/2diKmZ2[$xDEQFu%Y5^3E+o3UB_atVBitM1P;@:ZQO$001^;^HufC0Eviy$e4%#=(6(tfB$%pfBi.d0uccZ^Nr]^0006%002aQ^M?Hj!P)Qs^Es.8000%/^NsB:0000904"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P387

namespace DiskCovering.N24.Lower.B14.Leaf.P388
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vTx5L@]MZa]xj!kPTO0x5-n=%#i:ODezE40nPvOVqg5!=&Ggd0:uCr8~:oZ.N/=q9Vh@D%7Ece?n%m^$v@4p)B(!=0AnBklK3,_-;lyhQ$U9Dai9kvbOFwQ0MdXAOaNo[0f@,oQlK1E,~*Nc4g7!=W8z:E-4DlYLLvYE]=;%p00D1*^NsBU000h%000o+005EzgSztp^J%LuAOHa0^NkHW^M~&]00Y1O[$PZ$,4_/dyx-l1[~Uw(AOHX%h;T)$[;&^8]k#7+hzZU90[Q0s/u8Ae]r~?_!~]eH0Emdl01x!~=d$@j=A[lL5C8!k^MdY9AO9c!00JNY]vsd((gp$l,~a+a^7iDq2mk^n^NMXf00.BN1%UtnAVMNHx_WaAfD]CG004Lp04Ml_fIk2LAM7#@,_*nh5C9P$^M;LU^Ir~306qWz5=I4CUSc93[[t(PfB*?u2mk#*000O[2mpwP2lohwKeK?/E&cD:^Mds_00F/MMgoWcqyP*/KmY[P[_^BqfPerK4B&t.+0**%0zd%]^NkHW00IId]~#hj0wy2,B4Pjl$RYp%0jU2;^A+]Ppa2Vp002S)00cz907gsz0W,t?hzI_o[+xum@--WGGynhp/l_o![u@nD0%9j^^NX)M&-SD8qyPW?H~-@tfB*mh0Ra)XK.7RKm-eM!^NQ@1^NrOz@C4.Zx,S3j01$]j]SNp504MMNt@uJFh&-eV"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P388

namespace DiskCovering.N24.Lower.B14.Leaf.P389
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0HAEvKV*o,lAP+_yel6e+Vi*AXhw2EH7:obtFaDJP[@uu*1b@?0fDA],Re&Bo05LD[F(1ehR0&D^0y3aT2[CX2m-#gi0L4Irgh&8LqfMj$HQLQqbK/=-3m,rLbOFks0MdXAvH&sl0Hnackw6S6BpdpG6tBFn06,uZzrLUVK!8985D)#t07IcL5f%6Rj?hvj&:#p1,~ZeMA?-%+015&C5C8eV0094x5D).n0wd87fF0TZr~m*EnC^ZX4gdfD)Ib0Lh!6-l$UqM8Km,5(]y-zo1PA~Bz.:Y%[pAT0[XATF1ONnkKl]i)KuACUghT)20006+5CL3#fbKC7ApwYpkpKVi0018UKzF.61PA~C^NsA,,~a#o0000PKfpv_,_F1f]z4!l2mlTL2!H$mhyVx:Bej75G$IH:sDJ,~^K/Y5002NY=4N&A0000UNC0F+@.O@q5CI@X01?,YApigQ5C8xW!V,%DAGII-k8ga!Bme*~gg?iI@kaKJ0000E=9y:x03uAz^NqVaKmY=PJRnG5L7(6vq5uFQ03ZMU7^sF!ivR!s5CZ[b^Njvo0q@5i^K;8t06:60EC:VuKeR^j^M*0NN5B3.gg?uUL-gSnKm,UxV!(t%6aV):000O85&!@)006EL05/GUD_/,VLSg?@kVFUm^Nlb2-/lk2NB]r,fB*mhKmdQ@^M)Yw01yBl]Qv;0,T(jp]]jE$Colo(^Nrv.0#"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P389

namespace DiskCovering.N24.Lower.B14.Leaf.P390
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0HB/)aV*pY!AQwk)h~Pj1Yydvr/)n?zA?D5]1)#tBqmTkH0G%)e7T?1xkB^t!G.;7oU+!sukRt$E?8i]uxwHWZi~(q00ct-p4q#7AgP8O=xa:NP0JOjwHBbzw08IUWKVS@~16Dv99RL:C7MKRn5)J&oUSncl^Nr.1[~WTgpat3eGz0(t](yi0^1bal0A2n606+Wyj0;l~r~m.o^NZ~_004i##36@P]YX5(;*E]7AV2?OCISEdKp+4D0000UAV2Uz0vg@c^0ZD&0AK(A06+i$To42J1Kt0@AV4A@5D?RF5fkAsyx_kq5ds4c2!H]u^NMXe00.BNLxBJQhjo#N^NoGP5%2%!VnP57h(rJW;^1+F00000h/@l^^M.&!A_7Fm7s4PyLLdMl!~g?U000C,]0KrwkAKuNfB6WA0ssJLfB*md2wnhR?$3CqfBu8tHGlvUX8.sOAK(6oBme,xga7~J2mk-G3TJpR2mi,@^M[Fb5CIV$^B(;O0TK[ZZy?8:L.71*^Ipja3Kjw100JQ(00cx_1N-C)(g3?+0S*8E004+c009vf0^5V!5&-PSArTM^00960[*08,cmN25hyVzP@K?q3(eC.xtRcVu078AZ0EoA^gg1ZyVIKefL-wB=KmY?;006v%xFCQ4[*q)d0097p5C8mt000O8^AT,5:KA^i1OhN000LkF00@Vc4jx"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P390

namespace DiskCovering.N24.Lower.B14.Leaf.P391
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]Q(4l4+]hbA^D$QLqt:~Wn)lM2@Oqa@xT8rwN)SiG5]n9^MEBBOPB)dAOm&)HyS@,upZI;^H_ZL5;~997y^A.0yzLn-pqUV4iA@Dga^G028IQM$N--CfG$7[Bai~^03JS^n/l4s$N@pl93P+s2;l&XFfXSt2mkQyxAwRw^NmG3:Hq*M;SKFOJ:UQT0U#2.A^eC-q98y3L-wH&m-e9(,~a#Z^3m]f8i-rQ?h7[a(gp+!oB99$1V8@PfB*pih!6k#]]R3-^Ns4f0S0=&03fFSQ,5m#06+im]r~;U003;S0[39.(oORKAOHYAAOHjc3V-9B^NTG!0AfG;FEl@vf)#iGAOHXV=BjbtKqUb4NB]mHfB*zU@yEL2?V9$T040D5008bL009mF03F5x000635fA@Q0RR9H000F500033-s5+d]]RNH:Hq/%0Dr&#xDWsUL&yLN2:/]u0Z0G.xgG!jxC8(FgMXk001d!I]y,u?1PDX@K!iX5?aKC~z(4_;0007b)*/NU^A4fgJ?e=j,v6p1B0vBDA?,m%^9:@n]0X/J,_yiP0N(%W1ONgNKmY0;I0C*vhWGYB8Q;h;2dD%HU;21R9q--:00aO4KmY&oAkUQG02JTg2l_8O[kVcf00B.@00Aa&2pQ,Id.Y-2i2m2[^5tzV@y5zs5C8!F0mm"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P391

namespace DiskCovering.N24.Lower.B14.Leaf.P392
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9~%/7L]uXpasWa?U/K%NzCtJhO0)odJ?_.w8o&P_MgQdhFZ[ebfRg_N%wP+A$O94p/:nh&#xMnklmKZ!U.*h908RodKQINk2Btt+U^2]=gZOZ01,t:E]Qxd7B#-0U$p980lmw&zz%rl)1nU55VIbe^fyH7b01*D2N5AU-ARFKP1PDL[z(4:b=BjJ0cYlrFr_g&#zyJro5gqUT0wf:+fB*mXKmY(57zg+8@w[M9]~,Vfga8WvzyJUJAOHXc00bff@w=e00N4,+00H1a06)Y)qzC]2!_[cT^4^::0RWHh2:/ria3K%;cf0=oo!^fC00e)f@y[0*3[o2G1ONB]M1Q0V,^D~s1^R;*fB*IXKmZzmAb./&34cfcm.WIX09XI[^Nr6uIJ:_q?!~ds0U#Bk^NkKX00JT,]~]tl-v?sc./@AR2ndh%1V]mJ^NqDY004l17.dQ_KmY&#e_Dgu^NjCXK!gha0:A(DjKE+3URVGK00/~X^NpE2Aq-k0jy;ba@J9BX0E7qa^NcM#00aOBSwH_Q^GSz100,:51R_Tq03,ka;!W+m01w~)ZUO)R2l-=B]-9mrfB*x#2!wzD^Hu#k.Bxy-rN96GKtM!)1ONy[00ck-0o2pL^Nic12w(xKi~u[-xBw6c0stfZ00I$Q$bcpRh)Mu2[+PsFh/-%P0Dt!oNC1$Cfe46*z1]!w#6$oi.R9F$f4-8&07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P392

namespace DiskCovering.N24.Lower.B14.Leaf.P393
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vc/9G(-mJf&gMvkPS$1]FGP$r4Rx3V4$dFKLs!T0jvL]0:%GOTloQ)U-i=z0Q@JJ4#)%21N]h~0ocG60Mr4baeyr#pcza809%j&N3aCrx5xufhz&*nK!).,sbN[3z!sner_O~0fmE-n2~,C0Wk3xmRshw2gMZKl7;qfW^NZv@fCA7E^G8)g2:#3e5CDJx=0b7g5dZ++^Mvg@01H3/L[EP0f205m:A(O).N?TS003YA1ONUAKmY?;#701X]p.g=41:Sq^G5YN09+scVp0$QBqRUY.]$t900eu#=4y6rgoHo-kca:Ph/~Zt00=w2@kYL$00=A91_F#+2XAV;fP@i7cYpr~mGA&r=BkQ)4^nvIAOH^o00JODdqxBTUhSN@0LOp+^ND:t00qJyOZXuWKha.SA^L.&5&!=OAR.5@0we+/LI5HX^Ns6V^G+;9kb@@U0RjL25Fh]n^Nb!W[?10$W6!@801z.]!~g#.001v#0wH@/-1kvWF#!Mn^1bam1OP+.00aIA^NneQ^K1z@^8!aZ,~p2?000,J03s3K[~n=K!JYsAfB?shAHV.m1ONa4%mhaKgHw2a2mk%:KmZSj^NneI^NkTZ]o+0UEvLW#5C8c9::vOF2!Mb85dZ)X6afG40MG!]^NsAB0002D0Dwefbl:j4WIzUQA^(I-z(POP]NexqJN=$S0zd!)AOHU#^Np)u^L+a&KhiAk00W"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P393

namespace DiskCovering.N24.Lower.B14.Leaf.P394
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~%_AG(-mJQvgClkO=a-e1u:E%Mbwj5%3f-0Wp8^f8,~~f0O[iflL8$698TO8(-rWfFV5qa9=xV]^QV16XO6~xd59WKqSZn?%4Od7y]x)02Kg@82_gZXkbQgAVPR:zy]1DJs.;n0@1/OJpeBl7,s+lc)%AR5E#;_n1q9WWM:x=00#ec$N&%sfPjDh,]2q.^Nrk95fAoK?#A^z002GT]~#bh0t5g5-6MNX2p9-C]73q*hyV!pfB%q(01$ux0Ehp[2!H?AAc)8iKiU8H3y.&pz#;KGF%b]@h/:B.5Jzwre=KJ:3xEI!KmY.l07w7+1b@fUKmY.n^Nopw0wEpmfQ@aiMQ8u@$N&ULfB?sh01yBG^NsBk^NsA)00JWp00Ke!0stZa^MCC-03ZM#=&Ez/ARqt#0ssI20f30?5m~Q=:Hq)&01!L:fD~YW];ZX0^NbN(Pk+[Q03*Nu=&F@NAVMGi1R;+c^M:]+^Ix1p001ceL-wG:,T(hM0FU;?x)4ji^No!:2.Lb^1!s5o^MVb002+Y*0X9H=zyE*$],6ZJ009U8^Ns3E000KR1@S:fr+;M_bO*ct1ON+*^JGZe1OP@nKjZ*N06:I5+z3Pj000FL=Bgjd0AD)segLYV0VnoZfPf.8=Bjbt^Nnsw?AH_#h5#TR!9YL%1OgB20eS!c^NsAh^G$R-0sEW3KmY)M^L@18]NNw^2:.]G4G-hT"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P394

namespace DiskCovering.N24.Lower.B14.Leaf.P395
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:fB?)74+#VaA^4tNL@^]~W=Aud0AL41KK~:%9#l#I1W&-OAOz9;y8rlsqyZ)XKOh46=L$jfU-I/A022UQSil!=KoQ6S3y(+%Ksa7tnK%jQ5I!nUkbo]EEK&fw8IS:YWdSUJz!y*h1-@z,pd2rt80ZA@#GJ$/AYDMb^L@0*0kIDMF~mdw^40_R0&nO401*HF[2YX]u=E2s=Av/yegFUeOacT9P67l$^M)Hc^BwJ59^8XV0s#O3.?lsg]]d]90s#-I5D5SP0T2KX2:.~B5g,5%F8/=j^Np;606:5P1Oxs+KtKcl[VGJU$N&HTi=*Q:0[Kq;h:!:Ti2#5I[_@ik1~b$D0ssF1AOHdY^NkHW00IO50UkgAoyGzJ^KJz;HNZqaga5z?umBJO3&Z:U^I^P;0094g4EPWLu!oQcyZ[(M^NfwW^Nrm*]]IgD0WBT;KtJFh1OPyUKqLr67e7Ei0MhJ0[~(01oq#Fbi1+-dkN_7X00n=5009C(^KcVh;q~oXJ?vU71OtEmK!5,Q5C8hW^NsAx]XZ8U^C7JtfB+=m2oN!X/lBm$^Np:-0DJyFh(H7YKmb4g^Kvmn]/~ok$KU@^6u/,r?xz~wmk$5W0ssIh001g:fI!Cq#2[Tc0TKS6]:xVYApim100FPy5HW_Z5J3.i1b;6z,~7M-1Hb-TK!gAU1ONU&KmY?[00uaK]fkHh@-37C=DU#W5itM(0ssFXAOHda^NCGd0-N"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P395

namespace DiskCovering.N24.Lower.B14.Leaf.P396
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9vc%6L@]MZVgO/9kO=X$e1vcUkr)8[d-^.y0=waVTjT.mU-k48^LR~17mNX757G=l0K8xe0IC4eIKUQ/PzxpjfGx,YEZ72ZAO=G%28IQNLIfv/fGq-TRp.e6fRaD_10(/g8c,6Ds]qP;0&DC6[+zi%VrCKz:YyH0,~ZRY&JX_/2LJ#641fRtm-exfM_On]00F:&000jH00I6Y4&Xolbbna=hyVzffA=)qf.OQR-Sc_$Z+HLx7:EE2],hgMAOIiU^MCC;03aX#jsgGxvw(m90038m]~!QB0s-a5-2.CX0D:She?A[O00F1(B:)FxET7kA2mk*0fB*pq2#?2#i2wiyfB*b^^NjV(02UX2AV2=[1ONac^NrtL^Ni11^M:s?-;ei@@7O;=02/=Q^L@5T2S/y:h/2eA*Z/;!Y[Opcv-Y78,T(jr/l_ou0LTCu0072t^M+MCBgT8bKmY(j00-m6]r~=*02KV3H!y#g]+r)e00IvG01?NK]=@3W[1k++k#GP14esn6wCDg8&/3Fl2nYZG0]]R12XO%n0ssMk)q_GD0:,($u=EhQR6_b1=A-kIAOZm%08RiT^Mv(0Kqq@u;6ky0[uBBEfB.*D6/(n$^Nrp701?(D]~,^ofB&!l0^X6cW&j2vN4vU*02^,?1ONyC"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P396

namespace DiskCovering.N24.Lower.B14.Leaf.P397
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "2;0^:]Q(4l5(=+eA^D$TL]mf~U_9i$0FVt/;eb7OwFuw;m-D7^$OzAZ.iHjmU.(WX1%ZF?3t#-(iU90jz!pEy0i*%gu#f-$FbT#0AOe78PA~.B6$E.#fGj:hPylIpq=Y820=$:y0awC?0BM!543Gh0X+TOqtOF@l39qmQ:HyL_(,4qv0_ir+fdGI2^8bC%,8uW-001NV^IPv;00)SF5R_9~0SJfw]D1%e2mp[&fC&Hq5dZ+cAOHdq^N7oS@/](E5D*]#0RjL3KmY&dAOHXZ3.Ll8^NqJ;uz&yu00Dpi^FZxCzrX%L2mk!V1ONbVOTYMd^Nnpp1b6=AKmY?42!H;1gg?iXfB[UI!VLiR(I5Z$XpjH?xIh2;,T(jI0E9pX06jne5C8x8000AU000Ysfd5b656~b1^Ns4f^NX%K@:$hAKpKDl05AXf^NqVa001[s006guXb0K/G6Ko~;ce^Y03aa#00AHX03rYcE#Kfk.?Uyr]sCM+[32Aa5D*Xl0RaF2AOHXP000AV000YoKmvEb^M[Fo=eR,qu^N.1$OvQm=Bjb+6aY3_Bd[Ei6~ERZApigH,~awX4.7&d^H%LV8-J,10lokLOFRGo00am+[40EY000gD0UZDW^Ns9OH~v6A2:1WUNC*%BfdBvi5C8xOfq($W0FZQm9[Bd]01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P397

namespace DiskCovering.N24.Lower.B14.Leaf.P398
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(3j@k)9vc%6L@]MZV*o,!is;pByo7)Pq/*1iPXPlJ0C:O1=&yUvKuiI50BwK$8yEjnZGYtepb+E$3xfQB=Ayh!0G_8FCCCKX=&P75aA-5nBp?a~fj^Y!bKnCXfESDb@W%Vx#Ka?U0V~9qAOJ!D1ONa3KmY&&+F~Ohi2n8e0zbX.1WZH##6UmfL.9gp#3I_bKhhxoir=eOP/ElK5F[Kp.@Q1*oP+/Wjqm?e-_HQ7^NDT40TU5h004FX3V-Ax]LlaZ.9Gl6W;%o?03i?6^NpQ6(f^O]1b@ekEua7Z-Q%lZ01$vR,T&ACDF6X!5[X]zmf!#Y5PxY95C8uHhzGyx2!HnwxCoGl1^lK:5fK4g0ugQl5g~^xA.+N-^Nr?[KmY)c^JnmI1.(S2^Nr?[AOHX$06+1:1^k^@A[&0~A^fC@,Xa77fB/X[^L@2h1^m3=^NmeBr~m/43IG59gn$45Sb!K9cl]mz7Z&IbqGAvLh:hX:/znnt0096C?bnAMKobxDYq$XJJOBVf"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G37.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P398

namespace DiskCovering.N24.Lower.B14.Leaf.P399
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~%)5RCFUE0]_xdfImV.td$fLhyj*R6ab/SvUQLOmR;x?va+xgz#zh+.O9VNlEQ&UfSl68GCBw)T:?0+g:XJ31bm900N(%l?uPY]2Zs0m288V(K(Jmw2p#^g,GC?/1%LvPZ_0$O)B;%;cmNTZzxy,D&-#9nAgBwKU-n%S0n8u[m!Si^&.2PO@uv3VW$s4bI6.HRpjqGjfJyj46FstckQpBY4=ed:Vjx&V=B8!w9~j.4whAl2Bp3i6M7kWf-1FQDAPeKa!2p4R2*^mY0s-aC7$N[w]r~g;1W12,5#zi7Elu$er~m:Wv-Y78F%b][00JV,ARuBK0001:f51V2^NsB@]=5Ul009FM000011NH(8]rkWB,Xb6WfEa)T0000^0t5@R002Rho&W#=^DYhlAHV.efB%4k3-+Od$#w@;04xGQ0jIzs)PMj0&VT:?#v%XzzyJUl*a!ze00C.b02My~0JVSK]+56M&JYm)0pI[t[2YY-,~c5i000%8003uz^L7D%4D%5G-9wvC2pE6,0w4g.004eGihwo%5B?pP1b!hw/*R#:Oz]8!o&W#?0002B1PB.A004[qpb#KnkMZ.Q0ssJk48Q-Y?A?_300az700I1dK*Rth[~(/2@xye%1Hb;qfB*qKfOGEe:8JI0hyXAE^N4Od^M/iA13bU~/pX.90uvAa$M??@7y:]h1[q)OfDj-J=$dpJ2Us8lfd2r43-/L?2l=U22r:Wuxlbqf-2@5L^D*ih0s#Xb5fK0b00-yOTtY+)ET6qR0ssOA7ytkO])hAg0897(12;.;zQ6@^0D%J.e_9kFXMg^+^L6!Y$L]a?03bj:0^WpZa$bW02n!LB0cmgu6)*q*lb[;q;stFyut6#07A=x-a]v($bPPm7;*ITP00c#:000zx0RssD009F52m_lOLPQM2z#.^n0004]frxYn^NgIaL~Sq+sJs9On*Rb2bO1.2zyJXJ.^H9I0SJ?q04?;o?ZW!DWBDAY+8=vmfsfz+KbOFO00)48K*ev!/uJQ%06ssXFaQ7+eSm[y;t7%5/m-:&;(gjnzn~z,8]5A0"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P399

namespace DiskCovering.N24.Lower.B14.Leaf.P400
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9~%)5R8%G+V*o/n-0sb#k#bxjqN4J$0L1@#0TG(&U/&8XRG/FEczqSXCoHOf$pP6Az(7O;3X4k0sB,]/^Ii@rG%x-@zyH4o.Y)jH8t;yJo&VE:e#;FJAOlEzw_Eh9zi9w$8Y]:EfB@yr2rohn*;^dQ0iylLEZP9kjqj~MT10:R&/WQQ^DXW:NC8:zVFus~D1ZSNb@a!k35-(emCy#jLJgoDc[yYj1?-:j.O_!K@TZ!qgo6MBRFo8!1OyBe0000GAP?8RH~-t-aSI24K@MXi1ONbj^NjUOfrtnf0lol00tNt!APV]c[~(-QgWMnU1Ao8E^G+@k$H6^opodQk009-g^K8K?1WBj;0c$[24/(/!W@W,A*L/i8cYlBo00Jb/KmXcZ00_)rAPnbt1mIvI5r:e7&j0[tzyJUmSQv*u001iY006B200w*j^Ia[WVdeq.Ab/nsfq()4!H9r:006(o00%Sx^Ng)L0MHRI[]YhQJp@b5AP9&90_%h]ouWMf1VxGe0F.,.0_p;I^A2r21Pp(FJ@vLK001TaKtRKw,~ZsC0RaOae*b_i@t+SPpWomF0EmdQF%b=e@yF(@fddGa6#,xX]sIgDyZ%Fs](t_viT,#FqC.OJ00IUGAOHXYi_VB,NPGYSGrRyqo(2LV000Dp1PB.ofB/IiJOBU)^3E:D^9?k)&j0[ccaR8#5C8=e0wU7jL?;nKiAO^$4DbL5-6NY%4%ncK000&f0Rt285C8!H]sIgD]yqVP2mlZ.zyJpT([0_?06,)h3pw5Zi1,KqI)Ffd1?=sEAI1R!2pIqW000-WARu4:^L[-*0000l=BjhcXaobE005CYKmc_t14MiP@oxT_hyVk4AOAQP^Dqx2Gt2w[fq#Gi5g,5l5P.?@03-PIL-3-;CIA2b!~g&QEWe-2gCF1j];Y$]011Ep5HN3e00AHn06=S1ARI$r,~a+Z,~a/g[T[7J]qj;F0D*@!0001h7/Qf01Q:wm^MwUC03c)k01x0$fPjI3^NqFqkuZ1w5C8s-007T1^IP*iIDmo&@y$Mf00IUf]=;on?ZW!DWA_Uy5G~*kL67Tjwm*NsFzCoZ5@I2rV(.U_8h]WW0Wa@H4)Ci"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P400

namespace DiskCovering.N24.Lower.B14.Leaf.P401
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vcx4WK$+00]_xspa()$=.?/%Jb(-=4[2r)0OH9J0L79diDH4~GGG_j1Q.w_Kx9!Ei9!Vq2m~5XDnOyp6UYXM1(E=h.j7_-.Ocu3!g@%_K!/rO06t&+egE_oC/U+600wygIeHL2LjS6O05kA[3,/,M7yU#71e3q&Azky3?ZV+50_KC2lOO:/uniCZ]~/xTE?+[v2^sMO[i*Ybx&VK@f%5=?!~zU30IUD?2mm:RXaPtN$WZ~a6aXx_2f1emg.u6l]rTL34H*5C;0[??/]Ci,]-pa92fOEYg8#aF5C=e400,-ACoc&G7%Gn_fCK-tAYgz4E?D%200Ck&02(as05[xu7:NJ;2q2IMAYh3IAY;*7007by00sO23[3sq05yAPBNl)FCEx,gKmY(5h/2n;L;JjIMW$ouyto7iz5W0I:LdUEzUu/J?Z*D&KoI_^1OMkBK*WGSr3eHd3=Lxe^3mr$2r:Kn=Awb!06=q0.KTb*Oh5jA0t[d/;vsW7/m-?r;%4h^06-*,0000%0TKZN0_qh^hzOtXy~n@T1??Pb,uL^hzEdA2Y,_PQ00Ja7L-,^efAf;C266z1a6b;L$IwJZ=DV1/KmZ5M^L_zb9f*kk[Q2b*Jiq@]AOHXZ0]]Q$U*HV?m,yfyEq;d@8/wFn!2m/65JC@6es[_BMF2*D60^=B7+rW7Uw7-T5MYCQ017YgA^f&HgvMkd5=,+r&j0[h001Jw=DO4?00ItgzraC&KgZCy2mk?GGXMYpOj_=rAFvQ$kKO-+kH7$d1i%145=-BJBm4vy8~6Nvy#v4i,v9sxU-qFOtHcAK006Z/^NfSM0L~B)@5/bT7XgR/^Nj6GL5L6!xV8Vl006*:7!WXkhoA%q5M%%Ra)0me5C8A)2r&Nw@#fx?U@i(J1I3(x0D%Jl^NoHlU!DL9]sIIHt?[&6/8Amx*+hQ4KcFDMAHV-!FaiMs8IchHCBHEdPzVq($LRVKM1X)m0^Z1w0v,VY02Yvu!*^~RNFQJzgBybBkEDKp01NK?1PmXZ000mK5D+i[^M(an:jMz)-3Oj5003S&1ONL01Pnj]Pz~$;@y]lr[1n[XfB,.pAKxTk^Nnr47Z37#YY2znEdT%!,~b:j00IUj00002/m,cHv-:G4Zh!y)0]]?KAVMGgPnd?bApidF0Rs-~5CH=M1OyBK]yq!=01"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P401

namespace DiskCovering.N24.Lower.B14.Leaf.P402
open Exact.Certificate.CompactStream
def code : Payload := ⟨21, "0RdA(1OfmR8x-//Q!@OoKmY(lQYh8_Zv2x.^H!zi,_[@58QyovM6=IrU/tlc4ge4!BeEc12k0aK7]h!3,_n3k0Z_z"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G38.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P402

namespace DiskCovering.N24.Lower.B14.Leaf.P403
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0L@]MZa]w^lkOOCC1Mcx?Bh*yj^Jc]4Qvgy63[PI=i2xRW1~dRiO&^+E0s:$PpRfj-VtRlIx#3?n7Kwj;YP8x,Fa.Q$)Bs_bVK4;T1]Z1o1ppMFU/26~4T?ygBR~vTs1TF@0fhj7DL=7+BpdjEJh@~(03blC1@2=fz)Bzh00aMkV!!_?L%-w)KmbHY@7V=/^NH,c008js5D+*,^Nij+KuB[$fB*:yh5x.V=2GeH0Uqw_DIfp.Lcst5,~a$5][c(HAKw4?KmY&*KmYs6000Ds0FZ_70uc~?^Md@401@X)1*6~q/)eE~0s#:b001IG00bc*][X!0kN?M(5iVE&3uN#y000O6^G.C*=BjtBJOBUw=c-k,qTm1j01y1h[4RsUQ6KRSKmY&#KmY&$!Xf]@00IOY[2WrT5D@2W0TKWJfB*mQ5C8xHn1~1j004l70GIrL]]P4b5C(t.]~!;^=&o@:qu:G[gaAYV^Nj3d5djh&B4Ql;/XF2/00xkc^Dho.XhZ_55fK0Y1ONnT2h0*1LO*,/L[VDpynp_%KtyAY5h1+9001T,,=sxb[[[Z[0006Z005vMh;hhF0uuL,2=w$y5D?hD0TB_cApsBh5D=;n]@pVuL.M5b00h6@58wO15fK0Z0T1~A5dabZ,]l^xB18ZEH]bvQgg,l_ghT)Y1Vm!Qh;7S?A.&2bv-qJo0DuXIKq4X;1VjKr00cwCL[FzJM2FBsLO/ijL-wH[zyJWm^NsBu0000(^92EXnj^s*][cMw000920Ug"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P403

namespace DiskCovering.N24.Lower.B14.Leaf.P404
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTw~MMEPZVgOP@-0sn_[+SrK%1YP([a^Rq02&Mb,Vy*c1xMHbG/McgM@2&f:wvYO0B8&U&~gCOC.=2[gc@hJIKUPjR8mv]zFb-XvjAu)WB@O&4!KkV*#H@)*aam3beIHV)&,M*U/1h+1rh/UP)IlAMM+~x[~O,g01ZFC^Ns4.000Kx^Ns9Ghye~R^HB9X0Du99cmNoHfCNAS1V99M0078.00=/.]ulrN1ONy:KmddQ2mk-6fB*ml1V92nL-!.KAPqnO0EhrW2!IHX^Nc1u0t7w(AQAuoJ:UQUL%aXxL@h!p00aa-06;Tb00/@F]^o:C0s-gd,]3+3=Bjb&00000fB*nN^5:+r5FhXP@y[AZ0DyppA@qBv0v?5Q7^-L!^Nr=j000Lc^Nk6,/?Fg*1Bn0sfB*nM000P/^NJ;C08w54kq@@y5dQ!FL-v?@004v3^M0]B03sqk=**Sv-y;fY=Bjb/KmcLa=S;oLAR.5i0we$c^Nd)U00F!I^M36,0uV3][vCwE00aa,^HudsM_Yr,fWSmR.RS$*AO_[M2#5dt,T(nO0006#001&T00x]wKmY)=04YEO^Ns9s2mk-OAOG,_001CB0)@+vi%-tD4TJys^NX)M00960fA^mp0Rd.Cj([A&5CEJ(0JNZ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P404

namespace DiskCovering.N24.Lower.B14.Leaf.P405
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTu0MKmKKa]xj?AO_=vZ.0U.Q&s:UzyF^$0BFysQvgyV]-B^BFa-pL3P&IfTmdp*fGNM]QjO$k0cZ07PuK%afHgn[*Z_[D3LXHA=lr%cU.yEi4FECZU.@-nOC$hOfDA+f4jcf^r2rVP&=n0j2E73pF6k_@fDA6j:L&-Y02/=Q^Nr?G000L6L-r*T00/!m^KtD!06+l4.Nypnz.=vh,~a#l01yBH0RRD#fBZ!A00--W](yl90MGyb]uTfLN(JBl03iSP0uTTY000L503E1+1R=VH=*n?JAOIi#00IC2KmY&o^Ns2r0001Q007AV]~~#S0AP:*^M(IB01+V%Ujh*T^Ns98^NkO?003wQ^Ns2~b?s[UfP_-V0EmDP=Bjd4AQ1of5fA@n:-a1b5Flat^FHl8]r~7kfI.KbGyp&U=PG&afp[CRfB*/A0058#1N-5hAOJ!DKmY&%0000Y03rn:h/DFxANdFX^F8fN]^0-a0we+dB0wMj#sVS%fCzyv1b]aP5D0[o9+,dd000eu01D#(0g-FRMDhRt^KI=O07OH,tVBdWpYRZCzs/wN00JTe5H-0&*$4mt0S3SR00R8~^Nrv.AOHis5H-ig0T(a[Kk$$U^DXT=^MUm.004gXTUZbPX_)40KmY?;00IA-0sH?ZfPerF^Ns9u0002vh/:f3A@Tvnf8,(_^3Cl$00=uo]D6r7I1q:bJ?%mzLLvYFLLeX#2T&p2iGYBZ^NMx5wOEJu3L*XcfB/Cs"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P405

namespace DiskCovering.N24.Lower.B14.Leaf.P406
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc/9L?LBJasX0P5Diyg#6f?)k$;_kGwO+.0c,#I^MVx!2A~5)WB@ZBP!yB_Xb(aIm.pr,fDKRwC+Gmw0JNwGXfOV+d;3?Sfb4([iwcQ^2#pL215g0*G=u(GLIidID/?p.)&M,fXam],fNX#bBpdpQG=wMpe*f&lKmZni^Nr^y^Nryf000BO0s]mfAVKH/4d5UEAQ2HT]oDouB4Pjm0ssFXAOHda00Q75^M@SD009fX5Bz[tp7-O&5AXl^1ONa4ArKwbA@OuYU/knz72p5=-12-XAQ2D?A^e1G001H4A@D]fAVK6HGvELM;(i=W#6SRV^NIp.Jcb4T022WN^Nr:@fC?9@]a_Dw000C=KmIHL00aOC4;qBf000O88j0-NAORFW03tvF=#Fv?Bk%wJ^2Tj/0pI[s&j0[b1%LnmfB/92frtOa7/QqP^NpoM^NrCx002k703;J2J3PQZApiIP5C9Mm^M:v^01yxVYXJZN3%~#UfB*o2000O4!TtX=Pxt=+AX^VI$YdU3Y(M_1^NOuZAOHggKmY&m^Nr?o0002r00EK!YC[h:0muLT^M;&Q01+V%p8?p8^NsAq^Fsc-09pb6^Lp+)02crM0L6d+A%Ot?cmMze2mkzl006iUJNPOhyo1PCzCZu_1O!YwKt#j.2t)t/0003zA?,wDAOJE#h-LqE5FhUN0G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P406

namespace DiskCovering.N24.Lower.B14.Leaf.P407
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8xs!,L@]MZV*o,lPz6+A]8A7DoR9$f7vcmm0pkDq^LC8H27nEMfG![o3$Op@)c^Z=z!yjWF3bXWcOVTwfG3OrAk@pde83lc:M4LUjKCK/09-4xWRMW!O(qiQ4V5I30NB$&W.UkPlmxN:0L;%R&)5TN0NEe_Nk9eG17ZN&ct^slb~$lbfB*l]pa1]@z(4/MzHsWm001_p0Du3~z#sqx0R#YG,%#4X01?TH^MY,:00BS$!5A.A[lS!f^G:aUNI(EXKmX(e002b9Kx9lr2zdlV.U]_b#6W+45Fr2+05-R%D~tdDMj!wH$N)qJf2RJc!T.w*@y]wI/I]ScArStr01yB02:/2RkRT8M9sd9S0000G1@TW9Mnnb74DbNVft*0Qz(N3kBilbef9e1L^N20C001EG8O8/8AdnCUz(^aU,^9dA000mV0B!-V0Re!34j/#kAprmZKoAfa:PP#(00AD)ZUQ6#35bAzgg[)7e,e*[zpH/$01w~k=&E(;AV44g1Ofm67:EwWNBXc3Ks*G%2mk-6L-wH-fdHVuPuhce5F[En?a%g_0zx1EM0=_MNJKyY%tQbN]*nFb00am3]D6T72nYZFfPer10RR3W,_8RgFoAbJU-u(3]r])!gbTR.^Lp[4]@r6%5)c3n5C8c9000mn&tn1+8IVKk000mCd-9,50ssFmAOHda001B$0E_J!K!4@d"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P407

namespace DiskCovering.N24.Lower.B14.Leaf.P408
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p)+t9vTu0MO7mra]ysPAO__wZ@A(uqRjvw6XL,Z42b]/]X~2~paT(qBlG~b0963eumQZ%1&)Ck5MTXVkOH6ssXzuJR0Rrv0~64JZ$Sj0n_*r7X4y9[i;+;Hpd3?I29y9^]eV!Y98&-]n*ze%02rtS(E$Yi.$)mIr5WW^=CX0@1OOlZAOQdXAOHXO06+A%=BLr?0Du4w0003%000ss002/S00eP:KlDHV0O9_u?MCLVHUZ!N?9TR]1OMOua]vGU[~Uy?s]l;,^Nnn~^MDUo0FMz5@z(a98.W5PPyhe^hyVcqU@Zb8H_C)dJ?%mzF#rGom-e9[0001o00aR*]]MCW,~au9@y7Fg0001YL.W3BKuvqh0YpFq)*/8TL.E0,02D+70U_=k1rq/OcOZy_0Ken_1?@;+02TlK^Ns4f0097:00-:m]r))s&/LLr0s$ZS00j]L^2T*E0O9_t]D/SmBh*9tpa23O000sHM1Oz#0wf:+AOHXQ^Ns7Q0001YlKoyl07OUv5&iz[2$+BYKtKQJA?,qD000f*^NqDU0HwhDs]sHK^Ngsw001BFXN!S/$b5uA000C8002Mq00ICYhyVQm^Nl4$1g,tuhY)_WzyJV1=E]Yb00FP/000m~00ATb^A!#_oVdUL0RRF32mlZXfIt7_JOKp2zt#vP00ICc01*G85BL2LfB?Ui^ImmK0Eqwx6i5I,++ZRA],?x%001ld^Ns6M@_sjINcaE$TtEaw05Jdf0f+z)^NrxV000C3062"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P408

namespace DiskCovering.N24.Lower.B14.Leaf.P409
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTx1HAEvKa]w^#AP+_izAeBHlMDcTDfI+Q4nqI:fq(R%KnVaCiU2VV^GjtxAV:hlPyvX10m7g.At()%Kn5fC0m_i&5Rd;r!JME2rqXD)4R*6tGyvwCfH_^(8c+d@fDC=1F(4[@R0E2D0CK/8zmNkQyUPMWBmpVQ5&]4s,~a+b2oLXcfPn_AKmY&pJ?%tCAOIpF0wN.ML[0kD^HXtrcYuKhfB*l;,~a#n0000jhyaMl01+mJ^M6h_]NMmV01xkf.$(YIAoCFs(f=e200e)3^Ns4.^Nr+N000Aj00IaAi8Ihd[3Q)BZ~y/g07v[&Km:pQNJIbr000X,5g8#7B+$;RydnSsNBjR]NB]r[^NrC&06V~c(GUOtBqkyw2#AR[5fAwY5daVY^M:tB^8Nlx06V+;+&_-TUFq//^KcP406-]4.OE0n#KZsp0002%^NoK?LM,GE%)lTb^Nrm+*HPdfpa23e0stf,!~g0a]@y^-3lInYlt3T/1Q19/fB?[IAOG[!2mk/!^Ns9u006UJ+9M(WB0$0U]~[bY:Hq)(004h~^HuFk0Eqwp$dCX4aex4b]wV,41b@ek$N&HU=BjbxssOy300Mu10003X001CB2$sYE5jNNW1EByAI6wplS@Aw4gh0RmAP=i!^Ns8s5C9hU00Scs07K:i0U!VXP5/M^0D%7gI0z5[5&!=HA?,pYA?,pacmMw[0EmGB2$%eT]r])]^9_6;5D16:LLn^#1%%"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P409

namespace DiskCovering.N24.Lower.B14.Leaf.P410
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x^4?MO7mrV*pV@AO_Zq]9E7$X:bAdL,nFq7:obvzxu5J/THYADgZIR0AfB6tN[)!0~5Y/BmP35fhj,+MpOw3RRSWQ0HpuYF-F2UBmgP?$+7=KwryKBZkvYPpa41X.xmBWKn6Mh82W%^U^;AQ1]45N]Xj?d,dqw5]864!2mk.&zyHL5^Ih#e](%4g0C)fYqyPW@-]Xu/004*(00e+2Kfl^+0U,bah/2v~hyW0f00e-u]%k,103!eYj&KkF5Dwq&0RaF20005!00Uqkhz-lffe-W70)PMjBme*ipdJ7~0s#O2cX$8&00000V5E1%B4=;l1HvLACLjMIF#rMrfQV2L^NempA^QMJ5u@p=AM@Ft2!MzI2ndJ$0sG%run,]t.NyEvL-wH(A?,pY&-St]2nZ4Ii2u,lz4d;q0_uc^00QR#df,4HA@yWQAOHYH00-kK0GOU/=Bjb!-v*hl=FE_Af6)K[0DuXI?Z,mmAVMM?0ud1a^NH=$^G35.=9?XMgoH!;$V5N=000035fA]Ry8ln_06:3#90Uje0000^000Dt^Nd,5RsNp.L-(K(AM?kS03bjj*8%^%5J3.d^8NUn]18be+z0:vU;7#?[;hd=0A69/^NpZP007uS?U7QzAN7Po^6l+BwrCIc0001K00c,7Bp(Yv@tpRc2mk.f076?.0wjO]0VDtb]VxCkcmMzo01P^,[TzzZ5&#eXkN^)HYyboTz4RYANZ/qpOaK4/04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P410

namespace DiskCovering.N24.Lower.B14.Leaf.P411
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vc!0G(-mJQvhN?kON0:=n]eLU4RGM[cNWdh.:8~0Z1;YNaO&FfF;[.qy@&/d:_:u(dGc8=0z9n.Rbu5?8ivm?-!Ug*o*-9OaV$jHX2^~Ri=HyfH8Kn7*GL8[v78~3]n70APpa23Ty$30i-=he/r3mSC#~W01]=GT!a7seE.Og]]Q#:KmZJY^Ns9W^NsAI0001g0001lpZUPN0RjF0=E[yI^NsAQ000HI5dgmcLGmE-ARqt$3IF~C^NcM#5Zp)q5gz~mS1^wppFjWrAMg18000mX^M:wD^8XG;06YKx1cXEYK);h*002k+i2r_^5g[x&01*F:0T2NK]wVJtoCF9%]y+x*1O!9:yhK0%utFFs5fKva^M;LS01y!][2iCU=i7qpL@h#SghV8SQ4zfaSY7_B^NsB]hyVj!^K),J02u,g^NcOPKmnith/f/G2ABvK^Ns980002bm+yNl;g9_AVgL-PhyVWqA?,r-01Nyq2txb72#7:P0Du1h$cUH#iHLvy=Bj#ehzN/J^NfDPANcbS01yxn0]]OK0?x840Ehqp$QS;sfB*ph03YA@[2Yd]5Fh]l0ssI20]]Puf.N?E02BBAC^,w%pbQWINJ1iifAjzZ5fF&~5Refu0Rj-bZy?y7zyJV6[[?z2fB*m?^NcM([=]%CE4+k15+3Zn002T%Bmp7,f9fCr2ml0o]_DVu5HJ7#kN?Mx000sH1&vZ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P411

namespace DiskCovering.N24.Lower.B14.Leaf.P412
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vc!0MMWkeV*oNkpch7F.e*3fRDcKD0MH[U/+B%-08%giy;@$)APtZK82_s2fK1pADFy%aIRI&Z2=;QPH2@4QfGIr),vHowsHC8UJh,&10AWA]7EA$3?#KxqFrWbNG6cnd04YEV-sD=%a/;&p0@gI_dH]d@0000(00KYq]3HM(000gD^Nl4v^NbNY=RVKsAOHeC^NbNZhkyVzAOHXV=Bjbt009yc0%9EiVjw?O]NMlL0El/0IEa7%)*b:Q0GNap+1/Oxe_Dh$zyKl:U;2b!n1mMEi;^2;Bm4jUx&QzG)4ae$KtKS12?a=JFcy#q1t0(d]U9I!0gwm(AmR[J(Gd?-0wP2I]D/Xf00Be)^Nlsk^NrD6^NKY4B)q%,00@i7k%+WF^H%k]2Z(/v1rYx35C9P&0!AUwhykPmL@@.$BnU@Z#J~VV,~a#lF%SR.EM:oK^J_r5B0vBE^Ns7/0000ZfFIq#50NF]0RR9KkM7^y0q+0*Fc1I%.N@nm00IO.fBGN*G/v052ndk;h/2dd,~aQ7^Nr6L4obznAOI3E,UMPTAOHd%-zr-CCGYR.B1R$6j76jZ]zwEw1Pnv_K*T=*e?]WO000mY5dY[?^4]$]05Svp$bf+efdBvhcmMzR](u6JAOPR*A:sf8NB]r-[~Uy?[Tx2sKmdck^NdiK^M),ux,1j_03$8[^L6h$^MP%905iYe1R8)K=&W(/pa1^L1PD9,^M..o8*mT*Ps9KG^M2Zx],6Lq00-a3D%C2"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P412

namespace DiskCovering.N24.Lower.B14.Leaf.P413
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vc/9L@-Pba]w^#Pz6@D,y^plnMMFUNPH3]0Aqju7;/OlA%FD%!VNG5GE4zalmUW(;m;gnlK=f&02rtk1u@6NZUQMVU.!EvEP%3pkrFT(7nUkaPk/E5fEG*vC-$q604X3OBv1ni8USLTz!/yDZ_.XcZt$Rx0Rp6w?=sof-3xrK#DD+)=Bjb]-1B/t0006501x:9[~GkMNB]swKmX(a00qQ?^NbEm:PjX35AXTE+&_-aEdT%i7/Qo(5D@2%0RR935C9MP0096H^Nr:[000mlKyLy70XO/./!l4j01?,XBp;9MKmVct14K+jhnNU_KoI~Q0su[N^N0-xG(bRufPn_A^NEl&^KR[s.WWEm00IyH1Rwy:^Ni0t00D3Z5CP__mGS[u04@lS0EB.c00ABr2:,^ckN_7P0C)fJ]on)u@:cep0eAQRh/70r5D@2@=gM*p009sG00^KS^B(.7=gM*HQ_6%(00]s==Q;@A001_t^Na1k5Fqsc0FVFxrvLyGKmdDx]y+eLya)gT9smFUEdT%i2#?Fsi2#TIiI0E(^MI]O]5AJ~H~-]b00Z0qE&K!mT:t.8WFCY,KuAE?kpOgr0BHb#5dZ)p0RaF3FaQ7v^Ns8+JOE6$;h*kIfB**ngg?h_L-wIp^Nn$YYtcae00clRAOHd&0Cr#;ARqu3A?@x20;@]vA?,wJ1Ofm5A^L.)SeO-yfnl^8i2r_UkN?OHfB(n[004/I0LPFBOKE@B0,yih1Reju1BY"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P413

namespace DiskCovering.N24.Lower.B14.Leaf.P414
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3Iqg!9vc%6R755sa]w^!&.#gmzDg@rT1WtW1qA]b@$hz$#4q[fOTVZ9]~*i(^1$tn.iHf)KprRq(s_?tOaVy$0AheT6vzNIECOV_AOk/$CQJcOH3V~jz!dx,xS^6=DJUVl0gWpvvS12m08]h-$$;Q/pd=Gw1]wfjhQJuukZ.$:lESj?^Np^~^NDS]^Kb1t-v#;@HUIzr5C8lK004*p00e*m0EiF:E[b1mAP@+Sp$5Zy^IjP_00jU4ck=61,iQdG0003X0UzG?Bp;9L^Nf!;001aM0)65UkM!OE0zJRf07w7-ga7~_^Ns5K^Nrsc5&nYCAQ1oo0q@6u^Nl;[000sH^Nq2*^6W@)AOHaN00l4r05K3AA^Ko!fLb6Re1Jd*^Kb1u06:5LqzC]2zxzc19skeX0ipmTNB~Gg2t)(?gg[(9hwq.2hzJ[907!rc[iKCD0uT/G5+VcwB0wM=UH]+!00JN&044t,;f.;Y06,uC00-i!000Dl000R92oR=$0O$Y!0ssIL^NavJ]]p,2M+E=x34g:um-itP04MkGzg+;VJ?%mzgaQHq34lW#m.WJ;04M+WyBz=lAOHXVC*lA80zdGUBmf[)^LOny00Mu1ga=DilFWn92mpWn$+!ZEd-%Z,0006Y1b@Mf^I^PL01OEJ[XB-AgoH!;^NsBoA^L+F4r$~]AP?BSA^Jo;5RixqAQ0D(1EJsm!?BKLcpN_bSQw7XAN;hF00aO306,uD^Ns9W0006b00ACAM46=l1cU$t"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P414

namespace DiskCovering.N24.Lower.B14.Leaf.P415
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8xs!,L[5bdQvfnG&.#gtd[d6;vk(CLN6rK;1SS8:^1h5*?#B,!8GtEwU.!ZaV_Jb40EF_a0,LGQr~i;dKqn:u2_%JmGJr=:kGdoRCIF,afCE4yo.IfsDwN7KiD0f)egH8dG3fv%z!anaDd+)Y0Km8a3nl/i@.+Hnq%0&G+=Tz:02%)OJU]=1^NsB^0DpG~00=wZ=&DL:AOJt#00aO4Kp+3^0ssIY1VnlS0gS]!?mqe6]y+c!z&HQ=1VFz#0Em!@F#rCL01Y4!=.1YDAVMGi1R;+cA^IkMA^fOt0$/h1CIBD+015rv^N2CL^NkKWAP@zO1Q/i.5&]AuAOIp=]r)BbK!5,V5D)+QAOHXXfF0lB03rk-0$:sVCITP-0A2t504A-ggt[C#w8TLO2!M$R0TTe_0ss-LAT0m=Iv?k,fWSmR0EhrI]O%_u002P_0skTZzxn@GG(bed0Evi*=qiH,2:(qU^Lzk3f.OQS000FIh/:.L5Bw1b00-m87k~eO^NKAzfJl%3kPiR/nrHwB0U(GV06+j3[2XmM5D*]l0RjL3AP=if0RR9Hf+8I90wO:l00IC29smFW2mk-6fB*mF7vAv$^I^gO,xh%X00013h:3tQ:-Kq*0z[j*]*fR61,L]1rTv_R00JUF;vQ,q2rmBr0s,^106+X72oh^,=BjfJ01xkW2:/2R5&!=I?Z=@v0003X0TK@9e)sPHKmXvi^GY$i!q~t6A?-:I[~)HdLI46E^NfvL0086v;*cFY0Y3l#"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P415

namespace DiskCovering.N24.Lower.B14.Leaf.P416
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9vTt~HAEvKV*o,#AO_TOa*#9uDo@FUCBzu/350+IU-jct07d^~kOBPC73c&%^D?#uBLG^r09,i$M.5Af9)t,1aD2cQa1+vi$*E~c7ZidA0K23:1:HF?vH)g4Kn-[x1:*o+et-Js6ViZiAt2A79wo%)/p,LX^Neh@00cxkXT(HA9,t5)0T0jc]D1%e@y7ox000CGpZ~T(zdyi1^3Cl$&+mW#6yM+/g&,gV000sX=BgWH0005~L[rZVi48Z*]fGbn)&KxO4S-@C@8/evi2wix7k~eM2mU_u^EvH2009yG^Bw+N[vMUEU%&tV5U7yj=i7n+^NoH:xML9hSQJD5:Hq*F,ui%p006KL^Nra+^No,=1V(rNM1xEK3BW)AAQ2HU]oDp3B4PjmfB*qt0000[cmMY[000RA01$kD]qLv%^G)q0ghXdGh:*y9h)93]BY*%2z#al(AQ2G:A^e1G0w59MA^x6=fo/c*e^Le1!Xf^#^Nn4CSV(vm01?,!^Nr:@DWh-7B:u2L000021RwtfLI45)@!]5.0eAoZfB*mi]s=3B#DD+)Prv]F000CC002Ma2tWcr5dj.kAQAuq?I[x15GVit7yt+W0KfnG^L6z+^Dpi=0(blWTTBE1^EK)s^ESmgY_Wt(0[LC*00994@xyj)IJf]01Ofm6dI*6^001G7^MW2c.NyGl#DD+),~a#q&-S46^LQ3s00M,6^Nns;009yZ]_3S%0TciK"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P416

namespace DiskCovering.N24.Lower.B14.Leaf.P417
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1p=;u8x^7_L]lRoV*o,m5CuhG?oIZ@D&Pa_Z?B~H1tEXbPr;N,fBj4W^5E=].iHe][-n*uT$lopssP0RfGLmwSXczfo.ItK08E$yqxK6Ye4.DJ9miqR3UY_k?Z:G8ke~o5C-+5=fRR897,#]C[v7BL7?DE1go8c6Wt1405fA#9ARr(B0s.leKms5V03re)2!T!n0Yw1-0Pp^+AP=ifA?,r-g=eC:000O)^Np!IAOHp9ArJrg5dZ)X5C9nB^Kv;E06-*4?aKb%41fRs]2%_Tlnev?4S)ao^NlS$007Vj1OQ^L^It7J05Spp^NMY_00Te&:-aGfK*mt~1cXFH*a(P@073iz0zgEBBuqpAv@J$v5CIS&03,n+e_B3Fm-k]*FaQ7m,~a#OqyJc?17F^%26#^@^LOk$AVd7!]y+dC:-MEu008a(]~!QB=&o@:!=vLkH~0uMkO%,300AHPKmZwV3k(1V5D+uK/lBRf^M1rr^NMaV002SX27C,e2qXjo01yKp^Hudk](u0001yw~=&W@?-9wvB^Nrn#KoTKu;cg8)00AH0]%]c:I7~zTBq9I+^Ns9q01yBnH:I0!fIt7@1ONa)00Eo[073!,0U!VXA?,p--2r]CfB*oV0s%+_5TXY4^Nj6j^NoGO^M4FG0s[Ov:i@=&2mnAohzNjzuDA#gWB:d8#]mET]]Mgg0iyr[2qFV9AWd8VKtMnM1OxyC04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P417

namespace DiskCovering.N24.Lower.B14.Leaf.P418
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~%_DL@-GYV*o,#kO4(t=.4b5q=V,ud@gf,i5u[oU.,%*7YqOL1?;v0^A~Mu9mW8.kNqh;0o,5.1gHaKFa?Ru46?]9-m86^08bbKK[IFQ%mHxt.bVT5NQnUfgaLLcYyea2xPTiXKn%zL0kVLWZD1Lw0Gay$JwO]I7MFyB1Q%44EC:JqIy4UcWBuP$]g40w2Erfz,XRbGJ:UQ,kbwaM]t^wF1Vjh,L@mN5NB]r+^NsA,2oN*g84(pQ^78A&5P$&w^Nqzk003$K0Rue%e_IGm07tfd;f:imKmY*&^Nmeh00FQ61Pu59L/XfB**~I2001Aq^MCC;03bjgQUn43U-Utf[~IiwNB]swKmX(e002P5?V^$XN:UK~001BOKllGI^M9%$03z=I3!(r3^NI0X00]s8lAnM81(o0k08Bst]_2EGAq4-baR3kiKm,T@1N-Bj0]]V9fB.e09xn+1J?%mz00004002M^5AXM2/abmzgTMd(iFk-A1WW!B]r_7Wf4~3w5D16:/pqBSKk$=603ZMYCI9]-^NMXe^2Pl,=w=-3,@QU500]s=Kfl$00zv/+h/2y*Km~A+^A+[gl8OKSJAb+_2mk--01bEu;gRh-0RadA0DuA/]D61;I1mT@o!$Tc,k(7!001ID0wf@I][YnOF#rIF^NpQN0EkFKfCP@#B(^6c6e0p5AVL4^1Rww)fCbtD]Qv.G06-]RKmG!Q00aOGb3g#Z2#D+fM3-zy]DeRN2mk-F"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P418

namespace DiskCovering.N24.Lower.B14.Leaf.P419
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(3k3q*9vT)8L@-GYV*o,#is433yhwlq6BGbcgzzRSAP0]4f5;!Y.OskQKnB.U0kMDi2G]&h5&-fCOaXP!0A2sen--Y8$OO3n0Ukgk6O$5:0dWwN0LRRb-]aUv0Z*U:2;qVZsU^Ni2mk-m^NqDc^MP(VcQxPt0Fa6Y^5$(k00CqFAOG[?fB+0a[Xez2kedJh0FZzHs]jBKKm:n(]y+qToJd4NjqdOO(,9B/0000W00IDze_B6G2mk--^Nra+000R8^NjvH5Fr!)^BwI;:i@=_KmdP#]y+eP1PBB_z.=+R5J3.f000Ca0zeW1Z_(sT01)U02mk-8:-w^r0D&$KANdFXzOVoQ002k#^KtEj06:I4ObA2(kM:gU5dd5+f9;Si7XgTffW$-VAOb#H,yrzp0s.xb-38lE^Ns2C0Dy=1zww?]upi(4JO_?*^Ns7T0001gUH?/bL-wI-KmY&#8~?^R-syWz00KYp2lxG800=WxLI48j6Z?0bvk(8M8%#g^0AK(C?[+nd1v):!02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G39.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P419
