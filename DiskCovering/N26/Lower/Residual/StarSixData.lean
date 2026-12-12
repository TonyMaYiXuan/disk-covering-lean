module

public import DiskCovering.N26.Lower.Residual.StarSixCells
meta import DiskCovering.N26.Lower.Residual.StarSixCells

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Six.Data

open DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical
noncomputable section

def row0 : Row := ⟨0/800, 74/800, (-4)/2, 3/2,
  918201/1000000, 328594/1000000, ![14487/1000000, 44547/1000000, 75558/1000000, 15322/1000000], 709628/1000000, 654505/1000000, 217862/1000000⟩
def code0 : Exact.Certificate.CompactStream.Payload := ⟨401, r"00C1&3jhO/5fBd!S8=:%1ONar%zXf0jV_M%JI32=)it[L+i)AW)6UeYtUx*Jz9#Hj1FfF6o3mQG&8NS*j?ycY+e8DNpPD)vc-]cuWZc$m?JT%#l8!k]MzH^rSjl6M2sopo-q/Xk0?S%Lwi7VKFB5~1I3)X6L#/@ZUI4t]e~bhJ.T;G(hQ93&V1P?gKPc~_=9@AbRK3&7:(~hUhzCEa;=K[s?J+eUhl_NgT//~@KY=$G;~Mot.b&PT2)(p!&tm(u??Lmjo/AXm,1O@ZFGRDX&aCJ6!wzd:-2.3Q&nCl@=y.C8OfE0dG5BWO+zaGDyfSyw))#Y$S/xDRwgnEz0E@Fr$&GGNJk@*1H6aVCO.;Kw2R=b)F48Ortq:!l&yP9]15cdlcFkfWOtaINBjCA1t.FBXbK;iGj871NaF7?![CWh*76bwwfw~7;dt8OcXIu~mGlt5Up/.[$THytFv-^uR-Z/a.d@YO+g-j!vMNlECQU+R:0H&f5IqBimg*Y%kQv]l5p+%*L5NRS*o]k+zQG)~n2l1i-%vt^+CV6!_/Mht;*^.PC44IK+rIqPSkV!I7VhbKh9T~V^MV*#0P-rW-8hDqa9AO@2WMUH$mK.#lh3G:,OC%~-ED#QO+7HDDAZJV#fJ4A+7yp)c]Re-L&HkI,*!An.0sJW6q5,d~Fa8S0eptW$96%Ys+y_q[KncVE00"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok0 : row0.verify code0=true := by native_decide

attribute [irreducible] code0

def row1 : Row := ⟨74/800, 148/800, (-4)/2, 3/2,
  876534/1000000, 313689/1000000, ![11513/1000000, 30526/1000000, 38430/1000000, 39669/1000000], 687758/1000000, 629620/1000000, 207894/1000000⟩
def code1 : Exact.Certificate.CompactStream.Payload := ⟨535, r"00C1&3jhR]5fBd!S8=:%1ONar&V2x2S8qA2w/ppDf5XZrJY1VxR4v1h,uxi&?5Vn-6K.F8wU-_9o3kagxRl!pIqKz3:OSm1aMq5FX3*^.3ps@e(EzuUL#^2wxa1RLYc,71*q_3usSY3,tbje;5:nxIlY[^pD63dAO=ZAw0V3c%o&*D)v,yDk]R%Jbv;KV$8vj!,Gv~M.J^^Dgbdvk^=-/kg&+0t&+(Y64&z=[1[98eJB2OFgeDG*K0s+t8@cJ=hXsfpLgzRcBPO*d6ARPTpChnZV&ghUmInWEwm*DeG2R^x]UgWI?ZaCA(i5R;HKhF&dbMP-;yaf1wvA#IpTc3w[)RA[dj9rvwr(T@~?@&]vuCRbnPn_bih13LUbhR37Mt!7mgaiYh$.T6WT/X[6I9-7qI~lMCd@Xz#!)7Xk)0O1Qxfe]FH2WV2F^lAykbryQI8/,=fbPMKDKFVe$Gps6U6hdkaxS@a9UE_tr;e1THe&$*V=$FkSu9Hn62Q:d2nM_+T$ZlLs-b/c[m.oQs[!m!fOFNfs@hK-eoIv1RaD)ol?X=APzY)k1RkCliBp3F#V_c:N*,ERf~Jy1Iq2ooRAYodL[G.+(UypHX[w1mdILoTKX4EZ@9_e/ai;@*Appb9Ghm6oGE$lrKBf.ga$Z!,2nRg1DZrJ*J!vfCBp;p*jD*5O$J;X]%gF5F]*CT2-sMVZ8Z.y7BMnStwSvXteKB1~&lDbtB4~mEBQV69?ejU9(+;1b=YYCiWI[YuY%seh3km#%!V=7S8cGh:Q3wY,Qw7R]ut3Ns2^=-340sD.^LZ*v9QXH^U!;E+2:,3G]mwo46W7&yd,A[^OZxyl/p??38h&FhKJlL*]v/Q2553;.*I.kH;!Qml]SEJP;)A)Y[]^FzboI2%@,n79v45ZEUx*Dn2H[&_0su_R"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok1 : row1.verify code1=true := by native_decide

attribute [irreducible] code1

def row2 : Row := ⟨148/800, 222/800, (-4)/2, 3/2,
  874367/1000000, 315162/1000000, ![18704/1000000, 14676/1000000, 31266/1000000, 43020/1000000], 683221/1000000, 622931/1000000, 207640/1000000⟩
def code2 : Exact.Certificate.CompactStream.Payload := ⟨425, r"00C1&3jhPD5DyLwXL1n]1ONjfW-@5-?~bcC,l!::%2-VAW=c6A-%AfUb^4)1f:3yb4c[tKZ;R;A6!t1dm0M-YxLqV!&oCHJ]$$$K%C6Zh2fUNPavwGb[B=(DgkIssZyZwPaOD.60q+Yomk97/7zL1b*g+*62HC*LD*#1ghzCFO+/Kb@e*F=s[:!GKl1c0IbNQJ*)JAxKQ?DEs;YMiz2zwY19,7qaKsovrY+i6/w~/)=h~W+_n=$d/pLsps+(kqK%#&wjw?hM45D9%d6gNrzNzeyP&74C!%u@L$/gI(bqJ-4PCOtEei-m+x/-BVHI7#V,;MPsj+Fq)+@bm.Bx#A!y3YMeIg=;0dXM.hbAk_:(-sMW6R,Cm7lF.rP?,4W9,iT$Qp+ZCg/n]ds(4N.4olj;k=)?jq&@FrnnnGs4]t]*Vhn93=WjGN4G$fP~R3uT?Bk36j-f6bT1RxlABO+MUt~M?^#wbMyh,gTY1D+m9v4+4zVMWpx,H;PvB!Z=3-Eh,;T2MeaR)C*iZ?&[~*;b/=QwN%:5#6=%]W0#/A)Y[eIjLO(N7pHs4]@m+VF0(^IB48UfaSsB(Qm@p*6[Tg5DtCTz;S9cqiw5/TRtG#u=*K=1D][2ZEKN)7Ol9_sEQ3xrK3(oIrSXc;!i1jBx!)O#*B+eXRNd^i:%%dxH7j]j7&B=zI^ZP7vceT6R%%bO3id#r0oS@Qjt1(An_svehutEcZdAcf2w8kC5!tIfcawl0ICL"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok2 : row2.verify code2=true := by native_decide

attribute [irreducible] code2

def row3 : Row := ⟨222/800, 296/800, (-4)/2, 3/2,
  860723/1000000, 319684/1000000, ![32961/1000000, 0/1000000, 20769/1000000, 44465/1000000], 679410/1000000, 616261/1000000, 204870/1000000⟩
def code3 : Exact.Certificate.CompactStream.Payload := ⟨295, r"00C1&3jhMA5DyLwS8=:%1ONjf%zOY~n$L#=y^5!U]%qHW!!rW(uJ0C=yMIeB0T-1KOsbHvf/cN3ZgnQYSMw$-*O9roJix&Kb0cT2ij26y!,#D#6[-s&IpFz=-EYT@ol*kKQ2UU7?~8QC10OD/d@Xz-neDAadI/M&s_SX51mE]~Ht_8O.V^-!LqMU?ENRW28*(NSQUS,t!8~y39vkh1+o9Ai+N~^^84E@1O3Ajum1U[aR7eG$(sjY1nB8X?5hY#@2?Ho@=s:dG-f;u7NCjRpDG7?l(IQ5Ycy.OK8!,;Gr$_R#LKHED4()@wZeYa]QURBOfgNCR);xw;SU(qEy~fAR;=)T.M-)[S&(-#[WHaOfmqfd#azBo9-UMA1E-kh0,&:utY9E9Hcv#V):I_#BY^k-1DfAh4fp$tum/F;tj5U=mzQ16Dkk?nPwQu$/gae+^u:)DI!u53s1ygzoRF=*1Kso4%jMMQTeJMgFL~MdP[8.M&/jo~b;N0FkGV:[H=]xDkP(Q^!Uy]ZA02KM"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok3 : row3.verify code3=true := by native_decide

attribute [irreducible] code3

def row4 : Row := ⟨296/800, 370/800, (-4)/2, 3/2,
  857370/1000000, 321506/1000000, ![41191/1000000, 0/1000000, 0/1000000, 44292/1000000], 673473/1000000, 610457/1000000, 204723/1000000⟩
def code4 : Exact.Certificate.CompactStream.Payload := ⟨285, r"00C1&3jhM04,O3sXL1n[0]_B5raS-p.g3NeuG,F.e:!W[p@xUxz][r0;Y7pJKt.Q%32HPHZ0ACN1tp_[k965I9B6/Bghp1zbL/y!uxpw?0Jj6Ek$@Cm[i&:,P/~y6J~QXifMe^o&t5[!.W3(G4Sln?K#r364m4:qARO:lFPp:Cn:UhNg5p.KDbR2llLo].+]Q~FNU]PETvHDQ%piFP5TPKsCg4zvpd82[@Pl;jc;aOD5%I;Qex9#y.;-];/wrj:I6G/xj-7aO/C?cYhIoK--,7L:;DqtiRk~gcTQ4JSARP7BnR[@n)wEK?tk?JT$vGKo0OyV,4Pu-uwg$Mvc/8MC17hhV9PNEqD$iUXtL]aPyRcT.-T1Wm/S&8tEd/oZkwm(r6WeMD+PZXf,/.;k2tYZ=i9j?3kS$3K4$-Qol=w+p0s+n,2g,&Gzjzywf2Q0&#1_nr2R@1^Z@ZnY;quf:/Hafpub2zy!~,5MJ.JXhIb)T14_=Ir@mzLWSijdV011FT00"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok4 : row4.verify code4=true := by native_decide

attribute [irreducible] code4

def row5 : Row := ⟨370/800, 444/800, (-4)/2, 3/2,
  878176/1000000, 326813/1000000, ![59805/1000000, 0/1000000, 0/1000000, 6624/1000000], 669171/1000000, 606309/1000000, 210453/1000000⟩
def code5 : Exact.Certificate.CompactStream.Payload := ⟨311, r"00C1&3jhMQ4,O3sXL1n[0]_xK.vajTho6gb%]5c)O6DOM*96^xXk0)k3EdOZy7L/HAzyM-7UNaV-(;AJ0?~LMKqX!d[+kq8dvj?$0O!wRhOUJ1ue-8,nG*EWI/2V.RS*hyYt;O_5h+n8hb;7j$R$w#SArg9VD[y:I=jIfmL..@3E~0ojh)Coe@U3hmkMY&a3qclfOFr-*sb(1lHNlbt.-gb5DI&VX/S#e@uDI=*0V=8X_OI~iaSUAL&O9ge(ORcbF.h+n:n0k%zXxHpD~v55qS,4jg8I@SbL)t3pg-Bql?c3bG?4-uL!@?.OE$wRRz0:=oILqc0a2*V8##*rXsr;7%K!,ii=:VrD-/&f@Q*)qCrvn;bQTW]W;^&(:vmAAROiqsd[$:A*Ag=/;#!cjvo:30OuK/Nkztiv[5H@45^ova,tK:9N:x2MgrU*e&Q$eRmgli@;^^e/hs:8P:AsW3CXGG8;@!4u@tH39CVH*gg[mxOk9poywu:Z&Nl,PlU!LWf&tE:J3*shB$-?0,,/k0O7DlXU,XZE=:sv500ZTV"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok5 : row5.verify code5=true := by native_decide

attribute [irreducible] code5

def row6 : Row := ⟨444/800, 518/800, (-4)/2, 3/2,
  892469/1000000, 331078/1000000, ![67643/1000000, 0/1000000, 0/1000000, 0/1000000], 670145/1000000, 612533/1000000, 214737/1000000⟩
def code6 : Exact.Certificate.CompactStream.Payload := ⟨479, r"00C1&3jhP(5DyLwH*ygX1ONtM#(e,@m%MF=,7j#&:kPNqkGw!3n_?:;e6n)&3ieA6FClz,8?i+MPZjYC=G=K22e0GddoljKkIE!_G,sj#;tszz!hRuXYgy_SA4NEQfMd!hp$RT]+?9;K:PS18kujMJ6XF4]g@((H2PO)[]a[sR]eN[dLIKZyH]uuQ,%wv]=wM^_xtG7qq97di4eKTBx1X1$c[.pE-nm^q/;DiswB4y)%XGPQH!N2:+%]Zu5cq&^+qql$Z2fKcv6jILO.IXI(13H/4V=*RwqRCfWld$Yl7*AgP:2UTV[KGXEsZsf*kD+pUvXe;/0X9@7&X;FV%FDJ&1Ge2?:r15fj%G]HB;n()X[NDNF@-v7L?,~93UL?vryGhEjv]^(/AhSN]LILULpa]SkfF)i$+ODG(wb9(1TFL1kiwU3XKD[0JH&/13lqCJnoe9=Q-WGOy!j6vvQM!H0d=B%EZqTh6o2dq^9;n%P)B@GSX7y%Ct)Snn,^i(lUqA-:n3g#F504NHZ*q8^2590*=JiN:On]@]5SiFAmuc5ZpomLgz5cCQ[zrdCVe2GVp28$py4P6c3]WK#MF40Eoa/1E2oq4gYY&U+Inh@Tyj0Hn,^WIsP+$=Wy-V4fgf:Ur[?h%$MjhNPa~(3@v-j,tu38;Gg6~yM2GP2h*#1L.66rndi;l3Vf;K,xuw9=KD^y#I=gH19s;ppIK+J:Bz@hZjI2vV@dABHxcKL;]9b^(M&)&R=,PDHLj[IX?wSJbJs&#C&UAuEF8cLQO20r=FBH@z5nSy@-~)j+J7v+U$Vvh02KM"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok6 : row6.verify code6=true := by native_decide

attribute [irreducible] code6

def row7 : Row := ⟨518/800, 592/800, (-3)/2, 2/2,
  854639/1000000, 407728/1000000, ![30072/1000000, 0/1000000, 0/1000000, 3077/1000000], 695667/1000000, 585888/1000000, 205399/1000000⟩
def code7 : Exact.Certificate.CompactStream.Payload := ⟨459, r"00C1&3jhPl5DyLwM]*Gn0]]gg#(V%?v&?T1KEulh4tKcvwb^kU-ULO.418sU3xRnNEx~]vfJVGPbJOgh(C~tN.[jC+0grr11FK$w-_9lj+M#)hsa4^HG/h])1YEL1#z~.FI%Nq50!ZXWZZ[pr#/jx~pNSfJ2u5A8MjNq=cC25bBoGd9BFq=Ks[e^z)+xCNiR;(C0nR3?WW/;iF(3&N6X,,^=.cZ/aRJOhke;6?hp%Dx)7W;f*m4vh8x0_62RLbV%M8$n!v&,.*dYtLvkL~oL.1Zu5:15vd^;7oAiPk6A@fVeh6iy7fl?2r0*(YN21,NXe2==qga6F]]=Z[F+@&.WJqQOsvH4:CA9OFm)NAZq,=b&$pg/kNK1AOv-g#[v+1~-qce7^cdJm6O0F(0h7B3xf!taS5yHCN~tGsp#1D]SiBXnbg*Eu,o$!,o@NaKzb9QZ^C@CY/%tZz[a2H~r9v(no6:n(_#9uN+C.5M,PG;,d)0XB)aot?3p*_LO8ASCltvok;HFC/Cq#^BzE(Uh9Xc[9t2k+KjD]9@=72r/1MjAm9h#baXeIKY5&bYd:C1]#^WgpR@[ChQyWVh^2?V*r(bFT@]#?@6[B6XXL.*t+oiU#=#at9Y.nwG^f00Ox0#PF7H1HDAswR+WOfQrN4:2Re;mik,]^sT-*F6tGcm2NU(G/Qy&S(?R1VE-1%Lw1QP7n2~[/IN0/ja8HN@5iMxA3Lb^/I,s&azu;Y55DtFk&0ok=@vcy8+wH=K-d56.bI9fM-Qru%m[[.c)6pd5,T&bo7xnf3]IPyZ00"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok7 : row7.verify code7=true := by native_decide

attribute [irreducible] code7

def row : Fin 8 → Row := ![row0, row1, row2, row3, row4, row5, row6, row7]
def code : Fin 8 → Exact.Certificate.CompactStream.Payload := ![code0, code1, code2, code3, code4, code5, code6, code7]
theorem accepted (j : Fin 8) : (row j).verify (code j)=true := by
  fin_cases j
  · change row0.verify code0=true
    exact ok0
  · change row1.verify code1=true
    exact ok1
  · change row2.verify code2=true
    exact ok2
  · change row3.verify code3=true
    exact ok3
  · change row4.verify code4=true
    exact ok4
  · change row5.verify code5=true
    exact ok5
  · change row6.verify code6=true
    exact ok6
  · change row7.verify code7=true
    exact ok7

theorem slice {X : ℝ} (h0 : 0≤X) (h8 : X≤(E:ℝ)) :
    ∃ j : Fin 8,X∈Set.Icc ((row j).lo:ℝ) ((row j).hi:ℝ) := by
  by_cases h1 : X≤74/800
  · refine ⟨0,?_⟩
    norm_num [row,row0,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h2 : X≤148/800
  · refine ⟨1,?_⟩
    norm_num [row,row1,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h3 : X≤222/800
  · refine ⟨2,?_⟩
    norm_num [row,row2,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h4 : X≤296/800
  · refine ⟨3,?_⟩
    norm_num [row,row3,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h5 : X≤370/800
  · refine ⟨4,?_⟩
    norm_num [row,row4,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h6 : X≤444/800
  · refine ⟨5,?_⟩
    norm_num [row,row5,E,Set.mem_Icc] at *
    constructor <;> linarith
  by_cases h7 : X≤518/800
  · refine ⟨6,?_⟩
    norm_num [row,row6,E,Set.mem_Icc] at *
    constructor <;> linarith
  refine ⟨7,?_⟩
  norm_num [row,row7,E,Set.mem_Icc] at *
  constructor <;> linarith

end
end DiskCovering.N26.Lower.Residual.Star.Six.Data
