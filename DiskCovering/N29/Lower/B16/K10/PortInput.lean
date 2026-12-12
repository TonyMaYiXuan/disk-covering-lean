module

public import DiskCovering.N29.Lower.B16.K10.DiskAtlas
public import DiskCovering.N29.Lower.B16.K10.DiskArea
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B16.K10.DiskAtlas
meta import DiskCovering.N29.Lower.B16.K10.DiskArea
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate
abbrev Port := Fin 4
abbrev Shape := Fin 1562
abbrev Shell := Fin 10
abbrev Rod := Fin 42
abbrev Face := Fin 14

structure Band where
  re : Array Int
  im : Array Int
  denominator : Nat
  deriving Inhabited
structure Family where
  price : Band
  templates : Array (Array Nat)
  index : Array Nat
  deriving Inhabited

def readPort (ntpl den : Nat)
    (reP imP tplP idxP : CompactStream.Payload) : Option Family := do
  let re ← reP.decode
  let im ← imP.decode
  guard (re.size == 10 && im.size == 10 && decide (0 < den))
  let flat ← tplP.decode
  guard (flat.size == ntpl * 42)
  let fees := Id.run do
    let mut out := Array.mkEmpty ntpl
    for i in [:ntpl] do
      let start := i * 42
      out := out.push ((flat.extract start (start + 42)).map Int.toNat)
    return out
  guard (fees.all fun a => a.size == 42 && a.all (fun x => decide (0 < x)))
  let indexRaw ← idxP.decode
  guard (indexRaw.size == 1562)
  let index := indexRaw.map Int.toNat
  guard (index.all (fun i => decide (i < fees.size)))
  return ⟨⟨re, im, den⟩, fees, index⟩

def port0Re : CompactStream.Payload := ⟨10, "0RdA(85RHv8X6iJ03k3M0]]R31zSY[l-uqru3g@e6E^6N&P!GI0DuSc"⟩
def port0Im : CompactStream.Payload := ⟨10, "0RdA(8W]iz8X6iJ00JZ$Bme*a0lCL8Sxa+P00DRms-~]vz+%c.04"⟩
def port0Tpls : CompactStream.Payload := ⟨33096, "00C1&00M%=1OoyAa0LYg004+&zW?gqJm3LEB!C5fKoSX=DNqh:Qhfm93j!@x90&v)6t=W/5ikNEkO~54Jj8$jffoQNj0#o,a3%,/bwC@JNr6bf3qk,-HLwRlKnWa:-IlwLd4XEM9BTklo[4Fl1vFq3kN~]+5C_L37z6=m-i51FS-J5xi~*Q^kR_)fzTh,LKp^hA0qFgF7y@f=Aih9E37.xcC/RE-Kq5dIqyR.^3B=P;0dvAgAT)765Gw=EMF14f0HJ]BBn07.5NHHJASYN8Lli&)0V4p:m_=c-&p-Fy*hMfDkpgr92UrSW0Z0X[BcS:)/p/wt=d2ZQUoZ/Cv4Fb2hybMzV,&~%Fgs3S1u@6D!UIPdK7vFJ2vAcfz+5sw30weJ4iO:=-8GDlWdKAX6aW!D#PR~-/mG,(6s!Spz([OjO5iRYQA7fep);9k5El%X9wSAP1v5cr1vmjSf#ab,-E=87=C-%E5_,gaArS?fTw25e7;/nGKmrg8%0Q$N0:Dg!0VD+]0+Yl7KvKVa6YRpA2m%2jpbHocunJEx%K$h.0HFe~34^QNz*UUMvH*yN0BG;82oM%fAP?CUh$Mkb13/0E3QiBEDF@rKKpZ)c&oDnv3[GDb1A]gLJ@rGblAy34DL(+P-&Yb(%pO:P1egLnazQ[?aM4cy0A!#j0)v5R0NMp8R05O46d*hi82~VV2bxd-!w;/gApjzTFbakRKp.ELDNcY6fQu2_v-cs~z!4Y?&Vs,k5g:hEfP~-Q07O0q5(!5X5Gq?(fE4GTrNAH_6=V8!qv8oi5u+M50I(xi0o#pv2n!ZW05dQk20]W-,~s^Beo6]yLO/^~fLQ?2.O5O*CwnXjzyTGo5j-#Ls0AmWfg;an%/iIP?VU)Tq9Awyj3j~d2s!8hLl7b[O9GMsTmeD]Z8#~4GQd)CsAYikVF3~W2?TT~NFb)vwE:X-P8ur!ID^^AM4$?-%z#8dWCsoapgK9&umlH$NI=u4rzcaE46@0PKsBHRnt))1Jl/d3!UP6=nc?%EAjlvA2G(Krnd^ZKF9,!Net=%30xkej7z7*(f@ESTAOa8taMHjwPXS24V,W!W%mNMpFqi@9IAQpKlY01t960)lF)#!e6rLbt0:FzP:+l69[R*VzZUSsWfEEx5ut20zK*72M3LyaKDOe3Upg=i/FoLi?I0;4_A[w7wn1D!NKnXa4/mJb61RMd?A3!xo06^P690c12kSQ.,#v^dPpaii1rw_O!5P295Aq6)dkQ59B5CIS)zzR.x7/ZXiATb-PL9Ri0r2t$K0T@UYh6wH45NL/q12a&Vu;wLIU=0&G4HiJADIf@l$SJ3AfYAU+1OWn&h!MpuGn^M3B*+0lBLP+*8)@r~QGm-EXc]5^0Fw^@LIKfAh!G45FwrPJ+/5?hk?)fxpaL=jQ,lwb3J;.=z%,H^64,#qBp]g7!+e_e0BpeE0ZHO6a4ZP81n%Gv!e:ARC/#F-fKvWI0Kozy0%Qk@5EwuubRZB3-sC6ORzU*mXar-d-C?sGJ%&L]AsB#DfIwmcGJsw/VxItp#1jw,8g;KG1ZD*R79a[[r1KLV76e/XKp+&*fnX$Q5((YFfK(!&0+j*r7KQ-S6c[9R2Eu2s6d$8N2mw,]1tjPMXJ!E+Qa_zN0pkHikEBUT1OXF_5fGqQGGlZQ(LKOa0Rfi41Uw2(C;F6hn!)s7K?0(t1O:@jkSSQ[q$6XRr#%NiIswH%rU6Og45SKE0m3t^D+m^_ZXgzrP9YEhlnloqfiwj[C.FyRcOQT$G;DTEGJq(/5]y7Z5fBg#[cO&-0KgTXqzW1Y0W,i5paj$c0J%UE9tas4C=?aX(10XhQh1Al3j!@xnFtCT-/f,&P!l+SU[*VAQjVTJ-siE/gh=ul!^jsEKr]*51I$/:Bp;,XM3K&c0YFTA35W@_V1[G~fyiJ^0Wg5LO[ry[fLLXK1tS14f_K3=0I~ov0we&Y2oHn-G*1u+2B1X%1R(*X5[+Q*5zway!ki%@;YMwh5f!0Bs06VP?bki7CIDtE1RqKWP*Vtzf*e5%Y9N3h!6X7fh(4qg0H8=72f+&:EyxN)m.:V&ARsU)07PKa1lWMt0+Y-4AXpJ,37kNsM.?f/BY:cUn]gWwq!YXXkboe,5H&IagDF6?p#Xva3.[n,P.yBfi@-+x1t$eGBG3&2NPq+&1z.=40s-wveHb4EP#]v!1OP/q00+5E%P0u!h&d._E)Ws~aDX&mAq1s=5uIuUWD,D9fEXl#G@eTaFdPW=0T+NP36KxDFoJl%VgVxsph!Rp0Bk^bEW]1WWxy.-0s]d?2G^tpAP~Y#1yKO3gA)LvkOpW3c@1Jm0RVWwkOKn+5D63lU.!~F0GNT4Ie$5f0hmQYApn3$5=IkfNWM2.U=9OHAd(U$P!;.jfP5ehQlK2%Fp:clE-!HwfP.S5Moyss7z&6MAR17f0L)MjD/Z312@Ob2HX.Mp5(Op$3kHN.APO)a0U,c(gb#rvAP=)w#1eo8fG9?zV4X:DJ?bbXffzvf!C5&-0nPwyDIgYzQlR1:asU*bB$f3F3kU%OPJlQdBO).&NF-zTVgZ4HL;1#Q5fBOj=&Fq?A?=QaVgi/pgdYeB5EU:Kte]c_1sMgCKm^C;5P)Gsh6)4$5Dl-f08)Svfk/R%dIFHmG)fU_5;BowvSDT*0GNWD%L9OqgaQHvKwcOrK!6_T0T@UhkPehoOr_891RWFt5C]k*VG)u$3[7B81qm)31VGXd-Q$aoL.U0u0CdCwB!Gk;1u@PpKtpl,ZX$qop-Q*302n^_20]iRDbNUl2gf1+Td*mJktK[[79+_!1ELlK6tI%Qt[JioO#o0Jeqk&Gq#&;xNQ8kv0we-E&:aCN8Xyq4kbr??p=_F!24Rr?XoMd~31KtP5FIxlvmqcsaR5R91VaFdXXEwpzn:5Yhy4711Q37^0YNeKgE[m8(Sn$yI1aZ5U;:m]1OUL;w+I@r&LMRe0m42a2n3i*QwXq3gkT&nK#wp$2eFk2gpg?V27rLjDj/]lD+FhNw@$l05K_,D2%t14KvEDfWdQlk1aW^f0vZpZEFfycG6Vqt7!A7x5D6dw5FAcG1VBI*0O5hzDG)L-34ntj1%UvOh(rs7!C]yb3UHAK40Ht]BB1~vf=#2D0SDJO7UM7l14EGj1Ox~^LJ%Yfg~RYf0TF@*+lU1.kf)3SnFCXgFbGftMFlmGA[phS]rmm&=9z)!z]!rA46E=7NCyETWjH:DpkVqC(1BV4NDu=77&43sggX#~p@l=IkOc;.Fc1(FK^n$7ECcLD0_KcO4q(v-2:;@eF#&P[z!jJR0D?$AJ_Kal0+syY2;hhn$Y4&yhytvDPy@=5U/Sc0fN@ABm-iu?0EPgd0uVX[frU#Dgxhie0+0dO5C]mM5ZrMeCjyX(0ZHgJ0,5umKxK%kb,sd^3j8F10R&/!RN?QBNCIXF0)j]hF%SeWKvX~$hze^ExIh#h0HT2v1P/m^4I~N*1OgkdKpGGS1kNA^8aW?dK;6h_0Y;CU3IZqrD+nG05+Ee70LXwG1ET/_2y6((3Xhl&d@V]wL-%YDhzo/g5DNi2flp9aph%cwfHHIe1p=*g2;zoV5Ge$RRw6(OC.5UC7BD;x&@EQR-Q:MbkQB%QFeES$z91AK9HE2iTu6[MB7g^R0Kqs0hz$fJFnS0a07pQM0fGW#hzN*Cgh)QqFb+s)wqO(y.N-*=V?fe$ksJs~K$W0Y0?xvJ4Il^IDPZ~#0VrgE!2p1YjU9*.K+zBgxFUe2%m8dbDTqh@Oc.M_G9Uy5L;Fy;pi.pHK!kwIcmjd^0+4@bR[3q%0YMl8ypVmu0f9TXm:q&h0BAsQ2O^Z,X~Yr&Fbir5Odt*!iU3$Zd!hmW8)qx*O9@C&1OWm7#d5;4j_%_A0%ZY7-sF7b2i5ru(Ifz-2h+p@s33f70Rc&Z0,JLJgOUIglmY=Ba!UvbDHdT)fN,95fH_d40?_cXC-:@0QV_o(fGM6J!vesHASZAZKtMoj16lx_Gl&C,j6;(lfH]x@P:6sLL-+#^P*ap0Knl;NI7NU?515OEJrD;tf[bWQVwVEJ-6B0vL@&aA9#njQ!U1Fw2q1@B-4To5fFQsm1uF,jHxLqpMi4OwP]33[7!x]%fH)+8QTI0xkPeg^tWYTg!2memBmfxzm4v7g5[ZayLIQ*UuzH]bPy#^TJ%^K;K5QhLEyw](Hv%RCAQ/i#-C;@m06-,h0RaO,h!8;3fjyZJasmW/1sIVNZh$h@AWUH#H33FK5DX9tEI/qBBmpi!3JeaxW.X@,2$_#[DIhKog8(Qn2^yK2!AxK,k?sQQ1A[I)1XxVu2q-sGGGKNPP:qw$/ZFi007QT(5P;W#2]RZKz%[J#WdfKdBN6x%AfX(H1Ius[rgk^^fFKdv1/G$lRfsl,bBEYKNC9C0APW!*5D6e9M1VxVu!w+&;gzvGApo=Zgb#!V3k/99Ab.]F)CnknP=i[J.v._qv-Yu1r,.kP&N6=x#sC$J0bu_$9wY!E7y_dt4Nq@?VEUa90L(#52e/AY%movO0B_O?0nz^,Boo0D(S!p*KobOrKrDbLLI7ArN*[kZ-Thlu0z)(aNEegD1V9iGC-?N]8,xb_vk(Lz7XX9[7w7~6AQXfF(-,j;dI2.m1vCvB#c&U^q._y[3-@VZ03Z[O7^DTQ7zv2hp@~u_07!sn0pVOxPzi=5Tc](n/oSbb%Kd=0A?/c-7GWp@eCH9+0k#r/1xy7bAiyBVx4)f$ah!+%0RW[H!#O!j0U,dm2_A:.fDpz+0R#Xhod?m=;hti2%s@pk5DG]eKt3d*!chQH0+4[+6q=EcAPNvJ+8_+NI0R$[5yLZ(KpetE2dqLdKnY.c0G1#Q6c9Nz00xgR-Q%WA2n96&ARr(qML/khM:+r;MjvG=5d/sCG*Ac#/Kv,kL/J/i888WifV(MBA@4%)U@EFTP!ixYS%6tX1OiA22w*870hUrg2M7WL5+FXv0nEUp5s(5,955dc/zv?ck?n_7!6X8Lu$kNfPzV;VXn,bh0Z1f3A[$?blqAvtKmiaAfE3@T14-);2n2:qVIqNfDBS=J!vTh15JDsYKL[XIAR,BX1*^^60ZHU4QXmX4B!P*b:5zax(nbVp1@CY7lu(E/9AKk!B*8Q$2HF5vhzJNs6=&?~UtlQ+fk=0bU@xEHA@vid5C:6eA76+9Za=kUfKw0,K:+^s1O*5Z5Cs;[5F((0iUNQ=CUOA~r8t1@x&awLfMCG+1uBSe8DI),U(SFWIuTGNU/*H!1t9[*2yhH?WPr3FU/A6bfQbM!8wzkrng:d82ok6PfLoA#i~^=+5Ge/)KoEc-Kx3NRf(g(-j0GhE6ogQC:M#))oWL0bd4cN=ZZL@0Bqu-Q#sO)FfQo^P!~lZ.h!lt!NkqUAcmYxY1u_q&4q?pifJPxu06D-.fsp]g0ZHNoNe_=f0fwL!0t1H~5I&Fy-9M_l6%0Ti3KR,dae!5b0ig*1i~yjOFldATU=S1FWWZ/L1^xuQK^C~MYI(#6XabOcGzwmbFb?-XKp,F,1R4OCH4p;CflEPfYXgOe7$w$,2n3i7U:p%ZfI+~daR6~jDuw@~DF]Rm27+f0GAw6?0&W6qFfpUzAWk4bB:-vp0!JhP6R0VWGB$([-ZQ)QfI!p^@5iShQ?*/C1[2N+f,=N)mP[fN9&=,kATS^,P((m26a@GV0Z0RZ9FPEnqMi?AF#zBr1DObckB^=$Kp/elkc_SDL:s]ZDedG63Xlp!XFwh(8IT7C)B:4+p8j,LfED0U5J[ZM$OS451&&^:fv?)Oq!Qq8xqxE-0Tv4fAW1;3B;y=+B7jmLfPsMc6od?BuiOek0DZ@5fdE6EE(gQ@naBu3K[a44K#-=%EI~]X0oUdLBnS!wK!7VC0szATfF#HUFu,II69GVh0LBDC1@%p;fN&[gSujgZh^VAy1I@:)0ZHK[kSPeFfH*)9oq.S1R)$yus5DckK&lW30+4[9-wA#.0K=?Lj8p@fDckr6L/Y*AAgD253jkIUbP!AjW8g&QNrCmx0A6^lQ,mT5x&S%IL.%r~912twAOt84q=Y9=VE]RR3Sp50*a[wRgcAUg1_;@]rHB*+IUoxVU(TQwU/k3%0S5u56(^MB?FRd.!2m)7dBP$AAO!^w-4nb!0L(zFFi,,.5Hbi57(gf;Nd$2K0OSHd3Wx#:5g,E;6rO+#0RjqOi9Q0vpdW+[2QbEoVv+#m2n7fMKq(jn7y^,lI1wNOfTVIjFoIAd0l?#vTmk^lPaqrw5.nIaX(hlEgaVTQfC*:/+/GId%Z7-oT6qAGv^FO5vjmU;EMS6Q0Enc(0b~SnFOU.IPY;(/3[BNtP$0.Rs6Y(F0?B9Qf_9c]V_LkD8ZwjsCLjd_fML#H(2M]:1hE$ZV8uY#0HJ?j1rP.^2n7mIt[T+,AizW+/:oJepee!!kQoRUfWRIh1@@*iKqMkyc!DRLulG.0AO$E4hHQWkNr2FXArk-F=aAv=6d+6yLIR*b1@1-B2oy]VDi8q(s0?kc%nAqv3Q[Lx0jLBJ5daYY0s#?Mgirzka2y~Mr81yWjW8sDq5$wnAPiy+W[HgU0wk3H5D)=J5ike]XcJ&WF=:-z1T.s;nZ$4i0E7UbB=hG%B7kslfY5*_W+bu+0,ojpkjSv0K9mNN5KtRPLBOPdgeEY6-1tbI-1W^ZfZ#:I1L6Qs0WcKC]s3[?A3@5TDHsl.BA?za0GYrzf/CS,2LzA/fU@_Rr1AvekN_earyvd,Kz$HSIG(:B0cIkCFUSF-7Z4PTfFcn.nZTt&B;Gbo7];+2T)+&(VgsQ,FcB-Q4v+#uFbM:R@JD]9!UF~Xh$RpKOb[rTMFI392Seb=FbloJbU^.zfC3u8KnqY5*.cROFP_UGFbW%:pfo53KtzBNGdu-zceMa?KobPGwh^yxf(B&(Kq%Z%0H?=/2!syAKnMuPI3oZG1M2,i4+spLQqfOH09FzpYd8U?3QyoCSb*W63/Dh$2=q3QehmOC1xx=?3.w0E69L]pGGH4Xj0GV93J6RAWFQY1%:fXA0:LCGPd[8e*5bAyEw,Zp1RxZ~FcBcQL2&:+$SeSiI1nfV5D6d%kU_UxgaKKAaBBzxKzyJm6LJsC%wP-q[i9a%#y~*&1n6JArx_n6Q*ej;9H7jQIs!QYGXRzo-3+5shF_T@9AT6I7lZ*qe0YzDFp3^ZNG#zB1P#Ok49G(YfDz6:0Ez(63c(iwDTDzCXb/t]m@Q&P7!4W%5fi8c1Q,br+=Mkrp#qr4W?j_OWO)G4Gzvl^5FQ8zBtk$EIDue5QryA0n8RG)bOMloNPs9OArS!32mpow04.-mQp$jFN&x[]=DGp*hzAFlh$p~A-RfY?96rkC1sj+]LY2hOhKRtV0SFRNFw6x8M1VM8F_Q(9VZz+NfY5@PKok/:genEBD#A.#dBOC+!vTT,2mpuyAQ3P$0rp?0!Y&0U7!,?GAW^;&fFOW5K6n(s0)+tk1B3?NY9Ina5(RcZ0Bk08gaiUKupdwqXi~s5.OEEBlmOsNgCqdp2ZBfi5D/0eB!C1U0OAF_Mg)VCunh.V(Ton-XE4%8Cy)dLK%@d)IkJvuGEf:bB7j~%5u89oz(62G0uljC1gI~Fp!z=-CUz7SfJp#I3afDd0s$5JNDPb!0]]rbf!Kg)1tA510FX=VxD2uq0C0hA1wsJ97SsjEcz^Gl0ddKIFdZ/$zzQG+p(H:M0Dwq.Nx%iPuz+ho#wq0@Acl_iKwe1h0T_:Y1A+ik69fTB5DyH]]6G]LNdO?50ZamrCrqQ@KVL8-5ODy~n1f;.6o?n58c[:ZieMC-B9Q/qj1.HLQYRn=0Zw2REI;Wi0AS:Rx10fV1ZSWe3IT;g5MN]jz)T.l0F(iE0G1jfDL=Jc5W-8Bh/4%A?c0c;4~0?/2^!Z@0EZw_0:%KMgz$9-gStQ&LLeG;kO~k62@Ojs0Cu1v(SSO00l/LEGt3W~V4z;H6c7kcodHZhQXmQmNM/AN1Q1C9.N;5u0@FkM2?bZEk[M.dGXXZmpbJO[z=%Ub0nq]pK=J272nmE#U@:AV!5RRT1Oik6a7[cwvVf*RfUy8PL.57*I1$VwKocMb5J;N8&-sTGDavR92SFkLAjk!jfTnN[q8Jc]s0~g75CISl9v~J8xQYO#,u*xwC/wt7OaX02hyaKRVPG*3NV4EMW(-k:K:APtS%6R=4G=U]31$K1q._hbFazxXR3HIC[v8rI1+hv6LIuH/1PDj~&tM=yutmTW7X!0[B&G?s04Y2GAZiZhh&d,PfP/s_1nB?jAOT6@fDlj,h2a1c2eANf!10v00%ZWH7]~%L3Qu4X16bw&DdhlC&-r6TPf!%^3;%;Q6beoW1m~av08_D;N@+tF6=n:(2)HefME)QL0O^m+qyVtXE[cHgupmsxlYnbNJuwvmG5]H%7Y~5^1i%O_pblUOC;tRw@W^;;1X2M?F;7%;6CkEw06Bmp?8k:?gkJ&lfPEkYKzKkJ0cHfUiHYlR1w-ZMD;mGBk?vC@nc=LrASx~bEFz#3QUb96Bn3nOAcPNr*+4O%mjwWT0Z0OX6fiv$j6fD(AOfAiL4be~0Yb[v0ZIg7NCh+GP$GZ^Kq).dLIB^u2wpTFAQ&JEfEfTF6af*)3P/V)1VDY15.n6l1ttOZE*wRcXYeTy1fT+f7)c,;r2yby0x^&L&I3l90)j]qKsk@z)i]Cq.ASk)AQCnKU.?.S1-9iS08-=.4h5r/hy$1cX)p:10C;ai6S=E;0P#Rv0$~7iPy:M?KmilbAHXOPk%_M=3N&W^hy=Ny45b12xvS?]a4/3j.p9Q=4r%rP2rva80VXmaUPb@/.]$#Jk]_K+fVluT0YU(.RDcd,z)(_b08#+Z(g95M0Z!qnpi&7CKqNpg/]iV&05C-CMjZk2m/jC[kbM]e!Sui[2nqympbZvOKtM7G%tYvbP!Dbbkjj92LICXo2!coeSU;:pxd1F+91a]0FbfD3K;NSx0APS3L-.9dFcF*^9$[/?NdU0G5f()OXd(dtz+Ny70RX?gr1K3DC.TxJAW_fWp8P,?7(yTdV62=0fdK$e0we%Z2^xvCL;VDFfS?UdB,VWk7%!vZhG(o$Kv];baESmYXdDCz-0kaPg#wTw0n:m$fl7K93nT&^E-I]BkB_)q0I5I_3S.g%P@PP$02PFY4H5xL0t?EN6CehR6o4p=h/2&dCwv8.0x^$V2uc_b1c(TXYbhWI0ieu)90NxhfDF(Moxy,p09uAC3t&NvB7i7B0T_:92#gH]Kow#tr2rJq1u%eEhy_a(0Wtu!1(XC66az8]1!:%9v&0Hmf=fF)QHZz#0B_b@M~DR4QgEjjfDTW.4H1AlBmsdKQeX*TnSd1@lK[NAMJ=#)7!i-ICmDe:2=t3a+/5?rNdVyiu#y1qkSriQK%_4+NdS0,5ZD4(tUwH)1*Yg61r7w[4.HMKe1IkpQh.m+2n7WLpfZREDL][bbi;2]#05D3!~nwufF8?RBtRe]3UL5Hk!_y96o6zfn1JxWDeu$,IpHDzprkSd5Fm090w@fRBLVY@oC3,P3:/UH;tqkF2@Ps00dasE6rch)3Qs?0060Zpk=W!+5I//uU?Fl,kK8~Mz~ohPCr:$mfFKDlfIvVr$an;V0A@$f0G#.Bryvm[&OllqC[AJ;9txrW2uccK11Z!]l86Ej2~blAKolSn!+:!F1O+1j2my!!z:rWb1pqh@kVydf*akEJ@CO#g%)l&Q1A]66-0VG.gXsV[08)6#7Vs=dHUUN-4HUo*o[5od(24,3QYqp9Q,VkbK[-;mbP_Wng*YUD0yPCNAdn~s7ywpaA(#,c4gm6i2;PN@JA?!f1^SnKfIt*r1lb9I)CdWXN^0+18Dj%bh?9&ECr~K_P(mPT0I[5m3QPdy1Q0%$k?p,k0HpZ]6bKTLATAMbm-h!X0Z0MB*1,70EDT8i1jGl-K%ryc#Xu=N5E6.40r7^e0dxUzjsk%bQi4baKnetiFklQ30ZAo*83Le+1YQCJKmkL=9RMmJL5g@+AP2GlAS!S-b(8;cJ?+kH0uTqw2]CyHs8b*)Q~/CF7,$3oKoU;OfI)z)10(:G0JJH=K!vo3j_,d,0)zt;kW/S~a72JC0I,Sx0^FAHC/CKgK:84P2sZ=AMF3&I4$J^Jb,)yeNPr?10wDn65C@pZAOZ*]CSV!~0Q~s=EFcMzfHaA4K@y;#L3pAd27&,U63!..r,%X&L]fkxfY3z%Q*i/fAUzm=QHY/fQi38u)CDUNAUebcvCUu4#vvFH-sF5wd![O)6cJzx-Q(kL0dh+N20j8^kOG7arZ5Er(STh50C0+cJOSgDB#-Ui%Ya3Qj4Yf2)+dN@C4vAP0RjQQ!U850umg^-PoOziu%!SI%I!IT2hf2KGAIW%;tmJw!~&CqOz-xTEA]^=1-,/+(;AH+vtSgTW)GwRAXE;lW.U~7rNTVm3UY:s0Vn].m-=jSgaJY[4+Mx86]iUxfGq?T0Hh#B0ucd04hLbGpg@.Dfd)bJ4@Oa=3CYTQgiHYnVWSWN5.n?mSwJ3609L::ZU~2-GD+^S]eC[xA[b3)2*jy=Fhg*I?ms[CM[$8QVxSP9B@0BI0,5:)I],zr-kZPF1VbVKDL7M*BB7%228jbu1:*(8lEeYRfH)E(K_&&PYy(6AAWRS:OhAkhhy;_!FC3=;ynqfsN&s*[0b:AAm~eq)X-2bC4tRiw3@&2x0YM$u$H*zd-2ZLX6r3eMnSgX4ga!fvj0nU4Kn),Q0N=__!72pps0joC5WsDO=&Z7Ek?xTCqaY3lG6AFjASo~d0+5PpS:m@;Vl#?xAf@M]fJDONat0xQ2hf00BmgV-3Wx+mb6[?#BLskgNEd.xdx#7IQb8bhSb$)@-]ic^)F*=%Kwuy-2E+j=CkXqDfx8Jnf/mIJRtSg,U^bQP:HtXM,~iZx2_A-u0F8hs1Av7o2;PO1C%8i(q#_p~F=RD)LIh#_D7/ILA$_0Z1P~NXKp-]-1uFe~Hp~ph0N?rX08xOMMMNIK1ds*.05gCo0)zn3A3y@Y&@uyO%m~@m6cYdvaRf2Ihyr8*2p5n5xKR*W(LfY]buTf1CfJj!2nmElkPIL?m;VH-i~yN_Ks?vC1R+vMq5xPye~0u93oH5f/l8FPtWMDH[2v],z.^.v2%wSxBfLJyyxWMV1PCCQ0AK@#TM=[c,?bJ=ISo&*!h#;~0tKT4kOzbUC@onkB!DD.08o]fKS4e5]6E*kVc&/R[U2=d]Qmj+1@40kub;6TK0uxc=TYe?!~]Vx?dbRA!w2:tj2Vc9;TC.QEDp;pSIjDdz*11r0Z54~M1pO(0KkB,444eGAW~p[BHX~NBL-RLgabwe5mg8U0SF)p03d)N1A+#?2nP?MpcW883nTz01Vj^ZVWgM]a)B9uVvVE.0Fx0Y0^5jg#e[=AcR)ip2#5=VfJ+bt!2ys-R0zfeFh~Uo4_dcu34-L9f&-YV1B4@BxC?LIV88;i1uL9=N&ygwSS*A9:mUyX2qW;lWdMjk2mqu4P#_yB00U49Clv8Y1OrF~Kq(jj93ub.?MhG]pf=ol6R1g*kptk2Ib-N2oFG@Wn1EP@Gl*3f01yQTMFMt#O5==Jtbjxy0)-3bDLCf=b^AuVLIMN?#g0e,Com~UP~[]]!eBs,x&V8g2tX7Qp(MbAga(Kh6n6+CfuLYM0Dy-ZGktaOo$(ldkun4V1f%.eKi^)Y=&cxRBa8u65D-@,vjb*8fF+120YHIxgaUyRXUIhB@.t_6J_0h+?AcBn!Eq1uJ/uY%WC$#TA^Q4Ut8xJL6acXWVI&P9x4&Qp5d;;-1cY_$Kvjf=0EqzV7z;!lfTj/!Fhv2xB;A!wFe7LMOdt]o09Yh_5deUS0Zsv79^#SE::v-jk?,3n!T:/5EW_U+iAvl+1d,VQ5I6@~1L1&627&-?I_jZZNnoa6V1SrF.N^?LkOYEjYd^RkvIN0?iHwj0W&uqA]^P[iNB$r2@WuwF049GQ]r~Uru:iII06mBU0YU(^^1a;r]y+lbPX0gd^KH*O0c!v2$Nqof#Asf:!~DPJhy47%](tfR@x[]2gaeiTFp~%if?-Fe@vQ:N5Svz[1[]xMO0)nnKnMu1qlyHZY6WHiU.wcg04V=0K$ZYu3/l#DK:i:jK!^[A#VP=e7#f5Fpr)[X3S.E[0uTZU5D.U_KrDiQ2ATlq65s~J0HMK510n#j0t?C3P#Oe~kph4w?aL$]47LGDL84$zAPfZ0b$_c_fVn4t0E7Yp6xcGt04O710ib]:1VRNS4:&%MfFcPn:@AX5%mfGm)*?sHBmg88SKJJThI/wIa^8fNBB0CO3St%k1P_?ZfH^0-0h57A6J[R$I6x+FNkx6Y0w^b+pc2Fmki?0OU-)~J6?JGZ+5j??pbW$/(M18#-sFqWNC65I4[:t)02I$)wSurk!T[nq/oq90m@E~tKsz^O0N=_9-EDkOFb1]&5D5;l#GoP^2AKd=7Z3,8q[*Evz.=e]1hA3,0#FDzfTSWIV.,V?79mgz;ZNcmgaVWSU.p750cL-:lmbJX0)l7).?Ua#0FZ)V)Bu$BKp?0Lxd1:!jsQ:,:FquP&:1oSnLr9pY5^depbO3caZe_@0Zt$g0:I_WXe59w1?]D#91+F/!10&^E(GmmnaBi6/ja2l6cUI8kO1s_0+ZANK%fyok%A=9p#YME1O;UuBRdcT0dBx909HW^0AN6U3P%Ey1)vUy1Hm(:C.HImLb,qt$@nPd&-&:ZA?=P74%7rjz)(W~Wby!P!UV%gAQzEOfG!XPod$qV.?UrJ0wEj$2Jzr*p+LMK0ET]nqz/U:iEXGF6ajD~1+bR?USJ3)z*rJPhlwafG6E$4q5(nv&P)JP$ezHo!2qHl1HvK!AqWGgPe4*)A~&Jp-1CcSNPsvsV*y5ilmUzaDlq80kicL,Fa:PH!bBB;z=*:[1]nZB5C]%5NMIt+fih:nL-=s@oO41sWeA8GBA@T:1g!uRYlH$6HZUnj0N~PqJOGJhoN6V]h(HRz90]CXKwJ@)0F3~k"⟩
def port0Idx : CompactStream.Payload := ⟨1562, "3jtF=0s#z~1g,;F1@S~C3knGcBUMH,07Y^fUs~8&;9Ye:*;ymQzmJFmKYrZ(u3/r0-Q&g_%676oIt@rTovJja-_8k8fZaP.O)ZZz?=s*t3HzT0)H#p9Z~$,Q0H4^TcjG$XFl;d;s2w!+GOU0q04,qE0JWd,M=ih^zMjg=)a@?kKX2QEVbX~^t4MI1fOh!vKu2Vbpbt/%$J0EP:mOA508~JF=E:&I=^/Jg-3)os0t5J$?7EUhx9^dd1p5W+00_qXJNg3!GDWfl0W2(Ghm1Bvki-g^?MDrk@q2p#b88jr2z,/eD_r?v4Dv(*elyvhHLwG^t#E5ojebZ0hCw#4B^zH9ZEH~4$+nHI3PDM:O5HZMTFBtPn5&Gd)NXTY;nDSJcF_h]F#E);O^L;rzzXWU#AEBh@cy=[Kz83oeZmN^!GD63$P-eSCE[B$86jAJz#8L+rIwMbkOSPnOPw6tBcG7~4X%Q8(9VcNM/IJeNjgzW=E;Nzdq/Jd1PAIr0m_jA2kK98?sDk5LId-%+uGW_gKV.$uQ$DjwH/(!GhzUH0j_(K%gTAofHmNX0mb3SJW1k+@50h5Jn]qwSWn3w*5wXfo=nys.N3qPis;y!s5=!f)*htWD(lUyw[4#GpSC=j1uVS6/&s!N,WA,QPkei[[S1$wYan602A~Djby.NB%mQeEPW_,J=d?R]=rqs.Fb/*cn^TDw,zcTz!c~X;]&_?$5iNibs#UG&i-x9:f[.DAUx=qUNAIxL%&cje)c(aU-E)a9=AhqPf8vM%v-Y@SKw.%w-86j~gjxX$LP8/BAsGn:6qd9m1,/#v4+wH75/8)uiKU[p5L2-0u~..^5o]0*z(vw8tYa,[m.r4i)JAgAkov!9Y5~;Z8@3[V3fusn5HGRFPz$l#7Ce#Y@zh^S]3Ra9%q1U40LvLjBl#c!f],MFAc0ko&eAZE1&^0;AUR_#CP584Kn,N!Y=]U!yb]C%W;ESi0IMyDM9&PgX=^v])Z,984Xy^-reRv2m~4[.#[bBo5mbuC08i3E1SLPps3AZ~g%ljMltSj(N]WI5(UR0)QNTf(09!](32Hzgl(i%&I(m?50n17Xl^2rzML#M4f:i]lf_)nF#sJsU6Y9_byM^i-03O$(TM$=L3mOOlgsgdFn:^ltfL*eLws5l[(UuSdY0Fw,t1W7UX4bXEZ2%we;+^!X93sdBPIBcJadOGjA8pMp&n^$7S46r+:Xy2KKw]m3z)IcFt#^:fmzca^xC1[&/Py9=sK5e!0Jij(,m:,tUf@Th%it?8vH**Fz9sSkV):WQ=GI(H]4dFCzrw#^U;TsP2nt*RuqkW?EVZye9$N.(Fo_eW3zoJN]4!yq2sVIFqPTDX7Py2E5txv[Oh?Gg40e["⟩
def readPort0 : Option Family :=
  readPort 788 10000000000 port0Re port0Im port0Tpls port0Idx
def port1Re : CompactStream.Payload := ⟨10, "0RdA(8yNr!9UUDV05T9A0]]R3:/fGo@9juTL5NX1YnFoYv7q%501y2D01"⟩
def port1Im : CompactStream.Payload := ⟨10, "0RdA(8yWx#8yg!N00JZ%Bme*acYa4O+gfJ200rPOS5EKH23u/Q00;"⟩
def port1Tpls : CompactStream.Payload := ⟨294, "00C1&0RRG~1Ox*DBwz#tVgLXIzTW?NNJek~U-.^Xzc4GPkfT5m=cuw16c7TTCvcoovXKEO1u75(3Ybg;GvKJ[Z=Ys-AOz@M3$TJb0RqYbBtRW+LIH4s6$FR[NdR0R0:lAuWIzWXW&v=5z+ylS0RW5"⟩
def port1Idx : CompactStream.Payload := ⟨1562, "00C1&0RRk^0^NsBGeiReGXMYpKSux~$l!hgn7]($J;;,AFbu!^@TvPT1aJToI]*ie2,f"⟩
def readPort1 : Option Family :=
  readPort 7 10000000000 port1Re port1Im port1Tpls port1Idx
def port2Re : CompactStream.Payload := ⟨10, "0RdA(8W-cyA0HhXGBYqA0ssI2+mc=Zu5;1@9lK$4o=Aqf898[,qAA,u1BX"⟩
def port2Im : CompactStream.Payload := ⟨10, "0RdA(92=[&92?[R000ymBme*aVn!!0c;Sgu01Lo%LKu-d9bQ4g03n"⟩
def port2Tpls : CompactStream.Payload := ⟨546, "00C1&0RRM^1q1?EGf)KuLI40YuI~Ud9wi@EpMX@:E_R7cQXGr[fKIRmKm;FYhy&rwwJFdD5[!FoU?GbJM&Q+DB;.u]Bm$A(8Tb@0rqB.keBcxv24o1C8v_gg0(yZxKu_N#bN~u&&,VEPZ6m+W*AN1qW7Ffd]r1-g#6Sp,0J0@~fKa.(09D!"⟩
def port2Idx : CompactStream.Payload := ⟨1562, "00C1&0RRk^1Ox*DG*ScvQvd)1MyvocP^xoHCjn#tMPPh)0q#Li13e@]z!t@3&Hxf[!C64-6aj8)"⟩
def readPort2 : Option Family :=
  readPort 13 10000000000 port2Re port2Im port2Tpls port2Idx
def port3Re : CompactStream.Payload := ⟨10, "0RdA(8yWx#As,$cGczzD0ssI5UGQH39SAyG(/BGQk*MymPs4C!dGlB_0ss.S"⟩
def port3Im : CompactStream.Payload := ⟨10, "0RdA(9vuJ*9v&VZ00JZ)Bme*ahe_5.#~Ai]0eB5P)H+lE;l]P?0h8k"⟩
def port3Tpls : CompactStream.Payload := ⟨4116, "00C1&0RSMB1q1?EQ(y,MA?:J(jn4oxkWL?00FrPDgFqLg2IeRU1tbr?M_UA(5Cs$pek1[(R]%O78o~GxvXR6AK^(eG03gm^R0zcl2S)&jDu76oCoupL+yLlK7Xe)mz-rMeMz]pY6s!dxkOCqA0Zm]HFbd:cD)1z#5^lpx-]d%#Qvjt9?C#ea2nt652692_LU9qc$Y.aO1uB37iXbVeNdPEMNCaU40ayTi9s(IK0cy_61.E0)0J:;krvOnVYf1p901PF7rf6rXfIm(Hak.-n0?mTb$N*Y:DI)emPy&O2lQjTR0*!bSp*W1vL;iG6z=S6]h/2rZUIPMvSv0@6Q:1@]6sa1ZKn~JC/=bHiMgm0u1@l5;ECD32zO6JuP:51t0icMD7p4Yt1w1;ehzA4#WD):Aq=Q[234.t3D2NP-K-_q+P*=mNSOSzFA8UYIHIPQg8aE+0qJCm*Kq)K%0SOVCDX6^X/mzQ@)njrg34tD*z.;.Pr2w#lLYn_6fKZ;ZU]eNe/qf+zB&i1A;SdfK-5T#$0wAMlNa$0Fk~uUAG&Tp;a36JGjRKIfrJsTo4O0LVK:_fL8$=UdohS+rpgSA@OaVlL6ab(Tz^EjZ01jFMfq6zZieL++?pBdgU;OM76fkZg59,YTaG+2)g?JI;asg!-y[W+y5yc-Yi^~wG4M@r?B5._mfu.w]A5]TKz$j%95JmCw7h:n23j@iO0EmNdji4#k6ae*z1.e2g0E1iv7z:6pA/3tRm#4&CQ2.kKAOs2%+Pz/yfG8jbqz19(074*o5E&;Bpr3#_j5.JB0nx^+2nyPJ[95HV3Ss@N5Bz=MAPRc?&Go.T/KsBK,.^j$2*d)(MP[5~N/9Y/3Uq)NCJNd_hk&3[LSh2v1LdF(vOrKsC/9~=1)4xv/pZyEFc%eqs0D(J08r2c02"⟩
def port3Idx : CompactStream.Payload := ⟨1562, "00C1&0RRk^1q1?EM_h^ig8(u[&0GLRxAOi0-XgBu&Y%x:3,rPqJbFKX@zGNR]J-V$jlf!jA:ab(;0_-G0&Kh;TTgl1BlhzE04KkI4P1Ua,@O?O173VDyug_:G0XvPT.%vJ;6sA-10ThO059g-J/KKn16^sHov[Jg3,)vM0N3Gy)gqd7?gn3@f)$P#Zo~*Gt2Heo2HD]NVu.CCRdWhzxIhxgiYg+;!Y]6?6%c@1jH4T!tZ8#I#2dl2Q2~3+7UKvR7po]hUhZfOuz3gq8OQ=K0~hF[fCKqP1HZ#L1%3e#7$s+5A%/dTMIr?(G3S*-IVvdT$uv;A8AU*DhEbMf/5d,yk)miBp(&asu4=]mZ5t,R8:Zp5Cjq]10C"⟩
def readPort3 : Option Family :=
  readPort 98 10000000000 port3Re port3Im port3Tpls port3Idx

def book : Option (Array Family) := do
  return #[← readPort0, ← readPort1, ← readPort2, ← readPort3]

def source (p : Port) := (book.getD #[]).getD p.val default
def re (p : Port) (j : Shell) :=(source p).price.re.getD j.val 0
def im (p : Port) (j : Shell) :=(source p).price.im.getD j.val 0
def den (p : Port) :=(source p).price.denominator
def fee (s : Shape) (p : Port) (r : Rod) :=
  let row:=source p
  (row.templates.getD (row.index.getD s.val row.templates.size) #[]).getD r.val 0
def selected : Array Int := (Exact.Certificate.PackedData.decode ids).getD #[]
def index (s:Shape) : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Id := ⟨(selected.getD s.val 0).toNat%3213,by omega⟩
def code (s:Shape) := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.codes.getD (index s).val 0).toNat
def ranked (s:Shape) := (List.range 286).filter (fun i=>(code s).testBit (285-i))
def rank (s:Shape) (f:Face) := (ranked s)[f.val]?.getD 286

def triangles := ((List.finRange 13).flatMap fun a=>(List.finRange 13).flatMap fun b=>
  if a<b then ((List.finRange 13).filter fun c=>decide (b<c)).map (fun c=>(a,b,c)) else []).toArray
def faceId (r : Rod) : Face:=⟨r.val/3,by omega⟩
def faceAt (s : Shape) (f : Face) : Finset (Fin 13) := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[rank s f]?).getD ∅
def labelAt (s : Shape) (r : Rod) : Fin 13 :=
  let t:=triangles.getD (rank s (faceId r)) (0,0,0)
  if r.val%3=0 then t.1 else if r.val%3=1 then t.2.1 else t.2.2

private def familyOK (row : Family) : Bool :=
  decide (0 < row.price.denominator) &&
  row.templates.all (fun a => a.size == 42 && a.all (fun x => decide (0 < x))) &&
  decide (row.index.size = 1562) &&
  row.index.all (fun i => decide (i < row.templates.size))

private def bookOK : Bool :=
  match book with
  | none => false
  | some arr => arr.size == 4 && (List.finRange 4).all (fun p => familyOK (arr.getD p.val default))

private theorem bookOK_true : bookOK = true := by native_decide

private theorem book_some_and_ok :
    ∃ arr, book = some arr ∧ ∀ p : Port, familyOK (arr.getD p.val default) = true := by
  have h := bookOK_true
  unfold bookOK at h
  cases hb : book with
  | none => simp [hb] at h
  | some arr =>
    simp only [hb, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨arr, rfl, fun p => h.2 p (List.mem_finRange p)⟩

theorem read_ok : book.isSome=true ∧ ∀ p : Port,0<den p := by
  obtain ⟨arr, hb, hok⟩ := book_some_and_ok
  refine ⟨by simp [hb], fun p => ?_⟩
  have hp := hok p
  simp only [familyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  simpa only [den, source, hb, Option.getD_some] using hp.1.1.1

private theorem ranked_len : ∀ s : Shape, 14 ≤ (ranked s).length := by native_decide
private theorem triples_len : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples.length = 286 := by native_decide
private theorem triangle_in_triple :
    ∀ idx : Fin 286,
      let t := triangles.getD idx.val (0, 0, 0)
      let f := (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[idx.val]?).getD ∅
      t.1 ∈ f ∧ t.2.1 ∈ f ∧ t.2.2 ∈ f := by native_decide

private theorem rank_mem_ranked (s : Shape) (f : Face) : rank s f ∈ ranked s := by
  have hlen : f.val < (ranked s).length := lt_of_lt_of_le f.isLt (ranked_len s)
  unfold rank
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  exact List.getElem_mem hlen

private theorem rank_lt (s : Shape) (f : Face) : rank s f < 286 := by
  have hmem := rank_mem_ranked s f
  unfold ranked at hmem
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

theorem corners : ∀ s f,rank s f<286 ∧ ∀ e : Rod,faceId e=f → labelAt s e∈faceAt s f := by
  intro s f
  have hlt := rank_lt s f
  refine ⟨hlt, fun e he => ?_⟩
  have htri := triangle_in_triple ⟨rank s f, hlt⟩
  dsimp only at htri
  unfold labelAt faceAt
  rw [he]
  dsimp only
  set t := triangles.getD (rank s f) (0, 0, 0)
  by_cases h0 : e.val % 3 = 0
  · simp only [ite_eq_left h0]; exact htri.1
  · by_cases h1 : e.val % 3 = 1
    · simp only [ite_eq_right h0, ite_eq_left h1]; exact htri.2.1
    · simp only [ite_eq_right h0, ite_eq_right h1]; exact htri.2.2

theorem prices : ∀ s p e,0<fee s p e := by
  intro s p e
  obtain ⟨arr, hb, hok⟩ := book_some_and_ok
  have hp := hok p
  simp only [familyOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨_, htpls⟩, hidxSize⟩, hidxLt⟩ := hp
  have hsrc : source p = arr.getD p.val default := by simp [source, hb]
  unfold fee
  rw [hsrc]
  dsimp only
  set row := arr.getD p.val default
  have hs : s.val < row.index.size := by omega
  have hidxEq : row.index.getD s.val row.templates.size = row.index[s.val] := by
    simp [Array.getD, hs]
  rw [hidxEq]
  have hidxMem : row.index[s.val] ∈ row.index := Array.getElem_mem hs
  have hlt : row.index[s.val] < row.templates.size :=
    of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hidxLt _ hidxMem)
  have htplEq : row.templates.getD row.index[s.val] #[] = row.templates[row.index[s.val]] := by
    simp [Array.getD, hlt]
  rw [htplEq]
  have htplMem : row.templates[row.index[s.val]] ∈ row.templates := Array.getElem_mem hlt
  have htplOK := Array.all_eq_true_iff_forall_mem.mp htpls _ htplMem
  simp only [Bool.and_eq_true, beq_iff_eq] at htplOK
  have he : e.val < row.templates[row.index[s.val]].size := by rw [htplOK.1]; exact e.isLt
  have hvalEq : row.templates[row.index[s.val]].getD e.val 0 = row.templates[row.index[s.val]][e.val] := by
    simp [Array.getD, he]
  rw [hvalEq]
  exact of_decide_eq_true
    (Array.all_eq_true_iff_forall_mem.mp htplOK.2 _ (Array.getElem_mem he))

theorem member : ∀ (s:Shape) (f:Face),faceAt s f∈DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source (index s) := by
  intro s f
  have hmem := rank_mem_ranked s f
  unfold ranked at hmem
  obtain ⟨hrng, hbit⟩ := List.mem_filter.mp hmem
  have hlt : rank s f < DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples.length := by rw [triples_len]; exact List.mem_range.mp hrng
  unfold faceAt DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.source
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.mem_toFinset]
  refine List.mem_map.mpr ⟨(DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Catalog.triples[rank s f], rank s f), ?_, rfl⟩
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · exact List.mem_iff_getElem?.mpr ⟨rank s f, by simp [List.getElem?_eq_getElem hlt]⟩
  · simpa only [code, Array.getD_eq_getD_getElem?] using hbit
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
