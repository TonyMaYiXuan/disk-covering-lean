module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block324
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP7tA?:DW=RtBI8T_KVq4S8pzzXYBa0XGwqac6]M-[ziAJza&zy^2Z)(]zoJ?(ju@.)#:g).MUL.3j:zy^IGa2ZjDG[I^jgYR4hDEI)_a80-B6np;_FqZ,8fV:L-i(A+x2qD&7t-x3q?mZcFkdLB~a8Gg/EozvXp&v$4M7+s)xF=j-7PU%E%#WiX=*YIIPhme0]Mij~YLr95jI9vG;cpTbtAiAf1[.FF00SX#WD[IJE&,AhFqHsh5GD%%n2I1UmjV3/CJ6vClmKNQGYSAOmjRV1V=rU=z%eR73z83FH30T#K)@fDVbC/ngaA+=AOZvdz.=9jBA6rrIS42K0Fc2D31$N#/Yi0[5f&l:puk]203x3PWq.~V1j=t)1H@o,4YB^sC@p&CdXHcX0~"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block324

namespace DiskCovering.N24.Lower.B16.Profiles.Block325
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MO7RcBLGuG=Q(mAUmZiwls:2=@yXN(jDhno6np;~yKb.7kYVrvKc~C^PzA)y+zN-ZLl1xr2:.]w0zvgSrUa,4zy^IKU:./,u&=sy1GrcX2I2Rt!1)Kj0l1-t8CoKc+rmh9L=3B15bg^8E/]fM!9obDwX1R+QY]?c-GX1E+SM=*p%#p!M108k+!NS]n@8tIGa_KDyqA$57v]):6]/AdTr2:.:;hR#Kw~ZmiJ_7dFcLtSoS*]%U.;EVSuh2]AQ#FE3@wUlL-,,11@A:X3/CN;3xt3eBp&hrc;$saz&r(j!Z01e2.)g1mk[x=Wyk/vhyp:w1O=nFYn1:nCNQ[G0C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block325

namespace DiskCovering.N24.Lower.B16.Profiles.Block326
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R#qGuA?/oG-XeR0b[YPBq4Pk$00!$+&-[:5pym)hMKA;Y31AVBKnA!2fDO=*z!##AbYu@eJcHl?+T7nTekk^/0FD3zBA5Xs5F6=&05=&cfwGD^GY@lwVrc,08A!FNPv(TZf@o6/YgDA$$$ByoL&%=Z@7UP9&5+jwsYE.4%Fzr~,V#l;xG@l%7PqiX5JRlFTa#[I/.G$U+/oRa09],Y3xHgq$R:abSOjD!T@ga)0FagdCBR2Z0:c0!(3yy$0^@uASOIj91@?:ZPyvLPNh$!kfg+Xyh5%nn.59o[NU,)Fa]yrgAV30G0fCAD0Zp[2fB+OqW&pzhtU~~-0G;0-V_KW+R:C9,0l.a.JeULoh#&v~M1c4Z0tg6z07M9wA@ByPD?MN+OaTJ^003x"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block326

namespace DiskCovering.N24.Lower.B16.Profiles.Block327
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP4sA?/oH=S9*X@-_vtnLzi8=Bur4sYCiv4_b~QYQPL5Cq@X4l8in8kUpz[kAMl$+pHkc7.:Ruckclu1/P$x6%aL09]:_$C4gZ;7t+8mau1zgJcHl=PT,qxu=rm&mnG:1(K8bD7T_/,iF(z!Xrw(ITY[I&CF=kgnh?A5@9o1msYtg3/*UafkvB6TBg9-blWqy=MBFdUNfzTP#U$H!,oX~&fLLGp3xYx%wMr)7r2rU02;D;i3Ni;!FqQzpKo;2;suU!JBm:egNf7]HCIG=f:XQIn!1PN2zK^FNKweXT79.?oE(n[21OvF:02fvROMuw43.L&?fCxYr0sz27Kv.9m2H?+5FcBCc0D!.;kx&IS1&DyKFc%C22xowxTmg~*Ca(dB/Oj3R41fqg5DqW]89e%"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block327

namespace DiskCovering.N24.Lower.B16.Profiles.Block328
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$MO7ObBLHJWaF1X#eU(UYkU$7xguoY3tx^]7W*,1M4bhN35F(F&05=&cfRYS8nTPcE0V)8v0lR=w1_I@hrvV=U0KiB,!8E];DEI)~.SYZw0k#$a?;,K?@yF8KPe:miF#tVq6KhnY/44tjmy+=$f@n(~h5528;lQDRL$[#Gq/,;F*dg2)R$QA~JA#A_6KhuFsH9pu9l.=wNwunC?Fl2d5QzDa#.(Z35ij_x3-^lDPzA!k7sLrU1k6nk7zu!qASC4gE)xJ;P,4k^LMZ?g1b^[!7@uM;$$&5r0Ki~kkN]jH2caPMECa^[;iK-yKz0#-%aBK95Nf#wc3eOkK@Z^N0Ah#&EposH0EQC)"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block328

namespace DiskCovering.N24.Lower.B16.Profiles.Block329
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe:cBLGuG=RtBIjQ(TKls/#*@yFB%Dgd_Bx,tj:U]UY?f%8_dd-o5YZm=w6QSbq~r;doM1%%8$3Wy0nkAMx@pa3sIgYP&92^x:k4crq.J3?0u5D6dvL%1.Xxi+[31qdRn)~(2Qk=R*Z1otAM)~Seh5%gsy5lokwq&tFpG81c5OU%gnd@^FD65yV~BEtOHL@)PnNe.&HAPb9l*,!.702aUnz)@Gx0dS_VC-+fb0=#5YK$(f60?v]]gamAW1%f~e$@v:bkdGi1-Sd*q1;+$VvOo)jfG!vpw(u6n%muWA0CoZ-+h7ai+yeRm0KQ-$QrNXGY*7F$7(h2Hsd@j9Km/exKmiaDTms,R00wd"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block329

namespace DiskCovering.N24.Lower.B16.Profiles.Block330
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨613, "0RdA(1?=)*77[8$L]/LbGXP?W8G[?b]vB318HdhFKteBo026ReN*]z=z5ph*(U3j_xfj3$024D0$UkIXu=_GuUwWWKkZa%q5L@6fE/R5G!9ocudeylFDK3u0$pnPDF$KXrjHG(iWI3TO@9PJwRHPRKx,t:#[4Hx0Y:,FDtrB5/=RAFRvQQURdkOu3XbY/;D3O4*0J93!fB-n_3oxS~#064,7GX0HKt&_0LpTIWw#TRh00o"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=204 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block330

namespace DiskCovering.N24.Lower.B16.Profiles.Block331
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h777LhGc@F:QUEo0gnxiGo[.j(TBQ%)VmK+yzykeXEW@*yC=O$C0K?5oVXA.rf^vr02r99G#gHyQxPTe[MM2CU2m-?$@&=401*0H+IJa;MSa]5U8KAKMkOveHpa].qCP3?J-W7Z;f~El3963+a0YC-oy76#bL2v@w2=x,$H@R7sT),5!A#K(WF#GTTIqnJ*7/W2=00NToO#wifAciPL-Eo.6fE)[x7HEiMKv,Z6L;dKLgG@)B5DSI@fH6Q0fcy:+k$?a0kbp5t1slamQ9e^FkT[[pK*8h=5#ccaj0vIzM,55.g,tC-TT;;qA#5NbVjZx6hz5yj81$u~$2@o4KHS:cAOt]QrAwGb%:mZN5S)f1kicd!0N_;lO=IyY6ww%s:uU%mhNh-7TbMu;9cm2*sL*IIH3ovSVk84(AVB0-*Bgj]Yz@qcSVnjs"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block331

namespace DiskCovering.N24.Lower.B16.Profiles.Block332
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77hmnB1Ih:Qvg(V!XI!qd6Pk5YLq]Hfr7,PKnQBF]?H0MAh7?40Tn?aWDo?@]qTR3To*.@0OM_Fm(ZZR1,Jy56s?tk:j*5s,~dFnTqa=rn4wn;3lfM4Db?aO?bd)Ec~8[WJPJS=z[Ouc37%p#4bKXQZ&)t;q5=]%Z~[O1iWE/@Ef56HC2%t+sDW+)5CbK?g7Ocah_-v0z@_Da2Qth),jo+m/m5q73#JDV.3RzM8RAj?b@/ut0OJ!N2?HZ^3xJjYe;l?7auqN$I2w8f/ww&[VCS$30EdHP2E7~t9CR[[!QtRQ!+:k;Sf&8Sgeo9JR2BjRg:VI60Awo;z9L,-q0ogw=u*OM=TnAt(JGM~&]kE?q*=WEfN@mTLs?#qG8)dK3H,[+dHGcUn9x)_5^t1F6cGS3.2s!fkPMLk$kl*2U@?8c5Rm]fs02rtfD/4w1!G85h(j:s77;iwR_:T$F=-E/#l/8;iyZ_qd?[*a#vllIM~GJgH1tY=9uFWxNT6CggQ3[1!((Fy2s#~(*!X)F$AP0kd_0KLYE(jq4VWH8Xh%@)DCgmYs$4o%h]!V5RVsv^DE26dsP,z/ZB-8(LKU$MhyjuS0VO~.jaZVbCWT/dEF(e(N[b)Wc?oR00qkA"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block332

namespace DiskCovering.N24.Lower.B16.Profiles.Block333
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i8V(2tB2yh4V*q4V!as0Ev8=8(tYBb2YLq]EEP!HN5CgC7R2-$s0Js1ZgZ@+y!i.6Y6Cid2!m.GCb%v;]0lHudQ_rM]1&]^[-5[9K2U~UGzJ&qc4ZtSEwQg?iu!80QfB]/:z$Rh)6e]8a#IXT8SO5xpMz]t7m:Iv!4*(6.cHnPVmw]peKn/hMCcY;9nLucOa0#n]+zN-nKKwuqh?z.5Vgy!%,joN8/m6FN;=SGq48Q/S01gJo2FKy.fFKEOb&7;,4-ZiwTqqDcCh)Mh*&hLbh[.QvA&9IK6t]t^0ZW)L&.Fw21t=?Mfz)OM0(Tn;4~][RsN8Zn4aXy4nA^me3.Lu4[sOwm4y+)+3G845A&~4a9gK%#U@dE%NChgx0G1#J@&ga8@5;vX?b[P:q5-$?=$e809S/j]=t8XP1QhIIP!aq@2th[[YlNVv4IjtgQ85%X$5D^nBmkNf-46_(kOJAnQ4~Zq6onN,LV&*!jG,thQW5_l3?yr6h:9Wrz+f*IA_FdF0dTx#I_ug[1hp+*ElXMqi^bs)8;ZQl0f(&+l!&5T5iz6y5Riuj.uzV6VM(D_0a?,rRMZuSs!EbHrl_%mJyTQBQ_op_x)jiW(XN[L6cwNX1I.%aQd5,Wq6Iq.L_NQ*0D"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block333

namespace DiskCovering.N24.Lower.B16.Profiles.Block334
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8x]=,aa0[~Qvh]W!XI!oHe&,_)hK?;2QY(b*c2c2[iz1AWDnm5Pt.@)N&pIZRxmIe2FL*o27kD+bOAyjHtWT_6bHZ#0Fx5:b9_+K4VVI(2(7xp%s+epBU_T7sDPQ~=BrO#+zsmixD,H40PX,pHR6R7lp90/fJwL+-8Z_]/fnWYqk-T[K#0W,s(;6=m-#+)(ceN4a4i4-JjNKnt@2]V4xK.+)GB_ul;tXs%c4~(NWil=-y4DeSrkAO8V7~s52O$Wa/2-%fN44./z&[S0Zk*KSgZ^15Urxg8Hx_T0UKa^xd;-?2&=6dXLPt+hyh0MTjk*HAZ%[hVVpwn5CS+01V-gIx&;5G1@0_bAa53o1w2Y10x5d9ESG;(D~y&@xlDy%-GhOV84HF^Kv2yxoIJ)r-hsY^4Ro3eH3yi;s591ThLd1tZ8e(:?J%!-HJZk*ff:$b:I4nQuK:W=-s?&3Fwc;1E6=s[K@USp)1V~~IR]:*nas3u[ve3:9S+5;Dxg;.1U(Nx!PqMIo(o]t5Fik6J.jKYBis,I[3h43j$ncl5b,%30M39wS;F]G2m?=%nVigWJk2J9akL.PL=Ez62Vx)+14q"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block334

namespace DiskCovering.N24.Lower.B16.Profiles.Block335
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW!aWx$rQvhUV!XI!)o@=d^6l4#dZPpMTTBQ%4!_r4f4eJ5S#IXO^U))&$ga#l704k@CG6(;h0e_bECd9slZ.r0hrU12WPy,+$1lNibGbjxZ;g2G$w*sO858n@2P5cHDu:vb@[~+3NiXAos4gd(3)o=L;(*gJaAOyDra9.Cf8]2^.U^vOt1KDOD,jo,pXaLp%y2Dif1@Lk!041u%3*aW]:p/mUHN:(2*e@=T1FTGe2G.J6]YVWkWC7Qd4;t3Z*4/ox2m1H]WY8C+Vgh!A01o;&2F;OVBKv;2XCuMjAOpP4$1]Q0csm?qBbmhH0bRc*GaQaUiHw^CFd:Bh63Jy@kmhG5l^le(-iy(Q6,uPSz!KCdnhK:*E9h[5CV~WXnT(uHZyLp8O$PzEp~PzyRWuuf5eE?dA*fX=Y86a_lHpwND-my*B5?:;W-KmPj0S/9C,!bML+qYX[zMu+.#KtDdp(?BMI&MK6WBh/C,zb_jYG)VT&]99+9$HXL(q?3?fbyxz?/j2CekRB0&O5bxV~)!eL$~ytU%t0/5a6(Hwb@^vzdV4xPBLp4~0@!=LK+#BoCwEvXQXhfSmV@Qn,$T2::M%gOKDtbS=r[6Q5D[OSsZDF;bOHHHpqZ1b"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block335

namespace DiskCovering.N24.Lower.B16.Profiles.Block336
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8V(5vGBh0/QUGOV!as0EBl7]@MnL)c*NcGRRH5@j$OjVZfE=nfLChdH1Hb?KKj@FH6bC!@fK3wmxxQdK1Iz(s0.F5jnTO8+tB5ZEVghtf8mI$@9KaUVl~yn;z!$?,.v&sbAS]471vT?qMz]xrSb&^(,~qbfxEt03a4bMh0o(wIYsCsEC/Q4M0GV(zfl&bW=5BJ:iotw;5F)5Z?q].JpaW1AUYHvzsF;$:cM8Y=1h4/,KmkeII2$k&MZsJE8wu((0%y3/zC4MaG(~~P4I$9.L,6!HL^7dU,xP.#0$)%S599EBF%)1hncg*rU5rtHC4h+X!5#:J7X%=Y0Hx4e5DH5QfR,Q!-rL[fhy&3Fpaj3L,,DtRAR7oSJ_,~(AIC#r)*uCc@]0[KMG,?-DsT%BX9$6C62TBE7XYJNpj-Z5P?xDLbsPvAY5@0+&N4*8(~t2uTq2+waH^HOz$@wx1VXF^jS8;!qyf,=Lad.(uz*b]gh~Pc#spR&AUg-U1&9E;4)@2:U&bInU.D8f00.FQuP[P2z(5N?34IyI,$lY87xV_M2mxP#0D?[1-6VBx:~k2zH9,djBq0rA.TXJ66~$4IfTj3-DP_r:iifNq-apG?rwp[5#3&aIDr6_!EJB5GLLeJM5Cq*1fGhwJfIGuj7zqP,T!bp^Bg@yV)dB;ZBmi@$u_k/52(e29xCsEIaDb&24nk=Q0Cf@%0T0G0tV)GyG-*27a[Y+z8lnqy0TQvx"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block336

namespace DiskCovering.N24.Lower.B16.Profiles.Block337
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl8WIW#ax=(rQUG*U!XI!o!]k?G.^AAS)~Q41#s&),EPxWKIsL@u%pkD.zyPH^?kfhLWDlGlyj&I(UI2A&G)w4Ee8Fx3m-%dlt,8Vk58nU+H:;*kD1e/C+yIGi-)N6f3q%1mCR@~4Dj*%e@.$X71MrZ3ii#aaKv.MO0JgBz1;WOX9de(knOq7$14n!Sg1~$LXt^6rKJEn^m./ERjsOk=6EG_T07=[0q5!Wk/qnxwhsXi^LE%*Zo[@X^iSaN68]@.MZ~[oUk?or]0u,1tOcj&=38g=Q0?Su6hDe1,A?bwPsF46!F(@n&C[bosP^6umhzZhyfB[$WBtRcZ3-T!wpa3uc1N9?T0mN~L01HZq3d=OL9K;avg-6t#;gGeSVJH9~BbWeLV408wnY4/[2z+2L7;2fEnvj]%WNj1x1!e)(6CR*%R%i[Kn*-&S!m0re6RQA&AV6.eM7hohS.q~N%Lov]0cqf&hK+.s3p?)45uOsD4xj.]2j~kp,~!En8N~ApiJn25S=EEGfCvXe4Cp[:z/5SiAQJ?:L-[I:8%B%-S[c,lg#e[hFi-^:1Oi~KsDMpQDnJ(S01#CGC@omVP?Sk]7BCBatQBCu09v3W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block337

namespace DiskCovering.N24.Lower.B16.Profiles.Block338
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8WIW#a#S50QUGLU!XI!avaFCFMnM1]TBQ%46l4#dZPpMTe)s;tQ2@av!~pAo1%!k5Kim@47C?BP!~o~@l;O0@Kwba:CG-pPV7CC80cE+q3m@+q*NPNSC=l~K0GV(zg3J+TCE^xoZVP^]06JU~-F=4R[SJitBC,YWWI*1b7WAOJ1)u]?3u@Hjj0@fFQ2,=XI^c9(fI5kgz#Cj7Q_rOUfJg(bE(@2U06Mo[?nlV^MGClr;jj&3319#zF&f_lT)=r$V7ve~1nYsl0wusiPlg6;D;kH*Rf?G6tQDfLfX!$DaY@Jc007@[P:OLxrW8Va0X0^w04AUS0BE(qoB%W+roarqwFm%!mjECD6951nA4A_aMTxNb0WYE[gXjT=loK/[18=igO=OZs2VyJ0#fSm26a#21Y(R*BJ[fau0Vp?Cz^PcJTLZNg05,zRZNzA[IuHtg2T:rv5&#(hhv.7y5d@4JAeoRLaYz6GfItoF[T,C(0RUKl0B%9t:yT$~=o*3n?;)!M*bZa;LyU+4qR;bMI0yq#5_*+NgafFM046]U,5fd[0t(QAKtSH47#qPicYx09M0mXh5D9:9AO_bT,w5zhei#6swg5Zf0np+A!vJ554hWJL5GSty0s@@$K#B:&V3GisXNUv:Ae;*f1&A,kh%kTwB-tu7"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block338

namespace DiskCovering.N24.Lower.B16.Profiles.Block339
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk8x]=-a&#RWQUHWk!e4+TzI6cM)hK,TjDh#+gv:tv+ziSC0N?4214/Roy21m14j:aP9Jmz@kbd_pL#W@;jDQDGYYkKd3:IJu03_t7@ZC1ofZ@mm0aXVu79dFgb-?FE0+0y+:&3x(1:gr(6GXm+Z.r3;5r8djYk@17hzZ/pfClS;a5t.MxCnrq0d4;9n(-!4p[#)I%wdcdxJZE&I]*Ot1mD46fQT&D7x),!FBCd#0,C=PMB-!412-nKE(O=a+/~HTMgR)]&fow7ptBbs6R?OIPA~xgK4JmzKBL!Qv:6ZN0sz!#Dgh6SKst#5C.NHx*I;%$O6(XL7!Bb8sIU[~ACv;EgThn,2J#C4iF3-am-zb/fPoAH7%&R3Fb1.m0&~W2Y)_K52!KEU4p/D/$?Z]/?afY~&-U9hw8oG##z+tXW&=x!Obl%h]Xvoj4N$,Y.bVrns5O8CwZQ/uNEsjw2rdCOKu!VJ7zJA(lK=+2V:E059=yC%+#6$PKn_Pujgg[$2YYmDqi9nE:TqB;5NM1E1OT=1w_!yp4)@2QAQQL%W&pO(1n~^K;mT0F04M,~Lbz_NKyu;70^98H"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block339

namespace DiskCovering.N24.Lower.B16.Profiles.Block340
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:k?&0H00fK#8WIW#Bpn.ZP/sZ3A%HewPZ9w9w?%=YwMrj76l4#c9%dhY9dIfjkbU=o1lxe]a44Vm?%(:JxCcN0t@h^C=cAGFD0cJ=V?9G~+QU=/0^l4=KnYc2[,:nRfbjr30aXVu79dpsb-?FE1t2K?*NcMm3&0MoCW(CtzF.ATMgX.Bt@6=UASZJX0B*c01A4)D0*DFMTYwQSd]Cl*1JM9Y6I/^+S%$peS22b#yTYOb1F!%Oa83Lc=F-=K1?xyaMMVyq1A(VNfOUAlq5!(%0?1,f09zOU16*kUA#wn:KnH1!1OTj%D1fE306/Z.MS$cNkY]i,*OXd^3vM^8Y5/?zz.;ZQUUAAffHu^uK.6C*67mJF07w8.*aGx])Gq-=.O5!=03988c7r~?j?HGPKqdnBB=jV-z-q7qknkQO0[:wg+B!xE]J]Ygm=DWE&,#G;=bm=)@5/X6zQ6#2ToL8~$C&j1k8$ulFSr8y?Z)?1BVJ,@zN4f7AOHk@00g?70e/VB]2gQL,~czEe;S03#sD1wK(#17JOYF4e,9D,1Q8efU;PH[76LE.1R;/2AyELDGXPo!6=m_&Cj_nB20,2f09()y0Z;%:2zVQa,75$YL-3)qTpNL4xE2&320B2%fk3!c0?nF!0GNQP25[YJ7%)NA1mFM~sA!F7!Ue.tc7cUqWrvJ703o5mfB]g!hzJ(~2%(^]00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block340

namespace DiskCovering.N24.Lower.B16.Profiles.Block341
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "2;0^:q67,Zngo&r00fu:5)KLpI2-/qFho~@CU7=G.Mn[iYLq@vD99guZPpMxeE0wn%%C_#1r7bcqac7DAUyyifEjQq2O$6WIJhR.O)x(I=c.!kF?~&~lmJlXRxmJFfMfuL0MG6$2QYxdMgRd7yj&I@UI1_!BunT_e86r23-^1X)(ap)KuowB03tXPp+x^.2!JMde+B4CAVgdf-3Av~Q0cH/cmN@i!D)f?8.zz154Qq]76Z5dj_$w2HT^F#3.&?mB;y6H5(#0.9bxPM+DZTv5*Zr8APPd53qTkWU~LL$Ko4(;q(CMCGzoye0dKN?AV[3DL7&q8-#~#&f,rzd03b321OgyX0T2,Y48V]n24Dgr0U[kr2eg1B7#nwx2gHD&019~!2!UYiFcbhJ2mlCyXUPD53G@k&1i&Z&U.?5spacsDkO6[b6hMdqgaE+EzyL%o5x=o%XdniF00amCx&A__f*61SAUX&MfUp3V08l@o9NQ9L00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block341

namespace DiskCovering.N24.Lower.B16.Profiles.Block342
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨166, "0RdA(2LJ)477[8$R7D#aQUF3#2IWvNfMMSFL*:Azf&12_GY@7O-5i5PME$[w83X@T5C8!6fK@eQFa[n803~ouqz4b@1rN9.3FrYJ?)LmlKm%D:05zDC00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=55 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family09.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block342

namespace DiskCovering.N24.Lower.B16.Profiles.Block343
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@KJm77[8$Wn&#1BLGBI=P[01(46)4Q2CKUfD9F;n0.kI41hKzptgVp0WcQy0AMBX8mJ3sUjP!-w7:/eDy(2&Y$fmk7C._zd-m_P4L_.S6Hs#q0AgPN0F=a8jDh#qL1+Nl4X7Y9OaxGX;lb=_z)b)H:w.d,SFKWs%wN%vqJBa/AOHhI1v,#70Q.23.@soqP]GiE8aF7Skps2:CD8yKfDqsSA7KKFQ2[V.0gK:1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block343

namespace DiskCovering.N24.Lower.B16.Profiles.Block344
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Op1k77hvqS7aR.G5_Op=P@~+?$yDQls]rXhyev?V*:,iRDcatT3[bRH~Whq0^H(E4q*kTCEx:UQIJ3uAH9GLKn5ttCP3?DMHB#Hzy/h+!&LzECEx:Ea+m.Z12@N_l:JB?M7$HLN:czBz+C@W]uE:t=)71=*jA1wlvi9600T]G4-VKf8GtZF)Bp@o%o0W*00g*!0]TG[@^y%.007=ZAS(nI06-,J#,ss(AOT*d91Q?C6F=rPcnZ[3:VOmx1vDH"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block344

namespace DiskCovering.N24.Lower.B16.Profiles.Block345
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h8Ws[;RYe?fLI7k&=RtB1[Xv+g83XT_E(0Px02sGktx^]e2FL)*68@=I0f8;72QYxtCEx-8(U3qI27.r=m(ZX!D$oIl?8xw,U@:p/Z(4vctRU3D1OQ?&F#GTYAD]yhVuWPS=DW4+AHo1K1@Iuc8Dd=mssP#m,~x4qFaee&s~8v!0$u.nV,8:ggjbNS1ojq?TBQ?BPop580BwZKr3T~xWSWISqX1z*1Rw/~fH,0:$_a&x6cmUKX#f,u28scspi*rp(GVS$M6j#;3y4U7KmeZzpkh!96:tewh5%qG5C#MZEGz+00sw$hAO-u%D/2]25d-JyAT$]-N&twoz$kD90Dqd"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block345

namespace DiskCovering.N24.Lower.B16.Profiles.Block346
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1q2Gm77hvqb^W1dLI71)!ao2sL0iY4wMrkl0MQf*2QY%@HGl(kf&jVz*Z^s$YK(#N4#4yPKn9]=0_lYEs(?by,~(,8U-@+GtYBbzOW*=)fqVdH0l)4nfHWoW[T)ZkoTutQ2%^s?o&YqM8NdLN:&3wEm%%#L7Qkp2-GV*]:r^pT]uE:p$WP]C00x],ix6%/!2k[mCBOj^j36xt03aHIjTJ5w01HEgKpA6Fal#ej!1&c*0Y0n%B8V.P(SQZO5IDjFfHXi[02c,Vpdx~(AQ7ZU8n[S@B7_+*K*2yO$Br5(@.$9o2Y5Qb0qiP3AWLOjV8Ou(g47?0r2rxr0te6n"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block346

namespace DiskCovering.N24.Lower.B16.Profiles.Block347
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@]uWhNaPLI6_^-V%F).c_%iD164Jm-%bxgP1?P4Nw4=kU$2&]eTHk4N-Ik?e8TX$N.tM1XbV?o8^+&m%v!tG]7lX(%Y-c-0j0p4NSxDtB5Xu$N.z(0A/7JHBc95z5pexrT]X-s:TKjLSFz9vH]/&,~xZRwE$:Kg7g9s8#zzZFcDUOB&+~wwMsAievE:CLcAto!Z8sZ2HN1BaBe?V2Y6b*0OTq@5GAU%uz++$D%7X^AQw?s).6nYaN&c77%&BFa1a3,DxeJw0bv6P6gUk~fL2Ei01/TwP-r8R7%&A[QxE^djIdx_c#*+CxDX.^M+(3y8~[h9kz#/cHGn_n79u)-I1B,%-H4k_OkpKZL:91s0OB"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block347

namespace DiskCovering.N24.Lower.B16.Profiles.Block348
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@]uayA;qLI6f~!ao2sB[Dj+hu-dHKn^=?Y5:rb=9r#sXiMM%%pf%Y=Bwu_K:$7@@5d$NYK(#Z-=~s=&-hG-4JHCA02(%+C/3KZ6s]%oz(ra:xxQdKCGZw;eJ~1EYTK+J=C76Q2Bu-ABU_SOSpXX5fDF6=Sirz(OW*;aJiGvCGZpg!Vk9Tw3G64tYLs8=,5CXaZa=GASqO:]J~_/w6An5)Ix!IwD,e15)[B7c2Xd?zflZZg05pWc0q78.WddlxXmnHv)Kmp=R8UY*s5-nGL1Cg*i*aFL3t.9V._fCR-]a%Y0iSdTEkq&UAO_oH!h(P*CgBfi0NbTV!UR-qfeVO%6T$:gfm7HBHz*D[5kWBk0[m+N2oYBTA%]:*0MP)]02"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block348

namespace DiskCovering.N24.Lower.B16.Profiles.Block349
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]uQf3;)LI6Zn=P[02u=XY^YLq?&fE0rL02[wqAbsQ(H2=l-YTbCa)CD8_2BrWo4Zpau0ih3o2QY(FhrkBa)WB#MsF%:70w~Y]&GQEOHDE.8z-7CW+pHi^1tb7!Q!xGT:jt0$fDK#;0M,I500Yu?Z]h%o[+^E3E7qw*GZpB@4LJzm0Nj88G&d9!R9G_:fPfX)z!bI(!r(wc1wqFGhyY#2f(!sH0*D1GfNW6?#01qs!Z7d=0+ELRDJTZm0Z7Aupwt6w1w6t400"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block349

namespace DiskCovering.N24.Lower.B16.Profiles.Block350
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$W+ojQLI6_&-V%F)8V7&Z51AA@0BKsKjDi3/[Ro8n05wKHZPpMP1tb7zreXi?pcg-_0BIB[2Cxxi9Kr)om%s$nG]9k4)w#Z40HtUEv-.n/t@EcR2&+H@3Wx]jHGv?qAp7@XV7dS[15@kMmw;eAP+kxL1Q,i;0Lv2iYM;IAd-m*WM&JzzM@d!w1?sH2%*6c_$HYii.NyF^6P:?Y$W3MdU]#/+f[b4](i#NDQF4#~8IdZ1LjZ[7Ap#-o0BHdN6chtd"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block350

namespace DiskCovering.N24.Lower.B16.Profiles.Block351
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77hvrbt4=cLjYB0!ao2csBFithwdZ-07^V/z[*dLKnB%VU-@*)@ZC39iFg3t5M4kT0B)e:5Cz1%zy]Q0XviOa*dBll0jx_crUEF;4=:_IZLBp/FvPq73?_F%4*]G2t-&9+FvPqQ2[Q!kp8.3L7x1GXB0@&NPhng_RHA)w001/WDNqA)4#XKuA@fFN0PX_TDu7nRA]Ykj0NDIu#DLzQumSJK4MMI0p#VzYiHVAV9S8y1P*6/sz(5^=pa[t0uw*0#4Om!0K@C/hg8:0SL196IVg=&1-]w1rf+dmTv7rM4k+G2@E#3gPL.@V4&@Ii,!GJXi0xgEdpdf/pcVS@nIT$PhAfj9zdhqBVfYtEehmVJVz(2:2z(0foLOcWm*-E6a6jPZ"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block351

namespace DiskCovering.N24.Lower.B16.Profiles.Block352
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vWF]ROLI71_-V%F)Xpe[,Ab.1E3z1KwG[C(ZN*@7?Kn7a1;ks;I68He05FJ1o04AX35CO!#U-.QRpt?%a14x(9?aNF)w:QiO0BXRB:44s~OKz_$fGHpYH8T&tt]_PqAOlfC0hfS@)j(aK@yCr$m-lQXs~8wA348!bQ_/)kyaX=+93mn=]culVC+k$AW+&*#001@?77:GTcr]/eh$.ij0B,?Tz*Ln)QUDFFhyca[mjE@Oj-aMP3=Z:3=c:kS-0DeHw1E*a4Th)yfP[hh,~*AU15?VV=Cb84-PCJY0MP&uvK^[@Iy?iAq&g%#/.pDlH3HHVC@uEp8wXJW2#6G0G/Nk.BZOiABP0PdVSuJk4q]@t5Ez27EMwS+5X1&(W;uk9#6y?X0Q:.60E8:;0/YC"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block352

namespace DiskCovering.N24.Lower.B16.Profiles.Block353
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77@]vaYY-&Qvg+V!ao2t$9-#l%6@B/q5Y9p0A/e[j0?]WbO2*j0onkG7r(f&1^nYoIfMsLd-ngk$RG[g]eTPTF]2/V-=~-_paUCqVwec40i$&Q0l,86E5yEqBCe1HzF.Az-4JmIz$siyw?%]6C]O]7GY[LjfOG(320X,Tz5*#ghbe#zVQeGOqW?GD$S3Pm!e%GvZxP5(Hy]85HmpP,55tiBLa~8ak4E4OiD3u.@&5Q#!-pwDhCoJ8C1wJ$z(hz$.i[-)fZ;EA0Zk-q&/qM2K!8ay$qCM@cxhP)D;ByI#f5@G0g$bPaKIRd4gvx~Ep~xkV1bC,Kos6CU7/R+z[(eG9YBD2gb)Nb.GiT6R^66foCYo,xC)39fC-:~C;620q(ETaK&j#Ycme]Y0~X^5EEu+cD/Z__h/3dAEG85IA=F7?5&&aJM2x5r06_"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block353

namespace DiskCovering.N24.Lower.B16.Profiles.Block354
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j5();hGBg^(QvgS2!ao2sB@tEqD1OGLU.yjrK(+v40eANn0AeNZLChevCGY[tQIJ3u^Mmbb0LF_g:&3xnPe2AX0L3s700Twpg$00!1t,M5-3A%o+_^)/68H,[EiejC#J1_Qz!WF^F[0+o,mqE#Pyvm/0AqlP00YwelwZJ383g=m@)Nt8!ci#+%Yu6f.NyF[VkIaBCliP+Au?dz8VQujJw^_?hJuBlm30YSi:!b.xLPwA0N&A.n6yX)1OVPaL1:EZRVzfwiP+4h1OU$f5$GB6b0VmKp8!]^gQy4!awtZA!@ji^48D)Y6Y%@gC.74y8n9*H.W:f,KxHfz5s4NP&KqO^d;2,mh^t-@7c2x-2yG3$BV4XnLu,)M1~A$q6Rb86S]oP&U:,[b1(5(UF.K)Kj)gE9P#Y/(WCr482SNiv0uw=RC_kc8ZiE),h/3Ep=NgIi2mm_LfdR+h/pZ6K9RUCnj6gDf:F[BpPytDXj1~L?X%GN,Lu0G_21EG#00YBe0Rf-f"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block354

namespace DiskCovering.N24.Lower.B16.Profiles.Block355
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77hvsV.sINLjY4%-XeR0A8iBAhwxN/05YvoPzEAV:JDKBFqgmvHlrYbAb$1$G5^57V]UJlfKoI7+pHkaP_l=oGY]QB4;qSX#S^!=z(ptki.*EjU:kq]X5eN_0la7mGzN&@D_hl117ko283)dojt8Iv0Amz7Vc-^rP!DJT0Bx)@z!,?q7xOV3g]RRHMRmbF$Sc-V00T=Yp?!HqKqv(a-gD7du_DAy$SVknfFJ:ILoY[^ud#^5yN&.;ia,WJ0KLZ^BcaG3eh2[MqL..+N8^AnS~VICg3+kdEgB5QF*uxN774~.n3PI0iv/Sw0P"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block355

namespace DiskCovering.N24.Lower.B16.Profiles.Block356
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j4hjedB2?p~QvgPH!ao2sDvle+)hK+/0_;69V*:%GE[SZy0pJ4;4Zpau0_(HP4q*YPFMtiIjDi3$,:;C)0~#@1pQ!.$JpdT-0~EkT01]W/Tm_O-3D.7C28+bL0^7@;xru!W0E&Hqb9_&iS3nypdkDh3N+,*LjDmi(]LEj%02/uTN&&e5!-zSjDIALiP*wa/7LNvlprC3zvw-8-NTg5#3P6=I*itqd4+DV@pb2~$27,~G0NLVNVW6la8w!TQfKb#bR0By:(U]B[AzMYlFf^YcBU/Vz!N@0+hyaa(R8]bbfbuyJi2#(qlnG/L?;k1:vC,qBI+#oXVh8_PMIt)*Agwct?bM]RbI3:f5lEzM$Vgc#SO9w_g&jy(Awp1-W2oxk+-kx@LL[U*5CgdA0LJlPLQo^lE)o==O3=)&Vwk0/)z2]/ctj#$R%$%dLJYGJk?!;Z)g/%J-2UyOXah]dXh2YzVu%2l1r[BIfC.P5kPfn@ISHyFfC(Ts2Bd-"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block356

namespace DiskCovering.N24.Lower.B16.Profiles.Block357
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77@]wfm9qCQvg.ngns_u4Vv#;hu.Qb05Ppn83X^O^JVTC1~g.3:j)n_3IH*,!^(6~T:u!&k1,nHpf*qeyFddTx~yPeVkPhaEP-Fg,~(?&:Hx$[)dw(wc$dHig6V,/3~kqoU;QG;i@[&%0T2KN68aPudO#GPg7.)mTGr.I4tSTq@7n93lwbD*G70=?-WHEZIwQzW007s57HAE~m-srC15E%em6kzpf&eB?fCR=S0J$O5#yKPqO(cW@aLXu;2atIL(-)H*CzF8zP_QJM=NlexBoPlFbc3Q%5/bBcX$e^otbje0ODGfz;twg(7^H^?P$V2cJg]=11OV/V1UXXF%pqE#rmz)4*9xcr-PwjPf&u2iVcHDrSuBNHNdOVFt]GGVjZ(Q(xJm:7,7c2]=OO*Bd?@dxz#O2fas?=~hIm8B0_^pU!bx$MQUY;tOW,eJ03"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block357

namespace DiskCovering.N24.Lower.B16.Profiles.Block358
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77@]wadjLTLjYA_!hZlY![jD::jlKCfDqgbN*@2:AOjAy@ZC3AOW*;cg6aUo3)KfO0C6vX0eu++G6&zV3!noUF?PQ&Kt&n/b9_*nF^Z-lz-7CWw?%=QC]O]7nTPj)0J-D%0~n!2#]m;e0xoI*1-B0qOs)oHAUBNxv-ff=V%,=9B!&DYdkFLLQi/P5007gi*BA_RE0+tPxm*g_6=sl&K&%C5%fVK$3g0c4p-ozULg?FA#PM]BC32YxBDqMeWC#F@5CSX6OCo=wvSTrpE.(wS5CS-FL8yZ%%x5zd#)CPWDRh~P:K+Tw!IIGmuEBc9$##zdW_rZr@#goN03Gh)3&:Yku,0n;HIo2iL@ipbAO.834%1nzKnzd;0_%l,JVEG~F%pmhL-%cy005^"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block358

namespace DiskCovering.N24.Lower.B16.Profiles.Block359
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2mlJl77[8$cNQEPQUF$W!XE%ch@Y]AVfW]s3&?wP25tpJQitzA]Qw!Q4AGE3[hePi02z:eF=[W55hwu9&-ZM*s~8v#68r#8ARho30Gs/ZfHEccLChdJOYi^TjDi5Xplkq6yj%xRx&Sk711W%t01X;cC/LQ3DPAS;0TpzB&GP~8Ux2Z#rU6Rg+jWE&0HS~lfa):M25tuReE=Ah-6fyX@XPG8].TUkiv1Y[00Fm^,ryUM2A_]d3iTQdyusI;q#y)BjUa#%vtsrcGZ_:eL7/!,2D,&@mz1np0Xq$Vg8)T]SOmNUg^Mr%5CJ(10Ri*Mz,2ZYrZZ[1TP+(+bbuMQG8-hwmOupUGYk;--2]:/cZ^kj-@x5.FPDuaM^jw5Trdg=gd:2!BoqqZIcSbcmdj,Vcn_6/3[Rp;z*]yO1~VCGh(9:Yj9[E%#$qj&o,+_QQ6,2s8XV:Wc)VZ)fnE~nG8Nx07:nS5Ad2EP%q9~M5#ceI2mr[]5imt=!VAPeU.[$L%p(FSQi!m)DF8A+hyx,805Tv@10n#aG9XHrWB@P=P$3ZEVjX6)M/??"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block359

namespace DiskCovering.N24.Lower.B16.Profiles.Block360
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2m%Vn77[8$b[~5OLjXlq-V*DRy_iTb)~Q4H0AfXl@ZC20OYi^VK&k,50&0Vp0JxXn08Wg8MnL)Opi_?30~nXk?aNI*Tbt$u0gZtXrUQFaZMwn:0YZQb8JK.iC.34Z02svz1~:;%01.sqlnMiI1v0o9uz/pw1/.5e1~&qt=$LUWdxCokPu8hKn4i&*q)7@,xc~qgOVVfo0Ud@GgHW_IHJXhEF[&;En#koNu*yd=4Te)Gix2[k8%sr;fD!F52763?f&qpg5!!4v?%7YC$XBciK@J8u8chbUu,0idnui91(ZDMAoDK%E014js"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block360

namespace DiskCovering.N24.Lower.B16.Profiles.Block361
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(0ssof77[8$R8.=rG5^A0xJ3X&K6DLyG6(c)[OE/I0Agkz3[jooCjJb7/:QnGFxII.SpzZvzy#milmUS+YJ,;T5SQQr6Qdx2lpTuz5ig,Z0w^yZ/J^tq7@cH1FdM_]TXlp90HA-j0LmX[0f;bR7]Emk03zi-lo$r!0+@fNYoIrZ3,zi^%*6UKxJ0rN+!NSJasU7]17]M0007"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block361

namespace DiskCovering.N24.Lower.B16.Profiles.Block362
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@BDl77[8$R8.=rG5^A0xJ3X&J^~TQ)(]_9Sb!OAwMrjCAJhP1Kn5tt3]1oS1w-gZu^NhcgYQfMV8]T(0f;c~7*HY*IfNSkegGz=G6(;)Ot1kuH@RD9iU2UTR_3H&Gbl4a6aZmx?dCS)n]a4AC-,CXFaQA2-F=4SENl@ZGZWDQ9xKR8ZVBuqU#(J$05s8%5[%I800#qS"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block362

namespace DiskCovering.N24.Lower.B16.Profiles.Block363
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LcMm77hvsaW=;rQvhan!e0P2hgI(%]6Bm=vIXQY05zc?YLq?D@W%q%fVZUu9Uuh.0[[Cg8;_b2FycP^3:T&V0NquL05uW#;ks@RAAk+d7pMbK+?9K(4,xnPH/[hcf&caZ/m6G;iI6)5iaG!@05Iu*02p(o[XU5Sf@n(~TBR5J!i.9d3jEAZ000@!Iq;Cxy~8oQF:nw71Ec[g-@y/tE*FX/=pzzKp*zK5C@?9va)JO;z/j^N0kzA85]Ppk0[*D,3MF7bG1dfh#b9S@X:u7$5nk9JCqyB*(KH$aWnzgyrikepW&pK7V6IpK5zzoER6v%9(.y/g8YY8Cz,rSe0%!oV!DOyjluF/EM50+K+a(go02Y[D.~txwAWlFkV:Xt]0Nb;Mwh#kRbKIx2J3u+G,YpRT#Q-Oz,rg)50PR4,1MZN,lrURe.x)]xakOn3oNXEgG:sx7hkX&uhyhxF6jcVB4FhPX6A%Kl&=@!AN./3ZLEB[KHU$DIRD+t(+teZhhz,&KL-?2R;LxpeP_u_GSu[-(GRcg@V*~;kvl(p005"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family10.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block363
