module

public import DiskCovering.N30.Lower.B17.Base16.Geometry000
meta import DiskCovering.N30.Lower.B17.Base16.Geometry000
public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
open Root (upperRadius)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile Classification.ShortSeparator
open scoped BigOperators
noncomputable section

def ownPos (b : Bool) (i : Fin 16) : Fin 16:=if b then 2-i else i
def swPos (b : Bool) (i : Fin 16) : Fin 16:=if b then 2-i else i-1

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16) (s : Fin D.B)

def outer (b : Bool) : Fin 16≃Fin D.B where
  toFun i:=((s.cast hb)+ownPos b i).cast hb.symm
  invFun u:=if b then 2-(u.cast hb-s.cast hb) else u.cast hb-s.cast hb
  left_inv i:=by cases b <;> simp [ownPos]
  right_inv u:=by cases b <;> apply Fin.cast_injective hb <;> simp [ownPos]

def pointIndex (b : Bool) (i : Fin 16) : Fin D.B:=((s.cast hb)+swPos b i).cast hb.symm

private theorem next_cast (i : Fin 16) :
    D.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm := by
  apply Fin.ext
  change (i.val+1)%D.B=(i.val+1)%16
  rw [hb]

theorem outer_order (b : Bool) (i : Fin 16) :
    if b then D.boundary.next (outer D hb s b (i+1))=outer D hb s b i
    else outer D hb s b (i+1)=D.boundary.next (outer D hb s b i) := by
  cases b <;> simp only [outer,ownPos,Bool.false_eq_true,ite_false,ite_true,Equiv.coe_fn_mk,next_cast D hb]
  · congr 1
    abel
  · congr 1
    abel

theorem endpoints (b : Bool) (i : Fin 16) :
    if b then pointIndex D hb s b i=outer D hb s b i ∧
      D.boundary.next (pointIndex D hb s b i)=outer D hb s b (i-1)
    else pointIndex D hb s b i=outer D hb s b (i-1) ∧
      D.boundary.next (pointIndex D hb s b i)=outer D hb s b i := by
  cases b <;> simp only [outer,pointIndex,swPos,ownPos,Bool.false_eq_true,ite_false,ite_true,Equiv.coe_fn_mk,next_cast D hb,
    true_and]
  all_goals (congr 1; abel)

theorem outer_path (b : Bool) (i : Fin 16) :
    outer D hb s b i=path D s (ownPos b i).val :=
  Classification.B16Profile.PathNet.SixteenProfile.Net.pin_path D hb s (ownPos b i)

def parameters (b : Bool) : Fin 16→ℝ:=
  PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved (if b then 3 else 0) b (Classification.B16Profile.PathNet.SixteenProfile.Net.pinTurns D hb (s.cast hb-1))

theorem parameter_eq (b : Bool) (i : Fin 16) :
    PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.boundary.switch (pointIndex D hb s b i))=
      Classification.B16Profile.PathNet.SixteenProfile.Net.circle (2*Real.pi*(parameters D hb s b i)) := by
  have h : pointIndex D hb s b i=Classification.B16Profile.PathNet.SixteenProfile.Net.pinIndex D hb (s.cast hb-1) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm (if b then 3 else 0) b i):=by
    cases b
    · dsimp [pointIndex,Classification.B16Profile.PathNet.SixteenProfile.Net.pinIndex,swPos,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm]; congr 1; abel
    · dsimp [pointIndex,Classification.B16Profile.PathNet.SixteenProfile.Net.pinIndex,swPos,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.perm]; congr 1
      rw [show (2 : Fin 16) = -1 + 3 by decide]; abel
  rw [h,Classification.B16Profile.PathNet.SixteenProfile.Net.pin_coordinate]
  exact PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.moved_circle _ _ _ _

theorem parameter_bounds (b : Bool) (hU : D.rho<upperRadius) (i : Fin 16) :
    0≤Classification.B16Profile.PathNet.SixteenProfile.Net.gap (parameters D hb s b) i ∧ Classification.B16Profile.PathNet.SixteenProfile.Net.gap (parameters D hb s b) i≤7/100 := by
  rw [parameters,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.paid_gap]
  exact Classification.B16Profile.PathNet.SixteenProfile.Net.pin_bounds D hb hU _ _

theorem disk_owner (k j : ℕ) (b : Bool) (i : Fin 16) :
    disk k j b (16+i.val)=(ownPos b i).val := by
  have hi:=i.isLt
  cases b
  · simp [disk,ownPos,show 16+i.val<32 by omega]
  · simp [disk,ownPos,show 16+i.val<32 by omega,Fin.val_sub]; omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
end

section

namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Block000
open DiskCovering.Geometry.Basic (length)

def words : List (List Nat) := DiskCovering.N30.Lower.B17.Base16.OriginalText.decodeWords ⟨58, r"00C1&0s#Oz1qB2HQ!z9J00jU5%.?vluPu2ilFaqy/4&$9G8lkgb1BT1C6gS:*)=]c2Xi"⟩
def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨3074, #[⟨3074, r"0^8S*009@+85R=@RwyPQ05UW)&vO6/JPBR^F&cOS3i?P9K8Xb!)l9cB/I.+aRryg4lWSa158_e63*q#?rW+~n+(oOLrd[mU%vwAu5xDmZ;oblS*QQ]8F/T,ZI+0GR#4?73t];3ux8Eb+pB1cTw5UrVt&fTh9IIER:Gz%fl1W[zK?PVjmj;4;Q6q;Jhb%u[,x6?c%VK,vOsBBElap6AbygaxWogS-H^gHxc@x6D1=!;2ncrS[2zw@NL)l0^yo^LV[aC,l3g9ReFM?b:3FFDI#$fJTB0d.wc.8rSJ%&.ui3=R^]C3O5t0~MnqqAQfYe&JaX-=S!y#u=y5$k5@X%)iz3r,+dmLR8[%f,,*b(M_-gcwMRmBKBQYXCfr%Q,F~VsRH8c6,WGGMbZC0O&s)TCZV!3Lk$?1R45!Y-2qaJ+VfOu!^u&8xjf8:-r]5=u?eOQT/A91n_dFBf(wq4*(Z]$r)Y+3sel!4/F+khJ?Rgi?8CmJYSs97/s;$Y~zXCy)m:B%go6LphVBD63m?f1buo)D8Cs5I6BFcsRTlv6YK.fyJ+iRDa1J_sJyZhLIB?5pjm*wBk@b2jiV!f*4&4xFbFL~9x6Fw8R+ZK,E~ovfI*$7O!w!lNCFJ)5ziQpmI2*S=DOHQKLw78R](/GQYJQU:S?oxkOUc&rt/+^Hh:@[o6Unknuj]!8f?f,2s38Ohw:(PfPtAJ]4B%GX^g4MBzx[~KXBXGzm.Ul8PZCv(g3Uo#47_a8?k2BvyKodX;753bH1=d8+fpMGrtxTlXz-?e;JXd0S^,8Ak0P]&0oHtZPBLz9rlkkL5A&FURC0J#3*biz7hgLU0/)DIbCd/7HVMCa0rog@]6366?C%L8$-6KIKZz]UYg.^yy.~a#6#Mwf!hG2K%jJyH=BIm]q453nG=IzNOV1yx@U$B:eFf[B_4XSi^[6PAxzw)&bvF!CO@Xbs[ipvA+#qFXnw=fw,jZ6ER6E+mPJxG5N3qrBfk$&HQ1hep&*8R-zTp)pD/6cL4Ew;%iwiq.CY-K.~I(DqDH_*@7I4YFy,HEH~,J9ukmAx!wq.W(nO+%Y:J7oM0L8,B&8k7IiV=fM7H:(R7qESCJV3zwWz)@q-rkEbCe65t_ioGW~aczRg^wzVGCRrxb2Y;r/1+2Q!1SB01ncr1.i9(8WT)~070LkNpWF7ql&0T9E7qHryii4Y7]^[e@ulZ)kB?LEBcJ-uZV^,0-j$Ton(,22-J%iNQj9EOrhcgKgu6%4Y=k5.%9.[f;OZpL*zoa[*?Y)a?OxNH7-ewU;O.R31.;$0RDEsF$?Svt2SiF9qi#m#&I9S&:kToxn1I^L4]]f2q:Y~M-kb.6w0So,K3^9b!EU1FaSP;?FZ]=Fn]~OFI=nG8Re~.G%_b3kpNLf%&P81GFAW_2755&qmHlvL_We^Gb+6fzV#:wL7wTyZL)2EJ_X2baDjgK[8??r9:5T1Gvqr@oE3osDv11a+oR.79]vHh0tSBF[PafMU/TC7[1ht6iC$J!k=Pn~3+4wKKijhF@wz=69__YR4S45%A+J*L2aUddi#!6KeLz8&eKo6g%(8ILfl3;f?!S5rSw7I9c!h]HSF/9C-=HeBB]#Ytb[OUv,cRF1]SbSaR;*Ji&p~DQE2eGio(O[C3)3;3m-O)/CRrm=)eGPJLS.u3kphCvdqt+?V;d;PEGqwYt9S1/leJ_@gJHt?5U_SQ/hXP$+U8LK=yN61Mp$j$(]X=0+lY27B([+Cp-3Cu0u1RlOo5r^sVTA^NnQ_p.4A?uN=fe-KrgqyxqH$1d~hI!UcTTWTKeoWU@.c^7C*c0G;(f2tz)cm@2IQWh3O;vX)w)F(B~5MZ4i!*Nvu0fTL6zB*/U8qY4wwpmt[RFG/s5+o9O2s/-tI@hae*/T+9=41[r8eQ?FRy2XWg&)Do8(4S;)qP+Z9OF#!2A00bHOH^@3,IyVso(YR^N5]W7aoPq8s9BEOj9zYEGXeO#0JULTT=L7CBk[3ToK^s;)58)veyg;HY66UB6]_u5YJ9dSu&t-]]F0g+HJ_Ls3Y7xe;a.[l%2Z(N_m,%RDtl24+tT2h?z$Ks~2nSIABz-&C84G/r5pDQ^Gboq^a@:RBB+!+SF3xI**4V-FO$!MWU$79[fIe/qKqvM=$bnH$HFN;DXI6;7TuM+7pbNnJGOR?trdR,j8OGIH5i,C8R&a7.%&Q1sb9A5_24(ekDR-I3^Lu@Wss#ADE8yBK*a8gDor07F62Ks5U+](Nbd~gZueLV(K+oHxot0&P0tR~#W(ch-E6Q5UzJ_*.Y[o)h8F1ZV4v@DtBz4])8hG!,BTn8S=w;B&M_TACs0cF/CWY;bJ2YYMXJ37q9_sN]R54T/(6I*6@Gt^lbjhM#Z:OLfaxUbeI3ygUuL]Q$[l.S!^F7X=vU[8q6GSY(Idsg=s,F?6eR?hZvi[:(vgXPP.vZ*Dd3+R04qUnUP0q$2.gpcGi5cyaqsa:1lVM5EuO?^&n$#;-Hm=VOU;iIvt6tJ[WXf_=BBpDNvDjR[nv_A+bG.,8hDc:uLK+kL5YV60!G(yv@cz2[d?ev372vNgdxM]jYgtguy8J]*Wy.fl2JNTVwX(6vvWC/##pd~jmXi),;I7x@)96n~xj_x~rEg:,r+id6wgSj3S9)bP$T892&Yx?yk@I[*PC3ZWVaZzam.E]agih*LRG5XXVI+B74*~$?pt+d+U[fPC00/Ym,R[vjbZyX$qi%*mBzY7QQ3H[mph$zK[W!n?96&$.)MzTILOeNB]@rb&plPH;[VfmfAcqKthtvR[iuc29)!3271X&H8Q[,aLt05,AOm/B!6GKVw-FY@u-lhYSlpf1f?p;1eoOza@=QLQcC8I5@1ATBHt/&/x8^#xF$Mc0)Hgg*6zKDX3P~:t:eUVC-0S(Hu/N/uH0f+(v)BDr^bOH;3@led!dQcE&31_P)tUS&O*Z@kv&cRZrKEMPSvXeR$s^@N7)Sw]DbuUwMd$s[v,Kc?L1pqD,)[Xub0u0b6b=Uh5z#wM4QeH_-0eibu+pha]&)cXA)n$M]25?LsqO2;e$~s8_hUbAR0ONDMT3upf,0!Fu,[*h+6z]^&0$w2~B%j13CxCOns0cF/V;EyAIQ(O4l?cDUpAc-nGqThP-IRhL@GtvNt!s2]NLdK!X5&()kbu,)-(ahvs!;Cv$&ul$wf:8-kNv--g3J3-OwF#8azp)pUYVOuzqOd^IrS2(IJ*Dr3]IA%w&9w(=GNx-,)uHE+b#L!aGWF9RVPhrH[LXtJtRfK&y3P-GE=fn3nx&3[nK~]nt/N!?SwYpDsW]~Vj2@z5YV6z!G(E]@cwCXd?IeE6~??1fJr_&No#Q+xx86~*k-D:$q4zUlI,lUF/~d;LgU@n7uJ&wNbMjFm(VV*Be~k,c6RIlzOjx_&cp*D!UfD7SD7=4$yRGv(=&UT)w(&zt~tolVaZ8Xm+cw^J&A5t&)^iv%RoDv6c,-3j1EVK009Pm?+oZZPK~-ebZyi~M33fz2JmT1Amt[V4?(I=-qrcmqd[;r$:GYPp(fknEb=V,A^K]LD)=pOd*r%NU6D]l0PoJ~X94rH5QbRt$~iB/SXZxrV3Q~i0z-4xFu+SNK=,q+El3wK7PwO1sAZB;tKuqUFRUVYJPBx-f&lU7%:ObRuvHG?wo(8f%oFJzli_n_cR)jPfceW*0J=d7G(4Skj=.x*8H)MZA0Cth&qFdY%&QODiS@?:27EVAU]A0Cu]:m.Gb+O;4D~1oL70ogH(srPid$#8:VZG(3IEs;@5g!4#BqLwtgr^f)g.yR,9K$L[)RMf5Ht4aL[7L(0D+mbS_7^F-u25k,C^=s=2D7IULg[l=5ChS,XSMw&%[9[GvM*LGZY7aYzGhs+HTP^aHJIC%1hDLHZYYgc11FUKtY=7H39mZ+X*pSLAsbdE)*px1M0g;YVsTL)E#F#8gELephO],&[bKW0AQL;lFK5XFqK.3RUdru1_]f7k1)17S0=1E@aym]6fYIZGMB_.nx*Bj?5eGMao/?OU8PT&a+5RFN@5NU9Ak7&4_nVH5)4bLyUC700R$YU((cL]2q=NqvOi=)8LYDE!S]#+sw9/Rd:~y+(E]!1xG=,FNo#y;xGn:j=pFwOxI9a--X454OD~;VSyxoK$T;9g)0B*I=F2[4B?kma2!-&o,Or,k8Ruu#g+(X[K+KwjF=L5&L^(VK9DCky5DPd&^K*7,WcOkw9mVd_:ODMo?Y]un11T-b&$(91-HA*M#W1dnhd!ei;cx~7?#Q40xo5=N6x3LIesU#Z-Iw-jT1.luEfR/EVrZQ_k3~uoP~P01]1KAQC([b~QL1-OyjujJZVgBv(m=4Ni-M8n:M5iKm0]jWz~jT(.KG0AGKlwqsjLP?dJ8*)3p,H(h,/x*m-1Ib!Vxftp_hu*..ttmCzz0a;Hp/Z]1=C)*q=Jp5#n21Fbh~hdBG6ptWLf*I!V=,4i816S;onGfN?jyG8?UowMV,9,bc.x,5d,c9cGCqJ(nh:Q~+~mnGVqMBc6ak4D3(d:g%!sAZA5sZ-wLY88;Fya)+O.#l]oC#[Yx%VE_@TG)evJtKrNnOavLDPYFhw[d_c/jM9X4gb9VM!T^.o]_artWC$QLo#8O:8wP-EMM[US-Be~Sfco%yfde,K8J8WxNlqRn2pO9a[R:8oz#z]b8^cvmE&&F6jd7_o8c+~3oW_KVK~jK$)^q9O8gxYWk*3n1hp37eOlJ&8zs2]ebDx64zIo7V2pxBTK/hYn34/S_K?NE3I*xPt[QQ,v#sUn)F+l[%nG:!$(oNhs4NIYn?jS=IX8ISmRrfFuvQnj3rfjd,pqGnACbb)hEfNv+S8rjFYHNq0305S3p5SV($rK3f27,R*0)lm7uMj^$v:2+_KB;j,,YlV?5X1/$8C2eU1am00?WiJXyW]qkuF[+US2mwBxviHJArRHV8hnN.A)ypRR#eTI+AD~2$vqT2)Qq~IuyT1Lq!BGMzg834U;9w4aLQ).-oRRnD&BDd[u:O)m]q_v$bZXWq[kpy$b$/^v4z3jGop#vyN+HxDuU]=LYF*cH?1x*HtVi3!6J+U6@Cylf[7_pr2zvx&oPC6jMNAjSClkjY;z4Z2n3Wb+.EO4fg)Pwg-B*7J%v1ao/oNHimhP~/!;5(ekC25oVnjXh/YNd;+DCl/*$4ksu1#iv*v8klmYo[yy6t/ap8S1$S)[!$aoe,g$bu+W!zL4m)1IO(2RY[7m?d.bWo@dqN+o4QUsGeQ^8GPZ]i*[-;V:q4P4Ng!BfNO2hRkTMoJ:y6:i[eg6J&#P%QgNvGeCO?q+QE9+d:K0SeoXM,Zk/VY/RV(0/g,nEe2Rd:)hTA~VY9ZC*d?F6,Cw4N9OP%eaVoN9SLvc@ir+X9rumIaT,cUa=.$C6j^PFfR~pp+u8,gHuY?fH]0Ohz.8Yk3b-IX7p.c/,2=UGk%7456O5C?FjTc!@94^tSdVGbDjxez(JfYx3*vLYi(*S0u0cSn?qaFa1dq#DO_,A*L=$%0E09qi8wmr3/kRhV$OX^!(d:_wfTC@[[0VVlmvZnft!chtS/aVKTjEo4AieWm:8S]5NEcIHG4A9fP*[Mk_BDjJO~,E8.Lcbso+4&Nu^o9Dk6n9+L%xbbVRBM80I2M.iV9E%iU4mJZSW_iPVwb(Otj3lB,$Y(p74]!PHBiCyxN9,Y?hm,Y93my5wJj6KAgBysBLdxkKt_gE!FiN0m8%DteA$?)os#N$rL$sewG)uP@,G&gZf3M;u7^!4LCs1v?u9Rc.H)PW_Mf.GBl.q8o71vjU(@)mx1ZH#bJ]p-g;~1X530Dr4@opd,f41/Lq^/@R^kucMnil*7:-,C_3chmbK+@uc/*o5,0m.w^B$;99_c(Fm6%E8HVO]51gXgcs,[-]gV8Ut(q&7Y[~Kxmgj2Q8@;B4CAg0Z$b[REvxPe@BR+?&RlK^^FgVKv~LpbduSIxN_Rbp3@bat8Ma..h6+Ca&@hQM.QvxASttk=%/7%yZ6/?V;7rl*du0&bv+c:(Gm:?sBwE_]FSx4GEl08;A)$o,VmYHMhYk;PAs_HaFM;bFOEDEvHuR/7R_C3^[x$;1H8[g6Zh?x,uY%((:li^v9I[P]W[T0fP=0N/Yxm~.pK~@$O2?$7u?~P,?$Ls9D?mFQmY~4uSY(k_tD_lQ5[PwqR~B0!L2Bm(z6u?6D2aFme_H8LV6&g%vz)UVmJJ?O;JeTTo07;xs2]w0Z]2378UsNbHWd^7I!^A0p)9@XiR%d-3qv7L,)M8RcoRT2$W5oYgeC7C4[FS*4[YH6L0/?7(r~1mo;zhk3.t!=fc@xhf5^5pXl9rp0CNdw5E4]l,he=w)Y!fVfv?G$XSH/BEb]OmAB8dd2b,GHThK5+clXZ4fP*+,D,=q&dU2Fe1R0;;:i.(%z#z/6nU%Vl3CNg]0S0JJh=m*f7$7rkMlmQH2Ef6bNXYuuyxOM)it1Y712+xelW(zsb?Z/38L5NBWN^zQAkW0m7nNn80S0aZF_$lScn~uQf:_?.)4+k6wQ/;Xc0~&Ew2+@_D2Ysw?o&HO$oeWxmt_Lmc*lct9d&cQqxA/U9?,SrqugzMgQ&MZPM!ge]9qu/pvI7+csa41Vx=h.ja0fCI!Tn*25+I[=hx)!suhIk:SlS#lq=N^Qma(B[*hB@q?w8dD)h=[a-S*a=ixSXcBb-y+*,5+b=vXc7*ar-;b4o(02Kmts=z#Vywl;h#G@8Bni?p^Ak.JP?O(7^;j@eVMDbf+&p3x%yCQU$)y9cxVv)ixp&~~?NP^?lh30]g:VHTd(8^_K30W+zxPmffae#v~?XEQ_3x_daT&(iMD39bIhG_-Ox1C)rmQ=!8dq/[9XF?v8h2/CSg~y3?6fO&(X7*g5,#+_;e$ks]g9u/uP2B@*fu2E^H#QQ01PtPf2gcZHX!k2Fp(nOWG%f3t4,(BCDznJh;0[KIHJejWVrvL$gfpidYT%9-$scYPsX:lJ0JK[SfNF6qGXAq@]-SaDf63M^d=yQqj#_N_g*mqujADxeno(010a_MpF243@2i*[5AwDz_3X9HPQtFIFD)-IuHj!GE07yZs)y;N20)LA(a9wd]-q)f1Mw]W8S@3FK1)U$)od#SHBg~ow&07]sjFwC~KoR5IbX!NMFNb*J)d-J[U~~Ty9&_ysBt&%5!uPyG!?i-?6NDsUZKyf*?=#4Qn=[vmOUe5kxrsUmDBL0*U#Zu@(78gf#Bp_)i%CYccQnO&1DGy]fW;6b?a2dXR_/tHJ%A8qFfFajX%~S5e0BOaJltiR,7N#Oa^9wP1R28u4bcl6!2v.BAk7KE[g.C]0S0;?6WrL/$c0R%2s1)(ep%))!2y]nqA:yBHU.pS+Ia,D2ys9QHmuhU8Mtr_4=ry&QIN4a%_g_YVaeb;26Si%R-(/n2s2Vxy0u^wz/54AnySN,o&*f^@vW%7f+$xNq^E=sL[rOp$YLcmNFh:hyRser#!TCs/z?W^A43c1[a@,lA4qHHcm*?4VsP*dAL9WAT~G]u8?LX*($Eg:y$Yq!9WM,~2s3:TE+K1_RS2nr!&5WN#Gyv_YEC$HcUxRDRnOW;CXL@kTXkwtE+CT23qV+]Q+Xk_EeAe(DD72l7obkP(g]u42C4+:Rk*Ydc_M$69SZeRdvOCg=ZPmXICu;Vot#LC?*SvyOyZKjvKIBazw7wK)=w]4lK[,z;,&tNl=/2FWh;ur.)XD3j073(@05oTTs-Y8.!4YJM1+w7Gf%iNyz6-vvfsEZ+9~05ItjQtE9TKV6~Ifp,^Srko6@X_x%cMOybRketV0D1Zs-JV4Dt,%Z;KdEAZL)1o2J81;?RQCMLn[ytOG!Zn3ibuRh_smWCZy!:NgsX7+6D4A)Lnsh.A:l.Ka:_[fLPOx&:j5THie5a(b]dudOg=i?;+oA~OE3YI1!B,*d7E=AMK]Y^I5[s)YmmvsDn8gOvRDp?iT2blC~.uqaesQCgPV)UBG?4BAwRog@YQ+~C3wxPU3&oEcnMczo%rWa1!UqskJ%nyFy3VSuxsqRE8W$%nale0!1,(&/4AyT~JrIpVJAfzb5sbg~(VVpW8Q&Tar_6!#Jn=HEZlhXD?11SR;$r^dHkiBP%iPu4,Z??.Cw9?wc~C;Xyavfl&[?[wb:gi~tHAUSLXh!1wz;;52TarYL4![J_?Gidaz@K^oHEkTTX1I=_zt/0rTC:Nfhz(Jfa0;d%H1C[Dc0u0cciA%ApU/U]i%?J-(3A3w20E09q/*pgB3/kR2AbL0+LttRdrtEGj-Ay(VD51=8ft!Z@h@u+i)@XFn4AjFzXdIpd5NC!5?t!?(fP+4RpQY9oJO~,]pc:FQ3E)7;=,fUp#$yU+NF7pdyQ&=j#!Jhb/z$&cA42Qs[WK!3fB:K92f==?W+u,8vHma+q1WjN-k+dG4O7[:YuTz==rV1$fP**CJAs!u.iB$6hxIc&+)5MD43+S24VlBw(l!L0ucgl=Wz*ga2a=7ZkZTjzF3+Hv.@B$;n?SqjZY+HWzH8W3u9YB8/OQyvDGGr)Rc.Wv,f*UB/tLXT,&A#CV3%mibI8f,H[2;Kl$7VO]^8/dbD?ssCM9xo6~vH(ENOmgJ!uhApf7w#np-BIhd97NT48@OA@c;J5H41OgA@/*mcupcg4=r37fUPKgT19a6SJYayTY?V&@Oc%PyEG2Z91tgd-m]/s77s.6d]6!cXSYB26+Z[;$_BK5Hq;fuTx:DPT8(JPM+B.GKsyi3[-YKs;w&[vJENt]V3f:6^5ns5YA@9!(&V!ITWiMdR9UcQBVnaXcXtRYj:Om$[H)Ks?(#,dicxw$jkb=sl*DM#XmwpVg)m5jm1+qX7+Z0,4F44J~S^gi@S+OXVMi4I@fJ?ky=G+[Qe,1Nkco;I530g]w&]DEZRT:Rn6zFMu.SBzx,etB](eT&=AWlvSD3uVik8t9?^C5tf~Mn#~Y/UUDhG%+io;*Kth9^!w~7reA3W/9DD[fpyB[0B%o@Pn)2pQ9:GVG,ny::T,FFn9otXO:P-:cr#7Id5Rn^tWbZe[#Q6L~t[JBGW3V0kW.$wLqGzBGgFPHZ:f!7F2pPjY)%!=iW,J4Bks-:dF-;st7!%6cSl_Se4OtARP7z#w)&T_+Ni@M[#-?!8ptR3M6M#CyF=Qmu&s+CT4+aPfXGDCI.)N=Js#,l=xNukFfh:YPU@i~o,Xz*/r&yqd0tRYfW~~lSXb3aUwqmVe3qV1g:ho1/9G(OWX0;1g(Dd*iGx][aH],E^^0EBo&RyJ&[Qs+t?mJQ_]*R:1?nC_-]*R#b2^NOsgE2ICn2zy)DJHva@YK*v/tEu7Q(pB@hq,rw%mf*_LcP;b*TnOcbC0Q+qT)]:2c2g3M?C(~u%hAcr]-5e(^RRjTB-or2t~pTZ0hls(2&#d4fnfJt*N.Bw-I;AS^2v5Tmg@L#](w4W)%W/s=yYbyH76sJA%=whEa+)m^Y*zh*F78o)xN8BaI+J&sjS8Yf17F%XJk*jMSb9$w-OQXx_hGTwoy1IetK+0?!#E7b:r=iW~I?VTz5xZQY:DrHsYF,n+.)*~o3d-VNqh9qzJS/,-B~4W5=L0k?+4gEq-I5Wyyex&I*nJb[aZY9#:!8M6WU#iY~,P_Y^1;[)_.?+5TsX@w6=0ZFupECm%#Z:aVWgfrph$b[p*@R=kG9HY2gh(d#jME=9OF&krY;Rhjn4Twk,2T?Nt-i.zX%lonE@dYhL2I~mR0YR#CD_KU[r5l2a56tr3N)Y:@p[.6qc%e~xMQIu*NURb)GkVf140].o3]Xz+&Ilm,zl$qXi$IVC?:oN99.T!XG!_Qn7I$6+FCd]ne5+hpaZ*@;wFGC6jl_me%UGGCGGF4ZSi#Wkh-,r8X;!8sI;0@HW]/3yVO7?~e*QRunc--Hu4zP**K./_0?md3VF[RXY2@)@kl%^3s4-(ln_C_-Dk!yYh=_/gC1PH&YtRTYp8RKOueJa^4Ad.1[J7$?tl-Zc-PZLot9F)m6PjKaa1dt.E#33n?[Q,o0E09pv+,%[SOgipOMrV*#qYE*z#z:D;EA*_g9HYB*47&jDA*V;DSEo&Hi%XXd22IVAZFpSLQOU:U7?ju12r(Xi,)Iy1R09p.[%59pdin&EReNjPXY#bB4wT$-&:1.(~p]94Tzy&Hj)$ry%8zGzX?zx[5-Y6a@Xvg&ls.6qmsIJ?m[)jqwYd;?nJ)LQQ#EM8Htm;tuKrOsJ9s6xN?lFT+YAwn*l19B+FL]U;9!(o-*,)mnG/8K&;#Hw,bg=$fkeg:vpxF&GJ-^Ta^*~i*rX2Jmxyahn1XH%H_?%XISvh#A~zG@FPrwG=PfLKRMHI.f]X.L1k9iN(C+qL*m0!5-[r5p1R6[7*%emRPE(^ppE8fQa]zxGlXfcDr6&L,qmtvN5.K$hPaSNGnA$od9d.=gN=$h1R2StC8Z-bbo%GFC/4K6tbqdOSGX~0lsRm2wYV+fZ*g=8iMTu#5#c*hWXrn:fL#8l?5oWa@vIfT+RMh!NtB#s*FS.74YhYdupnoWV[377nt/m4wB8fdjg;Vida0%D]//qa1W1J8wG=%X*6E,q2Amy7Xe/UT5YgLK%BqK;&A!nc]B%MSFia*V12!hN5YhtrMS)JI7QH$+qNRU%[%DHJ,z1E[,HgHxd3Q+3p%(!Lolc2@xY:1KeEF:p7Q3cG2G~j!uGCleBEPlbqr*6*j^2Cy$@icymZTp[=owt5?nxenDuIP;hIh~^U#C;Csni9A.rY;;mR7rZ9pmA6iOg^ghREZlsH@@#bT[2aF&PY;tsKG~k9eA0@xz5(shk)z!gWCA9IsW_$zJb[Kmgc5sc=1],WJV$g=F$-geB2-t!,]&&?6ngAf@%j3$_E&8IUE2vr*IpAkW]R0pyz;0tSA])Rhx3DhSB+zessTG*!H6g[Q.u9ykay$KoPw6Q8iC?_s/z;9-N&bFKmmXhBs#grQ41TwoApH(tAH]J;;(8LvFA7%XTE;o^((t_W65ZYvQ57!WgY6cx^/L[n6ez/4]X?cu^*S??CA]QIv~vd^D@F=9~T9j1W-8K6sQ0QEEojVb.40gz,+p&L;qN])z,q_)oxJN$?2mpP$aJLi$v*U~=9JNisnx6rPF?ZFIeEciN)48+0U9KFN:KN;AL+*bxn#(:s/O-.HZe.8Y6=DOJDWr.NnV.x*?HKwM4n_KE4jZ/*.lK,p7KC~OfG?HtaXS;E@Qd6wY@c3aWxPQ?PVi2MWRnq4j#Lb[mkmmnjUhG4vqK~vI##uvlz8tFBi9o(yX$wR1ch/0qqHN@*[:LV(YWws^15veN=FuQIsZ)y*fo-C[i[~g22?p9;bi_Dey8nJz%;rgWi+n&J11[Q^(E[de2o[M?!E3Yp%PKI.!B%E(itj&,!Pz:*iQmP2TjG%e*!Rd1uj#zvI=OGpfjxCQ2+M^dL:~&H/?_-Q&K[FXG?oHp27SrM3*9jS4Yjvui]k3PSnYo&iSY%$mUvR;5RZa7LewXT!GJQ?ASRePJ)gk_]n6N_#34~Z-%M6t9c(zh%(vBipkJ6^DXfG&8HN!sD5wI;D;:=UQIf/Ca?7xm!FKAE9*MkdQTN5,$URHlLZxV&m).Oas5$zGlB7hw@BMECNPFOVI#53F2!bH=zoQFQ:~t1=Sit.lhdnTbsUU;](Oec1To:*?1Uer]mW2%mqlFtVn]~^Y2Mj,/6~RH#IEZyvmT94mQacZWaAgcE&meYaI*GFVzsB@Iofq7yVfEPH(-37c16;HKsI1p)h!E/ALK&mh:b#El]t58a2r~z$E;Wh#KtY_g8ig+PTm%gBqxzZ#Z&lU71bYz/[KYW2XD5-oi2Ohh@/MtGG#z!ueQAJ$8Nj8MPy.v1[O!+B%@3XB95@HA25hMXD;*@J7&G]fwA6XfUFoiGn??EG$AFgxCQu+^$m9qF+n_::CV:Mr?=wa~)U*T]&6y9I9-Kil270?LqLpC+5HtK;dvv/9rv+6lNz+QaMpX#Y@99HwIW-S$U$NirULv[_c#+:bGVs1^Daqf;.Y~VL*z/#=4**BOKoDjqBs!5S[(/FEv$n(EVTZr8J41H[-spN#R&3A?$QNX+tC#C*c:Nv1.zw!Sjt3N4uOHawpe^pnY;X=596+DqZs4W=v%2SKm50By@zO;,=Imp/5hg*MESs$ifkIXI=)l]=At+f6:[4-/C07E7WOw([:AJ,fK4JBx/Bk^4y@8,)&ZMDbdz%)EYAY;5%1c&4X)?$P42:*W(FbXzrZR#Q5N6+[1NMwCAM%:K;XbnE=#ZCG?Hm00+d^,:wddY4s)j)m1FE^U0Ci[uRZzz?s!O3?Ub4#nL+G60W:^T@J?pz,wIlvQ@(XSj*C~LjMK@1Z(eVzxL$8rdN-7FRz$6mcvlOnYks%HgTs-S3/9n+A!G%v/!g_]K7Y]+$Lxn7)7bB!d[b8@nB;5@WY0,Sq/X3LjtEfs!T^#06/jM.l%=h?R8HSw~&yXwxAkN]$jP7GVF7HUQkRmar:V3wq5s?66OkLoCBc[j3[5t&-c6-FJNK!iR4;v*A$QAeyRn!Zw1*,B3r9pM^ry]UnvC7BnZD^A4v%E7.9Ox31?C2ZYAX~gY6+Oq2sY9vc61w],RMt=u@((V)orxN8m!(%5f&5v~MNK#8rN.M*6_7-L1]8p*F9O_.2[UvoJ2Oeq],_%(0R~^9FKkeI*a$Pb5=%QAxsZ~k06~~vYOMR7=B$3vVIy1I;kZ-Run/Y!nYRwdJ%EEhTTBQb+%Dv9.OCUm4uT.xX&@+EWI#?1MiK%BwM#/:(thEP=s0KE1Ptzz3.:s(%mCk6pJ:29+O+V%x/+S8e&LY4fPtOTkk/7_Bm=l6wp/ET:J*6u]!fWlq([ADTXoAg:RD@TUC4kt:$y$$UCMAf6Mz9fL,j1xK-[fN[QQxriUJJ801Q3Tv+w8Hy&c%FgfQh&/bWvnKPpXZewZFGu.h46e5?teimvaQFQyTu?=ws/[G&e;b_GB~LK3j-?uY2AlUzB^Qv;sn..B[/4pl4B*0SZRA!DM#@R%]&PM&4nV~T3YlGS+i&5gB?a.a&aZbHpMDab_;jk&8gSe8PR?]Smk)Nqp7P8])lYlje%Nrm2kI_uV10/4~_g,qyN+CVDJu?+;bgFXq%1e-/jwoIXnc;L=3V/=?YkFe0:Y=MAi9UNK)MwNUdfq(av=GtoPsM4.IPJMbZgtK]*:3e-k[ZHiIksvOxyp@jnb=%+[:R!Y8mCJQYmg*PJ$OfM)B4E;dp]*rNbe@s$5/1gCn?G?ser?yggbQZa#E_r2vXqPPWQ(0AsBVJTRN_lqVpp[JTQLntQu$eIg0k4Q)P?N]gn)xEmJ4Do/wJjHt8PUw[yRlebiW%2yFyiV*W+C(6j:izOqbG@Z1Bki.H7CnGLu(:MlA+N-OO]*-3^/o=NgDDoM5QToJ~)0#2.Cl1UW3ngT/qx0]Fl.W,$D?.^M5Jph:ju7WL%hO[+;Um0H-a,7HFCkuXFqB2EXwxn=es%R&g1BM_fJDkc&v0-X+HdmJwMI/^2h1!yGNtVF9Qg5RRx,T(v]&pi&0J&*t($(mLtV6ljPihltHGYQ[qyi=oH$i~I6m=H!#yI/r84CwnopYZ;!%K30EW(#~RxOeangEqH37jP#52pO1T3E^XG5h@&oeYVaaws8rX=Q4sIef8/LfdeoB,k]G2CTZf[DR$Y!cFrLYbrb:yGdjX_i;E-&Kov@FB+w]HgqjIH-NnUCmtAo_WbdicJl#xk/.lhH1pQ2L/^m0yzyS_[L*W9UGZV*vbw(%%lWilxVyIt3w:yjL2QYBMb.dts(UTT~[E$$&!:[WxWZk4]T25%HYym4%0[TmiRh.lGB[%XCHY%AzI]fdC1Zc.%H(L4T4q(w_zZX2DtUGhKp,xenJx=o9o8f!Kv%?#Y1mY,trdIok@UIUn.$PXp21vW[xj/H$i@vah?K*[gxS)Mt8Pgu;*%unaN_5+xCSBq,R~NZ*+6:wffAT0/0E0Gj(!BcOR%M*F!P^yOc11D@4zI9jMr)?:Bm;xXk_ns?]@y43C*B-qGDYI~kU$A+fybj+ci;t;B3d(D%RwM2MZA)%t9AFq3+f/hz@)2:mV^%]1=sGc69dkk0yMcKt.owLs^%5G*O77[6&I)$DX*4Gua,)d7T6Xk3:6osk#Zlaa-;%So6%2?Y3CIJJ(Pf:A*oq;Et2VIY;n((R$ouSKtY&lA]/SLFaiwmLma-RuV6nlU[XTzPqNUuMy6UAATE0X!&3qJ85Aj#;^w[k42mTsNd#c(0n=;D7/g;!K-@[((VDfTf*?:S&goV*Je~.m-Nl&WK^CA0tYy!lA8Xd8.;,Qx[V?Ik00_mV0?e3Dsr:CER$@Y~ScQp9;a%Ow.SMKcd%38H8@,cQbMO?JAY1a/CfDOb6*+m~+W.l%Aj_ra9qupy0S0h4388X-d$%k)2r~t=CO9Mbz(Jonr!avZ&qsD80t~=zH16d901#&~B^k;PN6cctfP*kw[S1ciI1Cw.xsI*Tf[CBHsA[DqiYz#SVOTA-ft^Ebcq7FCfD@pyJWvQ3m6k@:(M5$^EI5C*5Hq%lqB~%q0D+n?/D*toLQLqq3GpUhXEY;tglgv!P2L]sZ?*_eP5Bz;Z?,9-Z~!Ojex~md77hRiJOZBxKtY(Dn6ayI-/_)HtNRsHh8:;Z=_V$?B]6%fc_-d9hy/o_pcz.pl=(N2PgZ2x@MqIab%Owz(t0I-UEDx(tVDJ(39(g2VcH,QDXzpQQy0;Dl;jAS&1(YZD%FQ)(N$18d6aC&tZ7i[cK*ke,jG*IJnc!_:UDYLoGqXe:z+ze4&v%IIYi1SP_c~PO]WnTO/t4=6*n-;mg:FlpJ-@/8L$u9uj:#5P,gv[a577TDUfV]eS;0pU7+9wDuxm:;a!eg)0DiD[f^tjUAgr:aF$V$cV.k304wYqftu]?i2+cF.d+DbFTRLPQ4g1u(V(_VXwY8IKUo1gc]G7AZDCL]X%]GX7bxQ/C.Dv6cq!3Paz948QLdf_3IOu#ILY8t8&XBe:P5-PR1P_11s$nyuKrR^l=ErXVW/y/p$P#7Gbo$b8@2*23sWAT5CT1c&FO&&4IUK9!3K]K2u7JXT!0PiPW;-:cw^.lQ&Rb/E_+P+9J,K3xzGT,4qXTwkCXtOiM&%TjcqguE)2bu!+!_b2g3!!hU+XCzy/FH5;lql8w1O(t.Bl%,aM?g9bzS7JHkz-K)2fJDsd/9E/Cr_(s%uoLE5@LGUoAd*Eet#&^q8bK@.y[BQ5AY+?FaR03gg3C-..UfB?/5XlLbnwwz+r@y]uvy9v-9pTI$zETYsyZKJzx00IobI[8uL$N&&$MUM~%TW_1zKY)WUrsSLl;Klh:&07W8Z9-%R9-.CXwu,T7Rf^r20D+yfsfe0I8GtkGiKI]nI#%wOw$WBCim@/Qpb#?*.4=aA#Q/etl.q9rX+liU%_Mbl5=vKH:xA!zeNFDt:Thd=]Y~v^;M?=h0T0yP-R3(F6Ni9fZYT&d;o#YMs(tXkB^Xn#h5*B~pPp0%2=DVb,4]HltUE$esl,.ds~ZlADeOH/b+l=cBEn*,rnaRwDxF%omH3~qBwU7&9]wt)1cn$O;rWY=Rvn/!RTqcMZ*=mSS14Y3%GT5Mr2mZF8[Ys*GEB1DQClO!L@qdYt0_m:1tc2LBohjg;4!3CHJHhuY+7=bj$+jd5N7$dhEJ;O*n?%OM5xIvHl](a?Y#tx-Tf*Y7;2eSUP*4m6Z@_)gr9u:u*ogh]z0%rJVGE4g%SdxKgliFAKJ1~04Khp0G.FZ@Un?$Mfnp0FBJnMk#dW&a*MJqi(uxFh&B_izLbJt0lxI3zVxHNVTd(:VCNKqcl85]fP*vuAc]_~U.4Wcrxm5,KEQ.Q3YZX~$T3Ww83sx4zhv,aF,.4~-N]eU]2aPd0eY]66iwpMtXcC2xLV[9TY..)O#l^@S@PCUg(f1xeges)3w8a*+,2]OpPLLM!+X]&k@E#rQ%c311e.)iZo(o?ISir!C-Q,8NJ?_YTu*;qTms#52]!q=85S]AzbDTT0R~]U3J,gL00/WNlj0NHwgCbnz(JTTQsskR]sIi:dBGwYZ4f$801##iowaAUzyO0aerY;s+kYAc[~(;,u3hXkNx)#tY=OckYZL+o)jfMPv]bg.rMC8M1Ptw:@G-EB2pPU~;A5GL00]i$u^ObZGiS3@wTb_)sY&Ga6wkz&mz*!+wrj2vvz@%f0H3M70O"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : accepts payload words = true := by native_decide
attribute [irreducible] payload

def block : Checked := checked payload words accepted
theorem word_map : block.val.map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row.word = words := checked_words payload words accepted
theorem size_eq : block.val.length = 19 := by
  have hw : words.length = 19 := by native_decide
  simpa only [List.length_map, hw] using congrArg List.length word_map

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator.AllEars
open DiskCovering.N30.Lower.B17.Separator (Tag tag_indices tag_side)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps hiding capFaces capChain insideSites outsideFaces coefficients cap_edge
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Classification.ShortSeparator (path)
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def starts (i : Fin D.B) := ∃ f : DiskCovering.N30.Lower.B18.TwoEars.Subscribers D,Ear D f.val i
def tag (i : Fin D.B) (h : starts D i) : Tag D:=⟨h.choose,i,h.choose_spec⟩
abbrev pair (i : Fin D.B) : Finset (Fin D.B):={i,N D i}

theorem same_start (A B : Tag D) (same : face D B.i=face D A.i) : B.i=A.i:=by
  have h:=tag_indices D A B.i same
  have n:=tag_indices D A (N D B.i) (B.link.same.trans same)
  rcases h with h|h
  · exact h
  · rw [h] at n
    rcases n with back|fixed
    · exact (A.link.distinct (congrArg (O D) back.symm)).elim
    · exact ((boundary_labels D (N D A.i)).2.2 (congrArg (O D) fixed.symm)).elim

theorem same_face (T : Tag D) {k : Fin D.B} (h : k∈pair D T.i) : face D k=face D T.i:=by
  rcases Finset.mem_insert.mp h with a|b
  · exact congrArg (face D) a
  · exact (congrArg (face D) (Finset.mem_singleton.mp b)).trans T.link.same

theorem separate {i j : Fin D.B} (hi : starts D i) (hj : starts D j) (ne : i≠j) :
    Disjoint (pair D i) (pair D j):=by
  apply Finset.disjoint_left.mpr
  intro k ki kj
  exact ne (same_start D (tag D j hj) (tag D i hi)
    ((same_face D (tag D i hi) ki).symm.trans (same_face D (tag D j hj) kj)))

theorem successor_off {i : Fin D.B} (h : starts D i) : ¬starts D (N D i):=by
  intro t
  have ne : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  exact Finset.disjoint_left.mp (separate D h t ne) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (Finset.mem_insert_self _ _)

theorem occurs (span : MixedSpan D) (root : InteriorVertex D.center) (j : Fin D.B) (pure : IsOwnerFace D (face D j)) :
    ∃i : Fin D.B,starts D i ∧ face D j=face D i:=by
  have p:=(pure_iff D _).mp pure
  rw [←all_ears D span root] at p
  obtain ⟨f,_,mem⟩:=Finset.mem_biUnion.mp p
  rcases (lists D span f).shape with ⟨i,_,_,empty⟩|⟨i,ear,_,one⟩
  · rw [empty] at mem;exact (Finset.notMem_empty _ mem).elim
  · rw [one,Finset.mem_singleton] at mem;exact ⟨i,⟨f,ear⟩,mem⟩

def assigned (j : Fin D.B) : D.Face:=if h : starts D j then (tag D j h).x.val else face D j

theorem injective (span : MixedSpan D) (root : InteriorVertex D.center) : Function.Injective (assigned D):=by
  intro i j h
  have fresh (T : Tag D) (k : Fin D.B) : face D k≠T.x.val:=
    fun eq=>single_no_ear D T.x.property eq T.link.pure T.link.linked
  by_cases hi : starts D i
  · by_cases hj : starts D j
    · simp only [assigned,dite_eq_left hi,dite_eq_left hj] at h
      let A:=tag D i hi;let B:=tag D j hj
      have linked : FaceLink D (face D B.i) A.x.val:=h.symm ▸ B.link.linked
      exact (same_start D A B (double_ear_unique D A.x.property A.link B.link.pure linked)).symm
    · simp only [assigned,dite_eq_left hi,dite_eq_right hj] at h;exact (fresh _ j h.symm).elim
  by_cases hj : starts D j
  · simp only [assigned,dite_eq_right hi,dite_eq_left hj] at h;exact (fresh _ i h).elim
  simp only [assigned,dite_eq_right hi,dite_eq_right hj] at h
  by_cases p : IsOwnerFace D (face D i)
  · obtain ⟨k,hk,ik⟩:=occurs D span root i p
    let A:=tag D k hk
    have left:=(tag_indices D A i ik).resolve_left (fun e=>hi (e.symm ▸ hk))
    have right:=(tag_indices D A j (h.symm.trans ik)).resolve_left (fun e=>hj (e.symm ▸ hk))
    exact left.trans right.symm
  · exact equal_owner_edge D h (Finset.not_subset.mp p)

theorem outside {a : Fin D.B} {k : ℕ} (C : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B)
    {j : Fin D.B} (off : j∉steps D a k) : assigned D j∈Classification.ThreeEdge.outsideFaces D C:=by
  have hf:=outside_edge_face D C hk off
  by_cases s : starts D j
  · rw [assigned,dite_eq_left s]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun inside=>(Finset.mem_sdiff.mp hf).2 ((tag_side D (tag D j s) C).mp inside)⟩
  · simpa only [assigned,dite_eq_right s] using hf

end
end DiskCovering.N30.Lower.B17.Base16.Separator.AllEars
end
