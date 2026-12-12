module

public import DiskCovering.N24.Lower.B16.Profiles.Families
meta import DiskCovering.N24.Lower.B16.Profiles.Families

@[expose] public section

namespace DiskCovering.N24.Lower.B16.Profiles.Block243
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$Rz=5eBLG80-XeR0^4#JcU^@h5=B(@QRH5[yhrk8vfB*&^#gHrnXa(W=3%~(?xKtd%0U#-:83X]Y-ZOy^1Lm*/@yD~bKT,/I9];BSIlzwvNQD?$f*rw%Wy!U=xF^stHnna-6py2?$b?J@VjaOf8A,LOPv(Su!99qkwW;AbWPKS4PvlSL1ojfb7v]*9xXRHM-=%QNltiEc05Jt:FaRR_05HY;Du5B,um$4azFZBEL.O(@YymS9AO,;pi!6qgKmd4AQ~[kzg=vW13hw^nfNoHTkxT(G9%4WV-~-zt$N*S;07h@Ss!$EFSQy]]0GPltC--a$0?(PU0Kj0#0g"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block243

namespace DiskCovering.N24.Lower.B16.Profiles.Block244
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1Of[j77[8$RW%$MG5^zG=RtBJ-5xSDQ2CfcfCu%e-0!axRxmJKvY,pK4D$daSP6gtv,?u647K1G.[7-$zzi~/9v~&M4Msr#1_v_x83X#bMSubQG$ZKB:@eF?Qj/~8/*UH@kuNhN:;MSkn.1@VQiyn8m7*A_yd-_(aAJ_jEpK3(n2T9*1qdOD)~(66k=R*V7;6*mn]ZEZ3?i()02nj;37[Vw0!s/q007S_0h0iZ00S:F1&aYHE&+:R!i6AU1qLvq6hy&500~Ke1Ofnwz#$L/A@78yVIUw9Bng1%)E5AY9u^O4QGjHR-0?/-dCnwJ%u/KPk?n%V#Ss7!w26Q)Ko^&!00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block244

namespace DiskCovering.N24.Lower.B16.Profiles.Block245
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$MKv56GXO(GaGwA)]BA#Tc(?S:XaHW@)hK/@VekQZKmY;A-:Z:Pa0U$i5C&KyP-&;[*.c14KobxW0K,v[t?tcIFGfK5g33Ms1:#:qBr!+8Yz7kGNJXNN+!Nf8n@8wJG$PTI@9U4.sYrJOv_7jM.WJ1VdkJAD?JI&HWoVNNZwVpX;hH~%O^9$=GZSkra8QClZED.y0d+=WD?#LQFaQG@zy/Hg1TX.~0VRbQtpH[0FPQ+zfMEauRhR)O0#TU)9]?#O1dR+7lmK&1ssjfOh6n=z-e!T82vC6X4qyg^FbPBlBtQ*N1fl:Q07t"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block245

namespace DiskCovering.N24.Lower.B16.Profiles.Block246
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RW/+NBLGxH=P_YDWM*N.Q2C=?AOm%(.[6w&@yF3VtO0-9t?mjgbYu@#Aj9AT1NyiI@yFA*H@Q(xJ?(hi3xJRcNkxDd7zqFX=om,+0zgy(Rs(1(0lAoca2[SM0B=L$NK1=,xF=*[7PU,G(3hhru;_QBN/:*YqahZxL@ExwY/#mZN+IEXR)_J;=RDuD!HP(BwY[FEVl8FJ6d-BsTDK.LOVQYi?aA:d*97(vpaS[iU.xt[AY+sOz)S&.0W2-63-:iDN(MklU:HK+pa2q4TnP]ZpezHxATO8#7cBv72/b+i2tW?F3#38CC.J8y=;bxy*s%Zwq+u]p-s9I[1H[BSOt5?wfc5^c0079"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block246

namespace DiskCovering.N24.Lower.B16.Profiles.Block247
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(3Iqzr8Ws[[L@]4MBLHPI@)P#d7aVWLYgD220A5r.2f$qbP?!iT0[O1,003exvID;LfL/ei[~Vmhii4Oy5(1zLkU$FXl:l5(gquKLToc$wEHBNGL=QLHk;u0IDI&Lo@6YX^RhK2!9?jz@#JbhFIw/m0J--QFs$xCC9T[b/6v;wfN4O[kAuhE@HfBSk006v?0Js2,jsPu_5rCs000R+V0]]Xb00RtQ0-mBV%RpbQmlqcU0:l72L-?n[rT[_h13mx]iU1SLNCpVqL/88.3]U]N2KAslPyn@:=_Mvb0D;pS00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block247

namespace DiskCovering.N24.Lower.B16.Profiles.Block248
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RYe:cBLG80aF+lzeGt!aG6&5fLm&hC,FUbyDEI*W?]P.%A&0-R1b@er]l$.hBX9,*7l-EOfT%fy0$5l9G6(=-Lck0PE_;J;LW0hyfDhtd=FZf7+/xg/rXk!D(UhB7GG1s$;g]KgO^4RpGb8B81ecL7EHBNGhjEpnf*rgh#Uw(E,oXywin8R^A:0%o*qd6n+KNZfdkJ&[5EsjWVrYQ2Kml+jg0)H@5r6-~vj7+X0Fn;S3qTnP65_8lKn4&12~fZZE(D,t/axWY#l,*/i2x4e7;/Uz7EAz6kpoNsn,l-rfPDrHe25NeWEh^Uhymq*00AY"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block248

namespace DiskCovering.N24.Lower.B16.Profiles.Block249
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RYe:cBLGuG=RtBIkGR3lls/3numIg?tN@4xR2-$&1^I+$428f+Ab/A99];MpHNY@j2I$BiVEISD0kyfl4d7Am00fl0uz:)Opcjj7L0_RB!_@or4_cBKK8&Q&DU$O,hj33~LTzf4d6?$Zd;dVy65yV~BEtOHL@)PnNe.&HVv-L(Z(xUTn?^&ggb=jtR?&T?[a2VANJr5~+!Nf0jasH5zzc=~FMtd(qacO/IY0&gz!;Gt!r%,92^-iYWCW1Fgf0Z20VNgzkpMaXz&r)Ol^T!EE,oqu-/lo4aR4p^Z&XkM01M.m?#c~gAP1,z?8gPL0B)AS00Ne1"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block249

namespace DiskCovering.N24.Lower.B16.Profiles.Block250
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$Rz=5eBLG80-XeR0/=O?QD1A@0=CAC+00DSWWD5Zl0cd_57XcV3L3jW#7Yc)z-3Ne/qac74yea?/Abi#U9];AlFQGwXqu:JZ0015?C$N;Rzcxg-##V?1R[8M;4&cQk.l5fB6d-PSTDKwGN72_uLP9/=4&a]Tq_tUn?Flt1p2Slp)hQ0(K8%Fg=+b2$02aX~g0)H@5WoNzvfvj0WDvjwECMhTU=HJ%07#4gBY+n[fFr[,iJ_78FeAX3eOLnlE_mWimlqTO0:l725deoEselQ:0LlOY:#.=llm~#o7RZ3!1@6oy$bcSH2n+x?-T+[?3ls?g"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block250

namespace DiskCovering.N24.Lower.B16.Profiles.Block251
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RaG1sBLG80aE^~qenU;2a^jHgDggOVYLq?pIQRhF0WJW=0lG2:0_x?GjDh[Jlzaegt.CcR0*[.V1@IzD01]DP!UO@9fL.,S1%OBj530azJ?(i_g%kkD2fzm6[Cu18niJvzdl5]JRHWO2[Z5t~.VVcOdkA48?JGhcWoU~FZwV&c5ThWQO_H?hxfZvugv::(ZNWkah@$P7/%oD_;nERfQxk3psLDmHltlnBfHDPYg_=jJ5[y3*$O$2U2wVw30!l0cA?:y%fOrdm?8i!=04xLrxIkXWVauWb01RiY4X_ZxJb-I!0C.)FiIxwTkRHGQzFYuh0C"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block251

namespace DiskCovering.N24.Lower.B16.Profiles.Block252
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$RYn?cBLGuG=P_YD.X=Y^ls/:]@yOH&IfM=&9];Mu6+kWpC4d+KH%37KUJ5.]kUnbw4_cBPb9_(?QSbq~8~@OTFak&cC)EN(H*MAsvI-%[59][UPyt~xxEYiWK@37c4&y6Ck_G&gV25yGS#oV_;g^h?O^4syMJ4F$av:ovn1?srMpA8R$a$eJxF=j[HnmDa%$K7f5*^c6u)j7$fUQ!9!aXnrm-T@MAcg/fFa?M)7y.;Pzzc+c-b0O11Yo!bXn;k02/FFiBmlrnAC:=IOalPHTqpp*0VEXwg_]*u7lQyVwgTCZOgy,_fENUDs3,wA1+pMDdt%~%)C:9n2U!pUX.+k!0pI[#00EZ"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block252

namespace DiskCovering.N24.Lower.B16.Profiles.Block253
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1ON)h77[8$MO7UdBLGuG=Q(mAjQ.zUQisvbE,ELjf&fZ=d-o5Y)&Uq48:1k6AVePk0B+l;0T:i~GY]$Q0#E?A19t+V3!sDGR0Y7O[l.rhJ?(i$9Y+Vo9];MQi$PrkGA-lMNcj/,!99fd3,e;_3e@l!JB+OnNUh,]f*rw%Wy!U=xF^stHnna-ibbQbav:oWn1?srMpA8RWPH$z+!NS_n@8tIKwnXi;5G03fD2#(-3&u-0Ju~FlmJ*J0c/2xpiIQk0dS_e!U8rx0:K~!g$3,87XqLzC.^dwj!*=m%ms9VU:3q71:?&kTm:)y4B34T%:Z7I65Ifg%cz**00H~"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block253

namespace DiskCovering.N24.Lower.B16.Profiles.Block254
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LuYo77[8$Ra6[rBLG81=S9LIwm)?=Q2L-Pz!mkX)j$~s=Bx0XR07~p00D:*1@J;v0z^6D!~l!]Spe@/fG!]0004T5%pfol02hTp!u-73LbXaFHsdQqk_G&gV4HAavgEyQ+!P:+FIu,I6o-d+xF=+4UbRe3p$^q.L^n.a+k$%$CF=kAnUM5kf.;%iVGU3P%l&XqkWBy.m-&HY3@$^;KntJ%3?9Nb5CSj&1JqmtgaE(*vT/C.s~%7QAy5O=iG%~7fdhaA01^M*28-t:Aa/$S$N-Zp4rSnGT3QHz1PLI#00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block254

namespace DiskCovering.N24.Lower.B16.Profiles.Block255
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1p*4k77[8$R7M-cG5^zG@(=.i*poQ&Q2DKgU-@23Ab.=mZvYpgs]md@3(/52AhI[r0e(~U2*g(K00R[T3:E@r2@-pG00T96$QA,%1^.ICE[Z5+DIZ5,-GX0.TGcT&LOzV7B239M+!NS@i&~]7W/GMG!by/PJTJ^V3^6T[O_NU=K]nnJ#UwFC,oZBD4zlE0O_HpQ0dlo&!99e$0diyYSOW4-7*qn]Q2_6q1-^Xqp#*UN7eD^Q#sEnm0f:+)003r[0LXwxeF2o2AOl_O3_CICW(b)-7%&I_fCPMCPytea0DvGSAOVB]V89d$[1D_[2r%q[Km~d7pjd$9i/-9V3:3fs=SzZEAnFQ(a1w^B0eT2o0w7lK06"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block255

namespace DiskCovering.N24.Lower.B16.Profiles.Block256
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$Rb(6*B:+Q2=P_YCvRQ%Uq4bdgAOovZa^kViJ?(pT3xHw@044w#03Aj@z%d3NsK@5RETiB9I?B4.kP1Ek02qsaK(G/37zg(j41kTmKwX9)+!Nf2n@8wJXiL$QqCYYo9l.;@3AL(H/48DYi6inM5n+C8q9IzPB!@X8jDj7!-Kd^D+TOtqF*dT~1qdP&)~(2QlJs?abOR5f:w.d-TmgX3EGz+#0F*ER20%#+1^r__00ck)2]6D0FbB9;WETT[fJ+Pj07o/fV7M75u~CB2fc]@vz$F8Z@(E%n0N+JG!S6U!Rsaqs;(~m:00+omft~:n6gE?3"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block256

namespace DiskCovering.N24.Lower.B16.Profiles.Block257
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RaP7tBmhG+=RwjTu:cR^ls_X&&-Z;PWDo]e!]7sS?tc8f0B($dg$9&,fDOdH-3NW%Ht+=l-ZSo31dyl#00+Ea?9F##0U#~SYXC4VDIeh?a8Gh,7PU,8(2t[jB3=*;t@kc+BG#!$nUVBlnnTE!6JdUAqG4L45/C*9qacdjxG@mEi(A+tW+K*H-GqP.Eo$6~0^!T9f@n+J0f5izE&+&CB,Q_HpaS557y/0.02m6ufp8v!4^up0=B%~t1!K+z2I?Qj00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block257

namespace DiskCovering.N24.Lower.B16.Profiles.Block258
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R%09*G5^zG-XeR0UnbehL*[Kepbl24G6(hoQSbqJ+jWEnVvm3eM[eIWW*/36kbD4M?AWBEVvm3e80EmHuoyr9YOG*j8SB7FuoD0PXZIFBlk~tZ*oP7Mr6$_H(U6N-ME+(+n.1orQiyn8m7*A_yd-_(VvK=qZNZ92$hEzKCSomR+!P:&i(0oPibv7dxF=*^7PU,G(2t[jF3tl4dkJcQ2n,8;kR_0pPzdZG=TdsQ.O0Hi09+Cg7~_/:U:1M;Fvb8$lmUs5M*sk4nE/UvaFPIF86W~$-1cv$B8rHkI?hujfPn_gs09W9RzLxq6c$!g-vk_UQE&#=$SNTN5CsShP]0sk$P=(t8JK~I5dkp(TaW^.L.!_9SeOAA"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block258

namespace DiskCovering.N24.Lower.B16.Profiles.Block259
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RW%$MG5^zH=RtBI,K@%QsYCj6GS;H.m@T=d05HmfxPX;+H5mi_7@z@&WDly~qu:K],FUbR7.:S3mH,FeumPI=zqqmiV~:Ch8fE_y%*gqGVI^~CtAcw7ZWrdsnk!VIBHU$YAd7DaVv/a1Z(xgXHnQaXMYt$IVt%!5[Y9hr@a/!5sff1(/*mylnJ+XW@9lpzsYtg3sK[&&$(sOW0WX-VDS%,B0#%p+pAZ)r1gi-]007S=0h0iZjDavR15Bt1l:o@jDJmh1hyaW$9HgM23t_JygaJbUVFYZbMFb!O0DyoAE+7Jk0f4^D4m3mrNx~osFy#OVC;9uG1-aMtHXj9*F%T3G1/#:Vgg~HJ0oZ?MMeuN#i2w$fQ;;h.fWYAqR!RdP0M"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block259

namespace DiskCovering.N24.Lower.B16.Profiles.Block260
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$RZ^/qBmh%HaF+lyE/@N9FoWw5zy]R?Qit,!9];MzW&j!pH%37KW)408kUy*d4_cBPFQGy6!]7sPkiZFG2n=sl4_mlQ/v$lSibtjc.ibKeF*e^yjHFuClJi17@9lpVsY$m4?kgE^$d]RsJ%sv0[LbofGPF&Fw_g]!m]E]TCfpdLT#H,S!e%1YHsGNI#9Gz4xCTy+fUQ!A10i4rU.Ba6FfsyY0W/x[3qTnRAHyIS03b1dMPvk?0*/Vz0%~xCctjZ:iGrX3%1X*ghKK@q=Ps59n_kDJ0Ku3GQP2Zf06bv-31kSM00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block260

namespace DiskCovering.N24.Lower.B16.Profiles.Block261
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RW%$MBLGxH=RtBIjRm]UQisgvGA.]r1ORJ*@yFA*umWH:H%37IfXqGs0lRLn1h8T7t?!b819LF;uzaK70Nude0^+Si003exvIoFO0Kh,E0AvJiFEb.TPlT6^LtGQs5b(b;L=[:WNjBpv#Uwj-,oZBD7P9185JM9&Ta#[I/.G$UAs.B_-GX0$TGcT&LOzV7iFuOqa8F@wEozjT0i8xdvfvB:05O0JfTJLq10iq:SOI]jAAtg9zz;Fp7E_WO5Cy[67:Ep601!X[D:DEX3ILK23/2RRa!wLJivuJ86np_1Knqb(6%:#_0W%d7OrQ&l04$OLq.j)/?N=mtAPa~A!V9+K0E-jJ/qf5BVhD%-9I$]ctUw8b1@1d"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block261

namespace DiskCovering.N24.Lower.B16.Profiles.Block262
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RV5r6Bmh)J=S6ZNe3[xG%piD$AOtl*sYClQ9]?9*)xa4;])~bEiZJ*9K:Dr$d-ot&eF@JZJ?(+7Sb,]xeWm~zkP]N%.j4a@0h(M7)&v1ExxQd_!]7t-k!TXkke97eZe~N#j^n#,nz$#hCgFZ-NVgeU$RgXq7?IpgTi7DpO]_:uk!_hQ*q5za9*RTJJ-^a%s$wm]dNPvr/1t8AJ&B;ws0.y!LbXaJ3;)Dra1zqsl)wo^0dr&oP;;Ew11UfyWCJB/CL]-rKn9Ya.iG.d0%~9cngKB~GHd_fkTIa3Bw&CM-lzv*F#r:gC@s.[jm8KNhY$z//z#%)00b("⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block262

namespace DiskCovering.N24.Lower.B16.Profiles.Block263
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$RaP7tBLG80=RwjTu,9whls/X(*Z^#XWDo*S.KP2yzPJWJH%37IK#V:B0NuA(0$4EkR].z40lAocpaxO!05/pUfWitsJHQwVg+a@9L-^1,xC0=OfLs-Oibuo..U&F^F*e^yjHFuClJi17@9BRRsY$m4?kgE^$d]Rs]MiyiwMrtw.10i$D^ksZn]Z-1axHIQ37Csn+k%7.5o/cD-0$Uzt@kcRKn62E$P]D~fXgNTfT#l;0%lkNL2wem1d(6~!h-rA3^SBb3IG=gB/Z0m3ILK23.SU#a1z4ce834o2]d:C00S"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block263

namespace DiskCovering.N24.Lower.B16.Profiles.Block264
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBmh%HaE^~pd^6a+,!OebGypo:YLq?f9DD$E0G9w]0CgDz0WchVqab^PBM*QM9c^VSO9meR-3WmX9WxK/gXJFp0oMaE1[tv3EC9e.Ru//]0QDDv$b?JhVjaOf8A,LOk=G;/@9BUSsYrJOv_7jM.VVcNp2B=4er$?1jI9x2t:Gj)9l;r7$+f+LCSq,6;g^h=O^4syqLFCqqAdZ70gx+Ht?mMPf*Ar[z%l_i0,y^q69HfbU.q)zh%y5hfG!#Vpn%0@0zg-;0Rz:h0^77$Q~@^HtH/ka007[g"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block264

namespace DiskCovering.N24.Lower.B16.Profiles.Block265
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$Mr0fsG5_LV-XeR0xzT3gK:egZG5]^^d6.0I1X1t,1;~kzhtWsC02i%N0Kml[s]p:sfD6b!7]Kxm,~#,]U:#V4&-SMbFfcp;fFiY4a?NpA2@OIr@ZC2S$cPIEVqL*K8Ax=iC,XvW*oq@br6t=G(U6B)B7ZX[/E#yi%Fz_V,V#f/Ax1$imvCZ^avg7A37CgjyMlxf5bIXtXr$UZKwuIRJun5?0?pv)0A9!gR-fft0Z-^lz+Yqrg+N^uz!oGO1?NNlm.1pJ0by@vUKlk%00EBh0^o&Qlt5fyN&s0,2zo8X7K%ae!Xf_g01!ZN7y?M52vR?M4_$Z6%t#tU6hZi+0)h/hia,Vsg#Zrc01"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block265

namespace DiskCovering.N24.Lower.B16.Profiles.Block266
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$XL1_GG5_On!hZlX;Prf4ht3KD02]4RfG]Rs2QY#6RRCO70Pg[H7aB4MfG,t5(U3oN=,Ki5cI(B!WUJr.1b@fMJ#Y*_+xv;kAu]*;0g+q/3]pdwTi7M-L#(+ECGH9ku=73eIw:EcUf[bOkoBr!ni2Xk#D6k:@XPGKhpkeQ%#YEKBl#2j-GV)gh551;iq$BG@ZeCtm$!tH3.#qj02mEGpa3LG-3J3&(*Q;[GZ5kel)#S:5dZ)frT]Py0VGf)tpH;HBuKCrBS#Jx5+rcpiCh700_z0%.AjI[09PPOx)/ncC_.!6!h]YU0I,0KDj)=7hXw(73vi)BsR6v8=uS8Hj~Xyw1O#BN9T),FsDP9p1xx[TfD9lFhyh=z(Dh(81UNwkpbukGA_N4WfC^V13-]5e9;&wbn_Jn8F!]0!(16qxD$/L]3/I?601Jx1sR#[62YduM0GLX?YJ:*i*gy&qW,Ngd5mST)0hmAv1^_?50i"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block266

namespace DiskCovering.N24.Lower.B16.Profiles.Block267
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2L%ep77[8$R%09*G5_OX-XeQ~xiy:1!Uv?5fC*F@N*_f;z5ph**8pXXnlcCi7Bct%f%9Agz5phSzJ&wISHJ^sGT.aJd,dQ9coKjBWx2j!.hek4F%ICK8A*E8Pv(R=Vq8b&l!tInjD):vC,X8M!aXDMvRdGtXqScg2@f8NqacTGaAJ~Jy:DQLVqUW36d-x+TDKwGhoiACcmo9#u&q*w3?Je$-3cx)vj8PBN-4oNU.=+gGXNMhd,C8t5ELK)L0/?-gt%T.5OlD,!T/aRbd-n4fonhlgboY/(hw0eK&XHb5CjMj0ib^1Fc1fk.A9K$U]0z5B:+NT060Wh8AP:E01Pnz7b+Q^0@]Z*/!5[(2EYI*GzJPOKoAh)0mBdQ6d)1^010%!"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block267

namespace DiskCovering.N24.Lower.B16.Profiles.Block268
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77[8$RW/+NBLGxH=P_YDVX*hdQ2Cf&zyo!vAb.@R9];Mp?;)!2x,tj#22t..4cm2uBm$3sU/hN/8.~gIf#e;m2JQy+DZxj-00R+lkRAd+1@AxW10W,Ca^j/ZpaQ]A$a$eIu;$2!N/:*YqahZxL@ExwY/#mZN+IEXR)_J;=RDuD!HP(BwY[FEVl8FJ6d-BsTDK.LOVQYiC%F!awM.R8zN0A;J%oFJzGL-ljDlzYWPlg~0ALUp%788u0ze:1DghiUUdn)sxd66MfG:oE3[7O_00.xe6.L4[g#bwi427T!m-(Wj01I/300A~:[FKD_-@~9a6aY*ien11k03ynOP8kNg#6Zt]1&yV_R!^7D4C4v@0Kkx,NdZS7UP1?PLZAzJ09:"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block268

namespace DiskCovering.N24.Lower.B16.Profiles.Block269
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1po=i77@~vRW%$MG5_OWaE^~q8lX3y)hK+/23q2JAb.?U9];MptAJw04bhN4LGq7)192~*C0N7YfCgI,pym*LIQRhCreFld59VY6WCJ!@/U5O1*5:(xv4@A0M0~(/:;h:9n.1@VQiyn8m7*A_yd-_(VvK=qZNZ92$hEzKP/Xz0YTTP_i$[KD$VY@~w*:bgBG##iO$fAQM0#X+a8F@wEozjT%!=[sOQc7HA#es7fH7bLMSw7C5Elp%VT8-=5K0jMCbR*T0r+GCnNSlM23bG[fD=U38ITiMCYhiUa2Z*EA1DEVI$T?q=,PPo06:5w*bD&?FhI~)PzwVBc)%b82g,;nfK(Jrmyv*QLJ!9mKml=GL-)A191sVR0g$3#APIpL7eyd4kPL(X2HF5UA??icAl6AqW)OfN5CjAcP$D1#Ji&7Sm?_akfWdqSFbcB(C-^i*001Y"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block269

namespace DiskCovering.N24.Lower.B16.Profiles.Block270
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Rb(6*BLGuGaED+tU6zFL1OSjAzyRGDs!-lH.KP2zx,tjM1Yz(22JO1S62XVSxCudU4a~#(0P:H3193u%3;QT6ya9l;s5yiWfK&l+0Aw,.3xc]A!27[v63cUZwM-^6m!l~*9%MYw3G757tx_NgCFsaaACV6-f@n)03,e=4++_Eshi;fXNf4tTutT?pthqL~2!zZ]avi_!9f[H8CFrER3GPHBe-@liR-ffxfVcx70%lkNL2wem1d(6~!h-rA3^SBb3IG=gB/Z0m3ILK23.SU#a1z4ckiZE+fWBk^2iQa~r2r46#s/7.0IM(v0EU6]d-k]8aJW$efiA,7-Y.QC=c/FeUkFG61Mo#avLG*z00W"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block270

namespace DiskCovering.N24.Lower.B16.Profiles.Block271
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7RcBLGuG=Q(mAjR6(Uls/9pxB%U1E&#_Qx,tj:z-W-af%9Mld-o5YZm=wEVekRFP+SDCF#fIrqu:K[-AT*KDEI)]U=ij)f$$ap%fPD(2mk.ji$+ptUSxdG!99qgwW;AbGA$ViNqG@TxF=imu)j7$5Uo-(L%7P(q:A1W*dg2));Axg1VUyexenl/j:Ov4gjy*U!9B/;)v9700KkA57y!#IG6,M-7XZi#7z%(g5GG_S[YZwXKrjpdTqrSRfW;sjKv)N$f$Js$fS3jV0Ju-A00Y)4B;Z7h01R"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block271

namespace DiskCovering.N24.Lower.B16.Profiles.Block272
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$R#O_rG5_OW-U8c$u=))AF#4E4!oUM@xD?l$Wgh;/,D-FR]V4bV0B($d0]awvZbAF32atRK8=ML?:ck%a058h[0pKElwV&Ks0U4A4=Bm;#Dh?/,Ln-8f5CPr,un81oWPWH%u;$3hN/:*YqahZxi2Tf#&5,0gD;~gmcu6+n-Kd^6THe7nF&47q3J?mRty[0BCFtx$F(EHSHsGG*q*~Q6@W?Q=3xazH-4UBxQiyARpbN0A37[VP0J]n=CIb5?:;#8D#sIM(04~rD3xHhR!Fm7,3?#%:02no3zyKt3I$$?ngdZRTU/9$1faU/.0FZz=B)_MBE,o)FxQqr05Ev,DKoo,FP/N3pg#mCt1So@7aKIE07J;H45TbC10fGpC0c6B,00"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block272

namespace DiskCovering.N24.Lower.B16.Profiles.Block273
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$RYM#aG5_OX=P[02UvAaUL*~H(01eiu$RE=W2fzmCm(Za3QSbq]46q2y2tR,W1/&z=fD&0y4S)t&8:1kAV#Xf-f$YnG[Gep_zy]Xl-BPTUAOJ~qt8!/vdOH#I@aV@qsfo7)/*madnGZB2@92LesY$m4/*UObkq.K?]MimgYLr95jI9vGZQ&%@Llk5a6K)JrT#v2n1qdP5vv3QS*iWbcKwMlCi17hn01L30Fv1Ap0ASUCOCUUq0Lv%:E&#(OQ!WBq0!uIgE(D[8mn-JdfT]olfCrNjkCY1nSuZIdAQA]*p=1Re5C-MPz+f23Ap!%415Pe4q96^h5dgqJVgTnC04N]=0:BHg2r&i.f]6m*1SkQ3MUoH+=&F8[A-R*)g]6h$6:/.#S%82*U?tKj0RUit=eUXS8(9EI00^~QqZI_#S0M68kOCS3vJ8MV2-["⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block273

namespace DiskCovering.N24.Lower.B16.Profiles.Block274
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYn]dBLGxH=P_YC@=H*:tRS)rC-,aa)hK=8DEI*CI*ftye=Z;8@yFmcD4,7=9];Q[1%O=!AbtQ03xz;.fD%HW7Qh1[2T@nf3@*v$upz-4Zf_;#3@bukB!B=c#IX;IDGuPCjD*@N5c4u#:;7n?n.cIZR*86D=RA+I!HP+CwY[EJVr?x~6d-x+TDKwGOVQYyC%G.)wM-]_m!l~*:SR37mbdBxTng1F04$XNz=s3B0:MxPB;aV/NK23lUswX=PyoO]BA5WcPy~:HU;u:@fR+~kh5$+n1/AoTP+_g00LVZImjGZU0hGZiB9vHOLKXlGfO-;srC.fZrbPe;MkN3%AOO,T0.wT6Y(NOK/aLx!P!j+E4I,#u7y=Dd"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block274

namespace DiskCovering.N24.Lower.B16.Profiles.Block275
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RW/(MBLHMY=P[01zCWLz)hK=751rNe=CY.yb%YjWm%s$uL2wemhu*jeuYd[e12Tj1Rqz2fz+46p5CyCN=BuVryb7:o!T.,X0,?.gg+NFbDzd-Z.WeEXyf4j;ELN#RL%7P(K=Q#$#U!yt,oXywePzh]K[czfZbP?zM[Av-33=3n1otJ0)~SehCFsgWhnWvF1okC_)~QH$CFsaU0Rf#e3Hrbc4C]h:lmNsC1fU;7ECNWd0?vc61O@aK5(2.I1P=s,3.SV1PzAz($N(O(Tn^74C/i8KAOK[g#sRr13ld,v0@KxSI:5?iz!($-1zJ!g38cbd5sU)!a8,n0Ko5ukssi]*1b[ocN!b$$QWk?&LO/jyXayAj0K^Y3)JUYV-A(IK0?t/C1fHs(E+]0m0yf7"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block275

namespace DiskCovering.N24.Lower.B16.Profiles.Block276
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Mn)VOBLGxH-XeQ~=e];z%sz1!lzafR039IyO=ZVe,~*zEQit4wkAM!XeV@_1g+a@90E%D/1@Hn%Ab/fkkAM!N+Q1ir0n_s.m:xm!06A[N0UruJNdO~&fJlY@aAJ_/9dBTlAdgvcw.X*Z(b$Jtkefv&a8GhL9cq_D(3;h5iTug=a8F[59cq,9%$r6+=+?t[J]RW5mvNP%1(m!cfin/q1(Ki(3G5?M$?cz1Qi%8hum!,aWVi*w83eEa3jmA,3xt3eU/jkrV7Lh3fU-l&9*jp&NCAQ2JuCpYm.9oYxKIIrLlUL]@yOn?Kmj2FYfOrfSPhH,Oh5so0B*$qAW#oLB@fbeVO~/S0=:P"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block276

namespace DiskCovering.N24.Lower.B16.Profiles.Block277
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$RYe-bBLHJWaF.],d]3fr;YhDQr4Oo!J?.HRqab^Br5?wr0Nl(!C;6pB05=.m0K5u5CBPU9H%37Kk@.iofT-@BLcn-19)kc9sDO?J@yFC&01BiiKJ$QzUI3:?2:gp8vMYjnv@*yagplqs1_P%9*7gW=iM5v^C@xaJwQfVWkE5^RC%F^AwM-]_kE1CzUSzz[3G757tx_NgBk0IYMUgKvQizuRPzAuP2w(!)09*.($p9/B0JczGFNB17WCi@z09.$sj6ji/U:E[i-Xnog4-,ih0zf;q2]]l3guoaGJwjj$xE@IEFN6jRWEZsHnHD9978C$400qdYU8n+CYz4G]Vo(9.02d-pAfO3k0mj4#m84RNL(Ixx000"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block277

namespace DiskCovering.N24.Lower.B16.Profiles.Block278
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(2LKAk77[8$MO7ObBLGuGaE^~qd?*4Jn]a(1WB@j9)hK,?QSbq_0#pHT19W5%2*9J=83X39Aou];cHLnDz=y*-e=^!#fC~wjxD?l*g&zPL5kLT5goEmEObI]:fDPOepgMvNSx@AUp5#~:)iDm:7L26YyvX?Xf@o7_YgD8/WLh#4lJX.wa8F=Au)j7%9mZCOBv$Z_!4BZXvgF#]+!P:+n@9OaMIzDIqAUSz0dOl+DgdxdK=5Qxpcer~!7v5F2+W[YpiIQo0dS_e!U8rx0:K~!Sq]9AfV:2RWB;Zk09+t1aKOEifVM-dAy8O]2TZUmvY.JLB]jqa01R"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block278

namespace DiskCovering.N24.Lower.B16.Profiles.Block279
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$L[5AMGXO(HI86XEejT5.bc5z$].K&CG4KJ.D0cJ;2tEKhb!wD8y%c,?fa(AMYYkKbVo(Lr0g7A)2LXrx6spDs0x$pxgf]~iMA;&O+!NS.KU$;FW.#SPf./)w5Mh37B)g2QibyTty=FlA3d=uAmvB&m#QkdAIw/m0J-(%vs$yNiDl(Jx3dBGb3G5=#W[MLVv/LARs!-#]00DXx1:ynBSOBzK:@Uu!05MAdl0Yti0K,fGF=Pfg4JKt?PNqcwDh34r9:4(77$OgV0NT"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block279

namespace DiskCovering.N24.Lower.B16.Profiles.Block280
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1@cVo77[8$Rx/zLGXPXY-U8c#&dbY:hwaJ$012&9EP(Sb=BuIGum$W=AAkc4*,&![5*bhhAb:9LQ~[FQ?H:7*049uqsRPKqzy$K20C=3N7@bQdU^=a#026AgU1iC1hj37W#Jy@VbW$FU9l.=xlJ%,$%;Nrj@9e[ZsYrJO/*UafB0n/B*([!dluN;/trEp*-UqhZ6l4(X;hH~(x~/RGJ%oRNc4PIy0^r.DQ~[!u8~@F$xCDj)W;TsdfU-l&7),:t201V[SOw4k6/]GH1dtd/01S^809z4ICGZNY697YifHfEc4nhEkfECaXk?n/2U_y*p5P(]OU=(XQ3;%@IC-+/CQ$RsMNT!B@ibWuhpnw7J4,F3pwFn5E1[t$0Dj*D)ilzc65^RL200;:=fC)]Kkjg=81Ri8"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block280

namespace DiskCovering.N24.Lower.B16.Profiles.Block281
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$Rz=5eBLG80-XeR0/]-%7D18iHm-&n6007LGvIT&a0K[AIc:ppm3WJzIC53.(Ab/JiEC9fxeAfWP02iYm#ldAC,~#sRxCsEGLzn=8AvU#2]LGJ^h@Wn+E(z/.EHBNGL=QLHknS;HkVChG7?H^%Ti7AoCe~b/p#(x?)wvGfK90oNp5#.g)iDm:K8&Q/Qz!F6BH*6H10lcz00S&!0:l9,3xHxU3_yi07XyF*z[X!4Fh)fnGZ0V$paUX+5mW(z1!9W^0DSV0KNtpLBmp;UA%I!L0F4j:-26RZV2er,Kw_631jqpR0gxeJDgeM,5u[v]9_;F9.Kl;s0Wbpq"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block281

namespace DiskCovering.N24.Lower.B16.Profiles.Block282
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B16.Profile Exact.Certificate.CompactStream
def data : Payload := ⟨1351, "0RdA(1??1j77[8$R!1BfA?/oH-U91[&N4%fL*]XQfDP8EEP(cl,~(?&um%Xjhyy4hP-&;$w6FsSAOpk%05GV;)xa=J2I$Bipm^5Y0l1gY1cXuWUI4-eKmY?Z?kpT$nID/EZVBu^m#tEhW.$_CSr$ZoFU?p^R-ffhxXRHC4&D+;O_H?ha$dKv6EQDYZVC[Xm#tfqibK)ZxF=*^a.xoNdkFXeagXbQ83fP)iU2T$0A&am%z$LA7(f6?Qvf9(5]Zx]tO10$/[aC-f$o.9ML=u?3nTz8iwY5,1Q,H:XaLG!pj7~2Z7d4]DPtf90fe]%fJLQ15CZ_LfFOVlpbQ^2.^F~)3c,P5HtZ[w0N@SIVJHFyAP5,%4*.9kL^6y_7#9F#0$"⟩
def rows : List Row := (parse data readColsRows).getD []
theorem valid : (parse data readColsRows).isSome=true := by native_decide
theorem count : rows.length=450 := by native_decide
theorem accepted : rows.all (check DiskCovering.N24.Lower.B16.Profiles.Family08.source)=true := by native_decide
attribute [irreducible] data rows
end DiskCovering.N24.Lower.B16.Profiles.Block282
