module

public import DiskCovering.N21.Lower.Residual.Certificate
meta import DiskCovering.N21.Lower.Residual.Certificate
public import DiskCovering.N21.Lower.Residual.B12Input
meta import DiskCovering.N21.Lower.Residual.B12Input
public import DiskCovering.N21.Lower.Residual.PhysicalGraphs
meta import DiskCovering.N21.Lower.Residual.PhysicalGraphs

@[expose] public section

/-! Generated directly from the original B12 certificate. Five checked
41-vertex role networks replace 38 repetitions of physical Schur elimination.
Every original record retains its weight index and its complete 12-anchor
simplex. The same map identifies anchor roles, rods, owners and face witnesses.
The 38 lower responses are cheap derived arrays, never independent witnesses. -/

namespace DiskCovering.N21.Lower.Residual.B12Data
open scoped BigOperators

-- Original certificate SHA256: 723d0d02b5fcfffbf25a2e9d880c8a9577bd300798fa2d5f652c4b0c3dab4594
def payload : Exact.Certificate.CompactStream.Payload := ⟨1112, r"0RdA(1@B7!8Wa).R75Bn1prk:CaFPIql1K&L2vQ~8wdaZPG=bwsQ:[TMWtl~(r(omBDd*~S~nN_?IHtU3k~@uBhAZ2AFaqoG-P4mI8DIK2hGSwJ4VYzO?^+c2F3r#eZH9v18&tB-~JrT.%XVrM;t2XK4EUj6wRBvy_@2(%^;Q8C-h4AT+;dN3ocroM4&dk%@f3ta7C%*$)KEX&uwu[XeY8!8=oPWf2dzUxM83I0B-Vt!wFeH&*oMQ$o#C$!;kfu&fH?,(koU;zAC5&Z:G!z8^#,Z4fz?Kjnr5#ZPpdBro%fOnYvqIpAYQBSIl.M!zOMwYCOkHIC[Ap?j=1m:@qz2qteh$s-xJWOtcf5&~4%EZ3OT![&A*K6x~KctF/,Z[z[G.!UNZMIAqP%vWY63q)_kfm:3eZu@%HY=G)WA+#&/QY/PUJw;VAjw?3m%w/gdGw^f2#H%)0yHxWqrn/Z0B)~#^o6]-B;]Mgy~z.nOJM0o&(dw/w!=^pkxwh8Eww+,a0C!CB4x!UO1n:aLX/oPzLzbLk-(h0*%8xUEzTgk5Fn~w^2n~ndy+lz3%+le8N53*nS9,syI;vxbKYO?*sd&,OLJ0NRgV?IS?8gXLZutd-L2k;#CAMy+UH_i_DhzeW)K[-P2Vg-8Xa^KUBbp?8XwW7uYZ+zT&8^UWkrudn&vwi;8!*lBlQM3sv4Bwx[x=-M8v^IYd,7WGz0ej71L2W^On1j(aP7!(yJK)7zUhH#0O(7QDkXq1AQr9.o3?Wt9IqhebEd/htgLtwv!96_3V4=MG[O0cT8:Vo8f/o~V,7v!RCn%C6j!~qEVai0p9i*umf:u)[m]Q7gQw&*9Qb98+t4u0oSdpeoOH&IOw5~[!rj@Xg6H:t,lB!sw1mv.vBp)VeRDxVuY:,onEz%5e#lk?0i.F5f7fBLjV(lQaj9w%fPK(sT3ekL!L7FepL24,hL8:VUL2=Y(K^CoLNn9x*7Q&L0JQNb7k?27z46HALA[FHM7#Z.;Brd/RC.rhZhWcf?z7P-(a:cmGIwOr7lhBU9fz?uk9Y=@_ZNpGH0t[!cuoVJEUgi(ggF5(_&r;bP0^o:rs$lxM:Iw[zQHFcGKY$PzGvfi;#lR3aU_o^$I!g.nfFQ_K#Cys%#/wDu%e=Z@+lHJmWgt6T$6$HecnNKF.DQ[D2r*Ii$NJ(hfDmP,L[xBHfIxuHl)@L5i%UTP0_Ll+Zi9_41qNycibCFXJOU2tm:c[D?fVagX]cl]I?cjXWpP_/iml)vK*9$mj_:x2z(I)wo+9:-G/PH;er1Rpxa^T43^iUm5m:wgAQ:3,hmy]mAV=IrR,DSf($GL)#qY[De?);Y0g(+2?_+2!2ZIc$DFcYw!2$*XG&3;Tc./,a83_qIqiom&2s65bo-AYI=E~X7Z7?yqXuv;jkV#8QF@VG-106K~Y+2KU1O[GuoPtCGC.Y8xp:Ib[]EP%0s-2lb-NUPZWF)J*DrcZjK*,2UR=fmxz/4:VE(rvYAOM35GI(nj7XtwX4C,fT)TWFC2pIk3Qd+TiKnOE3Go]G5d70Kc4h,w!ho,;A6c[xPbDeFABrp&%V6:$Wh_]4nAjKd^+@kY@06~_y6_1bHXMqC-3P+03xa^T447=J-4!Vp21Q:Xp2ucKucnCUDqv!r9Ab;@*00[)rk:McCo10U&BXj@P0_[=l]s?Oi0R_dI5xclr(gF,rBmf3*ZMkp[(&5z~Vq3dm/z8#Q0M0?@2eC3ifPtPD3)ul7g#iOOAqPNU+cp6P44MrS/d?^bVUM@g((n.sN4_Qv=DOqx8fF^~puor^*VD]co[FGyA[JU!o-(2q22wPeoU4)o3r7g&:.:ISuYo,fXgD!gP[0_S!N6c(%&%70W!NA.fsxTDovOEh9bw/kJ6zkK9TfAbMgk6Cd,eK!&?#E0P(vs_I?cjXVb=X#V//HGAj-uGu/9K%Lji^dDB]8Go[!/zE(qKOQM3UD3_y$@jc*D91RNM7m,A$JFf,x@wT*;)AYf$m-Bm@U06?f)go[Jafsnz0gAuoeWz7A5-IQp~9T0i7e_kSMEWFnwt8iXTmXPEx[U?EN%7.l;X/$GVeG&Gvdt4]yeYw?j8+c8Y90VPJ6JcHfC~z@w)gOY]Cy=YT#@H_(dMrSI!IMo2n48W30E0aZW#Jdin*jy[//xH]-cx-B7&XNS-LVr@STKq2SuHEbV1Q:(f)8XLFu-J$l;p8*@8b9011Jg%nFe+S4+eQvpjYS&0tgH~#cwBAZ?Q=~F(;&y.&&=o5MskEQ&LxeKp;_.5v!R_3@yW~9HmkOzCDEl1~z[vjl(Yp2n?aooORAZ-1C%AN:2q@+29B_#yW-HYmk6r#lX;pqAdWxfq/txyZv6k0RsXlMqM:OIROT6WVH$]d1wL*7)0W@qlWkh5HoY0m0y7%kPu,3Np+L(XW$?kfkNoOV+ulngCwa4tQorl0tOlcc1N_3&IAk/u.b[939tkhG2).$P[BU+FlXQztD0jV-6Td.9Qf,[%:Y516^?EdM:&9l2YEa@Krtu*3_kG:@L9INL:M7mSc&1pcrY+YCzrU#x[2:nz#-b-p?BhDL57/9)Y5c,@p#QhJXydca5SJwgcuB[d_NYcFE_t5GAK%)V*t1)aA9zG/y+jpz#z:I*PZNE)qp]f)vKkK#^zbwvdlX%40[cL0N~5~Fd5LE8VF+yFo,h2lm!m]0+29b%.F*MjPC$IkmG~_FB;N&[AnT23.gvUyvMfBup$gP)tYMOfUpc0GHD*Smc!5x9y:HUj8OzvMK3gm072Cl56o)^gab4pAPe)8UIqqgP@GZ4a+(4R7;gFy9~M9aSTafZOtPBb=PKC*3bVD%S?yx.orQy;5DS2TgPEy8qgo+/1[t_EgI,q)8Vq(D]l~#ZY#.o]NW?LP,8fJ%XW-0ldAl#*M4iq1h#+IZroLpu]eWP=myK)Aw?TtvBIKN6ivi=390!L&o.:qpF4cpsv~xeizGc~6Gilb30fRD6A_!otO#/o/6ery*FE$Dc8L(exNL.($C?BLq$/;,dFmPw%Y&ug5d8ZJ%-,Heiac4&XNbufyEc%CQdKd?XU=#xZgkmrdpw8l!=,hv-!2yd&Hz?dcj)VgkJUTn[hy4f!4#0()h=pT2Kc%Bsz.n=x0s6ht7XShbj*vt^h(k$9OM!zm0_].H.~#!i3_!3yXmsixG#L0#m@agRC@peVU:ML$Ch(A9[wy9%1NccPdPEvN1OWp8Vhd5&Q6d2b43HIpruDoC5Evk*vCmbEsGu[^0O]ffrtu(W$7s@ZA~B(00f.$b=]]tzRC9W_)FJWkIX(m0eEeEF7S3[m6H8qY.!j~DDQaMH026h-cs%,tzkZ^qa]YN@2@bv7TlsXk1uU-H7y.5KAm8qT1[SskawGi_CJeR,fBuK2L;juko05t08&E(qV3zfV&2HcjK*_mMl%nK,g8@*ZHM;fe28DwT8bAVNzf_bW44TSY4*OyV1R2QzS+kr:hzK(nM5dg.H1H5~;tBj+eB!](kJ%TRCCP-W0~aZVK+Dhq1qNp#WE2!2OehS_6t9E15UfZUF=v1c7)f9tKw)QaRiCNgKp?f*6yxzsgu#UgHlFu,hl:Llc[fP9p=k6!4CeSKoWRf~1RXT0.Xaf1QKbR^k;k7riq3^P-&VgbmVo/uu1oz.-zK30!EBL&4(PPhev;*R=%ODP?g[/O0k-A0+CV^rf.*/#DvJXl33#;ur0x^43?J3a1:m^6C:hlM9L%4Hh![-%B~_!%w;H6b%dX8hv?79Lfst0~@et%*g992lMk)nXX$b~:E:bU:!GJu^XjFB:2ZJCFB-Fs#;*#=ppuX8LIdBdP7-Qw9Ux?F^2s1)ijfQRLKoDTotejGwouDAYh_2.03GV:[Fx#DeLBKtu9CnES0^y#hD_AJg5(ZUP;Y_9O7zhmHMXLMMq-w1zF_Sc[,9(585M:4MZ4haYV9PKDfq*@?PQ,!(2;H9lZtb;9[U3@eI6]Xzm:dQS7zOwjk*+8NGLCD7KNF1Bl0ZSgjl5#1355d;S0Y/#5WfcolfEC8wBR)iL4ZHAKvTxUBOu;9*y%S,2eL*Bl,e]5WWSFSgur_A0L~7:=Lmg]mC1ci$B_?cPT?2zvne[y0DtO;sOyJ/20$LrY?qfj@n#8+LBKr$1]~Tzhv9,nXb-5Z9tf/HbdPAz0?4#V]z5[NnR_~rIh;ssEV%Mp6c$=/oSDljlJUD[03,73:!/UC[~zY:Hub*XAP74E3q?3F5O81uugDM.!(gDsi~,+o7X1K0g9Ew&@_g~;0R^Uh#B#(M;g9*KS!uTL?B4#iGxBxAFu3RtU_sQ2ElapCK)_x66@&OsVnG3$Fsl+9rV=h#22XivX~,uC3Jh;5]mv-$qzD-7d1FijDG(4bVK9bXI8%TSAjd8&kN.PPK*5emyc4rTD**#N2]I1?Ix[0b47?PMreEj[6c~[$aaNEFP%tvk(dh2pvk(w-ix=b?Wnw@ihKPa9KD~rNgEEt6HAJKX2;l5]tW46Yv-++PNP&IQV.,d_G0N//0R9jN5M*Q4+1sliCNyy=8Swd.a&15aU==!u;F:Aa=W5gqEqnvE-Xt6xj;xDaYOFzlgDQ:f3n)-40S0;mAuE@YZUPL_b&b--oUjBK9bupk^0S2z=qfeBfX.J_IV.%4LjjqTAUwSqy=&%FVom-QEM5Z!3_PtHZciWt1Q;X%t%OxjKnOGFX4S)*TFf*!)[xp;l-.qbh*5(911$o:4Wgz90^re)]Csp&5CjY-]A2rr]Xhg6GI~RFJ?COBNIrmWdJYp**v]U?fI,x%wMTA.1OqdaZ9PI_vIYhQ#+4~WU)BT+8R,eQ[iDdapC3pbYf295tRevh4DvRHcmZA(AQ;~+;Kvxu02nj4fef)Xd*Co(&IlS)9ixCCL4p+!-l3b1fP/7rm!W@X5(a5zeK*^gkR%L_JdXH20E846GOOr+Wha.0-AfE.nJ&g~A)v]u9IE+U[M^,BH=*yXF]J]72V7a?XIcjV3~mC)PN]$xL:P/D):Fw8fM79$f!-,OTHyd?-@fHQ)x)45JJ9h62r(e7v$o(3]]LgAZNM530Lf2hBw!!_Nq8abz(cVZ=I%-0hjK8IZ?L1b:?+-.hQlEXdpEG(#ljdE1qs[Fggiao6Snn:[Fp$yupA%:%B+k6FhT02f~Fz:g9B$,YoRbutbi!]7j[Bd00Zs,v1^u~RaaZy*bfLjuD88n8W4P],p]u1Ag$)PpKahYW6g8DBY?,,AHRdrf&hbRy2ppc1q8P?lV_TsQ[$XEgAyc/cH9xL=BDP-xFcZ;841koAqpTsIzV6u-=QPQfWQz!vx.at8!&a%6+0RbHel[XDt0s/2m*Vet-*-)iX9nON-+&1yC&E;Jj=@[r1WmNaiyagG$0?1p3d8VKm,AjowopJ=B1A+6R?OC7o:!VVSx*tNeL1sf)=NQL:VhXEN;KjGFFEK,eGKrP#@7]CUx(1L!,5(xKr^wMel[n4_^c8D%Q~ly~vqmk$[_KCE$m!0S;q*!4F^09caQ!#:.7mOgVa6mkWd)a[d-27zjC,Whpb65Yv:OQfD$SqbWYhR)Byfr*xrf-Ryl6TNUjr6Bk?+6!)1z8dGbRMTsh0-EjYKWG6GW8wdb?PG=bw5dHth-;Zz64:%ewqTp-Ha5P/T007./ZNVD^^Hn:e/G+kfQ8#T:ydboeZVv!mPHNC!@hL+t0B+y_+kgz*Kxgp*UD%VP01vnT/HLdm5H.WjPj)2.M)0Blh$[Fxr6LMHk8uIJz#DD/+xUZxH=cD@-0$*VM%)4:0ueum"⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem payload_decodes : (DiskCovering.N21.Lower.Residual.B12Input.decode payload).isSome = true := by
  native_decide

def input : DiskCovering.N21.Lower.Residual.B12Input.Input := (DiskCovering.N21.Lower.Residual.B12Input.decode payload).get payload_decodes

def U : ℚ := 131423 / 500000
def cap : ℚ := 8467 / 100000
def slack : ℚ := 12 * cap - 1

def weightTable : Array (Array ℕ) := input.weights
def assignment : Array ℕ := input.maps.map Prod.snd
def zeroMasks : Array ℕ := input.maps.map Prod.fst
def roleResponses : Array (Array ℕ) := input.responses

def zeroSet (j : Fin 38) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => (zeroMasks.getD j.val 0).testBit i.val = true)

def reflected (s : Finset (Fin 8)) : Finset (Fin 8) :=
  s.image (fun i => (⟨(8-i.val)%8,by omega⟩ : Fin 8))

def template (j : Fin 38) : Fin 5 :=
  let k := assignment.getD j.val 0
  if h : k < 5 then ⟨k,h⟩ else 0

def sourceAnchorIndexNat (j : Fin 38) (i : Fin 16) : ℕ :=
  let a := DiskCovering.N21.Lower.Residual.PhysicalGraphs.b12Guard (zeroSet j) (i.val/2)
  if i.val%2=0 then a else (a+1)%12

def sourceAnchorIndex (j : Fin 38) (i : Fin 16) : Fin 12 :=
  let a := sourceAnchorIndexNat j i
  if h : a < 12 then ⟨a,h⟩ else 0

def anchor (i : Fin 12) : Fin 37 := ⟨i.val,by omega⟩

def physicalVertex (j : Fin 38) (v : Fin 41) : Fin 37 :=
  if h : v.val < 16 then anchor (sourceAnchorIndex j ⟨v.val,h⟩)
  else ⟨v.val-4,by omega⟩

def roleRods (k : Fin 43) : Fin 41 × Fin 41 :=
  (#[(⟨0,by decide⟩,⟨24,by decide⟩), (⟨1,by decide⟩,⟨24,by decide⟩), (⟨2,by decide⟩,⟨25,by decide⟩), (⟨3,by decide⟩,⟨25,by decide⟩), (⟨4,by decide⟩,⟨26,by decide⟩), (⟨5,by decide⟩,⟨26,by decide⟩), (⟨6,by decide⟩,⟨27,by decide⟩), (⟨7,by decide⟩,⟨27,by decide⟩), (⟨8,by decide⟩,⟨28,by decide⟩), (⟨9,by decide⟩,⟨28,by decide⟩), (⟨10,by decide⟩,⟨29,by decide⟩), (⟨11,by decide⟩,⟨29,by decide⟩), (⟨12,by decide⟩,⟨30,by decide⟩), (⟨13,by decide⟩,⟨30,by decide⟩), (⟨14,by decide⟩,⟨31,by decide⟩), (⟨15,by decide⟩,⟨31,by decide⟩), (⟨24,by decide⟩,⟨32,by decide⟩), (⟨16,by decide⟩,⟨32,by decide⟩), (⟨17,by decide⟩,⟨32,by decide⟩), (⟨25,by decide⟩,⟨33,by decide⟩), (⟨17,by decide⟩,⟨33,by decide⟩), (⟨18,by decide⟩,⟨33,by decide⟩), (⟨26,by decide⟩,⟨34,by decide⟩), (⟨18,by decide⟩,⟨34,by decide⟩), (⟨19,by decide⟩,⟨34,by decide⟩), (⟨27,by decide⟩,⟨35,by decide⟩), (⟨19,by decide⟩,⟨35,by decide⟩), (⟨20,by decide⟩,⟨35,by decide⟩), (⟨28,by decide⟩,⟨36,by decide⟩), (⟨20,by decide⟩,⟨36,by decide⟩), (⟨21,by decide⟩,⟨36,by decide⟩), (⟨29,by decide⟩,⟨37,by decide⟩), (⟨21,by decide⟩,⟨37,by decide⟩), (⟨22,by decide⟩,⟨37,by decide⟩), (⟨30,by decide⟩,⟨38,by decide⟩), (⟨22,by decide⟩,⟨38,by decide⟩), (⟨23,by decide⟩,⟨38,by decide⟩), (⟨31,by decide⟩,⟨39,by decide⟩), (⟨23,by decide⟩,⟨39,by decide⟩), (⟨16,by decide⟩,⟨39,by decide⟩), (⟨23,by decide⟩,⟨40,by decide⟩), (⟨16,by decide⟩,⟨40,by decide⟩), (⟨17,by decide⟩,⟨40,by decide⟩)]).getD k.val (0,0)

def rods (j : Fin 38) (k : Fin 43) : Fin 37 × Fin 37 :=
  (physicalVertex j (roleRods k).1,physicalVertex j (roleRods k).2)

def rodTable : Array (Array (Fin 37 × Fin 37)) :=
  Array.ofFn (fun j => Array.ofFn (rods j))

def roleNumerator (s : Fin 5) (k : Fin 43) : ℕ :=
  (weightTable.getD s.val #[]).getD k.val 0

def weightTotals : Array ℚ := Array.ofFn (fun s : Fin 5 =>
  ∑ k : Fin 43, (roleNumerator s k : ℚ))

def roleWeights (s : Fin 5) (k : Fin 43) : ℚ :=
  (roleNumerator s k : ℚ)/(weightTotals.getD s.val 0)

def numerator (j : Fin 38) (k : Fin 43) : ℕ := roleNumerator (template j) k
def weights (j : Fin 38) (k : Fin 43) : ℚ := roleWeights (template j) k

def rolePairTable : Array (Fin 16 × Fin 16) :=
  ((List.finRange 16).flatMap fun i =>
    ((List.finRange 16).filter (fun j => i < j)).map (fun j => (i,j))).toArray

def roleBoundaryPairs (k : Fin 120) : Fin 16 × Fin 16 :=
  rolePairTable.getD k.val (0,0)

def rolePairs (k : Fin 120) : Fin 41 × Fin 41 :=
  (⟨(roleBoundaryPairs k).1.val,by omega⟩,⟨(roleBoundaryPairs k).2.val,by omega⟩)

def roleResponse (s : Fin 5) (k : Fin 120) : ℚ :=
  ((roleResponses.getD s.val #[]).getD k.val 0 : ℚ)/10000000000000000

def roleCertificate (s : Fin 5) : DiskCovering.N21.Lower.Residual.Network.Certificate 41 43 where
  edges := roleRods
  weight := roleWeights s
  order := (List.finRange 41).reverse.filter (fun i => 16 ≤ i.val)
  lower := DiskCovering.N21.Lower.Residual.Network.edgeMatrix rolePairs (roleResponse s)

def pairTable : Array (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap fun i =>
    ((List.finRange 12).filter (fun j => i < j)).map (fun j => (i,j))).toArray

def pairs (k : Fin 66) : Fin 12 × Fin 12 := pairTable.getD k.val (0,0)

def mappedPairs (j : Fin 38) (k : Fin 120) : Fin 12 × Fin 12 :=
  (sourceAnchorIndex j (roleBoundaryPairs k).1,sourceAnchorIndex j (roleBoundaryPairs k).2)

def mappedMatrix (j : Fin 38) : DiskCovering.N21.Lower.Residual.Network.Mat 12 :=
  DiskCovering.N21.Lower.Residual.Network.edgeMatrix (mappedPairs j) (roleResponse (template j))

/-- This is one value, not a function rebuilding a cache at each lookup. -/
def responseTable : Array (Array ℚ) := Array.ofFn (fun j : Fin 38 =>
  Array.ofFn (fun k : Fin 66 => mappedMatrix j (pairs k).1 (pairs k).2))

def response (j : Fin 38) (k : Fin 66) : ℚ :=
  (responseTable.getD j.val #[]).getD k.val 0

def sinTable : Array Exact.Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 0 0,r.getD 1 0⟩)
def cosTable : Array Exact.Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 2 0,r.getD 3 0⟩)
def loCosTable : Array Exact.Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 4 0,r.getD 5 0⟩)
def hiCosTable : Array Exact.Interval.Bounds :=
  input.taylor.map (fun r => ⟨r.getD 6 0,r.getD 7 0⟩)
def curvatureTable : Array ℚ := input.taylor.map (fun r => r.getD 8 0)
def coefficientTable : Array (Array ℚ) := input.taylor.map (fun r => r.extract 9 12)

def flag (k : Fin 66) (i : Fin 12) : ℕ :=
  if (pairs k).1.val ≤ i.val ∧ i.val < (pairs k).2.val then 1 else 0

def distance (k : Fin 66) : ℕ := (pairs k).2.val-(pairs k).1.val

def term (k : Fin 66) : DiskCovering.N21.Lower.Residual.AngleTaylor.Term 12 where
  lowerTurn := (distance k : ℚ)*cap-slack
  upperTurn := (distance k : ℚ)*cap
  reference := (distance k : ℚ)/12
  sine := sinTable.getD (distance k-1) ⟨0,0⟩
  cosine := cosTable.getD (distance k-1) ⟨0,0⟩
  endpointLower := loCosTable.getD (distance k-1) ⟨0,0⟩
  endpointUpper := hiCosTable.getD (distance k-1) ⟨0,0⟩
  curvature := curvatureTable.getD (distance k-1) 0
  phase := fun i => slack*((distance k : ℚ)/12-(flag k i : ℚ))
  lower := fun i j => (coefficientTable.getD (distance k-1) #[]).getD
    (flag k i+flag k j) 0

def angles (j : Fin 38) : DiskCovering.N21.Lower.Residual.AngleEnergy.Data 12 12 66 where
  pairs := pairs
  weights := response j
  terms := term
  base := fun i => (i.val : ℚ)/12
  displacement := fun i h => slack*((i.val : ℚ)/12-if h.val < i.val then 1 else 0)
  target := U^2
  margin := 1/1000000

def actual (j : Fin 38) : Certificate 37 12 43 66 where
  rods := rods j
  weights := weights j
  order := (List.finRange 37).reverse.filter (fun i => 12 ≤ i.val)
  anchor := anchor
  angles := angles j

/-- Only the response-dependent arithmetic is repeated per original key.
The five original role networks and the shared Taylor domain have independent
actual check theorems, consumed by B12Sound.sound_distances. -/
def check (j : Fin 38) : Bool := DiskCovering.N21.Lower.Residual.AngleEnergy.checkCoefficients (angles j)

end DiskCovering.N21.Lower.Residual.B12Data
