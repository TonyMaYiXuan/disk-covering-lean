module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Zero.SchurCertified
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block000
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block001
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block002
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block003
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block004
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block005
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block006
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block007
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block008
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalDomainBoxBlocks.Block009
meta import DiskCovering.N29.Lower.B17.K10.Zero.SchurCertified

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes

def groups : List (List (DiskCovering.Exact.Certificate.CompactStream.Payload × Nat)) :=
  [FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block000.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block001.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block002.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block003.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block004.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block005.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block006.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block007.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block008.pages, FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block009.pages]

def pages := groups.flatten

theorem paid : ∀ p ∈ pages, Prices.Schur.completeBlock p.1 p.2 = true := by
  intro p mem
  rcases List.mem_flatten.mp mem with ⟨grp, hgrp, atGroup⟩
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hgrp
  rcases hgrp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block000.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block001.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block002.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block003.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block004.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block005.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block006.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block007.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block008.paid p atGroup
  · exact FinalDomainBoxBlocks.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes.Block009.paid p atGroup

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.DomainBoxes

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (original)

def reentry : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨3841, r"0^8S*00AC:1q1?EGztg;0A)iXiwJas!abIL6Z2kqn](VAKqAet,#w&E[2aoVAOP_lW.U:ARN9oZJFtLd@C_%ss3+tCG3Y:wFb#E0%P=cy71bdDW&@lK7103tCw4U$#0E~@pNJ;t*$61mfS!mIzeEvSTLC&;0c(&Lvs47:(E+MpKr)~dN9F?R52OLKn1KZl]D406sDYm34e13N7?siT)PZTl?e5&KG]=/*$tU6k0USa01u4(us/yCe3S-vL2WR-M?AnnY=&TG79*7Gk;+ftIJ@pDff5,R0FTa1#.@q~ay!YTg764W6A_Z.=3nT/3A0F[.N5,fln6+6+;$^&Mr5CC?;o/N?1yq2c!~yNZg,;33mdOBtXMUK#0RhS)7HUe9D_,EcA)+,8X)c:FXp5@/XivlpAPGz.NI;S3y)XoMS5fhR5tha#O(2S,L/dS0,@]?cw4m1iWe[r;RaBtTLh@mbXvLn$J[GLKKn^D]7o,dn7b~@90&dpbP9Psd64V9,wMEBePtX).qeu$qy?,c1G/Mg.A#.W3mr#Ngp0=D^-s(?%0g55w:JX%H$P.@+aRFni6o4A,KnCIqDjU$A4jjY*xIp2/aDb.1ZbDr8sbk@4;mr+[e=Z9KqE_f0O+cQK2EHl/lQKFGeL]MaKAFK*!&53qUu:uolIn=sP&j,cK;sMU0TjpM&9G:*ENZB-xIj(F]:$s2A_O:*yHZJ7Gkn^QE)2#XA+bmXT*4L()ZP-=xqT&[xbQe5[:ig~*2kd(z[.t.[GAa5Vsv1U;jZ4MWddRhNFWnpnkL2#$nJ$oA/h,G8z#9x2!UOj$xZgxr($?1!UWDDu4yop:Kpn?zSu]q!a*,Ksf1ze)FJ^^c$xVnG.k,f;JyI!7Td6d$JivHTcAA%L(+%:IwS$qJ6)#_fTNugZEUrGX+yM#IVOQxP9,9!ponFXA^R1f*#wm*UE4[9%YHdM9gz%!CJFd~IwYdYAOd=^$9F2LB)Ei^LXmX]P%4]aqMo#wL+V6A4etPf$RV[iB_5NtK]aF^QPKpuy6apJqC8YbG=%hKsIxel:G9fY&J2vol2Dw=KQz&o#P)EJNe0_;p6KDA3hANQMtPl0d+v+5G@Vm/;I8wRF)%(.$*65yK3y7M@^oN7#?$,2g6b2IeISsHn^(,ouWz&vX9ng.,ivOBi.$(KR?!o.Zr1]0eL?Gaw=qdjS*9U2&k2xDDwj+Q1WNDL+i7Y_NQ9m2W)Lp4?hcfO.W:S1-QHnS@@#r7LIqX;aDnxjlu0@,J&r-if*,a!WL4Kheqr5m!~m:.mLx$bw:[onm@%ZT4O/TXtaiI$!az6csE%z@gssE;BiBmUQYLdE/!w0NKvBd6Nn!%=d2W(FEJ~.ELn#C&X5v.Pa3Hy25]k1hPt1(0#]?7@V5y*#hc%Yg!63?pJi.~IM3RVaCXTLv:;G4/gP1_36r8(i7m1Rv8OosnxF%q,qAaxKI@D5JN]C9)NaNf;ch:8m3mbI8mWV!4-uv&N0%]^wn0-d*TnKVJXo=^tF5iR)d:)etfPvfClOz(4)Wjohd@2M)fJpj?L.@E;Q/)P.YAl%$mg*gAZ_bEL61.]$;jh=DC&1!jOwkECPTD^,)Wi;25xJ%kB=ni%geNGJNkk:C(HhD?LRyH8Tr2@9Q!Vtu#s-IXW+GQ*,anggwIXr^R^E2oGz[dI&t8wEx+JkknVVq,O1OYU@Pi1Zy6%yQE,_BRRXBaa[eI6!BKUDnWFRwk2ySgC48jI:P!]/jXrUdzWRpYzp3yv7DXU^MEj&n83Hia(OYRx+r)SHeZkU-@I-s0cB)ysbO8fe;g?G]91LnTfwM%i=E_P!qu1TxAX7Y*_]JJP$3%S&5/=_cZnUdzC@?#%A)xh^^ju^ZVd/NXozs3tdb0yrpcSUnaS2hjy(%lcv.kKH!W6nwMx6OIl[^CIr+MlFsW!MV!#dO_+Gbt4pk$LB1jK1=Gg,h+En#5A5Hek6lGb(57/_]z:OpnsrXfGr5mfeCv.GvLb%nVd1k$i#E)/iWsATr[54U:x$/+SVC%Y1pUX,G:V=^Na.5.nt-R_yc&[q=g-IAlTS5ir];+vkX#CztLMCk9NyW~/#D3GH3V8Vh#5CPfi0Se?Aa:8(%Gf!fXlREVin[hjqFtFFNADB=TSVHSELR@N~r/@CRx*bG:jkc)]5ivoWzjz_)=pGwCI6vYy4wi+T4:;KCGOu@(mvqWpIp$Xb6qakw29-;M!Gs(b50+,]V33.K(1qkxhsGseV(s%?31/u@hBu)a07osK:1p=yN+o4_.e,GN=4=cj&;!8s[SNOLlo^OC%6904CeX-%8z4?Ur6n!D*%D)wU?B-CeJMvj~zUxSOrJxVGeaqD!L,(&*:OXbx@Sd1W%*wya,,E*~r@jgK#(HDi=5A/*.zRqc59mKVRrd#~f%L[n4e,8X+Go)pEAZZ.?asUhUY7L*9,jS=^Jp0rcBw5X=Wy/1)-H]Dd=_nx&,UO.J^*%m[B&V=,jCee*XsBef16!;@bxq$eQooDm$E%2Gv5sSUa&tcuKr]9t=3tzh4xcD-q=-*&%WaN[-g!AALjI#YExI_UrZ^_#p%(S66Zjn@fX6rHsC2R#X4L?8-!_J2eNVTBvg@WnuzJ%g.#xJp@!v-n+PuXhA5)V61aJUJAwP@nM8V=PV,DAFhJ_m+$fOySDZ)!0G=/zAI1,bW2Z$zni(~s0,9HeE[.y4D$Pk)n,LSLowLV;AUj_/gcbT:g+&FZ6~cZ:yafD!dT1BEw0eAYg~S__PZr2W)k1=m(We48I!I4e[5xLi(FKYV9^Z]VoXN!*lSv$mtRIUoS_Pkw5z_!t4N(9W@*trmc9=YRq!5%)l7kTR3!yl,5_9#KTd0CfcS/LXklhZ)k/z#roXNnROqtT);yH=sq2WSqf~EfciZFhVN.#R[mO&$+DAddh9S%m%hKYGygj3wX?5yjmak-KLF;VosCK~=tk^GU[xZDlQlaUbQ$=t3%qQpCFwm_N#FttLcjwJTtHj*M3DN#6EIaQ;zgY&]B-Hk+I]3Y2$CfG!F(g52jOCpGPv49/85nfv_y9m,)qSY3E?u-_:5~gGT?2x3dFp2enrV0L~51:?BA-v),zzXPBq~c?$QWxqlKn9SpARlO$AK;Xxi#(K0@W%_&5mKV6X#FXVMaax17TXeERWwM5fE~g[7eu_oSR#9Tb$ITLJDsKxT[R7GO01GP4Zgs]nTBVcib:xePq:Vu+(jaY+VjPa?S$MDg,/ss!&,1+FM-uagR(a$MS+PF$_K2]b+=9UXqp*GDOYa0+M#QD5yx:/,N3JPO2^iYXS_RHMy]Q@0qds5)[14w(7pmd*WW-jUuIr1mc+!6LVP838qzD9$Vmc,a;s4gX5s]0Ild%d$,@sF[b6,@7TadFK8XO)nf%C12rL$0BYkp4&H)4(:MTSt*[(TMjPwo6(h.63s5J=)k*VR.QCPXXq9!NtlY~R%f_xR1Xzd-G5P!Qn*,(HTWs.KGHQz8~rT55*ae7^%yyB+[f;@w1wYNbvn66tF6bpgh,9x9&QaL^(mkp&qxi0(EUGoj4I#[&98f$Pc@]Vf!P5VKebhRiwu5fN=+(&a::S%R$f%rsSdM/rK6[*lFh7BNW8,o7QrrV~5ft].i:!%BD4S+-WRdKM;*t86A7/Rrb,IeDMuCoo2vD3jVAO!yu5YZT@63nv+C[57mghDTyR&ZFY+DQW:L@n-_tH4M#obE[kj6sRSs:BHFZ:gz00wPsKQ!%dVl2eMRTSQ6dQB^rUN(za@Cmn8p17Q,]"⟩
attribute [irreducible] reentry

theorem reentry_paid : Prices.Schur.completeBlock reentry 20 = true := by native_decide

def firstPages := Prices.Schur.bank ++ [(reentry, 20)]
def allPages := firstPages ++ DomainBoxes.pages

theorem allPages_paid : ∀ p ∈ allPages, Prices.Schur.completeBlock p.1 p.2 = true := by
  intro p mem
  rcases List.mem_append.mp mem with first | later
  · rcases List.mem_append.mp first with original | tail
    · exact Prices.Schur.bank_checked p original
    · simp only [List.mem_singleton] at tail; rw [tail]; exact reentry_paid
  · exact DomainBoxes.paid p later

end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates
