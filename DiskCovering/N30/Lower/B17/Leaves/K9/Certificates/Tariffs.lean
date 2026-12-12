module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT0
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨557, r"2;0^:,UI_#+zQeP2L#px3knGcL/p_RP,H;Qg#cCsYybfGEiIjPKk%kSJOgw9P[ZP*4H(2%%;&8qBJEb%IOA$GNlFVCAWvYgZmX4Bm2iN4uh0jrA3z!U37DjS[5CC8vCbbMj/];thzqc:LN!w^A:zh0uy@WLqqHoCF=o;vg#jNT0bv:u6tQj.)G)y!%OEgASdFUMW-e3ZvKos~I]u1LK0/LF/%j-y+$_,H(%sF@rBJVNO9tkw;fTyluhEhpOs2IJ*^kB$h#l;l#jPp0vqp(^?Cdf][Wvy5vb8X6bm3g+LzU9(4nCWsj#Lj8PRR~hbE1D6[2a-,FdsFo=jIy)9AV29O1AZSM&wwA$CZ3+0aq9jQ.1zIss)Y]P%1T5eMG87s8vRQ$?[VvALAn!2/jp*u+9j03s^a+V_M7joKuFJ1#C?lBwz:0wml.&0[fCLDPpoOQURWN-HLnOi7.,?fLUOpQnH~(ShC5MWU.1%eT@*5QJ?3frDe+Heeni,QD7hu2ij@fzI3M[DtHhGO8?JhHqm?vi:sq*wt;:m$Rg6A^8w~hrmmf.sO]&p!0zz/[;iShy4R%tT^xkg:Oek81,wkFV26x%agi,e9RbuAa./t.M&Mb7gw+6UN~d0uPO529ego-nDmefFsy78wqLd?eAmVH#I4FWdMg_(qAfiM*P9tJW!z3c&CxYrPGAKfHV$Lr?B;8balrw@j!vHG6fF2p]-tY41;od)ed&zT4m6z,Q;;b4@gc,yF&Q?l2FTSZzib4beovhhiUy=SMl&_Z]M7$!=u1MQb;O3z~0vlSEeY[BKOI5DfwbL%-LTcpY(&N#;RD1oyU1Y+2E/2%EXzk=;U&P9&WN$~Lzz3ujct,eX[py/lAK_-;d^QF]s/-asRH_tfy,.NYI1c~-?lfs1D9a2mElAZ35!.P6QxbtahKRa@X_9A1.6*]Y1CA%hGb1[SC;x]mgA@eO.b*/MFy0QRj(F*hx)yTe=K^kd%(9iDcv~xlRA]8e&JM7Rqs$![b~]Lo+ijxR,H,9iLwOJqxm&LsL:wD?pwRr4twqLk*?QpvG?h_k7KvwtR7u*~DE+ST66$rHZH/3w:sYwp4Esu^f)53an2wB&B7O[G04c"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨169, r"00C1&0RRE12nYxQLo)~n0ssI2+J?un3/$Qyh/3p.O+XV4fEXAAC@scl5H_~JSOb1=Ltq;lF%X~vK!DsJ4)CG;gaD6V3=6P"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 0

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT0
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT1
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨533, r"2;0^:%mxIN(gnf/(gey11q9Fp3knGbL/p_RKx9HAg#cFv0]]R%G(xIQRy0G=,AW=5of=D63cXeVa^T3Z?-[#dtrhktLa^kDSjxv%zkvH4Rd9#?03NEe0~8VQP,6fu]5rx6B2FwqVWX61XemQ%)B:nN?&7B,IFE:UcyOYMDdPA6.TRrg-tC-xc*i(m*lk1PTC-QG&1JS$MY:ulR:q5E5kU!LzeS^1eR-.Azsj19H*O8Rg-J?_QGp-UrMEVZl~G15G+WUv]Q^lO]!=_:%9@n923Cg64[=VPA;ne~2h&l_NsfvPq4.gK1S9pZizt+kARHI$._*d+V:mOS(w1DVP~r;IQL;cPX-!P$)mVaht5FZC)l(/ZGU5EHoDdP:=lO[9?+BB(MMW3_Fi_NV1$b4(L.AI7I^4i-A-l3v7SVtiFcqOzz)FBG1TaX1P(UlfK&s*=3ae9Xxp/5H77K,.JCM1I)=qPIjxj:f:Ng6-8$)qL*NDv8=mLD8o1&p!f/0mD-ufN&T(uf4tCM@&];;4GKWHf47gr?(a%b8/b).Y)!vXd=[]tvpZk&FwlmQ6+jfe&5=z4*sQD@)CD=XzS0yY(ozytcD?U5w&I-iv$?!lh3omC1UgcH$.Z%06XtZqjH2Ox5XID.fZ0r,Pd/&gyk2$+uuor)Nw5$2#b2e?wkLYgO@HbU;u73f0_=z=!#8c:0cqFfl?0H1+G0H1+G5.-Ow;yHSaj~PZWDi~VcCy]kkWtAZuNyZkp3F2K]Wq+wKJjRQ1@99I[Uap#6qI,ADw,(CXqib^s=%2%/LEkalvD^?*KVR+ognqWRxfFT-aikuxHc;P_BZM,8QcD?%sK?RAt7z.v?$EugxYew#KIB(2Tx#V+6;dy-V_[7KW+o!k1x#TACV@_i+o4]P3]bfxVvnHeXi0:8ML1LhfNmq#(gfH=bSJ.EMiwJNB!U([(*WLL;c$GNTFY*1wRYUyYb_^sC;bp)eNIaLFx8c+0uc=ZfMf9J#mrenI^DX3Dxo8QilDFz=D+SF8ZClDegj^F-a$(0w,qwh-tsrUrOy1wx;_637!SSU,wYktt+VZM0A"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS08:K-H30wsXL?qS04lX4W&nVhn~(~S0^EffKiCb3MgYSDkOB+;0%"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 1

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT1
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT2
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨400, r"2;0^:%mD+C2;z!R4h#zlLli@3X9r+p06b*;h.G*t?PFhTf8op+Zd;oa5vQBOC_6VUuSTsK[uuDWkOO_q5lF!$H%9oXk:BHS=khQp4CEfDDUUa#0=@@p/Z[pdx;YTN;5[3+(-=+Vgmki*iCI7.CSVuLYza9l*mr^W1cnhaE+pd_N^MyGqM))Zpr^WKYCvozZZVuk17IKAW=ef]r9j=8!#oi-K0he*Uu.V5gf01cVmjc/xytb[3y4R=&,r%E/~X:P=nzV)*7ekdT_fCE@0PW&Q;sOW%pdYM0EB+DadI!A2DVlXg*GAV$Z_38d(n,;2BI4D$ZJ8Y1Aig.dNl_uM[PiQ.ec)(QJankG9*FC2E?DOI!Q(@.T#o9q*6+8l%W&yNna[;5~x%QM6jBaN^[.*mvXRK,W(LP4w!rccFJ+zg[38zX,,-_P*W9!)0D+g,j40;U2ZX-sq@qXF%sSz-JPk47#Pu@=?Q^[CDeoq7dBlNxCqzdj+tx3:B7H0cw=85u)3-[IeL+B1N6-ws+U7n#XL&yOWBy^xsD#B-Q)kwOqqu.;FPVAVb49[4xj/5*!qJnca6+92+!UlklrJBaSh%##Z_*9u&R(aV?_IC5I8a0d2lBOA2!)aixWeN907bxjI=-#N4VxBNwG305RxuLAY?2XP)cDokCd]IW5j:M1bmK/$[6_kt&,aTHCu97x23sL10_&xk&EUXiwlU0J@LEO25f[G*,hgH!3a%?UF.iA%IPEnbT,3cV^cgA@Y%pEzwXZ[(SGb5*H3cu)odoZoq9/rqSgcY7P.(JWd8McuzhaY07$"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS05miQBLV-bO[fFy0Ks;wQ(!ttDWC%a01h$"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 2

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT2
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT3
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨400, r"2;0^:!T^%22nGZM3/0YgAyifmSO#Eq5B,k@3-+NiE]61Y+KWlIGy9u,t.6qs2DvrS5&TQn4An$HBlFf9dQWk3Q1J&eUt(0tcp.KUxO)eXVrETgyt$aec~C3[(pE=]B]ZH93sH9@BY+ptQ3-t9mXeZ!Z7RfAEyD[o+~50ubM;4E?]4xE?gfTHJr85xEI.kL4.xyF829.5%1A,z/2%~c=UO;;12xeChFoZ8X)Pu4!-H95O?JIs2;dAy0Zb/:Uba+DF1)FL5cT2f.o7*n^La_BAs=CtF~+(-fqZf1qxu_Qr@CH]UZ6D*AOO$gMAc=GN,+,~Hq&x%#%QN!SlAlkTg$UeO;g7#6T-S9oJ[!E.d09#p*1IDvQkV5q-#(n&#BWe6rze#fp[~~+x/@]&LPG,+#JE[B]?mxmjmMCj3M&c2bP2OmT7_G][6$#AYLFApza49]lvwLF[z&pCGN*L@CwgVRoU~K$ryw9?)Ub!+ond(y9K[?o[fE^@Hv*5]^E#lr9NkXLvNjVwT-+)CgL]%++:T~vuT=vc)_s:L$F&&G/az)(HO#!HgX3H^2E;$X7Aeq?rC&dDnyV1K;-#Pl.#f~Ssx[tZbV7RCiYwU!md+]@]WqqV_3ZOq+qr/$#E^tMrL+Oq0Yt]4=I-Zc[abu(QAf[w^;GB@nPh7XL2w:cZWJ:91b45a2?5F6g%.^$4hzg;~fq+$n,-yCCO3Yem#.&H~UGR,b.On:X#r3e.4X]w]&qF4Wwh(1zqR("⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS05dZOBLe?cHwvWy#~uM54Fdod"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 3

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT3
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT4
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨533, r"2;0^:@yGi!2;z%T4,5+mLKIaLXa-bG2k]30JQsif-~eup[uc^yD_^P0)]MENft4EA?SE,1]$=EggIya[vW/E(lVy=0wGDV^17Lp1&tJrFV^jba%lY0RbmCxMNN@[F]Ff9]q!xZ-B1gFFQ3?RGzLnAvz%r#IQNRotJCVYV75RsxdI#FQ*mwu=2Y[3SeaCQgxq1iG3^wfhd4)?.KSN$V6:_r7@YY^BPMCq9#Ds2x+C3g(gkU[*ew6J,arr^-y2osb@V&4V(M80U$ziyR@F_ql;#l23C[ZGsBmxrq#D6Ylh3-cQ%t;zVvm4ORvCja1n3UAcDr*DgH94sbkJP572!JQ_:NR.#1ITg]6)*;zE[@Y0P)Ru?niOIxPAP/&asE09l2Ad&2C#]fOA&4[BtQ;,N/V?Mfsi6P2m2g&U@WW@bYXLW5Y/-K*m()a0e9+$,)F#Lk#QWf1Ye&S/^+4A!$f[r;3uyxp:(:7di^7LZlyJ$FhE8yzytadMmGbTOYBh_:7kGafol/[?sbjN6Ja,oFec1#t$-t($CoitO[15/]W=vmO[3d/%_i*sn05pCI04iSaOX#Enq%_HIi]rNQi*X]hmoQ.FDJzaQcXz,n7I~0u_3C@&S(Sp5-BHnuy:/Ge1W6;+gzYla$LJy4[_sF)r?;LB;JQRPXKdM)J&AY:@[GHG)Kn[N!%X]a?zN]?b7g0t;+I7GAF:]$ACYY?s]goguc!(-TMqr&NfESGE*EEXU+kSIMJsRlW1egaKW_6hV;MHb(?5uWQXpfZ/0muAJT6@gm6QXKSA,1=#Qb1(qLO(K53K@=x-fQE]EVeM2Q(4u$2-/5hH^%uvW:=/(LrhdE=CEk&y$iW0o9L#SY?85AAqs=elC+CHpVPrMSqyaWl9ixw8&nAur%]=?N$W3*%n$jS0][Fmrl$Yu]cGn(;[Mj^JD[K9BbZN4EcD.Bpmyn2?0Ic_cebe/1],,uaLKDZwAq"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS07F9uBLV-bBE3%l2m%$UgkT5::A3);0Kh-PWb6jQq5v:ppbumK01"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 4

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT4
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT5
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨400, r"2;0^:/m7(e2;z!R4,5+mLKH;6Xa]hI2l0-pegl92YH.jH55xe!WiAsEkZet9!ehe*BUu^ju;:uD0B[ay;E@hm#6n:K4Ux7fB)gE:T@Wz+xpQlUl+PYAv2HKN;,z2rS1tvD+Es^TM8c6$NhK=B(o9qe1gMe]kC7fE/&v$(N7TPXejiA0lyn_TAHn.]Y6n5:AQS$S6S1G*(+]qGwA-@v]_1qt1=r?pPvU!G/OAC_55xFBc4I6M3&ekH.gX9K$Gy:hzVrdE1(=v;7GMkRF^rrz#8tTSkL*;,kl5f5SaC1WO2K)UGvjD%!26~WYBNciFR4vTk?pb/K@Nrxx=_FlzJ/gsn)+9&$2#DLOmT)b5yDDEBn2p@P^6WWmXm?Zn45rK-0x!Z1+1wPhyfQZA:dcX)(PP+#x,~cL!KU.51vjQ10FlF7XM~4tr-*NW^(,RA?!4YJ2D@Zyhre7Pe_YieVqj?Z*d#0lpsSePy+n%lQ)2l*L3%Z:_wzTZy*ql(7KpoPquLdJx56JF&%m9js^@R[8T.]Nf+M+:Nl~z#dF^hQdbBx:93W8#-yf+LQF~J*W7cGA-l8pWC-,nk[@Xs5c6Ej1jqvYh*/pTeJ(IYr4?!fI4%WvUc&nqBV.tZY-Fe-hg5EdZpScf#A!zCM-LPk]qg[Y=!-_/M=2D/xE/N8$I6%ylSfE(]5QFQo[8Smc.@!VU%^mI5%mj!hSB-B%4@*@+T@~vXb&,lo&di]EoI-XXJ(J:1swzO"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS07N7QBmw]c44p:+D,!=(:bVF9OaUSQ05mfW2+#%k"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 5

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT5
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT6
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨255, r"0RdA(2Ll2B3/0Yg6ju_v1pszJ]yzXvsBi!Q[3&l%KuINlC(,:MQ%umxk]Sat%tT+=!Zmrb[w,a1VVe_7O@*z/yne?kqj8-wryQJX63BJ~8;psFEF_o5NXgkU!IzTCQ7WZOEJ/x_@;eQzd8997a+Fcb*p6&/qr:?Z)2p1/)X$Q9KqB#xJ[D5ZATa~dfJOF$U!,N/2%.a)!np~$yo&TmH+~!v:N~,y2fzpkqwH[He4qW(gaP]Zfck*+A0AG%!N&pcZd*-=S);1o*9YY:?HrK-P.:izIjc/v,lnoOhp-@C-RiVSy*EdIuv.+*ypxu~A$21pqPSm6Wk]kG%CTH4mEx9FF2#ViP:dm%nG-fG9qFYQ(GYlp&3.kp.[p5b,C@Y3zz_J0(T$l^KtLk.=F!I/8,hwBX]bx51#%B?ukMdH4;uK+g#EGZ/lVT;1^tXQ"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&2LS+82L_fS00cw@Bmn:b3Ef8kNC3eThyn_&K9Czg76ksFr~!_x04"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 6

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT6
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT7
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨382, r"0RdA(2nPcG3/0YgBSR7n1?]$I]4oGm:Kp(7[Ef_Fmo1;H)n/;EyH(.=s/P,&RVwLMhw7]~m!s(4U:gdRL9ZIYf7VS=P9WpW!vrz^DMFenm;_c5--t&9002MfSQQ~pn5h6Cix]N_p$dSn$fb%1[rxw)CqMuhBqSmp&;xW*Sc.8ZsAWrsmLL%RVFMQnqvJ$aAQ1m9%T7[,r7no=V[,*4O-DA1]e5gJoh?+35AQqIiFVXJ.H0[lf3nwyetm/xI*@XXaq5?/Wml[2s;_7g022An)l#a&kyV1HkI3^6/oF&7sN=Z_w35&c&b$kn3,,Kg6j6#Fsvf~i0hAYk7/c$Af)%lcF:Dy^7D0d)WEZhZp^Tg=5,Ya4lyIv80XGrLx=%z*z#L.~e~e:=atuQ:ymH52wLK8wj+HK=SzjGxjjdrT@P2u94(Rcv.N~.tVY/YjEs!=vIZNBFrWGqI5^[A#=ybL~,VYo*I/stV4O-B,;AY[FJXizsRr.A+ky9&t:Qz%JNUC(BRZ?wZVDrPRlzO%g&.se:TD/W-yeqb_I/qLzf(TIyJR:;h1~@9rLz!ZtBtpO^=H4]@mX.A^F2deB-Ju:/jN$o27Qu]r2ovFQ:lP7@3qwG%BG^^]g3!btg3:yRheUe?4ya]!BDgq.7fQ:P$!gVc9Rb=*#]^*L#^6ZNJ[wJSi-heFLaHH6MMR*VcfZ7=1.suGPPx1FKb@Vf07M]"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨85, r"00C1&0s#P32L_fS07NqfA@D*bYK:0,UI7H:SAf~41O6N"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 7

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT7
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT8
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨122, r"0RdA(2;qjt4,5+mGZa/7Mg-(703VM4fU*t%2Gp&Sz^]io53ukse(_E:2B8_4$ZJ8Y0PonkuSTB[AGrTP?&BkoZ1fyBaZD/Z0,90?UU&g==[;Zfr4XhRicwD~6]5OSC#5K(Rm(wFsFbp:C;zCdQS3Zv&lIr!x_f7=gjZR9sDMTFISiH=e*8pz%pD/E+eERr2QG!^CBz7c@(6z:ZeLvX0l"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&1qA:Z1qB5K001Hd5C8xGI/f#"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 8

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT8
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT9
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨243, r"0RdA(2Ll1~3knGcL@[)12LOaIKgEDnkZ/G1lDuT22oIv1MFUS&6l+nmvBt;8037/d@ITF9+irs2qBtJg=UKa5yy+0^af&)7-($hsWVDf!iRmyVmD0:g/:-sh%1OurtN-NIb1B9I*Vej-.X._Q!S!4i-Dc[?RH8IS#fp^LP06WJ1HvHYM?AIcq_j,f3/WfGZhZTN[RDG=*zFZ!9^V84m7)I9]l^7O4,fAcEyo_rfcr@V58?ifVAEq.R_Ek@06F#@YhkBECf,lPTogGsS$HeAw4M[lQDZKo=^anRMEIN)3XxGI6!Mx:0DUZ;Qp!n4wUt7SRV&4CI7doh/$4Vv7osSHj^/)f8aQnNI&vQ5AN^Cap~1ugZxlo[!(%a#5bIa*jzHp%at0&gzt~3.2ajE@04c"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&1pxpV1qB5K00Tq;5CQ,I@]YNlLSPPrhydt,00"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 9

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT9
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT10
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨243, r"0RdA(2Ll1~3/0Yg6ju=s1prku9zSqaSqA@BN9W9x!DAOx!d@kFYvKHc2DKWP!^P$L0Eh/Z?dG[DLxLWo9ixF9CuMN7Q-Jbkl9PgLGAG3dhEj=20HPFfQBNo(=?(*3MTDo4NwG&Ol2SNLjXXb.qRLg_lCt$;0E@HM7OWvriivuniM.Dm*lx]z[=w?0S1:K!wVUfM1bj!$UFJ0axCb73-6NTOR7da3g~Nj;M*w(VG,/[9riPdrV#Dc;6g0Tg=gq/-rM6q-f8+KX2q9k_&:1smX^E$u4%Sr9mxCO7Ek!u9&dLc]x=1q0oavkc9.c96fPEvve.Aaa6[mkLs_2=T!p)@Q0xu0ES~FEdsFw.ln~Zt5g;ItjJG?6kR]*Q:1)OU!I8+DDvynmn,aJ[-=nPMs0B"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&1pxpV1qB5K00T1x6951J?x;w*3hH4"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 10

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT10
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT11
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨243, r"2;0^:=&N(!2;hWJ4h#zlG9y.KRR&O00N9IgD47NT(2syux:]n)k3Cq5QWYW1b;Gfwua#!3KEGB1/zuEddXLEVlF(cT5TXPY3J9HwmI-WP2aO46#K/y,Oa%N+dH@7U5CQ699KmuBMqVM4hJ1bEAR=G5=8QA=G@%=i1uT.U]_?*hf21G~m(CC&8C#G=gL!I*A-)=jok&MrUh/Y&mmV%41#lmZlkSQDuETBL5db@s5Rd8&w@MuLjyYCJ0d_F;e7OVwRl2Ly-a4iUavxl(s:DDI-pkO=9dW,K&mNJ[-Gqg/00*XtOT=5H+)adpeB4X~CSq6sUME6sqEaTJCc/m&fGh%*q8cPZB7z1ZXf.9kmL#tT.&ldZ5dR!Qdb[9RN+s6?L^m/-u;lcODaOi4Qgp2y&3ZDoNL,Y,s9(T,/iV0/T-^(p01"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&1pxpV1qB5K00Tq;5CQ,IaG%2fdY_%F0CXUL01"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 11

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT11
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT12
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨243, r"0RdA(2nGT33/0YgBSaJr2LN;4]6hdnk#GP2AFMQ0xz(Vda-p[FatgpzrRrYnE.JAsZmRWP?_;/IT[J[iRamQaa6JmJW1/=B7,P6NJ[=2.aXuAM67ee(0P_$%1I=(9!8H.~67fG1ITB$sF+3Ep6p;Hd7!Y9[F%KW3-M0I]gjkZi50*u&=el$(j.?7REzj-4TCRhFTJKsLZ[7%2Ll[.E3^I-B[TIWa0C=jgQJEQ]R%8JAd0I,pbOX#v/tjz;/u/%aT&fwa)om+1.~@Krvrqs,2zs^V%Zdoy!X]F_d&iu15NwBdBGe-CA*0;okRbvbBa$v,BZ4*~?k4!K-v67DE.%PO.Y2.kN1EV+aE2UY(9kbL/sb:tIt_BXN8[x$XTsQVDNM0_*m9M:YdF!bj4RJ16~uJv$Poy9*@wy,Yf6@R30$3*4@NXEfB-^hKFw?B1Z^"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&1pxpV1qB5K00SchAOZjY8eGQ!0f0Oc"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 12

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT12
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT13
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨485, r"2;0^:,~$8Y@ynK;3JC_b4h-+oLn1?HMg~w,0dR!;31ln)$V/-vY%S$r6]4(#*-XpFF0?@IZiT^!l~gVbsTD,2kr8zosYOt#nDA9r*ieB88*dvVyY0knP$J@YKAI)sfL~Am$q0CWK%=)EiqNKupNmkEZH.Wd86jI9S]dPs4Z&y?z!!PGkTXJR28=Im]ETy^zvLhg672@$R*TjlDa)Y5DDNSPj~%J](]Orp1mo4o=]!@0d;a~L582]8A68ng#*_~@vBV^rO0QQYpf0pk)gYf#i)gyRyd_97Ppp,Qb;UE:1p56Em1C-GAVPjU2swg60&FdVb6N_NAjfY*i%@Ntv.uLvqxHYd06vl-CK8b_7bg*cM9fQo0eu)&V@,rC^F+0SX[;_@8T2yn-th.9p#X:BSb!t)et05Y:xhdLg&p$F+Hnpzk5X~]!k&6U=iBz)=dEi?Cx]]NQ1rY/[T%%+(3i0ppj=)bx;NE!r&Sn$i;SRFTfu0yl~)V4t0h-eH]=Mn+Nh8K+Bex%7lPVm7@IPVQWqh3cma38B02$mDPo8r1LuO6flw0A62U(c925~n5fT!i6aj4%MiSvp0uDRdjRvpa=XEpbqB5*y0w4Sc]uhdb:LOm;5hjxLJ-I!E.A8EBl%wygbo1?W0_I23pz^=~czjHGuN$f29v=Wq/^&iUR.~p&Qj(h&X,ukPGW9em=oyK37sk0@vCvPnF346&XaF1X:#IpuN^:q(;zc6o7~G4tQZlCt*gYZ%!rD4Q%7:F,ZGsM@8c_!_D,(gz/mB!kB7?]ZA).UKp.+T1[1ZlKbHhQa8EP;z3VaO#LIDrvB;iZUv-:J?W)i;J!-O6L&Wp!g/lndejL$Biv=m8lAYS$zaDY9si_nB30A"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&0s#OS1qB5K074[MAOipZy,AM%0S~GS0DBpP01"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 13

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT13
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT14
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨364, r"2;0^:vH/3=2;z!R4GaqkQWQoOSO#E+2l0-pat-6hCHRJ@4;c4Otu+y=qzl#tTN-ej$Fn+Poylx/LTfY9HEF8Nt^DHn8hF)aYW#CscI%*B1;n!f-?bb,1pu&/fL]qIDrDq.RSS7Ipp;:nO(bPFTmt!,r8xdvOCfbHb_oEQ0q@DWj_#WJJhvWF5de8YL-=e~Ao,8Pj)%m5tGT0(uYlp#Qcu0YRs8OXK4auKg-6Ww-rgjRSY(6&$3!AuMw*oOy*g:5q)jwHbB]F.7Dr=z$v&Cg8vxd(CF~Pn4SsAQ(:7VHy#=KNS&cdPqm~ky1;S[_!cU1HEVdJ(u=fu;-&MsIe1x155=Ij[C8Zde*12ITXA1RK@_N1x0]sTBU5@7!WIYld0T1m,6Cc+ijwAj/czl3m1.fuCIJYXe$Ep!Yqvkk-(M#q&[f=*j:Er;71tbp,8u-@)Y,:YQjc7o.p*7j6hlqRAJE7p1XwpWY:9bB6fJHtf?HQ2D-$Oo25%7E*f]1W:#Au.DNjVN86B0s7CZxQXN/dOgv6A9gbs;nq-%Uzbug*yalwU!=Jtkz(lc3fA.IGX$j~YjsL,[?I!S-xN@:a@[:~g875AgK2dvECUGju^RA2Gr&j9(%3R+0Rc"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&0s#OS1qB5K05dWLGXnqsQXIhm7Jv.G093"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 14

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT14
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT15
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨364, r"0RdA(2;zr04GaqkA~O-W1?]J5@%Q%gvJ3zKN9x9AuMK7hOsSPvRYIy&00Ca7?-ar!@Q!HLbEp6URZXh3sg+KuDyk3.RtlF=wU_QKT@vVi)C?Ve@@GXHTIi;;-a_zHFsq563fRAioeEH^sEP@G2.VLop=/w*c(98Y35b&lj^sSn::79hT#iPMMGk6;0Uy9hd=JKZ9EgutP;UiGTp8!]KDId9aWKBZL*f0~tGXZ$NaB5dD*F)oeiC!Xc:Pm-uo,#)C7Yoi=%;1H=o*kMT&dIm9l+,mpa2WpK&vIuRcfl03gAAh)l-Ydw(H,j+@~#mp]&146M-VzOBC?OVI:k@6QME=XB1&IQ7aTN7BNW?HWX1oK]ORn6hUwn7!WZDkq!^NBSEV2Fyq+xfaYN32:-$B.X,X+21I$IB*s4h26?/KsSY$(MX#)nSbr+qZi)lZICx*hzIr__^C=1UkJUOSLCv5CfFGqB/~lwmtFd3_6Yo[dRpzf[h.EzB9V4;5=fRp+DuPssMJg:(l^~:Rq;GokUZsYkfnJr^iuf5duVVAAfCuaNhL1&s(259vT;Oh[pN@=KP:PH26!MV=!5J~Y3k)e$f:rQEW!75Nj1tov7o(tKF9qn_bc@K?w2DJ)I9NH*s1!Pw5GbW)5jZ%8]*,zidm/mXzt0Z_;[v@aj3v%[iI*3vK/;AAJT;c7,_:M;SF5abMV_v633XHW"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&0s#OS1qB5K07NncA?,pYILVIyMc9A?5e$d]00$"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 15

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT15
end

section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT16
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff

def priceCode : Exact.Certificate.CompactStream.Payload := ⟨373, r"0RdA(1@J]13/0Yg6jc%q1?]$3KgV!TS-qhX9]=YNIdIaz!.:&cel=@=*aKjV-jo2A%o;m~K;4oe!.fQMM]bPt+a2ihB[9SyOll6Hn64HxnKLD2QhrZJr9i8bidji16oQUUD+PF[Mo77UgAkH1N++ZY1n@$C@P[$4!~x$4h8buxdNH.!xbaPV]qcpJz.~g@zotB_,E,$+8t)DCTGN%W@@6h4WCDcvyr!]5UyAb23vW:C:y?]/bO-06BZ%BbuN=#~Yk^l^#.3c#qw688HGtNFt6vQ^BInqK%L_o3j!1TJWK3b,wwmJ.aU]hElv#:,]Gk+b0XisT5@C~Yq@CQlO4(K?74qIxD1_?~6gGz)Oi2j^@z+[$6Ys!1XNUv73^cS]!0w^wJOT5XZ~a3Bfq()5itrhH.pssv7wjFkoy%+1/jzY(6[(2-w)YCnt(9xd^6kpl;e)VM1G0nxGjX78W8#l$Ff@Q,8f0315uyf[Gafu=5Z-wiJ:YJ~5bDQpxgh$!0~pMDgb+K=;8oLb]GA:shnVQ(%VC=@dk(r;x^Tw$sUwc-T#K212KeHK@a7MYS8DyEA==W(;m!:9qr-/47(;TuY9XgaMv)m.2QDF&Jd59Bz*UU@6BXhrcj!ggtJw;$-:ER$L-e%uSa7j=Z-su]l69^]Dg0~q0IT"⟩
attribute [irreducible] priceCode
def prices : Array Price := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeScaledPricesCS priceCode
attribute [irreducible] prices

def idsCode : Exact.Certificate.CompactStream.Payload := ⟨25, r"00C1&0s#OS1qB5K05dWLFaiJosT])q9uNWP1RG"⟩
attribute [irreducible] idsCode
def ids : List ℕ := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.decodeIdsCS idsCode
attribute [irreducible] ids

def sources := DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords.shortSources 16

set_option maxRecDepth 100000 in
theorem checked : receipts prices ids sources=true := by native_decide

theorem eliminates {s : Source} (h : s∈sources) (M : Mount s) : False := by
  obtain ⟨p,ok⟩:=lookup checked h
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff.eliminates p ok M

end DiskCovering.N30.Lower.B17.Leaves.K9.Certificates.LeafNineT16
end
