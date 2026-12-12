module

public import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordWallet
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block000
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨795, String.intercalate "" [
    "0RdA(1ONt[4h#kbWHc5KVgNKW8].c3Z=ygH5()M4xg)00xFEc$WQkH*SZx;SB8-lprm^YR!L0hm4vMh3n/M?ogFAbU/&i=wVKS3wzHEn6EGM=5P=c;w+alE3",
    "h!~s)ZYo!RtZN86aA/I]ZKl$+S/U#~#i^$~F(bC_xm&PvQu.jH%dN296PSsiHa-h#H1?qSMYltn$!)p6ceKa[lI@Wmby_[8hmSC%3~Nym/CVXUgBV6tgvs4:",
    "C)TU&q?SNZP/NYSkHtuUScn0LYgLf[0H+nXG4S3_*l7US0HHzhT8~+2=mr9!J-xvf?uV586Tk%PJP/EU5d^nA5rnx)DMSadcp#Sqf(dX!AeRIu3/&%npj]Bt",
    "L4YThC;^ji!gv6eCx8iXcmNa(Fabh:)km?I:Ik8kbA.2]XY)K05P~wRD,fP0cw%KN06*]OCyOk?hq[3MiwW)F6DMj%WP,J_-I]Okrn1G+IqzL.sbJkGl&1==",
    "[aw8C8p5N1aS7rz$Lt5xS]LY5h,M);Er.YU*l#I4Pt!)UDrQX#@SV]O$.YwrDe.+zXr;%Y0(p1.u-87M!gze)Cx8IZcmR70Rmd#Dm&W]ns12YeYUT-xun2.j",
    "I6[.zwF]m^q_dp;Ux,f./wQGnfv6yV336JnK:_P-2rB?-f+P]+EltHp0U6acgz,?&LLR%A5H:0_h)bBJO=]-,A;SMH=OU@iBCbDr9x_)I%g8W6BrJ#%d+n,+",
    "o)[yl,~zBv00Tn@0BkUx4!Fb&[sh#Hn!.VnP=FXyxEWQowi:ut53g(7HXoYsHX5ZNqCQ/.L@aoa)/0STr[0ZWli@XQ7/,ZNbxatvh_#?HnTVc_+iG8F7Oxf)",
    "8wl_[/G4Ypc;Y5@G%*xI#kT;d6s1_fI1i_eA-h#QfHV,EV&NUY.._bPUpJ!R0fa!FlrWwEiWATR01YrFwk*PUNW*kj05D,Z00"
  ]⟩
def bank : Array ℤ:=packet.decode.getD #[]
def rows : List (Array ℤ):=(List.range 5).map (fun j=>bank.extract (159*j) (159*(j+1)))
set_option maxRecDepth 1000000 in
theorem certified : bank.size=795 ∧ rows.all SingleChord.Physical.fees=true:=by native_decide
attribute [irreducible] packet bank
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block000
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block001
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨795, String.intercalate "" [
    "2;0^:!2$,G0j[u_3k3uK7Zwi/b3-/#Kv-rcqBmm~&IKf[NuneZ+?VKW(ptEnCWe@2RgdYp@DAVi!@Hb5tSJHY9MT#~TM*MjtTFvpiymnUp4X-ipgu]NOrgN-",
    ",%=*MAr4rqdunD./KB$/waBy9dumXxR#i663_U4(+j7KU02:a~4AVn$o1WKOlmv=bYhK!$c2EK!j7azLWOW(Oi9?Sk5Ca-:oczp=YNg2tdqQOU(u6/7Knwy4",
    "0xROA?29(4Knwy)1lNY,S]Q(cGn?D&=v@$ts??xCOOOKqKl16bB0)UhOz=tXlc+ab#3zBOF?67^aX$t95S_LA9bi1WZ43Y!@%#[~M,M+XowYIN!KCIEzg-nB",
    "h*F2bdNZvYiF0I~(3vAekXtG/7?n_]nv?Tw%1r(ys=GvQLU;NtU-r2VJ8EG7pUBKE7E$-Q@/PDE17HBx[)F/J3P1vn.1n58DnG6h1[H:OjKX*TPYSuR2r!,]",
    "GYQ_V7b4eUV8VEg3=3m9!gv4@Cx8MVcmOaAZ~$P!H~My!-3u38=dft=(fBu^rH/@;?s=SCERK[XBn65#G9VNLfL0WtuB4O)mrY5Kl#jxF#3TtirM!G)xeqGc",
    "YLN*7QqtWvfbly-F5/jP6B:.v:@R^@s,/MRS]lx#X/4FG@G/qz%FFQq=&D;~01P4o0KtUt3:Z%Ur3vT&7*7BJ1n:YFTHpbtz:(Lj6VH1bDGQF?Rya5qcT^04",
    "F-XEso_LZmH0C]Ui?3s1s$3Lgo+5TmNP;6g7@5hFehdEsxJ6nBWn0oCQZCQHQj/=SGlevWZ?xWgJSgmq#Tz0aLV)_!LU?yFz.M;$@jv[TV=)j#Sw1B(re1/h",
    "d~K.rpCYZR]@LJq7(?Yz1o8X-R]VjYC!~(y3=A;&x]2rjD8/h!?W,ZqqTxIQRv.qoeMjwOV$vZzo_N!8F&Y(c05BmuE+RR:pgsfUP@dL^L/:hfa2:WNzhIE#",
    "i/F4,rrMem:/B%6]H~RDz(^DfrN,Yl-X$m*DX0+%rHbPMiRol2fb[SI7;wv#A_6ER8#;1&^E#=Nv@uKxiXFfK00tB%C$fa_30WU"
  ]⟩
def bank : Array ℤ:=packet.decode.getD #[]
def rows : List (Array ℤ):=(List.range 5).map (fun j=>bank.extract (159*j) (159*(j+1)))
set_option maxRecDepth 1000000 in
theorem certified : bank.size=795 ∧ rows.all SingleChord.Physical.fees=true:=by native_decide
attribute [irreducible] packet bank
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block001
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block002
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨795, String.intercalate "" [
    "2;0^:!2t%F1q1+O6%P#tGh]RuR$?d8V-lBRYFr;KQ4$F1PE*c[I$&,H5vHP2Ifcd3:0pHBvejg?X=quZ4GcPA$q-FYCffR%HM(a?CQEBxYffrxKXhwsC^z!j",
    "drj(X+YH,)+lrI:#?-wh*yMDZ([iMs!IciS/xbi@,dMdwy3bA43swdE*l#3+J3#t2)$;yXY&CTS^KB#*6Vn6a(/v4)i(6?3!~cNF5ZqiNR~kuHn!M/6sEH+A",
    "A^M7e&noj,%Lt*ZD*ItFi/q3U1L-D&6(RuA)Ky^X9z4sDvLDM5p^V0MhVuJrZe:_Iy*Cs,tq03t]diA[:n%x9hAgX5TV_k5cDST)M1neiCUBmVCm1)bL;;q)",
    "R.U#,3cBKkAv]CGwMu)?vDw[+LU=pJLFS7%aO8BCAv^F$MXZe6DG6X,+i5~e3IGCsw$ot%J=F@$JS[d7mMTnKl@CQJ1O?4SKvD/#1t5g*BM46fU.5yucx4Yg",
    "fCgZ~00s-v2#~?fi3_%z#KL$0&bqrh*kL:)1]1&lVLSi:6TkrwJOB]_FaZ!=;XyVXJOp(By*82^9B**J2qGaoYBXVtCg6qBQIQGax1$PUhE^ywcW-CzeHnoQ",
    "#d];V%w)n7mIeE[Cxs$vfB-]@w$nrbjCm,DDji=Q]6!E,0BisnDGlX@Y&Q[FgaF(7PSCpIxFI_6A[[&=8jz(DMbfYj5GRkpsJZloK^CU)6Tkp5JOBy;pa3yJ",
    "00R?!iP4T5)#.4bi-mzCV*u.185RgmgeQf9U=~xnq]CaLz/ZIz2u_n6VG9-FO!51p.U)AGc+i#9i,W:;u!Qi(+,QnzYk6gkR6/+~urFOuxGF;o7*TE[krU7W",
    ";&b9dtv^3f7pBW$:AEzvhUx;[HoDtQXzfA-]l[!/;0g,/LkZvkq1*r^0wF;pFbpSv0USmEb5-%I6VM~5sUd[M1VVT#=E-eZV+)rB&O^4O,vR0PPXuztys_#e",
    "0AOD95S_!hlDeshQaGNa2u~7Ll4RhoIEG1F-R)f,QcV=N:%*#KFof~/senEUdOo.~3H~8G=Bk.P:,mU-tJLOFC!#=tl)CLA28JBJ6VV4RcNMr]i_/u8?!k*#",
    "0D/(&p2Wg.A#.F#No,*_.6Aw(IH_@aPZ,.4=BkVZ9-WexCyWOw?a6AY03*"
  ]⟩
def bank : Array ℤ:=packet.decode.getD #[]
def rows : List (Array ℤ):=(List.range 5).map (fun j=>bank.extract (159*j) (159*(j+1)))
set_option maxRecDepth 1000000 in
theorem certified : bank.size=795 ∧ rows.all SingleChord.Physical.fees=true:=by native_decide
attribute [irreducible] packet bank
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block002
end

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block003
open DiskCovering.Exact.Certificate
def packet : CompactStream.Payload := ⟨636, String.intercalate "" [
    "0RdA(1ONp54,E;iL?T%[0suraxotpZKL&-gB0+xeRWdqCR^X5E(NR82Ab!XYA!VgjMUuV*ATrb49C%MlR!F,9pJJJ^pnBAH%SA+[0O3TMGOAXvG3:CJ)=zi#",
    "lqDlW02ck0ijV,.NPxiQC!/NMC13?wg7SpO)+w7sQ!Ll_v^dW-=:EBxtNYG[SSrK9ASo!az4%g3d6y%ol=TO7Bt!tlhyji(10GmRLA0R^!hBxvl1h*3Gz43U",
    "P34Gy.UkAp7zEn^*(;,*qyWGuAQfxmbDGiusg9g,B0+xe6F5&wNyZD-5eeYcb5L#)rY?Xlh))p=b53(cZVpFD-uFT3+Sa4JL;;wqgk^(/EDJWf0B9jR0^FDl",
    "thlKVV:]GoVpgZ!KyE:Ko]I&.,R;9U6hv$*8QU!v8On@HQ$~q*ne-+.Ul-,L3=40U!gv5*Cx8H8cmM@rfB-~?00t-00ARv+1[H:FVuE,88/TMpJCPWji3R)W",
    "Dd$BfG#3OXu!Qj)YzB^,y1=y^gz%@922K!gm_@**5S^t?[XzNaXz,q!Av[=6]UZ-YHXrYGNGFW=k@lZ.3dpRjn@!4f4l5bnA[[,*n@TOSh#DJiwHKBrw8nBY",
    "[Q9B0?=JtK*4G;iTWd;0(ZVQ#8@Wmj-#Vezd;8?8F#XY$VLWOC&0ch3FrE?w3E%)2P_w0GVLW_c6Tkp4lyoW7FrG0uDg%w)=r3b:*t#FN/Zq(d.%Cey[:mY=",
    "@lDb[-!zR]U1oWn5Aj;ul9Y%~%:z2j6&Ph&on8:0*&vWVJaBr*zLlCGBU[3Pgz.jdPB!sy6lp1n5S_iPXdlYGs*esfk,[(j)OlH[JYWk=vW4Oy=MAh8URb=^",
    "bh^A!#)cfB32]D?B3dbt4!L:NJA!:pE.47-7ph3RCxviIsApM(tLENl6T,s1RnKxJ3E:p=o&W)Z,~qHS9Bb1FCyfFBcmNFyfB-~?(8Y[/JZ#sHU2@6qo)N$a",
    "L+0i%gz;jH00-v"
  ]⟩
def bank : Array ℤ:=packet.decode.getD #[]
def rows : List (Array ℤ):=(List.range 4).map (fun j=>bank.extract (159*j) (159*(j+1)))
set_option maxRecDepth 1000000 in
theorem certified : bank.size=636 ∧ rows.all SingleChord.Physical.fees=true:=by native_decide
attribute [irreducible] packet bank
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.Block003
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central
open DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource
def tickets := Block000.rows++Block001.rows++Block002.rows++Block003.rows
theorem genuine : tickets.all SingleChord.Physical.fees=true := by simp only [tickets,List.all_append,Block000.certified.2,Block001.certified.2,Block002.certified.2,Block003.certified.2,Bool.and_self]
theorem coverage : ∀ k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low k=6 → (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=7) →
    tickets.any (fun t=>decide (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tk t=k ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate t=0))=true := by native_decide
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central
