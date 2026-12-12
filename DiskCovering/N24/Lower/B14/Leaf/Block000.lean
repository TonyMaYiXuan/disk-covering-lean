module

public import DiskCovering.N24.Lower.B14.Leaf.Terms
meta import DiskCovering.N24.Lower.B14.Leaf.Terms

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Leaf.P000
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(5d-K*As,zXMKmTNWB?4o2mmu:&+.=Ev*=4!MP,Zv0S]%xia:98&-VZwfRB^y^M(04D:(oHBme*a004doWB[[Z$N&HZpFkOKfkXTO70k#1um8gV0bmGEfFj.IKmfnt00J&Hz~t_#=&F%yO_Gcy00Gzl5q$F;1[t0G0A4Tuzk:2iNHzc-n3G6g003wg002VJ^NkrS0z.mP/t6z~[2YX?vk;Iu1VBu20V&M.?)NvZiIzYATmS$7-D[VIfPe[u5C8g;03+W)^NmBC-05F%0ky2V0SmwY]Imc75widPM_PnTobUhuGRQyv^Nr2HfRgQp5vh0p]qztJ?/2Rco.INp[(z:i,~s:(06+evfB*N)003;f004ggga8Xb0WxcqCm(.Sw_1cubN~PW-eY=CA?,d?Kmjk=-D7)B5C8fw001xa?bzn*U*sSER!pD(cnAP5^M3)w1H:[k4,rQUJVLJk01MDSMKKe/4730Ij//x%CIASDVk84O0u7[%0l+u:03d7t5$0#G1UyA=hyT:PfB^[cLARfXH%EVf0u6vT]KNhJyWj*v^NmF&1UJS1d-kDO^L8,60KC8dx6i,-SAYNr^DcEn[yc/QfB+8(*Z/,+Bn4Og2!H/~00#*E00H~_WFaun4W6O(0I&cAAZ!2t=%3N-0RwOU08l=G00.iZ^NaI1,~d3^z#Ja$UjhOKdH+H7zyJUG@y7PjzraDUfB*nL]r&.C5C8tZ2%h)/=DOZy^NdY95C8yw^NsA,yhKJB5S#/9&]X_KUmyYo6Cwb:.zxT;000RMfP,isfDm(k[~(]S00MghFTem$kpTl[5s*SJ?neH(*oXu8xWAwv2H(H[z32Y]5H^k*[u@k3ArPPc1r?B"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P000

namespace DiskCovering.N24.Lower.B14.Leaf.P001
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;GRy9~lu3L]ugs0]_xb-15GZ2MQS=XkddM6e0(uVgM=&Kop:v1u6(vk6-*1+yFnq%rpQrKm:$Z0X@fbKi~P_.::&SJArrq%m2tO$N&,]Y/J[m6pz2mrT@8(.OF~SK%xOlLIR2U08$Vf*$aPp:Hrj=0794l4cb5o5+E$62!OQ+]Ko17^B)a2K]xlEDFF)p0DqsE]6JISfhh.O0,ytYPzESu0SQ3e$?d0XKWqztz=TgZ2IDNAe*lASf9]W~[~V0W*Z/~7i]L-&03YNq8(-b0[~UO/AlLu[@N)KE001BV^NLG6000-N^LA=I01f~D00FuH0MMNL02^,]1Py~g]1o?C=DOYO?Y9PP]]Vw-0C0b.XaE2JcmMzZJ?%n]000m+Z_^8yQUm_1h/1S!=C1MO2HXH70Db_j^NH-^0FW:L=(2I[Ko9=@0r&s]1P_kn5Fl*-?dE2V27m/G0MOq6AZ!8vz$d?EfP,KP^NqhNd-_YQ[~Uu*7oZ?9e::ypaDYF-0RIud5N!eP@tY!UfP,(X^No,i00.j/0000O002PPfB)~[e+)nd2nZWQh/2fq2t))hfCw8v1q#_HzyLtl,~a#*00015^Nr@R2t)r5NC;yaAb0/+U-!V1^NZ~~zn~!7pd26n+xNTyzyIJMz.:Y02ml20@w)oC5CePvKtKQh00-m6fPn*Of1m$.C-i6$,~a+L001H,^M++S00F_P01LnX0SoW^-_JXnaex2+KL7v(^NaQ:^A(M^]^g[go5(~zJ+c4*000DV002b1^L^x400Dv=^A%,0P5xj1s8x[F01*Gj0w4&_00[QC6M??uAYcL=/m:z0A?^vo]vreb-.pF;fB)eE00e)a1n:mk[3L^0B:(@NM+Q]TzXd/5pa1]:2mk,Y06+wG=e9QKnT7xV0ss&If&c#z000sD^M;T_3Kie"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P001

namespace DiskCovering.N24.Lower.B14.Leaf.P002
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(5efu:As,nPL?UQNV*o/lpa(=(-1TE_l%NCdzy2a/00RHu002bfxK]Ll1dsp#1?)&C11HD-m+1fy7xUN#3-sQj000pnfK-=A4S,mE078EtpMRtRUpgQO[cLbWBK_^=0Rb;m00;1@AGZJw0U*x+S:hgI0007D00zVa00KPl1mFOChzJOXUH^^MfGOYr,~a##fB*mI,~a%D^Ns7npa1~h@(A]m3Ppu~02e#_zyQhsfOmihwn7tt02%53^4+aGXczzg1MmO.AOHXT00uVTg:VD#Kj-878h[%;d-kgn5P$#^Ux2FsXaE2Lf&c&c0RRLIn,4$$us]Fs2AB$-N3+iW/Xd_EKlPA*5Be_H79ac_=Bjj!03+_M01*Ie0w4W9L--]+fAkN)VSs/L=Bk=+]Qw4&2mg;N,~spmA^L/0F#q8Jzy.&RDmVZL^LA)VPXEjQ^Ih$Y0]]7k02w],[3Qf^zy@WF$bbM(fBu97JRAS~5x=Wk:#zZ0UH^^H000Q0U-rVP004;u^NZHBfB+GF^7~I;@ZFA[XX*F.C-_iL4D=0GL/Z#,031R.5aEUZkoW)q*kS=x0YYv[]^x]D1Ta7UXz&04ztBJg]Zo7ZzyJU0zyJWa0Az"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P002

namespace DiskCovering.N24.Lower.B14.Leaf.P003
open Exact.Certificate.CompactStream
def code : Payload := ⟨461, "0RdA(2;GPo9T?o6LqsPca]xm%4sAncucZTmQpErbMPMq~0l0t.O.)(y]]jEuG=z^1]~1##x.CM57t#O#011G600DpS000X)U.lrjkQguc05^ZBCIHF#0D1BNZv7wv,T%OVv+wvZ9sfuI1z;Y48vpzN]08C$$??K,-wMlS]0Q&wfM4[;1OyrUf!6-:rTxF]alRD4!63u](js0V^Nq:CU-qD?0001(gdhK0000Pk^NRTV04JCKNb~RjHQ*uwALv2;KF9.A[~Uy_E$-vWz$Op;001El^NrKI0ph*~^JHy2Cx@t/=Bjcj1)u,_x8SS*OaKGA@yBj401z:0C,D04zraC:KmW)1Fn^C5yTAYe[vg2j2!MfzNeF.L&@V.ZWBvvO0D/G=5g,6SV,NrU0000W1F[T3BtM2EcmMziz($aG26X;h06.8D2nf@X^NMWL0M7g$[G?0^zyJJy7yussA,;bco_c;.@y[CX/l_o#K);V0AOHXXKmY%z,~a?xKmMQxfs6nUeZRm!^NH-Y0Lp*/00HlS2oNz41z-24@rO7jcYpurPrd:Sm%ac0Qv3h_009FO^NozibN~n#:-MCRr(l2x002p700c!a5HUOe1TgpzfPsh!hyVxxgg?p,0D+7EP@3uP00az30002^U-qF3fB*mpAOHW_]t$/#009FR^Br(JzCZv0000-O0zUvR[~U:N0t[q0!T.aE0015V[~(:P]D1rZ0G^La0R^xe0092~000C4AOG@Z=Gu_?FZLhrzyL,7-vgVm5.mb4-qQQh7:=9N]_+4&@?f+@C/dVt00068G5@CR;gsb:p*Z&f009FK^Nnx3^HBY1Kmpnj00bfb9];oYo&?8@3ZMZ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G00.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P003

namespace DiskCovering.N24.Lower.B14.Leaf.P004
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8WIl)R8/A$asVSma0N$J0Q,4u2/!EG^IRbkb(jLh02-skC*%Mf&-hCd0:+R9ZGb=,0IB,[]su3o]1x8[+if,=QFC:-yJi5eK;OhtfEgGAWB^*yz#xzT0x5tt2AB.]832l)kO(CL02*KnH_L:jlSpt#^EL$4008&/01yBO00nD+^5UsH^1W:f],6K9^Dpf;01tov0x19h1l#_sWQYI/^Nr0s002M,2#bJ#Avk~l8(3ffumBDKYybcMBLDyZmEZsX^Nnvk009CIA_/8Tc)^bx1YdvuzyG)a^G)p[00003cmM#100CwqA@L$5L.kH1@y9l%5ikG$6951JFaQ7f@/o)N=Bjes01tou[G5fk1[q%L2tWV-argiL(To5#06qWz,~/K7kG[-)/fFd8L[T2:]DeRNfB*l:000pO009Xh]wi,lyZ]6]1C8JRco2vH00001$N&GOfA8N;kAQ=a000O8^M[Fk1V#V.2uJ[#?;3,0hIjn[]r~?#zyJU9000J/^LVd]2!H=kffTp?e^Y8;AOHXO0000H00JWN^M!dlfCff;ApZaUAKm_^KmY&$2!H:~]s0Wd1OR[(zz6?U00094000aC?ZuuJU-qK%*#Ce34Zr]Y^Njj*^JD9q^6$+z[#1N01("⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P004

namespace DiskCovering.N24.Lower.B14.Leaf.P005
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TpG=L@]JVVgNKW&-:;j@V_a+%P24b^44jM)Bs@B0B/YDpaP=p4f-SD8U$s4zy7!j0jL1Lq5v=Ds0s/K0H:q^B%ld~N~IEM1_QF.05J(L9V!8$02ojX1qA=nm-@@k1%rTa3=8Sc0s-YGNH?pKiIj+N]QsyFq96g?L-yem^Ns9C003y0^NRpH^6E[H4S*Df^N9aE09+sc0igf=tB/3].G/d.^Nr=ni~s,z=Bjb:^KR])?$]Qc3:*Ld,XH(~0006x@yAPUz(ha)4DSE/,Xs73fB*mjh5!Hb^L@2D27my6Z~zeifB*mg0000B0000K00=8g]NM$E^N002^N0:A00!Rw^8W2S@4f!r06+hq=Bf;t1OfoT5F,Wv@kYZ10ssJD^Ns2_^Nf#s00FoE^MY+W?;85)oPYmcgaQCF^NsB~000J!hzAcp4d4IyAOrva00ICc037fDsQ3TOp&tJKK-HlV^Nnpq^Ev8200aO05C&P[^4-BCEdBrg]g4O!2A_[vASwy~^ImOi?^/54@kaN!]%$yi]Tu(k-s5]tVE@hgn0$,?;ji?m0000t1a"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P005

namespace DiskCovering.N24.Lower.B14.Leaf.P006
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr7ZVQ(MMNSUf&e2[pa)22Z-N09bq=d?,~TcxKmm-UGE)FrU-Nbo02zQRPA~.z7yQ/%Ai01n.?Zu918f4vfC[[3@^gEn0y=A2n=P0TS]lt(15VQbHDDP~r~tKq8W0VUECAU6Kn9ox0~tUzzvu^.yhDOP06;3_hO@@x^Nr;A00030^NoGH^NLAJ00-mO4_bX(^HJ;Q01yBF5dZ)HuK)l5^NcY)^Nck60XFyl8VvvdL-wH)02819eh~lsfB*Mb.$wSe00xKzAOHXP00aO^0BAe@d-k9MC@n%Y00Y1U0^MyK,,56Jf8sy$06+i(EC2w2NB]r+fB*ml^Ns6(^ASkL0RR9VumA%P5CH%901yBI0000Xhz8C,+5i9d0002KkOM-S^Nr?z000r+00STZANimF]%[-R%pe1M$dCX32XFWP!~g&Q-eY=9.A3Hg^Nj68!)[zSc:o9h;rs0)^M+iz01zPWHu4YvkH7#1s]iw@0C&IlSO5;J0B8V;^NeNg]8sn:XP5u~7aqU[0Um$/egFUf3Z3="⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P006

namespace DiskCovering.N24.Lower.B14.Leaf.P007
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TpM~L@]VcasV;m5CcbGi$Q/G4*(x-&#ESw1uy=Y^1h6027n9~5CM)rKu_N:7(E~=#sZ,LAOO;:3Hksrz$@]P7z@SuA0Q0;AUYre)=rpHCevZA!~i&LC.cfCff-_d8MXyL032Wy0nGs8G(ZM48~U^CL(DiNf9wi0fB*0A2mk-x^Ns7g007bd017^/^Ifex0zLo0Z,4Fp*T4Vo(C:f$Hvj+shyVZp?AG;2045.X$V6fw^3p9kXaJ7)01?NI^NsB:0000D2mk(p08B!Ekchwl3xEIj^M@Gf0^):?Api(~p8oIv5C8)Z5CNL-fB*ma0009(0F8H$1@QtV4)6W^007Vf0YU&[:mdK&074Q!ghn6$WIzA@006[m0AOAK^NsBu05Y!-0uTTI3D5ul5dZ)o002TG0Z~:W5C8w5[=]o[03QGU^NrO!5zZg~$AAC-^NmeCo&W!Phrj:+@y7O;0006#EI/F$K;HyR00e^20SJsh^F]4Ega8_/0:Z!m03-zI2t-Ba4nRNv^Nry/5CE[0-CKK4AOOMu015xZ0dNQa?AG:v074S~ghm1Y90ULS5H%10^G)qG001EgIxEir3c0R8"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P007

namespace DiskCovering.N24.Lower.B14.Leaf.P008
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.MMEYcVgN%!AO__h;j;W+yo:,o])Kf6aR4yC3_5q!57G:P^LK4z7%&Adk?nV8z$O;10BQknOfUsG)dV8^U.!PIq[(;JU.w!WC/u+8qy!-/MS]6lg(-Ma3;XO%f&eHWC.zDwfMGxkGxh+*z!*pYhExDjKnxHD4G9MR0!/UxfB*mUH~-@s000080009B01$=WLMwoP[T@sm01vzW^M:@28Q_l@8_9%HA?,qF]]aZD003x*HUJDF)BkLQ17H8?2!zo9pMU=W00IB[06+jR^NklgEj_avKmY&$zyJT]0$:.GAbtP.^M:t605Aam.?Ui7$N&HT^NrF202n^&/l_ow0Q:*]pb!86jQ][v005W;CinsP0FQtFC-$+EVV*!H^1uB&01f~D02+V*05I;X9]2z7BoF[q]O5oJ7yt.e00AKYf5;E*41fL*^NkgJ00ck(XNUj*^1khj0?^Sx=Bq]B3!sPp@y96M2mk+-FjoLw0APRsU-zr?]Oj,)4Lkp*Vgq6Tv-Y7@01*wqL]^U+1ONZ]"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P008

namespace DiskCovering.N24.Lower.B14.Leaf.P009
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9TpG;MMWkeasV;lU:8SLyp$9JtPB8s(4KT!KnzF#zyG2.3i.#r13=1?e=FvVK#Z?f^JMOyH2=eFKn5Iu0YN_i81#VET;7#TTp=f~g/Iww80E#Kg#h6^Pz;^PjQxO6a1Ijy0Mfv)Pw)YS4gC,hWtJQgLQVzd#Do9.2mk.x009Y!^L+390BG.2^Nr=rJOBU&=Bjf3^9^fjXaE5B001BW^Nqd_^Nrp!00xf#08#(^1DXH-^Ns98^Np26003??^Md@6fH8&t^Ns6t0UL4ug!ljeh/:4)^NjvYNB^oEL;8eEdEfv42mpkeAN[7U?8x@U01Q9:0T?)z00=Xk=evq+]%[-PfCC4/^EK?E2*LmV07ODWIIYA$^Nrm+:05]Y-]*Ty5CCBShc?H6hz9_$4e$T;pTr?nxBvhCKmY&%XaE2Z0Emc4^A)AU3--*J011cy^9_O7Og][i0001pfCE-z004xX0TF/!w*mkF004+e8qK%_AOS+Vu.rl:0Du365QvNb04Rs:^DYfMM!*06Kdgj8^KIz-8Q/gPJOBhh01P4E]m0+]01yA~0w4@lfAQb^28jR&&maL1KmY&$zyJT_1o8lI"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P009

namespace DiskCovering.N24.Lower.B14.Leaf.P010
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.MMEYcasV;#AO_[g;j?tnW(EL0]VM7vssQEx02nX,0~~,gb,*kjPyvhn05S3d4hjRJ2B0/50AL=a2N([S#DEP=@%nzAl;r7dV6IjwaX/1H8UW?ipc)@p34jcKpbQWd0,_I$3_6F]1Oq,mNC^oO]~z/4XaE3z000pHFaQ7N]s-g7!T.mNKmY&$fB*mN^I7d!h/4GE^NDRV00F)K0;,Hm0mgs-1VjOZAN,U6[k(kh,~TiJhyVa%0N]YI^NsAF0bl~h0OP-@cmMxlAOHYZ&j10W0iam@fDk^c1#$t.5QJbj001.AKmYSyg17-Y00]g6^LOlbF#rQz2#AP)5SX8U&-S4u002Gz01QM%L@$.R^3pXt5O4qgAOH~&03snVKn=_XKLHUDFaU87fB+Bx0RR8~AR-0#L@%T!/fr:jKm.f2-sL_!V8NWR003hF096$"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P010

namespace DiskCovering.N24.Lower.B14.Leaf.P011
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.L@-PbQUG#PkPTO0Z-5yY%;kh=?C9yRC-,*_0P%nG0jvM2HSz$?06e+;4Hx^=ujB=RP$iH70y#jEBGd;@U.(8N0MdaB5^99BR4J5zg1K0#2V9Fq09kYZ8qf!obpY7@Fqr=u$p98G)C8meegOdAoEb(Q0018U0C)fQU-sb:^NsB?0000H^Nr;QGykv-EO)*C^2Y5v03HAT0CNBU0Q0~A@y7N5ApigY,0%QdLx1D]Kmb4h6SM#X55NIp001NZ0096t-V/LJ2mk-7fB*mhAP1Rv0C.3UU-qEHKmG@0^C^5F^8N6QfC9(/79c+m^MWZnKo)/+C%?~f^L]Nn03ZMZMgRanY6plS^Np=N004l02[C5v[~U[k2mpWofCvBp@y7XQ@y6o;0E7Sl@#ihx,~aOu0FQ@PumBN201WT:pNIm-pMU:/0loh;^NQ0v^Nqbb1rLt=13&,3004Xb^9_M)01yBFfdBvi3/jbS32*:p00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P011

namespace DiskCovering.N24.Lower.B14.Leaf.P012
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9Tg7/MMEYcQUF6lU.XA^yh0!Xt[q/$fBsZVzx.H(0FwYvm^zNW7yecNKuLfomoNoB]OK;TK@&pDT),6m?QM3yl9&R8z!V7mFcSiBp+J~u0K.iX7$5;My;[*F0^=]o$OB8*0HuI1FbxPOgM7dg30a2(00VJ(0NDTl^2@ZytN-mn^KI/r^D)gk0k]AEXg~k_-Lra60018U00aOH^Nr[+^Iu&%8GnKS01tov0uTUb^NrFxns*/n0RRyI^HK4w^N6u~LI4FGKmY&wfB*mVL-@~tHN,qX2mmp*01bcn0H6W=?AP_-!~_5.13*9jC-$L_fB*mg0001J2!JOL^MWxu27mwuPyhiC^NsB-000IL1OK7[5C#MQ001;s@ybUY01O9z=/ad0fB6W1v^0c8#RvcZ9smUp!gzof015B@z(EKQ1^hKn^Ns6F007Vr0ullM^9_C2Gyp&UfCvBp@xJ%)cmL[&0Du4(]2(;!fB)t[0vHeiAbv!600bZmBOnDJ[QQS;004kZo&T7K0096I^NrF;01XlU[NiM:0DvA("⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P012

namespace DiskCovering.N24.Lower.B14.Leaf.P013
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9v2V@MMNedQUEhVpa([_[AA3ts;Y)UKmw6!^ESN39$*SDfD70G7wG?jEC,1IfAwG!0Zaiwg8)&-KoJlG0Z&K-d-?8dw4]OubmY]-0APR$1%;2kE_$YH0fGPz7Dy8ey#OeHH_L:)lt?$$01y^M4uW@95dZ)X0:i)SVjut=8h[))03,ka&MyD_0q?:MKmbqxF:U^/gWv!EcmMzXfB*m#/s*~jz(=c8;f;JzdH;@fp%4WiAOHXV,~a#x00aJ^p8u/@^C#?,]$daR0W,h./85.K5C9PX^JVTWfC~fvfrx+*fB!=WLI4C0^NP(pfOrr8^DXV11rPuKAbtP.00IyNV]iW.fG@^)p8x-o@/G;J^NsA+KmY)32#5Vc]/c]YGyq4x011cyfCE#pTYt~z%t!zfkN?Mw00jUE05on_1tH!5]r~*],~a$;fB*md].07b[hU*=PXGY@,~b]3003A-fOHSQr~m)_000mF00JN@L.5E(3q(i&hmZh:&-S4e00IHR78:9n5dZ,Y00E@AfM7oW5[Yar[T!UJ0boD:aS!nk2fzRRfG@_X0EmFF28/~"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P013

namespace DiskCovering.N24.Lower.B14.Leaf.P014
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT%7LqjGaasV@$2nJVR-!!]tt3U@ah.!w~02sgj0fPVe6bt]5PmmbEKp6_H0dW9efc+rUpkf#T05SkDiWmZtryvc03n%6PDS*((sZgd-VhZJA3-^C71wTLw2nhrL05CuW0fhk_7@bZ^[~fn+pI^?YkOO&l^NTGzfB+gj^NsAJ000I5nE)~H7ytkN7/Qo(Fz?5X^NoeP000IZcmOpB0j3kiAOsKq0(;MZ^LPzZ002M#00F2VfB*Wt1E2!1%m5;+@x_U[B9tHuC*T4A0F-0FF#rG[003eF0ss/C07fD_JN$qIEdT%j00KZ00wz8pq96cb^NsB;=Bjc;J@rT@^Nrg)00YPW1[@Z9^IBBI^NHm.04/_&1juLr@kaM*00ID!d-ahMfQ$eDcmMwo00aO41b@*Oh/2eP5P*q~//g]KZ~y/KyZ[@H4*&oKfQSGwcnALw^KtDw3sLaBCIO%TL-wWD0S)iGBp=RI]?~*iOh5ns^Nanw03-uGaD*BF001BW0fGgh04"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P014

namespace DiskCovering.N24.Lower.B14.Leaf.P015
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%.LsKInf&hY4$OTtme2y#trC0#@^IC.W^I!~NztjL~ATt11/3ondi~(!?0D3;lNVEaj7y[imfHZ(R1*8BPDS%EeasV?~0Gwb80BQ*KsK6Hac/&Mv*ywN_fEuI00?.N$zyiO_8?#4vG=vC/Rsod&Kp9vA;g$2d0F5&7zyJUD,~a#%j]pD#000sXKmbAu^J(oo00DphAO8qI2hIQF^J)#]AONxd=BmpPgcc9bf&4-ZkN?qq001BV00IC3^Nr4I002k,0JMAn^NsAj000317Jcv#^Nrm+001BX0cHRo@AC4V004Xc!e9VG^NoeO0(;MjfB/jD,_6890#E/MpMU=W^L_ko]~^yC02__RgP-Ha001xy0can9#sEZw]6F*n2mk.gfB*-p^Np&=000Bu^NkIB0XhC(AAkS==BkKopa4Jr08Rii00JNI^Fi*M8X4pNu:fd6BirBq%s:7B3V,YW79fKlKlJy&004jd00=8x^NjYq002M#^3lya03"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P015

namespace DiskCovering.N24.Lower.B14.Leaf.P016
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%,L]lXqQUG#PumwnHzDF1V%!~ki?heAxkOD:jg8%4G*Y!XK[39H*]*wS(?Z-uA:QVrNjW7j?#sIhcfK4D11d-(Pai9?%z!pgU0Mr6F$N-~]/.so=-RWO2fDJLwdO!)E0;7ajo[4q?1[~h+7Z;J@@.+Sgk6/JI2Lo_JzyJh5^NsBofB*n4yZ[@f2mjCd%xi!E0KfnL^AZg@(*N/h^M]Q)KmY;C4*&s=0Q^ycNB]*u=A!_Z01yBH6951)fB,_Ozyv=9@&?Ou5D).m0RRyI007iC001BW0RR8@5D=;n,T*TIF^Yo-00Y1O6957L^NMXc00e*I03Zgypa22==Bk1Z^HuFUJAeQW0MP(hH1GbX^KTVA00-m7uzUaffFwcyo&VqqK?@1F,+zD%0ssGkApijYf8j6yr$7J90D$ZOKmZ3ofGhxS0GNsR0B;SH^KI:L1Vn%TDEt5bYybTa0SI6K00R&JT;Fs^00fYLF8__m06c?W^Nrn;03jef03bX741OR"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P016

namespace DiskCovering.N24.Lower.B14.Leaf.P017
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq7ZMK%L@]JVVgNHlumwhD,zgdaRTcm~(H^2YKnO;x6u.wXG/L1i3*,QAObPk]h5z+HkOr6n1cLxm13(cFFa,_tWS^=mF)c0vBp^spPLTjnI&x$I05CuW0fhk_EHDKq[T$V;CQ1RogoA%Td5Hyx0RR6IAOL6p0v!MVx_YQg20MTMusr^&5CBj:0003F0008g06-ok=BY9*^4-xmiv%D4s2G3%e!&0[4_bUl^MP$V2tWb700^5L[^EfB=&E/E003^Q^NsB/009bs003Fw01Qh&i+lto/l~Fa5C8xFegFOq?8f[P00F!I09*ga03Q$lhd%xFxBw4-13mx$C,De;f&c&!13&,3J?$VH1Udi$zrX~11i%1*0sJIHePQ=w15W;%03kwv03.*F00H0p?nZI[us]F*fdBvq=elzHvfuu%1-5^@^LOn$^D*r?1uyF$2t?kFOTYjC^Nn:q05nJc0(k%cV$c8p0FrV56c4_v^Nrbj^NU@10GR*(^Nlcd^NR5s00eLU0Kyso8~?=bT5k]l]eAEN00-l~z2EbI00-m9Fd!xjCjB?ohkyV900"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P017

namespace DiskCovering.N24.Lower.B14.Leaf.P018
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2f2Q$!]rQUF6W2m(iE-;ckeMZgE!XVk?10YJa#6![#*OaJJ/FaC=H0dT++LHa-+Ko.,F00_=C6AS=K2:[HQ3-^9+!DPS@)PNd3W~))AX*L;^7y?jX0,k?tgam:BfEXYG0K$Nf3^IyfKnb5.Z^(rX-V^%!^Bxo^&j0[q00Q=a1:gKY^M~y[f6M::rFZ#&fB:KW002d[5(EGg^NsBQ0001g!T?B0ga7~kH~-@thkyVB0w4dCL-wQ,00rOv^CDV2:hJO&0Pp^&fD4cSfD,=!]*nK#CjHwtSpX-;^Ns9i000I%=,=pqU-qKX004jh0Kfu73.ux.^Nr+8^NdXI01SWs7;*$m^Nr/a0M/N06Ct1gyZ]$4]z3n*JOBWD01LhU#ee^,00saA^Kbn.^Nm)k^NaO601WT]0MZ=+=&Eu4FaikwI0k;KAOI#I@mGI.5CMRH=~]9B-s5]tg#7RUhyVZ(002TGGX.g[AOHj*01$_cXjO/S0RUh;25P@$Cjj68L-wVY00I#l^NQU_1Rww_062"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P018

namespace DiskCovering.N24.Lower.B14.Leaf.P019
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M;MMEYcVgN%mU.XD_,by;JQZ4]KSM#PTKagn8^NSrp^E2(;?uQD?7y?NR(k@5H3-]qtKo~$B0+IkVkiaGwIRI(@08B6ifYk(ZK41!bepCP&m6a4AQ2.jGwg4&kC@oG]2myisKny4e0L6e^NC7kU2K@)7E)x$4^Na7P^MLI-gx&w)fPerH002TGOj_9.^NmhK03ZLB1ONj7^CFEr10VnYBj5l4^M;IF05A]#8Ug;SpgaHo^NkHW00sabT^fi;i*En[1U:)zKmddQ]$c+q=d])A0x$rC@x?SOKmn(J004-6f9Hw#02/rI^Ns9e^Nr;9001%H^DIX?00Hm$g=6)_egFUs^8W4o01LnW032/rF)siB^Nrp,^Nr3k007PZFcTr51MmO@^HuGf%zyy*Faa.CAOIpE^A:g.U#p0J^H2Re^AGJi13Ul!7:9rW026EgHvjSv,~h?82!!AnBZz.i0ssCY00aOA^NrGc5edWp&j0@y0Dt[d5datf^0Mtb2LJ#6G4KEY0L=td0fGPk3.JObPyyf^^HwoB0Du2e"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P019

namespace DiskCovering.N24.Lower.B14.Leaf.P020
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv9u*G:MMEYcVgNHlRmWCPZc0D]rUn2i/L+i-R_cd)1wW8zFaPQ/fBirP^EK[L5datqh4Z8W]zjMr3Bv$Wlt3mB!~#J8acNKpR8WEW-ZOlaDEI)!/mBAXzi.Fky!!$H0Qeh.0BH~aFkl0~02Kid0zwlYzxn@Gh[-~[hyVeI07ODkh/^0135j;B0RRCZF%c1-2~iLL5fA^pAOa#I001r?fB_ej004ji2mk,]0TB??5S0,D=DK43]KkL$00R#H[6vJoKmW)70058w0^WrrhyVb9cmae6^MUO/Z,4*~0wMsSU-qFp02/rI^NreM]s6cC5CuK^AOHXRfB*mN,~Ir%?8f[Q02lxN0MG-g%vbmL02ufGfF&Xj?h5v5fB*-o009sN0^*X~$N&K75Cs4Y"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G01.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P020

namespace DiskCovering.N24.Lower.B14.Leaf.P021
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1@K0v9TgA=MpPmnV*oTnKp#R;g[;pDg$f6Q9tWX.xrZqA?hclr1h2#Z96!Q.MV=*f]0Xi/K2%C$]]8/c[7i&Hv-dp[fc5^RKzP6W9fUFg2FU-tNB^Z9fD:r^asZPokSG8aH,C@szw:^J2:/Dpum?8Qx(UDU]D/haNCGpz0D1BP!g++EE4hG[cz_)&%pgI4z#DD=MhMvgU-oGeG2B37dcaoz[avWJcoG2JV88(VVofE%005~T0Rjd*A!7djqzDKYU-qLD@J7b20ZqN%(4wWm0s-mIA^e1=pa1]?,~a$;fIxwQzsOj:y-uLd0000QfB*dL000GGKf0yh@mhkS:UrpgPY=9Poq@,%fB*mt002aH00JF!00dit001^=01)VC146&U3.rP!RBiqO-03)t],U4x8~@MEul)c3fB*nQ5Qqp/2nZN_go=gHzyw4]^N7O,05/2wM@+&dKY~I3fB*mv00NzFQqJ.w0RsyFe*dn3[T[7ayZir(Kj-WC#[o^3@#dDkgB!oEz2JU-h:34*^ET_~F#r$[FaP)m0H6Q/KA,#mTf@iFyTAaZtO;va=BjcB]s9IO007[Q+xP;+WB:g81Hb;vfq(!2$MJwb^NOsyAjc6q00$qy0D_Mk^Bsu0[~nPr0l@,I@y7.v$N&5q$G?ZJg8%:=]?I@C0t^lt^9j8/003M45Flf~^MmaiRNntD^Nr#A005j]0UM9N18)ET]?$Szi?Bi?V1NKlfBgx604JCTF!S&L0Pp_1Mpys.-CcW6KmY&f^K$a^8.+y0(F1G%e_Vu1=BjvdF#q_vo&Zn(^LcAV0W[n/hM#_]9smG/2S5M,1:t_I/l~EgzzGBs4*&o@^3E+hVfcanG4KE&fsg.A00-npL-ipOAjiOj7SsR0Km/eY0Is^MfB*mx^Nr[jKmV[tAS/HF]]#R!03qaW021eU0000!U-sB:0ssIY0002"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P021

namespace DiskCovering.N24.Lower.B14.Leaf.P022
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9T?o6LqsAUV*oTounjX]b?Mn(MH6TMf.;upEfH)1MKA@IfI5X[K#;i/Nl]e(:yXJ/-m80&7yk;YAOJ7-[XC0MgnJ0=N.aV*01?Z62(*9z0-u9ZLiB(F3.r^]0M+@H=&SL@A&:$m[_hg?]r~^Gr+=JK;tnlODPMo%#sBy)7yb+X=*V]Qs!Rm)r5]KDfCum3Bw[W[@r-B*+w;#G.KO?5z=Qu,00IIA[~Uw17ypC*KfnM01MmO.ANk+@]U87YI/ls&;EnA(V1NJp,~a##^Ns9d003MI^NisPfB)bA00duPKL7v(^NsAx002G#JOB?S00)jwgZ_-C00-l9^KH#M0J8u8MJM0=5QqK]+94PI0q1_K02)95KLAIF0c5_eKL7wj0jMJYkH7$6^M&nJ0N;&W5Elo40q@U@AA$l%+yDM#4!^Hly/2kAMGOBsoJar!^G=zND9]8Cqy7K=J?%y@4gvwK%fJ8t-]gx-ej)$p@karCfB*h:00Fo800n/70w8..XaHycFn)l83T@RBVt;0wAAkV?]s4e]mxus/ySxBm00smNDZzFL$$$U;o&W#:$9;@:KLP:.HUUET0Pp_10XP5v4Uq2e#6AE7^M&s]IUoPwI/ls#]Qv.1-D87X-2.DvZa=+T.9~pI3*PUKox/eEkAMIOy=Dbo0DwT+#K/HU$N:TdHvb.2]y+E#LACe),^#/cKtnHo2&8[u!H.9l]e~hq000T-000+w^Nrkm001Tj@c=1vNAN%Y5C6gl015x_+=1iSC%=.*1Pzz~zy7)a=DOeNz2E*]^A2#Ue]TQtgZu-/+xK-UydU5o2H)GO1:pYy^NQ?^1*Ge"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P022

namespace DiskCovering.N24.Lower.B14.Leaf.P023
open Exact.Certificate.CompactStream
def code : Payload := ⟨441, "0RdA(2Ll7S9TgA=HB/)aa]yvQ8.#?=hoxgzKpmhTTuA7T^15F.=p7mGfL4kyIPp$-&(H$;sAZ-W,_]UI]DBwy1k3-FU,_XdKmq~c0DuAVApor8fIB[weC7gp/@mG?00!4=1~-Sv@4h!W5Djm;13C7Af.1+#fAjz+[~H%*pa$;((gZ*/]a?pD=CSJB3YZD!F#sDckcoIm03H)z0MPINApf2K,thnc1b+Y&3A@LR?AGp]x$uww002+@^C8@l0RsR3a6bS51ONa2]$Kz92jBn!03ZJ#0Mf1kfC0Jy=H,mMU-aWL4~KvQfB-XxiP!)p^Nk)$04=MOpdiKo1%M9U[p?Is5C9QW005ByAY%X#Eotxo0006Ke]:gs@lFn/F;slh//cB,fr%Ff*T4XP0EGYl0TKQP0Q:L&U-&?2!Ttga0laz;B:%4f9^8gf1OFfRx8MK(]766G1PB.v[CJnK001H)^No(60t5@4](t=c=D?X-]s9Im0000w$M6U,kN?1j7r+343@yS/1ik.S5MlxW50(Gm00J,$0tP;cLe@r(000O9001#~0R_n%^NrOz000R70RtF,^G$6%5C8f9004-m7uC4.LH:dQz!U%gzQ6[?015a2e*l9XfB*nIKfeG0@y7.wxB3sjAO8RW^MCCg,XH)2$KV2)1ONa)(4YVS1^k3d]]I02&-.WqC*pto=BtejU-bhLKOXo4.Nxu2JOCg60IC2"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G02.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P023

namespace DiskCovering.N24.Lower.B14.Leaf.P024
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u=9MMEPZf&hX/AO_ZQA8!(n9-z(:^K_Oy&P)MfpaWO[1pI&lY5+Ar0:EhiZGb=,0ayC~]0v[E@$$5:Qz(:2qOnw])0Ds#2B4;@l:jm=0:_ZAZGb=@N(55;Kn*Y(1Tp~;86Xf!vH&!^kZ0lmGbWPY2oV5J^NMXe00-m834j0)C*S_8]s02TyaYf01K.Du-9vj%XaE2J06+jW]/fhT015y90TK/XCm]d-7YG0VKtO,~1PA~GKmYzj000C-00G2A]O0cfkN_SV5&!=IzyJT^fB*o8fPe&-2mptm^NMZ600-.x34n+YnSvkz01y9!JOBFt06+i$^Ns6#000CB06]:206+jV0zd#nM1TN5NB]%;us_eH000Pt06+dj=Bi#TH~-?kKtKQh0002YKmK!g^I7dy]%H6A:o=/ZU-+RT03ZS$N4:590Pp^*7y$r)Fu*@p0w4lBL-wW9zyHVp@#glFasU7SL@h);L-yp[[MtnI=BuFW5AXl_fe45IG6F04Fj%DQ@y7O?AOM0]-I]w(#6SQ4=Bjb#0000W^Nr:p006FM+yF9wF8__k6Mz5!DWU)X0FVGd[~Urb1RwwdjLU,Hr+=$d0zdx*Bme:c^NY.m5SeZNU+5wL]D6Q92mpZpfCvx(09"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P024

namespace DiskCovering.N24.Lower.B14.Leaf.P025
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~To3L@]MZVgOP#5CaBg,xh%Q$c@L$WIm*F02-sk4e^gD091W^.46M31a*K7[M3*OGyrJ7fDLj00+N8NVd(*CKog7sYBbs]Q(dgpY8qe,R0CuHG=u.jN&&I_2*.DrCjjX%Pz^gL1PZ@!Z?#NHDH7n22!Kfw]D1%e2mk.ofB*-p^NsBR0001h000-e0BLOifB*l%0001(00:ElKsJ?L0ssH,AOHX$003412#CA=h)93]h/:3Pcz?(i]6GKxn2&$^9smIlU-qLlU-rW#03sqDF#p~F0bT$B5&![)U.3jHKYzdefB*mp7zl]Sm;9&FcXrVblmG!^U-qISfB*zU=Bi,cfB*p4[G5cr1RwAJfPer1fB*-putZ3/:-R6F00Dph9IyZ_=Bi5W06,!k^Ns9Y07NDs00[&60ssOc0U,b0.RAh800Q6t^Ns9m06+vEL@_mn0075C^M,9i^1ba%L;8p,1V6^[Km.SlfB*zS002Zp1O!4zKtw~tAN#,n06+jFJOBKE06qQx3-cutpnw1X?AHgT[~*aAcmM$h0879ASOA!a-fRPu0004xXaCIr^CK,h0B[?Q0l)wNc./xK^Np=S004l0gjfgwr_%&X^M^cHAOHgnLls~K(x27.,~b]001*HM0TB71?6&rvAOIo%00JNY^Ns70^Nr:^05+"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P025

namespace DiskCovering.N24.Lower.B14.Leaf.P026
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vKn_HA5pJa]yvBpa(~0Z-0RnbXNc$zyE;M02pV[sK6G9^MEZ#F=P,vfGr$/]ICS+U.*KB3sJHR-1*tBRQ,T9qydxwJ75EO#B;^U2E$R9TxI~a0LwrP7T5z=18NNb+JFs2unt=R0kr=c9ndkVBpdw!#LL9M000D-L-I&d^0zHK0AK(Ayg&c^.IluDKmbGk00ck)AOHWnhyVaC^NsB^000000000HiXYw201yBFcmMzI1ONa45dQVl^NoP]Qh)$6zXSk6fB/X5^KSh-0RR9lh~ffu]]R30=BjRN^NnRY000O7][Js600UnC05^]sNMcajhr^5Dga8Cc[=sdh?Q*yA02_]50s.lc0SKS~5fC5%=d5w.-;Mv74**Z_0EmD9LMQ+MM1%kUNI(Dtus]GpA?,zuwjcl;]@#Ku^IhFL^NkKo8o~e!9]:OOzyJU900:Mi=CbQ-=8^#j0ss&V^NoEx0096W&rkvY1]eqkkcj[!j.?5+]r~?+[~Uz4KmY@M=IW=aAV2?A1ONa45fUlt]vssozw!V7^DXT?Km.d71a(9J:;8lc00D,$fB*l;^NsA(2mm9l/m,Ds^J)t#0ssIT-0m;;(EtG%27R"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P026

namespace DiskCovering.N24.Lower.B14.Leaf.P027
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.MMNVaasX0PAO^-KzAaz_FsuN5n9r.DFa=vw7ymGyKn8#f6@5e0EkIIG0MI/k4/=!,sQ;C[5KqtnUIA%P02-sN179Ew8X!9$uGVU[Z5GpE0Mr0H4JZc4P/OtQ6[8gL:i[~Lv-pk?KsG/IBpdp*#6V2U=Bi&0egFU1-6MNY2mk-7fB*mhKmY@F^M&zv9q*g_^NcM%zkmPjUElxzivR!s^1ba%Bfao*1&&^.j8z~2czzgwJ?#1.0WlE*5D.$10TCbo5Rw1?((wQg1ZMZl^Nr,Z7yv0hFYy5Z0vq23Bme:c02SZ,B8s8@[A@UJkN?P:009pF0Fa2EAcdU(G(Z4E^Ns01pa3,s^Nq5G36T$f4/;_[5C8uGKmh8ahyVbHfB*/HKnRBT2SXTe^Ns4f5Zplq=DTt34j_*k00KY&]s1B(ZxBJBgUkSk00015A^L.+RsaG5!4e@849LbGfB%R8N.sh&L@z/y0Q3X?]ty5F!~homh(QE6Ifsad007;j^NX_:fCAy)LiJGyh(FMThyVWoCyAZ&5evi,jA8%65mhk(CIA8/U-rW@007gb"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P027

namespace DiskCovering.N24.Lower.B14.Leaf.P028
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?W0R74]pVgO.@5CcYFi$VYxR]$SxPpTPs1B;Hd^1lpB4uA~:z!pD90=we]2A~ZXi~(r;0J:lk0?EQN6=VugzCap+4KFYS3-C*GgmVB[#sIQC;Pib/(QP&wpazwuuz)m-AO/VP05qT@16Bc*AOzRg0c!whKpPuS4fy~xU_9bp^ME.p^KuP401LnWh)4hc2#1IWIDh__^NEvO003S8ArOkNf9DVJ]sIvY5C8)2o4[U+Z1w.40RRAZ2m-UmL-wH+0AT)[0:A),yTAYd^Nr:a001rj,~t)^2o3=N^Nru?000Ib1O#M2@z1?DAOnB;000COmf!#YfB*mq^M&ohk*v#qAn*VGLI3~&.N?W@f&d1eA@6c#/T77L09$vz^CoTB]z4)k0015TAOHXJ2tWZiYk!CU^HL97,~avJMtFi0h(F9ghyVA0009VyQ?W;S!~cdP0wMj/Rv,c(0000H0006e000tTzyx3*Kmb4cH7o!G000Oe00U6*00/.4jd1=E06+ipx&Q@s2#oOo5)gm?*AM:z5[qA/5MchAkpKVj0018U00IC3^Nr/~000pm0SOWSBrY%j0$:0B6+kI"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P028

namespace DiskCovering.N24.Lower.B14.Leaf.P029
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Ws/.MMEMVV*n#$U.XE4+:]gpsSE&pG%KW9AO/zZU-oiA3i.#s29Ym7]*VT!0yAI&].sSrPyvX)0L91yp,:el[ao)c2qgd*K/[z_%1RVC%Zp122NeKgr2rVHU/%6/ieM41U^3uO0~G+%5D,[3E(r$x1oJZMfB*n-0008mfB/tT^M3yv9],U400961]%[-S00F/M^L.i09=*~y^NaOA0CWex0S?EG86W=v5HJ7%AOHU&00Hp]^Nakg^MUQV5eM)8DIfq45yJrj^Ns9I0w4h5+.*W8000q&!2r@%fdBvh5C8xG1OP=T5dZBvfB%S!0DJ%DKmddQ00abO2LJycCs-rLSbH!dL-yepkN?M(0001p5C9@S.?UXA004LY&A.GB5aI$u9;$;EJ,[3+J:UQTiU0rr4/;_[N5mlazy3r33-X~@KuiD#Kt;10+dMxE0i(bB0087b00p1[2+x23@:h1Af5;CT0Du4o$N&I.fPer02mk-8L-yx8Kg5JQJN[rf^C^5:001BFMkN3twLh;gC-$J5uvZWi@kaKQkN=b9^NQhd008Iz9&+CRm=ohVlmGw(^NjUB01SWs0IC2"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P029

namespace DiskCovering.N24.Lower.B14.Leaf.P030
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?MMNVaasW~?AO__qzAeB9$t(bUGM[jTpbuaF0iyrrHOK(ayaLhy05yNk2EITV$v_2M)CT1N8Uyr#.?!1kAOO;:4DtXqMw:-xYqgrKPy?K1fIXlc2FL)[U-[hh14IQ.te@nzSOD@;LBEg#1iZ@F!6Eo000w]j,~a!#1b@enfdBvi5C8xG5C8!g0003X01y9:0RRC2^NoEx^MLJ30015TF.:A7Vdek/zyJV9cmM47LI41-gd!sqA@77mcl@W0Sik=Fw4)FJL@_Z!0!zR?]z3pE.NyFWzyQDh0Ac@O^Ns6#,~!YGc!,FOKnHp701yBC=c-k@2!H?8hyTa]fB/91M^c1T7(dX2=Bk1JkXuLqf8dCWKtcV_vcLdH0I_o)SO5r!5C8x9AOHXYA^fLcpa5zfBNadph9Bf21ONO4zyHWU+#mo2w1i,Q]6rJ~^C~Sn06+o@!2oIiXn+Wa^C!/L.p2QP^NqDU000kvh:Q:bi3k@~;_z]g01$^X00=Lw0EmeIA_NpnfOWwE000D#@_~BljsO4u0RRyZM^c2rzrX_U2Y:(k=Bk4B001H).?n[gARZ(m4*%]T2#AjO5ea~RkY51+AJGyb"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P030

namespace DiskCovering.N24.Lower.B14.Leaf.P031
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?W0R74]pQUG!@5CcbGi$j1ImjEAc52@[Y2Cx5@7ymUtzviG10MG%TdH?,=/Bofa&-g(;05$x85/sQJ6re]a^3W%_2x9.P13(6pqyUtF%~qpL+H5u2pa41IJg5T4$N.)W0LQ2Xv4MohAO/VP2L7NWF!L_8zw,pk0DJ%82tWWpKmsfP07QTQMo0hzgaiOY!~g%p@y5j403i@(AOIp0KmY&+004,HhzSu$+&~@W0[2erj8%XD2!ELfhyVwP00]T^0FZzPFhX]K-s1mpghr3@00-m81P7&n0ssIb^NDSO]~[eMdcptyhyV!1+&~@O4?RL92ngSZ-1LJ-bnyTWzy5e]ga81$fQ%3y&$xg90Po)E00~$C03!eZy_^$h]XPIG0ssI(U-qRF^Ns9L0006%[~qYEgZcyi0Moz#^NO~d00DRZ-1d7.0BPa:0!RqpHNV6BX7~TjFT#8Qga6D#^L*_201*%X^Nknm1XADsGJpNp00Eu.fB?u:7N39r^Nrnn^Nde:[9,(;P%r/w[~VmR0JIOk00xf"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P031

namespace DiskCovering.N24.Lower.B14.Leaf.P032
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%.MMEMVQUE1XAPZJt=hE=^Oke_-^N3HO^LG5#4KM^Z#sIe.^E%B%fYSh4E;?6M[pRGp4KM^Z.?Z;yth50NGXPjG0:K_^3Sdtds8cN#8gj8zBmh]zum+R?X&;mG0BL&w7O)1H0kD+,,.Sf%R%O8-0304d@aFcO]D1&^2mk.gfB*-p0Du4dzyJTZfB*mo03YzccmH4JBcuQtef^Ih^AM]%0RRF2FaRL]^NsB^L-fcC09*tB=&Est^Ns6B000C7AMn6H2A^:rz5nw70RR92#6RIMAO*ktfCfQR0srv#A?-!&/OzFEcmMzYfB*mhVgS^8xBvhD%m4rZPXF)*^M[Fe000~R5dVaP^N8&(W8eQX8-Ae?9smOng!q6QKmdTh^9_sG0RR9VFaQDoP[p6$AbAJ@00F3803ZMV05Jo~?BMjA002Ax4bT7_]Kx(X1OQ+EKmY?)AJQNT0Ej:c1OT)E&j2L=0001v0RQ~x5C9H.^K_(G]B(c+CA.Is0N4Ne02M"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P032

namespace DiskCovering.N24.Lower.B14.Leaf.P033
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c1Q$!-oV*o,$2m&=]-;W/oRlo.?00=g!^Dm5*USJEa05[A#?GE:l1KL0a[d^~*MgX^Kz!!1/5y%2q9*@q:a6G?li(#*THCl__AOh!W0J#7&jz9~:0C-+UY[@@iAO,0Ha6W(+NH@5Sk)2tP005sr00e9h^NTG!^GWSM01Kc0001HY0420Q0U!VXx&Qz[^NdYA^M[Qz015B?32iU]$OHfYfB+Bw00961kN?M30001h00X!Q07M!.NWcI900969000D72mna]0840y0zd)+OaMTD^NsBNfB*o1hychC2/S+A5dZ/J5C0$m6=UN@01yEW^D6*65daYH5CD(:0qp;*03Zag0~d;_009sHKtKm-^4$e+^MwK1]&.tWO#lD;00IC=+yGBN.WBGZ5C8xH?8o,DrvN73KmdFH9jpLIp#3obm+_B*03ZM*0Z-$]/Ku*nNI(DohyVb=xBxDH3%^epN,O]XZ9lNY0FUpXh/f&yE0%_/6+]4q^G)le07ODN01]h@^MC$403aX%)&c,RhyVZlf&wBt000C*fCDr=0002h^Be6w5YYeskN?Jg000mF00IyJF#v1O%mhSt00K*cKmI_j^2zOdA?,v10CeE"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P033

namespace DiskCovering.N24.Lower.B14.Leaf.P034
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?W0Q$!-oasX0A2mwc6-;Y0?Rlo.?L+XiX0M,BU4Hy3;uwU^ke1IkZ0L)+u3&-Z!kJ1C6K*lfy02Bae7BB?*Za=bC7EjCp(*dcFR,-X#)HT_87y]k?3VwhW5E4iL0Azp*14-r;HDDP~@yTo+GT=MJj7b9zhyVZp^D68$0Dv#/^Nrw*^96l700^F&^L/$Z0Du5TfB*Ri[G?1k1[q%LU@bx:L&N^;0000D01yB2F8_cXZ&,i-!~FzA0000@0RHKOU-rcl!2ui9cnIPDh/70hW:?3S00IyIh!)%+SO5SB0x$q#1).?I^Nr*=U-qHS]r&.m@V=@l=Q8;i6/b*nU.94q^G.Bx0Du4vSO5V4fB*l*.RAH95Qv9/^22RBgyH_H]CEHehL[]UfPeo0s6+&70wDka0Ll0uuD_Q3hyVzL^Nj7ntN/29,~azH2!yi10jK!=0wEPdf94-e[OW]75fL8$0sR011Py7_JOBU403E&GAOZydKg0k-^L!0S01#(;^K/hghOmF,kc.!,^H%L0/YRkRgaku:3sgV?^NH!6]==Y&hX7vxfS(8e0SEw)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P034

namespace DiskCovering.N24.Lower.B14.Leaf.P035
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?W0Q$r&nasX2[2nI)B-xS+tRlo.?^0IT5]vq?V.N#nVFa,d/08]w_1uy?O-Q)Lv&.8]T0*Cq$Fn~H3k?nM*z$O;1fHDD)CKv*oGJ,jP7y@RljfNmJ%wjkjfEZDr0:c1OU-$6i4Z]MV7*G,=ivYrapbRVln1q9W.3^_72mk-45C8xH-s78L^NDSN0vrK*LIQjs^GXdq00rOw5dhTyz$*]&^6%^CEC2*IfB%R8kc0pi02lyX05I1Ga);X[7XS(8&-Q?80I5JAHNXG:xIh2^fByi84~hT/fB/Mm,~beO01%M=?NVls00G.on2737^EGulA?,!!pB)e#^HS^MR(Jm)000V,]_AWkR3HrhhyVZn=Bjb;^Nj3N000EM]6t0^4Mto4vH$=92jBhN2^)nD0009(^9[B203nZm0AT.C^NkRcEy_?)vGV~DARqt)l%WAK;*52~bHBL]24j2vclf7Z044YTnQ-IC8r_c%M6:_I3[fKSfB)@vOF$9F#DC005iLXo^Iz/$3U_[Tpa22=^A+w448MQ:"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P035

namespace DiskCovering.N24.Lower.B14.Leaf.P036
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M?MN/apVgO.@ARAX@=:swFu-2sji1^Y,07$;2zxxUDzwH1TATt11GGGgTfDK:&lz.?#U.(EP0dM$5nm]LvBm!9gKqHU^u@OA2pb?FZ0]%b&g?hC],!B(SOtM%I1lQmL01Uk#7Z;J[00mxv1&^CUihwRKNH@5Tfsl!K1ONsj^Mb8B04P8I0Kk9%5Qm5W$bbL.fB*-o^Nl7G0005skcbTP03q-y]~,Voo&W$H00IC1lK/t[00/-5]]R()5)cso2u#obzyP/S;wlXn6953sfB,,KzyJTl^L/-&LA~:TzyJt9AOHXG00aYIe_DSC=IV:^AOZjX03ZMW=eu)r@rb3Z0Du4vhyU:afB?[A/t48e[~+eDAlyIy^Dpsm,XH(_(f^Ni9smR%002S&=X,Kj]%[-4?gy0_FaQ7l&wu~[fB+Bw009610Ynlg3j=FaID$L;]~g[]o&W$HBSG)~]KNhT1OMayL-yel1GE4D02_ZE0pIxmAP?7$fGq$3zzER*0008B0ssAg1ON*F^No[]001NZs?ne(0So]m6hHs~i2MKmM3(;CKm,5)L-wH+0000(0DuBO2mnL;?jp9HAUps6N5B98v-Y7A00"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P036

namespace DiskCovering.N24.Lower.B14.Leaf.P037
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~lx4R6[:oV*p_A5Dhj~$wq)?h[.NkCD3Ea0%,sm*Z/hpKnE_d=&GTIg1rEP^N5XO2ABfk#sIsJ0FFQsxb%QJ1BK/QD_bJqZY;Y-3yDAo0A0!-0[6Q]SpYL2pa#kU0[Y(=UqB0x3F$yMp&-MTLSkj603ZK_0ssL3^NoEx0099X0FV*=5e*-!&-S4c^Kb1z?~eAJBJThHAOZjY03bjA^Nr2o002OL03,,N;N78sXaEQQKm0%eEkFPV7k~f&000mH]&)ZTAOJhRfB*l?d-mZK0001703ZS@0gDC#fB/X9L.9gL%s;^k0f%=006@o%o]#@t^1pUG02kl;06-(h2!EIe7yy8P4_bjgfC&fy?uz!n01lGF8&CkYi~s,t0jUyHjT0$/lK21r[~UM4fB*nv:=gyU&-(mg00y7[hyXarNPqwchyVzPfB/Yy^Ns4]03s0&L~vo;.OBdjKtKpT1OS8t000Km0TBp=0TB.u5eWbQ5fA@Y/Kuf?=I(Lq^Nj5^AOa#0gZ:Cw1bhGh$N&I=fCvBo0005O5fP9O5fT3^^BwLz5daV%PyqrE?h88r!~jo20DweC03s1U7^vt:0FZyr=(:XK5C9+l^M:s]6EF^^]vaYF03"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P037

namespace DiskCovering.N24.Lower.B14.Leaf.P038
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vKr4R6[:oVgOP@5DiCgiAMlvt?hvY]Dv(?STFvJe1Ovc^N3AH^4adE=qjE_?nmCBFBk&DYJfC/Fa=Ll0;B^*3vvL^HUOMp0i*T]l;r7=V6IjwEQK.O/mBwnl0X1cBmh[^P!f-:0Lp+GXY2v1fHaT,%p=E8B1_Nc0U,aq.NyKy0stTX03rY47+;Y,AOAuT009sY01?NB0U!VnKtdA$^KvaL06+jkOaKHx^NsByzyJUTq5ac~^Ns8v0000Vh.^$F]=;(&0Jwku2tptLh/2HicmMzZ0C)fX]ot4Y^5gA/Gk?LIU-rQ=fB*.W^L@QCo8Q-_]$&6L[NRMJ2/D*=4KM%!0RR302mnCW06#zg2nYz;=PK6oCs$wt.5[v.Uw]ApAP?CjNPso_/!gj3=94J&&Hwq[Kac.ctN/~[^BwKI1PE(;hyVz]+&~)t1[hxKU--1!+yX!T0jdB0=W@ht]sK6E5Idj$cZ:jP2ETv*00KMT0U-4S!3DYihll^X1-][e#7Ktm^A2=-Z+wUU00-mG2Y:&F4vl"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P038

namespace DiskCovering.N24.Lower.B14.Leaf.P039
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?M;MMEPZVgO.@-0I=Lenvb3Lbw3;,@BUA[2~#p^FZyF@FxNN%mHHmfGijO3g[o^z!n4j0i*%gEg%BaOagI$kOiO@1mgf(3s6U_.?Z;I.3ItW*vP?M5CyR4U-;j$!~oM9fEgeH0MdYz4Oj+LfD:O_,@!x524*23PbAUi2mly_^Nr0,DojCeC!OFzzy(^Y00qDQ0000b^NqATfCy,RAh,Yj^Nr#B001aI2naxc02Y6U=BjbYA%Fk?zx+f5A^em]1:gVVXOa*Aga6D#^L*[501*HHN(c@nMSuS2!~g%p04;wR^NFr(y^atI,~Zqu5Yq;(0FnR=:mC3AW1s*1WB:o-zyLf$fB?uC00aafzyG*M!U2:IKt/!([?3Ni8ppr;GXMYi^3,WOPlLbz%mfIgKm3eGA@8/P]Sg8!0E+g]=eP0f0xJLw5rzODoiG3Z4~S;0AQ4yqHPi3?01-:c!~w5_Jn#Sg#0a1QJd8*D#3X.KL@[1wOh5pD^HBd_000sZ0RQ-@5C9MW0uulLtbhOj4_bsnhyVZy0jNM4hyVz]C@oyAh:Y.DA=F~YApj8p0015T02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P039

namespace DiskCovering.N24.Lower.B14.Leaf.P040
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv9u?M;HA5pJVgPeAmB&^5HzObc(n^mp/L+eHR_cd)0,wk*i~so-FaMAMzxe.dArJw8C^?22pYXAOfKC@!1fl?jMj#Rh$A;CMF@DB1KL&sb0Y^@FpFj%;8~cC)uuQxp02C3#/^BL400bg8005H0A??C6.q%*3&j146=Bbbo3X_j0TmS$7gaAZG00)UH0pI.ILLx8#^MH*!yVM]5j/Vqrh.JdA^Ng[Q000Yr-v@]X^NKaQ@HX^[h/@atwI~4y$N$WTfB$d=02Cn:L@h!p]6aDy2tT#^00O)K0Z0G/^EvN-40r!O^MHRmzz6?T0H;qI00Eie,~tc-08kzO0:lYG/&yJ9fB?shfAm2Z]/fgsSO5Tj000pHfGB^J]eS/tkN?Si0mX"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G03.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P040

namespace DiskCovering.N24.Lower.B14.Leaf.P041
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1@K0v9~lu3L_Vi(bO3TS5Dha[=Sc.;d19q0Qyw4.kAMNZ0*kc!:mVMoPl)-g.Uf[y3I4zmio=6eDEV?5^L8_[8,M:x=BcnPh+04f7?lDf0E:n^1jqo-1hPmE:-Llr1TFvuU4Sygm@djVpu7Ls9.c!]^N0pq0_u^iz%Oq^h%mqUpaJ&#$PE^&k%$A^1Sk3DI0HL-0T&wx]qO&#e!M7OfneAG*_hE0pa1^w00036=Bjg55fTj)BY$776uD+XNbmpvU!DK_;^@JjPyiro0u&/miTD5jzwih)um/YD&A)&@4Zru#].Z)F5NrX#=%(S@fB-Y32sS0y2kF1;fI+Ya^HsY000a%c00F=+!w:)X0000]00.jA]DqQi,~u2603rV+KmX~*0Rv^U0018V[~(]S^NVda6/DDL^NSyb00Cfs08-P(]yG2v1aQCqN5B98I^M)efB*m$01yBd0RQ.N002;J00X[N^NmLwKmb33^KxlC8$ZZHFxUhL00-w#0EIsMjHlOtiw#+bp8yDmU-v1O@y~y!000W5002qD2#CkP0Enky^H=zh[hF-XCHo,%z5oC?=E]-.f)Wd9mw*5W^Nr#i000qz008HJL.A-)0EtKN01o&700Z~]0tUgLUkYFW000QS001gr0u6(_[xF2E!Vn3&01%M:9CHBxgbwfk0-lZviFg12&+rH~umA=E&A)&@4Zr[,0D1fZ5NrSd=%nGDhzQNS0V1W;1ZvO#2=3/O]H6c?2-qnSj[#oovk;)$A^gUf001T6A~HGvBqM;%=-%=pALb$dp-SU6U-qE[,~a#^0GFl50Y,oT2?e4i6nFpt57-08fPeo%fB*P,^AH5v6#p-(iTGjwAOTsB0B!%a2mk.31!hGiBz@10+28&Ef4Be]fwH@602TlM1Py/y]ywY#Kp.[ZVj:6t0s#YL5s*Lt]s-(#03aZ3WMUu+5CH)L3x9S"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P041

namespace DiskCovering.N24.Lower.B14.Leaf.P042
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;GRy9T?o7RAnL[V*n&Yz#lVJ1Jdq~=0OPr0@*$$1h3,2Eu_X&?;E/o1p(#%]XryvIRGeM^EK?GN5_-N(1j2K?$,nD]Y)o+$O4h~J:.9d2=nfjG/LNUQvHB^fDK3h@(I:[VvqtOU:^w:]X[5dSPhc=1Qap:G]6]$8wgtj=U#L^gJ1#rba=s92pe!!]=Hv0000mC01@8~0T~Sd5)i/v4,WtUMrZ&4gg*#G!=xvDo!^fi^ML(3]]TdKfB1.v,~a$Whj-)tEC84L@y[Ca*Z/;l]J,EJ2H(H[^L6Y!2sZxz[~L?]z(Kd~zu$O21OyGg]yq!.^H1$H0003G0BoZV5C6]qfOvoa0yTIF3EBVxBEbL.C*S_e.?TWx7ytkD0001P-DCTm001H-y!,$F=Bjb;[G?PngdhLc[~U&JfC3@W+D!kfrT@o[&%giypa1])=Bjex17r_101fAWFaR[wARXWWzzILRzyJUO^Ns6?000CF^NcPy155+^fFFPW5CGH:8vqSf0B;K10s[Rx06@r&.^F@SfB(z::-S,w[~(03@yik71B3kE,=qW),_~q0TL1zEHUi$;]vY=Vz$gCy8xt=;0cZdS^I7dY0TuuM[AhHrFvAc31OyGS1N]d&&-TH8U/9z_-r=Vw0DkcPv&+B$hrj=V4S)bY]s067=CpC?0A&iX?Rxf_O=aUa^Na6!^L@jE]opOa5AX=!000#1bVDxyZU_#X9]:LV!v6r4BxOSnQ~L,+yZ]750000SfB*ko2tgF!ar@Yxd-kPQfB,f=0KkE?@%A_2Z~y/RKmY&%=DLFV^Nr@+1R+NY8@9-"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P042

namespace DiskCovering.N24.Lower.B14.Leaf.P043
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;PXz9vKx7LsTXra]y8[pa(/_O3DQQtf-U)]]TPqXy5@WQAiU/2C@f~l=vsLEVPyti~rO+^McVl0So[70r0QV0ZKpu?dJyGzCa*fp$I;:JHP*51_+c=%Wvlp1iyrP1ONm[unrv]0jEHe!WI1XBtQsX0W.&iGfwA3=BJkI0loj^04zcoBpd(qqyb!r[,oNu^Ih$/Uj;4RV8#GHCIx0-006_qARz~S0wO.#^0Dn+jsPMbr=(,L0tnDG8eRYZ@doyuW(WWO;*IS*@J9Bax8Q&O=BjtE[G?0[!2kY#0JwJl014m#iSYjs7620WkKhnvU-qFKW556aenbQe#sb9v.DdXQBHSPU7~$REfB*CZ0Kfl#-t&8J@zIAD^Nr!j^Nn,U00;RK5n*=$5S-)K5gafPk;-T!PQd]Y0En/b0TAwh0wUZH00sU42#8GZh/[Bj0eJWTA~U.dBI*5P&-S4i0ObNw0;+&qmfipW-oblZ3jihlKL7v#FaQ7f=Bjc1^Nr:^02?/*Tmbw400xs[-RpQB0Eq^xG&@fY^L1=Jyg&d4cfbWd5P$#xLDzr+J]^w&umCe3^Nj9Gv-q=8@ymT?^9F4k(C[2M0lWYJ;*qfYLLdMW]_ZqPKmYz/001!n[T[7Mj7R^OpMC%g@242RRze]u0007[^NkYx03cWY1BreB3vj:y1o!]^igplyrT@o]JOBU&]4o#+0000HfB)@v5D+nt[2Do@zyJUT=PVw$BlsczJ?&y9007pm]sIhoynYnH00=a60S~bzkN/872fzS.6)k6"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P043

namespace DiskCovering.N24.Lower.B14.Leaf.P044
open Exact.Certificate.CompactStream
def code : Payload := ⟨273, "0RdA(3j+d;9T?o6LqsDX0]_xch:bK*)Tv)KzI[Yj!G0/O0F5vdV_HPJ]xO#%eZTrI2/^en00RH[SPz0y(f^Me1Bn1801G()2-PtY0AKxJ0swjP03Q7aEdT&W&-j54]SXPx-rt*M^8fuS1T_!x[alVQ2w#N[ct^sVF.F6$,~a%5]vrSM1V6!lQ2rzU0!yy_9i?ZG(!l[%fCvZ~oRENl=&G[A^3Cl70Wg36M!UcOojU^T7k~hP8OZ.u]_/oOL7)Hs^MCC8Km=.Pft,K.-D7)C^NlS700BP,00aC0Vk5rr01_@p3KxI;250~P3SfW$2lxO00h#~+LO+54n1B5c2mojQZxGM?xVyjrp1/uzAAtaY]*j1)3%mdSga7~lKm,5&0RuQB!G9lu00AYU0g@Pg^NHO&GoSzi7XTO#13vWlfN%hTe_#Xq0a_0l5kCMC?FRCm69fDIN5A^4-D7()^3(.kH~-1#L-nZ:fB*mQ,~a)J79IctfB-YYwMYOa^NdY905AYs062"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G04.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P044

namespace DiskCovering.N24.Lower.B14.Leaf.P045
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?W0R6[:oa]xj$5DiCG54VX:9-mB-fBhNh[iucdpaUEK0)9XSIsh=C0Ho3YX__-R0IB,[]su3o]1x8[DHKX0(O9Zfi.H0/7]O2hr~!n)Qh*p,-1Co51Vw,_F.:;,Pza3x0s?2y7@bHu-sB)plHibUqHfbB05$*q0006^1O!C.KqLSFEx,T:A?,pUJ?%mk00-/-0RWJg-MUUsKmZ6o004jhNB]rifB*tO0RbF-AQB+_0wsn3P9Pux2nY~:^NrpU0Dyph2n2^TfQJZxVTb;#^Nr0s00%?W2nhH9fJuk^5PApzI0%3U0w6*G]r^&U00JNXATlB#18JBd^K!$y06+kH.NydjK!5_P2mn9-Kl_g$06+u@2mmAi^I=$#023Ph5ySujA?,sZSRfz)+du!R]y+c#000HwfB*mm0RR=40ssjB5CIVY^L+g_=Bili5CD.y01+Ml0FwX#AoBnaZ~y=i]r~g(0p9/p&jJ7tAOHXY7,Av/03rY)0zdyC0dcMX^NjU8fB?sh07(D]5P1lQNC/3CfB/wy?n3sJfd2pgfe46z!w~@R^NQDsRDb^=01yB~0&xHUI6wq^AOb)FKmY&a0006+00A6)01@^&1)g94]saI31Ox.sKtM.UhyVZo5C8xMq5uFL0000X^M!C6KmZ5#^NcM,00e*k0!RP/L&QV;zyv=5^M&nH001^;5kNoyKj/aL03sj)0we$OB0vBj2q/"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P045

namespace DiskCovering.N24.Lower.B14.Leaf.P046
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)BLqj7XV*o,$2nJSWd[bi0g/hf#-vY!m0Aery,Xs8I1xMHbnm[#qBQ?jx?MJ9;05JvsF&uz0R0T/?NDQDTGGGc%NTO5$%EeNlOaYA*r2rVg99*galmKF&fKaFgDS$:jfnjhC3](S66a)icAm5M@W:O[/e];]N0Js1M6aWH3CIA2bU-qFD03snG0wN*C2may!1~32#^Nr~^000Sxh/iDc2AN/hKmYy+000C4A[w6YA]rn9=&EuLAOIvE00Ke)cmMzPpTGb99smFTAOHXWKmY&+kbpri2nc[x^JVQt^NQ?^00VyiA~FB~.:Q6^07yUf1Rx8900Tk*^Ns9u00wRU153aF073!)^Nou.000O6A^nuh,O8PUd%yZ001Q9;5CBG0kN?M;009vH03F_[o&W;O/KufyzrX+g@kaM?kN@6v009vI^M3tJhyVev^NsB@fQZQM2#Agdf5;CU?MC*d0suYVVg5h:]D1%h2:.]8kN?MxKp+7j1V8[-:-L#f]Qdv[0CxZX0TciLA?u.h,~a#s00]?N$G[uu0WlC2h/^0X0wa&%^M~y^AqWEpzyL%300ck-]@p^J0T2,HApnp7&aVIffPer02mk-8ghT/-L@kCQ5DmZt^6l.UAS;fWX+Q/dKd?*L^J_k@2^xfDF8__U0003H,T(j4^Ns2r^NsBb1v"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P046

namespace DiskCovering.N24.Lower.B14.Leaf.P047
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj/[L@-DTV*n#n5Di9Vi9rBpM*tsh^Mn;y0MVaUD8LlR^LQ-t8ej=bm-#.a^EmB=8GtDZ08)*FrvS3?0a5G$%?(9%5t]%TiY21JFjgv*V&yOe*ajK?0H(kgAR17p29y9^#ei@&Pz=*m2+o0t-E,;VVzUnt0001D,~aPn^L6b!0MGybAs@$%A~+xb-s5]w=BjW5000dD^Nrs/001Tb02*Kb8q:f4,=pIoF7N-Ux@^%xWuO261R@ELO,JxV00-l~^NqE.002M#02n^300+PT[M:_K[-CA9CSU*m0RQ*?00uAd0Qi6W5QqQ:AO8_7k*)vcgS,%11VX$O]y+c#1ONbkKmZ5-KmY&n0000W00I&OKwtV[Kp+4B01$ve0SE^y1Og_kKtzN9Mo2&aOt3%%^NjI700ICX2%rK04G-hU5C8xY00aOX00-nD,~azSqu:AkH~-(p^Nr-]m-e9,004l8Y#-rA^NY;r^Np[N00E!B1V%srhg=*L001BW00ICJ^L?[#^KJV&000yHAR1mE^NsB)AOHXcV2Fss0Dy;6]NuO)2mlX%ArgQAL81U4A?,vcAOJuC^H1$wApim45C8xE,~a#_0000X03ZPb0stZA^Nmeh0lWX?0_pWkjEDdLxafd=0E"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P047

namespace DiskCovering.N24.Lower.B14.Leaf.P048
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~u=9L@-GYasX0Q5DiCQi9vv9BLE+7GvyOW0c,#I^MVx!2A~5)WB@ZBP!yB_Xb(sOm.pr,fDKRwC+Gmw0JNwGG#CF*zCdaKKz2X^tW@!$C8EJxr~r71Pz]g)0y@X2F:DH.06f4e1KI)BY/8_DH_xujfSHI$06]fq[M:]!00!RwAOXAp04u,%03,kc1Ux@l:-M2jfBfJ7^D1ad01of_03m.;1V79~.NyRfzyL=8F#rHPBY7^Yd@RUDAOHX)07w8N1b@rU009gD03tvD0VDtbA:sf4AOHXW002M#00aO6^Nr?mH,HLH!QvtU03rfM^K@E@KmZ5#jpV/xGJj!+00=8l0EhqxTtd!(;*IS*2:*PlkbnpP:e+w*@y7O;0000k01*(70RRy5hy&38^NsB]0002FKtw@yVgS=^0l)wL^L*@*9dG~t1OP,r0002//Kuf?2s69;FcA/f7/S$wAt4X^NAN?MKmY&)07Lua]6GLe0RS8S5CB:tpdbJufB*mo$G89RKmZ4_AR,XJd:,NAxBviu=Av%2hyVZwn23es]*Q2fNB_hcKtc#2V@bjm0fYa(2tp75h;oEXNq@(VfPer9000Q"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P048

namespace DiskCovering.N24.Lower.B14.Leaf.P049
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?Z1L@]MZQUGE@5Cuk1ib4P/BY+RL6U7X.0OJ4Zzv;5zBTxaLm-%G_09yb00aO8@aeyr#pchO609%j(La+qmx5x!h0Mh0FfWN4w;/3I^3_6cpE^y6FNfgpyngD513kU-9QUGLtPy.Q/fHhzlNdP9jfD2dyq5#-EkZ-HVvjY.F^Nk-#^NO!K00Vdb0ulfK0wLl6@8.TN^IUB+004J;Ktc$:0USTXzpwxR007tj,U1SoYp;/e5C8+aKo)/iAOHXG^G)qk5CDze^MM6C2Cg6f5C8xGm-e9,fA9c=)Bpv5003YB00Kk+^Ex4X06+pC^Nou.^M^ghA(#LEJU]:d^Nnpl[Hf~.1[hxK2tWV-]D1%g5I@LaL-wN?0SVkc8vp(f1mT1Lr+=!Q^1:_W6M@H#fB*yl^3.g;fBf%%5J3uWpZ-P1h~F;8M,ToO1OL1PzyL=906-.r1O!CDKtfCa0MrBkLI=2))I2~yfF3]q4PXnf^M),vy8r,d0EO[Z5fFd=8xQ]gKo&p%-3?,$1RwBKLI5BD]]]d60we$bB0vBD#sB~R00-n$02qKs1p"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P049

namespace DiskCovering.N24.Lower.B14.Leaf.P050
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x^4^L@]JVVgNH#5Cuk6ib8,WVSo:_3F3/X0Azp#^Md~#7U%%Q27*3,/8y)c0y4k[]agi&DgZEFKn6Jg0YN_iVDy01bPz,UlL/(1D3VB~7.95#g#h6^Pz;^PMty)#I0p%UfN5Y=6ZinaLBB).OuEa004PB@0W3fS]jmTL3s1kl009U803iTq^Ns2_00E!=0So]=OLzbPzyX8+](t_cP#*vPJOCg8004js01yD@0s:6)^NUYB^2O~&^Ng)K00KXM1bF_e3r7qDhyVb9060JcZO8xwKmq@906.Be,~psW@.#TWIDh~E*dhWv]Qx5gL-/13MhpN5(X3Jc02]sk2S5OTsE@~vjsO4ufB*mmfB*n/00Aa:KmM=*000c=^NsA;0UD0a0O7#?+yDPD000i/[5kfqM0fxH!T.mQ?N(Nw1D*f:=Sp$yhnRqf000pt^M_T*fB**@2#D~EASI9CTOk1IfKbRl0#E:m[9K09On3KpVgMo]0NDTk^Novq,~mAY4,pX&00JUS^MODf001BRM0i9XyVLs2AcJ%c]*^zv0(._e3IG5AlRy9f1qcIzB!B.@0ssI2"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P050

namespace DiskCovering.N24.Lower.B14.Leaf.P051
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr85R,[Q$!*jasV;#2m(i7-;TedFu([fDfL9m0CNBO1[GeCV~@$scm-$20f4]h82JE=1p(0jP#Y8n3;HEn-]nKkNB~LzgE)W-QKZpt8trDQ6aeKmpblsU0ipmgm-lG:0KoxJDkujE#sE0LkZ.Gwu[e:.#32AC1AqVg^M~y[01yBF1[q%MTJQh:Z~yz$]k#AE0Pg;)0;z-d[rrTn0Oo)H/l_uY=Bjb+5C8[Z^KvA*@rL&0KmdLJEGz&F,~bE&00BMU^JZ-z09gP3@kaJa0sr^H0FLkgxBn1-xIh2?hyX^c?eun+r~ncF0B[?:1$X[cKy&~kzytso0^).8)*v@l20R1*01u_Czy$~ZXLtYj2mk,P2Pl957JvVM!vFsORsc)/04M+H0T5Imv+w[@0DuBT5QvNb5S4%c,4Xx+1-78=$N&HU7yt,@0003P1OO8dghXNh]H#C#7/Qo&5C8xGf&d~N8NmSI^Ns6#AtyY4-sO8y^A%n?]^CSS25.lW6951JA;5%g5e[5W08@D"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P051

namespace DiskCovering.N24.Lower.B14.Leaf.P052
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr77[B&RYW2lQUD[WAPYudzAfMjN;ZVaWIm]t05yOA=qhiQSN&/L$PJ(a=#p~8e@E?nBWM88vH&&wC/yBpffS%eSpRZ5ln7%002=FClSlz6wVJI)#kAOKk3ax(0C[Xa4Uhq;kO7ZS0b:IRN.a*d2;qT=$_saV0RRNzzy5dt0E9$G^Nr8?002k,L;nO!1VBIlBtQTF!~h5YArTNc^Nk)n^NcS$006uH2!wzD0qA&u.RT&j003Se^Ns9mh/d&9]8)dO2mlEGfB/vH^L]U~qM!eR^NoUB001BV8zvwCYM@a0000Dt000qq009]Qhy&2?jsO4q0001&L[Dv9Ktw-tx.mj(1ONnozyHVplt2Irh:QRS0T@S)bnpN1004LY;g9YR[S1Zx5C8%H001BX1c)L@V+a5M00aOa4ge&g001NbzyQ.40EGY%]vZGnzy5KJ0E7TX,~iIZ=c1Av0Ei0*00-kgrGNm4pWy=n^LmXtng9mh2!MeEhy0&@fCvBq#ee[9fdB]p,~a#l00962^KI:J073s51Rw$c^M6e^03rYX.]$t78w30QFFA?40--G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P052

namespace DiskCovering.N24.Lower.B14.Leaf.P053
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Wj%,MnfVVQUEklz#m3Xc$7c_qp$$[fB#fWzy6T*0Mh@am^zNW7yniOKxu#^moNoB[]?(SBTNBHxqvDB,%S8Q%wP%~fG83GV5S7&N[)fP0f#FUFhB(idjMfT1[+?GkOr5q0ZRa3U:XTf4f%j5C1zX@00IS;0OSAy[FH.,FaQD%002S&pa1]*/kNdj8,M=*=Bjb+hJXM7^MGwV0Ac@CoIn5oZ=~Zmj]pA)01yZO^Ns1[000:O00$rdBU[[#^NKAzoPa.X/Kufy+rR(+fB*pL06+srJO9W8%pd:&xBvhD%tQW0kN[]n01/1)6j1-Y2mmAiL0m)s^NsBy0000F08wiY^Ns7R0000V^H,RD^Np[N0Le9dKmWV]1^R;aKtLe;FgySlzl8As-6MO;KmR,r00sa6!9V~A1^hKn^Nr;A001x#0ullM]y+hM3--j:fCvBp[~U%x9]:It03iSY]D/*Z&-R*.0wcr#AOHdYh))n9XMhM1]~[oJ1@S?9%fJ8t5CuQ4"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P053

namespace DiskCovering.N24.Lower.B14.Leaf.P054
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8Ws[]L@]MZVgOQ95CukNibQ_YqW~Xo02LOh],ZuJyucQ_0B:Lf?GE^?0qQ?o]a6I+DS#^rFa=~)0T_:FSoDC=0l=PBk^~6~ER]+mGC&2L-]aIzP!W&.k?m16NE1u_04#tP-sD=%vjC890&KG;dH4tb01yAc0RRAi^NqDU004jo00-np2p50&P/Ek.00O[NcmMy+.G/s=2fzRSOaJ=/KmWi(1OM~D^MME)001BV0PqPQ4*;L.0A&CW^Ns671Hd4EJOngE0JH!A^Ns2p0000F2zUem?jjKs00Zy-000C)-38fC]Xzf#yZ[!s]O^w.2dDr403HGWMzbyg^Hyy;1PFi!hv0wsfB*l0@y6;E4Zr]MAGiPjq5u8;0iXf,00+vzJOV%jz(f4R]y+df:-MFR007@r2rvL3aQrXuf&hyrAOHUV=Bjb,Er.fbfB*mw@/tD_0Ed8w^IHhKfB+BgM]$4.89%VV00=8l1cXI+h(Q.th,iQaxBvi%0zd!=062yK/l_o!fB%4iN5D6Lz*m4k!GJ(Vh/2e8V1R&(00=YP%m6Zo4k!QrHvlDofB-9p07t,AtO2fom-ZoCfA^Q0d-=p=fQSG=0Du4o7yyWX"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P054

namespace DiskCovering.N24.Lower.B14.Leaf.P055
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%,MMEPZasX0PU.XHFzDg(qN]j$~?oPt#paWO[0BFDd3kCnwZ-%:bKpBhy0eJvo!2Jj[pko*U0BQg.7BB?*+.,R$ET5PHrUO$Tw6Lh8&@MjS7y]k?3VwhW5E4iL0Azp*14-r;HDDP~@yTo+GT=MJfJT!KhyVbH00=8l^A+txKmY=O^NsBO0000F6Z&y=AOIoY^Nb5V^Nn8V006uH0RLV90)I~LL-wIhzyE]47vKN+yo3M%5AzTa01**B1OM@6KmZ?BFD3v0hyMsffB(&?5dZ)fzyJh72m-L95eNV/0;@dQ=BjILA[k#xA^d[F%pd:)1#tiW68Cr=0051EfBb*^00-m834j0yf&c&i^L@0:]]Q&z001uk^HpU$]0D#khL[]UfPe=H0BisK^Nr/45D.Y6^I+*r%:V^U58wa),~a#s5C8x801y!kSO8=JfB*jDAR#Qb0BQa_A@5SRn6@d13t[];hyW9SxBvhE2Y:w90SF+015fb)9]:4(5.G!sst?DWz((/[0EmC?]D/Sm2mlCwfB/X90003A0007D5C(.d"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P055

namespace DiskCovering.N24.Lower.B14.Leaf.P056
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9TpM~R6[~rasX095Diyg$wh!=k$;_k]*s1S[a^TuPywL7fGh;71-2!8wg3GvAP:d:0PKK0SpRZ5kOyM[fDKRv3B~_l8h~Xmi~(*yK@0*p0?cAtiXb%=Py!pvs#sJ~Fa=Xq6#W1$Fe-V+0V-sr45$I6%D=[1NH@WbNs).&^Nq!C006N6004pj01*!m^B(Oy0RRCHZ~zei0l)wL07C!(8i)9R^Noo,05JdoKmoZhGsGYO2Y:(04&/Z9c:nd0^NH@/01$vL005W(]~Q1S,J$:g001EWKL7&I000&Mpa57r006[X0JyJspa1;sKsOK.TtolN^Nig+E+K7H*Z:&?0Dt_$2mk~C00h7QN,qEa^KNZu0ziNN0C)fZ%Rm4C]_C0E3-+%PAOIi#2mpxe62bwN00062000DlAQ;,*^NpU[JIUeSN9F.^5nKQO06*]Xh]9k%P7mma,~XHd03ZMXtUyjMfB*1?5C8zii0lCx0N02BH~-/(5f_iE1hD=x5B~8H36KB_KloxJA?-GUAOau&1SS9ip#T5;00G"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P056

namespace DiskCovering.N24.Lower.B14.Leaf.P057
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vKx6L@-GYVgPbQ5Di#ZiADfuVSo;2M7f4p03/[k7ym,Jzv/)qjW7j(CIGka0M,BfNCFe+1%Ny0xBo3LAQQ#@0W5$[5y%9RNdBRq0yw_HzsLa8qddp_.zlH&q9~RM0%!06fCfI03yc9^fC8UD0:_mv#XuJrNH@R?Nq~uHL-wIH^D3/801N-B]~RCy@$BZE=Bk41^NrwDhyVZ&]z3o]0w4k(BmeRMKmZ?B01f~C00:C][:+53AOG@^WIzB0zyJUP0H?n#01!(6A^L.+CIA3H^NsB^fB*N02mj%ZfB,,M]^o:C0s-U3-2-11uK)l6^NjI500ICX24DgJ0BgVi1K.BJ00IyI]KNhe06.6o]?[U3A?,yr[+$Yy$GiXw00aOa[w#[93IG57014p&UH^^9]&4@W^L@0*0Jnet1).-oyg;oS]g4t-2:.]8,~aOP]40nJ006tdFh~bztndLM2m_NLfQSGA-eY=TK!5,LyZ[(A]]aDP0ssI(U-qRl000mO=Bjc306.pr2tXtNgakwY1e8Dk^NH%5fAm,TuY:[x,~azOzyJUDzyLre0q"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P057

namespace DiskCovering.N24.Lower.B14.Leaf.P058
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr8x^4^R74]pV*oN#5Cb,5i$-JLs]kKwN7aug1kwNuU-i~A035&.$N/7H6Z8TX^1^+T48Ru[Fa@Lz1abhD$D]$!91k!BTm.x:nyp5Y0?w]mfG&231.uxNvH)g4Kn-[x1:*o+K7bb:6ViZiLP5WvgT%]C0Ac^OaDa]i0Du4g)C7P)2ABwd0RRvY1B3o:^Nbl:Kp/nr2sA@hoB#j:[.7t.3%~#W20#D+DLVuN004jf1K.BVU-sh=,~Ipr03ZSd=Bhpo0C#[.^Np!^^Nr6tKmrH9ffGys2:?fy=Bji3fQJA4rGNl]4G.9l00ICa[$(8z04/=$0FRgeM9_~czyJau5D+mi]@p/G0@T7K0f+zqMgK7oKmsBl0Eq^%L.E]J8dv~GApJ2A000022ml1e^Kh*?]73))NW1@402lwpUQ#K55daVXAL1ea00IC403,kM]]Q~q0SEv9!x0),]n2Fp0H6RNSO5fsfCz^10EmcakblSk2mpWp##jIe0000100a*_fK&tkB:-esz#t;bKmY&YKtx7F1VltI05e1YXaE1~0000Ss:r+m00AKY07yVe1B=^%m-eAkfB*/80UQ@r0RR9YumKPN[XVAU00cxsL@g#_L-yel09*h30Bph#L-t3kfB/Yq^M,XqL-wJ]^JO]-29["⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P058

namespace DiskCovering.N24.Lower.B14.Leaf.P059
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?Z1L@-GYasYBg5DiCgiAMlvo&Y_IpO!5[3kCntZ-%:bfB#GY^LK4&UN8lVKSB)v0[Y(:2B,r@-]aMfKrEO90Jk6wvtS9v05rc~QlUtxEEUSd1(2jseE/:nB#-0V$p980lmw&zz%rl)HTwW+z#2#aViFDgP_&=3009sP]t*EX^Nq^qzyJXD]$d~y03re(1RxRsLINNFpC$kRAN(N?0006aXaD=,]uBTJ0KfnLkH7![^F8g90:S@P3kU!J.Q=P3,~acD^G)ux0Dt(0H~-]E02__R2Y4m[BHe%!0Dt_f2mk~C^AfE*5WxTcZ~y/hzyO2-00Iyd00IBA^M&jl00-zk0Dy*/AN@!U@F(]QBtQTEzXSk4cmafCec%88^NsB]AOIi_05Tcc^NpU?1hK*2r_+Q~fI:t82#4r?NB]r-fB+Bx^L_ka%pd;a000C]^3,F*JOAeYfg%6]000O8fCEqQ[[,Wg0u0]&]KNnt8UPJHMtqn6h/1@JhyVxx00]ql0FZzPfCEv0-Q$d315p4p5D?f7kbpH0h/d:q0EmBxe24%52mlCwfBy&oAL?k"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P059

namespace DiskCovering.N24.Lower.B14.Leaf.P060
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u?W0L@-GYVgO;@5Di9P$wz/@m4FYof7HcjBSw7z:3_KxFa.CF0HJ?V6bt]RGy%_S08syO1[r2Bq.]=jFbReLKpKE#6AS=PH9-J_m-#;5l:i2pq=V-h0+@U=0awC?0AUrd3/jcAVL(VgECUJv39qmQ:Hxw(nTSX;(KBg*00bfv000QW^KB)(Qh)#rzy*WA1YiH@lmGyL0000200079=BoiQ01bct^NsA#00096000RHfC7*47XSbK0#pD1yZ?)h8?8WyXQdDTga6P(^L*_703,kc84#!,MF0Kp00IyB073vT00Bw:q=wTvAPs~6^NsA#0DuIC000:90!/Lddfos6^Ns1,00epef&qgBfCPXN02u%PVJ[px^HC+d$,&;M?8o/K0s-a^xDWsC.e)$RztIp8=A/H+1ONa%00Alh0Wv=UFW:($5rGH*KtM,-@8.&A09$^m5gAYrBryLn&L99H00WQzF%gucf+,*T^NjK^00IC1gre]O9Mgyb8Q/f@#5=2103HGWfB*mo0N;,y]J-Q52mlEG"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P060

namespace DiskCovering.N24.Lower.B14.Leaf.P061
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1ONiv9u?M;MMNVaVgPbO)yG#*ZdyP9(82&J&K1:)t];^r3x5bOzy4_q^IGjz[Je+uWB@O]JDpGn]EWaBPZ$E.vH:)JAQDIfn@7TJmV?)68h]HXXTSzOKnsik[+x$UOuQr-1QD#T4XA(s[2YX@ZvX)Q^M==qAOHdn?Y8#zU-q?U06+l;1^lK/]_o?W-y;f&.KO;;fB*mrfB?sm01$^X^Npg!^Ng/M,RpP%0B9ZmFaQ6M]=;%r=qhpS05tFJfcO8%hye(Q#6k=907w7)Bg6mzCx_5p00sTx06+gA1OOrc5C).E^NY(j00tlN0Ac@j0Rnmemw*TW^Li~(^FD1u0?R=LuZMsD00/+-00vjUfB:un0SEkd5C8_O5CMPxAOR#GfB(!t=U9:;00RF500A4^0;+?g08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G05.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P061

namespace DiskCovering.N24.Lower.B14.Leaf.P062
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(4+I2(As!hKWke.,V*o/l5Di0BY.Vas02Pr=c2WR6-U3=(]3pN,8R!5yDl7o5$N]t~[4vB7:3]tQ$OCWx0MGy_a2?fF0GXr!2LJ,Zz!]-0MX&$PRonqC^Do9c-sn/U2Q.$ha]vw8p#kUzBNzzh-eYf%1$1v9[Tz?4d;3+(*&IMmH3Kf51qR#;F#sR0lSyDm00A@J010RS^D5mu1YcqQVqM;:bNm7fVgLca?I!lV0Wbga[7Q7PoL~R]mu3P1pa1]_AOHV@03ak,001T4^NV3T00;1+0gnIx1jke)qFw+1xBx?17zlt/0T2;FA?(%[02$~Y0!em2Dp~:_O9VtfU.il@F#rF[WFQm$K*lN901LoC0R^ud^Nq7R/m-@W@x.iafB*moe_ID=e*drkg-*et2!Mf#KnMViY(xYMNB%xUlK=Bn@P]_mf3N3pgSG+-C-NZ.Q;Q5t004oEK!5,y=%]n~5&!/KL,-=d^G)qMk9+@C&65)d=BjcO-1FXI01g9x1Pp1g006iI5Flaz^MC1@PXGW.=CY%q00-5EzkorAfB(l#E&v1!?Z)@9BZeRU@y7O?Yyb!tNCXLzPrv][m-e9%@y7PW^M@kC20!Q=t33Y!6I/e.IY0maFTg+r3.LlnfCvDGfdK-@fRI5:TnGplKmY?!nD7JuAHyI3V(rs$Y49K*0x_SbBwhj@cmO~EXn/qG=Bsh,,~a$V2IvSer_g?YkN?MxL-wHp^Na6DNB]rJE5S*CfB/DvNB]s9umA)MVm.&s34j0~^AGJjxoj]0bN~n#;0f.WzW=LL00IUh9][3Q=DKn1;*ITk2j~bfmgdPzrT@qlJOBUy^IiR(AKmzW-BA0^0p41I0Pqn2#6$b1z(I=q^9F4=5wLLo00MN@^Bx:L38nx4oSFat!~g&Po&Ex4!=x=/^NrqW00B6?027bEOpCw()N]MQjt_;%,v0m~wq62N^G,44^A2(M]]W7E]sJ5i^NlMTdz1Xb8LQQQ00Jlg0Hx"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P062

namespace DiskCovering.N24.Lower.B14.Leaf.P063
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(2;7Lx9~~JHLuMu,V*p_9z&AEl+2!S1$uPhN5&#fGfDwQF2nPnVFaCf51WrH*FG2(WFZy5zpN,=o11rb=C&C1n;m[d)[[8ATzCUEU$W-JXA@EeC2VbBja]~v/=B#X9EW9Ke@:we88w:ycKfnM0eS^.E0008w00J#^00JGL00J$7zyJr_2mnK~00D)61R/ff79#()4$uGa7Qp_T1MmOv0onin0Uv;:2M+)L^2zNyJ?$tZUJ6Ov0Emj/1VlGzA^ks400Vvi24;60gx~,G5?e~H^Nj62&3fQ_@&=*r,]1fZVqy?s001Zb^N34402sgj^IGXV17[pK!l&Q:Z+HLz0)GGo49XpV]fB=6BmeKeC*T4g.?TWxegFUg^Nbpr00aEL3cL=%fN%jh15f=5Z^_f@cz?V7bN~PWf&c&eh!!3z+z.c#EFb[fSeOJr004:qfI*jl^NrYK;4e)4aA*Jk5B,4%00PJh1Ecr/^Nn&41ET,)0R8^X$N&JKfPe=8cOZZv08u~#L]Go~OF#rbu)stDzyv=.KmYzuL@j0Z1QL;$iC~C[pMZ#f&+q?S"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P063

namespace DiskCovering.N24.Lower.B14.Leaf.P064
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3jzdz9vKx8R8_S-V*oNWAPY8DcaKF&m0JKGm-cTu-MR_.q.]kg7+;Is0H1~s!T.zFasV?]ATR(Twg7@k8?_BUHNY8P05W@a(*4LWGrqe3EMFh8f5.w3aPa]m8_I=9xJbk#00?Q?fOEhAVJBgTKL8N]^NsAj0002-]]*i-IsSqFR4T_TKmY&)KmYy.0002600~RL00ig&0Epp$1do6K0(J,h7k~f&000yv002vZ002M0VgMDO0616pK?foxjkNy1j0AuCi2wUT^L%t$iw+PG5Ci^%2mf:UWLNNjzvuu1K_*OW02w3/^Ih&mkk%LfPQeiX000O_^Nql~^AJPB?#3sb3HV;CJHS8yJ:CESN&SRk,~b]b0001[fB*e,0008u^LL3X(68[6XMh82^KFg603ZP^3q$,wjsOv[@y7P11BeS5^6Bk7g.qlnfH(l0Oo#tS00zJW=IeajCc*6g17,K%^L@q2]@qek;*Ng]=DUs=5s~lyLr%co@kchEcnFRM^H$^E3V)aXCHyY%H]bo:@6Z2[000Q50TLI00u-~y1WAGbt1G^&ufY%y6aYLzN&kLA:%afNyTAdkzzEa107OJWL:i3z[~Uzg01FGi^K.Px^4hU/^NlHgFapE:z%BX!20#EN0f[["⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P064

namespace DiskCovering.N24.Lower.B14.Leaf.P065
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(3j@p#9~~7DV?t.10]_uqAQwYc9!F(YkPgUxbU6TCe1JFX4*)BO186%P9DpAXJIn$#t-fIuPyHndARb=-/o/&e.N$*I]=;&uJbWNmBfoI~046[/*!UN=0T0rCCTRd8um8]hAWQ&1v-e&fIA8vQ?dLe7.R/3xbpWo77yf@&$V3QOaR7Y%kJ%=G4)Fp0EnsDszy]+203WXdm^#dT9^B:A&-c@M00058^Ns2F000M.00nvY^M_nm01xv2R[5Rn=BjcP[G5bwreG6)^JEV=-n-uw0[LF:N&r9438DZ32!G_v031L7kpKZAMF0QXP#@:.fB+5xmVf^/un,V2i3k$]7XW~P3[l?0L5u.f5C_d11^+):09pb92!tX6h:2i[?[,a#3xogv$GiXl)1W]/0R$jS4L.+=fB(S(kOY6A0_@Q$02__T1Q:t,e0.yZ06=q8Tp#k@zyL#_00J#/fPstPKp:^-1OyC7L-;LS=Bjb[.Ul~gBqR]SAOHdeF#rGn@y7P91ZVH~7_NU!33!MIAjANG^M.V40R_(6007AU000dD0D+7E^KGp:x&jP-]l52s00016^Ns5;^NI0PkN?LdSAvrW009FSfB*n3zyJUKegFUhfB*eSAY$d/@!,au0RtcZ002w;=BjjU01z/d^NJQU0tPDI]~rJV@y]ro@Ss7Z00aO:5Mtfa*nj[.3W!ht00oEskGJ3gz&C(F3@vgj@W!s7AY/Py00)2o3[ep65&!,IVF*3_=sIz(8&Ln**FXROxF7%j=Bjf8pZ)+sU*H2H]s2Na-3Xs90GgeF5AXqi[~Zg:^KNwe20zR]gntLX$G?M)4*&1+e?;NV00Bt4^N7@v006,M^Hya%6MvWgA?1cB,~a+5Dgeu&m-V5S,+%vr4*&oGi93e;L@@QVOHaTA005K$001X^fzLn8]t1Xw07"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P065

namespace DiskCovering.N24.Lower.B14.Leaf.P066
open Exact.Certificate.CompactStream
def code : Payload := ⟨121, "0RdA(3kCvt9TgD^RWwy1Km!0HE,#lvRQ_r=m-YGGM_2SlfBk:Rr11blfYB_g06CBV3Os,i$Ke7HFcTyJJ~TS@=h%AlW8jQ303ZM$1~32s0RR93fDixw04f4M000?Q000_n004YE^A~N40GNn_000Jn^NIw#00)/.dwKW(.?TWiegFU-fB]9^^MLI-^AJrq5a9sh01y8H]D1%o7zhA/0L6d-5C8!n"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G06.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P066

namespace DiskCovering.N24.Lower.B14.Leaf.P067
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)8L@-Pba]xj@5D7.C54VU/k5N*9zx.5![9/V?Pyx070Y4xD6#yGh0?l=&y8we20-lW&@!z#R=K.~%BoPRYL13s%&JzG#Z2:;Apax;AasXy.fI*M_5oQ40*;[+9KqAxt2r@]VY[@@ihyvsQOM*ea3M9-$000630Vn@F2ny0bR_i0ofCvBdU-+RQ$bbL-i1+]hm-e9(fB/Aq1VAE^L.B=Y^Kvmf3BX7H5&i%Wk[Mq8EHD56Q*b~t]Re-j17F^&fQSG9W_kon#6Um*^NcZj0Gv!a0UhuG[7r.iPeA^wVE@NBzx)6G00001MDPFs?#CTz02Dp]^Nqed000mF01#mS00cw/0RarWKsNvaSd2gbF#rJp5C8vy^EaDl[i$WZ01EH@06zRc0EmD=@/pII^NmHj@y7F-00-z*0Dy;@00Wo+0F^BK00Jn0^EvH?000gD07md30Gt2,1WYjiIDi0%AN(Q$00aO4^NsB-0000Z^Nrtp0016A^B3/2[v4LD0Dph~6bL]7orVGd0Du2#00qPVWe=,YL-eU6Km,5)]y+c(oJ0Tr]]R6100aU-fdNa*oB#jnZ_0#AzyJUM!2l2m000mXM1%uz5EaNk0TBKIkOL3?FaQAn06,y+1Oz,p]_cc~@5fl32Je6WKtLb;1O$K3KlA@q08"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P067

namespace DiskCovering.N24.Lower.B14.Leaf.P068
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vT)9L@-PbV*oQX5Di9EZxVp-q=w?I]UPBTpaT]E0lGj2fC[@m8^eUQ/n.O$^MkFF8h]K%Kn5-A1qy(vr@h5[KoceaDU?yO(Oj%mj1.5apc+sCDgnjHfN4MmXV;V@0OFVgG_smwHUPyy0YN_OToMiWNg8D$A-Z7Aq5uLW00c_$^NrPj00Bh5^45hs0,XR3L!bZRL@h:gfC!k2^Nqd400NkQ0aFkFq*x!~CL+KA]Nexr00Vdb9sWW9KuBHyhd/,PkN?mn00A)-,~aU:^M_np^Nou-006uH03;6@!d[#;00JZd1V]y.^M^oK^Nr?@000sD@.+-?0CA2N002tZ^LOn&ZO8xr,~a#!0:A-M-s5^7pYQ+q1ONa4*g@yYL@k@8h-#q^r~m+o00I2&0Ac@Q5Do$$Ed3A:AOIpD07QTK]r]Xm^MQJu^Nfu.irjnu[ThU?dk6ps^HOb800106^NsAj5FU/,EfK*HA?,v)00e*f]]Q4a5CCWZ08jto:L5S:OaK4:fB*mi0000.1^Gz(5C7pHKY#z]9l!to-Q#-t^1l5%0w4m/[dZ/u&-cLc045*+5dq*N0+AoX^6l+D0RS[)0_/sJ0YhDYd-k1!aR31u]X@=-C-.QO05JdnU;7bFVe5K,,~a#w1AvC*NC*T#=Bjb)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P068

namespace DiskCovering.N24.Lower.B14.Leaf.P069
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9v2c0L@-PbasWd$5Diyl-!uDzQNRb/^ICV00gU./7y?Po],glG8GtCifG9Zt]a6BFGXPLu08tyrX=FUC0IB,[/8yrX0y4k[kwmmuQVPXV0_fLFF./,@r~sva7!VB%3-=vpKn55G0_((p,]/U.UM2w[17OVN$IJvk01*Hc^NkW+00w]m05.:tTt=?%5CISYA?-mv0Ios-xd-e^U-,ck2!IOY02[5j!ayJ*^Nd^Q^Ns6!000aQKm%wXXUIIn0SEu/AON@4w4wk6KZGCw^NrKqkU#(f^NsC0000000001C0008d]s0Cbm/FK^003^RzyXJd9pC=;l%N0r5Ay&30000Z:maux72u_70oV5S$@NWWfdBvhAOHXX^KKAq[~,!;APhtQAOHXI0001F@z28^Kr^Ky008;u000z#fWbci^NcgJ^MW+]02crM?B=2Ko;rj_0Bk;]^Ns2)[~Uy?0000P7ytkCfB(%UJ^F,C]LOk0^NrNA006/M0y2aEBMI0ZAMfb?001xm58eO,fB)qW.Y&MDL@h!kcmMzY00aPx]J/l_I0yiT00,Uwcfde?KmY&)fB*kP07L"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P069

namespace DiskCovering.N24.Lower.B14.Leaf.P070
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vTu0MMEYcasV;#AP+_iz9nD_42%GMjQRvk0)qek^L9McY5*@[05CZK3JL.E2cZV2z*Hau0BV3Z[T#H@EGhyCi~jY%=PkkR9S]M56,s3gXs_l+030HT14IB~jKBsITLPd!4loLg/74d4AOjiz]Ys!3CT0:1]81(#,~d1WV0Zug01*HH^NsB_0004@003No5B?U8^F8fN^Noo2AOH*/007@Q^Nkfe],?ne,T%Q402%,TX+QvgKMVi/fT%$=[v3rF5C+6Q[~Uu7]9pou0(,mr,T%ru02%-4$v@AIpVkH;07w6(d-feuA@Bw!UIIV:^HMV2VgSSc,~a#q,T(jpKmY&$zx+fv^A:n[6AzewATa-^q5uLW^NsB;00016AL1d.1A(46fB*i#000Ys^Nr?^00RsEAu)geh?@zPPIv$K002xt=BjJ4zyJPV^NsBrh/(5S1&DcnOJ?Ox]0^Wh](u7!AOJtk@M!j/zyJUL0wN(YL@_f&4n#l%LI45)^IQ!)00V#jA[+k/Mj@%NL-wUt011c807rO$!~cjtLI3~([G^-00TF2jhu-tYf+2@:0*,eG;*eD/fFTe60Ehrc5CIt&Au/!lqyhpUKmY(m0K"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P070

namespace DiskCovering.N24.Lower.B14.Leaf.P071
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9vKn~L@-PbasWd#kPTO0Z-4.Arz,#,FrPsT05BK,U-PpBxdwm;/3ojRU.wQW02+WWVSp$kpcf1R0)vnN5r8HbJ[fs$(fNQVcl9O!*%?Q+A%G~4xmctG6iY:dXaR*OC;E@O2myisKny4e0L6e^kOF7+0HuI1APoqp4g7!=U_7E-^Mm/y^Np/L00TS!0SSNrA~5j)9v_b!fB/X9A^L-F00QCw0vwQl1X/zd^C^5,fB+Z&2N0A1763%PAR:461tI@d009XQ0pHCK00kfb5C8xE,~a#f0001C001.A5dW5dAOipZ=_M9BVjutiL-wH)hyVyo2%Y@gxBvhM9v_bz^NsB!0000#000.308D$pd-kDMfB*i*fB*nD000G[=A,[VA?,p[0SQU~zp(uf2mSpsKmdRM^NsBx0Wt?2]t*BW^Gggn0Ga:)=Bjc.01*%Q00B+#ArJo[pa1,bA?$i307O6pG9Y$9qyK.lzyG(z^CF%;0x$pn#sB~SzyF8?00ANo1WZKo1.?/A5AguucmM+r5DTOLEfD[9&Hw+t00-hevLFCrDnoGrk:nr%kbnq;.0wE7YN7wL02oL9^NoQ]00R:L0is^4.#Yf5KmY[P"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P071

namespace DiskCovering.N24.Lower.B14.Leaf.P072
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9~Kf0L?CELa]xm$5Cun8-XyzYSYQL~p*$kg0LYL5^N0_ueE/AXNROZeNCQ*=X21pWa27fQ0L6dxh~xpNpej%SAk@gvC-,It$W+ilfkh$?WGW2/Dgeaj05MPwC]zPVfJT16VQ:y9R0B.cf[5PvkZ.UKGc2--^Nj6h0BHyR?&tQNLxKPQKn0KeH~-@61RwwarQiSn0cGD%1UP4y14MiPCx[$5p#T68Gyng*]o*VX2nk]T5&!=CxBvg:0000Zzrah7PH;1f0M_:#00b%k01+qv^Gc0801[L.(@9b$^M~s:13.&S2pE6:b@al$fBPGXAOHdT]*V!nhYbGDXpjH?=&Et-L.q]Rhky6;KmY&![~.o-Ksd((cK[p(.N!!]vETpwfB*mh^Nik3F=Jwd]/5JG1@yut5Fii$.]koDzyicU03,eV1b@e.-3dF7/u$s_gj*5,Km-g601+qv^Gc0904+QF[=BV.^NewO5E29bCBP5:RvsVV01-;?^NRgE0iXsS1OUVU]a[]oNI&)^09,%,F#rJ_00I#3+*0rW00AKo1cXI#093:PzyJg&iU1&&03.:Ckq9mz1c,nD001"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P072

namespace DiskCovering.N24.Lower.B14.Leaf.P073
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1?=(s9u?V]L@]VcasV;mkON0x,wSX7lO6y*vY%8-0B~RbU:E.jasadd1%v/#F=Mc;J[h:_1EK&hHYg4XAGsEw0my(10crr@hycKlnilvoW^gC8DX3_MfN;+$0~!G4exMp46$yY0aG(qji~?#7Kn!35E(r$y0*w-$NJJ(rh:So0@.#VA2fzRR1Udi!iwFP!ApigX&j0[K0000Y07!%8kq8Wc^LFh#?#Bk57#-urz(4:1m-eZJgXS%N3@t)#fB+E)RsaCF=IVA90FVF6+5b3z03ZJU^N2n;01f~D07L))#5=Fm00]qde;jwrXaEoI00IC2AOHXT002Uu004@TAMY4^,7o-~AOHYA^L*@;001^C0S.r/j[08h0BHYs0siTLgXa(c2vWiW5hwrvyf6R&Vc,fo00f8n(P06?AMX(X]V=Ll-ot&8^MaMcz$hR8fRn%f;ic@65b*IJ0E7So^Nr0/Anp-JjPURf)c=_7^Nnq-^L@)vN!&31&0k-yWIzUg000.6h:H)v^L6b!4FCWUU-qL=fB*ma^Ns3!000K:A^cWML[nt#^J(osgn$+i^NsBe0000dAR,_9]tylr&-bAc03ZMW^NsB[A]/waMW7%8.UjyK^NlY&^NevD00TGw5a=sau=5j2;f/*SEI.GjA^ez305@"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P073

namespace DiskCovering.N24.Lower.B14.Leaf.P074
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u*G=L@]MZQUGE?kOfvyyNY,MVWEHz]*iHs6aZ=f0P%nQ0jvJ1HSmK@06aPX8awJMU,C5opi3YF1ag5Sk*E.$z!nGo0i?-MB@IP(CXz[233Rem4mhTh0I/u)HJ_eF:H)F.VKM+Pk?n4Vs0l~[W&t4IfL3N6000sH0DFJuU-sb:^NsB+0000Z0wNMXA^fCl0D2$*fB*l%^Nr_d0005sA^WCG0D2xE8~?@;01yBG^NsB@h+iG:5eNDRkpK_95CIYp01+V(^Nr(e003M6Oha%0^ERz4@9Fll2mk-7hyVZp5C8xD^JeXM0b&3DScm[s!0,S7^M[dm000aB01QL^,_-Y$0gvzeLiQj4aDM-]021N/NB]t!fB*/80058x5J3@c-2-7ZfB*Ojbi4o:yZ[@H0w5Dd00yDr1GoT/@/tc&3oy=z0ssR,G(Y=IhzjHgMt_gAhyV!yfB/vP00aSO=Lm7@pa23t^NH.U^F]qTL-L?#FaQ7f4M+d40s_HY?Y8!w^KI:*06+u(1OPw)"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P074

namespace DiskCovering.N24.Lower.B14.Leaf.P075
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9TpM[G(#pLQUGH[5Di99-!q$1xZnfr^MEo0^A/_Q#sHu%08nxO[mhAU7]C.2U.wa_QeX[(7y?fX0YU#GXaW@;i~&ok0HQ$If^wJADU?#v1]^za!2lF6:-Z)U7)Sv%KpI_a1uOxEfM@K?H^7ALm6:oz00.SB1CRg!?WXpgU-qL;002k-2mk,f^NrxV^NrJa000Mn^NO)N^L6ICoxl7M^C^5-03ZMV0uTTI,Ur^SKHvT@00aO4^Ns9gfdMi.^NcM$^C^H/)4u/z2Y:(o^IPpm000*M^MLJ48sY!]^1baf8YBPD0ii?I@$B[?BG?N_000t]00cw-Em(j6AOHj*004wU^NqSdn^E0MH~/u!0pI[s0HFW;,T(kNz(OM$000mFgv18Hlz-dT6aW,KAM*eJ0AK(DlmGxk00IB.06+j@2mj1~pZ$P.^K?Ye01Q9:hR_cj0uTTg^JZFHg#Ul:0Kq%_8vphDs6Z5e#0W$I1N)K@^GuUm=c-o201*HK2m&Dx7k~f&009sY5)cdU0Y4xBQUC!V"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P075

namespace DiskCovering.N24.Lower.B14.Leaf.P076
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9U2x8L@-PbV*oN$5Di9VB;$n~i~xPU0MuHl]*3xa%mGUO2KE3-?nf,%4-cU(?;*#+U.yV51uj4uN&t~C(1TC_f#v^GO9gxbs#7Tx02H_c1t.Z9N&s0f1H-q/768J404&H8f%E]SLBEItOsdO*^NY6F^MI~9Xn+8R009sHzyJPm0RR9267T:35C9PY03-wCNI+Ubg4~1v5%2&1,~kW[0000H0T3ZQ00d9~^2O~u^NZ~_zt]c$ARzPm^DXZ@NB~5G009UChyVbH^NqDUcleM01(A1u1ONg6^NlGy001NXL.gWi[3XA&002Y(^A+uI001_t,~r,.00AKX]z3rK001HX^MCC;0U]s&u08,F00ank9]:r^4_b]pfA^1MyT8]6A^N3902p8Z]~!PW=crX&V(-$nO#_o8^1kIf002Gz^Iz+J10Uc4A?u@lpa23O03ZMOAQ3fiPT__s01?,WBp;kC^B4@0=gM-I0[LCs00033/O6ynBftOu10VhXCH?1+^Nnpj0096W9#8=RB:uuML!dxgK*U,MzyH6&oPZR^[Tzg@ao@*]AN~?Y4FCWV001OF^Ns8#03bX65dg!20mXnd6Yu~40000103.*CNPrq3^Kvab?S_fD03HAT5&]4KU*,S+KnwsT4gdfI3d(:"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P076

namespace DiskCovering.N24.Lower.B14.Leaf.P077
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq8Wj%.R6[~ra]w^#kPSv~[6!;Vlwbqz$o[?P0LK6OVqg8_P5-yY-RDP8872Uy$?gMY@aM*(B)_AdKn5xX0+^30KLHe&U.!EvEP%3pMI^sA.-A6Cz!,rI3nl/k00lol6p#[WC-?2405MP!3~U1p[~fpy%rGPwAds_XAOHd&001T,^G-7*5P$&R^NsB,00003fB2MsGynhy^NjX9^Nh2z006iD^NpK4n1C?N0KM/3]AeHm^A_+IL-wIs0058!/pzz]^A-?L0RRCHPyi7C^NsB^fB*mp5&!NN!/(QJ=Bjb?-y;hv0199MhyVZfLI3~,0RaE=0sq^p^IPjY000:OLj[:z])+=)^KvNb(f^Pu00JNY2!Mp7fO4OJX$Sz25CI@p^Ns0@2!KF[004)8fPrWL](yi8AP?D]AS56S^Nn^W009vH4p2V-AOI2&03-wS^NqWF^Noo65C^Xt0SyoV]Qv+FAOIvE07yU=^6=Er09(KR5D5SP0T1&5]QwXVKmsHm00/,DKmY@l^M5TsCPDfi.RB~n00JNX2%rE!=&Ex4AN,sC8bAOffB(op09iUb@/t!E0EmExKp1C$1V8[Czx-pzAP=m$8Q/bbJdgniL-s]/#5#z!5Q$.fPapsR002ZogK+,D0O"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P077

namespace DiskCovering.N24.Lower.B14.Leaf.P078
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9u*G=L]larasWd#kOfCz[8,$#(l7z[^LRc6],i#OeNX^5MwkMJ(*RTcU.zOV1Hu6Kk)RHUz!V4m0fYh2DIfz:3.6.*kOrU[1j7JR4Nylg1?_nR&&P,j9!~,b0g8J)EHDKq02KWI+%PH=g#jXfunZ?x0K&i+ct^(-GI=cBfB*mS^NsBsAOayS07OOpaQegm^NeM?KmY-1L@]S3h/]_dAJ~8ZAI^xvBtifKfA_E:0003N03rYr1V990d/[]I+&lnD00AKH1cU[~^H()I0)PMi+e82W00AKW1cU)@XWc]qApigX]vZGW2Y:)k!~g.B0b-xV!~gt*(jWi.fB@f^i$V2_*nj]SnExz7]HRy_7ytne001HY0001[5B[yOfI9#H[6MFLaDV?*9]:0VEdT%j5g0$ZB=h4rfB*mg!2R(a1fYOm^KK6O0001g;_-;L-hiV]-P3zce)x:!zy!#70f+zmi1H8s(^@P?:4/a70L%]F]*VDMj]pE5asU6B9souL((wK9AOIvE^MLI@$O1XPhxqS?00?vS5J3n4-E-~Q^EiGx7zBV60000$01+s:"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P078

namespace DiskCovering.N24.Lower.B14.Leaf.P079
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9u?M?R755sQUF3kkOfy~=kqb_nV.vhi1;wE0Fi(5zv:g=chvwI$T=&4-$RDZ05yO7DF8yca]yZMz!v_H38Vsel0YSp)B,sG1&JSY9RQ9n059YKCXt:p33Rem0MR5.qyU/uERX/p/mBwnVK=LPaeyp.hzwK#Lqb8nK=v-?^K:1(5STyz0B,-Q62rg%K(Kv5U-qEu6Mz5%4gdfGm.M.O,[D/400Tq&@Kfimz(x;xL@[1k2*3aYKmYs!0VD5R8xipUKmY@n01*hR^G?Oe.B$LUBj5eq-s637fB@JO1VSqi0vJL7^Ns9mAR,^hVE_3V^NOuRh/hOtjQ9VD01@b$=*xl*000pG8RGx~00v;kul+@q#4jiS00^HR0EhgDL-^.~1%w~~^NZk21V8crL-xTF0(t,dfB*miXh0U1001xo00p7o01QBu^Hub[]eS;F0!SOb0A:NP08?v=@$)wn@.#VA07L*r0syoC&j0_/fBZly00-m8!GHh/fdBvhcmN0p0Eh$[2!MzHfI)x&2#?2(/bwNG^NjI600ICX0w4ka27UknAOIo(00JN)^M?qm0&yPy1b6=h0Q3L?"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P079

namespace DiskCovering.N24.Lower.B14.Leaf.P080
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9~u%3L@-PbV*o,#5D7+Re1)JA6/(qa5%dgs350+JU-k7.0Hy%AAOm=%PtXWo]!^3-6u/i:fG!+:Baj5K9)t:ja6G?la1+vi!J%P6TtWc_0[3t27jWRn$N[xE05(t(7mNXQ[T$&jPf7v62;qXvlM*X4^Njyy08Riu0B7(301rR@$N+!.fCvbG03F_-=&F.L.NyEvcYpu=0000H2mky~00Gzl001NY00AICfM%V700aNv9]:8l00IC2fB/An1V7=R=A^+1^NaX80Gvbr2-Tq!5$FI2P!IqB01yBC009Pg00JTa@=I6O=Bk4H$N&I5003+M00Zt25X,-,]r~?f^3Sb10M~#201?NIh+pO)03ZMe0ssLJ00A[s00N(eEJOaV^HTmiCy)St03ZM%^Nq3G004l0fXD~]DSwE700cZBfDixx[oO;q8_ICsKma0Q0EvjMAQ3450vaFw.?TWUq5w$$fB*mfcmMzXpa1]?!~wAnfB*md!2b]!^M3A3FaTW,pdbJL0RR92^NsBZ0001Y/zwPYj1T^+^NhVe^Kx;AuKoY05Qq,eAS-Oe;jispfB/a9FZ/&kfB_dA^Nr==000gDjN~@f^M4INfB+j0^Ns7g^MsTu0i_"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P080

namespace DiskCovering.N24.Lower.B14.Leaf.P081
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1powr9~l)7L@-PbVgNHm5DiCgiAMlvMgTtFXX@S-0)c.=Q]e[fU-onp^N3AG7YqSH58Q)50?xut2B,rF!vIo1Kr9#p0H+[gvS0~=fEqtwsZ69)mI~!!0)^p3K7bY&2;PKIFhB(eg#jS^unZ?xCVs#exC03Q%tArGN*lwB002k+=Q;t+^MQ3c001Aq!~i7,0JJ~+]eS/ff&geg[~(r;A?--F2;8Pj0T2L=00D9?01:.Zr6B+jfB*mY1ONa5=eu$Cm-fmt1.(Kg$Up):02RbP^IGjZ000:Ojeo=/2]bGK4u_8v(EtDtAOHda0l]_l^Ns4/^Nr;900Tq6nt5md1OP+,fCzvz^NruU00xME1&_[g@5eNz$N&HTL-rvTfHVLAXMg^*=Bjb2002D~Klqo:[M;AO00s]4[%nQ8k=@G106+iy2mk;~^NoQ#05pI9OqYNFgg@Vo0i(bF004Lb5dY/iGH(C=fB66a^M&p_13&!#cmN0h1VjObVmy/pisS!)@.#S1^Nq$ncY5#t$j?8HfB/by0TU1yfGv:#=Bjb(=DA=h1-9WU=(~b[A^f#l8R8%U0zaMeAOK.j02"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P081

namespace DiskCovering.N24.Lower.B14.Leaf.P082
open Exact.Certificate.CompactStream
def code : Payload := ⟨513, "0RdA(1ONnq9TpD=RYN8sVgN!!AO__)=/=RyOF#$P,#KEj$hgnR;qCalm-%=T0I[4j0=wWJT7Wwk0I(nW4ImE2(f_=;z$X^20J-H[oL~!b:In7#fGzNXPylH8NkD/51+i&S0,t3N0MaX986X10(twnJSO!!86F*/L)B&V[W+5QoB+cdq00M*;hzPDCBB+P_^4=9$1ReALOaK4[^NsB?000010T1]u5daVX^1$sp0Ac@C0K=.Q3kQGz^Nr?[FaQ8+z2E:1]t*BIfB+i*=Guxix5RM&u:t=8=C*.g]t^!w1ONa:zyJh*d;j@]2mk./fB*=AfB*mC002Tj0001Z00av@5gY&j3h)2#^Ns90@z6xQf&rEX01yBF0RR92000n:0003X21K&(^IWvN=@2Xud4GVGbO25e004h~p=0B=NANrZKl%VCfB*n]0XV.@]]Vo32,i/45AYIz/m0ej00I8~8vpSCmdro?5Pz3^@jrgUlmvKx^6pQJ001H*kce&oBDnwnWB:v_0002gXN$l90FejmL;F2UVWa:8fB/LLgaN1c0E7=;,M9aU,~a+Y1EQ"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P082

namespace DiskCovering.N24.Lower.B14.Leaf.P083
open Exact.Certificate.CompactStream
def code : Payload := ⟨349, "0RdA(1porw9u?M?L@-PbQUFsmitScbxRihaOjrP?(5]%Q-s9aar~HEo^MNxw]%8Qj?#B+zA?.UeDRoE$KlvGe0Gu!d2_A-6j6ft1Rw^VMB8gzGIh6nu0*[.Uj([:z4f_usR3-h]00Kyw5_*J--s5]w03qJ;kpFiO5g2#;r2qf]fB*Od1kb&/Q5MJm002k+00]sL^Nc?dceH:15g&i^F%SR^^NroS^Nr2BA^WpS0Ac.hzyJQR[Tzh0OaK4:fB1,q^EvHQfDnQ0#Ka@L^MfrrLJWW!A?j,40e#:A^Nj0U34u8Omw*5O02siS1f)Cw9smHw[7k6P&j0Z*pa29RKmZ6u;+?e]?8f%5U-qLi002Y)0IPL"⟩
def rows : List PackedPrice := (pricesFromCols code).getD []
theorem decoded : (pricesFromCols code).isSome = true := by native_decide
theorem actualCheck : rows.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true := by native_decide
def block : {r : List PackedPrice // r.all (packedCheck actual DiskCovering.N24.Lower.B14.Leaf.G07.terms) = true} :=
  ⟨rows,actualCheck⟩
attribute [irreducible] code rows
end DiskCovering.N24.Lower.B14.Leaf.P083
