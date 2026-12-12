module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block002
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨7997, r"00C1&0RTR^1q1?EL_myFG5_Il=DBh)zw+xV]4,fX+V]Vo?Sv)yye_Kdpttz/]3]S93ahWnS)19!nhYb+Z~l5WMm[.zf69P/]d=rYcAyW%^K=:@as$l.0P,Ra@:g?FgW:K0h6suofdYl~H82mwmg))J6i:5t=Z4!H]Bz.T%c/p~rEUS(um=rw9f?,?k@tTlh[v/Qg;^Ha6B$C.s(?YCTxom][T+Pu/mX&j4_?)P:WQ^1TOaruas$YS2f].$r4kQFz;xOcV7ZI(aoPu!=&&+/9^(c*A]Tc+g;fVGneGdSW_#V!fLsmO1!gAp]TtneU:?$s)C3CZ)7@h[2@i![%3&/Q$AgKyqu&JoKw/Siu+3$B*_y:[9bHRC9Spk2Bp%klZZrUNkod?~:39MNNEgCG4ke.&/[cQCxDSFuc4ij[h$mtqy9xo,CI;nvAl,uObPKScF2Z1gC_gLYLiPcCqQO^EG8jw+$llgvBX:l+5D.mz=@1yTg20PP;%J3L,J5j.DeLL:7Rsc7$lzu%fq$dP2:#L!2.l,EA]G1sZpX+7wE%)BzPlF9ghd801RKyV0R%#]F(Ui9Li(=:z7ZfvRUv!8!r5f5GZ=T89%F,ND.Q(6%^su_0T68PTN0ONtjF?58AKnTkE%d9MD@~&$Ot3+f+^l(h#p)3b7_^p*bicW@9h2s2:e)p4[M)bh(AMEFYty0JL%zsA[1d76YJ@/[;l=W1tLjDaWolA8SroBXZc9J9oPrL03Qj4d;.eR6pyrk=aAbRxfun[)B)I]g0V/0cB&rL0d6RM-vr?xfz7ZM0Cpi*uM~~83llK%:wr2DhoI.s2e1!:)^Y?5zz)QNdRQ9Dz@$@)@99:X@d=poh2rQSX*3y3![aN=A-J)MTm%=9sa4:Kh7chcm=ot9qFDw#4vqMRgn-bK@:BM$7(BmKLbSu[Kezz+,~,@:4_?_sygsV1ssQXl#4FS4!q-#uAT7lXLbC&#:Z$.jEkrA[NO_)ouzLXbK,l-OI_rn=?!lp6+zW9Ea4p0udJ!UPL/P=Nly3&WK;:Co6fyJ!L[tE+N%8~ZkOvV2[CD@Qqs8$z:R=$0[v7z=Kst~Ac75peP!EEF]E!GEKwk)j9Zl%.0q_pAB^t*DG:8DiGRoEwAjzAWf+2kn0u0g09M6GPA^ZPaUQa*/W,W.N;Mi?_hz]bTAu0pKjiW$DwXI#VXek::2SUxIt+.VFB3P9*RaAg]VkJ*XEeFsKh!7vb.!FTg4=ut-3/gnzuliphNj=F$2Vz0(1G*1zARb;W2ZDlWZ(h$x.Yoj9pjklv+JHY4KAlVkoM3f+06hu[g/C8Nu2cz@!n_gw8tM5bJ?;ck3xOeR1VHxa3!8v0]y/*Xfp#HZT&P0#j0N(?)=n1EA4]Rg^3G~,!.FJ1KtvY.D1/!gxJtGl+N_]5;92t;2h:1D$pHv1+p;%0FlOs5.@gMPkPifitj0e?Wf1=]*t!7tpabC~D.O-Fgg^Q4#qzKY2-40#AP$5-=dX3BZoqR^S^A+@vY52N!O8BeC7~gk6JcA,2v#G9LhXPaRzw:=66S)j9F8v#pT_(AXrQcxX#nU%3ea5m5JW^)9(10Nj_RWnm/]8VT;zr!3Kw=?fdbXyKtUT@*-GwrsO0t+eZV*ICJ,]e%G,c?2f[JJI.Es*9SH%.7Rsfd6DVr9fI1Nm3.x;"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block002
