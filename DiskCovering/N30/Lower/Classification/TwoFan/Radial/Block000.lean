module

public import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
meta import DiskCovering.N30.Lower.Classification.TwoFan.RadialDecode
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block000
open DiskCovering.N30.Lower.Classification.TwoFan.Prices.Radial (AngularValid Chart PriceValid readChart)

def payload : Exact.Certificate.CompactStream.Payload := ⟨826, r"0^8S*1OW!R5)lv$G#;xm08/wE&j0]s@R!=4FL!kM5Lw?z@15E(M2]e/cJlYCEhzZ8DMrqN$~$zv%tg6!VIt5#)o@6l!Y1]:Xd(E#w/QV5tEKKW*7e7h13%LwK8Ie.DcfB5fI%0mfl=)?sLf!/*Eh(aRbTDXC:Dsm0O=PWl2N:x)0WH@&]%2xZ.H^Zz1;1#yh[m;Z1bjGt2e8K*bYI$l7NQG53LVpcQU24!*:jL3[3X1mTG!/i5HVUGn.AG-nY8B,u2y6&2=_PtO_^hwdARe-.R4(JD)8=N3Ns8$f?.nO$iLa82QFh?T&JTS6t.h.^7k+iZQe1V^Zl&KQVsF$m)(te5CE((vnQ$TxJxEm]5/wHoSEgnYO,vCJo.G)6vWoVTg(pk+l]M%H3$U:czqhU(GBN8#i8EL))&+-W:q6=:/z2ksNvp]]H==MpYouW-#yfns_WXla([gOIE_KRGh[Ai8/JuG+o7*S,K8zSuV7g:FudHBjQqd$/@3~oC(W8C*y$5Pd^@K!xAqF0nl:uBDZA[j8bq.uB7NJLmhs~U(N%R1cVfph%?l+kx0r-Il!Hl(s#C~r1UJGN$5AXYR1*YWd^l0=zQWKxEo352pW?l9-(zUsX1bl[_E$5[ef.:+5x,yzhGb%,t3;k0Xz5?S.;/:qM#4IfV.]d?+Uie7nwjkhNM_(VeIN)+?VOq0IOV&fUJE1Z59xXpdqV)Q.L*N2vbS^tcR%.LKPyUf(5Y/Z17h[PtUDSj,Vz4#++t4u/6X5!IU0p:SsJ:W+rRnhpy%,gs@9mCX_BQ%+wgTNI/TFXG9:^[UHhr9.5r?aizY&?B%=48W2s?Hg]4E:*#xPd_eC4WJVffqHiE%C6u8BHH88xRKCAN@Z*4H8plSh0$Z.!:fNY8EFysuu6;Y[ppoePk_@67fS$H-x:l&rI#v=!&@-[m5?o(bVgTk.iK%y/1ZyO%0lii-[~@PM3r7bjL.IV[OC-px08DY8c+!-[.,3)I)8Y~[xe!3I5%QY%bBRb9gnningSd)ilCyclAU-GE7!H%C.SFYpYZRB^Csq+H,z;d2%yE$fH51IabK7t-xYfD-[x3fi5HiZq(VWb/FbNSs@4Ki-/yF1^SOrg*r^NJyDE=Jr55TLHc~(f433V_74ZlN96.O5#RZpgz#bY34#C6Ec92wIB6OD#pOEB(]ca-tohUzcCqAZWnelEww(k:C1TTx8s=:M,#.[89w7&x@~F~[Ijt,4RRAh_^$6!WAYu6gr9A*o1ZcCn5anTMa!%fO)+165y-1z3HY5JU%=q;to5M)ND51]veRI:~6mgvTMo+2V0=ofE1X5$u@ef;)1O9issixz&qC)$T1T&3%mM3J^/QJpGXxg%kNCgrQePR8TSx+CSfVAf/*q6X2+-$lb0Off6h]@cC+wiLSy8HTX4-??-WG(a%7x-ej+D8hbKy.SAUj4!i:olQF_QAu@@LS3!yZA^[.]iX.qotA,RQG01]mn3k@5#ezn=+K8^mx+#pE2TW%])@Rv^T9:h-PLgvYmQ5r;)fj3OQDDX^N7!;=gyRU.M0sLmO&0~xUrG3?FQ0hj(T.K2kq;XbR_rd7160=*WcQ/T!!%F2q9_AQA,Wie!X!3x+LjO[cd6vV%2#qsu2;7f,!U^iBH0Q[h!$y$3,YbZ/IS1$YE]-mOi9Y_XbLz^q&O2oVUCta44ls@n8l;MCTy8AtpOD/kBwl)v6$DL5v+0/ja7@rx:6yDn-2#q%%!%8m[L(O7?SBw!%-=n,6/Xmk&37WaTCii=87Qispg=7X~WuTL6lN.hrrwn[g]b%CocpQGyg.%2qrwh&[MEDhux4&emRwYaQQS!1UNB/NzP?tdLa=;s![sE7ly,TwMXA-)*D(JI+N;oAcm4X%;ZPvpbot7Tq0g;Isb,kMw;QiaJ3P@Rla-##$8I(&5_mfMY%N3a*AN8Hw@)Y=DdV-Z[^&wF($[+bs]30FtgQsr4klLJJb.;"⟩
attribute [irreducible] payload
def cells : Array Int := payload.decode.getD #[]
attribute [irreducible] cells
def row : Chart := readChart 3 0 cells

theorem angular_valid : AngularValid row := by native_decide
theorem price_valid : PriceValid row := by native_decide

end DiskCovering.N30.Lower.Classification.TwoFan.Radial.Prices.Block000
