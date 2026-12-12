module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank10
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(4gdtfA084BWm6#@0svH15DPM3,OcRy2zSYgW#L[zN?62;0ucfH318$U=7jV,7_]pgaCo2uT_SrgR(5,95GU.eL[jw)VF!c+K3:B9=[rM80R(ChS1/wZ]aV,(u3KNj5C^mO5hPGQ]EA:fv(GZ?UiR]S*nmN-WQ(QW1R]x1iywXH%uJ].A^Jk#OFIw.6LgVQ=&o[Ox5vw:)k*g5iU2]MYaLVvpG6f@$%[T.9^8dbfbukeJKm$NEa9f)Ag52JFoVSa]bIJUNCSdd0D:[q8bA+$]8zAfuOEVuGlmd.B7hKCYu5lmrrHW86YLe/&-Wz&@J9?1NDhGUPxRIok+h)qFhC%uA^y_(QnZW&3*c+nj5.;XXb/cA2#FK[X+-(ST(cqq2mI_Wvp=n2!VZ8R9OwiCiEMt^GVka?4,?1?;*@S/u7wZ;5[WJ)K[-mePX%y1#PKs(1Bj415kLq(J_,bFMhb^dgIGXg0DwUffP@R7];PwQVV+vf1d:Do2qGu_%KVAIjEF3II5,x$2#GK(C6bB(pi.R.--H@FDohB,/Fkv]ZZMbqcHA:f03d@Y8UX_FJY#Fqf]~Xx1ZG/~5JZh8o1j8y8[X!_Y8@d*!XkhWV#J65-XJ3;0vuIivp=m~LI/PfSSSF5Ri2tV16^APC-.nR%wz~6feL&9JKqf.5C^_7Ac%oL.iB$eIgQOG%6d?&ghc/#w,f@[wKH=Ibek9@M3=Z[@H6+K236wpowcX6m.W(]U@la8k1RwUIquYM1VBi83;e82eej.IKDe.]ttMNp[1AlEL;BoJ+L%_v5z+B(%3;x%iU2@vZrK9_5TXjzgm]k%FbFJRpacksGH.J7Adfol2lZE6JpS)bTuTG~d0+!2JJcQ@wu,PQFri,nFbFIr2buL*tO?eGSJ3LA3kiyH4.k;lSQH)VF5yW,784OnLLGnv5HJlJ0szn-m..F04GSfm&-k(.MhFbA]YKH?1Qq?nArn,X;.iNGWf*l/K,/teBx(Rb[zQc]3P97Q(FTCnumFR_0ie7qp+JHnd%~^7O32750E40=2qJ2e*NkPPjxcD9H.jXaM2$cQ[HDao2C^6:xCD,WSO7sTAQ_,St$++7Y6vgcatJ+8z#yBs0^/U/iV;@HPw+N%CW?gjM2$cQ-i,TiL.!vdPtZzz@y9qIBS^8G6dmdh0K,FA6Aj/mMxX:1Xz&Cglgi6Dty5e/00/np8:9iO2BA/NMj%IkX#hZ/mjFT_V*yx4?[,wW0E6pr7fZjeixQ&A=qi$R?Q*vj]l+qf03g9k3jhbujsXaSXlku7%meT~0tokx1Q8/pSvWf6hA[o(95UUg5-T^uB*==FkYfb6I6Q1]Y5+l[2:[+*p?S~~ax:~70tpXwi~xoJupo#)l/i4%AUDD]Ajl]tVG/a_+_]B_:kTtvVx[t[04"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank10
