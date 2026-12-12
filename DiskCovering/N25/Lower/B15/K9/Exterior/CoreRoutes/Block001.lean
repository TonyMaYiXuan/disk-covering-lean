module

public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.Families
meta import DiskCovering.N25.Lower.B15.K9.Exterior.Families

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block001
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Family checkFamiliesPayload decodeFamilies decodeFamilies_sound)

private def payload : Exact.Certificate.CompactStream.Payload := ⟨7992, r"00C1&0RTR=1q1?ERAvYVA?:7m-6DIW?WPrxghw8G/elk;@,-Fv;%Tfo&*$-F#_CH?TzPTz^6W~Pf$iJy8H;m0fBbzpOZb1[@@71~7hnhEFUQlV9]9)(SL@FaAHXgM0?o:R7X.wD[nlI/N*D4HL%%W)4+roI:@D@8foMc5r;44zXorRopjnX-o$v/$?[C(8un),-&!]^SgT@R6gu_r5jK^Ox5VEufzzzsktKyQb5U@_)30wimOnA:^L@Pq1MG&n79?Hh%0Jt%Tf+1*sA^cQV0wH5;gU0M84WJf-zzzu$o-E.50;d&w$qy-^H3z?Cwh*tV-$MG22joEP%7iyqz+WttW_[WnU%DKPq/61I1VeBq+zJs)4p9LR@##*X5vYkr2Zxs7bihO^bX.9bTwY=iNM~~W2J-DM]1?X?89~J#xIr1?bAWnjb#*Nn/.nYEJJ-#_76~FlyvkuMIRqPtdIAZK3*sjK6479&m:(^(1K^-XAf562QZF;i1:_f5b3i(@+EoE[LSS@-0S4;FatXPO8$w[%y#VUa-=_6vXdnd66?djxguq%X;PgOU/%3835JZHI-RFz-1%VE:n~b1$7gv[Vr9YQfTPl(SqshR-NPh$W1SBN&1LGEX*p#cJ&IdP/0OW]Xo7:muI2nTnqagQkO3L61muLsX4:w_j/)9/LwpA$r83(n%ObLyx6a$+e2sc2O:cF,r[Kai6Re/Ca&@g(w=4N$^a1NwPmCB;yh[3uUZ02Jb@)pA/l:^ydmi/Hq.](0.s)YQ5Q?H(]/Np6ymo+#C6l8;E%~Ao$k1-Rhxd8.41;dof(qMCHj*jRH&7cotupY@*J(2@~!bP;~0ql;*kMeY=m]%fmJ6nWDh-6n6nyg8HkwZOkq)938CW9$p]2%.zy,5EJ/mX,32gJh-iYWEKBd(ASIhsqw)IoE6zz)d)D,;)+W_)p?3v!27L~66xtz,qcumiGdD)C6mA!2h6uDAoDkn^phSbG5YK,l~PWpEcHhrJvPUw^#i]eZV20d7RTA#X!:Ooig--%PJ)@ruxDkRiesh-9P:0R$+3.,8FrM*QPNf^7Z,2N-G~@C6RP9~.p_W]omnm98,S*T5f;fIlLoeo$gAh#*]mLc0L[)&cnwdWKrK(gDFkXiQhsXZC%8EP%8kfN)i464muIWcI)vEx@(5f;Px%]E(L2fvT(kdm-^UfYl#BI4sh3O5Pek[-aV&Vd)VA[5~!41H.;Ok6.5;d7nV?@XwPbEeZ*Fh*%$:D6.04)&apXW/mEKnDpHNP.sIUK;;eV1S]^j5ij61L:7QrE.ku91,Zlz2Cxsw1WKyMxd8+KSm4^bfB@Rz0)ZePN.c)M1WNFP0F"⟩

@[no_expose] def rows : List Family := (decodeFamilies payload).getD []

def checkRows (rs : List Family) : Bool := rs.all DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.Family.check

private theorem payload_checked : checkFamiliesPayload 128 payload = true := by
  native_decide

theorem actual_check : checkRows rows = true :=
  decodeFamilies_sound 128 payload payload_checked

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.K9.Exterior.CoreRoutes.NineExterior.Block001
