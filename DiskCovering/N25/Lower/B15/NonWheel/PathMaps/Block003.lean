module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block003

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨3033, r"00C1&0RR[,1q1?EMpXy~G5]q+f[9-I[TEZL&vUVf;jQ^B23@NNO5K@FGdxUyQUNN5-LYBw=CjDFZC[M9c?SwAAbC]I:dU[A[+^Hx8?D[hQD%L~XQ7Y=KqWxzP5t[r5CMR0Kn4N12+@Xi!E[gAEnUtaD.J@Zy;)ftF8NM;9A*J42w&M$vIHe[2~n~H8vsi%tJ)pmAaaNVt/xbb5LV9cbC3f_M*G9JfNVi;,VhfsHvrQ4I1MY)Km$R&jsr?c@~10J1l6#.;w_.Y&wGAeFUSw/eaKhrssSs1R9(ynty7[[xb[!cAUL,M1uX!URUi@Gx0_0ufRkncR@Ov.C@l?s[MMyN$O5b#J.S3B[_3~natMvWKp$cPqkvBCjsSoS@yPbnpj&6rKrw)nXK-;9zYq$i&=(U45gWewHSaC%D1cJb32M:,-pITs4m5!*3s=4!S%ECVpd~1Yq.#=vNy-FqDx(27ln/rTU=L4epM+,a(9~foUWAw9T_KQu?c*n&5E8TiJtYQv79qnNE87e_wM+;TQG?$+2KyM]zhM8duSh])LJA,f0D:H23J;-sAgp78P/dcuD^A6FC;#b909BL5%OF454lx/,@[(2FVgj3u1yIBX@p82P2qDKOAcq[4]2Xxr2yz4i3dj%wf*gZ@2yz4fv&awv3vrLdR@+(*fJ&p10V.A2plk%PK$dY&31ke)LJPM=7JW/UCz5vW&-jpuTtJyf0#.1PaR;mJ(14Uc2ujEc0mLA8U%4e^WkWGECTM@?nXxrlRTRmp-rSqwk&q%s4@H7(L/x=sZ,=(B3T=w#A-mz%0+E2c1*o&)7xBypU&k-&PW,@D;nZ#k:HW-T=5_=z9lQcnBrUk+fHy-!0?5#gtDX6xU/6Yh9MHkeb3@1h%=6@1N.di/Wd^96-m,+VfJ#6x1f&jFy%8pi07Az+3xou%!,qWK.pC)G($6TO/&bXT2GP(s8%IDu?c;]JaP&k3L4Kp:q-]KMlz.zf8XK@yAO*PTM+GIMhz2=3AO$e#fE2=~08.W@0Ny%+PbdjU5LTf/1Q6-R9R-W$2O2u3O+X1qi2#&/0#X69O9&HEj-WeJI,&uf:xu;~q9m)4:$%unCegoK@8/J$8AnD=fH6a[F-M[N2+,?r)Sx9Gjavl:5*4s-12#J+4A^@54Lh.RLJ!f0?6!_!K/w=C$/kpsB0/5[2m[D-AO+a%1:B$^a9!I)X9eA~aN*Uv4jmvRhC5]INC[*,j=ZM8+hPFW0e*-F=rMjy1g=fjN.hqrQ9*dX1JXNZe[oEA^40;=JdA,Zd@eNw$;*Ye)mzK.2n$&OfV3cCf2swuQeZ8vVFkEAKw8)f1*8JlwqRS3VgxCGP+O/A!+k(n1OX),5DAEP(_lL&L-yA&5CGVBKoJ4m0ltTLAw:P*[3l=X3ExL"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block003
