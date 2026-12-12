module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank6
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(4gdtf9~__AWm6#@0surt5C/j~y/.)bxR1$-38R4e0pu;p%mfr7BR!bja#9bw6@4^Ba2[e2+=Fs:VG#k~[L^erVQ&Q/w.Xd@Lva9tApnDD5NE)[?qX#5N+1-E-sFIX0RqWp#Q/mtCG=z#?&X+@0R(Xk0eDv8W&?;jBb-F@GHQX40D;?W5F$)*?9Vd3vEud=6c8%oFf0+MQ7NBmme@%W/$2bsJ8((GPy!01&/;p*!Al0o%]HByz^=NE!XN..8-j$:=zl;lAs_ZQA_9d[^8IB*FE1uhFg1Ek=E]OEKms5Eoz#GY.;1[OmaU$tC-.e;.nL%6&gSbIr;9_+jtB%3=BoMagtdP@xN+MXw47ef1H_L!eoB_Tf0vOHfr.3$02BcLgdPA9?;M8XTokeF1PIg=Ezo$Nr=Nyj)L:BuAP[T)J=M!62$8TJwgvA3E8PWM/]YxZh=b/zlq7&4dz5O-ey)Ge+(01GKt$RQ;BF1Xxpokdpo2B_06@w]BmxMEOE;t&SsnlN0t]TC4KDq_5~08Xx[+rx1@t[AXV.8k5C_Zg8Wu_8U*H_Pep(m2B@r0Kpad3JwvzyOGn*ygysUTiZXggvAR,rqgmQR18XIoBPo*pW=jwVUI~K4YzmUwNU3(x9lN:,G4+sc^f3k=,ijlzI2L53?2t,f.+ht;GYUUwz![t%gyV!P59)A4*vN6Da0^.&113H=L(,VnP7J=R-LK_z#5eNhut80P/-]C9FPlveY:ktSlLLmTyypgHEcf=%gVfr#BHL(DKoE]JeBIewKs#FZi1QgKufI(%5U(6uz%7;4ipsL[YB*3sn%,jqj@c)]q#T[vfU^32p0^/6[6lqY!lUs/T6_*ZlFo:W8bkJciI1=Qh8-o%cM#+Jx3v2[-tvr[xin8^hKnN.xAwVG!-e^9s&St#mKp;,yjgSN2xljm1vA2w7w[8neKnOL^GHL+vFC%$9F~?@la6lmFIE^15A?[z]DBi:#X!d&~@Px[T;SKRigcd*@ou2~-D+5NuIrdWp2m_/42t+]WidOtM:l.lGMwa=B1E3%fR#?b;-*LOanrOzQKtLdnL.q(Q[+$NXg_Qqo[_Ek!1Y^jx5Q!=$q%aGB+L@9wo[nuM1H_L!rw*cYy7_Z=!kuUOM2(XI,e?Dw*]*U/vjp;3=jwVKY_19];zWCmi7bj/1^Y!HJV*iro.6pKE#x)OC7.DrKDz)24+tZG(RKE8f8[^K3ZW27AXx+g-Lo%kBe[kgUH?fUvIqnfAP7W2/.&vP$8Lw3G*;!o?bZnXutjHCVoGVI28&8fpz:BsA:(M.z[TXxAfI)TfP@T/W().:#:F*5WW!^!i5n&ax~uRI4u6#4OQQDDMF1e7Bg+8.K=SKY=j:;TU-zho15gLEBEUi+UZ3eoTvKTi0D;J#2#61X@Q[w#KHbHjR[i(7B1]BMQ[5kLKg(16GRk9QlK~S]I1ogYOiW~:J8uN%B+=x"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank6
