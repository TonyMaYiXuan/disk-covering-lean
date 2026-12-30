module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchurNative
public import DiskCovering.N30.Lower.NativeKernel
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Energy.Schur.HermitianSchurNative
meta import DiskCovering.N30.Lower.NativeKernel

/-! Two shared Hermitian obstruction certificates for the global lower bound:
    1. `B = 16, K = 10, d = 4` (`K4e(2,3,2,3)`).
    2. `B = 17, K = 9, d = 4` (`K4e(2,2,2,3)`).
    Uses the same `CompactStream.Payload` layout as `GlobalOracle`. -/

namespace DiskCovering.N30.Lower.Certificates.GlobalOracleShared

open DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

def d4_obstructions20_n30_shared_herm : Payload := { size := 675, encoded := "0^8S*0s#f14,E(fGaM5U0Aw-WCIC/m@3h(:@#-n%c&^QZu)@V*mlOS:m2ZgN.=@ckbcwVBwQ-pJ%63jvO8HF3/xIkwb^3.G:&((@oUA^u$ix6n+1k-?54+l55CXV_FKzB/T2KJ4D~p:uzQ&XQKnmj4v8%15X+Q$Ft_AKkWPQW]yg+6q0J?0dAOdj+wi.n62nz^1e@7+nbn_J54ZCCW6e;I=-,f03o(D^UQ!83ra=Y7pZ7ywkMF@Db$]Q;^]/_T%hHB!9k%Yh9UbPQd-S8?6p#UntPEw^sa5WewyidlPW2Jyp6@LncYe5~I0q~h]qFF8z[jD[$.odHZUUK-8#n[zb(LX[!$;Q29?(!GNw~=;deww8iq#!(B6*EjezI9y$i(1_72Z)&yU@4bwUCAo:/dh?&[1dA8bW7B!A[g0_kkPd)pGs~D#ixWL7Yqo_J-L[CWfGS/o&?h=2~%?KbV]3Ra-nB^(*bMRiT*YO2Bj!GF$4zf)!_WX@o&UqSKYhP8Tcj0*YNE:c$Yp6Z1,vaYd^Ps/m=7DhuZHRqPb_&EAOf:;^X1k1e4gK=~Y,zCs8W@,Y7=vQc)E45g)=.MXXd#tI&urZ[#CX:2jEt(X8b(45vkIxUH$Vxr!Nz$gN=_s;6rpkIbuLUErzYDdK;^ap8$lsXBA?C6%v[Do=,d#;sfuqNMQC:M4(0jQ!%C4n!w;h/~7)Vfg;nDUZ+v;kLX4#Y[hwkNAKUh:XO]LF5D9OjDgg._%L~w^TM+5+FC4A9Ba~z~6LZYRPC-yPR+Kp(rrj1X(1kPGKLl5$_CTx*uw_Pm1ZF?6ti*by+zh*6I~lwj7I:@6o!baaNya+Rw&uF0/B!CRxd3N9S;e6mw1mB$sM6kcKO&ZcO2YBWpE[R0ql?0JUuJbnM[f0QD1Q=B)DG60/(GY&Gf$!*fz)=lo(_lC2&#m5CBne@jw3$hm82v~ntuqz%YS(+3t*azb9Ha[-*;5rPvXrC0Xev02Atm2wwiboJSH@qCoSp_3rbdJt+$C)o:Ow#]WvEX.3/BZ~11ugRLtaiY?(,ua3mie,?CZV_N2TZ.-twVRqmk72aCs#PXb(Ja8nl*h4gcl.?-9wkrH!8?l%QD/)PGx)@%lYezS[^WfkX+):da9v+ptB0EcBim7j@?)256K6#SOK1vr33tj9%ZQ2UL=~[m2@wZ~ElOA@i8;g/PIU]]0H" }

def hermitianPayloads : Array Payload := #[d4_obstructions20_n30_shared_herm]

def checkHermitianPayload (p : Payload) : Bool :=
  match p.decode with
  | some arr =>
    (DiskCovering.N30.Lower.NativeKernel.VoronoiK5.checkHermitianBundleFromArray
      DiskCovering.Energy.Schur.HermitianSchurNative.checkTerms arr).isSome
  | none => false

def checkShard : Bool := hermitianPayloads.all checkHermitianPayload

end

end DiskCovering.N30.Lower.Certificates.GlobalOracleShared
