module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block024
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r4,O3rMRyVq000yuz.*!:pN5~GG2p(L55rE/9vW[u-icru8ctu~qo*+*B8D-HX@g)utdZfM[yLtQ-o+Ps9vPa@-g-=U89w.jA.)KNT0aZJOs#lhF0Twv1:uG2yf8gkh4rn3ymkE,Ldi1l+E[u_aZAG8=pxKmFAE[Z-a+a]D,H4mq)-gwbqpcG(OR4,A34H@j2tJ$QNnG~oF(lt!cWt?BmG5TFVyaw?-mJj)*qZ9Yk^TIP=EsdiNWeuoE;3B!Nk~r8x=g_omsIQjiiymTHzcRw~=hg5gZlmiNQ$R91^@d!5iH[5KY~I;A~vjP4IERU!I%^4QIf,qu?1f=FH]:4f+-ARS($sib#9~Qa%CF9]@tsfCi($/F%&V/]sk;u!G-?59t@"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block024
