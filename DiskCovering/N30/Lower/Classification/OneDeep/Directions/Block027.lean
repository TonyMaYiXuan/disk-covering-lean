module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block027
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000t?oi5qGekkgZ9uPrM3j.ZU8zPpRR;E)1eJp/q-A,1;^1-9dG$M+#Rlf4;CZ(!speOx$oV=dXaJMO5B/[H!fqI&4_lG,MQIiPIT:aoZwv+AvaA!jnzEob-,HHknV3W+naCQ/ES#at5w^GU3aj#UJ7n$iYuA.Z02USIg[EQV]v(teBOf2H:fL?:*(eOaXEX%;p.wrmik[#rZ:goZSzp&eM&iFZ^+x9Q.ZXG.wMuwO1/7~A%7mZU*xV)05p?2?(5c)$uYG6O4&emP^z$Qv.]q,1dJqlTnQLWLPU8%khf4_6cilXjR+YeLO#g-ox(l;?p6,&Bdhc(.ZTO@cS9ctP_QP0IN*(R6(d5Fh]?pAFx5l+%25pBv@@.h5[!Yw*GR850xBIu"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block027
