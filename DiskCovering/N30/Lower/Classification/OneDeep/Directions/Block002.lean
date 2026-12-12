module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block002
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&2LJ(q5fKp(5+D%~00000kpTbzlCPbkEiu]~@I-n,o7vzJ]hS:!*[t#=m]B$ZW:bS*bvkF+6Um*FKFQfA51o*WDcI:0eT.bu*r[,ih:/HyXq1~BeM]Zg)Zm;jP&3#jCB1,Mh1cYj,Fz)n*P#@?clB7)T=^mLsa+q_74$uGVQ1GEIGt_*tJcz1,D:e/)]B-WW[Sw#L:9o?0d6bS*94tna%I)~NF7~uo7J+]U0B@A)o9m;R5g0f9v9Aig;^6lSP=,MgDce1Q~gTCQ[CjnT_AbW)Hs,yK?/:C:X@JlHIJ9m*&1Cule5#CTpc$,&C?U7eKJ9p()*d6Eis$ns#)Hh6[%3aS^6P#qyN%aU@B!32hs&vogKNT(XrZ~7.sG.U0UGX0k93x"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block002
