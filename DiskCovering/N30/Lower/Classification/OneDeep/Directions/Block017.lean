module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block017
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001)B?wjm_zh0SZ([-ZNE_ex8[be]7+B1dFmY2HAqU^sh;ZzMyq]fD]rJVE%SP,zD(7y#X7%T8(9]&t4KEZZLZ$&O55A*[+GF5Z(UW_:VCb[DcA(.YYFAOVr93Wan^#5+TL2MTgcUtc*;Tx4:oXXn$TTu+EuOKQ^,Iyq@/nbcJ5Vc,L)-5v+cLWCbx[Rw*%]T-:T]eqHWdEb,Ik)w=d4t/*4u;0dBt*J/_8LydYbhmP:O-4]lu,t-!ztxf5RM96RQ1!F_+z=8VYC0jJzPTkaCn@X7$AeoX_Lii4Q=LR^g5c7EOSKW:kqw,V6bZm5Buv[NR;DPQfW;e=+J[(u;BunvrsDMs1,qqIKP]oiXNzqMIW+K/fFIh2t.icJ&kD8crX01"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block017
