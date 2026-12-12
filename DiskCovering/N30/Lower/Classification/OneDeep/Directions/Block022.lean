module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block022
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001[~v@0(Z=/;Sfv-~QfQxPB7d~zU)qo9;N(HXvN_Jzr5&O6jkEh)O8u_7zS!kPY~Z5ZrqN3OsFRPjK+oH5/k3I@@UQT:cg+j4iiElQLCk%.o&MjG,*7OXxJytfKIj8a1?i0fzW7?.%,eCpRc/Jr;aChaxpZEkG:gk6Pk2DLZsV5c*W%p)Y1?X_:vX/lZlgCk)zak;/G.8AYk~E-Zy2];zBcUpF5R?)Te(%UcYn3g[gW(/n$oRq+6%4VI5oUH,nWda*77xF,de1d&CQNF2C*]Rb[#5bz$b4;x?3!y]k;Tpx3fy?@WN9w=vCiiZD^JHtczRVe!F~Afp3#FZS#7qzL3:r)/HyQO-bL%:OxlgLz:=t,COZJ+kR%JZ[73N[,Yms05"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block022
