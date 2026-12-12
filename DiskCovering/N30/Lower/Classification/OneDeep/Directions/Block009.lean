module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block009
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001ECT/lzmJm*;jmaqN/_Wp$=f.MLz:?230v@&:wV_cZ;xqz??~a9krica?0o!OSL;UUBG&md2HzD6+u(6&d&e!cZ?g,5)VqIgm%4520G+*cJh!R;w)CiB,hs;a&C!lJYcg9~W;k!f&JAxP3$5cUwY)tVw_Nv==2F~h-0.(?S+g$PHu&4Q=r!oVeQwXj;bw])y5_5NS5uTtG-?,E&YE[W*W%qTj$5M]3v:oMZgmHQ%@Q:4be?H=gWXlRe9gBgz82(8O5AY^[,/(u!^-GKE.me&Af5i.b02UqpSR==+t^oU,$X9Y0vqS-5Ht4aIQwxi]kH6h+MGoz-Ue9:k&;e[+dsBBhuZ,N;Q*1cvO+(*nIaeVk^+CBqJ60VKGT]:X-~#001"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block009
