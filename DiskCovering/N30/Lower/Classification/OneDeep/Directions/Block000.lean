module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block000
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"00C1&2LJ(q4h-+nMRySo000yuAb(&0FTcZ3H1RWdX~fL=(+*+yN)s&b9$(^bNz6^TNMk%SCRp&$tdqk%];82JE.7@jgz(FaGs7r3uMCL!cw/NS!xSU&7,2HI!3r+k@EtjhBG?_jSM.Cu$u-40mM-r.6;j?9%fiUFUKQ!f=T?Yvg,LvZ6uknIQA99~K2ch=+(*vg[6$DL1j$Yk6TP=fQCQ(1PV0nVVa?c!AGkrq-NbpN3xm~KE)KzUxHzTy-MmxJgF9qo3[v@4E^!u[ubSaFl5OPRnZXl+hbk=!oj?DvcVOUx/KF!#!OjM$p12p6Ti]XOd.dcgfZ#!z6/+!x)eqV5B9cA.WhcNN0QdlOp8uSW,]lf3[qEC=80pa"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block000
