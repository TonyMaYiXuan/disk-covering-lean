module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block015
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(3kU&$4,O3sMP;EZ000yupdSDL4Nrd@2fwV,,]k3G[Lvz0YDIDH9su^Nq.jJGJ?^8.0aZmL,/X?,(6SGJGe?LQv*1yva4!=F15.u@J2%0]6M4RH@jU&abpUWiDklWXL~v3!M+JLua9tMO1^w?PXI7F&#b(5CHbzGVVghh+[X:ipLU4MO2M6(8aD#QO2z?+7i_hj0^5Lhf?%aK*PWEt.$wvu$FmRi6/LzvjaH4d43SC8NsT44W!$72PZ-&qv,sRz5c)ToymxZRe=V9p27edm)=!2L[TK.c^TM2ky$S(]J)!~KeyfHmRhBc-E$aH/eK87-z;~=)G.[LnRE*/=0vEiI89vSAp-h.]C8X_otqo[vZPUa[!:,:HinP/gpVg4F!pW&x&]u+Ln0Ed"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block015
