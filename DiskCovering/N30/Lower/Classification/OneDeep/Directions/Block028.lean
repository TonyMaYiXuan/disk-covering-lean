module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block028
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000asdDUiW?ZwYm[(x6&2;qMX!jIc~T/$tcYgOA?tRBc%:OYZ$?bk(XNslZt#Yzjv.e92wdG96;sQk;a^]BRD1_8AJQQoC[drX=(yiCgDKJ$t=McWT@Xx0NcD&$N+JhMw1HsKAUjl*2c-%A8A,qh=@dp2qD22BSU,.E&($v_=u$j%e)6tU]I00[EN(ueOpls:Q]wN,@s-U)xO_;YKQDPb%npxV52Mr*.n$HuJjr~.BVRIj6U=zz?FK4i(!B6eYdhFHj??Jrwd:7?hVyO%yxwH&I8r*~LXN556Q,Ze/&^#h;!4*TKRYcs&iIaO$zzu.B-;ccIQG2tE)PBYo6oCG?Y!D006gIAzBl_RP48bocjwSs]PZES]R.%6Lv/R)2o10w185J;"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block028
