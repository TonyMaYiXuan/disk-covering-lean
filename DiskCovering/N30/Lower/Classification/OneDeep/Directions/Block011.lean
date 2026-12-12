module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block011
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000o&f*/qGg*Pga*(bskQ?;ZU6ckpPq$~&!G*Q/q-x21=XP:9&h-i937s34:zB$!ROVddGF!HdXjPNOB^YhM/oEU&4/fF,Few*K6LJLoZy[nAxBL/k.~lrb-)@cklt=H*PC!1/ETQqt6ALJUU#s0o(f)RiYJ,*YvyLh[IEuqV]&.teIA0oN2n*5:*wYNaQS/5,d%2cminIgrbor!aq~~*eM$LaZ]Al@PnB^;.wNJ/O2PW2B7YuvpX8oV05X&0?rYYfsWG@#O4:knQ4lN^#15L01dF74Tj:~4Iz)OwkhhR!6eJwlkq8*1LO!Veow@~*=]bshqpSof.Z%m^ctalOkky(uINptP6r)0.XvzT(FxEr,%8;A(#73fv5[v/F*C;+!0xBLv"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block011
