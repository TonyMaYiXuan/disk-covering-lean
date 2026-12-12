module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block013
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u*,5+D*100000ssR81*#&e/0i6_nXGR?i(Xp*;cH3ALQq/=:wE*29Fc(O/]nA)1bf8N^Dx%Q*OSAqRZ0^/)H?I]T:vYKboix78P0zCVo2-$_%O@:i$kKH1?4&hBH&8~g)HrNx7t0pyTEwz,u.Bh%Dfd#aRn*cfbv@FQQQp9c46onatLHaW?@^sdT6JS-U0W)/S6r?s[:Uh_[sB&gxFmIl#a(1RXIY/E)]ARktGd(KBD3aothHTj97kK!&DR&_b.Uc;b.VG$]Hvqg:et6zv8C6bR(0?Ioqk5EU:2&7CaRLx:Y!!Vrv!Epd!2=chhihC*r@T@GD;pLj,sn_sAV0F2ghV0k/ZBec2UZGmSUbv6Q=kwX~CyvYz5h)/XP*vU7h_!XZEHu8).tt0$O3("⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block013
