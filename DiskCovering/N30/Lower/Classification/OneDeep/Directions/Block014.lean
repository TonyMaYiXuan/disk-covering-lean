module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block014
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001bOQhYRq?c]!uFMldroC2sQ!~hWl0o0q(dIn]qJid7q!Y!+W@e8j#O/.3Nl&k7Vh=WSbJ)1y^(I#+)G59kD:-i(BDsPU8lEv)7#jn;fEn%0_2jhwFL0=fmeHk8ok5rX5zs:+-H#Wku~;khrVYU7rL[=?$:1dSxwC%3AxkWH$Yp$/*4#(FRs5P&C?ibx!0ShD5G@B$Zol_&DfgayFT0xZA*B[Rc,P&;U]z^u9V&1KO4TCb9g4TZx1$/.0]Zzjak9Xt1kJxWVbh#apv/LnBIY[o6;.$dY[bKT~+_=(!JDg*KiH&.gvZJY&X1WM)(@B,xTXe.jrJU,mCT,HEa[nt1NG%8qM]R[M%RtH]N/g]7+I7nW[M,B^hxmr$,z0)+2u504"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block014
