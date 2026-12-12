module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block016
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r4,O3rMRyVq000yuK!0EWzW)tBPRW(vZkcbx@b+_LCRFg!];833gz(YQPYn;]=X$0d4D(E?&J^/&&0o~-c9zc!a^H0q$xjTQF7U]A,Wb+~!xPc:VR~g,4?eY;YRB&kY#rf!/e#c+cZJZe=V9nJ7Mjw&$Xkito0ogScei*~kM9b=M&VK~;i9L#-Y8;Q6XJ=_Ht6_T@LN=X:5??^o$BEyD((?fa?V-1ZV:vX-Rfo%58^,-?($NMzPf@oYxFJ,!~):rjBX8zhTzVuZVX1v-JPg&3ij6qq-0%zmf(iq;o/)b:Hgr2:+T39df-^$ZU(0F-9f6,1seSFCqQbxpv:O@vG0K2x4:0U-2kJ@2eeW.YBG)R9sc+LTYLU(z5Y&,].BHi40Oo"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block016
