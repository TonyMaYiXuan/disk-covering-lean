module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block030
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0RdA(2mk;r5)u&*GB6Sn00001gaZHoRqyQ@!S.Ds[%Y-nsQ]BiW/RwMBtrhx]oiXO54FmX+W[pej%0105-9lq7VY,VSNm#leYWh1+)PBAkRk;t5Z?y-U7xpo&)e9=;fFC]0_:8nxdiX[fmZv38hyj;R?q_y+-I/$kvaFmh(2c9C%UV0?$%[cSuM:Z1,aB7w;JdU/*D*(FV4Rf(bG/dIoDgLD4TV4$8NdDt/OF6yFVNcZBux~R&DXO4ViZCu9Ds0KHI*bYj[I$Zx2S5.1El!jhVr%vo7@#WVW_Kan^#6mfnHPThgJ4dY~^#U1kA0)V.Sh7jNzC.gLBGYqz]^HuxM],xUi-.k4hW,z)XoMQjUvt1EA$8m-w^?_f=Ux88!8]7@O7naUj2DL(4oCq~/#)*F7_04"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block030
