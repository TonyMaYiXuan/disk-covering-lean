module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
meta import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block019
open DiskCovering.N30.Lower.Classification.TenDisk

def code : Exact.Certificate.CompactStream.Payload := ⟨129, r"0^8S*2mt^s4h-+oXA%$(0C6KlKL7v#qJ=9JSk.o:E*7D~-=TX^HD.?&eUy02b~iI4SaJ+lU:z[wdBncg%wp~R#:-_0ZY;v[2(fipVz@NzN~]%ODcMyTqzh8Kg1tmM)im_ZeN$_,nM;*I?(kbQ?op[fQNKw2MNT6i4uFXx9_*W85QrvJCVzskA==%Gr=_kuo_BMyc*4BG+)D4NRx7bF:~4.70l8xwLgFlP[+G6LZMLTAwgQ@w)TnDcMIojx,e!HPp&5#7BxHB80gD:P.[Fv&Ke1c^[(b]5,_Un_Ntdy+O.r1$(RaB#t/JsxcSTdFT&T[)aPm0l[T?iSvFGN;;w:BNR(l7%$:mn[&,7QrKKI^T@.Ma7/)3zN1?e"⟩
attribute [irreducible] code

def block : PointBlock where
  code := code
  rows := (decodePairs code).getD []
  rows_eq := rfl
  valid := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Directions.Block019
