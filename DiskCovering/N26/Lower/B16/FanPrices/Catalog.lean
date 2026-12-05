module

public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block000
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block001
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block002
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block003
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block004
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block005

@[expose] public section

namespace DiskCovering.N26.Residual.B16FanPrices
structure Block where
  data : CompactData.Payload
  valid : accepted data=true

def blocks : List Block := [
  ⟨Blocks.Block000.code,Blocks.Block000.checked⟩,
  ⟨Blocks.Block001.code,Blocks.Block001.checked⟩,
  ⟨Blocks.Block002.code,Blocks.Block002.checked⟩,
  ⟨Blocks.Block003.code,Blocks.Block003.checked⟩,
  ⟨Blocks.Block004.code,Blocks.Block004.checked⟩,
  ⟨Blocks.Block005.code,Blocks.Block005.checked⟩]

def catalog := blocks.flatMap fun b => (rows b.data).map PriceRow.faces

theorem paid {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : FanTopology.Faces}
    (mem : fs∈catalog) (T : Chart D fs) (hm : D.m=26) (hb : D.B=16) (cap : R≤workingUpper) : False := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp entry
  exact excludes p (row_pass b.valid hp) T hm hb cap

end DiskCovering.N26.Residual.B16FanPrices
