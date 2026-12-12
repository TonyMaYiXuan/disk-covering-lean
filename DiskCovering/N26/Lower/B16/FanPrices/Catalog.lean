module

public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block000
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block001
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block002
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block003
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block004
public import DiskCovering.N26.Lower.B16.FanPrices.Blocks.Block005

@[expose] public section

namespace DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
structure Block where
  data : Exact.Certificate.CompactStream.Payload
  valid : accepted data=true

def blocks : List Block := [
  ⟨Blocks.Residual.B16FanPrices.Block000.code,Blocks.Residual.B16FanPrices.Block000.checked⟩,
  ⟨Blocks.Residual.B16FanPrices.Block001.code,Blocks.Residual.B16FanPrices.Block001.checked⟩,
  ⟨Blocks.Residual.B16FanPrices.Block002.code,Blocks.Residual.B16FanPrices.Block002.checked⟩,
  ⟨Blocks.Residual.B16FanPrices.Block003.code,Blocks.Residual.B16FanPrices.Block003.checked⟩,
  ⟨Blocks.Residual.B16FanPrices.Block004.code,Blocks.Residual.B16FanPrices.Block004.checked⟩,
  ⟨Blocks.Residual.B16FanPrices.Block005.code,Blocks.Residual.B16FanPrices.Block005.checked⟩]

def catalog := blocks.flatMap fun b => (rows b.data).map PriceRow.faces

theorem paid {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : DiskCovering.N26.Lower.Residual.FanTopology.Faces}
    (mem : fs∈catalog) (T : Chart D fs) (hm : D.m=26) (hb : D.B=16) (cap : R≤workingUpper) : False := by
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp entry
  exact excludes p (row_pass b.valid hp) T hm hb cap

end DiskCovering.N26.Lower.B16.FanPrices.Residual.B16FanPrices
