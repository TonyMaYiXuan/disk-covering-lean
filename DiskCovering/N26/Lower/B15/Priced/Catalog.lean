module

public import DiskCovering.N26.Lower.Residual.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced

structure Block where
  blob : Exact.Certificate.CompactStream.Payload
  checked : atlasChecked blob=true

def blocks : List Block := [
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block000.code,DiskCovering.N26.Lower.Residual.B15Priced.Block000.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block001.code,DiskCovering.N26.Lower.Residual.B15Priced.Block001.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block002.code,DiskCovering.N26.Lower.Residual.B15Priced.Block002.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block003.code,DiskCovering.N26.Lower.Residual.B15Priced.Block003.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block004.code,DiskCovering.N26.Lower.Residual.B15Priced.Block004.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block005.code,DiskCovering.N26.Lower.Residual.B15Priced.Block005.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block006.code,DiskCovering.N26.Lower.Residual.B15Priced.Block006.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block007.code,DiskCovering.N26.Lower.Residual.B15Priced.Block007.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block008.code,DiskCovering.N26.Lower.Residual.B15Priced.Block008.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block009.code,DiskCovering.N26.Lower.Residual.B15Priced.Block009.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block010.code,DiskCovering.N26.Lower.Residual.B15Priced.Block010.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block011.code,DiskCovering.N26.Lower.Residual.B15Priced.Block011.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block012.code,DiskCovering.N26.Lower.Residual.B15Priced.Block012.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block013.code,DiskCovering.N26.Lower.Residual.B15Priced.Block013.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block014.code,DiskCovering.N26.Lower.Residual.B15Priced.Block014.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block015.code,DiskCovering.N26.Lower.Residual.B15Priced.Block015.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block016.code,DiskCovering.N26.Lower.Residual.B15Priced.Block016.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block017.code,DiskCovering.N26.Lower.Residual.B15Priced.Block017.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block018.code,DiskCovering.N26.Lower.Residual.B15Priced.Block018.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block019.code,DiskCovering.N26.Lower.Residual.B15Priced.Block019.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block020.code,DiskCovering.N26.Lower.Residual.B15Priced.Block020.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block021.code,DiskCovering.N26.Lower.Residual.B15Priced.Block021.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block022.code,DiskCovering.N26.Lower.Residual.B15Priced.Block022.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block023.code,DiskCovering.N26.Lower.Residual.B15Priced.Block023.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block024.code,DiskCovering.N26.Lower.Residual.B15Priced.Block024.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block025.code,DiskCovering.N26.Lower.Residual.B15Priced.Block025.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block026.code,DiskCovering.N26.Lower.Residual.B15Priced.Block026.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block027.code,DiskCovering.N26.Lower.Residual.B15Priced.Block027.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block028.code,DiskCovering.N26.Lower.Residual.B15Priced.Block028.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block029.code,DiskCovering.N26.Lower.Residual.B15Priced.Block029.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block030.code,DiskCovering.N26.Lower.Residual.B15Priced.Block030.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block031.code,DiskCovering.N26.Lower.Residual.B15Priced.Block031.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block032.code,DiskCovering.N26.Lower.Residual.B15Priced.Block032.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block033.code,DiskCovering.N26.Lower.Residual.B15Priced.Block033.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block034.code,DiskCovering.N26.Lower.Residual.B15Priced.Block034.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block035.code,DiskCovering.N26.Lower.Residual.B15Priced.Block035.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block036.code,DiskCovering.N26.Lower.Residual.B15Priced.Block036.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block037.code,DiskCovering.N26.Lower.Residual.B15Priced.Block037.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block038.code,DiskCovering.N26.Lower.Residual.B15Priced.Block038.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block039.code,DiskCovering.N26.Lower.Residual.B15Priced.Block039.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block040.code,DiskCovering.N26.Lower.Residual.B15Priced.Block040.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block041.code,DiskCovering.N26.Lower.Residual.B15Priced.Block041.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block042.code,DiskCovering.N26.Lower.Residual.B15Priced.Block042.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block043.code,DiskCovering.N26.Lower.Residual.B15Priced.Block043.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block044.code,DiskCovering.N26.Lower.Residual.B15Priced.Block044.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block045.code,DiskCovering.N26.Lower.Residual.B15Priced.Block045.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block046.code,DiskCovering.N26.Lower.Residual.B15Priced.Block046.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block047.code,DiskCovering.N26.Lower.Residual.B15Priced.Block047.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block048.code,DiskCovering.N26.Lower.Residual.B15Priced.Block048.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block049.code,DiskCovering.N26.Lower.Residual.B15Priced.Block049.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block050.code,DiskCovering.N26.Lower.Residual.B15Priced.Block050.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block051.code,DiskCovering.N26.Lower.Residual.B15Priced.Block051.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block052.code,DiskCovering.N26.Lower.Residual.B15Priced.Block052.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block053.code,DiskCovering.N26.Lower.Residual.B15Priced.Block053.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block054.code,DiskCovering.N26.Lower.Residual.B15Priced.Block054.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block055.code,DiskCovering.N26.Lower.Residual.B15Priced.Block055.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block056.code,DiskCovering.N26.Lower.Residual.B15Priced.Block056.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block057.code,DiskCovering.N26.Lower.Residual.B15Priced.Block057.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block058.code,DiskCovering.N26.Lower.Residual.B15Priced.Block058.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block059.code,DiskCovering.N26.Lower.Residual.B15Priced.Block059.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block060.code,DiskCovering.N26.Lower.Residual.B15Priced.Block060.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block061.code,DiskCovering.N26.Lower.Residual.B15Priced.Block061.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block062.code,DiskCovering.N26.Lower.Residual.B15Priced.Block062.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block063.code,DiskCovering.N26.Lower.Residual.B15Priced.Block063.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block064.code,DiskCovering.N26.Lower.Residual.B15Priced.Block064.checked⟩,
  ⟨DiskCovering.N26.Lower.Residual.B15Priced.Block065.code,DiskCovering.N26.Lower.Residual.B15Priced.Block065.checked⟩]

def charts : List Chart := blocks.flatMap fun b => atlas b.blob

end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
