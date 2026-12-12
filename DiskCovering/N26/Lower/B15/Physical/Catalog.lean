module

public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block000
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block001
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block002
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block003
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block004
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block005
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block006
public import DiskCovering.N26.Lower.B15.Physical.Blocks.Block007

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

structure CheckedBlock where
  data : Exact.Certificate.CompactStream.Payload
  verified : accepted data=true

def blocks : List CheckedBlock := [
  ⟨Blocks.Residual.B15Physical.Block000.code,Blocks.Residual.B15Physical.Block000.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block001.code,Blocks.Residual.B15Physical.Block001.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block002.code,Blocks.Residual.B15Physical.Block002.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block003.code,Blocks.Residual.B15Physical.Block003.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block004.code,Blocks.Residual.B15Physical.Block004.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block005.code,Blocks.Residual.B15Physical.Block005.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block006.code,Blocks.Residual.B15Physical.Block006.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block007.code,Blocks.Residual.B15Physical.Block007.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block008.code,Blocks.Residual.B15Physical.Block008.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block009.code,Blocks.Residual.B15Physical.Block009.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block010.code,Blocks.Residual.B15Physical.Block010.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block011.code,Blocks.Residual.B15Physical.Block011.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block012.code,Blocks.Residual.B15Physical.Block012.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block013.code,Blocks.Residual.B15Physical.Block013.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block014.code,Blocks.Residual.B15Physical.Block014.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block015.code,Blocks.Residual.B15Physical.Block015.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block016.code,Blocks.Residual.B15Physical.Block016.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block017.code,Blocks.Residual.B15Physical.Block017.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block018.code,Blocks.Residual.B15Physical.Block018.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block019.code,Blocks.Residual.B15Physical.Block019.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block020.code,Blocks.Residual.B15Physical.Block020.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block021.code,Blocks.Residual.B15Physical.Block021.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block022.code,Blocks.Residual.B15Physical.Block022.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block023.code,Blocks.Residual.B15Physical.Block023.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block024.code,Blocks.Residual.B15Physical.Block024.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block025.code,Blocks.Residual.B15Physical.Block025.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block026.code,Blocks.Residual.B15Physical.Block026.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block027.code,Blocks.Residual.B15Physical.Block027.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block028.code,Blocks.Residual.B15Physical.Block028.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block029.code,Blocks.Residual.B15Physical.Block029.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block030.code,Blocks.Residual.B15Physical.Block030.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block031.code,Blocks.Residual.B15Physical.Block031.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block032.code,Blocks.Residual.B15Physical.Block032.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block033.code,Blocks.Residual.B15Physical.Block033.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block034.code,Blocks.Residual.B15Physical.Block034.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block035.code,Blocks.Residual.B15Physical.Block035.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block036.code,Blocks.Residual.B15Physical.Block036.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block037.code,Blocks.Residual.B15Physical.Block037.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block038.code,Blocks.Residual.B15Physical.Block038.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block039.code,Blocks.Residual.B15Physical.Block039.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block040.code,Blocks.Residual.B15Physical.Block040.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block041.code,Blocks.Residual.B15Physical.Block041.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block042.code,Blocks.Residual.B15Physical.Block042.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block043.code,Blocks.Residual.B15Physical.Block043.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block044.code,Blocks.Residual.B15Physical.Block044.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block045.code,Blocks.Residual.B15Physical.Block045.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block046.code,Blocks.Residual.B15Physical.Block046.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block047.code,Blocks.Residual.B15Physical.Block047.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block048.code,Blocks.Residual.B15Physical.Block048.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block049.code,Blocks.Residual.B15Physical.Block049.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block050.code,Blocks.Residual.B15Physical.Block050.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block051.code,Blocks.Residual.B15Physical.Block051.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block052.code,Blocks.Residual.B15Physical.Block052.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block053.code,Blocks.Residual.B15Physical.Block053.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block054.code,Blocks.Residual.B15Physical.Block054.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block055.code,Blocks.Residual.B15Physical.Block055.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block056.code,Blocks.Residual.B15Physical.Block056.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block057.code,Blocks.Residual.B15Physical.Block057.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block058.code,Blocks.Residual.B15Physical.Block058.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block059.code,Blocks.Residual.B15Physical.Block059.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block060.code,Blocks.Residual.B15Physical.Block060.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block061.code,Blocks.Residual.B15Physical.Block061.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block062.code,Blocks.Residual.B15Physical.Block062.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block063.code,Blocks.Residual.B15Physical.Block063.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block064.code,Blocks.Residual.B15Physical.Block064.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block065.code,Blocks.Residual.B15Physical.Block065.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block066.code,Blocks.Residual.B15Physical.Block066.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block067.code,Blocks.Residual.B15Physical.Block067.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block068.code,Blocks.Residual.B15Physical.Block068.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block069.code,Blocks.Residual.B15Physical.Block069.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block070.code,Blocks.Residual.B15Physical.Block070.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block071.code,Blocks.Residual.B15Physical.Block071.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block072.code,Blocks.Residual.B15Physical.Block072.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block073.code,Blocks.Residual.B15Physical.Block073.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block074.code,Blocks.Residual.B15Physical.Block074.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block075.code,Blocks.Residual.B15Physical.Block075.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block076.code,Blocks.Residual.B15Physical.Block076.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block077.code,Blocks.Residual.B15Physical.Block077.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block078.code,Blocks.Residual.B15Physical.Block078.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block079.code,Blocks.Residual.B15Physical.Block079.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block080.code,Blocks.Residual.B15Physical.Block080.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block081.code,Blocks.Residual.B15Physical.Block081.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block082.code,Blocks.Residual.B15Physical.Block082.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block083.code,Blocks.Residual.B15Physical.Block083.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block084.code,Blocks.Residual.B15Physical.Block084.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block085.code,Blocks.Residual.B15Physical.Block085.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block086.code,Blocks.Residual.B15Physical.Block086.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block087.code,Blocks.Residual.B15Physical.Block087.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block088.code,Blocks.Residual.B15Physical.Block088.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block089.code,Blocks.Residual.B15Physical.Block089.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block090.code,Blocks.Residual.B15Physical.Block090.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block091.code,Blocks.Residual.B15Physical.Block091.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block092.code,Blocks.Residual.B15Physical.Block092.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block093.code,Blocks.Residual.B15Physical.Block093.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block094.code,Blocks.Residual.B15Physical.Block094.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block095.code,Blocks.Residual.B15Physical.Block095.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block096.code,Blocks.Residual.B15Physical.Block096.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block097.code,Blocks.Residual.B15Physical.Block097.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block098.code,Blocks.Residual.B15Physical.Block098.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block099.code,Blocks.Residual.B15Physical.Block099.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block100.code,Blocks.Residual.B15Physical.Block100.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block101.code,Blocks.Residual.B15Physical.Block101.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block102.code,Blocks.Residual.B15Physical.Block102.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block103.code,Blocks.Residual.B15Physical.Block103.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block104.code,Blocks.Residual.B15Physical.Block104.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block105.code,Blocks.Residual.B15Physical.Block105.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block106.code,Blocks.Residual.B15Physical.Block106.checked⟩,
  ⟨Blocks.Residual.B15Physical.Block107.code,Blocks.Residual.B15Physical.Block107.checked⟩]

def physicalFaces : List DiskCovering.N26.Lower.Residual.FanTopology.Faces :=
  blocks.flatMap (fun b => (rows b.data).map PriceRow.faces)

theorem physical_excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : DiskCovering.N26.Lower.Residual.FanTopology.Faces}
    (ht : fs∈physicalFaces) (T : Chart D fs) (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) : False := by
  obtain ⟨b,_,hp⟩ := List.mem_flatMap.mp ht
  obtain ⟨p,hin,heq⟩ := List.mem_map.mp hp
  subst fs
  exact excludes p (row_pass b.verified hin) T hm hb cap

end DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical
