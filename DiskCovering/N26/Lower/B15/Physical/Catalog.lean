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

namespace DiskCovering.N26.Residual.B15Physical

structure CheckedBlock where
  data : CompactData.Payload
  verified : accepted data=true

def blocks : List CheckedBlock := [
  ⟨Block000.code,Block000.checked⟩,
  ⟨Block001.code,Block001.checked⟩,
  ⟨Block002.code,Block002.checked⟩,
  ⟨Block003.code,Block003.checked⟩,
  ⟨Block004.code,Block004.checked⟩,
  ⟨Block005.code,Block005.checked⟩,
  ⟨Block006.code,Block006.checked⟩,
  ⟨Block007.code,Block007.checked⟩,
  ⟨Block008.code,Block008.checked⟩,
  ⟨Block009.code,Block009.checked⟩,
  ⟨Block010.code,Block010.checked⟩,
  ⟨Block011.code,Block011.checked⟩,
  ⟨Block012.code,Block012.checked⟩,
  ⟨Block013.code,Block013.checked⟩,
  ⟨Block014.code,Block014.checked⟩,
  ⟨Block015.code,Block015.checked⟩,
  ⟨Block016.code,Block016.checked⟩,
  ⟨Block017.code,Block017.checked⟩,
  ⟨Block018.code,Block018.checked⟩,
  ⟨Block019.code,Block019.checked⟩,
  ⟨Block020.code,Block020.checked⟩,
  ⟨Block021.code,Block021.checked⟩,
  ⟨Block022.code,Block022.checked⟩,
  ⟨Block023.code,Block023.checked⟩,
  ⟨Block024.code,Block024.checked⟩,
  ⟨Block025.code,Block025.checked⟩,
  ⟨Block026.code,Block026.checked⟩,
  ⟨Block027.code,Block027.checked⟩,
  ⟨Block028.code,Block028.checked⟩,
  ⟨Block029.code,Block029.checked⟩,
  ⟨Block030.code,Block030.checked⟩,
  ⟨Block031.code,Block031.checked⟩,
  ⟨Block032.code,Block032.checked⟩,
  ⟨Block033.code,Block033.checked⟩,
  ⟨Block034.code,Block034.checked⟩,
  ⟨Block035.code,Block035.checked⟩,
  ⟨Block036.code,Block036.checked⟩,
  ⟨Block037.code,Block037.checked⟩,
  ⟨Block038.code,Block038.checked⟩,
  ⟨Block039.code,Block039.checked⟩,
  ⟨Block040.code,Block040.checked⟩,
  ⟨Block041.code,Block041.checked⟩,
  ⟨Block042.code,Block042.checked⟩,
  ⟨Block043.code,Block043.checked⟩,
  ⟨Block044.code,Block044.checked⟩,
  ⟨Block045.code,Block045.checked⟩,
  ⟨Block046.code,Block046.checked⟩,
  ⟨Block047.code,Block047.checked⟩,
  ⟨Block048.code,Block048.checked⟩,
  ⟨Block049.code,Block049.checked⟩,
  ⟨Block050.code,Block050.checked⟩,
  ⟨Block051.code,Block051.checked⟩,
  ⟨Block052.code,Block052.checked⟩,
  ⟨Block053.code,Block053.checked⟩,
  ⟨Block054.code,Block054.checked⟩,
  ⟨Block055.code,Block055.checked⟩,
  ⟨Block056.code,Block056.checked⟩,
  ⟨Block057.code,Block057.checked⟩,
  ⟨Block058.code,Block058.checked⟩,
  ⟨Block059.code,Block059.checked⟩,
  ⟨Block060.code,Block060.checked⟩,
  ⟨Block061.code,Block061.checked⟩,
  ⟨Block062.code,Block062.checked⟩,
  ⟨Block063.code,Block063.checked⟩,
  ⟨Block064.code,Block064.checked⟩,
  ⟨Block065.code,Block065.checked⟩,
  ⟨Block066.code,Block066.checked⟩,
  ⟨Block067.code,Block067.checked⟩,
  ⟨Block068.code,Block068.checked⟩,
  ⟨Block069.code,Block069.checked⟩,
  ⟨Block070.code,Block070.checked⟩,
  ⟨Block071.code,Block071.checked⟩,
  ⟨Block072.code,Block072.checked⟩,
  ⟨Block073.code,Block073.checked⟩,
  ⟨Block074.code,Block074.checked⟩,
  ⟨Block075.code,Block075.checked⟩,
  ⟨Block076.code,Block076.checked⟩,
  ⟨Block077.code,Block077.checked⟩,
  ⟨Block078.code,Block078.checked⟩,
  ⟨Block079.code,Block079.checked⟩,
  ⟨Block080.code,Block080.checked⟩,
  ⟨Block081.code,Block081.checked⟩,
  ⟨Block082.code,Block082.checked⟩,
  ⟨Block083.code,Block083.checked⟩,
  ⟨Block084.code,Block084.checked⟩,
  ⟨Block085.code,Block085.checked⟩,
  ⟨Block086.code,Block086.checked⟩,
  ⟨Block087.code,Block087.checked⟩,
  ⟨Block088.code,Block088.checked⟩,
  ⟨Block089.code,Block089.checked⟩,
  ⟨Block090.code,Block090.checked⟩,
  ⟨Block091.code,Block091.checked⟩,
  ⟨Block092.code,Block092.checked⟩,
  ⟨Block093.code,Block093.checked⟩,
  ⟨Block094.code,Block094.checked⟩,
  ⟨Block095.code,Block095.checked⟩,
  ⟨Block096.code,Block096.checked⟩,
  ⟨Block097.code,Block097.checked⟩,
  ⟨Block098.code,Block098.checked⟩,
  ⟨Block099.code,Block099.checked⟩,
  ⟨Block100.code,Block100.checked⟩,
  ⟨Block101.code,Block101.checked⟩,
  ⟨Block102.code,Block102.checked⟩,
  ⟨Block103.code,Block103.checked⟩,
  ⟨Block104.code,Block104.checked⟩,
  ⟨Block105.code,Block105.checked⟩,
  ⟨Block106.code,Block106.checked⟩,
  ⟨Block107.code,Block107.checked⟩]

def physicalFaces : List FanTopology.Faces :=
  blocks.flatMap (fun b => (rows b.data).map PriceRow.faces)

theorem physical_excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : FanTopology.Faces}
    (ht : fs∈physicalFaces) (T : Chart D fs) (hm : D.m=26) (hb : D.B=15) (cap : R≤workingUpper) : False := by
  obtain ⟨b,_,hp⟩ := List.mem_flatMap.mp ht
  obtain ⟨p,hin,heq⟩ := List.mem_map.mp hp
  subst fs
  exact excludes p (row_pass b.verified hin) T hm hb cap

end DiskCovering.N26.Residual.B15Physical
