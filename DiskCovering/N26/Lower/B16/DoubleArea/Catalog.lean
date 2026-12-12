module

public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block000
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block001
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block002
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block003
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block004
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block005
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block006
public import DiskCovering.N26.Lower.B16.DoubleArea.Blocks.Block007

@[expose] public section

namespace DiskCovering.N26.Lower.B16.DoubleArea.Residual.B16DoubleArea
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Uniform.Residual.B16Uniform Ring.Residual.B16Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

structure Block where
  code : Exact.Certificate.CompactStream.Payload
  checked : CoreArea.Residual.B16CoreArea.valid code=true

def blocks : List Block := [
  ⟨Blocks.Residual.B16DoubleArea.Block000.code,Blocks.Residual.B16DoubleArea.Block000.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block001.code,Blocks.Residual.B16DoubleArea.Block001.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block002.code,Blocks.Residual.B16DoubleArea.Block002.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block003.code,Blocks.Residual.B16DoubleArea.Block003.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block004.code,Blocks.Residual.B16DoubleArea.Block004.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block005.code,Blocks.Residual.B16DoubleArea.Block005.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block006.code,Blocks.Residual.B16DoubleArea.Block006.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block007.code,Blocks.Residual.B16DoubleArea.Block007.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block008.code,Blocks.Residual.B16DoubleArea.Block008.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block009.code,Blocks.Residual.B16DoubleArea.Block009.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block010.code,Blocks.Residual.B16DoubleArea.Block010.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block011.code,Blocks.Residual.B16DoubleArea.Block011.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block012.code,Blocks.Residual.B16DoubleArea.Block012.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block013.code,Blocks.Residual.B16DoubleArea.Block013.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block014.code,Blocks.Residual.B16DoubleArea.Block014.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block015.code,Blocks.Residual.B16DoubleArea.Block015.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block016.code,Blocks.Residual.B16DoubleArea.Block016.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block017.code,Blocks.Residual.B16DoubleArea.Block017.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block018.code,Blocks.Residual.B16DoubleArea.Block018.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block019.code,Blocks.Residual.B16DoubleArea.Block019.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block020.code,Blocks.Residual.B16DoubleArea.Block020.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block021.code,Blocks.Residual.B16DoubleArea.Block021.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block022.code,Blocks.Residual.B16DoubleArea.Block022.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block023.code,Blocks.Residual.B16DoubleArea.Block023.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block024.code,Blocks.Residual.B16DoubleArea.Block024.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block025.code,Blocks.Residual.B16DoubleArea.Block025.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block026.code,Blocks.Residual.B16DoubleArea.Block026.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block027.code,Blocks.Residual.B16DoubleArea.Block027.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block028.code,Blocks.Residual.B16DoubleArea.Block028.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block029.code,Blocks.Residual.B16DoubleArea.Block029.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block030.code,Blocks.Residual.B16DoubleArea.Block030.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block031.code,Blocks.Residual.B16DoubleArea.Block031.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block032.code,Blocks.Residual.B16DoubleArea.Block032.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block033.code,Blocks.Residual.B16DoubleArea.Block033.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block034.code,Blocks.Residual.B16DoubleArea.Block034.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block035.code,Blocks.Residual.B16DoubleArea.Block035.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block036.code,Blocks.Residual.B16DoubleArea.Block036.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block037.code,Blocks.Residual.B16DoubleArea.Block037.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block038.code,Blocks.Residual.B16DoubleArea.Block038.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block039.code,Blocks.Residual.B16DoubleArea.Block039.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block040.code,Blocks.Residual.B16DoubleArea.Block040.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block041.code,Blocks.Residual.B16DoubleArea.Block041.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block042.code,Blocks.Residual.B16DoubleArea.Block042.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block043.code,Blocks.Residual.B16DoubleArea.Block043.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block044.code,Blocks.Residual.B16DoubleArea.Block044.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block045.code,Blocks.Residual.B16DoubleArea.Block045.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block046.code,Blocks.Residual.B16DoubleArea.Block046.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block047.code,Blocks.Residual.B16DoubleArea.Block047.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block048.code,Blocks.Residual.B16DoubleArea.Block048.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block049.code,Blocks.Residual.B16DoubleArea.Block049.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block050.code,Blocks.Residual.B16DoubleArea.Block050.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block051.code,Blocks.Residual.B16DoubleArea.Block051.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block052.code,Blocks.Residual.B16DoubleArea.Block052.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block053.code,Blocks.Residual.B16DoubleArea.Block053.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block054.code,Blocks.Residual.B16DoubleArea.Block054.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block055.code,Blocks.Residual.B16DoubleArea.Block055.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block056.code,Blocks.Residual.B16DoubleArea.Block056.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block057.code,Blocks.Residual.B16DoubleArea.Block057.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block058.code,Blocks.Residual.B16DoubleArea.Block058.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block059.code,Blocks.Residual.B16DoubleArea.Block059.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block060.code,Blocks.Residual.B16DoubleArea.Block060.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block061.code,Blocks.Residual.B16DoubleArea.Block061.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block062.code,Blocks.Residual.B16DoubleArea.Block062.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block063.code,Blocks.Residual.B16DoubleArea.Block063.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block064.code,Blocks.Residual.B16DoubleArea.Block064.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block065.code,Blocks.Residual.B16DoubleArea.Block065.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block066.code,Blocks.Residual.B16DoubleArea.Block066.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block067.code,Blocks.Residual.B16DoubleArea.Block067.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block068.code,Blocks.Residual.B16DoubleArea.Block068.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block069.code,Blocks.Residual.B16DoubleArea.Block069.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block070.code,Blocks.Residual.B16DoubleArea.Block070.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block071.code,Blocks.Residual.B16DoubleArea.Block071.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block072.code,Blocks.Residual.B16DoubleArea.Block072.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block073.code,Blocks.Residual.B16DoubleArea.Block073.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block074.code,Blocks.Residual.B16DoubleArea.Block074.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block075.code,Blocks.Residual.B16DoubleArea.Block075.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block076.code,Blocks.Residual.B16DoubleArea.Block076.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block077.code,Blocks.Residual.B16DoubleArea.Block077.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block078.code,Blocks.Residual.B16DoubleArea.Block078.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block079.code,Blocks.Residual.B16DoubleArea.Block079.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block080.code,Blocks.Residual.B16DoubleArea.Block080.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block081.code,Blocks.Residual.B16DoubleArea.Block081.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block082.code,Blocks.Residual.B16DoubleArea.Block082.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block083.code,Blocks.Residual.B16DoubleArea.Block083.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block084.code,Blocks.Residual.B16DoubleArea.Block084.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block085.code,Blocks.Residual.B16DoubleArea.Block085.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block086.code,Blocks.Residual.B16DoubleArea.Block086.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block087.code,Blocks.Residual.B16DoubleArea.Block087.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block088.code,Blocks.Residual.B16DoubleArea.Block088.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block089.code,Blocks.Residual.B16DoubleArea.Block089.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block090.code,Blocks.Residual.B16DoubleArea.Block090.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block091.code,Blocks.Residual.B16DoubleArea.Block091.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block092.code,Blocks.Residual.B16DoubleArea.Block092.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block093.code,Blocks.Residual.B16DoubleArea.Block093.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block094.code,Blocks.Residual.B16DoubleArea.Block094.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block095.code,Blocks.Residual.B16DoubleArea.Block095.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block096.code,Blocks.Residual.B16DoubleArea.Block096.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block097.code,Blocks.Residual.B16DoubleArea.Block097.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block098.code,Blocks.Residual.B16DoubleArea.Block098.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block099.code,Blocks.Residual.B16DoubleArea.Block099.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block100.code,Blocks.Residual.B16DoubleArea.Block100.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block101.code,Blocks.Residual.B16DoubleArea.Block101.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block102.code,Blocks.Residual.B16DoubleArea.Block102.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block103.code,Blocks.Residual.B16DoubleArea.Block103.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block104.code,Blocks.Residual.B16DoubleArea.Block104.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block105.code,Blocks.Residual.B16DoubleArea.Block105.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block106.code,Blocks.Residual.B16DoubleArea.Block106.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block107.code,Blocks.Residual.B16DoubleArea.Block107.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block108.code,Blocks.Residual.B16DoubleArea.Block108.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block109.code,Blocks.Residual.B16DoubleArea.Block109.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block110.code,Blocks.Residual.B16DoubleArea.Block110.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block111.code,Blocks.Residual.B16DoubleArea.Block111.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block112.code,Blocks.Residual.B16DoubleArea.Block112.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block113.code,Blocks.Residual.B16DoubleArea.Block113.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block114.code,Blocks.Residual.B16DoubleArea.Block114.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block115.code,Blocks.Residual.B16DoubleArea.Block115.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block116.code,Blocks.Residual.B16DoubleArea.Block116.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block117.code,Blocks.Residual.B16DoubleArea.Block117.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block118.code,Blocks.Residual.B16DoubleArea.Block118.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block119.code,Blocks.Residual.B16DoubleArea.Block119.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block120.code,Blocks.Residual.B16DoubleArea.Block120.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block121.code,Blocks.Residual.B16DoubleArea.Block121.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block122.code,Blocks.Residual.B16DoubleArea.Block122.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block123.code,Blocks.Residual.B16DoubleArea.Block123.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block124.code,Blocks.Residual.B16DoubleArea.Block124.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block125.code,Blocks.Residual.B16DoubleArea.Block125.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block126.code,Blocks.Residual.B16DoubleArea.Block126.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block127.code,Blocks.Residual.B16DoubleArea.Block127.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block128.code,Blocks.Residual.B16DoubleArea.Block128.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block129.code,Blocks.Residual.B16DoubleArea.Block129.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block130.code,Blocks.Residual.B16DoubleArea.Block130.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block131.code,Blocks.Residual.B16DoubleArea.Block131.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block132.code,Blocks.Residual.B16DoubleArea.Block132.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block133.code,Blocks.Residual.B16DoubleArea.Block133.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block134.code,Blocks.Residual.B16DoubleArea.Block134.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block135.code,Blocks.Residual.B16DoubleArea.Block135.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block136.code,Blocks.Residual.B16DoubleArea.Block136.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block137.code,Blocks.Residual.B16DoubleArea.Block137.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block138.code,Blocks.Residual.B16DoubleArea.Block138.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block139.code,Blocks.Residual.B16DoubleArea.Block139.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block140.code,Blocks.Residual.B16DoubleArea.Block140.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block141.code,Blocks.Residual.B16DoubleArea.Block141.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block142.code,Blocks.Residual.B16DoubleArea.Block142.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block143.code,Blocks.Residual.B16DoubleArea.Block143.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block144.code,Blocks.Residual.B16DoubleArea.Block144.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block145.code,Blocks.Residual.B16DoubleArea.Block145.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block146.code,Blocks.Residual.B16DoubleArea.Block146.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block147.code,Blocks.Residual.B16DoubleArea.Block147.checked⟩]

def certificates := blocks.flatMap (fun b => CoreArea.Residual.B16CoreArea.prices b.code)

structure WindowBlock where
  code : Exact.Certificate.CompactStream.Payload
  checked : windowValid code=true

def windowBlocks : List WindowBlock := [
  ⟨Blocks.Residual.B16DoubleArea.Block148.code,Blocks.Residual.B16DoubleArea.Block148.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block149.code,Blocks.Residual.B16DoubleArea.Block149.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block150.code,Blocks.Residual.B16DoubleArea.Block150.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block151.code,Blocks.Residual.B16DoubleArea.Block151.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block152.code,Blocks.Residual.B16DoubleArea.Block152.checked⟩,
  ⟨Blocks.Residual.B16DoubleArea.Block153.code,Blocks.Residual.B16DoubleArea.Block153.checked⟩]

def windows := windowBlocks.flatMap (fun b => windowPackets b.code)

theorem actual_windows {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    let fs := allFaces D A hb cut full
    ∀ ws∈windows, windowFits ws fs≠true ∧ windowFits ws (swapped fs)≠true := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  dsimp only
  intro ws hit
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp hit
  exact windowRejects T cap (badWindow b.code b.checked ws mem)


theorem actual_absent {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (small : A.rim.size≤10)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper) :
    let fs := allFaces D A hb cut full
    ∀ p∈certificates, present p.packet fs≠true ∧ present p.packet (swapped fs)≠true := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  dsimp only
  intro p hp
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp hp
  exact rejects p (CoreArea.Residual.B16CoreArea.valid_price b.code b.checked p mem) T cap

end DiskCovering.N26.Lower.B16.DoubleArea.Residual.B16DoubleArea
