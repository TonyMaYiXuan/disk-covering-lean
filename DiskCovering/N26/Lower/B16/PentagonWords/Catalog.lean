module

public import DiskCovering.N26.Lower.B16.PentagonWords.Blocks

@[expose] public section

namespace DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock

def checked : List (Subtype (fun s : Slice => s.check=true)) := [
  ⟨Block000.plan,Block000.checked⟩,
  ⟨Block001.plan,Block001.checked⟩,
  ⟨Block002.plan,Block002.checked⟩,
  ⟨Block003.plan,Block003.checked⟩,
  ⟨Block004.plan,Block004.checked⟩,
  ⟨Block005.plan,Block005.checked⟩,
  ⟨Block006.plan,Block006.checked⟩,
  ⟨Block007.plan,Block007.checked⟩,
  ⟨Block008.plan,Block008.checked⟩,
  ⟨Block009.plan,Block009.checked⟩,
  ⟨Block010.plan,Block010.checked⟩,
  ⟨Block011.plan,Block011.checked⟩,
  ⟨Block012.plan,Block012.checked⟩,
  ⟨Block013.plan,Block013.checked⟩,
  ⟨Block014.plan,Block014.checked⟩,
  ⟨Block015.plan,Block015.checked⟩]

def words := checked.map (fun s => s.val.word)
def hardPairs := checked.flatMap (fun s => s.val.hard.map (fun c => (s.val.word,c)))

theorem tabled {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) (onTable : Ring.Residual.B16Ring.word D A hb cut∈words) :
    (Ring.Residual.B16Ring.word D A hb cut,Ring.Residual.B16Ring.centralCode D A hb cut)∈hardPairs := by
  obtain ⟨s,mem,name⟩ := List.mem_map.mp onTable
  have inHard := Slice.sound D A hb cut s8 ten full uncap cap s.val s.property name
  exact List.mem_flatMap.mpr ⟨s,mem,List.mem_map.mpr ⟨_,inHard,Prod.ext name rfl⟩⟩

end DiskCovering.N26.Lower.B16.PentagonWords.Residual.B16PentagonWords
