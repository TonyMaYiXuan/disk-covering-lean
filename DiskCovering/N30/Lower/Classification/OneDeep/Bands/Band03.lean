module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band03
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,35223,0,0⟩,
  ⟨25900,false,8322,2448,-996⟩,
  ⟨26400,false,9841,-961,401⟩,
  ⟨27050,false,6244,1552,520⟩,
  ⟨27900,false,7451,-5562,1889⟩,
  ⟨28900,false,6783,-1690,-1439⟩,
  ⟨30800,false,5204,4719,-484⟩,
  ⟨10003,true,20932,-7265,123⟩]

def band : Span := ⟨900,1200⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 5120680
  shell := 10745351
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band03
