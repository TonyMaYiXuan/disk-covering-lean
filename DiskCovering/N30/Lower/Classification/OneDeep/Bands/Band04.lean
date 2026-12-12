module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band04
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,33961,0,0⟩,
  ⟨25900,false,10198,3183,-1524⟩,
  ⟨26400,false,10164,-1679,936⟩,
  ⟨27050,false,6360,1111,744⟩,
  ⟨27900,false,7793,-6013,1781⟩,
  ⟨28900,false,5201,-604,-1280⟩,
  ⟨30800,false,5359,4548,-810⟩,
  ⟨10003,true,20963,-9150,758⟩]

def band : Span := ⟨1200,1500⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4939539
  shell := 11089252
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band04
