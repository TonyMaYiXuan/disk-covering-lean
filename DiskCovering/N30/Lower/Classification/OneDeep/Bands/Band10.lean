module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band10
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,29239,0,0⟩,
  ⟨25900,false,14872,-187,-2227⟩,
  ⟨26400,false,7680,-711,1011⟩,
  ⟨27050,false,8924,-6316,2607⟩,
  ⟨27900,false,7223,-317,-2802⟩,
  ⟨28900,false,3075,1547,-1528⟩,
  ⟨30800,false,3926,2303,1623⟩,
  ⟨10003,true,25061,-18744,6317⟩]

def band : Span := ⟨3000,3300⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4311272
  shell := 12280581
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band10
