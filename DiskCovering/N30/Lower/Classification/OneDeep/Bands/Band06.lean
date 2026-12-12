module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band06
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,30983,0,0⟩,
  ⟨25900,false,13998,1155,-2849⟩,
  ⟨26400,false,10289,211,2137⟩,
  ⟨27050,false,5825,-706,1048⟩,
  ⟨27900,false,8331,-7026,1305⟩,
  ⟨28900,false,3395,1601,-1794⟩,
  ⟨30800,false,4908,3896,-503⟩,
  ⟨10003,true,22271,-12069,2512⟩]

def band : Span := ⟨1800,2100⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4524609
  shell := 11877223
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band06
