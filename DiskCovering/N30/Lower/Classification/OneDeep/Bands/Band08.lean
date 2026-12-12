module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band08
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,28829,0,0⟩,
  ⟨25900,false,17322,-233,-3083⟩,
  ⟨26400,false,8278,2287,1788⟩,
  ⟨27050,false,6900,-5082,1818⟩,
  ⟨27900,false,7908,-4020,-174⟩,
  ⟨28900,false,3361,1511,-1851⟩,
  ⟨30800,false,3866,3575,291⟩,
  ⟨10003,true,23536,-16001,4446⟩]

def band : Span := ⟨2400,2700⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4233055
  shell := 12430217
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band08
