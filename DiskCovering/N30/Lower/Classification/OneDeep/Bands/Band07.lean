module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band07
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,30640,0,0⟩,
  ⟨25900,false,13600,-451,-3730⟩,
  ⟨26400,false,10503,2250,3498⟩,
  ⟨27050,false,5529,-2387,63⟩,
  ⟨27900,false,8483,-6862,1621⟩,
  ⟨28900,false,3665,1597,-2068⟩,
  ⟨30800,false,4447,4106,-341⟩,
  ⟨10003,true,23134,-13379,3201⟩]

def band : Span := ⟨2100,2400⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4484021
  shell := 11954081
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band07
