module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band09
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,27507,0,0⟩,
  ⟨25900,false,19587,617,-2175⟩,
  ⟨26400,false,6939,-237,1596⟩,
  ⟨27050,false,8513,-6351,2163⟩,
  ⟨27900,false,6627,-236,-2532⟩,
  ⟨28900,false,3007,1455,-1552⟩,
  ⟨30800,false,3694,2175,1519⟩,
  ⟨10003,true,24126,-18437,5689⟩]

def band : Span := ⟨2700,3000⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4054372
  shell := 12769185
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band09
