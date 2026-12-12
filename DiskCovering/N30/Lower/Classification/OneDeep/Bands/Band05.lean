module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band05
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,32536,0,0⟩,
  ⟨25900,false,12489,3666,-1768⟩,
  ⟨26400,false,10206,-2309,1022⟩,
  ⟨27050,false,6333,911,1165⟩,
  ⟨27900,false,8003,-6315,1689⟩,
  ⟨28900,false,3874,399,-1379⟩,
  ⟨30800,false,5442,4189,-917⟩,
  ⟨10003,true,21117,-11070,1491⟩]

def band : Span := ⟨1500,1800⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4742522
  shell := 11463478
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band05
