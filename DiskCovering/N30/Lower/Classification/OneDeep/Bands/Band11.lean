module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band11
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,27810,0,0⟩,
  ⟨25900,false,16558,-3003,-2725⟩,
  ⟨26400,false,7139,-1484,1784⟩,
  ⟨27050,false,7976,-5630,2346⟩,
  ⟨27900,false,6329,1837,-4283⟩,
  ⟨28900,false,3666,1487,-2179⟩,
  ⟨30800,false,3741,612,3129⟩,
  ⟨10003,true,26782,-19105,7677⟩]

def band : Span := ⟨3300,3600⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4114810
  shell := 12653612
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band11
