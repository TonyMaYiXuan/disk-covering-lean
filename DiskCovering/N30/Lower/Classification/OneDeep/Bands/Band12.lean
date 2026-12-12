module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band12
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,27925,0,0⟩,
  ⟨25900,false,14655,-6673,-2004⟩,
  ⟨26400,false,6757,199,452⟩,
  ⟨27050,false,9396,-5264,1098⟩,
  ⟨27900,false,5411,1950,-3461⟩,
  ⟨28900,false,3854,1499,-2354⟩,
  ⟨30800,false,3759,0,3759⟩,
  ⟨10003,true,28242,-19435,8808⟩]

def band : Span := ⟨3600,3900⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4134457
  shell := 12615798
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band12
