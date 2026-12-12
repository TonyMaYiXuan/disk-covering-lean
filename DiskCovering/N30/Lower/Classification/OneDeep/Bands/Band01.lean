module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band01
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,37148,0,0⟩,
  ⟨25900,false,4901,1072,147⟩,
  ⟨26400,false,9726,35,-942⟩,
  ⟨27050,false,4983,2822,875⟩,
  ⟨27900,false,7406,-6481,925⟩,
  ⟨28900,false,10734,-830,-1032⟩,
  ⟨30800,false,3767,3760,-7⟩,
  ⟨10003,true,21335,-3294,-441⟩]

def band : Span := ⟨300,600⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 5410730
  shell := 10193407
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band01
