module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band02
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,36250,0,0⟩,
  ⟨25900,false,6602,1787,-427⟩,
  ⟨26400,false,9759,-361,-181⟩,
  ⟨27050,false,5605,2128,446⟩,
  ⟨27900,false,7655,-5819,1837⟩,
  ⟨28900,false,8330,-1916,-1652⟩,
  ⟨30800,false,4738,4652,-86⟩,
  ⟨10003,true,21061,-5369,-302⟩]

def band : Span := ⟨600,900⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 5271407
  shell := 10458680
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band02
