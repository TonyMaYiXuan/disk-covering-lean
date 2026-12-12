module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band00
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,38040,0,0⟩,
  ⟨25900,false,2652,269,334⟩,
  ⟨26400,false,10270,758,-618⟩,
  ⟨27050,false,4309,644,1041⟩,
  ⟨27900,false,7140,-3054,-1044⟩,
  ⟨28900,false,13604,-272,-136⟩,
  ⟨30800,false,2308,1847,461⟩,
  ⟨10003,true,21676,-1157,-419⟩]

def band : Span := ⟨0,300⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 5550016
  shell := 9928003
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band00
