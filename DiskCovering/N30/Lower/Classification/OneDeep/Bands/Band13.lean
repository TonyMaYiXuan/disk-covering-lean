module

public import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
public import DiskCovering.N30.Lower.Classification.OneDeep.Model
meta import DiskCovering.N30.Lower.Classification.OneDeep.Directions.Data
meta import DiskCovering.N30.Lower.Classification.OneDeep.Model

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band13
open DiskCovering.N30.Lower.Classification.TenDisk

def rings : List Ring := [
  ⟨45861,false,27918,0,0⟩,
  ⟨25900,false,13820,-7850,-1991⟩,
  ⟨26400,false,7278,513,-385⟩,
  ⟨27050,false,9284,-5398,1355⟩,
  ⟨27900,false,4629,1944,-2684⟩,
  ⟨28900,false,4421,1498,-2923⟩,
  ⟨30800,false,3758,0,3758⟩,
  ⟨10003,true,28893,-19804,9089⟩]

def band : Span := ⟨3900,4200⟩
def trees : List Tree := forest DiskCovering.N30.Lower.Classification.OneDeep.Directions.points band rings
attribute [irreducible] trees

def data : Profile where
  span := band
  trees := trees
  sound := by unfold trees; exact forest_sound _ _ _
  outer := 4131692
  shell := 12621499
  outer_checked := by native_decide
  shell_checked := by native_decide
  target := by native_decide
  misses := by native_decide
  total := by native_decide

end DiskCovering.N30.Lower.Classification.OneDeep.Bands.Band13
