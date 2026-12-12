module

public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block000
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block001
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block002
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block003
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block004
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block005
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block006
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block007
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block008
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block009
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block010
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block011
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block012
public import DiskCovering.N29.Lower.B15.AngularThreeBlocks.Block013

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three
theorem correct_all (i : Id) : correct i=true := by
  by_cases h0 : i.val<96
  · let j : Fin 96 := ⟨i.val-0,by omega⟩
    have eq : (⟨0+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block000.checked j
  by_cases h1 : i.val<192
  · let j : Fin 96 := ⟨i.val-96,by omega⟩
    have eq : (⟨96+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block001.checked j
  by_cases h2 : i.val<288
  · let j : Fin 96 := ⟨i.val-192,by omega⟩
    have eq : (⟨192+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block002.checked j
  by_cases h3 : i.val<384
  · let j : Fin 96 := ⟨i.val-288,by omega⟩
    have eq : (⟨288+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block003.checked j
  by_cases h4 : i.val<480
  · let j : Fin 96 := ⟨i.val-384,by omega⟩
    have eq : (⟨384+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block004.checked j
  by_cases h5 : i.val<576
  · let j : Fin 96 := ⟨i.val-480,by omega⟩
    have eq : (⟨480+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block005.checked j
  by_cases h6 : i.val<672
  · let j : Fin 96 := ⟨i.val-576,by omega⟩
    have eq : (⟨576+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block006.checked j
  by_cases h7 : i.val<768
  · let j : Fin 96 := ⟨i.val-672,by omega⟩
    have eq : (⟨672+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block007.checked j
  by_cases h8 : i.val<864
  · let j : Fin 96 := ⟨i.val-768,by omega⟩
    have eq : (⟨768+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block008.checked j
  by_cases h9 : i.val<960
  · let j : Fin 96 := ⟨i.val-864,by omega⟩
    have eq : (⟨864+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block009.checked j
  by_cases h10 : i.val<1056
  · let j : Fin 96 := ⟨i.val-960,by omega⟩
    have eq : (⟨960+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block010.checked j
  by_cases h11 : i.val<1152
  · let j : Fin 96 := ⟨i.val-1056,by omega⟩
    have eq : (⟨1056+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block011.checked j
  by_cases h12 : i.val<1248
  · let j : Fin 96 := ⟨i.val-1152,by omega⟩
    have eq : (⟨1152+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
    exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block012.checked j
  let j : Fin 48 := ⟨i.val-1248,by omega⟩
  have eq : (⟨1248+j.val,by omega⟩:Id)=i := Fin.ext (by dsimp [j];omega)
  exact eq ▸ AngularThreeBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Three.Block013.checked j
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Three
