module

public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block000
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block001
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block002
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block003
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block004
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block005
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block006
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block007
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block008
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block009
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block010
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block011
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block012
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block013
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block014
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block015
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block016
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block017
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block018
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block019
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block020
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block021
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block022
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block023
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block024
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block025
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block026
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block027
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block028
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block029
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block030
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block031
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block032
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block033
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block034
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block035
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block036
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block037
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block038
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block039
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block040
public import DiskCovering.N29.Lower.B15.AngularRoleBlocks.Block041

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular
theorem every (i : Role) : valid i=true := by
  by_cases bound0 : i.val < 48
  · let j : Fin 48 := ⟨i.val-0,by omega⟩
    have same : (⟨0+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block000.checked j
  by_cases bound1 : i.val < 96
  · let j : Fin 48 := ⟨i.val-48,by omega⟩
    have same : (⟨48+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block001.checked j
  by_cases bound2 : i.val < 144
  · let j : Fin 48 := ⟨i.val-96,by omega⟩
    have same : (⟨96+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block002.checked j
  by_cases bound3 : i.val < 192
  · let j : Fin 48 := ⟨i.val-144,by omega⟩
    have same : (⟨144+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block003.checked j
  by_cases bound4 : i.val < 240
  · let j : Fin 48 := ⟨i.val-192,by omega⟩
    have same : (⟨192+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block004.checked j
  by_cases bound5 : i.val < 288
  · let j : Fin 48 := ⟨i.val-240,by omega⟩
    have same : (⟨240+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block005.checked j
  by_cases bound6 : i.val < 336
  · let j : Fin 48 := ⟨i.val-288,by omega⟩
    have same : (⟨288+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block006.checked j
  by_cases bound7 : i.val < 384
  · let j : Fin 48 := ⟨i.val-336,by omega⟩
    have same : (⟨336+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block007.checked j
  by_cases bound8 : i.val < 432
  · let j : Fin 48 := ⟨i.val-384,by omega⟩
    have same : (⟨384+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block008.checked j
  by_cases bound9 : i.val < 480
  · let j : Fin 48 := ⟨i.val-432,by omega⟩
    have same : (⟨432+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block009.checked j
  by_cases bound10 : i.val < 528
  · let j : Fin 48 := ⟨i.val-480,by omega⟩
    have same : (⟨480+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block010.checked j
  by_cases bound11 : i.val < 576
  · let j : Fin 48 := ⟨i.val-528,by omega⟩
    have same : (⟨528+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block011.checked j
  by_cases bound12 : i.val < 624
  · let j : Fin 48 := ⟨i.val-576,by omega⟩
    have same : (⟨576+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block012.checked j
  by_cases bound13 : i.val < 672
  · let j : Fin 48 := ⟨i.val-624,by omega⟩
    have same : (⟨624+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block013.checked j
  by_cases bound14 : i.val < 720
  · let j : Fin 48 := ⟨i.val-672,by omega⟩
    have same : (⟨672+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block014.checked j
  by_cases bound15 : i.val < 768
  · let j : Fin 48 := ⟨i.val-720,by omega⟩
    have same : (⟨720+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block015.checked j
  by_cases bound16 : i.val < 816
  · let j : Fin 48 := ⟨i.val-768,by omega⟩
    have same : (⟨768+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block016.checked j
  by_cases bound17 : i.val < 864
  · let j : Fin 48 := ⟨i.val-816,by omega⟩
    have same : (⟨816+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block017.checked j
  by_cases bound18 : i.val < 912
  · let j : Fin 48 := ⟨i.val-864,by omega⟩
    have same : (⟨864+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block018.checked j
  by_cases bound19 : i.val < 960
  · let j : Fin 48 := ⟨i.val-912,by omega⟩
    have same : (⟨912+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block019.checked j
  by_cases bound20 : i.val < 1008
  · let j : Fin 48 := ⟨i.val-960,by omega⟩
    have same : (⟨960+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block020.checked j
  by_cases bound21 : i.val < 1056
  · let j : Fin 48 := ⟨i.val-1008,by omega⟩
    have same : (⟨1008+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block021.checked j
  by_cases bound22 : i.val < 1104
  · let j : Fin 48 := ⟨i.val-1056,by omega⟩
    have same : (⟨1056+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block022.checked j
  by_cases bound23 : i.val < 1152
  · let j : Fin 48 := ⟨i.val-1104,by omega⟩
    have same : (⟨1104+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block023.checked j
  by_cases bound24 : i.val < 1200
  · let j : Fin 48 := ⟨i.val-1152,by omega⟩
    have same : (⟨1152+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block024.checked j
  by_cases bound25 : i.val < 1248
  · let j : Fin 48 := ⟨i.val-1200,by omega⟩
    have same : (⟨1200+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block025.checked j
  by_cases bound26 : i.val < 1296
  · let j : Fin 48 := ⟨i.val-1248,by omega⟩
    have same : (⟨1248+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block026.checked j
  by_cases bound27 : i.val < 1344
  · let j : Fin 48 := ⟨i.val-1296,by omega⟩
    have same : (⟨1296+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block027.checked j
  by_cases bound28 : i.val < 1392
  · let j : Fin 48 := ⟨i.val-1344,by omega⟩
    have same : (⟨1344+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block028.checked j
  by_cases bound29 : i.val < 1440
  · let j : Fin 48 := ⟨i.val-1392,by omega⟩
    have same : (⟨1392+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block029.checked j
  by_cases bound30 : i.val < 1488
  · let j : Fin 48 := ⟨i.val-1440,by omega⟩
    have same : (⟨1440+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block030.checked j
  by_cases bound31 : i.val < 1536
  · let j : Fin 48 := ⟨i.val-1488,by omega⟩
    have same : (⟨1488+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block031.checked j
  by_cases bound32 : i.val < 1584
  · let j : Fin 48 := ⟨i.val-1536,by omega⟩
    have same : (⟨1536+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block032.checked j
  by_cases bound33 : i.val < 1632
  · let j : Fin 48 := ⟨i.val-1584,by omega⟩
    have same : (⟨1584+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block033.checked j
  by_cases bound34 : i.val < 1680
  · let j : Fin 48 := ⟨i.val-1632,by omega⟩
    have same : (⟨1632+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block034.checked j
  by_cases bound35 : i.val < 1728
  · let j : Fin 48 := ⟨i.val-1680,by omega⟩
    have same : (⟨1680+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block035.checked j
  by_cases bound36 : i.val < 1776
  · let j : Fin 48 := ⟨i.val-1728,by omega⟩
    have same : (⟨1728+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block036.checked j
  by_cases bound37 : i.val < 1824
  · let j : Fin 48 := ⟨i.val-1776,by omega⟩
    have same : (⟨1776+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block037.checked j
  by_cases bound38 : i.val < 1872
  · let j : Fin 48 := ⟨i.val-1824,by omega⟩
    have same : (⟨1824+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block038.checked j
  by_cases bound39 : i.val < 1920
  · let j : Fin 48 := ⟨i.val-1872,by omega⟩
    have same : (⟨1872+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block039.checked j
  by_cases bound40 : i.val < 1968
  · let j : Fin 48 := ⟨i.val-1920,by omega⟩
    have same : (⟨1920+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
    exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block040.checked j
  let j : Fin 8 := ⟨i.val-1968,by omega⟩
  have same : (⟨1968+j.val,by omega⟩ : Role)=i := Fin.ext (by dsimp [j]; omega)
  exact same ▸ AngularRoleBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Block041.checked j
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular
