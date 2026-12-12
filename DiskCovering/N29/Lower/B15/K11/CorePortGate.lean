module

public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block006
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block007
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block008
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block009
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block010
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block011
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block012
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block013
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block014
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block015
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block016
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block017
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block018
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block019
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block020
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block021
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block022
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block023
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block024
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block025
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block026
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block027
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block028
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block029
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block030
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block031
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block032
public import DiskCovering.N29.Lower.B15.K11.CorePortBlocks.Block033

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
theorem full (i : Key) : valid i=true := by
  by_cases bound0 : i.val < 48
  · let j : Fin 48 := ⟨i.val-0,by omega⟩
    have h : (⟨0+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block000.checked j
  by_cases bound1 : i.val < 96
  · let j : Fin 48 := ⟨i.val-48,by omega⟩
    have h : (⟨48+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block001.checked j
  by_cases bound2 : i.val < 144
  · let j : Fin 48 := ⟨i.val-96,by omega⟩
    have h : (⟨96+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block002.checked j
  by_cases bound3 : i.val < 192
  · let j : Fin 48 := ⟨i.val-144,by omega⟩
    have h : (⟨144+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block003.checked j
  by_cases bound4 : i.val < 240
  · let j : Fin 48 := ⟨i.val-192,by omega⟩
    have h : (⟨192+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block004.checked j
  by_cases bound5 : i.val < 288
  · let j : Fin 48 := ⟨i.val-240,by omega⟩
    have h : (⟨240+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block005.checked j
  by_cases bound6 : i.val < 336
  · let j : Fin 48 := ⟨i.val-288,by omega⟩
    have h : (⟨288+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block006.checked j
  by_cases bound7 : i.val < 384
  · let j : Fin 48 := ⟨i.val-336,by omega⟩
    have h : (⟨336+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block007.checked j
  by_cases bound8 : i.val < 432
  · let j : Fin 48 := ⟨i.val-384,by omega⟩
    have h : (⟨384+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block008.checked j
  by_cases bound9 : i.val < 480
  · let j : Fin 48 := ⟨i.val-432,by omega⟩
    have h : (⟨432+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block009.checked j
  by_cases bound10 : i.val < 528
  · let j : Fin 48 := ⟨i.val-480,by omega⟩
    have h : (⟨480+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block010.checked j
  by_cases bound11 : i.val < 576
  · let j : Fin 48 := ⟨i.val-528,by omega⟩
    have h : (⟨528+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block011.checked j
  by_cases bound12 : i.val < 624
  · let j : Fin 48 := ⟨i.val-576,by omega⟩
    have h : (⟨576+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block012.checked j
  by_cases bound13 : i.val < 672
  · let j : Fin 48 := ⟨i.val-624,by omega⟩
    have h : (⟨624+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block013.checked j
  by_cases bound14 : i.val < 720
  · let j : Fin 48 := ⟨i.val-672,by omega⟩
    have h : (⟨672+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block014.checked j
  by_cases bound15 : i.val < 768
  · let j : Fin 48 := ⟨i.val-720,by omega⟩
    have h : (⟨720+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block015.checked j
  by_cases bound16 : i.val < 816
  · let j : Fin 48 := ⟨i.val-768,by omega⟩
    have h : (⟨768+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block016.checked j
  by_cases bound17 : i.val < 864
  · let j : Fin 48 := ⟨i.val-816,by omega⟩
    have h : (⟨816+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block017.checked j
  by_cases bound18 : i.val < 912
  · let j : Fin 48 := ⟨i.val-864,by omega⟩
    have h : (⟨864+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block018.checked j
  by_cases bound19 : i.val < 960
  · let j : Fin 48 := ⟨i.val-912,by omega⟩
    have h : (⟨912+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block019.checked j
  by_cases bound20 : i.val < 1008
  · let j : Fin 48 := ⟨i.val-960,by omega⟩
    have h : (⟨960+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block020.checked j
  by_cases bound21 : i.val < 1056
  · let j : Fin 48 := ⟨i.val-1008,by omega⟩
    have h : (⟨1008+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block021.checked j
  by_cases bound22 : i.val < 1104
  · let j : Fin 48 := ⟨i.val-1056,by omega⟩
    have h : (⟨1056+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block022.checked j
  by_cases bound23 : i.val < 1152
  · let j : Fin 48 := ⟨i.val-1104,by omega⟩
    have h : (⟨1104+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block023.checked j
  by_cases bound24 : i.val < 1200
  · let j : Fin 48 := ⟨i.val-1152,by omega⟩
    have h : (⟨1152+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block024.checked j
  by_cases bound25 : i.val < 1248
  · let j : Fin 48 := ⟨i.val-1200,by omega⟩
    have h : (⟨1200+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block025.checked j
  by_cases bound26 : i.val < 1296
  · let j : Fin 48 := ⟨i.val-1248,by omega⟩
    have h : (⟨1248+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block026.checked j
  by_cases bound27 : i.val < 1344
  · let j : Fin 48 := ⟨i.val-1296,by omega⟩
    have h : (⟨1296+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block027.checked j
  by_cases bound28 : i.val < 1392
  · let j : Fin 48 := ⟨i.val-1344,by omega⟩
    have h : (⟨1344+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block028.checked j
  by_cases bound29 : i.val < 1440
  · let j : Fin 48 := ⟨i.val-1392,by omega⟩
    have h : (⟨1392+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block029.checked j
  by_cases bound30 : i.val < 1488
  · let j : Fin 48 := ⟨i.val-1440,by omega⟩
    have h : (⟨1440+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block030.checked j
  by_cases bound31 : i.val < 1536
  · let j : Fin 48 := ⟨i.val-1488,by omega⟩
    have h : (⟨1488+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block031.checked j
  by_cases bound32 : i.val < 1584
  · let j : Fin 48 := ⟨i.val-1536,by omega⟩
    have h : (⟨1536+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
    exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block032.checked j
  have hi := i.isLt
  unfold rowCount at hi
  let j : Fin 48 := ⟨i.val-1584,by omega⟩
  have h : (⟨1584+j.val,by unfold rowCount; omega⟩ : Key)=i := Fin.ext (by dsimp [j]; omega)
  exact h ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort.Block033.checked j
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
