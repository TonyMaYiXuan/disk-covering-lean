module

public import DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Block000
public import DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Block001
public import DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Block002
public import DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Block003
public import DiskCovering.N29.Lower.B15.K10.CorePortBlocks.Block004

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained
theorem all_disks (i : Disk) : valid i = true := by
  by_cases h0 : i.val < 40
  · let j : Fin 40 := ⟨i.val-0,by omega⟩
    have e : (⟨0+j.val,by omega⟩ : Disk) = i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block000.checked j
  by_cases h1 : i.val < 80
  · let j : Fin 40 := ⟨i.val-40,by omega⟩
    have e : (⟨40+j.val,by omega⟩ : Disk) = i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block001.checked j
  by_cases h2 : i.val < 120
  · let j : Fin 40 := ⟨i.val-80,by omega⟩
    have e : (⟨80+j.val,by omega⟩ : Disk) = i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block002.checked j
  by_cases h3 : i.val < 160
  · let j : Fin 40 := ⟨i.val-120,by omega⟩
    have e : (⟨120+j.val,by omega⟩ : Disk) = i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block003.checked j
  let j : Fin 3 := ⟨i.val-160,by omega⟩
  have e : (⟨160+j.val,by omega⟩ : Disk) = i := Fin.ext (by dsimp [j]; omega)
  exact e ▸ CorePortBlocks.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Block004.checked j
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained
