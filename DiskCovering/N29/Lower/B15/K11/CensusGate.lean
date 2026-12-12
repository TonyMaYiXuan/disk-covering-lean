module

public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block006
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block007
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block008
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block009
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block010
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block011
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block012
public import DiskCovering.N29.Lower.B15.K11.CensusBlocks.Block013

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
theorem complete (i : Fin 196) : branchOK i=true := by
  by_cases h0 : i.val<14
  · let q : Fin 14 := ⟨i.val-0,by omega⟩
    have atRow : (⟨0+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block000.checked q
  by_cases h1 : i.val<28
  · let q : Fin 14 := ⟨i.val-14,by omega⟩
    have atRow : (⟨14+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block001.checked q
  by_cases h2 : i.val<42
  · let q : Fin 14 := ⟨i.val-28,by omega⟩
    have atRow : (⟨28+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block002.checked q
  by_cases h3 : i.val<56
  · let q : Fin 14 := ⟨i.val-42,by omega⟩
    have atRow : (⟨42+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block003.checked q
  by_cases h4 : i.val<70
  · let q : Fin 14 := ⟨i.val-56,by omega⟩
    have atRow : (⟨56+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block004.checked q
  by_cases h5 : i.val<84
  · let q : Fin 14 := ⟨i.val-70,by omega⟩
    have atRow : (⟨70+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block005.checked q
  by_cases h6 : i.val<98
  · let q : Fin 14 := ⟨i.val-84,by omega⟩
    have atRow : (⟨84+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block006.checked q
  by_cases h7 : i.val<112
  · let q : Fin 14 := ⟨i.val-98,by omega⟩
    have atRow : (⟨98+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block007.checked q
  by_cases h8 : i.val<126
  · let q : Fin 14 := ⟨i.val-112,by omega⟩
    have atRow : (⟨112+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block008.checked q
  by_cases h9 : i.val<140
  · let q : Fin 14 := ⟨i.val-126,by omega⟩
    have atRow : (⟨126+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block009.checked q
  by_cases h10 : i.val<154
  · let q : Fin 14 := ⟨i.val-140,by omega⟩
    have atRow : (⟨140+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block010.checked q
  by_cases h11 : i.val<168
  · let q : Fin 14 := ⟨i.val-154,by omega⟩
    have atRow : (⟨154+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block011.checked q
  by_cases h12 : i.val<182
  · let q : Fin 14 := ⟨i.val-168,by omega⟩
    have atRow : (⟨168+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
    exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block012.checked q
  let q : Fin 14 := ⟨i.val-182,by omega⟩
  have atRow : (⟨182+q.val,by omega⟩:Fin 196)=i := Fin.ext (by dsimp [q];omega)
  exact atRow ▸ CensusBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Block013.checked q
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus
