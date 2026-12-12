module

public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block006
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block007
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block008
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block009
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block010
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block011
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block012
public import DiskCovering.N29.Lower.B15.K11.DispatchCoreBlocks.Block013

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
theorem core_ok (i : DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id) : coreOK i=true := by
  by_cases h0 : i.val<96
  · let k : Fin 96 := ⟨i.val-0,by omega⟩
    have atRow : (⟨0+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock000.checked k
  by_cases h1 : i.val<192
  · let k : Fin 96 := ⟨i.val-96,by omega⟩
    have atRow : (⟨96+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock001.checked k
  by_cases h2 : i.val<288
  · let k : Fin 96 := ⟨i.val-192,by omega⟩
    have atRow : (⟨192+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock002.checked k
  by_cases h3 : i.val<384
  · let k : Fin 96 := ⟨i.val-288,by omega⟩
    have atRow : (⟨288+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock003.checked k
  by_cases h4 : i.val<480
  · let k : Fin 96 := ⟨i.val-384,by omega⟩
    have atRow : (⟨384+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock004.checked k
  by_cases h5 : i.val<576
  · let k : Fin 96 := ⟨i.val-480,by omega⟩
    have atRow : (⟨480+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock005.checked k
  by_cases h6 : i.val<672
  · let k : Fin 96 := ⟨i.val-576,by omega⟩
    have atRow : (⟨576+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock006.checked k
  by_cases h7 : i.val<768
  · let k : Fin 96 := ⟨i.val-672,by omega⟩
    have atRow : (⟨672+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock007.checked k
  by_cases h8 : i.val<864
  · let k : Fin 96 := ⟨i.val-768,by omega⟩
    have atRow : (⟨768+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock008.checked k
  by_cases h9 : i.val<960
  · let k : Fin 96 := ⟨i.val-864,by omega⟩
    have atRow : (⟨864+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock009.checked k
  by_cases h10 : i.val<1056
  · let k : Fin 96 := ⟨i.val-960,by omega⟩
    have atRow : (⟨960+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock010.checked k
  by_cases h11 : i.val<1152
  · let k : Fin 96 := ⟨i.val-1056,by omega⟩
    have atRow : (⟨1056+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock011.checked k
  by_cases h12 : i.val<1248
  · let k : Fin 96 := ⟨i.val-1152,by omega⟩
    have atRow : (⟨1152+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock012.checked k
  let k : Fin 48 := ⟨i.val-1248,by omega⟩
  have atRow : (⟨1248+k.val,by omega⟩:DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Id)=i := Fin.ext (by dsimp [k];omega)
  exact atRow ▸ DispatchCoreBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.CoreBlock013.checked k
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
