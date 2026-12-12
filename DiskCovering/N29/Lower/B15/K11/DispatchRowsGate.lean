module

public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.DispatchRowsBlocks.Block006

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
theorem row_ok (n : Responses.Wallet.Index) : rowOK n=true := by
  by_cases h0 : n.val<96
  · let k : Fin 96 := ⟨n.val-0,by omega⟩
    have atRow : (⟨0+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock000.checked k
  by_cases h1 : n.val<192
  · let k : Fin 96 := ⟨n.val-96,by omega⟩
    have atRow : (⟨96+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock001.checked k
  by_cases h2 : n.val<288
  · let k : Fin 96 := ⟨n.val-192,by omega⟩
    have atRow : (⟨192+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock002.checked k
  by_cases h3 : n.val<384
  · let k : Fin 96 := ⟨n.val-288,by omega⟩
    have atRow : (⟨288+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock003.checked k
  by_cases h4 : n.val<480
  · let k : Fin 96 := ⟨n.val-384,by omega⟩
    have atRow : (⟨384+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock004.checked k
  by_cases h5 : n.val<576
  · let k : Fin 96 := ⟨n.val-480,by omega⟩
    have atRow : (⟨480+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock005.checked k
  let k : Fin 15 := ⟨n.val-576,by omega⟩
  have atRow : (⟨576+k.val,by omega⟩:Responses.Wallet.Index)=n := Fin.ext (by dsimp [k];omega)
  exact atRow ▸ DispatchRowsBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.RowsBlock006.checked k
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
