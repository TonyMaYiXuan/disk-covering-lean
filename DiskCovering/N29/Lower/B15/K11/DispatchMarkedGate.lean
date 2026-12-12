module

public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block004
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block005
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block006
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block007
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block008
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block009
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block010
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block011
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block012
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block013
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block014
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block015
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block016
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block017
public import DiskCovering.N29.Lower.B15.K11.DispatchMarkedBlocks.Block018

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
open DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
theorem marked_ok (j : Fin 19) : markedOK j=true := by
  by_cases h0 : j.val<1
  · let k : Fin 1 := ⟨j.val-0,by omega⟩
    have atRow : (⟨0+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock000.checked k
  by_cases h1 : j.val<2
  · let k : Fin 1 := ⟨j.val-1,by omega⟩
    have atRow : (⟨1+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock001.checked k
  by_cases h2 : j.val<3
  · let k : Fin 1 := ⟨j.val-2,by omega⟩
    have atRow : (⟨2+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock002.checked k
  by_cases h3 : j.val<4
  · let k : Fin 1 := ⟨j.val-3,by omega⟩
    have atRow : (⟨3+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock003.checked k
  by_cases h4 : j.val<5
  · let k : Fin 1 := ⟨j.val-4,by omega⟩
    have atRow : (⟨4+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock004.checked k
  by_cases h5 : j.val<6
  · let k : Fin 1 := ⟨j.val-5,by omega⟩
    have atRow : (⟨5+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock005.checked k
  by_cases h6 : j.val<7
  · let k : Fin 1 := ⟨j.val-6,by omega⟩
    have atRow : (⟨6+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock006.checked k
  by_cases h7 : j.val<8
  · let k : Fin 1 := ⟨j.val-7,by omega⟩
    have atRow : (⟨7+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock007.checked k
  by_cases h8 : j.val<9
  · let k : Fin 1 := ⟨j.val-8,by omega⟩
    have atRow : (⟨8+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock008.checked k
  by_cases h9 : j.val<10
  · let k : Fin 1 := ⟨j.val-9,by omega⟩
    have atRow : (⟨9+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock009.checked k
  by_cases h10 : j.val<11
  · let k : Fin 1 := ⟨j.val-10,by omega⟩
    have atRow : (⟨10+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock010.checked k
  by_cases h11 : j.val<12
  · let k : Fin 1 := ⟨j.val-11,by omega⟩
    have atRow : (⟨11+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock011.checked k
  by_cases h12 : j.val<13
  · let k : Fin 1 := ⟨j.val-12,by omega⟩
    have atRow : (⟨12+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock012.checked k
  by_cases h13 : j.val<14
  · let k : Fin 1 := ⟨j.val-13,by omega⟩
    have atRow : (⟨13+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock013.checked k
  by_cases h14 : j.val<15
  · let k : Fin 1 := ⟨j.val-14,by omega⟩
    have atRow : (⟨14+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock014.checked k
  by_cases h15 : j.val<16
  · let k : Fin 1 := ⟨j.val-15,by omega⟩
    have atRow : (⟨15+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock015.checked k
  by_cases h16 : j.val<17
  · let k : Fin 1 := ⟨j.val-16,by omega⟩
    have atRow : (⟨16+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock016.checked k
  by_cases h17 : j.val<18
  · let k : Fin 1 := ⟨j.val-17,by omega⟩
    have atRow : (⟨17+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
    exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock017.checked k
  let k : Fin 1 := ⟨j.val-18,by omega⟩
  have atRow : (⟨18+k.val,by omega⟩:Fin 19)=j := Fin.ext (by dsimp [k];omega)
  exact atRow ▸ DispatchMarkedBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch.MarkedBlock018.checked k
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Dispatch
