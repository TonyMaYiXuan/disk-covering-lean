module

public import DiskCovering.N29.Lower.B16.K11.SpecialRouteBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.SpecialRouteBlocks.Group01

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Last
theorem covered (q : Bool) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : reached (book q) q s b a := by
  have h:=s.isLt
  by_cases h0 : s.val < 88
  · let j : Fin 88 := ⟨s.val-0,by omega⟩
    have eq : (⟨0+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block000.covered q j b a
  by_cases h1 : s.val < 176
  · let j : Fin 88 := ⟨s.val-88,by omega⟩
    have eq : (⟨88+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block001.covered q j b a
  by_cases h2 : s.val < 264
  · let j : Fin 88 := ⟨s.val-176,by omega⟩
    have eq : (⟨176+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block002.covered q j b a
  by_cases h3 : s.val < 352
  · let j : Fin 88 := ⟨s.val-264,by omega⟩
    have eq : (⟨264+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block003.covered q j b a
  by_cases h4 : s.val < 440
  · let j : Fin 88 := ⟨s.val-352,by omega⟩
    have eq : (⟨352+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block004.covered q j b a
  by_cases h5 : s.val < 528
  · let j : Fin 88 := ⟨s.val-440,by omega⟩
    have eq : (⟨440+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block005.covered q j b a
  by_cases h6 : s.val < 616
  · let j : Fin 88 := ⟨s.val-528,by omega⟩
    have eq : (⟨528+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block006.covered q j b a
  by_cases h7 : s.val < 704
  · let j : Fin 88 := ⟨s.val-616,by omega⟩
    have eq : (⟨616+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block007.covered q j b a
  by_cases h8 : s.val < 792
  · let j : Fin 88 := ⟨s.val-704,by omega⟩
    have eq : (⟨704+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block008.covered q j b a
  by_cases h9 : s.val < 880
  · let j : Fin 88 := ⟨s.val-792,by omega⟩
    have eq : (⟨792+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block009.covered q j b a
  by_cases h10 : s.val < 968
  · let j : Fin 88 := ⟨s.val-880,by omega⟩
    have eq : (⟨880+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block010.covered q j b a
  by_cases h11 : s.val < 1056
  · let j : Fin 88 := ⟨s.val-968,by omega⟩
    have eq : (⟨968+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block011.covered q j b a
  by_cases h12 : s.val < 1144
  · let j : Fin 88 := ⟨s.val-1056,by omega⟩
    have eq : (⟨1056+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block012.covered q j b a
  by_cases h13 : s.val < 1232
  · let j : Fin 88 := ⟨s.val-1144,by omega⟩
    have eq : (⟨1144+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block013.covered q j b a
  by_cases h14 : s.val < 1320
  · let j : Fin 88 := ⟨s.val-1232,by omega⟩
    have eq : (⟨1232+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block014.covered q j b a
  by_cases h15 : s.val < 1408
  · let j : Fin 88 := ⟨s.val-1320,by omega⟩
    have eq : (⟨1320+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block015.covered q j b a
  by_cases h16 : s.val < 1496
  · let j : Fin 88 := ⟨s.val-1408,by omega⟩
    have eq : (⟨1408+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block016.covered q j b a
  by_cases h17 : s.val < 1584
  · let j : Fin 88 := ⟨s.val-1496,by omega⟩
    have eq : (⟨1496+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block017.covered q j b a
  by_cases h18 : s.val < 1672
  · let j : Fin 88 := ⟨s.val-1584,by omega⟩
    have eq : (⟨1584+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block018.covered q j b a
  by_cases h19 : s.val < 1760
  · let j : Fin 88 := ⟨s.val-1672,by omega⟩
    have eq : (⟨1672+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block019.covered q j b a
  by_cases h20 : s.val < 1848
  · let j : Fin 88 := ⟨s.val-1760,by omega⟩
    have eq : (⟨1760+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block020.covered q j b a
  by_cases h21 : s.val < 1936
  · let j : Fin 88 := ⟨s.val-1848,by omega⟩
    have eq : (⟨1848+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block021.covered q j b a
  by_cases h22 : s.val < 2024
  · let j : Fin 88 := ⟨s.val-1936,by omega⟩
    have eq : (⟨1936+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block022.covered q j b a
  by_cases h23 : s.val < 2112
  · let j : Fin 88 := ⟨s.val-2024,by omega⟩
    have eq : (⟨2024+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block023.covered q j b a
  by_cases h24 : s.val < 2200
  · let j : Fin 88 := ⟨s.val-2112,by omega⟩
    have eq : (⟨2112+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block024.covered q j b a
  by_cases h25 : s.val < 2288
  · let j : Fin 88 := ⟨s.val-2200,by omega⟩
    have eq : (⟨2200+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block025.covered q j b a
  by_cases h26 : s.val < 2376
  · let j : Fin 88 := ⟨s.val-2288,by omega⟩
    have eq : (⟨2288+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block026.covered q j b a
  by_cases h27 : s.val < 2464
  · let j : Fin 88 := ⟨s.val-2376,by omega⟩
    have eq : (⟨2376+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block027.covered q j b a
  by_cases h28 : s.val < 2552
  · let j : Fin 88 := ⟨s.val-2464,by omega⟩
    have eq : (⟨2464+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
    exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block028.covered q j b a
  let j : Fin 22 := ⟨s.val-2552,by omega⟩
  have eq : (⟨2552+j.val,by dsimp [j];omega⟩:DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape)=s := Fin.ext (by dsimp [j];omega)
  exact eq ▸ SpecialRouteBlocks.Classification.SixteenRingCore.Eleven.Annular.Last.Block029.covered q j b a

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Last
