module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block008
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block009
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block010
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block011
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block012
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block013
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block014
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block015
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block016
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block017
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block018
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block019
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block020
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block021
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block022
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block023
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block024
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block025
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block026
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block027
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block028
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block029
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block030
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block031
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block032
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block033
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block034
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Block035

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.NineExterior
open DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior (Entry entryCheck)

abbrev count := 427

@[no_expose] def rows (k : Fin count) : {r : Entry // entryCheck r = true} :=
  let idx : Fin 12 := ⟨k.val % 12, Nat.mod_lt _ (by decide)⟩
  match h : k.val / 12 with
  | 0 => Block000.item idx
  | 1 => Block001.item idx
  | 2 => Block002.item idx
  | 3 => Block003.item idx
  | 4 => Block004.item idx
  | 5 => Block005.item idx
  | 6 => Block006.item idx
  | 7 => Block007.item idx
  | 8 => Block008.item idx
  | 9 => Block009.item idx
  | 10 => Block010.item idx
  | 11 => Block011.item idx
  | 12 => Block012.item idx
  | 13 => Block013.item idx
  | 14 => Block014.item idx
  | 15 => Block015.item idx
  | 16 => Block016.item idx
  | 17 => Block017.item idx
  | 18 => Block018.item idx
  | 19 => Block019.item idx
  | 20 => Block020.item idx
  | 21 => Block021.item idx
  | 22 => Block022.item idx
  | 23 => Block023.item idx
  | 24 => Block024.item idx
  | 25 => Block025.item idx
  | 26 => Block026.item idx
  | 27 => Block027.item idx
  | 28 => Block028.item idx
  | 29 => Block029.item idx
  | 30 => Block030.item idx
  | 31 => Block031.item idx
  | 32 => Block032.item idx
  | 33 => Block033.item idx
  | 34 => Block034.item idx
  | n + 35 => Block035.item ⟨k.val - 420, by have hk : k.val < 427 := k.isLt; omega⟩

end DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.NineExterior
