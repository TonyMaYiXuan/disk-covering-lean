module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelPrices.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block000
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block001
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block002
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block003
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block004
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block005
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block006
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block007
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block008
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block009
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block010
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block011
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block012
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block013
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block014
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block015
public import DiskCovering.N25.Lower.B15.K9.Exterior.Block016

@[expose] public section

namespace DiskCovering.N25.B15.NineExterior

@[no_expose] def catalog (k : Fin 194) : {r : Entry // entryCheck r = true} :=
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
  | n + 16 => Block016.item ⟨k.val - 192, by have := k.isLt; omega⟩

abbrev sourceCount := 194 + WheelPrices.count

def certified (k : Fin sourceCount) : {r : Entry // entryCheck r = true} :=
  if h : k.val<194 then catalog ⟨k.val,h⟩
  else WheelPrices.rows ⟨k.val-194,by have := k.isLt; dsimp [sourceCount] at *; omega⟩

def entry (k : Fin sourceCount) : Entry := (certified k).1
def sourceCheck (k : Fin sourceCount) : Bool := entryCheck (entry k)
theorem source_checked (k : Fin sourceCount) : sourceCheck k = true := (certified k).2

end DiskCovering.N25.B15.NineExterior
