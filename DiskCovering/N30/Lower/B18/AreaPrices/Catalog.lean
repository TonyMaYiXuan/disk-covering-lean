module

public import DiskCovering.N30.Lower.B18.AreaPrices.Block000
public import DiskCovering.N30.Lower.B18.AreaPrices.Block001
public import DiskCovering.N30.Lower.B18.AreaPrices.Block002
public import DiskCovering.N30.Lower.B18.AreaPrices.Block003
public import DiskCovering.N30.Lower.B18.AreaPrices.Block004
public import DiskCovering.N30.Lower.B18.AreaPrices.Block005
public import DiskCovering.N30.Lower.B18.AreaPrices.Block006
public import DiskCovering.N30.Lower.B18.AreaPrices.Block007
public import DiskCovering.N30.Lower.B18.AreaPrices.Block008
public import DiskCovering.N30.Lower.B18.AreaPrices.Block009
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block000
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block001
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block002
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block003
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block004
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block005
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block006
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block007
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block008
meta import DiskCovering.N30.Lower.B18.AreaPrices.Block009

@[expose] public section

namespace DiskCovering.N30.Lower.B18.AreaPrices

open DiskCovering.N30.Lower.B18.Terminal

def blocks : List RowsChecked := [
  Block000.block,
  Block001.block,
  Block002.block,
  Block003.block,
  Block004.block,
  Block005.block,
  Block006.block,
  Block007.block,
  Block008.block,
  Block009.block]

def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 457 := by
  rw [table, Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks, List.map_cons, List.map_nil, Function.comp_apply,
    List.sum_cons, List.sum_nil, Block000.row_count, Block001.row_count, Block002.row_count, Block003.row_count, Block004.row_count, Block005.row_count, Block006.row_count, Block007.row_count, Block008.row_count, Block009.row_count]; decide

def entry (i : Fin 457) : Row := table.val.get (i.cast table_size.symm)

def keys : List Nat := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys].flatten

theorem keys_unique : keys.Nodup := by native_decide

theorem keys_bound (i : Fin 457) : keys[i.val]? = some (entry i).key := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Terminal.Row.key
    (i.cast table_size.symm)
  have eqKeys : (blocks.map Subtype.val).flatten.map Terminal.Row.key = keys := by
    simp only [blocks, keys, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.map_append, Block000.key_map, Block001.key_map, Block002.key_map, Block003.key_map, Block004.key_map, Block005.key_map, Block006.key_map, Block007.key_map, Block008.key_map, Block009.key_map]
  rw [eqKeys] at h
  exact h

theorem entry_rods (i : Fin 457) :
    sourceEdges (entry i).key = some (wireEdges (entry i).system) :=
  (checkRow_facts _ (table.property (i.cast table_size.symm))).1

theorem row_valid (i : Fin 457) : checkRow (entry i) = true :=
  table.property (i.cast table_size.symm)

theorem entry_excludes (i : Fin 457) : Excludes (entry i).system :=
  checkRow_sound _ (table.property (i.cast table_size.symm))

end DiskCovering.N30.Lower.B18.AreaPrices
