module

public import DiskCovering.N30.Lower.B17.HighDegree.Block000
public import DiskCovering.N30.Lower.B17.HighDegree.Block001
meta import DiskCovering.N30.Lower.B17.HighDegree.Block000
meta import DiskCovering.N30.Lower.B17.HighDegree.Block001

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree

def blocks : List RowsChecked := [
  Block000.block,
  Block001.block]

def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 89 := by
  rw [table, Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks, List.map_cons, List.map_nil, Function.comp_apply,
    List.sum_cons, List.sum_nil, Block000.row_count, Block001.row_count]; decide

def entry (i : Fin 89) : Row := table.val.get (i.cast table_size.symm)

def keys : List Nat := [Block000.keys, Block001.keys].flatten

theorem keys_unique : keys.Nodup := by native_decide

theorem keys_bound (i : Fin 89) : keys[i.val]? = some (entry i).key := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.key
    (i.cast table_size.symm)
  have eqKeys : (blocks.map Subtype.val).flatten.map Row.key = keys := by
    simp only [blocks, keys, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.map_append, Block000.key_map, Block001.key_map]
  rw [eqKeys] at h
  exact h

theorem entry_rods (i : Fin 89) :
    sourceEdges (entry i).key = some (wireEdges (entry i).system) :=
  (checkRow_facts _ (table.property (i.cast table_size.symm))).1

theorem entry_excludes (i : Fin 89) : Excludes (entry i).system :=
  checkRow_sound _ (table.property (i.cast table_size.symm))

end DiskCovering.N30.Lower.B17.HighDegree
