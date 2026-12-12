module

public import DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block000
public import DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block001
public import DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block002
public import DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block003
public import DiskCovering.N30.Lower.B17.BareCollar.Blocks.Block004

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar

def blocks : List Checked := [Blocks.Block000.block, Blocks.Block001.block, Blocks.Block002.block, Blocks.Block003.block, Blocks.Block004.block]
def ids : List Nat := [Blocks.Block000.ids, Blocks.Block001.ids, Blocks.Block002.ids, Blocks.Block003.ids, Blocks.Block004.ids].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 206 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Blocks.Block000.size_eq, Blocks.Block001.size_eq, Blocks.Block002.size_eq, Blocks.Block003.size_eq, Blocks.Block004.size_eq]; decide

def entry (i : Fin 206) : Row := table.val.get (i.cast table_size.symm)

theorem entry_sound (i : Fin 206) : Valid (entry i) :=
  row_sound _ (table.property (i.cast table_size.symm))

theorem entry_lookup (i : Fin 206) : ids[i.val]? = some (entry i).id := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.id (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Row.id = ids := by
    simp only [blocks,ids,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Blocks.Block000.id_map, Blocks.Block001.id_map, Blocks.Block002.id_map, Blocks.Block003.id_map, Blocks.Block004.id_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.BareCollar
