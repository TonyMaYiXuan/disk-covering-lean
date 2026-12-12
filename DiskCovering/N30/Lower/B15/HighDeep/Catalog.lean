module

public import DiskCovering.N30.Lower.B15.HighDeep.Block000
public import DiskCovering.N30.Lower.B15.HighDeep.Block001
public import DiskCovering.N30.Lower.B15.HighDeep.Block002

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep

def blocks : List Checked := [Block000.block, Block001.block, Block002.block]
def ids : List Nat := [Block000.ids, Block001.ids, Block002.ids].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 99 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq, Block001.size_eq, Block002.size_eq]; decide

def entry (i : Fin 99) : Row := table.val.get (i.cast table_size.symm)

theorem entry_sound (i : Fin 99) : DiskCovering.N30.Lower.B15.Annulus.Valid (entry i).physical :=
  row_sound _ (table.property (i.cast table_size.symm))

theorem entry_idLookup (i : Fin 99) : ids[i.val]? = some (entry i).id := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.id (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Row.id = ids := by
    simp only [blocks,ids,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.id_map, Block001.id_map, Block002.id_map]
  rw [he] at h
  exact h

theorem entry_id (i : Fin 99) : (entry i).id=i.val := by
  have h := entry_idLookup i
  have he : ids=List.range 99 := by decide +kernel
  rw [he,List.getElem?_range i.isLt] at h
  exact (Option.some.inj h).symm

theorem entry_faces (i : Fin 99) : models[i.val]?=some (entry i).physical.faces := by
  rw [← entry_id i]
  exact (facts _ (table.property (i.cast table_size.symm))).1

end DiskCovering.N30.Lower.B15.HighDeep
