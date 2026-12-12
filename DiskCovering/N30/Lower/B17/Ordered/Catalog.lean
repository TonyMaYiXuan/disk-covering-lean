module

public import DiskCovering.N30.Lower.B17.Ordered.Block000

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered
def blocks : List Checked := [Block000.block]
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks
theorem table_size : table.val.size=41 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq]; decide
def entry (i : Fin 41) : Row := table.val.get (i.cast table_size.symm)
def ids : List Nat := [Block000.ids].flatten
theorem entry_bank (i : Fin 41) : (entry i).bank=i.val := by
  have hp := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.bank (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Row.bank = ids := by
    simp only [blocks,ids,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.id_map]
  have hl : ids=List.range 41 := by decide +kernel
  change ((blocks.map Subtype.val).flatten.map Row.bank)[i.val]? = some ((entry i).bank) at hp
  rw [he,hl,List.getElem?_range i.isLt] at hp
  exact (Option.some.inj hp).symm
theorem entry_prices (i : Fin 41) : priceBanks[i.val]? = some ((entry i).key,(entry i).response) := by
  rw [← entry_bank i]
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp (table.property (i.cast table_size.symm))).1).1
theorem response (i : Fin 41) : RealizedBound (entry i) := row_sound _ (table.property (i.cast table_size.symm))
end DiskCovering.N30.Lower.B17.Ordered
