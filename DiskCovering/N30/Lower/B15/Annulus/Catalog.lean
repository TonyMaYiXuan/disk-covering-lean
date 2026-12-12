module

public import DiskCovering.N30.Lower.B15.Annulus.Blocks.Block000
public import DiskCovering.N30.Lower.B15.Annulus.Blocks.Block001
public import DiskCovering.N30.Lower.B15.Annulus.Blocks.Block002
public import DiskCovering.N30.Lower.B15.Annulus.Blocks.Block003

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus

def blocks : List Checked := [Blocks.Block000.block, Blocks.Block001.block, Blocks.Block002.block, Blocks.Block003.block]
def words : List (List Nat) := [Blocks.Block000.words, Blocks.Block001.words, Blocks.Block002.words, Blocks.Block003.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 176 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Blocks.Block000.size_eq, Blocks.Block001.size_eq, Blocks.Block002.size_eq, Blocks.Block003.size_eq]; decide

def entry (i : Fin 176) : Row := table.val.get (i.cast table_size.symm)

theorem entry_sound (i : Fin 176) : Valid (entry i) :=
  row_sound _ (table.property (i.cast table_size.symm))

theorem entry_word (i : Fin 176) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Blocks.Block000.word_map, Blocks.Block001.word_map, Blocks.Block002.word_map, Blocks.Block003.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B15.Annulus
