module

public import DiskCovering.N30.Lower.B16.Leaf.Block000
public import DiskCovering.N30.Lower.B16.Leaf.Block001
public import DiskCovering.N30.Lower.B16.Leaf.Block002

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Leaf
open DiskCovering.N30.Lower.B16.Leaf.Price

def blocks : List Checked := [Block000.block, Block001.block, Block002.block]
def words : List (List Nat) := [Block000.words, Block001.words, Block002.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 539 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq, Block001.size_eq, Block002.size_eq]; decide

def entry (i : Fin 539) : Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 539) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 539) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Price.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Price.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.word_map, Block001.word_map, Block002.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B16.Leaf
