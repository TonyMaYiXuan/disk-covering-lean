module

public import DiskCovering.N30.Lower.B15.K13.Blocks.Block000
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block001
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block002
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block003
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block004
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block005
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block006
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block007
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block008
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block009
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block010
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block011
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block012
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block013
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block014
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block015
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block016
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block017
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block018
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block019
public import DiskCovering.N30.Lower.B15.K13.Blocks.Block020

@[expose] public section

namespace DiskCovering.N30.Lower.B15.K13.Thirteen
open DiskCovering.N30.Lower.B15.Annulus

def blocks : List Checked := [K13.Blocks.Thirteen.Block000.block, K13.Blocks.Thirteen.Block001.block, K13.Blocks.Thirteen.Block002.block, K13.Blocks.Thirteen.Block003.block, K13.Blocks.Thirteen.Block004.block, K13.Blocks.Thirteen.Block005.block, K13.Blocks.Thirteen.Block006.block, K13.Blocks.Thirteen.Block007.block, K13.Blocks.Thirteen.Block008.block, K13.Blocks.Thirteen.Block009.block, K13.Blocks.Thirteen.Block010.block, K13.Blocks.Thirteen.Block011.block, K13.Blocks.Thirteen.Block012.block, K13.Blocks.Thirteen.Block013.block, K13.Blocks.Thirteen.Block014.block, K13.Blocks.Thirteen.Block015.block, K13.Blocks.Thirteen.Block016.block, K13.Blocks.Thirteen.Block017.block, K13.Blocks.Thirteen.Block018.block, K13.Blocks.Thirteen.Block019.block, K13.Blocks.Thirteen.Block020.block]
def words : List (List Nat) := [K13.Blocks.Thirteen.Block000.words, K13.Blocks.Thirteen.Block001.words, K13.Blocks.Thirteen.Block002.words, K13.Blocks.Thirteen.Block003.words, K13.Blocks.Thirteen.Block004.words, K13.Blocks.Thirteen.Block005.words, K13.Blocks.Thirteen.Block006.words, K13.Blocks.Thirteen.Block007.words, K13.Blocks.Thirteen.Block008.words, K13.Blocks.Thirteen.Block009.words, K13.Blocks.Thirteen.Block010.words, K13.Blocks.Thirteen.Block011.words, K13.Blocks.Thirteen.Block012.words, K13.Blocks.Thirteen.Block013.words, K13.Blocks.Thirteen.Block014.words, K13.Blocks.Thirteen.Block015.words, K13.Blocks.Thirteen.Block016.words, K13.Blocks.Thirteen.Block017.words, K13.Blocks.Thirteen.Block018.words, K13.Blocks.Thirteen.Block019.words, K13.Blocks.Thirteen.Block020.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 1008 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,K13.Blocks.Thirteen.Block000.size_eq, K13.Blocks.Thirteen.Block001.size_eq, K13.Blocks.Thirteen.Block002.size_eq, K13.Blocks.Thirteen.Block003.size_eq, K13.Blocks.Thirteen.Block004.size_eq, K13.Blocks.Thirteen.Block005.size_eq, K13.Blocks.Thirteen.Block006.size_eq, K13.Blocks.Thirteen.Block007.size_eq, K13.Blocks.Thirteen.Block008.size_eq, K13.Blocks.Thirteen.Block009.size_eq, K13.Blocks.Thirteen.Block010.size_eq, K13.Blocks.Thirteen.Block011.size_eq, K13.Blocks.Thirteen.Block012.size_eq, K13.Blocks.Thirteen.Block013.size_eq, K13.Blocks.Thirteen.Block014.size_eq, K13.Blocks.Thirteen.Block015.size_eq, K13.Blocks.Thirteen.Block016.size_eq, K13.Blocks.Thirteen.Block017.size_eq, K13.Blocks.Thirteen.Block018.size_eq, K13.Blocks.Thirteen.Block019.size_eq, K13.Blocks.Thirteen.Block020.size_eq]
  ; decide

def entry (i : Fin 1008) : Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 1008) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_sound (i : Fin 1008) : Valid (entry i) :=
  DiskCovering.N30.Lower.B15.Annulus.row_sound _ (Bool.and_eq_true_iff.mp (entry_checked i)).1

theorem entry_word (i : Fin 1008) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Annulus.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Annulus.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,K13.Blocks.Thirteen.Block000.word_map, K13.Blocks.Thirteen.Block001.word_map, K13.Blocks.Thirteen.Block002.word_map, K13.Blocks.Thirteen.Block003.word_map, K13.Blocks.Thirteen.Block004.word_map, K13.Blocks.Thirteen.Block005.word_map, K13.Blocks.Thirteen.Block006.word_map, K13.Blocks.Thirteen.Block007.word_map, K13.Blocks.Thirteen.Block008.word_map, K13.Blocks.Thirteen.Block009.word_map, K13.Blocks.Thirteen.Block010.word_map, K13.Blocks.Thirteen.Block011.word_map, K13.Blocks.Thirteen.Block012.word_map, K13.Blocks.Thirteen.Block013.word_map, K13.Blocks.Thirteen.Block014.word_map, K13.Blocks.Thirteen.Block015.word_map, K13.Blocks.Thirteen.Block016.word_map, K13.Blocks.Thirteen.Block017.word_map, K13.Blocks.Thirteen.Block018.word_map, K13.Blocks.Thirteen.Block019.word_map, K13.Blocks.Thirteen.Block020.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B15.K13.Thirteen
