module

public import DiskCovering.N30.Lower.B17.Base16.Geometry174
public import DiskCovering.N30.Lower.B17.Base16.Geometry175
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows

def blocks : List Checked := [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Block000.block, Block001.block, Block002.block, Block003.block, Block004.block, Block005.block, Block006.block, Block007.block, Block008.block, Block009.block, Block010.block, Block011.block, Block012.block, Block013.block, Block014.block, Block015.block]
def words : List (List Nat) := [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Block000.words, Block001.words, Block002.words, Block003.words, Block004.words, Block005.words, Block006.words, Block007.words, Block008.words, Block009.words, Block010.words, Block011.words, Block012.words, Block013.words, Block014.words, Block015.words].flatten
def table := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 638 := by
  rw [table,DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Block000.size_eq, Block001.size_eq, Block002.size_eq, Block003.size_eq, Block004.size_eq, Block005.size_eq, Block006.size_eq, Block007.size_eq, Block008.size_eq, Block009.size_eq, Block010.size_eq, Block011.size_eq, Block012.size_eq, Block013.size_eq, Block014.size_eq, Block015.size_eq]
  decide

def entry (i : Fin 638) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 638) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 638) : words[i.val]? = some (entry i).word := by
  have h := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Double.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Double.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.Block000.word_map, Block001.word_map, Block002.word_map, Block003.word_map, Block004.word_map, Block005.word_map, Block006.word_map, Block007.word_map, Block008.word_map, Block009.word_map, Block010.word_map, Block011.word_map, Block012.word_map, Block013.word_map, Block014.word_map, Block015.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
end
