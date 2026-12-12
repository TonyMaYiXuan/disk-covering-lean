module

public import DiskCovering.N30.Lower.B16.Individual.Blocks.Block000
public import DiskCovering.N30.Lower.B16.Individual.Blocks.Block001
public import DiskCovering.N30.Lower.B16.Individual.Blocks.Block002
public import DiskCovering.N30.Lower.B16.Individual.Blocks.Block003

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual
open Geometry.Basic (length)
def blocks : List Checked := [Blocks.Block000.block, Blocks.Block001.block, Blocks.Block002.block, Blocks.Block003.block]

def originalHeaders : List Header := [Blocks.Block000.headers, Blocks.Block001.headers, Blocks.Block002.headers, Blocks.Block003.headers].flatten

def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 6513 := by
  rw [table, Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Blocks.Block000.size_eq, Blocks.Block001.size_eq, Blocks.Block002.size_eq, Blocks.Block003.size_eq]
  ; decide

def entry (i : Fin 6513) : Row := table.val.get (i.cast table_size.symm)

private theorem flat_headers : (blocks.map Subtype.val).flatten.map Row.header = originalHeaders := by
  simp only [blocks, originalHeaders, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.map_append, Blocks.Block000.header_map, Blocks.Block001.header_map, Blocks.Block002.header_map, Blocks.Block003.header_map]

theorem entry_header (i : Fin 6513) : originalHeaders[i.val]? = some (entry i).header := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.header (i.cast table_size.symm)
  rw [flat_headers] at h
  exact h

theorem originalHeaders_length : originalHeaders.length = 6513 := by
  have h := congrArg List.length flat_headers
  simp only [List.length_map] at h
  exact h.symm.trans ((Exact.Certificate.IndexedBlocks.ofCheckedLists_size_eq checkRow blocks table rfl
    (blocks.map Subtype.val).flatten rfl).symm.trans table_size)

theorem index_of_header {q : Header} (hq : q ∈ originalHeaders) : ∃ i : Fin 6513, (entry i).header = q := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hq
  have fit : i < 6513 := by simpa only [originalHeaders_length] using hi
  have h := entry_header ⟨i, fit⟩
  change originalHeaders[i]? = some (entry ⟨i, fit⟩).header at h
  rw [List.getElem?_eq_getElem hi, he] at h
  exact ⟨⟨i, fit⟩, (Option.some.inj h).symm⟩

theorem entry_sound (i : Fin 6513) : Valid (entry i) :=
  row_sound _ (table.property (i.cast table_size.symm))

end DiskCovering.N30.Lower.B16.Individual
