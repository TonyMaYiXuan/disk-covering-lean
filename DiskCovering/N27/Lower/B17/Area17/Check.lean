module

public import DiskCovering.N27.Lower.B17.Area17.PriceData
public import DiskCovering.N27.Lower.B17.Area17.RowSound

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area

theorem accepted_refutes (p : Priced) (h : accepted p = true) : Refuted p.shape := by
  obtain ⟨key,s,hr,_,hcheap⟩ := checkEntry_spec p systems[p.key]? h
  have member : (key,s) ∈ Signed17.Block000.certified.val :=
    List.mem_toArray.mp (Array.mem_of_getElem? hr)
  exact row_excludes p s (Signed17.Block000.certified.property (key,s) member) hcheap

abbrev Shapes := {shapes : List Shape // ∀ s ∈ shapes, Refuted s}

def ofChecked (rows : List Priced) (h : rows.all accepted = true) : Shapes :=
  ⟨rows.map Priced.shape, by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact accepted_refutes p (List.all_eq_true.mp h p hp)⟩

def join (blocks : List Shapes) : Shapes :=
  ⟨blocks.flatMap Subtype.val, by
    intro s hs
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hs
    exact b.property s hb⟩

end DiskCovering.N27.Classification.Area17
