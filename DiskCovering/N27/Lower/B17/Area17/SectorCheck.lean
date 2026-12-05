module

public import DiskCovering.N27.Lower.B17.Area17.Check
public import DiskCovering.N27.Lower.B17.Area.Block001

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.SectorCheck

open Area

def gram := HermitianRows.join [Signed17.Block000.certified,Signed17.Block001.certified]
def bank := gram.val.toArray

def good (p : Priced) : Bool := checkEntry p bank[p.key]?

theorem sound (p : Priced) (h : good p = true) : Refuted p.shape := by
  obtain ⟨k,s,hs,_,hcheap⟩ := checkEntry_spec p bank[p.key]? h
  have hm : (k,s)∈gram.val := List.mem_toArray.mp (Array.mem_of_getElem? hs)
  exact row_excludes p s (gram.property _ hm) hcheap

def shapes (ps : List Priced) (h : ps.all good=true) : Shapes :=
  ⟨ps.map Priced.shape, by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact sound p (List.all_eq_true.mp h p hp)⟩

end DiskCovering.N27.Classification.Area17.SectorCheck
