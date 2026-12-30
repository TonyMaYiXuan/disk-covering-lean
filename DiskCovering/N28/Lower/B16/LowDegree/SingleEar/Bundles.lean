module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group01
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group02
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group03
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group04
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group05
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group06
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group07
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group00
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group01
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group02
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group03
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group04
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group05
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group06
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Bundles.Group07

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
def sourceBlockWidth : Nat := 3
def bundleGroups : List (List Bundle) := [Bundles.Block000.groups,Bundles.Block001.groups,Bundles.Block002.groups,Bundles.Block003.groups,Bundles.Block004.groups,Bundles.Block005.groups,Bundles.Block006.groups,Bundles.Block007.groups,Bundles.Block008.groups,Bundles.Block009.groups,Bundles.Block010.groups,Bundles.Block011.groups,Bundles.Block012.groups,Bundles.Block013.groups,Bundles.Block014.groups,Bundles.Block015.groups,Bundles.Block016.groups,Bundles.Block017.groups,Bundles.Block018.groups,Bundles.Block019.groups,Bundles.Block020.groups,Bundles.Block021.groups,Bundles.Block022.groups,Bundles.Block023.groups,Bundles.Block024.groups,Bundles.Block025.groups,Bundles.Block026.groups,Bundles.Block027.groups,Bundles.Block028.groups,Bundles.Block029.groups,Bundles.Block030.groups,Bundles.Block031.groups,Bundles.Block032.groups,Bundles.Block033.groups,Bundles.Block034.groups,Bundles.Block035.groups,Bundles.Block036.groups,Bundles.Block037.groups,Bundles.Block038.groups,Bundles.Block039.groups,Bundles.Block040.groups,Bundles.Block041.groups,Bundles.Block042.groups,Bundles.Block043.groups,Bundles.Block044.groups,Bundles.Block045.groups,Bundles.Block046.groups,Bundles.Block047.groups,Bundles.Block048.groups,Bundles.Block049.groups,Bundles.Block050.groups,Bundles.Block051.groups,Bundles.Block052.groups,Bundles.Block053.groups,Bundles.Block054.groups,Bundles.Block055.groups,Bundles.Block056.groups,Bundles.Block057.groups,Bundles.Block058.groups,Bundles.Block059.groups,Bundles.Block060.groups,Bundles.Block061.groups,Bundles.Block062.groups,Bundles.Block063.groups,Bundles.Block064.groups,Bundles.Block065.groups,Bundles.Block066.groups,Bundles.Block067.groups,Bundles.Block068.groups,Bundles.Block069.groups,Bundles.Block070.groups,Bundles.Block071.groups,Bundles.Block072.groups,Bundles.Block073.groups,Bundles.Block074.groups,Bundles.Block075.groups,Bundles.Block076.groups,Bundles.Block077.groups,Bundles.Block078.groups,Bundles.Block079.groups,Bundles.Block080.groups,Bundles.Block081.groups,Bundles.Block082.groups,Bundles.Block083.groups,Bundles.Block084.groups,Bundles.Block085.groups,Bundles.Block086.groups,Bundles.Block087.groups,Bundles.Block088.groups,Bundles.Block089.groups,Bundles.Block090.groups,Bundles.Block091.groups,Bundles.Block092.groups,Bundles.Block093.groups,Bundles.Block094.groups,Bundles.Block095.groups,Bundles.Block096.groups,Bundles.Block097.groups,Bundles.Block098.groups,Bundles.Block099.groups,Bundles.Block100.groups,Bundles.Block101.groups,Bundles.Block102.groups,Bundles.Block103.groups,Bundles.Block104.groups,Bundles.Block105.groups,Bundles.Block106.groups,Bundles.Block107.groups,Bundles.Block108.groups,Bundles.Block109.groups]
private theorem checked {l : List Bundle} (hl : l∈bundleGroups) : l.all Bundle.tested=true := by
  simp only [bundleGroups,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Bundles.Block000.accepted
  · exact Bundles.Block001.accepted
  · exact Bundles.Block002.accepted
  · exact Bundles.Block003.accepted
  · exact Bundles.Block004.accepted
  · exact Bundles.Block005.accepted
  · exact Bundles.Block006.accepted
  · exact Bundles.Block007.accepted
  · exact Bundles.Block008.accepted
  · exact Bundles.Block009.accepted
  · exact Bundles.Block010.accepted
  · exact Bundles.Block011.accepted
  · exact Bundles.Block012.accepted
  · exact Bundles.Block013.accepted
  · exact Bundles.Block014.accepted
  · exact Bundles.Block015.accepted
  · exact Bundles.Block016.accepted
  · exact Bundles.Block017.accepted
  · exact Bundles.Block018.accepted
  · exact Bundles.Block019.accepted
  · exact Bundles.Block020.accepted
  · exact Bundles.Block021.accepted
  · exact Bundles.Block022.accepted
  · exact Bundles.Block023.accepted
  · exact Bundles.Block024.accepted
  · exact Bundles.Block025.accepted
  · exact Bundles.Block026.accepted
  · exact Bundles.Block027.accepted
  · exact Bundles.Block028.accepted
  · exact Bundles.Block029.accepted
  · exact Bundles.Block030.accepted
  · exact Bundles.Block031.accepted
  · exact Bundles.Block032.accepted
  · exact Bundles.Block033.accepted
  · exact Bundles.Block034.accepted
  · exact Bundles.Block035.accepted
  · exact Bundles.Block036.accepted
  · exact Bundles.Block037.accepted
  · exact Bundles.Block038.accepted
  · exact Bundles.Block039.accepted
  · exact Bundles.Block040.accepted
  · exact Bundles.Block041.accepted
  · exact Bundles.Block042.accepted
  · exact Bundles.Block043.accepted
  · exact Bundles.Block044.accepted
  · exact Bundles.Block045.accepted
  · exact Bundles.Block046.accepted
  · exact Bundles.Block047.accepted
  · exact Bundles.Block048.accepted
  · exact Bundles.Block049.accepted
  · exact Bundles.Block050.accepted
  · exact Bundles.Block051.accepted
  · exact Bundles.Block052.accepted
  · exact Bundles.Block053.accepted
  · exact Bundles.Block054.accepted
  · exact Bundles.Block055.accepted
  · exact Bundles.Block056.accepted
  · exact Bundles.Block057.accepted
  · exact Bundles.Block058.accepted
  · exact Bundles.Block059.accepted
  · exact Bundles.Block060.accepted
  · exact Bundles.Block061.accepted
  · exact Bundles.Block062.accepted
  · exact Bundles.Block063.accepted
  · exact Bundles.Block064.accepted
  · exact Bundles.Block065.accepted
  · exact Bundles.Block066.accepted
  · exact Bundles.Block067.accepted
  · exact Bundles.Block068.accepted
  · exact Bundles.Block069.accepted
  · exact Bundles.Block070.accepted
  · exact Bundles.Block071.accepted
  · exact Bundles.Block072.accepted
  · exact Bundles.Block073.accepted
  · exact Bundles.Block074.accepted
  · exact Bundles.Block075.accepted
  · exact Bundles.Block076.accepted
  · exact Bundles.Block077.accepted
  · exact Bundles.Block078.accepted
  · exact Bundles.Block079.accepted
  · exact Bundles.Block080.accepted
  · exact Bundles.Block081.accepted
  · exact Bundles.Block082.accepted
  · exact Bundles.Block083.accepted
  · exact Bundles.Block084.accepted
  · exact Bundles.Block085.accepted
  · exact Bundles.Block086.accepted
  · exact Bundles.Block087.accepted
  · exact Bundles.Block088.accepted
  · exact Bundles.Block089.accepted
  · exact Bundles.Block090.accepted
  · exact Bundles.Block091.accepted
  · exact Bundles.Block092.accepted
  · exact Bundles.Block093.accepted
  · exact Bundles.Block094.accepted
  · exact Bundles.Block095.accepted
  · exact Bundles.Block096.accepted
  · exact Bundles.Block097.accepted
  · exact Bundles.Block098.accepted
  · exact Bundles.Block099.accepted
  · exact Bundles.Block100.accepted
  · exact Bundles.Block101.accepted
  · exact Bundles.Block102.accepted
  · exact Bundles.Block103.accepted
  · exact Bundles.Block104.accepted
  · exact Bundles.Block105.accepted
  · exact Bundles.Block106.accepted
  · exact Bundles.Block107.accepted
  · exact Bundles.Block108.accepted
  · exact Bundles.Block109.accepted

private def contents := (bundleGroups.flatten.flatMap Bundle.details).map Detail.entry
private theorem domain_eq : contents.mergeSort order=available.mergeSort order := by native_decide

theorem at_entry {e : Entry} (he : e∈available) :
    ∃ (b : Bundle), b.tested=true ∧ ∃ dt∈b.details,dt.entry=e := by
  have h : e∈contents := by
    apply List.mem_mergeSort.mp
    rw [domain_eq]
    exact List.mem_mergeSort.mpr he
  obtain ⟨dt,hd,eq⟩:=List.mem_map.mp h
  obtain ⟨b,hb,hd⟩:=List.mem_flatMap.mp hd
  obtain ⟨l,hl,hb⟩:=List.mem_flatten.mp hb
  exact ⟨b,List.all_eq_true.mp (checked hl) b hb,dt,hd,eq⟩

end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
