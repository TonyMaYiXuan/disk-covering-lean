module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group01
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group02
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group03
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group04
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group05
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group06
public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group07
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group00
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group01
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group02
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group03
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group04
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group05
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group06
meta import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Archive.Group07

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
def sourceBlockWidth : Nat := 3
def archives : List (List Bundle) := [Archive.Block000.groups,Archive.Block001.groups,Archive.Block002.groups,Archive.Block003.groups,Archive.Block004.groups,Archive.Block005.groups,Archive.Block006.groups,Archive.Block007.groups,Archive.Block008.groups,Archive.Block009.groups,Archive.Block010.groups,Archive.Block011.groups,Archive.Block012.groups,Archive.Block013.groups,Archive.Block014.groups,Archive.Block015.groups,Archive.Block016.groups,Archive.Block017.groups,Archive.Block018.groups,Archive.Block019.groups,Archive.Block020.groups,Archive.Block021.groups,Archive.Block022.groups,Archive.Block023.groups,Archive.Block024.groups,Archive.Block025.groups,Archive.Block026.groups,Archive.Block027.groups,Archive.Block028.groups,Archive.Block029.groups,Archive.Block030.groups,Archive.Block031.groups,Archive.Block032.groups,Archive.Block033.groups,Archive.Block034.groups,Archive.Block035.groups,Archive.Block036.groups,Archive.Block037.groups,Archive.Block038.groups,Archive.Block039.groups,Archive.Block040.groups,Archive.Block041.groups,Archive.Block042.groups,Archive.Block043.groups,Archive.Block044.groups,Archive.Block045.groups,Archive.Block046.groups,Archive.Block047.groups,Archive.Block048.groups,Archive.Block049.groups,Archive.Block050.groups,Archive.Block051.groups,Archive.Block052.groups,Archive.Block053.groups,Archive.Block054.groups,Archive.Block055.groups,Archive.Block056.groups,Archive.Block057.groups,Archive.Block058.groups,Archive.Block059.groups,Archive.Block060.groups,Archive.Block061.groups,Archive.Block062.groups,Archive.Block063.groups,Archive.Block064.groups,Archive.Block065.groups,Archive.Block066.groups,Archive.Block067.groups,Archive.Block068.groups,Archive.Block069.groups,Archive.Block070.groups,Archive.Block071.groups,Archive.Block072.groups,Archive.Block073.groups,Archive.Block074.groups,Archive.Block075.groups,Archive.Block076.groups,Archive.Block077.groups,Archive.Block078.groups,Archive.Block079.groups,Archive.Block080.groups,Archive.Block081.groups,Archive.Block082.groups,Archive.Block083.groups,Archive.Block084.groups,Archive.Block085.groups,Archive.Block086.groups,Archive.Block087.groups,Archive.Block088.groups,Archive.Block089.groups,Archive.Block090.groups,Archive.Block091.groups,Archive.Block092.groups,Archive.Block093.groups,Archive.Block094.groups,Archive.Block095.groups,Archive.Block096.groups,Archive.Block097.groups,Archive.Block098.groups,Archive.Block099.groups,Archive.Block100.groups,Archive.Block101.groups,Archive.Block102.groups,Archive.Block103.groups,Archive.Block104.groups,Archive.Block105.groups,Archive.Block106.groups,Archive.Block107.groups,Archive.Block108.groups,Archive.Block109.groups]
private theorem checked {l : List Bundle} (hl : l∈archives) : l.all Bundle.tested=true := by
  simp only [archives,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Archive.Block000.accepted
  · exact Archive.Block001.accepted
  · exact Archive.Block002.accepted
  · exact Archive.Block003.accepted
  · exact Archive.Block004.accepted
  · exact Archive.Block005.accepted
  · exact Archive.Block006.accepted
  · exact Archive.Block007.accepted
  · exact Archive.Block008.accepted
  · exact Archive.Block009.accepted
  · exact Archive.Block010.accepted
  · exact Archive.Block011.accepted
  · exact Archive.Block012.accepted
  · exact Archive.Block013.accepted
  · exact Archive.Block014.accepted
  · exact Archive.Block015.accepted
  · exact Archive.Block016.accepted
  · exact Archive.Block017.accepted
  · exact Archive.Block018.accepted
  · exact Archive.Block019.accepted
  · exact Archive.Block020.accepted
  · exact Archive.Block021.accepted
  · exact Archive.Block022.accepted
  · exact Archive.Block023.accepted
  · exact Archive.Block024.accepted
  · exact Archive.Block025.accepted
  · exact Archive.Block026.accepted
  · exact Archive.Block027.accepted
  · exact Archive.Block028.accepted
  · exact Archive.Block029.accepted
  · exact Archive.Block030.accepted
  · exact Archive.Block031.accepted
  · exact Archive.Block032.accepted
  · exact Archive.Block033.accepted
  · exact Archive.Block034.accepted
  · exact Archive.Block035.accepted
  · exact Archive.Block036.accepted
  · exact Archive.Block037.accepted
  · exact Archive.Block038.accepted
  · exact Archive.Block039.accepted
  · exact Archive.Block040.accepted
  · exact Archive.Block041.accepted
  · exact Archive.Block042.accepted
  · exact Archive.Block043.accepted
  · exact Archive.Block044.accepted
  · exact Archive.Block045.accepted
  · exact Archive.Block046.accepted
  · exact Archive.Block047.accepted
  · exact Archive.Block048.accepted
  · exact Archive.Block049.accepted
  · exact Archive.Block050.accepted
  · exact Archive.Block051.accepted
  · exact Archive.Block052.accepted
  · exact Archive.Block053.accepted
  · exact Archive.Block054.accepted
  · exact Archive.Block055.accepted
  · exact Archive.Block056.accepted
  · exact Archive.Block057.accepted
  · exact Archive.Block058.accepted
  · exact Archive.Block059.accepted
  · exact Archive.Block060.accepted
  · exact Archive.Block061.accepted
  · exact Archive.Block062.accepted
  · exact Archive.Block063.accepted
  · exact Archive.Block064.accepted
  · exact Archive.Block065.accepted
  · exact Archive.Block066.accepted
  · exact Archive.Block067.accepted
  · exact Archive.Block068.accepted
  · exact Archive.Block069.accepted
  · exact Archive.Block070.accepted
  · exact Archive.Block071.accepted
  · exact Archive.Block072.accepted
  · exact Archive.Block073.accepted
  · exact Archive.Block074.accepted
  · exact Archive.Block075.accepted
  · exact Archive.Block076.accepted
  · exact Archive.Block077.accepted
  · exact Archive.Block078.accepted
  · exact Archive.Block079.accepted
  · exact Archive.Block080.accepted
  · exact Archive.Block081.accepted
  · exact Archive.Block082.accepted
  · exact Archive.Block083.accepted
  · exact Archive.Block084.accepted
  · exact Archive.Block085.accepted
  · exact Archive.Block086.accepted
  · exact Archive.Block087.accepted
  · exact Archive.Block088.accepted
  · exact Archive.Block089.accepted
  · exact Archive.Block090.accepted
  · exact Archive.Block091.accepted
  · exact Archive.Block092.accepted
  · exact Archive.Block093.accepted
  · exact Archive.Block094.accepted
  · exact Archive.Block095.accepted
  · exact Archive.Block096.accepted
  · exact Archive.Block097.accepted
  · exact Archive.Block098.accepted
  · exact Archive.Block099.accepted
  · exact Archive.Block100.accepted
  · exact Archive.Block101.accepted
  · exact Archive.Block102.accepted
  · exact Archive.Block103.accepted
  · exact Archive.Block104.accepted
  · exact Archive.Block105.accepted
  · exact Archive.Block106.accepted
  · exact Archive.Block107.accepted
  · exact Archive.Block108.accepted
  · exact Archive.Block109.accepted

private def contents := (archives.flatten.flatMap Bundle.details).map Detail.entry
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
