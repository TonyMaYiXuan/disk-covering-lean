module

public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group01
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group02
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group03
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group04
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group05
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group06
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group07
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group08
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group09
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group10
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group11
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group12
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group13
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group14
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group15
public import DiskCovering.N28.Lower.B16.LowDegree.Marked10.Group16

@[expose] public section

-- N28 source layout: rows=12471 width=128
namespace DiskCovering.N28.Lower.B16.LowDegree.Marked10

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨Block000.keys, Block000.certified⟩,
  ⟨Block001.keys, Block001.certified⟩,
  ⟨Block002.keys, Block002.certified⟩,
  ⟨Block003.keys, Block003.certified⟩,
  ⟨Block004.keys, Block004.certified⟩,
  ⟨Block005.keys, Block005.certified⟩,
  ⟨Block006.keys, Block006.certified⟩,
  ⟨Block007.keys, Block007.certified⟩,
  ⟨Block008.keys, Block008.certified⟩,
  ⟨Block009.keys, Block009.certified⟩,
  ⟨Block010.keys, Block010.certified⟩,
  ⟨Block011.keys, Block011.certified⟩,
  ⟨Block012.keys, Block012.certified⟩,
  ⟨Block013.keys, Block013.certified⟩,
  ⟨Block014.keys, Block014.certified⟩,
  ⟨Block015.keys, Block015.certified⟩,
  ⟨Block016.keys, Block016.certified⟩,
  ⟨Block017.keys, Block017.certified⟩,
  ⟨Block018.keys, Block018.certified⟩,
  ⟨Block019.keys, Block019.certified⟩,
  ⟨Block020.keys, Block020.certified⟩,
  ⟨Block021.keys, Block021.certified⟩,
  ⟨Block022.keys, Block022.certified⟩,
  ⟨Block023.keys, Block023.certified⟩,
  ⟨Block024.keys, Block024.certified⟩,
  ⟨Block025.keys, Block025.certified⟩,
  ⟨Block026.keys, Block026.certified⟩,
  ⟨Block027.keys, Block027.certified⟩,
  ⟨Block028.keys, Block028.certified⟩,
  ⟨Block029.keys, Block029.certified⟩,
  ⟨Block030.keys, Block030.certified⟩,
  ⟨Block031.keys, Block031.certified⟩,
  ⟨Block032.keys, Block032.certified⟩,
  ⟨Block033.keys, Block033.certified⟩,
  ⟨Block034.keys, Block034.certified⟩,
  ⟨Block035.keys, Block035.certified⟩,
  ⟨Block036.keys, Block036.certified⟩,
  ⟨Block037.keys, Block037.certified⟩,
  ⟨Block038.keys, Block038.certified⟩,
  ⟨Block039.keys, Block039.certified⟩,
  ⟨Block040.keys, Block040.certified⟩,
  ⟨Block041.keys, Block041.certified⟩,
  ⟨Block042.keys, Block042.certified⟩,
  ⟨Block043.keys, Block043.certified⟩,
  ⟨Block044.keys, Block044.certified⟩,
  ⟨Block045.keys, Block045.certified⟩,
  ⟨Block046.keys, Block046.certified⟩,
  ⟨Block047.keys, Block047.certified⟩,
  ⟨Block048.keys, Block048.certified⟩,
  ⟨Block049.keys, Block049.certified⟩,
  ⟨Block050.keys, Block050.certified⟩,
  ⟨Block051.keys, Block051.certified⟩,
  ⟨Block052.keys, Block052.certified⟩,
  ⟨Block053.keys, Block053.certified⟩,
  ⟨Block054.keys, Block054.certified⟩,
  ⟨Block055.keys, Block055.certified⟩,
  ⟨Block056.keys, Block056.certified⟩,
  ⟨Block057.keys, Block057.certified⟩,
  ⟨Block058.keys, Block058.certified⟩,
  ⟨Block059.keys, Block059.certified⟩,
  ⟨Block060.keys, Block060.certified⟩,
  ⟨Block061.keys, Block061.certified⟩,
  ⟨Block062.keys, Block062.certified⟩,
  ⟨Block063.keys, Block063.certified⟩,
  ⟨Block064.keys, Block064.certified⟩,
  ⟨Block065.keys, Block065.certified⟩,
  ⟨Block066.keys, Block066.certified⟩,
  ⟨Block067.keys, Block067.certified⟩,
  ⟨Block068.keys, Block068.certified⟩,
  ⟨Block069.keys, Block069.certified⟩,
  ⟨Block070.keys, Block070.certified⟩,
  ⟨Block071.keys, Block071.certified⟩,
  ⟨Block072.keys, Block072.certified⟩,
  ⟨Block073.keys, Block073.certified⟩,
  ⟨Block074.keys, Block074.certified⟩,
  ⟨Block075.keys, Block075.certified⟩,
  ⟨Block076.keys, Block076.certified⟩,
  ⟨Block077.keys, Block077.certified⟩,
  ⟨Block078.keys, Block078.certified⟩,
  ⟨Block079.keys, Block079.certified⟩,
  ⟨Block080.keys, Block080.certified⟩,
  ⟨Block081.keys, Block081.certified⟩,
  ⟨Block082.keys, Block082.certified⟩,
  ⟨Block083.keys, Block083.certified⟩,
  ⟨Block084.keys, Block084.certified⟩,
  ⟨Block085.keys, Block085.certified⟩,
  ⟨Block086.keys, Block086.certified⟩,
  ⟨Block087.keys, Block087.certified⟩,
  ⟨Block088.keys, Block088.certified⟩,
  ⟨Block089.keys, Block089.certified⟩,
  ⟨Block090.keys, Block090.certified⟩,
  ⟨Block091.keys, Block091.certified⟩,
  ⟨Block092.keys, Block092.certified⟩,
  ⟨Block093.keys, Block093.certified⟩,
  ⟨Block094.keys, Block094.certified⟩,
  ⟨Block095.keys, Block095.certified⟩,
  ⟨Block096.keys, Block096.certified⟩,
  ⟨Block097.keys, Block097.certified⟩
]
def keyGroups : List (List Nat) := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys, Block010.keys, Block011.keys, Block012.keys, Block013.keys, Block014.keys, Block015.keys, Block016.keys, Block017.keys, Block018.keys, Block019.keys, Block020.keys, Block021.keys, Block022.keys, Block023.keys, Block024.keys, Block025.keys, Block026.keys, Block027.keys, Block028.keys, Block029.keys, Block030.keys, Block031.keys, Block032.keys, Block033.keys, Block034.keys, Block035.keys, Block036.keys, Block037.keys, Block038.keys, Block039.keys, Block040.keys, Block041.keys, Block042.keys, Block043.keys, Block044.keys, Block045.keys, Block046.keys, Block047.keys, Block048.keys, Block049.keys, Block050.keys, Block051.keys, Block052.keys, Block053.keys, Block054.keys, Block055.keys, Block056.keys, Block057.keys, Block058.keys, Block059.keys, Block060.keys, Block061.keys, Block062.keys, Block063.keys, Block064.keys, Block065.keys, Block066.keys, Block067.keys, Block068.keys, Block069.keys, Block070.keys, Block071.keys, Block072.keys, Block073.keys, Block074.keys, Block075.keys, Block076.keys, Block077.keys, Block078.keys, Block079.keys, Block080.keys, Block081.keys, Block082.keys, Block083.keys, Block084.keys, Block085.keys, Block086.keys, Block087.keys, Block088.keys, Block089.keys, Block090.keys, Block091.keys, Block092.keys, Block093.keys, Block094.keys, Block095.keys, Block096.keys, Block097.keys]
theorem block_keys : blocks.map Sigma.fst = keyGroups := by
  simp only [blocks, keyGroups, List.map_cons, List.map_nil]

theorem no_realization : ∀ b ∈ blocks, ∀ r ∈ b.2.rows, ∀ z : Site → Point,
    ¬ (∀ q ∈ r.charges, q.Physical z) :=
  fun b _ r hr => excludes r (b.2.checked_rows r hr)

theorem at_key (k : Nat) (hk : k ∈ keyGroups.flatten) :
    ∃ b ∈ blocks, ∃ r ∈ b.2.rows, r.key = k ∧
      (∀ z : Site → Point, ¬ (∀ q ∈ r.charges, q.Physical z)) := by
  rw [← block_keys] at hk
  obtain ⟨ks, hks, hk'⟩ := List.mem_flatten.mp hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hks
  rw [← b.2.keys_eq] at hk'
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk'
  exact ⟨b, hb, r, hr, he, no_realization b hb r hr⟩

@[no_expose] def blockThunks : Array (Unit → Σ ks : List Nat, Block ks) := #[
  fun _ => ⟨Block000.keys, Block000.certified⟩,
  fun _ => ⟨Block001.keys, Block001.certified⟩,
  fun _ => ⟨Block002.keys, Block002.certified⟩,
  fun _ => ⟨Block003.keys, Block003.certified⟩,
  fun _ => ⟨Block004.keys, Block004.certified⟩,
  fun _ => ⟨Block005.keys, Block005.certified⟩,
  fun _ => ⟨Block006.keys, Block006.certified⟩,
  fun _ => ⟨Block007.keys, Block007.certified⟩,
  fun _ => ⟨Block008.keys, Block008.certified⟩,
  fun _ => ⟨Block009.keys, Block009.certified⟩,
  fun _ => ⟨Block010.keys, Block010.certified⟩,
  fun _ => ⟨Block011.keys, Block011.certified⟩,
  fun _ => ⟨Block012.keys, Block012.certified⟩,
  fun _ => ⟨Block013.keys, Block013.certified⟩,
  fun _ => ⟨Block014.keys, Block014.certified⟩,
  fun _ => ⟨Block015.keys, Block015.certified⟩,
  fun _ => ⟨Block016.keys, Block016.certified⟩,
  fun _ => ⟨Block017.keys, Block017.certified⟩,
  fun _ => ⟨Block018.keys, Block018.certified⟩,
  fun _ => ⟨Block019.keys, Block019.certified⟩,
  fun _ => ⟨Block020.keys, Block020.certified⟩,
  fun _ => ⟨Block021.keys, Block021.certified⟩,
  fun _ => ⟨Block022.keys, Block022.certified⟩,
  fun _ => ⟨Block023.keys, Block023.certified⟩,
  fun _ => ⟨Block024.keys, Block024.certified⟩,
  fun _ => ⟨Block025.keys, Block025.certified⟩,
  fun _ => ⟨Block026.keys, Block026.certified⟩,
  fun _ => ⟨Block027.keys, Block027.certified⟩,
  fun _ => ⟨Block028.keys, Block028.certified⟩,
  fun _ => ⟨Block029.keys, Block029.certified⟩,
  fun _ => ⟨Block030.keys, Block030.certified⟩,
  fun _ => ⟨Block031.keys, Block031.certified⟩,
  fun _ => ⟨Block032.keys, Block032.certified⟩,
  fun _ => ⟨Block033.keys, Block033.certified⟩,
  fun _ => ⟨Block034.keys, Block034.certified⟩,
  fun _ => ⟨Block035.keys, Block035.certified⟩,
  fun _ => ⟨Block036.keys, Block036.certified⟩,
  fun _ => ⟨Block037.keys, Block037.certified⟩,
  fun _ => ⟨Block038.keys, Block038.certified⟩,
  fun _ => ⟨Block039.keys, Block039.certified⟩,
  fun _ => ⟨Block040.keys, Block040.certified⟩,
  fun _ => ⟨Block041.keys, Block041.certified⟩,
  fun _ => ⟨Block042.keys, Block042.certified⟩,
  fun _ => ⟨Block043.keys, Block043.certified⟩,
  fun _ => ⟨Block044.keys, Block044.certified⟩,
  fun _ => ⟨Block045.keys, Block045.certified⟩,
  fun _ => ⟨Block046.keys, Block046.certified⟩,
  fun _ => ⟨Block047.keys, Block047.certified⟩,
  fun _ => ⟨Block048.keys, Block048.certified⟩,
  fun _ => ⟨Block049.keys, Block049.certified⟩,
  fun _ => ⟨Block050.keys, Block050.certified⟩,
  fun _ => ⟨Block051.keys, Block051.certified⟩,
  fun _ => ⟨Block052.keys, Block052.certified⟩,
  fun _ => ⟨Block053.keys, Block053.certified⟩,
  fun _ => ⟨Block054.keys, Block054.certified⟩,
  fun _ => ⟨Block055.keys, Block055.certified⟩,
  fun _ => ⟨Block056.keys, Block056.certified⟩,
  fun _ => ⟨Block057.keys, Block057.certified⟩,
  fun _ => ⟨Block058.keys, Block058.certified⟩,
  fun _ => ⟨Block059.keys, Block059.certified⟩,
  fun _ => ⟨Block060.keys, Block060.certified⟩,
  fun _ => ⟨Block061.keys, Block061.certified⟩,
  fun _ => ⟨Block062.keys, Block062.certified⟩,
  fun _ => ⟨Block063.keys, Block063.certified⟩,
  fun _ => ⟨Block064.keys, Block064.certified⟩,
  fun _ => ⟨Block065.keys, Block065.certified⟩,
  fun _ => ⟨Block066.keys, Block066.certified⟩,
  fun _ => ⟨Block067.keys, Block067.certified⟩,
  fun _ => ⟨Block068.keys, Block068.certified⟩,
  fun _ => ⟨Block069.keys, Block069.certified⟩,
  fun _ => ⟨Block070.keys, Block070.certified⟩,
  fun _ => ⟨Block071.keys, Block071.certified⟩,
  fun _ => ⟨Block072.keys, Block072.certified⟩,
  fun _ => ⟨Block073.keys, Block073.certified⟩,
  fun _ => ⟨Block074.keys, Block074.certified⟩,
  fun _ => ⟨Block075.keys, Block075.certified⟩,
  fun _ => ⟨Block076.keys, Block076.certified⟩,
  fun _ => ⟨Block077.keys, Block077.certified⟩,
  fun _ => ⟨Block078.keys, Block078.certified⟩,
  fun _ => ⟨Block079.keys, Block079.certified⟩,
  fun _ => ⟨Block080.keys, Block080.certified⟩,
  fun _ => ⟨Block081.keys, Block081.certified⟩,
  fun _ => ⟨Block082.keys, Block082.certified⟩,
  fun _ => ⟨Block083.keys, Block083.certified⟩,
  fun _ => ⟨Block084.keys, Block084.certified⟩,
  fun _ => ⟨Block085.keys, Block085.certified⟩,
  fun _ => ⟨Block086.keys, Block086.certified⟩,
  fun _ => ⟨Block087.keys, Block087.certified⟩,
  fun _ => ⟨Block088.keys, Block088.certified⟩,
  fun _ => ⟨Block089.keys, Block089.certified⟩,
  fun _ => ⟨Block090.keys, Block090.certified⟩,
  fun _ => ⟨Block091.keys, Block091.certified⟩,
  fun _ => ⟨Block092.keys, Block092.certified⟩,
  fun _ => ⟨Block093.keys, Block093.certified⟩,
  fun _ => ⟨Block094.keys, Block094.certified⟩,
  fun _ => ⟨Block095.keys, Block095.certified⟩,
  fun _ => ⟨Block096.keys, Block096.certified⟩,
  fun _ => ⟨Block097.keys, Block097.certified⟩
]

set_option maxRecDepth 4096 in
private theorem blockThunks_toList : blockThunks.toList.map (· ()) = blocks := rfl

@[no_expose] def getBlock (i : Nat) : Option (Σ ks : List Nat, Block ks) :=
  blockThunks[i]?.map (· ())

theorem getBlock_eq (i : Nat) : getBlock i = blocks[i]? := by
  rw [← blockThunks_toList, getBlock, List.getElem?_map, Array.getElem?_toList]

end DiskCovering.N28.Lower.B16.LowDegree.Marked10
