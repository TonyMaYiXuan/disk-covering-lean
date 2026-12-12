module

public import DiskCovering.N28.Lower.B15.Central12.Group00
public import DiskCovering.N28.Lower.B15.Central12.Group01
public import DiskCovering.N28.Lower.B15.Central12.Group02
public import DiskCovering.N28.Lower.B15.Central12.Group03
public import DiskCovering.N28.Lower.B15.Central12.Group04
public import DiskCovering.N28.Lower.B15.Central12.Group05
public import DiskCovering.N28.Lower.B15.Central12.Group06
public import DiskCovering.N28.Lower.B15.Central12.Group07
public import DiskCovering.N28.Lower.B15.Central12.Group08
public import DiskCovering.N28.Lower.B15.Central12.Group09
public import DiskCovering.N28.Lower.B15.Central12.Group10
public import DiskCovering.N28.Lower.B15.Central12.Group11
public import DiskCovering.N28.Lower.B15.Central12.Group12
public import DiskCovering.N28.Lower.B15.Central12.Group13

@[expose] public section

-- N28 source layout: rows=13528 width=128
namespace DiskCovering.N28.Lower.B15.Central12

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
  ⟨Block097.keys, Block097.certified⟩,
  ⟨Block098.keys, Block098.certified⟩,
  ⟨Block099.keys, Block099.certified⟩,
  ⟨Block100.keys, Block100.certified⟩,
  ⟨Block101.keys, Block101.certified⟩,
  ⟨Block102.keys, Block102.certified⟩,
  ⟨Block103.keys, Block103.certified⟩,
  ⟨Block104.keys, Block104.certified⟩,
  ⟨Block105.keys, Block105.certified⟩
]
def keyGroups : List (List Nat) := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys, Block010.keys, Block011.keys, Block012.keys, Block013.keys, Block014.keys, Block015.keys, Block016.keys, Block017.keys, Block018.keys, Block019.keys, Block020.keys, Block021.keys, Block022.keys, Block023.keys, Block024.keys, Block025.keys, Block026.keys, Block027.keys, Block028.keys, Block029.keys, Block030.keys, Block031.keys, Block032.keys, Block033.keys, Block034.keys, Block035.keys, Block036.keys, Block037.keys, Block038.keys, Block039.keys, Block040.keys, Block041.keys, Block042.keys, Block043.keys, Block044.keys, Block045.keys, Block046.keys, Block047.keys, Block048.keys, Block049.keys, Block050.keys, Block051.keys, Block052.keys, Block053.keys, Block054.keys, Block055.keys, Block056.keys, Block057.keys, Block058.keys, Block059.keys, Block060.keys, Block061.keys, Block062.keys, Block063.keys, Block064.keys, Block065.keys, Block066.keys, Block067.keys, Block068.keys, Block069.keys, Block070.keys, Block071.keys, Block072.keys, Block073.keys, Block074.keys, Block075.keys, Block076.keys, Block077.keys, Block078.keys, Block079.keys, Block080.keys, Block081.keys, Block082.keys, Block083.keys, Block084.keys, Block085.keys, Block086.keys, Block087.keys, Block088.keys, Block089.keys, Block090.keys, Block091.keys, Block092.keys, Block093.keys, Block094.keys, Block095.keys, Block096.keys, Block097.keys, Block098.keys, Block099.keys, Block100.keys, Block101.keys, Block102.keys, Block103.keys, Block104.keys, Block105.keys]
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

end DiskCovering.N28.Lower.B15.Central12
