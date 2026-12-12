module

public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group01
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group02
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group03
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group04
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group05
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group06
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group07
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group08
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group09
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group10
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group11
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group12
public import DiskCovering.N28.Lower.B16.LowDegree.Unmarked11.Group13

@[expose] public section

-- N28 source layout: rows=15555 width=128
namespace DiskCovering.N28.Lower.B16.LowDegree.Unmarked11

open DiskCovering.N28.Lower.Energy.Area.Annulus

def blocks : List (Σ ks : List (List Nat), Block .weak16 ks) := [
  ⟨Block000.words, Block000.certified⟩,
  ⟨Block001.words, Block001.certified⟩,
  ⟨Block002.words, Block002.certified⟩,
  ⟨Block003.words, Block003.certified⟩,
  ⟨Block004.words, Block004.certified⟩,
  ⟨Block005.words, Block005.certified⟩,
  ⟨Block006.words, Block006.certified⟩,
  ⟨Block007.words, Block007.certified⟩,
  ⟨Block008.words, Block008.certified⟩,
  ⟨Block009.words, Block009.certified⟩,
  ⟨Block010.words, Block010.certified⟩,
  ⟨Block011.words, Block011.certified⟩,
  ⟨Block012.words, Block012.certified⟩,
  ⟨Block013.words, Block013.certified⟩,
  ⟨Block014.words, Block014.certified⟩,
  ⟨Block015.words, Block015.certified⟩,
  ⟨Block016.words, Block016.certified⟩,
  ⟨Block017.words, Block017.certified⟩,
  ⟨Block018.words, Block018.certified⟩,
  ⟨Block019.words, Block019.certified⟩,
  ⟨Block020.words, Block020.certified⟩,
  ⟨Block021.words, Block021.certified⟩,
  ⟨Block022.words, Block022.certified⟩,
  ⟨Block023.words, Block023.certified⟩,
  ⟨Block024.words, Block024.certified⟩,
  ⟨Block025.words, Block025.certified⟩,
  ⟨Block026.words, Block026.certified⟩,
  ⟨Block027.words, Block027.certified⟩,
  ⟨Block028.words, Block028.certified⟩,
  ⟨Block029.words, Block029.certified⟩,
  ⟨Block030.words, Block030.certified⟩,
  ⟨Block031.words, Block031.certified⟩,
  ⟨Block032.words, Block032.certified⟩,
  ⟨Block033.words, Block033.certified⟩,
  ⟨Block034.words, Block034.certified⟩,
  ⟨Block035.words, Block035.certified⟩,
  ⟨Block036.words, Block036.certified⟩,
  ⟨Block037.words, Block037.certified⟩,
  ⟨Block038.words, Block038.certified⟩,
  ⟨Block039.words, Block039.certified⟩,
  ⟨Block040.words, Block040.certified⟩,
  ⟨Block041.words, Block041.certified⟩,
  ⟨Block042.words, Block042.certified⟩,
  ⟨Block043.words, Block043.certified⟩,
  ⟨Block044.words, Block044.certified⟩,
  ⟨Block045.words, Block045.certified⟩,
  ⟨Block046.words, Block046.certified⟩,
  ⟨Block047.words, Block047.certified⟩,
  ⟨Block048.words, Block048.certified⟩,
  ⟨Block049.words, Block049.certified⟩,
  ⟨Block050.words, Block050.certified⟩,
  ⟨Block051.words, Block051.certified⟩,
  ⟨Block052.words, Block052.certified⟩,
  ⟨Block053.words, Block053.certified⟩,
  ⟨Block054.words, Block054.certified⟩,
  ⟨Block055.words, Block055.certified⟩,
  ⟨Block056.words, Block056.certified⟩,
  ⟨Block057.words, Block057.certified⟩,
  ⟨Block058.words, Block058.certified⟩,
  ⟨Block059.words, Block059.certified⟩,
  ⟨Block060.words, Block060.certified⟩,
  ⟨Block061.words, Block061.certified⟩,
  ⟨Block062.words, Block062.certified⟩,
  ⟨Block063.words, Block063.certified⟩,
  ⟨Block064.words, Block064.certified⟩,
  ⟨Block065.words, Block065.certified⟩,
  ⟨Block066.words, Block066.certified⟩,
  ⟨Block067.words, Block067.certified⟩,
  ⟨Block068.words, Block068.certified⟩,
  ⟨Block069.words, Block069.certified⟩,
  ⟨Block070.words, Block070.certified⟩,
  ⟨Block071.words, Block071.certified⟩,
  ⟨Block072.words, Block072.certified⟩,
  ⟨Block073.words, Block073.certified⟩,
  ⟨Block074.words, Block074.certified⟩,
  ⟨Block075.words, Block075.certified⟩,
  ⟨Block076.words, Block076.certified⟩,
  ⟨Block077.words, Block077.certified⟩,
  ⟨Block078.words, Block078.certified⟩,
  ⟨Block079.words, Block079.certified⟩,
  ⟨Block080.words, Block080.certified⟩,
  ⟨Block081.words, Block081.certified⟩,
  ⟨Block082.words, Block082.certified⟩,
  ⟨Block083.words, Block083.certified⟩,
  ⟨Block084.words, Block084.certified⟩,
  ⟨Block085.words, Block085.certified⟩,
  ⟨Block086.words, Block086.certified⟩,
  ⟨Block087.words, Block087.certified⟩,
  ⟨Block088.words, Block088.certified⟩,
  ⟨Block089.words, Block089.certified⟩,
  ⟨Block090.words, Block090.certified⟩,
  ⟨Block091.words, Block091.certified⟩,
  ⟨Block092.words, Block092.certified⟩,
  ⟨Block093.words, Block093.certified⟩,
  ⟨Block094.words, Block094.certified⟩,
  ⟨Block095.words, Block095.certified⟩,
  ⟨Block096.words, Block096.certified⟩,
  ⟨Block097.words, Block097.certified⟩,
  ⟨Block098.words, Block098.certified⟩,
  ⟨Block099.words, Block099.certified⟩,
  ⟨Block100.words, Block100.certified⟩,
  ⟨Block101.words, Block101.certified⟩,
  ⟨Block102.words, Block102.certified⟩,
  ⟨Block103.words, Block103.certified⟩,
  ⟨Block104.words, Block104.certified⟩,
  ⟨Block105.words, Block105.certified⟩,
  ⟨Block106.words, Block106.certified⟩,
  ⟨Block107.words, Block107.certified⟩,
  ⟨Block108.words, Block108.certified⟩,
  ⟨Block109.words, Block109.certified⟩,
  ⟨Block110.words, Block110.certified⟩,
  ⟨Block111.words, Block111.certified⟩,
  ⟨Block112.words, Block112.certified⟩,
  ⟨Block113.words, Block113.certified⟩,
  ⟨Block114.words, Block114.certified⟩,
  ⟨Block115.words, Block115.certified⟩,
  ⟨Block116.words, Block116.certified⟩,
  ⟨Block117.words, Block117.certified⟩,
  ⟨Block118.words, Block118.certified⟩,
  ⟨Block119.words, Block119.certified⟩,
  ⟨Block120.words, Block120.certified⟩,
  ⟨Block121.words, Block121.certified⟩
]
def keyGroups : List (List (List Nat)) := [Block000.words, Block001.words, Block002.words, Block003.words, Block004.words, Block005.words, Block006.words, Block007.words, Block008.words, Block009.words, Block010.words, Block011.words, Block012.words, Block013.words, Block014.words, Block015.words, Block016.words, Block017.words, Block018.words, Block019.words, Block020.words, Block021.words, Block022.words, Block023.words, Block024.words, Block025.words, Block026.words, Block027.words, Block028.words, Block029.words, Block030.words, Block031.words, Block032.words, Block033.words, Block034.words, Block035.words, Block036.words, Block037.words, Block038.words, Block039.words, Block040.words, Block041.words, Block042.words, Block043.words, Block044.words, Block045.words, Block046.words, Block047.words, Block048.words, Block049.words, Block050.words, Block051.words, Block052.words, Block053.words, Block054.words, Block055.words, Block056.words, Block057.words, Block058.words, Block059.words, Block060.words, Block061.words, Block062.words, Block063.words, Block064.words, Block065.words, Block066.words, Block067.words, Block068.words, Block069.words, Block070.words, Block071.words, Block072.words, Block073.words, Block074.words, Block075.words, Block076.words, Block077.words, Block078.words, Block079.words, Block080.words, Block081.words, Block082.words, Block083.words, Block084.words, Block085.words, Block086.words, Block087.words, Block088.words, Block089.words, Block090.words, Block091.words, Block092.words, Block093.words, Block094.words, Block095.words, Block096.words, Block097.words, Block098.words, Block099.words, Block100.words, Block101.words, Block102.words, Block103.words, Block104.words, Block105.words, Block106.words, Block107.words, Block108.words, Block109.words, Block110.words, Block111.words, Block112.words, Block113.words, Block114.words, Block115.words, Block116.words, Block117.words, Block118.words, Block119.words, Block120.words, Block121.words]
theorem block_keys : blocks.map Sigma.fst = keyGroups := by
  simp only [blocks, keyGroups, List.map_cons, List.map_nil]

theorem each_valid : ∀ b ∈ blocks, ∀ r ∈ b.2.rows, Valid .weak16 r :=
  fun b _ => b.2.valid_rows

theorem at_key (k : List Nat) (hk : k ∈ keyGroups.flatten) :
    ∃ b ∈ blocks, ∃ r ∈ b.2.rows, r.source.word = k ∧ Valid .weak16 r := by
  rw [← block_keys] at hk
  obtain ⟨ks, hks, hk'⟩ := List.mem_flatten.mp hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hks
  rw [← b.2.original_words] at hk'
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk'
  exact ⟨b, hb, r, hr, he, b.2.valid_rows r hr⟩

end DiskCovering.N28.Lower.B16.LowDegree.Unmarked11
