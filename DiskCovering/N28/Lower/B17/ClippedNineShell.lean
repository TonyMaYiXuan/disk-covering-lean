module

public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group00
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group01
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group02
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group03
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group04
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group05
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group06
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group07
public import DiskCovering.N28.Lower.B17.ClippedNineShell.Group08

@[expose] public section

-- N28 source layout: rows=8994 width=128
namespace DiskCovering.N28.Lower.B17.ClippedNineShell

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
  ⟨Block070.keys, Block070.certified⟩
]
def keyGroups : List (List Nat) := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys, Block010.keys, Block011.keys, Block012.keys, Block013.keys, Block014.keys, Block015.keys, Block016.keys, Block017.keys, Block018.keys, Block019.keys, Block020.keys, Block021.keys, Block022.keys, Block023.keys, Block024.keys, Block025.keys, Block026.keys, Block027.keys, Block028.keys, Block029.keys, Block030.keys, Block031.keys, Block032.keys, Block033.keys, Block034.keys, Block035.keys, Block036.keys, Block037.keys, Block038.keys, Block039.keys, Block040.keys, Block041.keys, Block042.keys, Block043.keys, Block044.keys, Block045.keys, Block046.keys, Block047.keys, Block048.keys, Block049.keys, Block050.keys, Block051.keys, Block052.keys, Block053.keys, Block054.keys, Block055.keys, Block056.keys, Block057.keys, Block058.keys, Block059.keys, Block060.keys, Block061.keys, Block062.keys, Block063.keys, Block064.keys, Block065.keys, Block066.keys, Block067.keys, Block068.keys, Block069.keys, Block070.keys]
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

end DiskCovering.N28.Lower.B17.ClippedNineShell
