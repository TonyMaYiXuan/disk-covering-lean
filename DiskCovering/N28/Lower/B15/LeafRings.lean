module

public import DiskCovering.N28.Lower.B15.LeafRings.Group00
public import DiskCovering.N28.Lower.B15.LeafRings.Group01
public import DiskCovering.N28.Lower.B15.LeafRings.Group02
public import DiskCovering.N28.Lower.B15.LeafRings.Group03

@[expose] public section

-- N28 source layout: rows=4657 width=128
namespace DiskCovering.N28.Lower.B15.LeafRings

open DiskCovering.N28.Lower.Energy.Area.Annulus

def blocks : List (Σ ks : List (List Nat), Block .leaf15 ks) := [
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
  ⟨Block036.words, Block036.certified⟩
]
def keyGroups : List (List (List Nat)) := [Block000.words, Block001.words, Block002.words, Block003.words, Block004.words, Block005.words, Block006.words, Block007.words, Block008.words, Block009.words, Block010.words, Block011.words, Block012.words, Block013.words, Block014.words, Block015.words, Block016.words, Block017.words, Block018.words, Block019.words, Block020.words, Block021.words, Block022.words, Block023.words, Block024.words, Block025.words, Block026.words, Block027.words, Block028.words, Block029.words, Block030.words, Block031.words, Block032.words, Block033.words, Block034.words, Block035.words, Block036.words]
theorem block_keys : blocks.map Sigma.fst = keyGroups := by
  simp only [blocks, keyGroups, List.map_cons, List.map_nil]

theorem each_valid : ∀ b ∈ blocks, ∀ r ∈ b.2.rows, Valid .leaf15 r :=
  fun b _ => b.2.valid_rows

theorem at_key (k : List Nat) (hk : k ∈ keyGroups.flatten) :
    ∃ b ∈ blocks, ∃ r ∈ b.2.rows, r.source.word = k ∧ Valid .leaf15 r := by
  rw [← block_keys] at hk
  obtain ⟨ks, hks, hk'⟩ := List.mem_flatten.mp hk
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hks
  rw [← b.2.original_words] at hk'
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk'
  exact ⟨b, hb, r, hr, he, b.2.valid_rows r hr⟩

end DiskCovering.N28.Lower.B15.LeafRings
