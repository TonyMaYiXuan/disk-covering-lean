module

public import DiskCovering.N28.Lower.B17.K10.Shell.Group00
public import DiskCovering.N28.Lower.B17.K10.Shell.Group01
public import DiskCovering.N28.Lower.B17.K10.Shell.Group02
public import DiskCovering.N28.Lower.B17.K10.Shell.Group03
public import DiskCovering.N28.Lower.B17.K10.Shell.Group04
public import DiskCovering.N28.Lower.B17.K10.Shell.Group05

@[expose] public section

-- N28 source layout: rows=4941 width=128
namespace DiskCovering.N28.Lower.B17.K10.TenShell

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨Shell.TenShell.Block000.keys, Shell.TenShell.Block000.certified⟩,
  ⟨Shell.TenShell.Block001.keys, Shell.TenShell.Block001.certified⟩,
  ⟨Shell.TenShell.Block002.keys, Shell.TenShell.Block002.certified⟩,
  ⟨Shell.TenShell.Block003.keys, Shell.TenShell.Block003.certified⟩,
  ⟨Shell.TenShell.Block004.keys, Shell.TenShell.Block004.certified⟩,
  ⟨Shell.TenShell.Block005.keys, Shell.TenShell.Block005.certified⟩,
  ⟨Shell.TenShell.Block006.keys, Shell.TenShell.Block006.certified⟩,
  ⟨Shell.TenShell.Block007.keys, Shell.TenShell.Block007.certified⟩,
  ⟨Shell.TenShell.Block008.keys, Shell.TenShell.Block008.certified⟩,
  ⟨Shell.TenShell.Block009.keys, Shell.TenShell.Block009.certified⟩,
  ⟨Shell.TenShell.Block010.keys, Shell.TenShell.Block010.certified⟩,
  ⟨Shell.TenShell.Block011.keys, Shell.TenShell.Block011.certified⟩,
  ⟨Shell.TenShell.Block012.keys, Shell.TenShell.Block012.certified⟩,
  ⟨Shell.TenShell.Block013.keys, Shell.TenShell.Block013.certified⟩,
  ⟨Shell.TenShell.Block014.keys, Shell.TenShell.Block014.certified⟩,
  ⟨Shell.TenShell.Block015.keys, Shell.TenShell.Block015.certified⟩,
  ⟨Shell.TenShell.Block016.keys, Shell.TenShell.Block016.certified⟩,
  ⟨Shell.TenShell.Block017.keys, Shell.TenShell.Block017.certified⟩,
  ⟨Shell.TenShell.Block018.keys, Shell.TenShell.Block018.certified⟩,
  ⟨Shell.TenShell.Block019.keys, Shell.TenShell.Block019.certified⟩,
  ⟨Shell.TenShell.Block020.keys, Shell.TenShell.Block020.certified⟩,
  ⟨Shell.TenShell.Block021.keys, Shell.TenShell.Block021.certified⟩,
  ⟨Shell.TenShell.Block022.keys, Shell.TenShell.Block022.certified⟩,
  ⟨Shell.TenShell.Block023.keys, Shell.TenShell.Block023.certified⟩,
  ⟨Shell.TenShell.Block024.keys, Shell.TenShell.Block024.certified⟩,
  ⟨Shell.TenShell.Block025.keys, Shell.TenShell.Block025.certified⟩,
  ⟨Shell.TenShell.Block026.keys, Shell.TenShell.Block026.certified⟩,
  ⟨Shell.TenShell.Block027.keys, Shell.TenShell.Block027.certified⟩,
  ⟨Shell.TenShell.Block028.keys, Shell.TenShell.Block028.certified⟩,
  ⟨Shell.TenShell.Block029.keys, Shell.TenShell.Block029.certified⟩,
  ⟨Shell.TenShell.Block030.keys, Shell.TenShell.Block030.certified⟩,
  ⟨Shell.TenShell.Block031.keys, Shell.TenShell.Block031.certified⟩,
  ⟨Shell.TenShell.Block032.keys, Shell.TenShell.Block032.certified⟩,
  ⟨Shell.TenShell.Block033.keys, Shell.TenShell.Block033.certified⟩,
  ⟨Shell.TenShell.Block034.keys, Shell.TenShell.Block034.certified⟩,
  ⟨Shell.TenShell.Block035.keys, Shell.TenShell.Block035.certified⟩,
  ⟨Shell.TenShell.Block036.keys, Shell.TenShell.Block036.certified⟩,
  ⟨Shell.TenShell.Block037.keys, Shell.TenShell.Block037.certified⟩,
  ⟨Shell.TenShell.Block038.keys, Shell.TenShell.Block038.certified⟩
]
def keyGroups : List (List Nat) := [Shell.TenShell.Block000.keys, Shell.TenShell.Block001.keys, Shell.TenShell.Block002.keys, Shell.TenShell.Block003.keys, Shell.TenShell.Block004.keys, Shell.TenShell.Block005.keys, Shell.TenShell.Block006.keys, Shell.TenShell.Block007.keys, Shell.TenShell.Block008.keys, Shell.TenShell.Block009.keys, Shell.TenShell.Block010.keys, Shell.TenShell.Block011.keys, Shell.TenShell.Block012.keys, Shell.TenShell.Block013.keys, Shell.TenShell.Block014.keys, Shell.TenShell.Block015.keys, Shell.TenShell.Block016.keys, Shell.TenShell.Block017.keys, Shell.TenShell.Block018.keys, Shell.TenShell.Block019.keys, Shell.TenShell.Block020.keys, Shell.TenShell.Block021.keys, Shell.TenShell.Block022.keys, Shell.TenShell.Block023.keys, Shell.TenShell.Block024.keys, Shell.TenShell.Block025.keys, Shell.TenShell.Block026.keys, Shell.TenShell.Block027.keys, Shell.TenShell.Block028.keys, Shell.TenShell.Block029.keys, Shell.TenShell.Block030.keys, Shell.TenShell.Block031.keys, Shell.TenShell.Block032.keys, Shell.TenShell.Block033.keys, Shell.TenShell.Block034.keys, Shell.TenShell.Block035.keys, Shell.TenShell.Block036.keys, Shell.TenShell.Block037.keys, Shell.TenShell.Block038.keys]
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

end DiskCovering.N28.Lower.B17.K10.TenShell
