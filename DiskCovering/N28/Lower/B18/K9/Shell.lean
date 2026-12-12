module

public import DiskCovering.N28.Lower.B18.K9.Shell.Group00
public import DiskCovering.N28.Lower.B18.K9.Shell.Group01
public import DiskCovering.N28.Lower.B18.K9.Shell.Group02

@[expose] public section

-- N28 source layout: rows=2024 width=128
namespace DiskCovering.N28.Lower.B18.K9.NineShell

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨Shell.NineShell.Block000.keys, Shell.NineShell.Block000.certified⟩,
  ⟨Shell.NineShell.Block001.keys, Shell.NineShell.Block001.certified⟩,
  ⟨Shell.NineShell.Block002.keys, Shell.NineShell.Block002.certified⟩,
  ⟨Shell.NineShell.Block003.keys, Shell.NineShell.Block003.certified⟩,
  ⟨Shell.NineShell.Block004.keys, Shell.NineShell.Block004.certified⟩,
  ⟨Shell.NineShell.Block005.keys, Shell.NineShell.Block005.certified⟩,
  ⟨Shell.NineShell.Block006.keys, Shell.NineShell.Block006.certified⟩,
  ⟨Shell.NineShell.Block007.keys, Shell.NineShell.Block007.certified⟩,
  ⟨Shell.NineShell.Block008.keys, Shell.NineShell.Block008.certified⟩,
  ⟨Shell.NineShell.Block009.keys, Shell.NineShell.Block009.certified⟩,
  ⟨Shell.NineShell.Block010.keys, Shell.NineShell.Block010.certified⟩,
  ⟨Shell.NineShell.Block011.keys, Shell.NineShell.Block011.certified⟩,
  ⟨Shell.NineShell.Block012.keys, Shell.NineShell.Block012.certified⟩,
  ⟨Shell.NineShell.Block013.keys, Shell.NineShell.Block013.certified⟩,
  ⟨Shell.NineShell.Block014.keys, Shell.NineShell.Block014.certified⟩,
  ⟨Shell.NineShell.Block015.keys, Shell.NineShell.Block015.certified⟩
]
def keyGroups : List (List Nat) := [Shell.NineShell.Block000.keys, Shell.NineShell.Block001.keys, Shell.NineShell.Block002.keys, Shell.NineShell.Block003.keys, Shell.NineShell.Block004.keys, Shell.NineShell.Block005.keys, Shell.NineShell.Block006.keys, Shell.NineShell.Block007.keys, Shell.NineShell.Block008.keys, Shell.NineShell.Block009.keys, Shell.NineShell.Block010.keys, Shell.NineShell.Block011.keys, Shell.NineShell.Block012.keys, Shell.NineShell.Block013.keys, Shell.NineShell.Block014.keys, Shell.NineShell.Block015.keys]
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

end DiskCovering.N28.Lower.B18.K9.NineShell
