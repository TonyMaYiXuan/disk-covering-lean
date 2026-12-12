module

public import DiskCovering.N28.Lower.B17.K9.Core.Group00
public import DiskCovering.N28.Lower.B17.K9.Core.Group01

@[expose] public section

-- N28 source layout: rows=260 width=128
namespace DiskCovering.N28.Lower.B17.K9.NineCore

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨Core.NineCore.Block000.keys, Core.NineCore.Block000.certified⟩,
  ⟨Core.NineCore.Block001.keys, Core.NineCore.Block001.certified⟩,
  ⟨Core.NineCore.Block002.keys, Core.NineCore.Block002.certified⟩
]
def keyGroups : List (List Nat) := [Core.NineCore.Block000.keys, Core.NineCore.Block001.keys, Core.NineCore.Block002.keys]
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

end DiskCovering.N28.Lower.B17.K9.NineCore
