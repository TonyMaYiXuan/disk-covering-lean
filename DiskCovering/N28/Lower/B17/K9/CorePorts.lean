module

public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group00
public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group01
public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group02
public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group03
public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group04
public import DiskCovering.N28.Lower.B17.K9.CorePorts.Group05

@[expose] public section

-- N28 source layout: rows=2021 width=128
namespace DiskCovering.N28.Lower.B17.K9.NineCorePorts

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨CorePorts.NineCorePorts.Block000.keys, CorePorts.NineCorePorts.Block000.certified⟩,
  ⟨CorePorts.NineCorePorts.Block001.keys, CorePorts.NineCorePorts.Block001.certified⟩,
  ⟨CorePorts.NineCorePorts.Block002.keys, CorePorts.NineCorePorts.Block002.certified⟩,
  ⟨CorePorts.NineCorePorts.Block003.keys, CorePorts.NineCorePorts.Block003.certified⟩,
  ⟨CorePorts.NineCorePorts.Block004.keys, CorePorts.NineCorePorts.Block004.certified⟩,
  ⟨CorePorts.NineCorePorts.Block005.keys, CorePorts.NineCorePorts.Block005.certified⟩,
  ⟨CorePorts.NineCorePorts.Block006.keys, CorePorts.NineCorePorts.Block006.certified⟩,
  ⟨CorePorts.NineCorePorts.Block007.keys, CorePorts.NineCorePorts.Block007.certified⟩,
  ⟨CorePorts.NineCorePorts.Block008.keys, CorePorts.NineCorePorts.Block008.certified⟩,
  ⟨CorePorts.NineCorePorts.Block009.keys, CorePorts.NineCorePorts.Block009.certified⟩,
  ⟨CorePorts.NineCorePorts.Block010.keys, CorePorts.NineCorePorts.Block010.certified⟩,
  ⟨CorePorts.NineCorePorts.Block011.keys, CorePorts.NineCorePorts.Block011.certified⟩,
  ⟨CorePorts.NineCorePorts.Block012.keys, CorePorts.NineCorePorts.Block012.certified⟩,
  ⟨CorePorts.NineCorePorts.Block013.keys, CorePorts.NineCorePorts.Block013.certified⟩,
  ⟨CorePorts.NineCorePorts.Block014.keys, CorePorts.NineCorePorts.Block014.certified⟩,
  ⟨CorePorts.NineCorePorts.Block015.keys, CorePorts.NineCorePorts.Block015.certified⟩
]
def keyGroups : List (List Nat) := [CorePorts.NineCorePorts.Block000.keys, CorePorts.NineCorePorts.Block001.keys, CorePorts.NineCorePorts.Block002.keys, CorePorts.NineCorePorts.Block003.keys, CorePorts.NineCorePorts.Block004.keys, CorePorts.NineCorePorts.Block005.keys, CorePorts.NineCorePorts.Block006.keys, CorePorts.NineCorePorts.Block007.keys, CorePorts.NineCorePorts.Block008.keys, CorePorts.NineCorePorts.Block009.keys, CorePorts.NineCorePorts.Block010.keys, CorePorts.NineCorePorts.Block011.keys, CorePorts.NineCorePorts.Block012.keys, CorePorts.NineCorePorts.Block013.keys, CorePorts.NineCorePorts.Block014.keys, CorePorts.NineCorePorts.Block015.keys]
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

end DiskCovering.N28.Lower.B17.K9.NineCorePorts
