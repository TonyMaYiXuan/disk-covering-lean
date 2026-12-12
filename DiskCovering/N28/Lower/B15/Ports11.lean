module

public import DiskCovering.N28.Lower.B15.Ports11.Group00
public import DiskCovering.N28.Lower.B15.Ports11.Group01
public import DiskCovering.N28.Lower.B15.Ports11.Group02
public import DiskCovering.N28.Lower.B15.Ports11.Group03
public import DiskCovering.N28.Lower.B15.Ports11.Group04
public import DiskCovering.N28.Lower.B15.Ports11.Group05

@[expose] public section

-- N28 source layout: rows=2233 width=128
namespace DiskCovering.N28.Lower.B15.Ports11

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
  ⟨Block017.keys, Block017.certified⟩
]
def keyGroups : List (List Nat) := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys, Block010.keys, Block011.keys, Block012.keys, Block013.keys, Block014.keys, Block015.keys, Block016.keys, Block017.keys]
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

end DiskCovering.N28.Lower.B15.Ports11
