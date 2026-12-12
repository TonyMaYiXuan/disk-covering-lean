module

public import DiskCovering.N28.Lower.B16.LowDegree.Marked9.Group00
public import DiskCovering.N28.Lower.B16.LowDegree.Marked9.Group01

@[expose] public section

-- N28 source layout: rows=1379 width=128
namespace DiskCovering.N28.Lower.B16.LowDegree.Marked9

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
  ⟨Block010.keys, Block010.certified⟩
]
def keyGroups : List (List Nat) := [Block000.keys, Block001.keys, Block002.keys, Block003.keys, Block004.keys, Block005.keys, Block006.keys, Block007.keys, Block008.keys, Block009.keys, Block010.keys]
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
  fun _ => ⟨Block010.keys, Block010.certified⟩
]

private theorem blockThunks_toList : blockThunks.toList.map (· ()) = blocks := rfl

@[no_expose] def getBlock (i : Nat) : Option (Σ ks : List Nat, Block ks) :=
  blockThunks[i]?.map (· ())

theorem getBlock_eq (i : Nat) : getBlock i = blocks[i]? := by
  rw [← blockThunks_toList, getBlock, List.getElem?_map, Array.getElem?_toList]

end DiskCovering.N28.Lower.B16.LowDegree.Marked9
