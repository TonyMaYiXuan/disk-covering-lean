module

public import DiskCovering.N28.Lower.B17.K10.Moments.Group00
public import DiskCovering.N28.Lower.B17.K10.Moments.Group01
public import DiskCovering.N28.Lower.B17.K10.Moments.Group02
public import DiskCovering.N28.Lower.B17.K10.Moments.Group03
public import DiskCovering.N28.Lower.B17.K10.Moments.Group04

@[expose] public section

-- N28 source layout: rows=1979 width=128
namespace DiskCovering.N28.Lower.B17.K10.TenMoments

open DiskCovering.N28.Lower.Energy.Area.Network

def blocks : List (Σ ks : List Nat, Block ks) := [
  ⟨Moments.TenMoments.Block000.keys, Moments.TenMoments.Block000.certified⟩,
  ⟨Moments.TenMoments.Block001.keys, Moments.TenMoments.Block001.certified⟩,
  ⟨Moments.TenMoments.Block002.keys, Moments.TenMoments.Block002.certified⟩,
  ⟨Moments.TenMoments.Block003.keys, Moments.TenMoments.Block003.certified⟩,
  ⟨Moments.TenMoments.Block004.keys, Moments.TenMoments.Block004.certified⟩,
  ⟨Moments.TenMoments.Block005.keys, Moments.TenMoments.Block005.certified⟩,
  ⟨Moments.TenMoments.Block006.keys, Moments.TenMoments.Block006.certified⟩,
  ⟨Moments.TenMoments.Block007.keys, Moments.TenMoments.Block007.certified⟩,
  ⟨Moments.TenMoments.Block008.keys, Moments.TenMoments.Block008.certified⟩,
  ⟨Moments.TenMoments.Block009.keys, Moments.TenMoments.Block009.certified⟩,
  ⟨Moments.TenMoments.Block010.keys, Moments.TenMoments.Block010.certified⟩,
  ⟨Moments.TenMoments.Block011.keys, Moments.TenMoments.Block011.certified⟩,
  ⟨Moments.TenMoments.Block012.keys, Moments.TenMoments.Block012.certified⟩,
  ⟨Moments.TenMoments.Block013.keys, Moments.TenMoments.Block013.certified⟩,
  ⟨Moments.TenMoments.Block014.keys, Moments.TenMoments.Block014.certified⟩,
  ⟨Moments.TenMoments.Block015.keys, Moments.TenMoments.Block015.certified⟩
]
def keyGroups : List (List Nat) := [Moments.TenMoments.Block000.keys, Moments.TenMoments.Block001.keys, Moments.TenMoments.Block002.keys, Moments.TenMoments.Block003.keys, Moments.TenMoments.Block004.keys, Moments.TenMoments.Block005.keys, Moments.TenMoments.Block006.keys, Moments.TenMoments.Block007.keys, Moments.TenMoments.Block008.keys, Moments.TenMoments.Block009.keys, Moments.TenMoments.Block010.keys, Moments.TenMoments.Block011.keys, Moments.TenMoments.Block012.keys, Moments.TenMoments.Block013.keys, Moments.TenMoments.Block014.keys, Moments.TenMoments.Block015.keys]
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

end DiskCovering.N28.Lower.B17.K10.TenMoments
