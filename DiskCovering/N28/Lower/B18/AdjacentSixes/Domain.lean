module

public import DiskCovering.N28.Lower.B18.AdjacentSixes
meta import DiskCovering.N28.Lower.B18.AdjacentSixes

@[expose] public section

namespace DiskCovering.N28.Lower.B18.AdjacentSixes.Domain
open Geometry.Basic (length)

open DiskCovering.N28.Lower.Energy.Area.Network

abbrev sourceKeys := keyGroups.flatten

theorem source_count : sourceKeys.length=10 := by native_decide

theorem at_source (k : Nat) (h : k ∈ sourceKeys) :
    ∃ b ∈ blocks, ∃ r ∈ b.2.rows, r.key = k ∧
      (∀ z : Site → Point, ¬ (∀ q ∈ r.charges, q.Physical z)) :=
  at_key k h

end DiskCovering.N28.Lower.B18.AdjacentSixes.Domain
