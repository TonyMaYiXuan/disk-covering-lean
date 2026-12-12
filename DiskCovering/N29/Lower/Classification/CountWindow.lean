module

public import DiskCovering.N29.Lower.Classification.PositiveOwnerCount
public import DiskCovering.N29.Lower.Classification.NineDiskObstruction

@[expose] public section

namespace DiskCovering.N29.Lower.Classification

/-- Three counts of the very same minimizing physical family. In particular a
tangential footprint need not contribute a positive open responsibility arc. -/
structure CountWindow {n : ℕ} (d : Fin n → Point) (r : ℝ) : Prop where
  positive_min : 15 ≤ (positiveOwners d).card
  positive_touch : positiveOwners d ⊆ NineDisk.touches d r
  inner_min : 10 ≤ (NineDisk.others d r).card
  partition : (NineDisk.others d r).card + (NineDisk.touches d r).card = n
  touch_max : (NineDisk.touches d r).card ≤ 19
  positive_max : (positiveOwners d).card ≤ 19
  count_min : 25 ≤ n

theorem countWindow_of_capped {n : ℕ} {d : Fin n → Point} {r : ℝ}
    (h : CappedMinimum 29 n r d) (hu : r ≤ (Root.cap : ℝ)) : CountWindow d r := by
  have hinner := NineDisk.n29_ten_nonboundary h.covering (cover_radius_pos h.covering) hu
  have hpos := fifteen_positiveOwners h hu
  have hsub := positive_subset_touch h
  have hle := Finset.card_le_card hsub
  have hcard : (NineDisk.others d r).card + (NineDisk.touches d r).card = n := by
    simpa [NineDisk.others] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (NineDisk.touches d r)))
  have hn := h.count_le
  exact ⟨hpos,hsub,hinner,hcard,by omega,by omega,by omega⟩

end DiskCovering.N29.Lower.Classification
