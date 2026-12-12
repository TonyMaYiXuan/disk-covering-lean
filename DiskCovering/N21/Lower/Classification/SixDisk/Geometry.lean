module

public import DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge

@[expose] public section

/-!
The six-disk obstruction used by the B ≥ 15 branch of N21.  Every finite
and continuous premise of the three networks is derived here from an
arbitrary actual cover.  The finite types, their cyclic labels, all face
witnesses, the closing angular gap, and all physical rods are transported
from the same normalized cover.
-/

namespace DiskCovering.N21.Lower.Classification.SixDisk

noncomputable section

/-- No six congruent disks of radius strictly below 5/9 cover the unit disk. -/
theorem six_cover_lower_bound {centers : Fin 6 → Point} {r : ℝ}
    (hc : covers 6 centers r) : (5 / 9 : ℝ) ≤ r := by
  by_contra hnot
  have hr : r < DiskCovering.N21.Lower.Classification.SixDisk.Geometry.threshold := lt_of_not_ge hnot
  obtain ⟨σ, _, hσ, hfan | hpath | hears⟩ :=
    DiskCovering.N21.Lower.Classification.SixDisk.Geometry.ShapeTransport.strict_cover_has_canonical_rods hc hr
  · obtain ⟨F⟩ := hfan
    exact DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge.fan_impossible F hσ.le
  · obtain ⟨P⟩ := hpath
    exact DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge.path_impossible P hσ.le
  · obtain ⟨E⟩ := hears
    exact DiskCovering.N21.Lower.Classification.SixDisk.Geometry.NetworkBridge.ears_impossible E hσ.le

/-- The same lower bound applies to every cover by at most six disks.
Unused labels are filled with the origin; no existence of an optimizer or
normal form is assumed of the original input. -/
theorem cover_lower_bound_of_le_six {n : ℕ} (hn : n ≤ 6)
    {centers : Fin n → Point} {r : ℝ} (hc : covers n centers r) :
    (5 / 9 : ℝ) ≤ r := by
  let padded : Fin 6 → Point := fun i =>
    if hi : i.val < n then centers ⟨i.val,hi⟩ else (0,0)
  have hpad : covers 6 padded r := by
    refine ⟨hc.1,?_⟩
    intro p hp
    obtain ⟨i,hi⟩ := hc.2 p hp
    let j : Fin 6 := ⟨i.val,lt_of_lt_of_le i.isLt hn⟩
    refine ⟨j,?_⟩
    simpa [padded,j,i.isLt] using hi
  exact six_cover_lower_bound hpad

end
end DiskCovering.N21.Lower.Classification.SixDisk
