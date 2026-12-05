module

public import DiskCovering.N9.Lower.LowerPreparation
public import DiskCovering.N9.Lower.WheelLower
public import DiskCovering.Proof.FixedWheelExclusion

@[expose] public section

/-!
Complete source-level 9-disk lower-bound assembly.

The only input is the original `covers` predicate for arbitrary actual centers
and a smaller radius. Normalization, the boundary count, absence of outer
triples, real central vertices, genuine support-edge cone packing, actual
outer-ray orientation and the clockwise arc table are supplied by proofs in
the imported modules. No wheel/classification/angle/area hypothesis is added.
-/

namespace DiskCovering.N9

noncomputable section

theorem no_strict_cover : NoStrictCover 9 radius :=
  no_strict_cover_of_wheel radius_coarse_bounds.2 strict_cover_normalized_wheel_class
    wheelGeometry_impossible

theorem not_covers_of_lt {r : ℝ} (hr : r < radius) (centers : Fin 9 → Point) :
    ¬ covers 9 centers r :=
  fun hc => no_strict_cover centers r hc hr

theorem radius_le_of_covers {centers : Fin 9 → Point} {r : ℝ}
    (hc : covers 9 centers r) : radius ≤ r :=
  lower_bound_of_no_strict_cover no_strict_cover ⟨centers, hc⟩

theorem radius_le_of_feasible {r : ℝ} (hr : feasible 9 r) : radius ≤ r :=
  lower_bound_of_no_strict_cover no_strict_cover hr

end
end DiskCovering.N9
