module

public import DiskCovering.N29.Lower.Geometry.Core
public import DiskCovering.N29.Lower.Classification.Layers

@[expose] public section

namespace DiskCovering.N29.Lower
open DiskCovering.N29.Lower.Geometry (global_lower_of_exclusion)
open DiskCovering.Proof (NoStrictCover)

/-- Excludes every subcritical physical minimizing family.
Its cardinality may be less than 29. The rational cap is inherited at the
radius of this same family. -/
theorem exclude_minimum {n : ℕ} {r : ℝ} {d : Fin n → Point}
    (h : Classification.CappedMinimum 29 n r d)
    (hcounts : Classification.CountWindow d r)
    {mark : Fin n → Classification.Rim}
    (hmark : ∀ i ∈ Classification.positiveOwners d, Classification.StrictAt d i (mark i))
    (D : Classification.PhysicalDiagram d mark r)
    (hnoswitch : ¬ Classification.SwitchMatch D)
    (hroot : r < radius)
    (hcap : r < (Root.cap : ℝ)) : False := by
  obtain ⟨Q, minimum⟩ := Classification.Mother.of_diagram h hcounts hmark D hroot hcap
  exact Classification.Layers.exhaust (Q := Q) minimum hnoswitch

public theorem no_strict_cover : NoStrictCover 29 radius :=
  global_lower_of_exclusion exclude_minimum

end DiskCovering.N29.Lower
