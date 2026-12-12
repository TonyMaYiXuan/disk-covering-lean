module

public import DiskCovering.N15.Lower.Classification.StrictCover
public import DiskCovering.N15.Configuration

@[expose] public section

/-! Connect the generic strict-cover preparation to the same actual root
used by the upper bound.  The rational majorant is only an auxiliary bound. -/
namespace DiskCovering.N15.Lower.Classification
open Root (rootRadius rootRadius_nonneg rootRadius_sq)

theorem rootRadius_lt_majorant (z : Root.Vector) (hz : Root.RootSpec z) :
    rootRadius z < radiusMajorant := by
  have ht := (hz.2 76).2
  change z 76 ≤ Root.midpoint 76 + 1 / (10 : ℝ) ^ 80 at ht
  have hb : Root.midpoint 76 + 1 / (10 : ℝ) ^ 80 < radiusMajorant ^ 2 := by
    norm_num [Root.midpoint, Root.centerNumerators, Root.centerDenominator,
      List.getD, radiusMajorant, radiusMajorantRat]
  have hs := rootRadius_sq z hz
  have hp := radiusMajorant_pos
  nlinarith [rootRadius_nonneg z]

theorem radius_lt_majorant : radius < radiusMajorant :=
  rootRadius_lt_majorant _ Root.rootPoint_spec

/-- A putative smaller 15-disk cover yields an actual prepared cover, not a
padded or assumed configuration.  This is the initial boundary-count bound;
it does not assert the later B10/B11 classification. -/
theorem actual_competitor_boundary {c : Fin 15 → Point} {r : ℝ}
    (hc : covers 15 c r) (hr : r < radius) :
    ∃ ρ : ℝ, r < ρ ∧ ρ < radius ∧ ∃ D : ActualBoundaryData ρ,
      10 ≤ D.boundaryCount ∧ 0 < D.innerCount ∧ D.innerCount ≤ 5 ∧
      (∀ i, D.responsibility i < responsibilityCap) ∧
      (∑ i, D.responsibility i) = 1 :=
  strict_cover_has_actual_boundary_data hc hr radius_lt_majorant.le

end DiskCovering.N15.Lower.Classification
