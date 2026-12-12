module

public import DiskCovering.N24.Lower.Minimality.Independent
public import DiskCovering.N24.Lower.B14.ActualLayers

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality
open DiskCovering.Proof (NoStrictCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover reduce_strict_radial_voronoi_cover)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14
noncomputable section

/-- Increase the cardinality budget while keeping every irredundant site and
every physical witness. No auxiliary disk is placed on the boundary. -/
def reindexBudget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (m : ℕ) (h : D.m≤m) : RadialStrictVoronoiCover m R where
  rho := D.rho
  rho_lt := D.rho_lt
  rho_half := D.rho_half
  prepared := {
    m := D.m
    positive := D.positive
    within_budget := h
    center := D.center
    cover := D.covering
    private_points := D.prepared.private_points
    normalized := D.prepared.normalized
    general_position := D.prepared.general_position
    radial_wall := D.radial_wall }

theorem small_original_layer {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hr : R≤comparisonRadius) (hm : D.m≤23) :
    let E := reindexBudget D 24 (by omega)
    ∃ C : CentralGeometry E, E.B=14 ∧ C.rim.size=8 ∧ (deepSites E.center).card=1 ∧
      (outerNonowners C).card=0 ∧ E.m=23 := by
  let E := reindexBudget D 24 (by omega)
  change ∃ C : CentralGeometry E, _
  have hsmall : E.m≤23 := hm
  have hB := fewer_forces_fourteen E hr hsmall
  obtain ⟨C,hC⟩ := four_actual_layers E hB (E.rho_lt.le.trans hr)
  rcases hC with h | h | h | h
  · exact ⟨C,hB,h⟩
  all_goals omega

theorem exclude_at_most_twenty_two {n : ℕ} (hn : n≤22) : NoStrictCover n comparisonRadius := by
  intro c r hc hr
  obtain ⟨D,_⟩ := reduce_strict_radial_voronoi_cover hc hr
    (comparison_lt_quarter.trans (by norm_num))
  have h := D.within_budget
  obtain ⟨C,_,_,_,_,hm⟩ := small_original_layer D le_rfl (by omega)
  change D.m=23 at hm
  omega

end
end DiskCovering.N24.Lower.Minimality
