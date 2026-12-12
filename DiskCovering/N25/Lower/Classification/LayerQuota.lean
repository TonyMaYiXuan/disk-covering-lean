module

public import DiskCovering.N25.Lower.Classification.Layers
public import DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount

@[expose] public section

/-! The shell degree quota on the original physical Voronoi graph. -/

namespace DiskCovering.N25.Lower.Classification
open Root (radius_lt_upper)
open DiskCovering.Geometry.Basic (length radialProjection sqNorm vsmul)
open DiskCovering.Geometry.Radial (length_radialProjection length_vsmul_nonneg radialProjectionAt radialProjectionAt_rescale radialProjection_nonexpansive sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

def centralRatio : ℚ := AngularCaps.upper/centralRadius

def projectedSite {ρ : ℝ} (C : Prepared25 ρ) (i : Fin C.m) : Point :=
  radialProjection (vsmul (1/(centralRadius : ℝ)) (C.center i))

theorem central_ratio_conditions :
    DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount.RadiusConditions (centralRatio : ℝ) := by
  norm_num [DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount.RadiusConditions, centralRatio,
    centralRadius, AngularCaps.upper]

theorem Prepared25.projected_shell_cover {ρ : ℝ} (C : Prepared25 ρ) :
    ∀ x : Point, sqNorm x=1 → ∃ i∈shellSites C.center,
      sqDist x (projectedSite C i) ≤ (centralRatio : ℝ)^2 := by
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hL1 : (centralRadius : ℝ)≤1 := by exact_mod_cast central_constants.2.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have hmargin : (centralRadius : ℝ)+2*ρ<1 := by
    have he : (centralRadius : ℝ)=1-2*(AngularCaps.upper : ℝ) := by
      simp [centralRadius]
    linarith
  intro x hx
  obtain ⟨j,hj⟩ := projected_shell_circle_cover C.cover hL hL1 hmargin x hx
  let i := (shellSites C.center).equivFin.symm j
  have hi : i.val∈shellSites C.center := i.property
  have he : projectedShellCenters C.center (centralRadius : ℝ) j=projectedSite C i.val := by
    change vsmul (1/(centralRadius : ℝ))
      (radialProjectionAt (centralRadius : ℝ) (C.center i.val)) =
      radialProjection (vsmul (1/(centralRadius : ℝ)) (C.center i.val))
    exact radialProjectionAt_rescale hL _
  have hrlo : 0≤ρ/(centralRadius : ℝ) := div_nonneg C.cover.1 hL.le
  have hrhi : ρ/(centralRadius : ℝ) ≤ (centralRatio : ℝ) := by
    change ρ/(centralRadius : ℝ)≤((AngularCaps.upper/centralRadius : ℚ) : ℝ)
    push_cast
    exact div_le_div_of_nonneg_right hU.le hL.le
  have hsq : (ρ/(centralRadius : ℝ))^2 ≤ (centralRatio : ℝ)^2 := by
    nlinarith
  exact ⟨i.val,hi,by simpa only [he] using hj.trans hsq⟩

theorem Prepared25.projected_shell_far {ρ : ℝ} (C : Prepared25 ρ)
    {i : Fin C.m} (hi : i∈shellSites C.center) :
    1-(centralRatio : ℝ) ≤ length (projectedSite C i) := by
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  have hfar := shell_far C.cover hi
  have hiden : 1-(centralRatio : ℝ)=
      (1-3*(AngularCaps.upper : ℝ))/(centralRadius : ℝ) := by
    have he : (centralRadius : ℝ)=1-2*(AngularCaps.upper : ℝ) := by simp [centralRadius]
    dsimp [centralRatio]
    push_cast
    field_simp [hL.ne']
    nlinarith
  unfold projectedSite
  rw [length_radialProjection,length_vsmul_nonneg _ _ (by positivity)]
  apply le_min
  · rw [hiden]
    have ht := div_le_div_of_nonneg_right (show 1-3*(AngularCaps.upper : ℝ) ≤
      length (C.center i) by linarith) hL.le
    simpa [div_eq_mul_inv,mul_comm] using ht
  · have hpos := central_ratio_conditions.1
    linarith

theorem Prepared25.projected_adjacent_close {ρ : ℝ} (C : Prepared25 ρ)
    {i j : Fin C.m} (hij : VoronoiAdjacent C.center i j) :
    sqDist (projectedSite C i) (projectedSite C j) ≤ 4*(centralRatio : ℝ)^2 := by
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [AngularCaps.upper] using radius_lt_upper)
  obtain ⟨_,x,hxi,hxj⟩ := hij
  have hix : sqDist (C.center i) x ≤ ρ^2 := by
    simpa only [sqDist_swap] using cell_distance_le C.cover hxi
  have hjx : sqDist (C.center j) x ≤ ρ^2 := by
    simpa only [sqDist_swap] using cell_distance_le C.cover hxj
  have hraw := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hix hjx
  have hp := radialProjection_nonexpansive
    (vsmul (1/(centralRadius : ℝ)) (C.center i))
    (vsmul (1/(centralRadius : ℝ)) (C.center j))
  rw [sqDist_vsmul] at hp
  have hr : (1/(centralRadius : ℝ))^2*(4*ρ^2) ≤
      (1/(centralRadius : ℝ))^2*(4*(AngularCaps.upper : ℝ)^2) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [C.cover.1]
  have he : (1/(centralRadius : ℝ))^2*(4*(AngularCaps.upper : ℝ)^2)=
      4*(centralRatio : ℝ)^2 := by
    simp [centralRatio,div_eq_mul_inv]
    ring
  exact hp.trans ((mul_le_mul_of_nonneg_left hraw (sq_nonneg _)).trans (he ▸ hr))

/-- At least three of the other original shell vertices are nonneighbors.
No projected graph is claimed to be a Voronoi or Delaunay graph. -/
theorem Prepared25.shell_neighbor_quota {ρ : ℝ} (C : Prepared25 ρ)
    {i : Fin C.m} (hi : i∈shellSites C.center) :
    ((shellSites C.center).filter (VoronoiAdjacent C.center i)).card+4 ≤
      (shellSites C.center).card := by
  apply DiskCovering.N25.Lower.Geometry.ProjectedNeighborCount.neighbor_quota
    (shellSites C.center) (projectedSite C) (VoronoiAdjacent C.center)
    central_ratio_conditions C.projected_shell_cover
  · intro j hj
    exact hj.1 rfl
  · intro j hj k hk hjk
    exact C.projected_adjacent_close hjk
  · exact hi
  · exact C.projected_shell_far hi


end
end DiskCovering.N25.Lower.Classification
