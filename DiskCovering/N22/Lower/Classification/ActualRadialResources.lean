module

public import DiskCovering.N22.Lower.Classification.OriginRoles
public import DiskCovering.N22.Lower.Classification.OwnerRadius
public import DiskCovering.N22.Lower.Residual.RadialFootprint
public import DiskCovering.N22.Lower.Geometry.CircleFootprintCaps

@[expose] public section

/-!
Actual concentric-circle resources for the full-inner-cycle branches.

When k=I, the real cycle vertices are all interior sites.  All other sites
are actual boundary owners and cannot serve the reference circles used
here.  Each resource is therefore an honest circle-covering inequality for
the same cycle vertex radii, including its origin-covering vertex.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (blend length vsmul)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {D : StrictVoronoiCover} (C : D.ActualAngularCycle)

def normalizedRadius (i : Fin C.cycle.length) : ℝ :=
  length (D.center (C.cycle.vertex i))/DiskCovering.N22.Lower.Residual.U

theorem vertex_length_lower (i : Fin C.cycle.length) :
    1-3*D.rho ≤ length (D.center (C.cycle.vertex i)) := by
  have h := (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_distance_lower D _ (C.cycle.edge_mem i)
    (t := (1 : ℝ))) (by norm_num) (by norm_num)
  simpa [blend] using h

theorem normalizedRadius_lower (i : Fin C.cycle.length) :
    (Residual.RadialFootprint.radialFloor : ℝ) ≤ C.normalizedRadius i := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hh := C.vertex_length_lower i
  rw [Residual.RadialFootprint.radialFloor_eq]
  apply (le_div_iff₀ hu).2
  have he : (DiskCovering.N22.Lower.Residual.U⁻¹-3)*DiskCovering.N22.Lower.Residual.U=1-3*DiskCovering.N22.Lower.Residual.U := by
    field_simp [hu.ne']
  rw [he]
  linarith [D.rho_lt_U]

theorem vertex_length_pos (i : Fin C.cycle.length) :
    0 < length (D.center (C.cycle.vertex i)) := by
  have h := C.vertex_length_lower i
  have hρ := D.rho_lt_U
  norm_num [DiskCovering.N22.Lower.Residual.U] at hρ
  linarith

theorem actual_circle_cover (hcount : C.cycle.length=D.I)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 11/10) (t : ℝ) :
    ∃ i : Fin C.cycle.length,
      sqDist (vsmul (q*DiskCovering.N22.Lower.Residual.U) (boundaryPoint t))
        (D.center (C.cycle.vertex i)) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hL1 : q*DiskCovering.N22.Lower.Residual.U ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hq' hu.le
    norm_num [DiskCovering.N22.Lower.Residual.U] at hmul ⊢
    linarith
  have hmargin : q*DiskCovering.N22.Lower.Residual.U+2*D.rho < 1 := by
    have hmul := mul_le_mul_of_nonneg_right hq' hu.le
    have hρ := D.rho_lt_U
    norm_num [DiskCovering.N22.Lower.Residual.U] at hmul hρ ⊢
    linarith
  have hlen : length (vsmul (q*DiskCovering.N22.Lower.Residual.U) (boundaryPoint t))=q*DiskCovering.N22.Lower.Residual.U :=
    DiskCovering.Geometry.CentralPatch.DiskRayCone.length_positive_ray (mul_pos hq hu) t
  obtain ⟨j,hj,hrod⟩ := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.central_point_has_interior_owner
    D.covering hL1 hmargin (le_of_eq hlen)
  have hmem : j ∈ D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
  rw [← C.cycle_exhausts_interior hcount] at hmem
  obtain ⟨i,hi⟩ := (C.mem_cycleVertices j).mp hmem
  refine ⟨i,?_⟩
  rw [hi]
  nlinarith [D.radius_nonneg,D.rho_lt_U]

/-- Complete genuine circular capacity, with the actual normalized radii. -/
theorem actual_circle_resource (hcount : C.cycle.length=D.I)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 11/10) :
    1 ≤ ∑ i,Residual.RadialFootprint.footprint q (C.normalizedRadius i) := by
  have h := DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.one_le_sum_footprints
    (fun i : Fin C.cycle.length => D.center (C.cycle.vertex i)) hq
    (by norm_num [DiskCovering.N22.Lower.Residual.U] : 0 < DiskCovering.N22.Lower.Residual.U) C.vertex_length_pos
    (fun t _ => C.actual_circle_cover hcount hq hq' t)
  simpa only [DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.footprint, Residual.RadialFootprint.footprint,
    Residual.BallEndpoint.cosLaw, normalizedRadius, one_pow] using h

theorem actual_paired_resource (hcount : C.cycle.length=D.I) :
    21/10 ≤ ∑ i,Residual.RadialFootprint.paired (C.normalizedRadius i) := by
  have hsmall := C.actual_circle_resource hcount (q := (9/10 : ℝ))
    (by norm_num) (by norm_num)
  have hlarge := C.actual_circle_resource hcount (q := (11/10 : ℝ))
    (by norm_num) (by norm_num)
  have he : (∑ i,Residual.RadialFootprint.paired (C.normalizedRadius i))=
      (∑ i,Residual.RadialFootprint.footprint (9/10) (C.normalizedRadius i))+
      (11/10)*(∑ i,Residual.RadialFootprint.footprint (11/10) (C.normalizedRadius i)) := by
    simp only [Residual.RadialFootprint.paired,Finset.sum_add_distrib,Finset.mul_sum]
  rw [he]
  linarith

theorem actual_small_resource (hcount : C.cycle.length=D.I) :
    1 ≤ ∑ i,Residual.RadialFootprint.small (C.normalizedRadius i) :=
  C.actual_circle_resource hcount (q := (1/5 : ℝ)) (by norm_num) (by norm_num)

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N22.Lower.Classification
