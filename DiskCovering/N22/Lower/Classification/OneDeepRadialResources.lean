module

public import DiskCovering.N22.Lower.Classification.ActualRadialResources
public import DiskCovering.N22.Lower.Residual.DeepFootprintData

@[expose] public section

/-!
The real two-circle resource when exactly one actual interior site is off
the selected cycle.  That site is the same originSite already identified
by the geometry.  Its center is allowed to be exactly the origin.

Both circles use the same list of actual centers.  The deep center is
charged once in the weighted sum, and its full footprint is bounded by
the closed-domain rational gate before being removed.
-/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (length length_nonneg vsmul)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

theorem small_circle_cover_interior {q : ℝ} (hq : 0 < q) (hq' : q ≤ 11/10)
    (t : ℝ) : ∃ j ∈ D.interiorSites,
      sqDist (vsmul (q*DiskCovering.N22.Lower.Residual.U) (boundaryPoint t)) (D.center j) ≤ DiskCovering.N22.Lower.Residual.U^2 := by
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
    D.covering hL1 hmargin hlen.le
  refine ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩,?_⟩
  nlinarith [D.radius_nonneg,D.rho_lt_U]

def originNormalizedRadius : ℝ := length (D.center D.originSite)/DiskCovering.N22.Lower.Residual.U

theorem originNormalizedRadius_mem : D.originNormalizedRadius ∈ Set.Icc (0 : ℝ) 1 := by
  have hu : 0 < DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  constructor
  · exact div_nonneg (length_nonneg _) hu.le
  · apply (div_le_iff₀ hu).2
    simpa using D.originSite_length.trans D.rho_lt_U.le

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

def oneDeepCenter : Fin (C.cycle.length+1) → Point :=
  Fin.cases (D.center D.originSite) (fun i => D.center (C.cycle.vertex i))

theorem oneDeepCenter_zero : C.oneDeepCenter 0=D.center D.originSite := rfl
theorem oneDeepCenter_succ (i : Fin C.cycle.length) :
    C.oneDeepCenter i.succ=D.center (C.cycle.vertex i) := rfl

theorem one_deep_circle_cover (hcount : D.I=C.cycle.length+1)
    (hoff : D.originSite ∉ C.cycleVertices)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 11/10) (t : ℝ) :
    ∃ i : Fin (C.cycle.length+1),
      sqDist (vsmul (q*DiskCovering.N22.Lower.Residual.U) (boundaryPoint t)) (C.oneDeepCenter i) ≤
        DiskCovering.N22.Lower.Residual.U^2 := by
  obtain ⟨j,hj,hrod⟩ := D.small_circle_cover_interior hq hq' t
  rcases C.one_remaining_label hcount hoff hj with heq | ⟨i,hi⟩
  · exact ⟨0,by simpa [oneDeepCenter,heq] using hrod⟩
  · exact ⟨i.succ,by simpa [oneDeepCenter,hi] using hrod⟩

/-- A single true circle, with its center-at-origin case retained. -/
theorem one_deep_circle_resource (hcount : D.I=C.cycle.length+1)
    (hoff : D.originSite ∉ C.cycleVertices)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 11/10) :
    1 ≤ DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint q D.originNormalizedRadius+
      ∑ i,Residual.RadialFootprint.footprint q (C.normalizedRadius i) := by
  have h := DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.one_le_sum_full_footprints C.oneDeepCenter hq
    (by norm_num [DiskCovering.N22.Lower.Residual.U] : 0 < DiskCovering.N22.Lower.Residual.U)
    (fun t _ => C.one_deep_circle_cover hcount hoff hq hq' t)
  have he : (∑ i : Fin (C.cycle.length+1),
      DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint q (length (C.oneDeepCenter i)/DiskCovering.N22.Lower.Residual.U))=
      DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint q D.originNormalizedRadius+
        ∑ i,Residual.RadialFootprint.footprint q (C.normalizedRadius i) := by
    rw [Fin.sum_univ_succ,C.oneDeepCenter_zero]
    simp_rw [C.oneDeepCenter_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hd : length (D.center (C.cycle.vertex i))/DiskCovering.N22.Lower.Residual.U≠0 :=
      div_ne_zero (C.vertex_length_pos i).ne' (by norm_num [DiskCovering.N22.Lower.Residual.U])
    rw [DiskCovering.N22.Lower.Geometry.CircleFootprintCaps.fullFootprint_eq hd]
    exact Residual.DeepFootprint.footprint_agrees _ _
  rwa [he] at h

/-- The lower resource used by the D1 large-fan gate.  The slight rational
relaxation leaves the deep-center gate simple while retaining strict margin.
-/
theorem actual_one_deep_paired_resource (hcount : D.I=C.cycle.length+1)
    (hoff : D.originSite ∉ C.cycleVertices) :
    109/100 ≤ ∑ i,Residual.RadialFootprint.paired (C.normalizedRadius i) := by
  have hsmall := C.one_deep_circle_resource hcount hoff
    (q := (9/10 : ℝ)) (by norm_num) (by norm_num)
  have hlarge := C.one_deep_circle_resource hcount hoff
    (q := (11/10 : ℝ)) (by norm_num) (by norm_num)
  have hdeep := Residual.DeepFootprint.deep_paired_upper D.originNormalizedRadius_mem
  have he : (∑ i,Residual.RadialFootprint.paired (C.normalizedRadius i))=
      (∑ i,Residual.RadialFootprint.footprint (9/10) (C.normalizedRadius i))+
      (11/10)*(∑ i,Residual.RadialFootprint.footprint (11/10) (C.normalizedRadius i)) := by
    simp only [Residual.RadialFootprint.paired,Finset.sum_add_distrib,Finset.mul_sum]
  rw [he]
  dsimp [Residual.DeepFootprint.paired] at hdeep
  linarith

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N22.Lower.Classification
