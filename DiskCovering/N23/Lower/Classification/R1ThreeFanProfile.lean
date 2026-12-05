module

public import DiskCovering.N23.Lower.Classification.R1ThreeFanLens
public import DiskCovering.N23.Lower.Geometry.TwoAnchorRadialProfile

@[expose] public section

/-! The original three-fan shallow site retains the continuous radius
profile of its entire four-owner arc.  This is stronger than the single
threshold 2 U and is the input needed for coupled arc/radius pricing.
-/
namespace DiskCovering.N23.Classification.StrictVoronoiCover

open UnitDiskVoronoi
noncomputable section
variable (D : StrictVoronoiCover)

theorem b14_three_fan_profile (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=3) :
    0≤(3*U)^2-(Real.sin (Real.pi*D.threeFanArc hq i))^2 ∧
      Geometry.TwoAnchorRadialProfile.radialLower (3*U) (D.threeFanArc hq i)≤
        length (D.center (D.centralBoundary.vertex i)) ∧
      length (D.center (D.centralBoundary.vertex i))≤
        Geometry.TwoAnchorRadialProfile.radialUpper (3*U) (D.threeFanArc hq i) ∧
      D.threeFanArc hq i≤Real.arcsin (3*U)/Real.pi := by
  have hquad := D.b14_three_fan_shallow_quadratic hB hq hc i hi
  have hδ : D.threeFanArc hq i∈Set.Icc (0 : ℝ) (1/2) :=
    ⟨D.threeFanArc_nonneg hq i,(D.threeFanArc_lt_half hq i hi).le⟩
  have hr : 0≤3*U := mul_nonneg (by norm_num) U_pos.le
  exact ⟨Geometry.TwoAnchorRadialProfile.radicand_nonneg hquad,
    (Geometry.TwoAnchorRadialProfile.radial_bounds hquad).1,
    (Geometry.TwoAnchorRadialProfile.radial_bounds hquad).2,
    Geometry.TwoAnchorRadialProfile.span_le_arcsin hr hδ hquad⟩

end
end DiskCovering.N23.Classification.StrictVoronoiCover
