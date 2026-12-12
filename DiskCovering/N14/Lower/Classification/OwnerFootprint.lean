module

public import DiskCovering.N14.Lower.Classification.StrictCover
public import DiskCovering.N14.Lower.Geometry.BoundaryFootprint
public import DiskCovering.Geometry.Radial.RadialArcCapacity

@[expose] public section

namespace DiskCovering.N14.Lower.Classification.ActualBoundaryData
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem responsibility_physical_domain (hρ : ρ<radiusMajorant)
    (i : Fin D.boundaryCount) :
    0≤D.responsibility i ∧ D.responsibility i≤Real.arcsin radiusMajorant/Real.pi := by
  have hh := D.cycle.halfArc_le_arcsin D.prepared.normalizedCover
    (hρ.trans (radiusMajorant_lt_one_third.trans (by norm_num))) i
  have hmono := Real.arcsin_le_arcsin hρ.le
  refine ⟨(D.responsibility_pos i).le,?_⟩
  apply (le_div_iff₀ Real.pi_pos).mpr
  change _ ≤ Real.arcsin ρ at hh
  simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc,responsibility,mul_comm] using
    hh.trans hmono

/-- The same boundary owner used by the real cycle has the physical radial
lower bound t(a). The source radius is merely enlarged to the exact U. -/
theorem owner_norm_lower (hρ : ρ<radiusMajorant) (i : Fin D.boundaryCount) :
    Real.cos (Real.pi*D.responsibility i)-
      Real.sqrt (radiusMajorant^2-(Real.sin (Real.pi*D.responsibility i))^2) ≤
        length (D.prepared.center (D.cycle.owner i)) := by
  have hrad : ρ^2≤radiusMajorant^2 :=
    pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  have ha := D.cycle.arc_endpoints i
  have hlo := (cell_distance_le D.prepared.cover ha.1).trans hrad
  have hhi := (cell_distance_le D.prepared.cover ha.2).trans hrad
  apply DiskCovering.N14.Lower.Geometry.BoundaryFootprint.norm_lower_endpoints _ _ _ radiusMajorant
    (D.cycle.turns_strict i.castSucc_lt_succ).le
    (by
      have hc := D.responsibility_lt_cap hρ i
      have hA := responsibilityCap_lt_one_ninth
      change D.cycle.turns i.succ-D.cycle.turns i.castSucc<responsibilityCap at hc
      linarith)
    hlo hhi

end
end DiskCovering.N14.Lower.Classification.ActualBoundaryData
