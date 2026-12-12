module

public import DiskCovering.N23.Lower.Residual.R2.TwoUnitCaps
public import DiskCovering.N23.Lower.Residual.R2.SingleUnitCap

@[expose] public section

/-! R2 closes for the original strict cover, with no independent
certificate-realization, fan restriction or root-phase premise. -/
namespace DiskCovering.N23.Lower.Residual.R2
open DiskCovering.N23.Lower.Classification
noncomputable section

theorem b15_outer_caps_excludes (D : StrictVoronoiCover)
    (hB : D.B=15) (hcaps : 0<D.capCount) : False := by
  rcases cap_count_one_or_two D hB hcaps with hc | hc
  · exact single_unit_cap_excludes D hB hc
  · exact two_unit_caps_excludes D hB hc

end
end DiskCovering.N23.Lower.Residual.R2
