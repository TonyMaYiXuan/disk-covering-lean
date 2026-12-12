module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootComplete
public import DiskCovering.N23.Lower.Classification.R1FourPatchRepeatedExclusion

@[expose] public section

/-! The actual single-deep parent has eight original charges. The existing
four-patch exclusion and the complete shared-ear five-root exclusion leave
only degrees six, seven and eight, with or without an outer cap. -/
namespace DiskCovering.N23.Lower.Residual.R1

open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
noncomputable section

theorem root_degree_cases (D : StrictVoronoiCover)
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hd : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0) :
    D.rootDegree = 6 ∨ D.rootDegree = 7 ∨ D.rootDegree = 8 := by
  let S := D.chosenOriginStar
  have hlo := r1_root_degree_ge_five D S hB hs hd hq
  have hfull := r1_charge_count_eq_eight D S hB hs hd hq
  have hcount := r1_full_charge_degree_patch_identity D S hd hfull
  have hfive : D.rootDegree ≠ 5 := by
    intro hm
    exact r1_five_root_excludes D S hB hs hd hq hm
  omega

end
end DiskCovering.N23.Lower.Residual.R1
