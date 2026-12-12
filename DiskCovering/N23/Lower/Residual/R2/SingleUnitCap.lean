module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapActual
public import DiskCovering.N23.Lower.Residual.R2.SingleCapAdjacentFans
public import DiskCovering.N23.Lower.Certificates.Certified.SeparatedFans
public import DiskCovering.N23.Lower.Certificates.Certified.OneLongFan
public import DiskCovering.N23.Lower.Certificates.Sound

@[expose] public section

/-! The final fixed single-cap area comparisons, with all original
central fillings and their actual cap-port restriction. The complete
exit supplies both fan restrictions from the continuous four-step and
adjacent-three-step exclusions proved on the same original cover. -/
namespace DiskCovering.N23.Lower.Residual.R2
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open scoped Classical
noncomputable section

theorem single_cap_excludes_of_small_separated_fans (D : StrictVoronoiCover)
    (hB : D.B=15) (hc : D.capCount=1)
    (hsmall : ∀ i : Fin D.centralBoundary.size,D.fanLength i≤3)
    (hsep : ∀ i : Fin D.centralBoundary.size,
      D.fanLength i+D.fanLength (finRotate D.centralBoundary.size i)≤5) : False := by
  obtain ⟨P⟩:=D.b15_ear_exists hB hc
  obtain ⟨F⟩:=single_cap_frame_exists P
  have hb (i : Fin 7) : 1≤F.fan i ∧ F.fan i≤3 := ⟨F.fan_positive i,hsmall (F.rimIndex i)⟩
  have hs (i : Fin 7) : F.fan i+F.fan (finRotate 7 i)≤5 := by
    change D.fanLength (F.rimIndex i)+D.fanLength (F.rimIndex (finRotate 7 i))≤5
    simpa only [F.rimIndex_next] using hsep (F.rimIndex i)
  obtain ⟨rev,s,hs,hm⟩:=SingleCapModel.classification F.fan F.rootMask
    F.fan_zero F.fan_sum hb hs F.central_cases
  rcases List.mem_append.mp hs with ha | hb
  · exact Certificates.AreaCertificate.excludes_of_certified
      (Certificates.Certified.AreaCertificate.Catalog.SeparatedFans.certified_of_mem s ha)
      D.radius_nonneg D.rho_lt.le (F.sourceGeometry hm)

  · exact Certificates.AreaCertificate.excludes_of_certified
      (Certificates.Certified.AreaCertificate.Catalog.OneLongFan.certified_of_mem s hb)
      D.radius_nonneg D.rho_lt.le (F.sourceGeometry hm)

theorem single_unit_cap_excludes (D : StrictVoronoiCover)
    (hB : D.B=15) (hc : D.capCount=1) : False := by
  obtain ⟨P⟩:=D.b15_ear_exists hB hc
  exact single_cap_excludes_of_small_separated_fans D hB hc
    (single_cap_fans_le_three P) (single_cap_adjacent_sum_le_five P)

end
end DiskCovering.N23.Lower.Residual.R2
