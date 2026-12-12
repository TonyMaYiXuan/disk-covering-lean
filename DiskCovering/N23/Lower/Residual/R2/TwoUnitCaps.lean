module

public import DiskCovering.N23.Lower.Residual.R2.TwoCapActual
public import DiskCovering.N23.Lower.Certificates.Certified.TwoUnitCaps
public import DiskCovering.N23.Lower.Certificates.AngularActual
public import DiskCovering.N23.Lower.Certificates.Sound
public import DiskCovering.N23.Lower.Certificates.AngularSound

@[expose] public section

/-! The full two-cap exclusion. The actual collar is first normalized by
its two original short ears. The exhaustive five-entry fan gate then
selects one of the twelve area rows or two oriented DBM rows, and the
same original-cover incidence binding supplies every rod and anchor. -/
namespace DiskCovering.N23.Lower.Residual.R2
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open scoped Classical
noncomputable section

theorem two_unit_caps_excludes (D : StrictVoronoiCover)
    (hB : D.B=15) (hc : D.capCount=2) : False := by
  obtain ⟨P⟩:=two_cap_boundary_exists D hB hc
  obtain ⟨rev,s,hs,hm⟩:=TwoCapModel.classification P.fan P.fan_zero P.fan_one
    P.fan_sum P.fan_bounds P.fan_adjacent
  rcases List.mem_append.mp hs with ha | hd
  · exact Certificates.AreaCertificate.excludes_of_certified
      (Certificates.Certified.AreaCertificate.Catalog.TwoUnitCaps.certified_of_mem s ha)
      D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)
  · exact Certificates.AreaCertificate.Angular.excludes_of_certified
      (Certificates.AreaCertificate.Angular.Catalog.certified_of_mem s hd)
      D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

end
end DiskCovering.N23.Lower.Residual.R2
