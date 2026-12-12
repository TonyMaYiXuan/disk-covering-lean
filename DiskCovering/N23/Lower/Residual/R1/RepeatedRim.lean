module

public import DiskCovering.N23.Lower.Residual.R1.RepeatedFanGeometry
public import DiskCovering.N23.Lower.Residual.R1.RepeatedRimCatalogue
public import DiskCovering.N23.Lower.Certificates.LocalCertified.RepeatedRim
public import DiskCovering.N23.Lower.Certificates.Sound

@[expose] public section

/-! The fixed local price law applies to the actual repeated fan word.
The unique zero, the four-owner windows, the isolated ears and every face
in the transported source are inherited from the same strict cover. -/
namespace DiskCovering.N23.Lower.Residual.R1.RepeatedRim

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

theorem excludes (hd : D.rootDegree = 6 ∨ D.rootDegree = 7)
    (z : Fin 8) (hz : P.fan z = 0)
    (hzero : ∀ i : Fin 8, P.fan i = 0 →
      P.rootMask ((finRotate 8).symm i) = false ∨
        P.rootMask (finRotate 8 i) = false) : False := by
  have hc : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 1 ∨
      DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 2 := by
    have h : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask + D.rootDegree = 8 :=
      P.rootMask_false_card_add
    rcases hd with hd | hd <;> rw [hd] at h <;> omega
  have hthree := P.repeated_three_count z hz
  have hmodel : DiskCovering.N23.Lower.Residual.R1.RepeatedRimCatalogue.Admissible P.fan P.rootMask := by
    refine ⟨P.fan_sum, P.fan_le_three, hc, P.rootMask_isolated,
      P.nonneighbor_fan_positive, P.zero_count_eq_one z hz, hzero,
      P.adjacent_fan_le_five, hthree.1, ?_, P.nonneighbor_three_fans⟩
    intro hthree i hi
    exact (P.repeated_three_count i hi).2 hthree
  obtain ⟨a, s, hs, hm⟩ :=
    DiskCovering.N23.Lower.Residual.R1.RepeatedRimCatalogue.classification P.fan P.rootMask hmodel
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.LocalCertified.AreaCertificate.Catalog.RepeatedRim.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

theorem six_excludes (hd : D.rootDegree = 6) (z : Fin 8) (hz : P.fan z = 0) :
    False :=
  excludes P (Or.inl hd) z hz (P.zero_has_nonneighbor_neighbor hd.le)

include P in
theorem six_positive (hd : D.rootDegree = 6) : ∀ i, 0 < D.fanLength i := by
  intro i
  by_contra hi
  let j := Fin.cast P.rim i
  have hj : P.rimIndex j = i := by
    apply Fin.ext
    rfl
  have hz : P.fan j = 0 := by
    change D.fanLength (P.rimIndex j) = 0
    rw [hj]
    omega
  exact six_excludes P hd j hz

end
end DiskCovering.N23.Lower.Residual.R1.RepeatedRim
