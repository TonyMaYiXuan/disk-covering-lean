module

public import DiskCovering.N23.Lower.Residual.R1.SharedCapEndActual
public import DiskCovering.N23.Lower.Certificates.Certified.SharedCapEnd
public import DiskCovering.N23.Lower.Certificates.Sound
public import DiskCovering.N23.Lower.Classification.R1CapCollision

@[expose] public section

/-! A genuine zero fan adjoining the original unit cap base is excluded
by the seventeen supplied area certificates. The last theorem derives
this adjacency from the repeated owner's being a true cap endpoint. -/
namespace DiskCovering.N23.Lower.Residual.R1.SharedCapEnd

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical
noncomputable section
variable {D : StrictVoronoiCover} {E : D.B14Ear}

theorem excludes_frame (F : SharedCapEndFrame E)
    (hz : F.fan 1 = 0 ∨ F.fan 7 = 0) : False := by
  have hsource : ∃ rev : Bool, ∃ s ∈ Certificates.Catalog.AreaCertificate.SharedCapEnd.sources,
      DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.Matching F.fan rev s := by
    rcases hz with hz | hz
    · exact DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.classification F.fan false F.fan_zero hz
        (F.positive_except 1 hz) F.fan_sum F.capMeet
    · exact DiskCovering.N23.Lower.Residual.R1.SharedCapEndModel.classification F.fan true F.fan_zero hz
        (F.positive_except 7 hz) F.fan_sum F.capMeet
  obtain ⟨rev,s,hs,hm⟩ := hsource
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.SharedCapEnd.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (F.sourceGeometry hm)

theorem excludes_adjacent (F : SharedCapEndFrame E)
    (hz : D.fanLength (finRotate D.centralBoundary.size F.base) = 0 ∨
      D.fanLength (previous D.centralBoundary F.base) = 0) : False := by
  apply excludes_frame F
  have hn := F.rimIndex_next 0
  have hp := F.rimIndex_previous 0
  rw [F.rimIndex_zero] at hn hp
  change finRotate D.centralBoundary.size F.base = F.rimIndex 1 at hn
  change previous D.centralBoundary F.base = F.rimIndex 7 at hp
  rcases hz with hz | hz
  · exact Or.inl (by change D.fanLength (F.rimIndex 1)=0; rwa [←hn])
  · exact Or.inr (by change D.fanLength (F.rimIndex 7)=0; rwa [←hp])

theorem base_supports (F : SharedCapEndFrame E) :
    D.supportOwner (previous D.centralBoundary F.base) = E.index 0 ∧
      D.supportOwner F.base = E.index 2 := by
  have hlast : E.fanOwner F.outside F.base (Fin.last (D.fanLength F.base)) = 1 := by
    rw [E.fanOwner_iterate,Fin.val_last,F.first,F.unit]
    rfl
  have h₀ := E.original_fanOwner F.outside F.base 0
  have h₁ := E.original_fanOwner F.outside F.base (Fin.last (D.fanLength F.base))
  rw [F.first,D.fanOwner_first] at h₀
  rw [hlast,D.fanOwner_last] at h₁
  exact ⟨h₀,h₁⟩

theorem shared_endpoint_adjacent (F : SharedCapEndFrame E)
    (z : Fin D.centralBoundary.size) (hz : D.fanLength z = 0)
    (he : D.supportOwner z = E.index 0 ∨ D.supportOwner z = E.index 2) :
    z = previous D.centralBoundary F.base ∨ z = finRotate D.centralBoundary.size F.base := by
  have hb := base_supports F
  have hzbase : z ≠ F.base := by intro h;rw [h,F.unit] at hz;omega
  have hzrep := (D.fan_zero_iff_support_repeat F.outside z).mp hz
  rcases he with he | he
  · have hne : previous D.centralBoundary F.base ≠ previous D.centralBoundary z := by
      intro h
      have hh := congrArg (finRotate D.centralBoundary.size) h
      rw [next_previous,next_previous] at hh
      exact hzbase hh.symm
    have howner : D.supportOwner (previous D.centralBoundary F.base) =
        D.supportOwner (previous D.centralBoundary z) := hb.1.trans (he.symm.trans hzrep.symm)
    rcases Classification.StrictVoronoiCover.OriginEarStar.support_collision_zero_b14 D E.boundary F.outside hne howner with h | h
    · have hh := h.1
      rw [next_previous,F.unit] at hh
      omega
    · exact Or.inl (by simpa only [next_previous] using h.2.symm)
  · rcases Classification.StrictVoronoiCover.OriginEarStar.support_collision_zero_b14 D E.boundary F.outside
      hzbase.symm (hb.2.trans he.symm) with h | h
    · exact Or.inr h.2
    · exact (D.no_adjacent_zero_fans F.outside z hz h.1).elim

theorem excludes_shared_endpoint (F : SharedCapEndFrame E)
    (z : Fin D.centralBoundary.size) (hz : D.fanLength z = 0)
    (he : D.supportOwner z = E.index 0 ∨ D.supportOwner z = E.index 2) : False := by
  apply excludes_adjacent F
  rcases shared_endpoint_adjacent F z hz he with h | h
  · exact Or.inr (h ▸ hz)
  · exact Or.inl (h ▸ hz)

end
end DiskCovering.N23.Lower.Residual.R1.SharedCapEnd
