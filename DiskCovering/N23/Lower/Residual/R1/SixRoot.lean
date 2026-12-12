module

public import DiskCovering.N23.Lower.Residual.R1.UncappedGeometry
public import DiskCovering.N23.Lower.Residual.R1.SixRootShortCatalogue
public import DiskCovering.N23.Lower.Residual.R1.TwoEarsLongCatalogue
public import DiskCovering.N23.Lower.Residual.R1.RepeatedRim
public import DiskCovering.N23.Lower.Residual.R1.SixTwoLong
public import DiskCovering.N23.Lower.Certificates.Certified.SixRootShort
public import DiskCovering.N23.Lower.Certificates.LocalCertified.TwoEarsLong
public import DiskCovering.N23.Lower.Certificates.Sound

@[expose] public section

/-! The two original nonneighbors determine the two shallow ears. This
module realizes the common-face certificates without choosing a replacement
central triangulation or assuming independent physical face coordinates. -/
namespace DiskCovering.N23.Lower.Residual.R1.SixRoot

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

private theorem short_excludes_of_zero_near_ear (hd : D.rootDegree = 6)
    (hshort : ∀ i, D.fanLength i ≤ 2)
    (hzero : ∀ i : Fin 8, P.fan i = 0 →
      P.rootMask ((finRotate 8).symm i) = false ∨
      P.rootMask (finRotate 8 i) = false) : False := by
  have hc : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 2 := by
    have h : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask + D.rootDegree = 8 :=
      P.rootMask_false_card_add
    rw [hd] at h
    omega
  have hmodel : DiskCovering.N23.Lower.Residual.R1.SixRootShortCatalogue.Admissible P.fan P.rootMask := by
    exact ⟨P.fan_sum, fun i => hshort (P.rimIndex i), hc,
      P.rootMask_isolated, P.nonneighbor_fan_positive, hzero⟩
  obtain ⟨a, s, hs, hm⟩ := DiskCovering.N23.Lower.Residual.R1.SixRootShortCatalogue.classification P.fan P.rootMask hmodel
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.SixRootShort.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

include P in
theorem short_excludes (hd : D.rootDegree = 6)
    (hshort : ∀ i, D.fanLength i ≤ 2) : False :=
  short_excludes_of_zero_near_ear P hd hshort
    (P.zero_has_nonneighbor_neighbor hd.le)

include P in
theorem positive_short_excludes (hd : D.rootDegree = 6)
    (_hpos : ∀ i, 0 < D.fanLength i) (hshort : ∀ i, D.fanLength i ≤ 2) : False := by
  exact short_excludes P hd hshort

private theorem card_filter_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ) (v : ℕ) :
    ((Finset.univ : Finset (Fin a)).filter (fun i => f (Fin.cast h i) = v)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun i => f i = v)).card := by
  subst b
  rfl

include P in
theorem one_long_excludes (hd : D.rootDegree = 6)
    (hthree : ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i => D.fanLength i = 3)).card = 1) : False := by
  have hpos := DiskCovering.N23.Lower.Residual.R1.RepeatedRim.six_positive P hd
  have hc : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 2 := by
    have h : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask + D.rootDegree = 8 :=
      P.rootMask_false_card_add
    rw [hd] at h
    omega
  have ht : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.threeCount P.fan = 1 := by
    change ((Finset.univ : Finset (Fin 8)).filter
      (fun i => D.fanLength (Fin.cast P.rim.symm i) = 3)).card = 1
    rw [card_filter_cast]
    exact hthree
  have hmodel : DiskCovering.N23.Lower.Residual.R1.TwoEarsLongCatalogue.Admissible P.fan P.rootMask := by
    refine ⟨P.fan_sum, ?_, ht, hc, P.rootMask_isolated, P.nonneighbor_three_fans⟩
    intro i
    exact ⟨hpos (P.rimIndex i), P.fan_le_three i⟩
  obtain ⟨a, s, hs, hm⟩ := DiskCovering.N23.Lower.Residual.R1.TwoEarsLongCatalogue.classification P.fan P.rootMask hmodel
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.LocalCertified.AreaCertificate.Catalog.TwoEarsLong.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

include P in
theorem repeated_excludes (hd : D.rootDegree = 6)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 0) : False := by
  let j := Fin.cast P.rim i
  have hj : P.rimIndex j = i := by
    apply Fin.ext
    rfl
  apply DiskCovering.N23.Lower.Residual.R1.RepeatedRim.six_excludes P hd j
  change D.fanLength (P.rimIndex j) = 0
  rwa [hj]

/- Every actual fan is at most three. The finite split below only counts
the actual three-step fans; all scalar bounds and certificates are already
proved in their separate light-to-heavy branches. -/
include P in
theorem excludes (hd : D.rootDegree = 6) : False := by
  let long : Finset (Fin D.centralBoundary.size) :=
    Finset.univ.filter (fun i => D.fanLength i = 3)
  by_cases hzero : long.card = 0
  · apply short_excludes P hd
    intro i
    obtain ⟨j, hj⟩ := P.rimIndex_surjective i
    have hu := P.fan_le_three j
    change D.fanLength (P.rimIndex j) ≤ 3 at hu
    rw [hj] at hu
    have hn : D.fanLength i ≠ 3 := by
      intro he
      have hm : i ∈ long := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
      have hc := Finset.card_pos.mpr (show long.Nonempty from ⟨i, hm⟩)
      omega
    omega
  by_cases hone : long.card = 1
  · exact one_long_excludes P hd hone
  have htwo : 1 < long.card := by omega
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp htwo
  exact DiskCovering.N23.Lower.Residual.R1.SixTwoLong.excludes P hd (DiskCovering.N23.Lower.Residual.R1.RepeatedRim.six_positive P hd) i j hne
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N23.Lower.Residual.R1.SixRoot
