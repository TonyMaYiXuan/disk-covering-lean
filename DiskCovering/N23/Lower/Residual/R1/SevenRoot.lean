module

public import DiskCovering.N23.Lower.Residual.R1.UncappedGeometry
public import DiskCovering.N23.Lower.Residual.R1.TwoUnitEarCatalogue
public import DiskCovering.N23.Lower.Residual.R1.SevenThreeStepCatalogue
public import DiskCovering.N23.Lower.Residual.R1.RepeatedRim
public import DiskCovering.N23.Lower.Residual.R1.SevenTwoLong
public import DiskCovering.N23.Lower.Classification.SharedNormalPairPhase
public import DiskCovering.N23.Lower.Certificates.Certified.TwoUnitEar
public import DiskCovering.N23.Lower.Certificates.Certified.SevenThreeStep
public import DiskCovering.N23.Lower.Certificates.Sound

@[expose] public section

/-! Actual positive seven-root parents of the fixed short-fan and
one-three-step area comparisons. The nonneighbor count and the ear's
three-fan constraint are proved from the original strict cover. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenRoot

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open Classification.StrictVoronoiCover.OriginEarStar
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

theorem zero_has_nonneighbor_neighbor (hd : D.rootDegree = 7)
    (i : Fin 8) (hi : P.fan i = 0) :
    P.rootMask ((finRotate 8).symm i) = false ∨
      P.rootMask (finRotate 8 i) = false := by
  by_contra hnot
  have hm : P.rootMask i = true := by
    cases hv : P.rootMask i
    · have h := P.nonneighbor_fan_positive i hv
      omega
    · rfl
  have hp : P.rootMask ((finRotate 8).symm i) = true := by
    cases hv : P.rootMask ((finRotate 8).symm i)
    · exact (hnot (Or.inl hv)).elim
    · rfl
  have hn : P.rootMask (finRotate 8 i) = true := by
    cases hv : P.rootMask (finRotate 8 i)
    · exact (hnot (Or.inr hv)).elim
    · rfl
  apply r1_seven_zero_three_roots_excludes D D.chosenOriginStar
    P.boundary P.shell_card P.deep P.outside hd (P.rimIndex i) hi
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep, P.rimIndex_symm]
    exact (P.rootMask_true _).mp hp
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep]
    exact (P.rootMask_true _).mp hm
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep, P.rimIndex_next]
    exact (P.rootMask_true _).mp hn

include P in
theorem repeated_excludes (hd : D.rootDegree = 7)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i = 0) : False := by
  let j := Fin.cast P.rim i
  have hj : P.rimIndex j = i := by
    apply Fin.ext
    rfl
  have hz : P.fan j = 0 := by
    change D.fanLength (P.rimIndex j) = 0
    rwa [hj]
  exact DiskCovering.N23.Lower.Residual.R1.RepeatedRim.excludes P (Or.inr hd) j hz (zero_has_nonneighbor_neighbor P hd)

include P in
theorem positive (hd : D.rootDegree = 7) : ∀ i, 0 < D.fanLength i := by
  intro i
  by_contra hi
  exact repeated_excludes P hd i (by omega)

include P in
theorem positive_short_excludes (hd : D.rootDegree = 7)
    (hpos : ∀ i, 0 < D.fanLength i) (hshort : ∀ i, D.fanLength i ≤ 2) : False := by
  have hc : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 1 := by
    have h : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask + D.rootDegree = 8 :=
      P.rootMask_false_card_add
    rw [hd] at h
    exact Nat.add_right_cancel (h.trans (by decide : 8 = 1 + 7))
  have hmodel : DiskCovering.N23.Lower.Residual.R1.TwoUnitEarCatalogue.Admissible P.fan P.rootMask := by
    refine ⟨P.fan_sum, ?_, hc⟩
    intro i
    exact ⟨hpos (P.rimIndex i), hshort (P.rimIndex i)⟩
  obtain ⟨a, s, hs, hm⟩ := DiskCovering.N23.Lower.Residual.R1.TwoUnitEarCatalogue.classification P.fan P.rootMask hmodel
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.TwoUnitEar.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

private theorem card_filter_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ) (v : ℕ) :
    ((Finset.univ : Finset (Fin a)).filter (fun i => f (Fin.cast h i) = v)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun i => f i = v)).card := by
  subst b
  rfl

include P in
theorem positive_one_long_excludes (hd : D.rootDegree = 7)
    (hpos : ∀ i, 0 < D.fanLength i)
    (hthree : ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i => D.fanLength i = 3)).card = 1) : False := by
  have hc : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask = 1 := by
    have h : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.falseCount P.rootMask + D.rootDegree = 8 :=
      P.rootMask_false_card_add
    rw [hd] at h
    omega
  have ht : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.threeCount P.fan = 1 := by
    change ((Finset.univ : Finset (Fin 8)).filter
      (fun i => D.fanLength (Fin.cast P.rim.symm i) = 3)).card = 1
    rw [card_filter_cast]
    exact hthree
  have hmodel : DiskCovering.N23.Lower.Residual.R1.SevenThreeStepCatalogue.Admissible P.fan P.rootMask := by
    refine ⟨P.fan_sum, ?_, ht, hc, P.nonneighbor_three_fans⟩
    intro i
    exact ⟨hpos (P.rimIndex i), P.fan_le_three i⟩
  obtain ⟨a, s, hs, hm⟩ := DiskCovering.N23.Lower.Residual.R1.SevenThreeStepCatalogue.classification P.fan P.rootMask hmodel
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.SevenThreeStep.certified_of_mem s hs)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hm)

include P in
theorem excludes (hd : D.rootDegree = 7) : False := by
  have hpos := positive P hd
  let long : Finset (Fin D.centralBoundary.size) :=
    Finset.univ.filter (fun i => D.fanLength i=3)
  by_cases hzero : long.card=0
  · apply positive_short_excludes P hd hpos
    intro i
    obtain ⟨j,hj⟩ := P.rimIndex_surjective i
    have hu := P.fan_le_three j
    change D.fanLength (P.rimIndex j)≤3 at hu
    rw [hj] at hu
    have hn : D.fanLength i≠3 := by
      intro he
      have hm : i∈long := Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩
      have hc := Finset.card_pos.mpr (show long.Nonempty from ⟨i,hm⟩)
      omega
    omega
  by_cases hone : long.card=1
  · exact positive_one_long_excludes P hd hpos hone
  have htwo : 1<long.card := by omega
  obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp htwo
  exact DiskCovering.N23.Lower.Residual.R1.SevenTwoLong.excludes P hd hpos i j hne
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N23.Lower.Residual.R1.SevenRoot
