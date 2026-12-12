module

public import DiskCovering.N23.Lower.Residual.R1.UncappedSource
public import DiskCovering.N23.Lower.Residual.R1.EightWheelCatalogue
public import DiskCovering.N23.Lower.Classification.R1TwoThreeFanExclusion
public import DiskCovering.N23.Lower.Certificates.Certified.EightWheel
public import DiskCovering.N23.Lower.Certificates.Sound
public import DiskCovering.N23.Lower.Residual.R1.EightWheelFlanking
public import DiskCovering.N23.Lower.Residual.R1.ZeroWheelCatalogue
public import DiskCovering.N23.Lower.Certificates.Certified.ZeroWheel

@[expose] public section

/-! The full eight-wheel is excluded at its original physical parent.
Positive words use the 23 fixed sources. A true zero fan uses the signed
fan-switch proof first, leaving exactly the seven fixed repeated sources.
Both realizations retain every original center and face-witness label. -/
namespace DiskCovering.N23.Lower.Residual.R1.EightWheel

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

private theorem card_filter_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ) (v : ℕ) :
    ((Finset.univ : Finset (Fin a)).filter (fun i => f (Fin.cast h i) = v)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun i => f i = v)).card := by
  subst b
  rfl

theorem positive_excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (hd : D.rootDegree = 8)
    (hpos : ∀ i, 0 < D.fanLength i) : False := by
  let P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D :=
    ⟨hB, D.centralBoundary_size.trans hs, hz, hq, hc⟩
  have hthree := D.r1_positive_eight_wheel_at_most_one_three_fan
    S hB hs hz hq hc hd hpos
  have hadmissible : DiskCovering.N23.Lower.Residual.R1.EightWheelCatalogue.Admissible P.fan := by
    refine ⟨P.fan_sum, ?_, ?_⟩
    · intro i
      have hlow := hpos (P.rimIndex i)
      have hhigh := D.fanLength_bound hq (P.rimIndex i)
      rw [hB] at hhigh
      exact ⟨hlow, by simpa only [UncappedSource.Data.fan,Nat.reduceSub] using hhigh⟩
    · change ((Finset.univ : Finset (Fin 8)).filter
        (fun i => D.fanLength (Fin.cast P.rim.symm i) = 3)).card ≤ 1
      rw [card_filter_cast]
      exact hthree
  obtain ⟨a, s, hsources, hmatch⟩ :=
    DiskCovering.N23.Lower.Residual.R1.EightWheelCatalogue.classification P.fan hadmissible
  have hactual : DiskCovering.N23.Lower.Residual.R1.UncappedModel.Matching P.fan P.rootMask a s := by
    rw [P.rootMask_eq_true hd]
    exact hmatch
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.EightWheel.certified_of_mem s hsources)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hactual)

theorem repeated_excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (hd : D.rootDegree = 8)
    (z : Fin D.centralBoundary.size) (hzero : D.fanLength z = 0) : False := by
  let P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D := ⟨hB,D.centralBoundary_size.trans hs,hz,hq,hc⟩
  obtain ⟨z,rfl⟩ := P.rimIndex_surjective z
  have hthree : DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.threeCount P.fan ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases P.eight_wheel_three_fan_adjacent S hd z i hzero hi' with hi | hi
    · rcases P.eight_wheel_three_fan_adjacent S hd z j hzero hj' with hj | hj
      · exact hi.trans hj.symm
      · exact (P.eight_wheel_flanking_three_excludes S hd z hzero
          (hi ▸ hi') (hj ▸ hj')).elim
    · rcases P.eight_wheel_three_fan_adjacent S hd z j hzero hj' with hj | hj
      · exact (P.eight_wheel_flanking_three_excludes S hd z hzero
          (hj ▸ hj') (hi ▸ hi')).elim
      · exact hi.trans hj.symm
  have hadmissible : DiskCovering.N23.Lower.Residual.R1.ZeroWheelCatalogue.Admissible P.fan := by
    refine ⟨P.fan_sum,P.fan_le_three,P.zero_count_eq_one z hzero,hthree,?_⟩
    intro i hi
    have hz : P.fan z = 0 := hzero
    rcases P.eight_wheel_three_fan_adjacent S hd z i hzero hi with rfl | rfl
    · right
      simpa only [Equiv.apply_symm_apply] using hz
    · left
      simpa only [Equiv.symm_apply_apply] using hz
  obtain ⟨a,s,hsource,hmatch⟩ := DiskCovering.N23.Lower.Residual.R1.ZeroWheelCatalogue.classification P.fan hadmissible
  have hactual : DiskCovering.N23.Lower.Residual.R1.UncappedModel.Matching P.fan P.rootMask a s := by
    rw [P.rootMask_eq_true hd]
    exact hmatch
  exact Certificates.AreaCertificate.excludes_of_certified
    (Certificates.Certified.AreaCertificate.Catalog.ZeroWheel.certified_of_mem s hsource)
    D.radius_nonneg D.rho_lt.le (P.sourceGeometry hactual)

theorem excludes (D : StrictVoronoiCover) (S : OriginStar D)
    (hB : D.B = 14) (hs : D.centralShell.card = 8)
    (hz : D.centralDeep.card = 1) (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (hd : D.rootDegree = 8) : False := by
  by_cases hpos : ∀ i,0 < D.fanLength i
  · exact positive_excludes D S hB hs hz hq hc hd hpos
  · push Not at hpos
    obtain ⟨z,hz₀⟩ := hpos
    exact repeated_excludes D S hB hs hz hq hc hd z (Nat.eq_zero_of_le_zero hz₀)

end
end DiskCovering.N23.Lower.Residual.R1.EightWheel
