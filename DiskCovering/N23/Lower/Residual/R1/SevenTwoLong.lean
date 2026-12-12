module

public import DiskCovering.N23.Lower.Residual.R1.SevenFanGeometry
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongBudget

@[expose] public section

/-! Complete exclusion of two actual positive three-step fans at degree
seven. One is an N fan; the other has its actual N/M/T role relative to
the unique original short ear. Every numerical certificate is applied
only after those roles and the original owner resources are produced. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenTwoLong

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Residual.R1.TwoFanSelection DiskCovering.N23.Lower.Residual.R1.SevenFanTypes DiskCovering.N23.Lower.Residual.R1.SevenFanGeometry
open DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

theorem outside_price (c : StarCharge (D:=D)) :
    net P c+((outerPrice : ℝ)+(arcPrice : ℝ))*arc P c ≤
      DiskCovering.N23.Lower.Geometry.SevenTwoLongBudget.outsideCost (normalFlag c) := by
  cases c with
  | inl f =>
    exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice.outside_normal (D.physical_arc _)
      (edgePhase_mem D D.chosenOriginStar f.val) (normal_capacity D D.chosenOriginStar f)
  | inr p =>
    exact DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice.outside_port (D.physical_arc _)
      (edgePhase_mem D D.chosenOriginStar p.1.val) (original_port_phase P p.1 p.2)

include P in
theorem ordered_excludes (hd : D.rootDegree=7) (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (hunique : ∀ g : PatchFace D D.chosenOriginStar,g=f)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) (hN : DiskCovering.N23.Lower.Residual.R1.SevenFanTypes.kind f i=.N) : False := by
  let k := DiskCovering.N23.Lower.Residual.R1.SevenFanTypes.kind f j
  obtain ⟨di,hdi,hdiKind,hdiLimit,hdiBand⟩ :=
    DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice.band_exists .N (radius_mem (D:=D) i)
  obtain ⟨dj,hdj,hdjKind,hdjLimit,hdjBand⟩ :=
    DiskCovering.N23.Lower.Geometry.SevenTwoLongPrice.band_exists k (radius_mem (D:=D) j)
  have hpricei := (group_bound P hdi hpos f hunique i hi (hdiKind.trans hN.symm) hdiBand).trans hdiLimit
  have hpricej := (group_bound P hdj hpos f hunique j hj hdjKind hdjBand).trans hdjLimit
  apply DiskCovering.N23.Lower.Geometry.SevenTwoLongBudget.excludes (group P i) (group P j)
    (groups_disjoint P hpos i j hne hi hj) normalFlag k P.full_charge
    (group_card P hpos i) (group_card P hpos j) (normal_count P hd)
    (by rw [group_normal_count P hpos f hunique i,hN]; rfl)
    (group_normal_count P hpos f hunique j)
    (arc P) (net P) (D.threeFanArc P.outside i) (D.threeFanArc P.outside j)
  · exact demand P
  · exact all_arc_resource P hpos
  · exact fan_resource P hpos i j hne hi hj
  · exact hpricei
  · exact hpricej
  · intro c _hc
    exact outside_price P c

include P in
theorem excludes (hd : D.rootDegree=7) (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) : False := by
  obtain ⟨f,hunique⟩ := unique_patch P hd
  rcases one_normal_fan P hpos f i j hne hi hj with hN | hN
  · exact ordered_excludes P hd hpos f hunique i j hne hi hj hN
  · exact ordered_excludes P hd hpos f hunique j i hne.symm hj hi hN

end
end DiskCovering.N23.Lower.Residual.R1.SevenTwoLong
