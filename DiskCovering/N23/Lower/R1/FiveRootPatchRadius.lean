module

public import DiskCovering.N23.Lower.R1.FiveRootPatchBudget
public import DiskCovering.N23.Lower.R1.FiveRootPatchPrice

@[expose] public section

/-! Both radial restrictions are consequences of the original five
faces and the unique original repeated owner, with the supplied fixed
supporting planes. They are not additional residual premises. -/

namespace DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair

open SupportCapacity SupportCapacityGeometry
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} {hz : ShellNeighbors D S}
variable (P : SharedPatchPair D S hz)

theorem shallow_lt_three_halves
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) : P.shallowRadius < 3/2 := by
  by_contra hn
  have hshort := r1_all_patches_short D S hB hs hd hq
  have hgeom := P.coarse_bound (hshort P.left) (hshort P.right)
    (by norm_num : (1 : ℝ) < 3/2) (by norm_num : (3/2 : ℝ) ≤ 17/8) (le_of_not_gt hn)
  have hprice := R1.FiveRootPatchShallowPrice.pair_price
    P.physical_arc P.physical_left P.physical_right
  have hdemand := P.priced_demand hB hs hd hq hm
    (by norm_num [R1.FiveRootPatchShallowData.price] :
      (0 : ℝ) ≤ (R1.FiveRootPatchShallowData.price : ℝ))
    (fun a ha => R1.FiveRootPatchShallowPrice.normal_price ha)
    (fun a ha => R1.FiveRootPatchShallowPrice.port_price ha)
  have hnumeric := R1.FiveRootPatchShallowPrice.numerical_budget
  nlinarith only [hgeom,hprice,hdemand,hnumeric]

theorem shallow_lt_radial_sub
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) :
    P.shallowRadius < radialT U P.arc-7/4 := by
  by_contra hn
  have hshort := r1_all_patches_short D S hB hs hd hq
  have hT := Geometry.EarCurvature.closed_radial P.physical_arc
  have hσ : 1 < radialT U P.arc-7/4 := by linarith only [hT.2.2.1]
  have hσup : radialT U P.arc-7/4 ≤ 17/8 := by linarith only [hT.2.1]
  have hgeom := P.coarse_bound (hshort P.left) (hshort P.right) hσ hσup (le_of_not_gt hn)
  have hprice := R1.FiveRootPatchSeparatedPrice.pair_price
    P.physical_arc P.physical_left P.physical_right
  have hdemand := P.priced_demand hB hs hd hq hm
    (by norm_num [R1.FiveRootPatchSeparatedData.price] :
      (0 : ℝ) ≤ (R1.FiveRootPatchSeparatedData.price : ℝ))
    (fun a ha => R1.FiveRootPatchSeparatedPrice.normal_price ha)
    (fun a ha => R1.FiveRootPatchSeparatedPrice.port_price ha)
  have hnumeric := R1.FiveRootPatchSeparatedPrice.numerical_budget
  nlinarith only [hgeom,hprice,hdemand,hnumeric]

theorem owner_separation
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) :
    (7/4)*U < edgeLength P.outer P.point := by
  have hnear := length_lower_of_near P.owner_radius
    (le_refl (length (vsub P.outer P.point)))
  have hrad := P.shallow_lt_radial_sub hB hs hd hq hm
  have hlen := (div_lt_iff₀ U_pos).mp hrad
  change U*radialT U P.arc-edgeLength P.outer P.point ≤ length P.point at hnear
  nlinarith only [hnear,hlen]

end
end DiskCovering.N23.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair
