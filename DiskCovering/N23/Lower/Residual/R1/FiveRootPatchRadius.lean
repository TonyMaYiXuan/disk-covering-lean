module

public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchBudget
public import DiskCovering.N23.Lower.Residual.R1.FiveRootPatchPrice

@[expose] public section

/-! Both radial restrictions are consequences of the original five
faces and the unique original repeated owner, with the supplied fixed
supporting planes. They are not additional residual premises. -/

namespace DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar (SharedPatchPair ShellNeighbors priced_demand r1_all_patches_short)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair (arc coarse_bound left outer owner_radius physical_left physical_right point right shallowRadius)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (OriginStar centralDeep centralShell outsideCentral rootDegree)
open Root (U U_pos)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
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
  have hprice := DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowPrice.pair_price
    P.physical_arc P.physical_left P.physical_right
  have hdemand := (priced_demand P) hB hs hd hq hm
    (by norm_num [DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowData.price] :
      (0 : ℝ) ≤ (DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowData.price : ℝ))
    (fun a ha => DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowPrice.normal_price ha)
    (fun a ha => DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowPrice.port_price ha)
  have hnumeric := DiskCovering.N23.Lower.Residual.R1.FiveRootPatchShallowPrice.numerical_budget
  nlinarith only [hgeom,hprice,hdemand,hnumeric]

theorem shallow_lt_radial_sub
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) :
    P.shallowRadius < radialT U P.arc-7/4 := by
  by_contra hn
  have hshort := r1_all_patches_short D S hB hs hd hq
  have hT := DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial P.physical_arc
  have hσ : 1 < radialT U P.arc-7/4 := by linarith only [hT.2.2.1]
  have hσup : radialT U P.arc-7/4 ≤ 17/8 := by linarith only [hT.2.1]
  have hgeom := P.coarse_bound (hshort P.left) (hshort P.right) hσ hσup (le_of_not_gt hn)
  have hprice := DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedPrice.pair_price
    P.physical_arc P.physical_left P.physical_right
  have hdemand := (priced_demand P) hB hs hd hq hm
    (by norm_num [DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData.price] :
      (0 : ℝ) ≤ (DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedData.price : ℝ))
    (fun a ha => DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedPrice.normal_price ha)
    (fun a ha => DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedPrice.port_price ha)
  have hnumeric := DiskCovering.N23.Lower.Residual.R1.FiveRootPatchSeparatedPrice.numerical_budget
  nlinarith only [hgeom,hprice,hdemand,hnumeric]

theorem owner_separation
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5) :
    (7/4)*U < edgeLength P.outer P.point := by
  have hnear := length_lower_of_near P.owner_radius
    (le_refl (length (vsub P.outer P.point)))
  have hrad := (shallow_lt_radial_sub P) hB hs hd hq hm
  have hlen := (div_lt_iff₀ U_pos).mp hrad
  change U*radialT U P.arc-edgeLength P.outer P.point ≤ length P.point at hnear
  nlinarith only [hnear,hlen]

end
end DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair
