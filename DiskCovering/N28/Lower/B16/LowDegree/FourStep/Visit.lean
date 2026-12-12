module

public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Geometry
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialChain

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.FourStep
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral DiskCovering.N28.Lower.Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open OwnerCaps.RadialChain Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}

theorem visit_eq (h16 : C.count=16) (a : Fin C.count) (i : Fin 16) : visit a i.val=rotate h16 a i := by
  induction i using Fin.induction with
  | zero => exact (rotate_zero h16 a).symm
  | succ i ih =>
    rw [Fin.val_succ,visit_succ,show i.val=i.castSucc.val from rfl,ih,rotated_next]
    congr 1
    apply Fin.ext
    change (i.val+1)%16=i.val+1
    exact Nat.mod_eq_of_lt (by omega)

theorem turn_all16 (hn : NormalizedCover d upperRadius) (h16 : C.count=16) (a : Fin C.count) :
    turn a 16=2*Real.pi := by
  unfold turn
  rw [←Fin.sum_univ_eq_sum_range]
  simp_rw [visit_eq h16 a]
  rw [(rotate h16 a).sum_comp]
  simp only [delta,edgeTurn,←Finset.mul_sum,boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ]),mul_one]

end
end DiskCovering.N28.Lower.B16.LowDegree.FourStep
