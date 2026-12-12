module

public import DiskCovering.N28.Lower.B16.LowDegree.TangentPatch
public import DiskCovering.N28.Lower.B15.SingleLeaf
public import DiskCovering.N28.Lower.B15.K9

@[expose] public section

namespace DiskCovering.N28.Lower.B15.PortBudget
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Classification.ActualCentral B16.Classification.ActualCentral
open Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def polygon := (∑ i,cross (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i))))/2
def lengths := ∑ i,sqDist (d (A.rim.vertex i)) (d (A.rim.vertex (finRotate A.rim.size i)))

/-- In the thirteen-site central disk, the compulsory edge prices follow
from the original per-face maximum of zero and each rim-edge fee. -/
theorem shell (h13 : (originalBlock A.root).card=13) (hn : NormalizedCover d upperRadius) (i : Fin 3) :
    polygon A-(B16.LowDegree.TangentTriangle.slope i:ℝ)/4*lengths A ≤
      ((24-2*(A.rim.size:ℝ))*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)+A.rim.size*(B16.LowDegree.TangentTriangle.intercept i:ℝ))*upperRadius^2 := by
  have bud := B16.LowDegree.TangentPatch.shell_budget_of_count A i 24 (by omega) hn
  let X (j : Fin A.rim.size) := d (A.rim.vertex j)
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => show
    -(B16.LowDegree.TangentTriangle.slope i:ℝ)/4*sqDist (X j) (X (finRotate _ j))-
      ((B16.LowDegree.TangentTriangle.intercept i:ℝ)-(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ))*upperRadius^2≤
      B16.LowDegree.TangentPatch.fee i (X j) (X (finRotate _ j)) from le_max_right _ _)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  change polygon A+_≤_ at bud
  change -(B16.LowDegree.TangentTriangle.slope i:ℝ)/4*lengths A- _≤_ at lower
  push_cast at bud
  linarith only [bud,lower]

end
end DiskCovering.N28.Lower.B15.PortBudget
