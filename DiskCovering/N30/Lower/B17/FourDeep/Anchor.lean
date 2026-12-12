module

public import DiskCovering.N30.Lower.Classification.OwnerWindows
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
meta import DiskCovering.N30.Lower.Classification.OwnerWindows
meta import DiskCovering.Energy.Analytic.CircleAnchorArea

import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches
meta import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N30.Lower.B17.FourDeep
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.OwnerWindows DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

/-- Frozen lower endpoint for the oriented area of the original switch polygon. -/
def anchorFloor : ℚ := 304325129481595311001317663751787/10^32

private theorem sin_boxes :
    Exact.Interval.RationalTrig50.checkSinPi (139932284/10^9)
      ⟨425586792564277590881622013492310884699230/10^42,1⟩=true ∧
    Exact.Interval.RationalTrig50.checkSinPi (40948024/10^9)
      ⟨128287493732019947683645086150962366182094/10^42,1⟩=true:=by native_decide

theorem anchor_area {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho<upperRadius) :
    (anchorFloor:ℝ)≤(1/2)*∑ i,cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i)):=by
  let cap : ℝ:=Real.pi*(139932284/10^9)
  let g (i : Fin D.B):=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.boundary.next i)
  have row (i : Fin D.B) : cross (D.boundary.switch i) (D.boundary.switch (D.boundary.next i))=Real.sin (g i):=by
    let j:=D.boundary.next i
    rw [D.boundary.switch_eq_next_start i]
    change cross (boundaryPoint (D.boundary.turns j.castSucc)) (boundaryPoint (D.boundary.turns j.succ))=
      Real.sin (2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)
    unfold cross boundaryPoint Energy.Analytic.RadialStrictVoronoiCover.arc
    rw [mul_sub,Real.sin_sub]
    ring
  have bounds (i : Fin D.B) : 0≤g i ∧ g i≤cap:=by
    have low:=(Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (D.boundary.next i)
    have high:=actual_gap D hU (D.boundary.next i)
    dsimp only [g,cap]
    constructor
    · positivity
    · have h:=mul_le_mul_of_nonneg_left high.le (show 0≤2*Real.pi by positivity)
      norm_num [maxTurn] at h ⊢;linarith only [h]
  have full : (∑i,g i)=2*Real.pi:=by
    simp only [g,←Finset.mul_sum]
    simp_rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
    rw [Equiv.sum_comp,(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),mul_one]
  have total:=Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave (cap:=cap) g 14
    (by dsimp [cap];positivity) (by dsimp [cap];linarith only [Real.pi_pos])
    bounds full (by norm_num [cap]; linarith only [Real.pi_pos])
    (by norm_num [cap]; linarith only [Real.pi_pos])
  have a:=(Exact.Interval.RationalTrig50.checkSinPi_sound sin_boxes.1).1
  have b:=(Exact.Interval.RationalTrig50.checkSinPi_sound sin_boxes.2).1
  norm_num only [Nat.cast_ofNat] at total
  rw [show 2*Real.pi-(14:ℝ)*cap=Real.pi*(40948024/10^9) by dsimp [cap];ring] at total
  simp_rw [row]
  norm_num [cap,anchorFloor] at total a b ⊢
  linarith only [total,a,b]

end
end DiskCovering.N30.Lower.B17.FourDeep
