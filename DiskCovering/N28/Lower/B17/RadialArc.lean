module

public import DiskCovering.N28.Lower.B17.OneEar.Geometry
public import DiskCovering.N28.Lower.B17.FanSpan
public import DiskCovering.N28.Lower.Minimality.OwnerEdgeTaxSupport
public import DiskCovering.N28.Lower.Classification.OwnerEarPairs

@[expose] public section

namespace DiskCovering.N28.Lower.B17.RadialArc
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Radial.BoundaryCenterWinding Classification.OwnerJensen
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

theorem split_turn (a : Fin C.count) (m n : Nat) :
    turn a (m+n)=turn a m+turn (visit a m) n :=by
  unfold turn; rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [visit]
  rw [Nat.add_comm m i,Function.iterate_add_apply]

theorem short_turn (hn : NormalizedCover d upperRadius) {a : Fin C.count} {n : Nat}
    (pi : turn a n≤Real.pi) (adj : VoronoiAdjacent d (C.owner a) (C.owner (visit a n))) :
    turn a n≤3/5 :=by
  have near:=Minimality.ThreeChain.scaled_adjacent hn adj
  obtain ⟨u,eq⟩:=DiskCovering.N28.Lower.B17.FanSpan.phase hn a
  have l:=eq 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at l
  by_contra! large
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum l (eq n) (eta:=turn a n) (congrArg Real.cos (by ring)) (r:=1)
    (by norm_num) (H:=343/100) (by norm_num) (by linarith only [B16.OwnerCaps.Radial.posrad hn a,B16.OwnerCaps.Radial.posrad hn (visit a n)])
    (angleMin:=3/5) (by norm_num) (by linarith [Real.pi_gt_three]) ⟨large.le,by linarith [pi,Real.pi_gt_three]⟩
    (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤3/10 by norm_num); norm_num at sn ⊢; linarith only [sn])
  linarith only [far,near]

/-- Choose the smaller angular arc in the actual increasing owner cycle.
The complementary footprint estimate bounds its number of edges. -/
theorem rim_price (hn : NormalizedCover d upperRadius) (a : Fin C.count) :
    paidEdge C upperRadius (C.owner a,C.owner (C.next a))=edgePrice upperRadius (d (C.owner a)) (d (C.owner (C.next a))) :=by
  have h : (C.owner a,C.owner (C.next a))∈boundaryEdges (Finset.univ : Finset (VoronoiFace d)) sides:=by
    rw [full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have yes : (C.owner a,C.owner (C.next a))∈outerEdges C:=Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have no : (C.owner (C.next a),C.owner a)∉outerEdges C:=by
    rw [←full_boundary_eq_outer C hn (by norm_num [upperRadius,upperRadiusQ])]
    exact fun he=>(Finset.mem_filter.mp h).2 (Finset.mem_filter.mp he).1
  simp [paidEdge,edgePrice,boundaryTax,yes,no]

def bill (a : Fin C.count) (i : Nat):=edgePrice upperRadius (d (C.owner (visit a i))) (d (C.owner (visit a (i+1))))

def outlay (a : Fin C.count) (n : Nat):=∑ i∈Finset.range n,bill a i

theorem split_bill (a : Fin C.count) (m n : Nat) :
    outlay a (m+n)=outlay a m+outlay (visit a m) n :=by
  have add (i j : Nat) : visit (visit a i) j=visit a (i+j) :=by
    simp only [visit,Nat.add_comm i j,Function.iterate_add_apply]
  simp only [outlay,bill,Finset.sum_range_add,add,Nat.add_assoc]

end
open DiskCovering.N28.Lower.B17.OneEar (Cell r R width tangent)
def edge (p : ℚ) (i j : Cell) :=
  B18.K8.EightShell.Price.edgeBox p (r i) (r j) (R i) (R j) (width i j) (tangent i j)
end DiskCovering.N28.Lower.B17.RadialArc
