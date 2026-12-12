module

public import DiskCovering.N23.Lower.Classification.B15Caps
public import DiskCovering.N23.Lower.Classification.CapEndpointGeometry

@[expose] public section

/-! Endpoint coupling for three- and four-owner blocks of the original
B15 boundary circle.  The actual infinite arc lift retains the angular
origin and every intermediate owner, including both long-cap middles.
The same actual OO base edge gives the endpoint-angle allowance.

Two ordinary root-star faces at the actual endpoint owners therefore
pay for the whole block together.  Only the existing endpoint profile
is used; no new price, root, cap search or independent realization is
introduced here.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

/-- Restore the original angular origin after the exact finite block
sum.  This equality is valid even when the block crosses index zero. -/
theorem actualOwnerLift_block_sum (hB : D.B=15) (a : Fin D.B)
    (n : ℕ) (hn : n≤4) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      D.actualOwnerLift ((a.val+n : ℕ) : ℤ)-D.actualOwnerLift (a.val : ℤ) := by
  have h:=D.ownerArcBlock_sum hB a n hn
  dsimp only [actualOwnerLift]
  linarith only [h]

theorem actualOwnerLift_block_left (a : Fin D.B) :
    boundaryPoint (D.actualOwnerLift (a.val : ℤ))=
      boundaryPoint (D.boundary.turns a.castSucc) := by
  rw [D.actualOwnerLift_point,D.ownerArcChart.index_fin]

theorem actualOwnerLift_block_right (hB : D.B=15) (a : Fin D.B)
    (n : ℕ) (hn : n=3 ∨ n=4) :
    boundaryPoint (D.actualOwnerLift ((a.val+n : ℕ) : ℤ))=
      D.boundary.switch (advance a (n-1)) := by
  have hnext : advance a n=D.boundary.next (advance a (n-1)) := by
    rw [D.boundary.next_eq_finRotate]
    rcases hn with rfl | rfl <;>
      simp only [advance,Function.iterate_succ_apply']
  rw [D.actualOwnerLift_point,D.ownerArcChart_index hB,hnext]
  exact (D.boundary.switch_eq_next_start (advance a (n-1))).symm

/-- All three or four original responsibility arcs are retained.  The
input edge is a true adjacency of the original endpoint owners. -/
theorem b15_owner_block_endpoint_allowance (hB : D.B=15)
    (a : Fin D.B) (n : ℕ) (hn : n=3 ∨ n=4)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (advance a (n-1)))) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤
      D.ownerEndpointAllowance a+D.ownerEndpointAllowance (advance a (n-1)) := by
  let lo:=D.actualOwnerLift (a.val : ℤ)
  let hi:=D.actualOwnerLift ((a.val+n : ℕ) : ℤ)
  have hsum : (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=hi-lo:=
    D.actualOwnerLift_block_sum hB a n (by omega)
  have hspan : hi-lo∈Set.Icc (0 : ℝ) (1/6) := by
    rw [←hsum]
    exact ⟨Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le),
      (D.b15_owner_block_short hB a n hn hadj).le⟩
  have hleft : sqDist (boundaryPoint lo) (D.center (D.boundary.owner a))≤U^2 := by
    rw [show boundaryPoint lo=boundaryPoint (D.boundary.turns a.castSucc) from
      D.actualOwnerLift_block_left a]
    exact D.owner_anchor_upper a
  have hright : sqDist (boundaryPoint hi)
      (D.center (D.boundary.owner (advance a (n-1))))≤U^2 := by
    rw [show boundaryPoint hi=D.boundary.switch (advance a (n-1)) from
      D.actualOwnerLift_block_right hB a n hn]
    have h:=cell_distance_le D.covering (D.boundary.switch_cells (advance a (n-1))).1
    nlinarith [D.rho_lt,D.radius_nonneg,U_pos]
  have hbase : edgeLength (D.center (D.boundary.owner a))
      (D.center (D.boundary.owner (advance a (n-1))))≤2*U := by
    have h:=DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering hadj
    exact h.trans (by linarith [D.rho_lt])
  rw [hsum]
  exact DiskCovering.N23.Lower.Geometry.CapEndpointGeometry.cap_endpoint_bound hspan hleft hright hbase

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

include P in
theorem endpoint_allowance (hB : D.B=15) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤
      D.ownerEndpointAllowance a+D.ownerEndpointAllowance (advance a 3) := by
  apply D.b15_owner_block_endpoint_allowance hB a 4 (Or.inr rfl)
  exact (D.mem_longChordStarts a).mp (D.long_shape_chord hB P.outer (P.face_indices 1))

end LongCap

namespace OriginEarStar
variable (S : OriginStar D)

theorem two_normal_owner_block_net (hB : D.B=15)
    (a : Fin D.B) (n : ℕ) (hn : n=3 ∨ n=4)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (advance a (n-1))))
    (f g : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=a)
    (hg : D.supportOwner (normalIndex D S g.val g.property)=advance a (n-1)) :
    edgeTurn D S f.val+edgeTurn D S g.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S g.val)+
      (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/3 := by
  have hp:=normal_endpoint_bound D S f
  have hq:=normal_endpoint_bound D S g
  rw [hf] at hp
  rw [hg] at hq
  have hc:=D.b15_owner_block_endpoint_allowance hB a n hn hadj
  linarith only [hp,hq,hc]

/-- The two original normal faces pay for all four original long-cap
arcs, including both middle-owner arcs. -/
theorem two_normal_long_cap_net (hB : D.B=15) {a : Fin D.B} (P : D.LongCap a)
    (f g : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=a)
    (hg : D.supportOwner (normalIndex D S g.val g.property)=advance a 3) :
    edgeTurn D S f.val+edgeTurn D S g.val-
      (23/100 : ℝ)*(edgePhase D S f.val+edgePhase D S g.val)+
      (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/3 := by
  have hp:=normal_endpoint_bound D S f
  have hq:=normal_endpoint_bound D S g
  rw [hf] at hp
  rw [hg] at hq
  have hc:=P.endpoint_allowance hB
  linarith only [hp,hq,hc]

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
