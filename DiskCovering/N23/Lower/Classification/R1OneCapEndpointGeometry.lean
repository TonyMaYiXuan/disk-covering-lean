module

public import DiskCovering.N23.Lower.Classification.OneCapEndpointGeometry
public import DiskCovering.N23.Lower.Geometry.EightWheelOneCapPriceInput

@[expose] public section

/-!
The B14 original cap is paid by one of its two original base owners.
Its complete three-arc lift, including the cap tip, is retained. The
near endpoint is at distance U and the far endpoint at distance 3U
from that same owner. The normal root face uses that owner's same
complete footprint, with the original eight-wheel phase price 23/100.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem r1_oneCap_center_le_one (i : Fin D.m) : length (D.center i)≤1 := by
  apply length_le_of_sq_le (by norm_num : (0 : ℝ)≤1)
  have h:=D.radial_wall i
  nlinarith [sq_nonneg D.rho]

namespace B14Ear
variable {D} (C : D.B14Ear)

/-- Either true base endpoint pays the whole original cap. The original
integer lift is preserved, including when the cap crosses index zero. -/
theorem cap_one_endpoint_allowance {o : Fin D.B}
    (ho : o=C.index 0 ∨ o=C.index 2) :
    (∑ j∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤DiskCovering.N23.Lower.Geometry.OneCapEnvelope.allowance (D.ownerFootprint o) := by
  have hspan : C.capEndpointLift 3-C.capEndpointLift 0∈Set.Icc (0 : ℝ) (1/6) := by
    rw [←C.capEndpoint_sum]
    exact ⟨Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le),C.capIndices_arc_short.le⟩
  have hleft : sqDist (boundaryPoint (C.capEndpointLift 0))
      (D.center (C.original 0))≤U^2 := by
    rw [C.capEndpoint_left]
    exact D.owner_anchor_upper (C.index 0)
  have hright : sqDist (boundaryPoint (C.capEndpointLift 3))
      (D.center (C.original 2))≤U^2 := by
    rw [C.capEndpoint_right]
    have h:=cell_distance_le D.covering (D.boundary.switch_cells (C.index 2)).1
    change sqNorm (vsub (D.boundary.switch (C.index 2))
      (D.center (C.original 2)))≤U^2
    exact h.trans ((sq_le_sq₀ D.radius_nonneg U_pos.le).mpr D.rho_lt.le)
  have hbase : edgeLength (D.center (C.original 0)) (D.center (C.original 2))≤2*U := by
    have h:=D.face_edge_length C.cap
      (show C.original 0∈C.cap.val by rw [C.cap_vertices];simp)
      (show C.original 2∈C.cap.val by rw [C.cap_vertices];simp)
    exact h.trans (by linarith [D.rho_lt])
  have hh:=DiskCovering.N23.Lower.Classification.Geometry.OneCapEndpointGeometry.cap_both_endpoints hspan
    (D.r1_oneCap_center_le_one _) (D.r1_oneCap_center_le_one _) hleft hright hbase
  rw [C.capEndpoint_sum]
  rcases ho with rfl | rfl
  · exact hh.1
  · exact hh.2

end B14Ear

namespace OriginEarStar
variable (S : OriginStar D)

/-- An actual normal face at either original cap endpoint pays its net
turn and the complete cap together. No extra full-wheel assumption is
needed for this local joint inequality; the eight-wheel grouping later
uses exactly its original 23/100 phase price. -/
theorem normal_eight_one_cap_joint_bound (C : D.B14Ear) (f : NormalFace D S)
    (hf : D.supportOwner (normalIndex D S f.val f.property)=C.index 0 ∨
      D.supportOwner (normalIndex D S f.val f.property)=C.index 2) :
    edgeTurn D S f.val-(23/100 : ℝ)*edgePhase D S f.val+
      (∑ o∈C.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤24533/100000 := by
  have ht:=edgeTurn_le_edgeView D S f.val
  have hc:=normal_full_footprint_capacity D S f
  have ha:=D.ownerFootprint_physical (D.supportOwner (normalIndex D S f.val f.property))
  have hp:=DiskCovering.N23.Lower.Geometry.EightWheelOneCapPriceInput.one_cap_bound ha (edgePhase_mem D S f.val)
  have hcap:=C.cap_one_endpoint_allowance hf
  linarith only [ht,hc,hp,hcap]

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
